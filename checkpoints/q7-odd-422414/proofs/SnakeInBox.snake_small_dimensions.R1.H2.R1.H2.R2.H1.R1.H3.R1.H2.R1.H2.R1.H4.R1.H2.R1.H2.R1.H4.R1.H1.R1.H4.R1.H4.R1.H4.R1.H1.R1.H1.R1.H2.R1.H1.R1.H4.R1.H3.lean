import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2571129 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15369715802) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 90068884478223274941366282) (lf 50033618231379) (lf 3326247)) (node (lf 1812127763) (lf 32439284424723) (lf 66526426767385) (lf 3391835)) (node (lf 32437673615379) (lf 12416639129) (lf 1612345848116297798) (lf 3359103)) (node (lf 10805829789) (lf 1876181) (lf 66528306159669) (lf 126454441230366))) (node (node (node (lf 11342585993) (lf 128658296356966) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 119861130461395) (lf 3309875)) (node (lf 1237015) (lf 4094074931) (lf 120960977617050) (lf 3359079)) (node (lf 51129505521691) (lf 103916399648939) (lf 7047028777) (lf 119856431841296)) (node (lf 1876137) (lf 12101532535098123534344) (lf 1693419987324829752) (lf 100067235512366))) (node (node (lf 112711552966797) (lf 26941189316623) (lf 14564368533) (lf 3309885)) (node (lf 118209782161559) (lf 16443154581) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 8117414157133615939732) (lf 12685107381) (lf 1941613) (lf 119856968712216)) (node (lf 12282306727) (lf 7181393995) (lf 3293443) (lf 12214640694))) (node (node (lf 1187857) (lf 3288719401) (lf 118761685827734) (lf 3457357)) (node (lf 119309428007061) (lf 100617327796375) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 720663361889681550) (lf 1548465) (lf 24696913968) (lf 10469810204)) (node (lf 12416524455) (lf 14832771277) (lf 3522845) (lf 12483264570)))) (node (node (node (node (lf 1630345) (lf 14630715482) (lf 1630345) (lf 1630345)) (lf 129205167038635) (lf 63227623530515) (lf 3309867)) (node (lf 5570256915) (lf 92487031301390908245950482) (lf 119311374647448) (lf 3342685)) (node (lf 50031738740763) (lf 833265998702641304) (lf 128108608643271) (lf 3473791)) (node (lf 88521223381137) (lf 6912811079) (lf 68727329169461) (lf 10604216350))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 5973385299) (lf 3473719)) (node (lf 47830836387863) (lf 7852236853) (lf 1810525) (lf 3506535)) (node (lf 85837127663781805736230924) (lf 103366643826858) (lf 1925227) (lf 128652524994576)) (node (lf 125356406571176) (lf 14564335817) (lf 68726792364093) (lf 119858445107246))) (node (node (lf 1140973579) (lf 11142112670088899641358) (lf 9003002018649834406036) (lf 3178821)) (node (lf 14429905047) (lf 31339772796967) (lf 121510666338460) (lf 3441009)) (node (lf 1302559) (lf 103916399599773) (lf 68726792478797) (lf 128653061865496)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 3482023) (lf 133053121708086))) (node (node (lf 10035244966473436872712) (lf 11215841098488869093392) (lf 66526426882133) (lf 3457359)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 133056343867619) (lf 3449251)) (node (lf 87421510402190) (lf 1450145) (lf 64329148424243) (lf 133051376877596)) (node (lf 12416524425) (lf 14832738445) (lf 3473695) (lf 15704342595)))) (node (node (node (node (lf 1368215) (lf 15704342629) (lf 1368215) (lf 1368215)) (lf 128655344107691) (lf 63228026183699) (lf 3457327)) (node (lf 29139004497941) (lf 133603213615283) (lf 51133398212635) (lf 3440993)) (node (lf 102815008792731) (lf 33539064487963) (lf 127008761233574) (lf 85771570872336)) (node (lf 319523) (lf 14430052551) (lf 134706416615604) (lf 14362001443))) (node (node (node (lf 2885902347) (lf 16241361010) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 6241853525) (lf 3309881)) (node (lf 47832446984211) (lf 12685058227) (lf 6241869853) (lf 3342697)) (node (lf 121506572230805) (lf 1548349) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 56628540153895) (lf 15638012041) (lf 1711436585126035516) (lf 128654538260526))) (node (node (lf 25840603750411) (lf 97318524477583) (lf 1540279456911474710) (lf 3293509)) (node (lf 84628054252200188107210772) (lf 30239992635415) (lf 23623073880) (lf 3539313)) (node (lf 18144022421519) (lf 4228341815) (lf 68726792233005) (lf 86871887822876)) (node (lf 3288670247) (lf 1679437) (lf 3211529) (lf 117660227125306))) (node (node (lf 114910844690577) (lf 11879702673) (lf 66526426882121) (lf 3293523)) (node (lf 1269787) (lf 31339772715033) (lf 860261) (lf 3187075)) (node (lf 2214846489) (lf 680003) (lf 1666395090623021106) (lf 95668115193886)) (node (lf 1400875) (lf 22414966854) (lf 3195173) (lf 14362124374)))) (node (node (node (node (lf 22541666230281) (lf 983141) (lf 22541666230281) (lf 22541666230281)) (lf 7315234859) (lf 120410953392339) (lf 3211569)) (node (lf 117108525703317) (lf 133053390684339) (lf 1558295504352788506) (lf 3539297)) (node (lf 119859250954395) (lf 11584834534455804051482) (lf 7047274537) (lf 100065222246416)) (node (lf 434221) (lf 5973286983) (lf 66527500640313) (lf 15704342563))) (node (node (lf 42332338626571) (lf 8707709976289488486540) (lf 16443416787) (lf 3506491)) (node (lf 100615985504407) (lf 12416622741) (lf 6241820701) (lf 3457387)) (node (lf 121508719730837) (lf 68723570810909) (lf 129758144512202) (lf 100065759117336)) (node (lf 10847144912192706764834) (lf 7181279307) (lf 3195139) (lf 102266795671606))) (node (node (lf 11745239183) (lf 96768768655502) (lf 119311441649815) (lf 3162443)) (node (lf 101715094462613) (lf 11437260579666835849238) (lf 193520221224992) (lf 3473779)) (node (lf 10551816850933027094542) (lf 4228309023) (lf 7315726385) (lf 102265050841116)) (node (lf 7046832169) (lf 14027432139) (lf 3277077) (lf 126456320278586))) (node (node (lf 7674638256168252850316) (lf 1466419) (lf 66526426865689) (lf 3424599)) (node (lf 50029859676187) (lf 66524279021593) (lf 1908965) (lf 3416479)) (node (lf 2214830097) (lf 1745097) (lf 134156727763122) (lf 117658348077086)) (node (lf 32438747488267) (lf 14027423944) (lf 3326245) (lf 133055269191766))))) (node (node (node (node (node (lf 1171593) (lf 126458467762266) (lf 1171593) (lf 1171593)) (lf 90068884532266470469812234) (lf 63227757764691) (lf 3424553)) (node (lf 3422740499) (lf 63225878470707) (lf 119311441764505) (lf 3473755)) (node (lf 50029859659795) (lf 101717107875993) (lf 1612345848116297766) (lf 3383707)) (node (lf 88521357598865) (lf 125358554317000) (lf 68727329415221) (lf 128653464518686))) (node (node (node (lf 11342651529) (lf 133056342933606) (lf 11342651529) (lf 11342651529)) (lf 7315234829) (lf 133055269994707) (lf 3424565)) (node (lf 17044108140563) (lf 3557187605) (lf 120960977551514) (lf 3408231)) (node (lf 51129237069837) (lf 103916399648923) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 1482925) (lf 14027399367) (lf 68727329366109) (lf 102266258800686))) (node (node (lf 112161729937549) (lf 25841409253391) (lf 16443482325) (lf 3326271)) (node (lf 12282224791) (lf 9002857885867424759956) (lf 121510733455517) (lf 3285391)) (node (lf 8117414157133615939724) (lf 12685107373) (lf 8389501035) (lf 10201374744)) (node (lf 127005875314855) (lf 6107521035) (lf 3326211) (lf 15369420854))) (node (node (lf 26940249612303) (lf 3288719377) (lf 118211594469526) (lf 3359055)) (node (lf 119309428007049) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 87971601793174) (lf 1548449) (lf 202317388120112) (lf 15369207836)) (node (lf 15637749927) (lf 15906513101) (lf 3359007) (lf 14362001475)))) (node (node (node (node (lf 1237135) (lf 14630748250) (lf 1237135) (lf 1237135)) (lf 129205167055019) (lf 63228026216531) (lf 3326251)) (node (lf 5570453523) (lf 92487031319405306755432466) (lf 119311374549144) (lf 3318163)) (node (lf 50031738707987) (lf 1531963) (lf 127558852821190) (lf 3506559)) (node (lf 10805813401) (lf 6912925767) (lf 112434528969722038816768052) (lf 11677319203))) (node (node (node (lf 1812062219) (lf 15704457322) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 6241820755) (lf 3522871)) (node (lf 47832447000599) (lf 7852171285) (lf 6241869909) (lf 3539303)) (node (lf 121506840682651) (lf 103366643826842) (lf 59930565173323) (lf 133050571571216)) (node (lf 1368103) (lf 15638077641) (lf 1711436585663037532) (lf 11677769774))) (node (node (lf 25840603766799) (lf 11142112669538808283150) (lf 1761367) (lf 3195205)) (node (lf 1253401) (lf 31339772796951) (lf 121510666272924) (lf 3457393)) (node (lf 18144022454295) (lf 12685058205) (lf 68726792478765) (lf 133051108442136)) (node (lf 15503581351) (lf 129207314784459) (lf 3514795) (lf 12214796342))) (node (node (lf 114910844559503) (lf 11879702701) (lf 5973401673) (lf 3490127)) (node (lf 7969822186296669536392) (lf 1515577) (lf 133056612303075) (lf 3473785)) (node (lf 1318945) (lf 103366442483872) (lf 1666395641519816786) (lf 10469965852)) (node (lf 15637881001) (lf 15906480269) (lf 3490079) (lf 16241279043)))) (node (node (node (node (lf 1630359) (lf 15705350250) (lf 1630359) (lf 1630359)) (lf 1417261) (lf 102157552558725185994768402) (lf 3506479)) (node (lf 46731190542357) (lf 133603213631667) (lf 1558296054712647754) (lf 3473761)) (node (lf 120407194837147) (lf 33539064422427) (lf 1908841) (lf 86871082516496)) (node (lf 352291) (lf 15503794375) (lf 134705476960436) (lf 14630469667))) (node (node (node (lf 5033385995) (lf 1015928) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 7852433429) (lf 3326265)) (node (lf 47832447049751) (lf 12148170901) (lf 68725718605901) (lf 3359083)) (node (lf 103914386186381) (lf 68723570860085) (lf 1630361895557480490) (lf 86871619387416)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 3129406) (lf 133052584837166))) (node (node (lf 2080497675) (lf 792729753094504590) (lf 1540279456911376406) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 34638307581975) (lf 193520221224992) (lf 3359091)) (node (lf 17044242358287) (lf 4228341807) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 3825541159) (lf 6241755211) (lf 3490065) (lf 119859250413626))) (node (node (lf 6493974569610265067656) (lf 11879686289) (lf 66526426882073) (lf 3342675)) (node (lf 17044376608787) (lf 66524279136297) (lf 893029) (lf 3219847)) (node (lf 2214846481) (lf 811075) (lf 133605898215603) (lf 100066161770526)) (node (lf 32438747504683) (lf 22414966798) (lf 3227941) (lf 15369683030)))) (node (node (node (node (lf 40133852274697) (lf 1876088) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 133605092925651) (lf 3244337)) (node (lf 98966516727957) (lf 133053390700723) (lf 121510733439131) (lf 3162467)) (node (lf 119859250970779) (lf 11584834534455803985946) (lf 66527500754985) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 1693419988130267224) (lf 16241279011))) (node (node (lf 42333143965709) (lf 1433647) (lf 14295916693) (lf 3522875)) (node (lf 118208171548823) (lf 16443187381) (lf 8389369933) (lf 3506539)) (node (lf 121508719730829) (lf 68723570745373) (lf 129758144512170) (lf 102264782405656)) (node (lf 100617059377319) (lf 58829979623499) (lf 3227907) (lf 12214362166))) (node (node (lf 96217938927759) (lf 96218677297294) (lf 118761685926086) (lf 3244363)) (node (lf 119309428007063) (lf 11437260579116744491030) (lf 1859683) (lf 3506547)) (node (lf 10551816850382935736334) (lf 4228243487) (lf 24696946792) (lf 10469531676)) (node (lf 7046897705) (lf 14832738507) (lf 3211543) (lf 128655343566906))) (node (node (lf 7674638256168252850312) (lf 32439284441139) (lf 8120901705) (lf 3473751)) (node (lf 50029725442067) (lf 11511025036863824265240) (lf 1941733) (lf 3441021)) (node (lf 2214797329) (lf 1876169) (lf 133605831098546) (lf 119857371365406)) (node (lf 58827831894059) (lf 14027423888) (lf 3162407) (lf 14362280022))))) (node (node (node (node (node (lf 1237129) (lf 128657491050586) (lf 1237129) (lf 1237129)) (lf 102816082665643) (lf 63228026200147) (lf 3162411)) (node (lf 5570224147) (lf 63225610002451) (lf 119311441666201) (lf 3490139)) (node (lf 32437673615371) (lf 12416622745) (lf 1612345848116068390) (lf 3408255)) (node (lf 10805829785) (lf 1630279) (lf 68727597867093) (lf 133051511095326))) (node (node (node (lf 13490135177) (lf 15436021862) (lf 13490135177) (lf 13490135177)) (lf 11879686315) (lf 133055538430163) (lf 3359031)) (node (lf 30238247673875) (lf 4094107701) (lf 990912328639266970) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 128108541542600) (lf 15369109520)) (node (lf 1876141) (lf 14564270279) (lf 68727329366077) (lf 11677491246))) (node (node (lf 112161730035853) (lf 11142112670088899674150) (lf 14832803989) (lf 3350935)) (node (lf 14429708439) (lf 1499191) (lf 121510733389981) (lf 3375473)) (node (lf 8117414155484147122316) (lf 12685107357) (lf 7315742797) (lf 15369175064)) (node (lf 15503532199) (lf 7181262859) (lf 3350935) (lf 126456051843126))) (node (node (lf 26939175837705) (lf 3288702993) (lf 1777753) (lf 3408207)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 133606435250403) (lf 3408249)) (node (lf 87971601793166) (lf 1515697) (lf 1990771) (lf 126454307012636)) (node (lf 12416589993) (lf 14027432077) (lf 3408159) (lf 14630469699)))) (node (node (node (node (lf 1368207) (lf 15435874405) (lf 1368207) (lf 1368207)) (lf 102266259734699) (lf 50033618214931) (lf 3359023)) (node (lf 1220629) (lf 102816619602099) (lf 119311240331416) (lf 3375457)) (node (lf 85231410240267290920763402) (lf 34638710399027) (lf 127558852821158) (lf 3539327)) (node (lf 10805813393) (lf 12027736550504451858498) (lf 134706483601589) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 15704490090) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 7852433491) (lf 3211577)) (node (lf 30238650327059) (lf 93091568025198314593337364) (lf 6241869901) (lf 3211625)) (node (lf 86322065875085) (lf 103366643761306) (lf 1630362445917470794) (lf 9664659472)) (node (lf 30239724216359) (lf 15638143177) (lf 1711436585663037500) (lf 15369355310))) (node (node (lf 2080514063) (lf 97318524510375) (lf 48934106488855) (lf 3227973)) (node (lf 31338296188951) (lf 34638441930775) (lf 121510263619740) (lf 3482023)) (node (lf 18144022454287) (lf 12684992669) (lf 8389501005) (lf 10201530392)) (node (lf 15503646887) (lf 14631403723) (lf 3547567) (lf 12214829110))) (node (node (lf 97316510998665) (lf 11879702697) (lf 8120901719) (lf 3162451)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 1876069) (lf 3506553)) (node (lf 2214846493) (lf 581699) (lf 1666395641519816754) (lf 10469998620)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 3522847) (lf 1015875)))) (node (node (node (node (lf 1630375) (lf 16241279077) (lf 1630375) (lf 1630375)) (lf 3288703019) (lf 102158438002440724053245970) (lf 3522863)) (node (lf 10182981059645553156114) (lf 102266796671155) (lf 1558296054712647706) (lf 3490145)) (node (lf 120409073885339) (lf 32439015923739) (lf 8121032807) (lf 9663963152)) (node (lf 417827) (lf 15503909063) (lf 66528306077785) (lf 1876003))) (node (node (lf 5033517067) (lf 15906349229) (lf 14564368595) (lf 3359035)) (node (lf 10256777044238889312274) (lf 16443154611) (lf 68725718605853) (lf 3391851)) (node (lf 103914654638221) (lf 68723570860077) (lf 130307900334283) (lf 10200834072)) (node (lf 10846928735012546469922) (lf 1663051) (lf 3162371) (lf 11677925422))) (node (node (lf 3154370575) (lf 96768768688294) (lf 1540278906820018198) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 11437260579666835947558) (lf 23623073824) (lf 3391859)) (node (lf 10551816850933027127318) (lf 4228341791) (lf 130307900154029) (lf 95667980976156)) (node (lf 7046766631) (lf 7315628109) (lf 3522833) (lf 12483076154))) (node (node (lf 7674566190327676371080) (lf 11879653521) (lf 8120901717) (lf 3359063)) (node (lf 17044376608779) (lf 66524279136281) (lf 958565) (lf 3375485)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 134156727894226) (lf 102265185058846)) (node (lf 58827026571307) (lf 22414934030) (lf 3260709) (lf 126458199326806)))) (node (node (node (node (lf 1188989885655154697) (lf 1015909) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 7315267629) (lf 133605361361107) (lf 3162419)) (node (lf 116560313385109) (lf 1482805) (lf 120410684874907) (lf 3309923)) (node (lf 1286173) (lf 11584825526706189451290) (lf 8121032777) (lf 9664225296)) (node (lf 1417385) (lf 4899528713) (lf 1693419988130267192) (lf 983075))) (node (node (lf 95118293082253) (lf 26941189349415) (lf 14832836821) (lf 3244349)) (node (lf 12282175639) (lf 12685058197) (lf 6241755165) (lf 3539307)) (node (lf 6936696433977169445004) (lf 11658617006051033448476) (lf 129758144315562) (lf 10201096216)) (node (lf 11745435815) (lf 50032947060747) (lf 3260675) (lf 117659958689846))) (node (node (lf 11745353871) (lf 1450033) (lf 972895731106496662) (lf 3342667)) (node (lf 101715094446217) (lf 101717107957927) (lf 63229100089443) (lf 3309941)) (node (lf 88521357615255) (lf 11732412989545260630046) (lf 202317388120112) (lf 117658213859356)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 3522841) (lf 133053390143546))) (node (node (lf 7674638256168252833928) (lf 63225610018867) (lf 5973286937) (lf 3490135)) (node (lf 50029725442059) (lf 12416639157) (lf 2007269) (lf 3473789)) (node (lf 88521357631641) (lf 1745101) (lf 2007157) (lf 10604027934)) (node (lf 58827831861259) (lf 14027391120) (lf 3211559) (lf 14362312790))))) (node (node (node (node (node (lf 1368201) (lf 133055537627226) (lf 1368201) (lf 1368201)) (lf 129204361732267) (lf 50033483997203) (lf 3244331)) (node (lf 3422773267) (lf 92484965266054652776169490) (lf 119311374647496) (lf 3244381)) (node (lf 50029859659787) (lf 12416524441) (lf 1612345298024710182) (lf 3441023)) (node (lf 10805829777) (lf 5839069255) (lf 68727597867061) (lf 10604183582))) (node (node (node (lf 92919001391241) (lf 15436054630) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133055538446547) (lf 3424567)) (node (lf 30238650343447) (lf 7852204085) (lf 120410617757850) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 128108407095464) (lf 126453501706256)) (node (lf 1876149) (lf 15638012103) (lf 68727329235005) (lf 117659421818926))) (node (node (lf 1171471) (lf 11142112670088899674126) (lf 16443416725) (lf 3547567)) (node (lf 118209782210711) (lf 34638441930803) (lf 121510666338508) (lf 3408241)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 7315742765) (lf 126454038577176)) (node (lf 12282355879) (lf 58829979607051) (lf 3449251) (lf 128655075131446))) (node (node (lf 10035244966473436872716) (lf 3288670225) (lf 5973401685) (lf 3440975)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 128658297356515) (lf 3424633)) (node (lf 87971601760398) (lf 1515681) (lf 64329148555347) (lf 128653330300956)) (node (lf 15637815465) (lf 15906611405) (lf 3440927) (lf 1876035)))) (node (node (node (node (lf 1630351) (lf 15436914790) (lf 1630351) (lf 1630351)) (lf 128654538801323) (lf 63227757748243) (lf 3440943)) (node (lf 15944596496403) (lf 133602945179827) (lf 1794139) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 34638710399019) (lf 127558852591782) (lf 83572547584016)) (node (lf 10805780625) (lf 127008023060679) (lf 134706416615636) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 16241328242) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 5704933397) (lf 3277113)) (node (lf 47830836371475) (lf 12416622771) (lf 8389369947) (lf 3309929)) (node (lf 103914386186389) (lf 102816283967642) (lf 1630362445917470762) (lf 9664692240)) (node (lf 56628003282983) (lf 14564270217) (lf 1711436585662906428) (lf 126455514972206))) (node (node (lf 3154255887) (lf 97318524510351) (lf 1540279456911474758) (lf 3260741)) (node (lf 84628054144109948558278664) (lf 31339772698647) (lf 6241853473) (lf 3506545)) (node (lf 34636831121435) (lf 851282596235411612) (lf 8389500973) (lf 10201563160)) (node (lf 1384489) (lf 15705145547) (lf 3383707) (lf 12482797626))) (node (node (lf 114910844559501) (lf 97318524493969) (lf 5973401625) (lf 3277139)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 827491) (lf 3539321)) (node (lf 18144022437905) (lf 614467) (lf 1666395641519685682) (lf 10603487262)) (node (lf 8560118009301034123400) (lf 5033746447) (lf 3178789) (lf 119861129461846)))) (node (node (node (node (lf 891803995751956616) (lf 16242221170) (lf 891803995751956616) (lf 891803995751956616)) (lf 4094009387) (lf 102158438020455122562727954) (lf 3178801)) (node (lf 99516339658901) (lf 133053122248883) (lf 1558296054712582170) (lf 3514795)) (node (lf 120409073901723) (lf 11584834534455804051498) (lf 7047274569) (lf 95667175669776)) (node (lf 811043) (lf 1646665) (lf 66528306077753) (lf 15435874339))) (node (node (lf 15944059559947) (lf 15906218125) (lf 14832804051) (lf 3391803)) (node (lf 10671562903) (lf 12685090997) (lf 8389369941) (lf 3441003)) (node (lf 103914386137229) (lf 68723570860061) (lf 129207851638955) (lf 95667712540696)) (node (lf 10847144907794660253730) (lf 6107537483) (lf 3187075) (lf 11677958190))) (node (node (lf 10671497359) (lf 96768768688270) (lf 119311441748167) (lf 3424585)) (node (lf 84122774184073) (lf 11437260579666835947542) (lf 23623041056) (lf 3424627)) (node (lf 10551816850933027127310) (lf 4228309039) (lf 130307430383788) (lf 100066027552796)) (node (lf 3825606697) (lf 12249124504285601153036) (lf 3178773) (lf 15369453626))) (node (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 5973385241) (lf 3408215)) (node (lf 32437673631771) (lf 66524279119897) (lf 1876195) (lf 3391869)) (node (lf 2214830105) (lf 1679561) (lf 134156727894194) (lf 10603749406)) (node (lf 58827831877675) (lf 183623408467982) (lf 3309861) (lf 128657222615126)))) (node (node (node (node (lf 10268844169) (lf 1876092) (lf 10268844169) (lf 10268844169)) (lf 4094009357) (lf 133605361377491) (lf 3277107)) (node (lf 116560313417877) (lf 3825639475) (lf 120960977617098) (lf 3342691)) (node (lf 33537319477275) (lf 11584834533905444192282) (lf 8121032745) (lf 117657408552976)) (node (lf 1482921) (lf 7047028745) (lf 1693419988130136120) (lf 1015843))) (node (node (lf 112710479126669) (lf 34637904994347) (lf 16443449557) (lf 3277117)) (node (lf 14429659287) (lf 16443220149) (lf 8389369885) (lf 3244397)) (node (lf 8117288054694580748428) (lf 11658900734476825231388) (lf 129207784521898) (lf 117657945423896)) (node (lf 127005338443943) (lf 58829040082955) (lf 3285391) (lf 119858981978166))) (node (node (lf 95668115996815) (lf 3288719405) (lf 118761685926038) (lf 3391821)) (node (lf 119307280490633) (lf 101717107957911) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 88521357615247) (lf 1548473) (lf 24696946736) (lf 119857237147676)) (node (lf 11879653543) (lf 13758980237) (lf 3244315) (lf 12483231802))) (node (node (lf 5570207763) (lf 63225878454323) (lf 8120901657) (lf 3359067)) (node (lf 50031738724379) (lf 12416639145) (lf 1892455) (lf 3506557)) (node (lf 88521357631633) (lf 1876173) (lf 68727597867123) (lf 15369224222)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 3309863) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a41ac41f08b5 0xdcc280483789e6 0x65c281483986da 0xea41c1483b8322) (w 0x20fe0258246907b 0x178a420c7030d41 0x1ba430745e38e06 0x1d1a421c6a50c1f)) (q (w 0x211e28a884588fe 0x1b9a422c8451049 0x1ba436448498dd2 0x1394285484b8dce) (w 0x213e2428382909b 0x1eba306c7030c19 0x1ba434848518a2a 0x135c42ac6e710a7))) (q (q (w 0x166a42cc59f10af 0x4243ec485b8a2a 0x178c346485d9006 0x16ca430c15910bf) (w 0x1b8a431c5cf0e02 0x1c0c34648658e06 0x21a6381870090cf 0x21b62d9886b8d1a)) (q (w 0x2104371486f89ae 0x145442d850110e3 0x18d6381863490e7 0x172435348758d1a) (w 0x1b8a43cc50710ef 0x21ee2d9886990d2 0x149a43ec8650c49 0xf6441e487f83c6)))) (q (q (q (w 0x220e38186c49103 0x17342f648858e02 0x193437086be910f 0x174a2a9c3750aa6) (w 0x82c12d45d38d2e 0x22260d982448d7f 0x1b12445c29305c9 0xa4c194488d8c1a)) (q (w 0x224638585b2911f 0x17b42d985cd0e19 0x184436685e88bdb 0x1dc410587749127) (w 0x225e05082e4912b 0x118244cc17b09ad 0x4240ab489b817e 0x227e0fd8246913b))) (q (q (w 0x1872450c1cb0a1d 0xa242f7861d8de2 0x31c0b448a38336 0x117c21f8574914b) (w 0xaec2c948a78836 0x161c19985ac9153 0x98428f855c9157 0xe8c1d48460915b)) (q (w 0x1a8644186a08747 0x150c28a85050ab6 0x224e4498156915f 0x59a458c2af0529) (w 0x72428648b386ce 0x22de18281a8916b 0x22e637b86f90d1d 0x58a45dc0bb02cd))))) (q (q (q (q (w 0x22f63b887a70176 0x1a5245fc5cf0de9 0x1b3433448c18d2e 0x19ae34b866a9187) (w 0x171c31348c58c26 0x232642f84d4918f 0x19fa465c3510ee9 0x2336346867f8e06)) (q (w 0x194a467c6f90c6d 0x23462fc83750b8a 0x22da383c7070b65 0x120c42748b7860e) (w 0x234e2e48610909f 0x19e246ac2790631 0x179e2f388d78dd2 0x1b8c46cc7030ce9))) (q (q (w 0x1844366870891b7 0x237612486118b66 0x199a30ac5cd0c29 0xfd422988df91ae) (w 0x1ef423687ca91c3 0x239646c868c91c7 0x17aa473c6f90ded 0x9ac0d445cb8b96)) (q (w 0x23a640f87b70bd7 0x17d414585bf0c3d 0x23a413687b68b7f 0x23a63f981a88c3f) (w 0x6a2475c64906e9 0x17142fc48ed903e 0x19d422945c58336 0x13dc27e85768bf3)))) (q (q (q (w 0x924306868c91df 0x23ce08b816891e3 0x136247ac20b0a79 0x139429d48b99172) (w 0x23e6381866291ef 0x23f61fa88fb8d1a 0x1be434048ff89aa 0x17a2480c6770d03)) (q (w 0x183c31349039186 0x111409c809e8c1f 0xd543d14627857a 0xd4c3ba49058ee2) (w 0x199a482c90506b6 0x4bc04f49078dd2 0x242e0e4850e9213 0x200a486c1c904b5))) (q (q (w 0x1412487c8230816 0x244e3c089118a2a 0x145448986a10ac1 0x13743c149138f02) (w 0x27a48bc785122b 0x244c3c349198566 0x13dc27e85749227 0x1c2e34b870a9237)) (q (w 0xca248ec5ed02b1 0x1b2a48fc341051a 0x11b43da49218b92 0x8d429e49238f4e) (w 0x1c0c3594925844e 0xcdc0fd831a924f 0x6740d183089253 0xed41ff84a69257)))))) (q (q (q (q (q (w 0x24be37486d6925b 0x1b4a498c8830d65 0x24c429749338e06 0x5f40b149358ab6) (w 0x6cc40149378176 0x24cc36249398f7e 0x1b4e45f86d29277 0x168245fc85509b1)) (q (w 0x24c4298493d8dc6 0x171c37d49318abe 0xcaa2e3c6e70b5e 0x1b92373c2af056e) (w 0x183c125493f91ce 0x250637885b48c1f 0x250e0cd80010bde 0x1e1a4a2c47f0b3d))) (q (q (w 0x1be436a49478afe 0x15b449986e28dab 0x252e220809e9293 0x24a3c9470f11) (w 0x14ba2dac5b70b6a 0x1b1a2dbc5cf0d66 0x15fc2b745cf91ce 0xb6443e85a08d67)) (q (w 0x253e1128210929b 0x1ed24a8c4370999 0x12824a9c7df03f6 0xe1422e4955822e) (w 0x255e17a873288bb 0x25122e6c5cd0c75 0x11fc45f863b85ea 0x25660d98506928b)))) (q (q (q (w 0x1bd2274c4f709d1 0x12fc2d546358c6a 0x17262e4862892b7 0x18a626c88550b41) (w 0x198a4aec5150b41 0x7c412d48839106 0x144c1d9495f8356 0x19b437885ee8767)) (q (w 0x1b3435c49618336 0x89c11682568d73 0x25960ef825692c7 0x1ad22e4c5c90d4d) (w 0x61439f46a78df2 0x9d403946b585ea 0x1b5c37486b692cf 0x25a62e683168daf))) (q (q (w 0xb52446c88d048d 0x1bc4336496b8366 0x18a24b6c6490cdb 0x1bc432c46298a2a) (w 0x25be12e855e8cb3 0x1b124b8c5430b61 0x107c253497391b2 0x25de2a1855e92eb)) (q (w 0x118a4bcc6e90d49 0x25f6008897b802a 0x117a4bfc43d0705 0x21943314981874a) (w 0x260e1ed84a090cb 0x19da4c2c4370705 0x11cc2cf49878df2 0x262e35c85309313))))) (q (q (q (q (w 0xdd400089410c91 0x24c047801b1283 0x26360ba80d101a6 0x263e13d82811285) (w 0xba24c8c2bf0b25 0xd0c19649938526 0x2346468819a932b 0x132a273c4f709cd)) (q (w 0x1b3a264c4c906fa 0x107c22f44cb8d2e 0x2666427889a932f 0x12844cdc4430ae9) (w 0x2604231499d883a 0x16fe2df819a9303 0x167a4c1c983094d 0x15fc434c5b310d2))) (q (q (w 0x268643684d2933f 0x124c4d1c6810e09 0x269e25789a58b66 0x26a600c82f901a5) (w 0x26ae1db83c31281 0xcaa4d6c3cf093d 0x150c29649af822e 0x114c47284d69363)) (q (w 0x4241aa81549367 0x10342008940936b 0x26e642f84d6936f 0x3dc0aa49bb82ae) (w 0x215c2d049bd86aa 0x14544dfc47f10af 0x270e25784969383 0x134a4b2c96504b5)))) (q (q (q (w 0x59a4e2c495119a 0x132c34a49c78306 0x272614985768997 0x5924e5c5170ab5) (w 0x23ec1f849cd8226 0xabc2bc49cf89ae 0x214c26949d18576 0x26e40aa48538cf2)) (q (w 0x275623f84d293a7 0x275e34e84e30a01 0x19f24ecc1710e6d 0x114c385c5b30e16) (w 0x26d62f689b493b7 0x26824eec7050b65 0x1c0c2fc49df897e 0x70418182e68bf3))) (q (q (w 0x278625789a08607 0x1c1637b86f90e09 0x27962d589e38b66 0x1cda329c65306e9) (w 0xbac066816b01d2 0x19dc2cf84d308a6 0x1bdc37c86e50d1e 0x111c3db84af0b56)) (q (w 0x114a066c57d087e 0x16ac05086f7130e 0x15f43db84af019a 0x141c1698452819b) (w 0x1a5c38186a90cea 0x392169c6950d1a 0xd643d04987803e 0x27a600a850c93cf))))))) (q (q (q (q (q (q (w 0x67429389eb8a16 0x27b61be84e50aae 0x145428088710b41 0x219c31249ef8f5e) (w 0x29c0b882d709a6 0x219c268462586b2 0x1a8428047018e02 0x19f2350c5150ab6)) (q (w 0xd644ed467d8d2e 0xe2c35048678166 0x16cc38285b093e3 0x27d626d86a093e7) (w 0x15041c580cd0aea 0xc7c2e6870c819b 0x3343da431f8b66 0x212c2ad40cd8f5e))) (q (q (w 0x1ebc28a885b13ef 0x18ae323862a93f3 0x27ee2d982d70e1a 0x1ed24fec0ab05ea) (w 0xe1421f857513ea 0x1504064846308be 0x116c009845e93eb 0x118c1c289ee93ff)) (q (w 0xbd43128771018a 0x1cdc3d789f50f42 0x136c25787b50906 0x10fc2bc82790aea) (w 0x18964ff846513fe 0x1ea431280cd0f4d 0x3343128922819b 0x216a066c7b70f52)))) (q (q (q (w 0x16ac37b86f90dca 0x1edc3da857d095e 0x16cc38285ac8c4b 0x1a5c37f85b08e0b) (w 0x27d626989ef8d2a 0xc624f8c54113e1 0x27c43da4a01866e 0x15d43d384db0f5e)) (q (w 0x127c21e844313fe 0x248c4fc40cd819a 0x27fc2a0857d0f6a 0x33429a8575087e) (w 0x14d626584d0819b 0x220c2ad49f18ab6 0x18ac16d49f987e2 0x1eb44f680cc9407))) (q (q (w 0x134423289fe819b 0x97403c871693db 0x18e023806302d6 0xe2c1fa84d50abe) (w 0x199436389ed0f4e 0x16ac37b86f90d1e 0x1ebc3db85750afa 0xe14232845a93db)) (q (w 0x1ed428a86a113e2 0x1a843da445b8f5e 0x1ebc22d87a70716 0x281600982e688b7) (w 0x27b426d84af08b5 0x12bc1f583e30a82 0x1eb406683830f6e 0x27b643d885a88b7))))) (q (q (q (q (w 0x281e171801105c9 0x24141ac82930f41 0x116c24f87a89413 0x3341c183e707ba) (w 0x248c4f8445b8f5a 0xad42c94a0b895e 0x1394506c5750af6 0x1eb4066845b141f)) (q (w 0x116e46684d4819b 0x3c40b5814f1179 0x1a4c2d9849509aa 0x1b3439b87090d06) (w 0x27c422586cb08fe 0x12bc3da8a0b0ab6 0x3341ff85410f6e 0x53e3d787b50a2a))) (q (q (w 0xe2c2ad8973089d 0x22f63da89230a2a 0xfd24b9c38b089d 0x199c26b855f00c6) (w 0x1c0c374868d0d8a 0x18e22786750cf2 0x1e9a333c0b302a9 0x53c3d4841f117a)) (q (w 0x1ebc06683ff0a82 0x1e8c08b8770829f 0x221644285b28cf3 0xdd434d86f10c91) (w 0x22f628a85008c93 0x282e34888d708a1 0xdd2508c2ff05c5 0x1a3c268464d8c9a)))) (q (q (q (w 0x16ac37bc6f70df2 0x28561ca850a9427 0x123c21089f10a26 0x285e3db84af09ca) (w 0x156c2e7c5cf0b55 0x286e2938a149433 0x144250ac4e51429 0x286c50a81e3072a)) (q (w 0x15043d68a171246 0x28560a784e5019a 0x113a50bc51313d5 0x1b2c1c286cd0cf6) (w 0x149c0f1855b0a22 0x1e9c49189eb0a26 0x15043d68a150836 0x53c27280cd07fe))) (q (q (w 0x142c43f85108cf7 0xf8c1f580628d97 0x10743d389230706 0x150433d87a9083e) (w 0x1b2c1c280cd07fe 0x18e3d6814f09ca 0x33631b86f913b9 0x27643b8414f8636)) (q (w 0x19ee1da853c8c6f 0x19e61a883590cf1 0x275a43fc18502cd 0x26dc2e085170d16) (w 0x113c1e1840d0002 0x1aa4331867507e2 0x1a5434686970e06 0x125a33ac38b09a2)))))) (q (q (q (q (q (w 0x239426849d78212 0xdd250ac45313b3 0x1a2c1c486518ca2 0x66c26d85f70a02) (w 0x16142c381d70aea 0x216c2d085610afa 0x1a5c37686a90d9e 0x27c4268854f0d2a)) (q (w 0xf2c24f46958a2a 0x12a425787a91437 0x1e944ff84650d2a 0xf443d787ab0f16) (w 0x28763da87ad0706 0x1a5250fc4db0ae9 0x1e2c3d28923095e 0x1ebc3da83d10f56))) (q (q (w 0x288650e87ad0706 0x127c25489230d29 0x287451087a90796 0x1ebc3d5878b0f4a) (w 0x1ed43d6838307a2 0x8742a94a1d8f6e 0x215642a859a8aa7 0x1352380c7010b65)) (q (w 0xdd2510c3f311f6 0x23f426b496d92da 0x1a1634b868491fb 0x1b3434bc7090b65) (w 0x2cc16b46698cd2 0x12bc2a686748e13 0xfc4432885a8ceb 0x288e2a689f090cb)))) (q (q (q (w 0x1e9449186750d41 0xe2c3da87ab0f16 0x28243b84a258f4e 0x289e1a887a29413) (w 0x14a43d785651449 0x28963db857509b6 0x19d2514c3cd0a71 0x14a43d5878b0f4a)) (q (w 0x28943db89230c4a 0x18963d387af0aca 0x1eba066c0cd0631 0x288c34a4675917a) (w 0x1e2c3d286958a2a 0x12bc3d787b50f56 0x189631289ff08ca 0x27fa4f3c9e70ee1))) (q (q (w 0x18943db4a23887e 0x1a842d188728c4b 0x1e2c3d2838b0d2a 0x15d426d87af0f56) (w 0x1edc3da87a71246 0xe2c49188648d2b 0x15f4221849f076a 0x1ebc3da8a1d0d2a)) (q (w 0x1a563d386250f52 0x19d41f889070d49 0x28240b889d28ceb 0x118c05080c50ee2) (w 0xed40788675070a 0x213c24f84a10e6e 0x1eb44ff8465087a 0x1ea434a87b506fa))))) (q (q (q (q (w 0x136c2bc8a1d0c4a 0x287434a8a230aea 0x16cc43584d48c4b 0x125234ac4af0ceb) (w 0xcaa350c5b31346 0xe2c1f846a5868a 0x248c289859a90cb 0x1b8c1ca87b513d6)) (q (w 0xe141f886630e06 0x15d42be87ad0d96 0x18942728539076a 0x6ac281462580c6) (w 0x1c0e02681568cc7 0x163a435c38507e9 0x13f42c8458f89fa 0x21ce27e88a88b23))) (q (q (w 0x14922c9c4fd0b25 0x13e4293452589f2 0x155e27d85568a4f 0x19e2454c4431321) (w 0x64c100467986ae 0xe361b6838c8403 0x80a1e4c36f0791 0x13c429142038326)) (q (w 0x162e27a858a8a47 0xa22145c1950515 0x6541434289832a 0x6d60c881b4850f) (w 0x104a20bc371082d 0xdc420a441386e2 0x7fe0c981fe882b 0x6da0dcc1910371)))) (q (q (q (w 0x65c27041b78322 0x137e0cb84de89c3 0xc0a271c19709c5 0x1ad43fd4303817a) (w 0x199e1ac86668d6b 0x26aa451c1951145 0xdc44db490786de 0x17062e080009323)) (q (w 0x22e1c5c30001 0x16ec00045b98b72 0x62de80008b77 0x66a2dec5ef0335) (w 0x17cc0cd45ef8be2 0x17ce2fa819a8be3 0x7720cdc5f70335 0x188c15641dd8c06))) (q (q (w 0xd76321835c855b 0xdd22fac64b06e9 0x195c1d043758c9e 0x17de33083d68743) (w 0x16ca1ebc65f07ad 0x1be41eb45b38e1a 0x77637481dc87af 0xe82156c6e90559)) (q (w 0x1b342fb43a18dd2 0x175632385d48bef 0x17822eec6470bb9 0x1bc434d45e18c8e) (w 0x17ee37885fa8c07 0x16e2302c6f10c09 0x1bcc2f745b98de6 0x17d637985f48bdf)))))))) (q (q (q (q (q (q (q (w 0x17c22ddc6e10b75 0x1b8432645f18dc2 0x636180008c47 0xdd22f9c6c30be5) (w 0x1a2c33843758d86 0x170634585c08c87 0x1802323c68b0ca1 0x191430546018c8a)) (q (w 0x18ce32286328c17 0xd722e1c6450b85 0xdcc270435d8c8a 0x137e1b984de89c3) (w 0x1382271c37309c5 0x13bc26f44e189de 0x138e27784e289bf 0x22a2275c4f709d5))) (q (q (w 0xd4c494464589fa 0x19362d1855a8c97 0x1082327c1cd0529 0xf044324651872a) (w 0x197e34086648caf 0x1e82330c0ff1401 0x2772338c351018e 0xf044d2468b8d02)) (q (w 0xcac113820e8d37 0x22142af46c3865e 0x1b862e086208d9b 0x1ba62cf88db08a1) (w 0x15ea378c4371335 0x55a21cc5770872 0x1be61fb86f39206 0x1ec44d886b90d2d)))) (q (q (q (w 0x21961c389408e1b 0x287a454c8850ab5 0x1341f948db87fe 0x24a60e682e69207) (w 0x19ca4cdc57d1391 0xffc2bc49a38b86 0x26ae2f68154934b 0x1b324dbc54313e5)) (q (w 0xffc22846cd8a86 0x27ce1ca846293a7 0x1a8a500c65f0925 0x15042d54a0991ce) (w 0x12544808450943b 0x287e05084549203 0x2412374c0ab0dd1 0x14ac2d546718ce2))) (q (q (w 0x14ae47384930ad6 0x155a338c6710f45 0x28ae29f8a258456 0x2342516c0ab08a1) (w 0x22ac28e851f0436 0x1bd42ad855f0b5a 0x9e444b4a2f8d8a 0x2146428855a912f)) (q (w 0x167a374c2f50dd1 0x25743d745c78b8e 0xe1c483495d9092 0x1abe32386ae9463) (w 0x1c12519c05702cd 0x153446847058a86 0x150c2ad4a358a9e 0xed407884a2946f))))) (q (q (q (q (w 0x28ee1ff845e9473 0x28f607c84b50929 0x6a251fc00f08c5 0x25b420a4a418f5a) (w 0x25b60d5850c882b 0x2ec22f4a438a26 0x29140a68770948b 0xffc24b83f309aa)) (q (w 0x1a6c340866b1182 0x29161e089dd1122 0x291e29c83b50925 0x292631284e507fe) (w 0x1ecc525c57f13c9 0x1672031c54100c6 0x293628f856103ae 0x15b42ce851509bd))) (q (q (w 0x29340cd82a1054a 0x153c2a686470d3a 0x11ec23a85ab0b5e 0x24bc42488e71242) (w 0x1c1c4ee86970e02 0xbbc16b4a4f8afe 0x241c0cd8081010e 0x140c2a781d1036a)) (q (w 0x1454271855b0ac2 0x191c3d785fd0d3a 0xedc52484950bea 0x1a04490847b08ea) (w 0x1c044d3862b12f2 0x16cc38389dd0d2e 0x1ecc31283ff00c6 0x1e943c584af149e)))) (q (q (q (w 0x16aa031c7b10f56 0x15fc5278a498a86 0x1edc4ee88e7095e 0x1eac3d2878b0f6a) (w 0x1d540c5873694a3 0x136c2b64a5388fe 0x295e26f856c94ab 0x1ebc272838f0a15)) (q (w 0x1ec42ad85130a2a 0x296634b8a451242 0x66c2c382ef0b39 0x140c2b081d1036a) (w 0x1e2c3d587af0a2a 0x2484383884912f2 0x136c27285fd0d2e 0x153451485f50c8e))) (q (q (w 0xddc52c85410a9e 0x1eac52287b100c6 0x11943db848f0f4a 0x1ecc491847508f6) (w 0x1ed423f873714a2 0x29161ca889a80c7 0x14e2031c0630e01 0x12bc3db4a5189ca)) (q (w 0xf4c1f8406380c6 0xfc401785c294b3 0x21420b4a5b87ea 0xdd252ec44f08a6) (w 0xffc3378625072e 0x1e943d5844f14ba 0x15c0b24a5d8f66 0x157c10d85ac94bf)))))) (q (q (q (q (q (w 0xa7c0cd854f14c3 0x191c34e84df0ada 0x267c526859b0a3a 0x1c1c424892f0afe) (w 0x1a5c49089dd11ce 0x29962d1859a94c7 0xe144264a678ab6 0x14a453187b314ba)) (q (w 0x235c3c587a50f56 0xcf252ec7af0e0e 0x16b451782a50436 0x7fa517c57f133e) (w 0x8540cd8a699156 0x1384386852f078a 0x1ec42a1855f145e 0x1e2c3d287ab14ba))) (q (q (w 0x277447386a710c6 0x145434e86971242 0x188c32386070c7a 0x299c289851f0a3a) (w 0x1eac25f84bb096e 0x248438388490f4a 0x1a1c260470d8d2e 0x1c343db46878c46)) (q (w 0x18c3da87a71246 0x15ac04584128e1b 0x1a7426f4a5d8ada 0x29ae05f846294cf) (w 0xbc1e44a6d872a 0x1d2537c3f507e2 0x29ac39b4a7187be 0x135c1f88171070a)))) (q (q (q (w 0x12841da81130ee2 0x1d54254841f093e 0x28bc2af4a6b897e 0x298c31185430c7a) (w 0x15fc2cd885b0a3a 0x12ec25b8a6b0f66 0x1e2c3d287ab097e 0x1c3403187a90f6a)) (q (w 0x239c383884910c6 0x2244460866b13ba 0x28be3db86971242 0x18de06280bf0c6d) (w 0x1eba4f9c0c913e5 0x119423f8737148a 0x29bc1c2889a94c7 0x188c32d8a6309ba))) (q (q (w 0x11ec23a87a50f56 0x12ec232847f0e6e 0x2244497866b14ba 0x15fc475866d0e0e) (w 0x112c3d287ab0976 0x154a44dc47508f6 0x14542ad856107aa 0x29761c284608aa7)) (q (w 0x298e1ea83d30a59 0x18c386889b0f6d 0x27fa44dc7b5145e 0x226c3d94a6b883e) (w 0x1c34517846514d6 0x1ac2386c0630f52 0x1c3438046b18b8a 0x28be45c85ae9137))))) (q (q (q (q (w 0x1eb450783790c49 0x14a452787b68c4b 0x1ed43c587a50f56 0x2922527c7b30e1a) (w 0x1ec43db8a498afe 0x239c3da87b3149e 0x117a527c70d13ba 0x1354527841f0c6e)) (q (w 0x119438688911182 0x226c03187a91246 0x18de1da83f280c7 0x1432386c57d0aed) (w 0x134a44dc511074e 0x21cc5034a0b9416 0xafe15f8592949f 0x139452883db1451))) (q (q (w 0x29d6050846294e7 0xa5a53bc39508c1 0xcbc1968a798562 0x29f6464815494f7) (w 0x12842bc80f111a9 0x2a06175886894ff 0x2a0e1a182090659 0x28ea542c54d0ab5)) (q (w 0xffc2b74a3b8142 0xed42514a8784f2 0x2a2e26f856a9513 0xb8a546c3cf0945) (w 0x136c3864a8f8526 0x2a4625f84d48e1b 0x287a549c4bb0ca5 0x287e250816307fe)))) (q (q (q (w 0x131626284c30705 0x14e429f83e71449 0x2a560628a76944b 0x23aa54bc0c508c1) (w 0x148a54cca6f0cb2 0x5fc52f46af8d5e 0x27bc26a4a9b8226 0xa624f7c4bf066e)) (q (w 0x2a7617482e7055e 0x21aa54fc0c3039a 0x5a4550c461008e 0x2a960648a769547) (w 0x2a9e25b846709a1 0x20f621e83e11079 0xca2554c423093d 0x2a44d94aab852e))) (q (q (w 0x18140ff4aad82e2 0x24bc2b54aaf8b7a 0x144c2854ab18e0e 0x2ad620589729567) (w 0x2ad255bc0f102c5 0x150c4f84ab98e16 0x2af605e89289577 0xe0a55fc8c10d75)) (q (w 0x7341714ac187c2 0x192632484e29587 0x15d2562c03d00e5 0xa4c5034ac78842) (w 0x138c30185bc9593 0x2b36115820c9597 0x28b2567c5ef0c31 0x5e426a4a2d88de))))))) (q (q (q (q (q (q (w 0x2b4e265855e95a3 0x15b256ac4c50945 0x16ba56bc58304fa 0xeac3654ad98afe) (w 0x146c0d8850295b7 0x2b7605981588a37 0x143a56fc3db12fd 0xdf42434ae18a26)) (q (w 0xeb42434ae386ee 0x2b9e158829495cb 0x15e2574c1810ea9 0xf6c4c24aeb8afa) (w 0x156c26584d6930b 0x2bbe23684d695db 0x1b2a578c4350849 0x135a579c50b075a))) (q (q (w 0x19f436d485590aa 0x2bde265856095eb 0x102c2284af989ae 0x2bf628a856095f7) (w 0x1ba62bf840b0dd1 0x15824fac4bf13e9 0x2b4c26b4aff8a6a 0x2c0625f8a2e95a7)) (q (w 0x2c0e37e89210abd 0x15b420482c7050d 0x1a7c30e84df0ad6 0xa1e51a85c50b7a) (w 0x171a204c9210ac1 0xefc0ff456b8afe 0x28d42af43bf8a5e 0x149a30ec5870b0a)))) (q (q (q (w 0xcaa582c3ad03ce 0x2a1e08a84a1150e 0x28d2583c0c302c5 0x10a584c5870b0a) (w 0x147414343df87be 0xcec19c83370a3e 0x16ac2cf859b10b6 0x24cc2bf85af1492)) (q (w 0x212434788e70d1a 0xa7c52b42878d22 0x150c4758a350c06 0x16b425b84bb0a3a) (w 0x16bc2cf859b10b6 0x239c34689330afe 0x295e34888490d1e 0x2c2e28f82f90b41))) (q (q (w 0x1352586c51d0ac1 0x1bfe37f8b0f9182 0x139a588c4e50d95 0x2c4e10582590396) (w 0x2c5628a850f0f89 0x1a4c49085610a26 0x2c5e3e588e309ae 0x1f1a58cc4a91341)) (q (w 0x2c6e2a085430a7a 0x230c2af83f3076a 0x7c41234b1d9242 0x2c7634b88d3163a) (w 0x5e40b181110ead 0xd4c3dc8b1702d6 0x2c743e64b1f84c6 0x1e8438c8263163e))))) (q (q (q (q (w 0x17402b800d001e 0x2c7e22580470016 0x1f1a590c5790f91 0x12fc3804b238416) (w 0x2c9e152819a964b 0x2c52594c0bb0e71 0x1f2c2468561075a 0x135c3498921030a)) (q (w 0x1194006816302d6 0x2c2318461086a 0x98c0078b1f0f7a 0x1d5a58ac0570e32) (w 0x1ee426b811102f2 0x2c7436783531182 0x1f2c13185150ac2 0x2c23084650f9a))) (q (q (w 0x15c38c800f0f7a 0x2c7658a8047163e 0xc1c1b5890901c9 0xeb42468527033e) (w 0x2c743e2850f160a 0x118421a8b1502be 0x34001800f08c6 0x242658f87bd0016)) (q (w 0xcba47fc38511fd 0x1743d04b058416 0x11fc3e549099212 0x2c7623f89e0962b) (w 0x2c7e3ab81130f7d 0x1e84595c01104b1 0x2ca2596c25d04c6 0x2ca63e588e308fe)))) (q (q (q (w 0x1efc25f89cd0ead 0x2cbe48489e11342 0x1c02598c27104b1 0x44c3df8b33895e) (w 0x2ca459781770eae 0x2dc39c815d0f9a 0x1d5c0bb8b16965f 0x1e841a987b90222)) (q (w 0x1ce459789091662 0x31405b80110026 0x2ca42684b2f8e32 0x2cde002807a966b) (w 0x28c259cc4af0f99 0x2854228840d0802 0x1ce423787cd1386 0x1e3406280b70f7a))) (q (q (w 0x236405080f10f82 0x2ce459a868d0cfe 0x8cc495836a9463 0x1403983e5008a) (w 0x28c43df89cd016e 0x574597825d166e 0x125a518c7191212 0x2c8c58d4b2f8782)) (q (w 0x61c38c4b1b8a86 0x28c64848a3102ce 0x2c7e25f84af163d 0x2c8e28e851f1469) (w 0x6142e0808f0e71 0x2cb413381670336 0x10cc1558b230ac2 0x4942d78223006e)))))) (q (q (q (q (q (w 0x1d5c19b89ef024e 0x1eec08b81130f72 0x3c448487c10f1a 0x248434c85e10f96) (w 0x135434788e70d26 0xde51887cd163e 0x22c15185691145 0xcdc18e81250b5e)) (q (w 0x82c1e087c6824f 0x95c0f881270f72 0x98c13282670f42 0x178448487c104ba) (w 0x1a3c47386990b9a 0xdc3df8495092e 0x1354346867f01e2 0x49e3e68b1f1462))) (q (q (w 0xce43e484051645 0x2c243e285af14a2 0x15842a0851d0a2a 0x1f043c687bb0abe) (w 0x158428f89770f8e 0x1a4c49087cb024e 0x125c1da868f11ce 0x3c401b87bf092a)) (q (w 0x2c7c26a868d0cfe 0x4c58b40378f9a 0x59c59680c50022 0x242401b87570302) (w 0x2dc39c40379462 0xdc0b5816702f6 0x2c8201bc9091462 0x2c5a093c57d0afe)))) (q (q (q (w 0x4c12c87a104c6 0xda438c80c50022 0x5940b58169030e 0xf5a01bc909006e) (w 0x12cc1de80390aa2 0x16d41ba85f3082e 0x2542eb85d90cda 0xaac217807f0afe)) (q (w 0x344228859f073a 0x236442489a901a6 0x1a3434786910bba 0x11bc26b89b30d32) (w 0x40408285c28073 0xcb4158832e80ff 0x88e08a832c812b 0x2aca151c4b11389))) (q (q (w 0x10d42ba42ab89b6 0x16412c431d887e 0xf5e272831c877b 0x101612c894f04b5) (w 0x1dca217c1bf0a19 0xf042994433806e 0x15a646c893c8aa3 0x124a2ebc0491321)) (q (w 0xca22ecc4d3119a 0xf741e6466d8522 0xfca451c53f0a76 0xde424548cd91f6) (w 0xe8434844898912 0x6e00d817b09ae 0xd2c1d0c7c30351 0x21c4282448b869a))))) (q (q (q (q (w 0x139451548718b42 0x16542d548fb94a2 0x236e46d89b09213 0xe824a7c1bf04a9) (w 0x295a4d4c3430682 0x9e41948331149a 0x13943e4857f0ada 0x1f043c687bb09b6)) (q (w 0x1a44424868d1266 0x1dca4f7c8c10d9e 0x270c3df81171206 0x19fc47c83b501e2) (w 0x1efc08a87569207 0x1a3426a84af097e 0x3412a49039206 0x98c3d08a2b84ae))) (q (q (w 0xc1c1d04a3184ba 0x5e43a84ab3860a 0x2c7e19b8750962f 0xcdc325863512e1) (w 0x2cb645c89709643 0x157a59ac2830ad9 0x442304b378a82 0x2cf630a82469677)) (q (w 0x22364bb81fb1119 0x118259fc36904b1 0x10dc5604b4195e2 0x16b2560c4a70946) (w 0x107c2bd4b438a96 0x15d415a857a968b 0xa542bd4b47883e 0x18a25a3c41f168e)))) (q (q (q (w 0x724173462988fe 0x2d2e06281669693 0x2b3629f8acd0a71 0x13664bb84cb09b1) (w 0x18a25a6c2630e35 0x18142de462985ea 0x2d4636a856e969f 0xb525a9c6150489)) (q (w 0x13bc4a14b558506 0xe9c230494386e6 0x6cc26f43a7875a 0x1a8e35386a296af) (w 0x24b6299892d0ae1 0x155a5acca250945 0x3454e4b5b846a 0x29762328a5c953b))) (q (q (w 0x2d76006800f0a21 0x14425afc3a70a49 0x30c1734b618026 0x24fe49f85ac96c7) (w 0x9125b2c4370845 0xccc18b4b678356 0x16b25b4c35104f6 0x23c0924b6b8a86)) (q (w 0x13742b6412581f6 0x14ec1ee853e96db 0x13c02a871287bb 0x2dc61c583f496df) (w 0x2dce1ad83570ee5 0x135a5bac0551239 0x2cc22848cd919a 0x2de601f807c96ef))))))))) (q (q (q (q (q (q (q (q (w 0x134a4b5c96b00c5 0x2d6c1964b7b897e 0x16ca5adc3dd0a76 0x116c24b496992d2) (w 0x17043044b7d8962 0x9c439541ff83fe 0x2e0640b81a896ff 0x6a22f5c26d0bd5)) (q (w 0x1740b34b838fae 0x1dca5c3c0b7170b 0xd5c51348cb9196 0x197e32f83f2944f) (w 0xd5c5204b89892e 0x1ee25c5c9a90686 0x279a5c6c35906aa 0x189442849e796e6))) (q (q (w 0x14f41ff82970a82 0x248410484950652 0x1a3434987b10cfe 0x2e2426a83b50782) (w 0x1d5438b84b502f2 0x44402380570f52 0x58c0b380f1022e 0x2dc52087b50f6e)) (q (w 0x2e1c5134625970e 0x189601b83570c4a 0x28aa428cb8d1195 0x1dfc0d48b89840a) (w 0xd645c48ab2971f 0x18944f38851171e 0xc1c1b2835f06ce 0x1e02312c301060a)))) (q (q (q (w 0x10dc2124b898716 0x1dfc0d44b918936 0x25dc44183f29727 0x25242ce48838782) (w 0xa4c3c28917128e 0x16724a4c78704f2 0x15dc3c2493f927e 0xcc449f857d128e)) (q (w 0x1e242a189490652 0x24fe3c385150f06 0x25262bb843910e5 0x2e562b686d315b1) (w 0x167a5cbc3c116f9 0x139428848bf917e 0x2e6e272850c9733 0x95215bc2b70651))) (q (q (w 0x28ca0f2c1e503c2 0x210428141838306 0x2e7e21b8420973b 0x2e862538983079d) (w 0x5a2012c02501cd 0x258c1964ba380ba 0xabc15b4963840a 0x12bc258876c856f)) (q (w 0x116e22d8494974b 0x1cda5d3c41f0231 0x1d625d4c75502ee 0xa8a5d5c73b02ee) (w 0x11fc3984bad88fe 0x11fc3a04baf8ed6 0x2eb439b4bb19012 0x2eb63da87a90eaa))))) (q (q (q (q (w 0x14425d9c47f0fbd 0x27cc1ca82e90ae6 0x2ed60638a9f039a 0x1ebc5dbc17b1381) (w 0x2ee63da87370e2e 0x1f7c3ec8bb70e35 0x2ee41a98bbb8e76 0x17402b862505d6)) (q (w 0x31c5da836702ce 0x2ef600688b2976b 0x2efe5c183510741 0x2f065da8351006d) (w 0xed452883bf0fb5 0x16c419e803b0bee 0x13841e884bb0aae 0x18fc30386030c8e))) (q (q (w 0x17cc2f885bd0336 0x1f745918ad304ca 0x161c2bf85850a3a 0x212431d85a11616) (w 0x1a3c348892711ce 0x22643ec868d0d26 0xbac23f87e11382 0x1e3c3ea87cf1256)) (q (w 0xd5c3ef86250e76 0xefe5da8bc10f72 0x17145e1c69f09c1 0x2f1e1e083f0978b) (w 0x189439d817b077d 0x16c5a543bf9782 0xefc38d81871793 0x2ed45e087b9144e)))) (q (q (q (w 0x25f400a8b40877f 0xba4193825a944f 0x249c499892c976b 0x14cc36b8570925b) (w 0x128c25083b507fe 0x24b434684d50952 0x3145d146d789ba 0x25125e0c117125b)) (q (w 0x2e5c3b14bcb8afe 0x2f3e02e8b4a979b 0x2d0451f4bd186ce 0x2f4e08b8b41801e) (w 0xfda5eac1170659 0xd5c3df43f79402 0x12fc4054a018f52 0x20aa5ebcba50ebe))) (q (q (w 0x20a25ecc76b172e 0xd5c5dc4bdb8afe 0x264c2b9889b006e 0x118421a8425091a) (w 0x1894175832908c6 0x34007805717a2 0x3140b1811702ce 0x2eb25eec3bf06ce)) (q (w 0xdc1ab8bad9752 0xc9c23182e907fe 0x3c5e8862517ba 0x45c0788167001a) (w 0xd9c06281630222 0x12d42b543bf877e 0x1edc3da87b30ad7 0xd7c1df4bdd8eaa)))))) (q (q (q (q (q (w 0x1f342b587c8877f 0x2f741ab87570f96 0x1ba623986e88ad7 0x2f763de83570f4d) (w 0xffc20585790f65 0x2f7e5d68a0117ba 0x2f7c5f0c357006d 0x1b9c08b811101e2)) (q (w 0xefc31282af0576 0x2f8e005816497bf 0x134c287895d0d21 0x1ed44918ba903d6) (w 0xbac3db84b50612 0x4c00887550c4a 0x2f7c1df8be30222 0x280408b8be292bb))) (q (q (w 0x13c470495d92ba 0x2f844ae48e18716 0x17e61c585f892bb 0x11bc429c85315f5) (w 0x25761b3895c97bf 0x1125f2c4dd0f89 0x116039807b07ca 0x241a5f3c03713cd)) (q (w 0x34c2298497073a 0x1a342ee88d90cfe 0x134c20684010d32 0xbac2378ba91202) (w 0x1cdc055878b0f56 0x3c41df8bdd0c4a 0xd5c33c8a010222 0x1eda1cec9e717ce)))) (q (q (q (w 0x28043aa839d096a 0xd5c4f386790222 0x25740b1439d97ce 0x2e2a1cec39d13ce) (w 0x58c4f344018682 0x1c62206c9e717c6 0x39233cc71706ae 0x8c4a5c0ed1296)) (q (w 0x2bac2b5495d816e 0xffc17a847f0b8e 0x1ed44ae8bad0e6e 0xdc1ab8ba50f6e) (w 0xcc419183410802 0x280408880f1073a 0x10064f3840d022e 0x21245868b0b0c39))) (q (q (w 0x134c34986911242 0x5dc17a847f117e 0xd5c3c587a50f56 0x1ecc16085788ad7) (w 0xffc143809f1232 0x116c26a84650882 0xc0bc80ed01ca 0x2dc0c181670cf2)) (q (w 0x1edc3da856b0e6e 0x1eac3d2878b0eaa 0x97401b8357174a 0x45c500840106d6) (w 0xe7420680f10222 0x150c569439d93ce 0x9743a481790803 0x1d343a7870f08da))))) (q (q (q (q (w 0x2cc439f82590416 0x1cc4062801104b6 0xe7402e8b8702ce 0xf0c1db8990881b) (w 0x39415983288883 0x252a22dc007049a 0x8c0de82590016 0xdac1a089a90ad7)) (q (w 0x11d44f745c7873a 0x1504105853b0f8a 0x157c3e385151646 0x1a4c49089770ac2) (w 0x9742f5829d09aa 0x1f340b684bf0b8e 0x1ce43b986250f96 0x1eec3c687c10eae))) (q (q (w 0x171e206839d0f86 0x72c450800f04b5 0x144c28a88950f02 0x24844bb85610f06) (w 0x12fc0bc84d50d26 0x9c438987870f12 0x187611d830b04ba 0xd0c1a0856b1725)) (q (w 0x1ccc312861d06d6 0x10342e383590ea2 0x1bfc4b8440d873a 0x44402e81648ad7) (w 0x1ce41ac87330b8f 0x23f230ec40d073a 0x1741ce46ff8716 0x2e4c1ac83a09297)))) (q (q (q (w 0xc07282b31353 0x9ac13683290016 0x252c1a2836b049e 0x1874312840d073a) (w 0x116e008845a849f 0x150c4bb857d0b9d 0x225419387830586 0x12bc04b845b04b6)) (q (w 0xc2c3c48b930ef6 0x173e08a825d0476 0x82c49089770f8d 0x116c26a825b0d26) (w 0x1f341d08173095e 0x173c1ac87190f7e 0x9c412e824f022a 0xd141b5826d04d6))) (q (q (w 0xe7430e8625081a 0x5041f4804288b7 0x25c138845b027a 0xdac135826d1352) (w 0x18741ce8625068a 0x4440b2445b881a 0x93e206824f08b6 0x228a206c5c70739)) (q (w 0x5dc26c445b8416 0x59226cc4bf08da 0x440b345c79296 0x187602e86bf0b9f) (w 0x2692451c05d04b5 0x2714414894b8afa 0x11cc25f86e9128a 0x1ca40ba882b105a))))))) (q (q (q (q (q (q (w 0x228c193825904e2 0x59c06280110fee 0x1d9c3e3880500ba 0x1034127839d0c3a) (w 0x18762e3811701e2 0x15f4068808d0585 0xbd434c88bf0bba 0x5dc2588bd909a6)) (q (w 0xbd401c40d188de 0x1c443b5876d02f6 0x3443a9875b0ec2 0x1d740bb8b968073) (w 0x1fba01cc5290072 0x1d7c404880b09b2 0x4445183270072 0xd940b380a1018a))) (q (q (w 0x3c4206824f006e 0x17430e85c7022e 0x17ac1a0827104ba 0xf044984039873a) (w 0x20040ba8bcc81a3 0x9c401c87630e4a 0x45c078840d049e 0xe61ce861d0b8e)) (q (w 0xc9400888b306d5 0x171c01c8a2b04b2 0x285201cc39d00ba 0x150447a417588de) (w 0x5dc4a388be881b 0x1e1c3a8878508fe 0x1036206878289b3 0xcb22e3c5430f05)))) (q (q (q (w 0x1f1c10588f51206 0x11fc56985410a86 0x1f2c3e6871902e2 0xe741b5825d04e2) (w 0xd9430ec359049e 0x27143df48a38682 0x22fc09383ff0936 0x135a093c0f10952)) (q (w 0x136c29786bb1182 0x2a1c3df449b83e2 0x12fc25789330eae 0x15fc2cf88bf0dc6) (w 0x49c24d85770f92 0x5c423f87c70a86 0xcac51587cd0416 0xabc15d87cb1146))) (q (q (w 0xe741a0861d05d6 0x1f12093c359049e 0x964007850f1382 0x1f2c0f081eb02e2) (w 0xbac1ac80cb0612 0x1876093824f073a 0x1f1c451c20b1455 0x1a3c47389711167)) (q (w 0x5c423f84bf09a6 0xcc41a287cb0eae 0x93c1ce861d06d6 0x18761ac87cd06b2) (w 0x1874135826d1351 0x49e01c839d024e 0x187623f817b15a5 0x2c342cf8b0b1611))))) (q (q (q (q (w 0x1a4c34889211092 0xbd423f861d1132 0x9c438987890f0e 0x1dcc127839d04ba) (w 0x49c3be87770ede 0x72c12c49318072 0x126c3c08b5d134b 0x1e0c23f817b1382)) (q (w 0x1a8c297449b8416 0x1e0448b85150a06 0x2c4c0d581cb0aee 0x126c389805904b2) (w 0x7c410587830a86 0xdac15782bb056e 0x1a8e3c487870682 0x2e4c4f7c1bd0779))) (q (q (w 0x16412b4aeb840a 0x126c0f24aeb95d6 0x16c4198836b171e 0x9940cd86470976) (w 0x161c28e8b230c3a 0x167c58585a10b0a 0x1a3c34888e71092 0x1a8c57587131132)) (q (w 0x1e1c3c482f508fe 0x1dbc3b9824f073a 0xe4093877d0eee 0x10342af40399262) (w 0x2c595424f92ee 0x6740d18b8e873b 0x28aa24dc231081b 0x8b61498329045a)))) (q (q (q (w 0xfee1fd837707f9 0xff64d88abf09a9 0x1a8e0ce821103c9 0xfca498c5150ab9) (w 0xf0455fc8910cd6 0x2774353852e95d7 0x2e2e1e0877a9657 0x22a25cbc1150941)) (q (w 0xeb429348a98a86 0x14ba5d6c1eb174b 0x12bc3bd4bcd83f6 0xeb41d2884c97b3) (w 0x2f9e0f582e697c7 0xf341be86511419 0x2fa6272877f0ca3 0x3c418b8145163d))) (q (q (w 0x24144ee831f119e 0x2e4c1148227040e 0x111c14a878917ce 0x1bc420e85750b1a) (w 0x27ac5f483cb0706 0x1dd41c980150026 0x9e40f884e50efe 0xf2c4ce83828b1b)) (q (w 0x1944272877f163f 0x1dfc2c683270726 0xf2c210458d89ca 0x10e41ca83930706) (w 0x13943bf858d0af6 0x194646282488b1b 0x155c4f5819d0a4d 0x16341ee83930a76)))))) (q (q (q (q (q (w 0xdf447d458d89ca 0x13942108a0c918b 0x16343bf8395118a 0x2f9e1be8556918b) (w 0x196c23484710c45 0x23e446c8a6f089e 0x28341ff855b0d8a 0x144c5f3838307a2)) (q (w 0x1ddc3bf877913d6 0x1e1c1c285290efa 0x14fc528822b0a82 0x231424784e50b1a) (w 0x832234c393072a 0x16362bb82910396 0x97c13080a50b7d 0x18ac12282d905aa))) (q (q (w 0xc2c2ce86ef0c2a 0x1dc410689e705ea 0x1dbc0e681cb0ee6 0x1e1c0f881ab0efa) (w 0x16fc07587328b7f 0x144c2b2800715e6 0xb042be829d109a 0x163415d877f0022)) (q (w 0x139423485110346 0x15dc21c85928b1b 0x2e4c104864f0b7f 0x139428881e30b1a) (w 0x14422c6c469109a 0x126c14a46238c9e 0x188a327c1a30392 0x2d3a311c4e508d2)))) (q (q (q (w 0xb410182ef05e6 0x18ac122824905aa 0x98c2ae86d10c2a 0x279c5ae80770e26) (w 0x188c18582930ee6 0x15dc13c864f0ee2 0xde41d583b10b26 0x1df43b787870a4e)) (q (w 0x78c0d585130a52 0x1504234884d0a22 0x8dc11882130346 0x163429d83dd0aae) (w 0x21e434b446989ca 0x1894074458d89ba 0x1f7c239873a8c47 0x196e1d585268c9f))) (q (q (w 0xd44185803710a1 0x11b4237874c8ddf 0x231623f873e90f3 0x20b2537c8790ff6) (w 0x1b142ad4b4f8782 0x1b4e36985ac97cf 0x1d22504ca090a05 0x11bc3a54be988de)) (q (w 0x2f465e88a6e97d7 0x1e1a5f6c29905c5 0x2fc63998bef88fe 0x31c5f9c1c705cd) (w 0xd545f88bd114de 0x11fc3da4bd18dde 0x2f461a98bd10e6e 0x2fd60b3800d05cd))))) (q (q (q (q (w 0x2fe60c28bf78172 0x2fca5fdc6250f42 0x2fec31280370172 0x2fee1a9835117a2) (w 0x5ac0c58a910ea1 0x17ac1a6836a97fb 0x10ec15989191726 0x1aa44608bfd0c46)) (q (w 0x7243c085150a0a 0xb9c1c281ab0376 0x30422f82e508c2 0x1e243c3846d0ef2) (w 0x2fec46589050efe 0x11941aa8bd10c4a 0x5417346238616 0x2f4606088cb88c2))) (q (q (w 0xc043c3846d0ef2 0xd2c5c94bfb88ca 0x11a43c24bff869a 0x79c0f182589803) (w 0x139c0df81a883c7 0x12845eb4c0389ee 0xd41234c058952 0x196434b83c911a6)) (q (w 0x2a9c26888eb095e 0x13c42a6886d06de 0xe1c44285610abe 0x196633483f307ea) (w 0x13c41b683870d5d 0x59400581628d5f 0x301e366865890db 0xe8613982750741)))) (q (q (q (w 0x562604c09701dd 0x49c5c64c0b80aa 0x2ace1808ab2824f 0x60a462c46d1189) (w 0x1744284183816e 0x250e0cb8942971b 0x1052506c91b1419 0x11bc556441586e2)) (q (w 0x18a60bd8628955b 0x25720ffc19303fd 0xe2c357495d833e 0x28d62798a348d5f) (w 0x2c22591c4f11645 0xd5444e4b0989e6 0x2b761ac8adc913b 0x2ff200dc47d0035))) (q (q (w 0x5b43b64bfd830a 0x28fe0058a3e981b 0x1282607c40b0545 0x13742814c118952) (w 0x188c19b89f49827 0xbfc17e81a8982b 0x11c0d58258982f 0xdfc27d8a289833)) (q (w 0xbf45204c1b89ee 0xe2c4134c1d85fe 0x30864738970983f 0x308e286889b0a4d) (w 0x168437688c11131 0x1c4c3c387330a26 0x3c02c805d1216 0xd5417382eb0c4a)))))))) (q (q (q (q (q (q (q (w 0x2c12c86ef0c46 0x2c1734c2584b2 0x1e02614c259184f 0x1c4c3c38733176e) (w 0xbac1aa805900ba 0x309412c8c290c4a 0x18dc29c4c258dde 0x14542b484529857)) (q (w 0x18b417d45698716 0xa9c5654c2d8bde 0x1a44424885b14ae 0x209c28a883294af) (w 0x1bbc0e38c24985f 0x1a3452b8b9c984b 0x305426985430a9e 0x14543118337097e))) (q (q (w 0x30c631184d0973b 0x12bc3aa8a9b0f51 0x2e40b14a9b897e 0x1ea45dc81810226) (w 0x12fc2578a9b0eaa 0x168437688c11862 0x1bbc31184ff0a2a 0x30943da830b120a)) (q (w 0x44c5834bb986a6 0x1d543d48181160f 0xdaa619c4bf095e 0x15dc3aa82dd0302) (w 0x139419883370a1a 0x15fc58487b30b62 0x144c28f851d0afa 0x239c42485a10b3e)))) (q (q (q (w 0x188c618868f0d22 0x1ebc3da87a50f16 0xc2c4828c331772 0x30d61a986ef184a) (w 0x21242978b0b1789 0x30de3468691124e 0xdac312873709a2 0x22ac198830f066a)) (q (w 0x1e2c3118a4912e2 0xd4c2a187b50f56 0xc2c61289050302 0x241461986230dee) (w 0xd4c3778c250616 0x2ea40c18716861f 0xc3c3aa8c1502f2 0x241461a87b10a86))) (q (q (w 0x30941a98bb90616 0x3540328128861f 0x309418787b680cb 0x83429d412986a6) (w 0x1bde2fe81b4861f 0xbdc2a78b9d0bde 0x1d5439b8c1505f2 0xd440b58181030a)) (q (w 0x1edc3d287ab0f16 0x1ed418589050252 0x140a5cec353184a 0x188c52b85ef0dee) (w 0x1e943d5878b06a2 0x21042a787b50a2a 0x239c2d782a70d1a 0xcc42a18c310d1e))))) (q (q (q (q (w 0x30cc3d78b9d06d6 0xc2c48287b705d6 0x4a41a986ef184a 0x140c58686488def) (w 0x161437b81d303ae 0x24844738ad90b5e 0x1a34349868f1082 0x1eac2a685431862)) (q (w 0x24143db8c330f4a 0x1ed428a86ef0616 0x1ebc5ce836b0662 0x4a41758c2506a6) (w 0x188c3d7851513e2 0x24143db8c330f6a 0xd4c3778c250616 0xbec1c2801a8def))) (q (q (w 0x18643168b1104d2 0x2c242f787b3072e 0x166c0eb82a70afe 0x150c2a787b10ac2) (w 0x1e2c3d6835113e2 0x24843da87a50f56 0x134434888490d26 0x1bbc3db8c330dee)) (q (w 0xd4c18589050252 0xdaa00dc623184a 0x16bc198833715d2 0x1a3c473801b0b2e) (w 0xbac3db8c3309a2 0x309448287b50252 0x1bbc31183530616 0x23dc112820c8037)))) (q (q (q (w 0x180c26f856d0f66 0x1ec418682a50b7a 0xc2c4bb854f0b5e 0x13fc1a987ab0f16) (w 0x6c12e855f0a82 0x24cc1a985970f6e 0x248434788e70d1a 0x147c31184d10d26)) (q (w 0x167c58487b68253 0x1e2c28f851d0252 0x1a4442483530f4a 0x134434989210abe) (w 0x4a600d825d0c46 0x1ed2186c6b10a45 0x1eda094c3530252 0xe1428743519536))) (q (q (w 0x1e9c39b817b1366 0xb9c05086710172 0x188c60e827703be 0x1bbc00d830b120a) (w 0x187a316c3530e2e 0xd4431681a31866 0x241400d86ef0252 0x4a628983530616)) (q (w 0x6c1a8c25d0ac1 0x1edc61985350252 0xc2c48286ef0c46 0x188c57f412986a6) (w 0x1edc619801b04ba 0x1454377830b120a 0xd4c09487af0f6a 0x6ac0e489128253)))))) (q (q (q (q (q (w 0x2e4c17e825d05ce 0x6c094826d04d6 0x1e021a9c6ef06aa 0x14d61c2838b1216) (w 0x2d243c0838b06a5 0x9b41358b9305fa 0x1bbc1aa801b0252 0x5ec05e873286a7)) (q (w 0x1c4c37786231366 0xd5400d812904e2 0x251c2b6461f8142 0x9e414789330f0a) (w 0x158417184db0d8a 0x1e0428981c90a22 0x187c1c2838b0a6a 0x2e4c17e825d06a6))) (q (q (w 0x6c094826d04d6 0x1e1a1a9c6ef06aa 0xbf45f945358a2a 0x4a4136826b1726) (w 0x32437783550036 0x1bbc1aa83530ef2 0x14ec1ee855686a7 0x208c28a882e86ab)) (q (w 0x188e40d81a88c3f 0xda4173825102cd 0x4a400d86ef06ca 0x15fc3fe401b86a6) (w 0x30c00d41298ff2 0x22fa00dc6ef06a6 0xd040d4435388fe 0x83c48f462d8686)))) (q (q (q (w 0xbe446846718346 0x1ac606082e485f3 0x139a377c2931291 0x128237bc5bf0386) (w 0x12fc45f4905907a 0x28242d648bf88fe 0x305a489c54309ba 0x15fc40f4a0989ee)) (q (w 0x6a452bc81b102e 0x2ba627b81a89537 0x157257fc28d0351 0x137428a856d1276) (w 0x2abe10b8aae9277 0x18f62f8863d0679 0x2c363a883590ead 0x62c0b58bf115a5))) (q (q (w 0x19a5cec8510072 0x157c36885d5009a 0x6345ce83590e32 0x153c19d821f161a) (w 0x214401c816b0436 0xcf414e8296843f 0x2e5c320832b083e 0x1ef43df8647022a)) (q (w 0x11dc25484af0976 0x226426a846f08fa 0xcc401c816b0036 0xc325cec7c10f76) (w 0x15bc52483970b06 0xffc25484c50dae 0x25d425384a30f92 0x25dc2ad83b504ce))))) (q (q (q (q (w 0x9e43e385430a62 0xcb419581f10416 0x1e3401c816b022a 0x18f21cbc7c30f82) (w 0x25dc2d582670552 0x23d22c1c01b0a86 0xcb44818a31166e 0x1b5e2c187c70416)) (q (w 0x279c1cb87bf095e 0x1f043c6833102d6 0x24843468933124e 0x2e7434788e70d26) (w 0x63438c818b0e72 0x214410f8b0d0072 0xed429887c69207 0xcb425281f10416))) (q (q (w 0x12bc2d487bf022a 0xffc36b83310952 0x1ef423780a908a2 0x249c49088e71206) (w 0x1a34349868f11b2 0x1f0438c8739173a 0x5ac4f387730f1a 0x62c0c6821f0662)) (q (w 0x1b5e4288039161a 0x1dec481c3b5092d 0x9740788115049e 0x1e0c10588a3065a) (w 0x19fc49088e70b06 0x135434686930d1e 0x87c198816b13ce 0xd64389877d0ede)))) (q (q (q (w 0xe4586818d0dae 0xdf41e7424f90a2 0xf7c0a282b3013a 0xcac10582050946) (w 0x12bc3bd8115065a 0x1b5c1ac824f0952 0x279c586818d0316 0x51619888510072)) (q (w 0x93e3bd83590f7d 0x1f2a2c1c4bf0289 0x28c63e486d78afe 0x28c41ac89470f09) (w 0x2e7628a859c9463 0x213432383b90f8d 0x28c42c287c50336 0x87c3e585150a3e))) (q (q (w 0x1e343dd81450672 0x239c2d583850f82 0x156c1cd85130d1e 0x279c1f983b51636) (w 0x23e41fa86931242 0xe40b584d50d1a 0x1c64026858310a2 0x2b3c1344a3186b2)) (q (w 0x2b3e2ad855f03b2 0x9c456785431165 0x1e343e08a3100c2 0x87c5b989e706b2) (w 0x1a4c49081450672 0x214401c816b09aa 0xa443c248b38b06 0x9e426d85eb0ada))))))) (q (q (q (q (q (w 0x82c194853b1146 0x15042a185a50f06 0x1a34499833113ce 0x214401c816b09aa) (w 0x28c6459877f0b06 0x14741fe83b90c8d 0x251c27087830b0a 0x1a7c29a88a30f0e)) (q (w 0x9740ec819b0b8a 0x28c42ad855f0b56 0x22cc3bb876f0efa 0x1a4c347892111ce) (w 0xe40b589e709aa 0x51419c821f10a2 0xd643e341458b06 0x6f412a421f8f06))) (q (q (w 0x160e1b48a2a87fb 0x150c10f88b38416 0x28c6428803913ce 0x2b3e42883690071) (w 0x279a58dc3630071 0x15aa567cacf1456 0x15d22b5c03902d6 0x3cc2e14b73883e)) (q (w 0x5142b540f381ea 0x2144567820b043e 0x2a2429840f593ce 0x274a2b5c6f5124e) (w 0xed43de84a50152 0x24cc4908531072e 0x1a4c13288d9124e 0x2c5426b8ad30d1a)))) (q (q (q (w 0x45438c87390ad6 0x93c1a2818d0316 0x12a425f84af161a 0x28c401c816b01ea) (w 0x2b3c105821f03e2 0x3d63b989e710a2 0x93c1cbc1150945 0x12a425f8b0d095e)) (q (w 0x21445fe8038894b 0x135a2b5c0f506b2 0xe40b589d397e2 0x32c07a835910a2) (w 0x25c41da84a4962b 0x1a3c49388e70a62 0x28c40a28b150d1a 0x2b3c105821f03e2))) (q (q (w 0x3082252c9e710a2 0x15ac586868f097e 0xd6425287330316 0x2b3c105821f01ea) (w 0x21444f38039028a 0x1de4236878681eb 0x119400a8461028b 0x51210fc0f505c2)) (q (w 0x3d410f82e70182 0x51210fc7330c4a 0x189407a821f0d62 0x2f417241458e66) (w 0x87e399862501ea 0x1ddc3c3828709a1 0xa4c3c2877d0ede 0x6c3ba80f5043e))))) (q (q (q (q (w 0xd2457f4145828a 0x96a10fc32f065a 0x2aec3c142e180b2 0x13a43c0853b0a6a) (w 0xa4c0e68231044a 0xc0c17282e715fe 0x62c1b58bfb017a 0x18940a28751068a)) (q (w 0x6c3ba80f50e66 0x19ec4e141458efe 0xcb407881150ef6 0x25dc2af87830a82) (w 0x1a34349867f1242 0x1dc4131817b09aa 0x129600d8775068a 0x15ae139827515fd))) (q (q (w 0x1294389818d06d6 0x1dd407a877f068a 0xa1c269467b8036 0x1ddc3c38bf11387) (w 0x1e14065877d0ede 0x6c3ba80f50526 0x19ec0a2875102ee 0x287411c467b828a)) (q (w 0x1b942b5803d11ce 0x129423f859f0e26 0x1e1c4a38bff15fe 0x19ec17582ff09b2) (w 0x1dd407a82930f0a 0x12960a2877f0036 0x6a417f81c105c5 0x3d419483410686)))) (q (q (q (w 0x12943bf801b0eea 0x11fc45c8a48894b 0x136c377878489b3 0x249c473852f1492) (w 0x1dd407a868d0d1e 0x19ee2a187870036 0x11fc104878309a2 0xbf417f87871726)) (q (w 0x6c3ba81f101ea 0x28762b58a068dcb 0xd143728a3186d6 0x5ec0bb87130ea2) (w 0x6c3ba80f502d6 0x2bfc50346e58efe 0x136c2888780959f 0x4c4a3856d10b6))) (q (q (w 0xb8c173878504f2 0x82456781c1151e 0x1dfc00d877501ea 0x136c4cd4b158f0e) (w 0x136429785ab0f0a 0x212458a87830a86 0x1a44493893311ce 0x134c3c3868d0d1e)) (q (w 0x6c3ba80f517e2 0x136637281f10196 0x144c0e68a050a1d 0x266e42d859b0f02) (w 0x440e08aff05c9 0x140b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,516155),(18,7969898751338826875028),(27,12215115830),(28,102816552321087),(34,53199082463666751791022216),(49,11677450286),(50,3167086949730206889318536343312767618132377617),(63,15089733922307694649371),(74,102816485294234),(102,279256166205636634),(104,486447589735399466),(121,15089733908563597959195),(122,100066162352191),(146,703177750965524787600633831443),(147,100066296061983),(148,1089988765688963158),(162,5829734127827402604568),(167,279256166205571098),(186,414378999171719190),(193,10671562897),(205,14905419600110310195234),(218,1324087980348211239),(219,1324114368627277863),(220,1324114369164148775),(238,127243279689435022388150280),(241,128104850071694),(242,101716571013289),(255,19949416053143706691321866),(256,10994736874783114616842),(257,10994736881380184383498),(271,68915671624569631903293594),(273,986391685037899933),(278,8965959893570219778218),(295,981884784928833599),(323,480499473734255568198226914068165044748317),(324,11289920813158069854226),(325,11289920815357093109778),(337,3357703783264471457818),(341,127006881423459),(342,127243722429311588778786836),(347,102816753819818),(351,16443408573),(361,874016801191291753827765051447),(368,96218677297297),(380,164713282643592123120496281013406914592793),(385,12282306713),(390,2434149150677748454006948261855266),(391,8707921672960638042284),(398,133605831155925),(399,279255615845777434),(424,24697512040),(425,4464634533975779704857),(426,129207784276138),(430,15089720410960399024158),(442,14794739153262386675778),(454,1468229559387750471),(459,990912328102273181),(462,11812593815),(464,819754100107386934),(465,118211527385238),(467,128107534688406),(473,7969930299079226622057),(478,96768768655505),(479,118209916428351),(484,12175328519691929477130),(491,1094503917571219669),(494,129207784546474),(495,111611974123661),(507,3394610782213591580686),(509,1712272),(510,96768768688297),(512,563008783199371296),(514,1053944579131490446),(516,28522119216),(518,6899875013320668069918),(521,12470404365078758055954),(522,282280555275775397087943393298),(523,12470512453668838203410),(535,1044962122311000233),(537,12214255646),(540,133605831123122),(544,30226503189645946853589026),(557,1058470171877269679),(558,972895731106103367),(564,1094503917570736158),(580,14564376728),(581,851280396406726710),(589,8744598960287524306974),(594,52594545757858897123074078),(610,1026942225773822109),(612,14832844956),(613,3023201),(620,455613621865542594387499008025),(623,194620672491619),(624,194621209362531),(625,194621209395299),(627,15705358563),(628,16242229475),(629,16242262243),(653,13208413748962376736809),(657,13282196222757367775272),(658,15638249672),(659,15638003880),(661,69293514628534381390676508779802746962),(666,86868465868830),(680,1630361895557619754),(681,61147003124510512802469198710606200898),(683,15906472108),(692,4464575984983681204246),(693,8412557571359201697937),(705,11745444001),(709,13724918087124272185396),(710,4243233078742872473638),(711,16443654356),(712,16443654324),(713,16443408564),(729,3539006),(730,1751936541212688394),(731,1860046026913366058),(732,1769950939722170378),(733,1787965338231652362),(734,14315123789751604543522),(735,133605830852786),(736,1823994135250616330),(737,1842008533760098314),(738,15089887040847405711394),(739,1053929182612791326),(740,2941239),(741,3514655),(742,3547451),(743,91819959640206),(745,3514641),(746,3547409),(747,2028466291749516060052333485236239),(748,3394610785512663367712),(750,3547417),(752,3547421),(753,3383583),(755,2810143),(757,125356406612143),(758,2351166),(759,14499591230488700059682),(760,14647165183078376472610),(761,14794739135668052885538),(762,14499591248083033849922),(763,15680218901995577753612),(764,1860043276859138070),(765,3186983),(768,3350823),(769,3187043),(770,3186987),(773,3350827),(774,3383599),(775,11474154062865580212238),(776,2482238),(778,3547439),(782,544994931761160209),(783,133056342933609),(785,98967590600824),(786,12416393279),(787,14832607381),(788,4464575987180556722193),(789,3547447),(790,125357010673832),(793,3350841),(794,3121467),(795,22416023566),(797,1693419988129865753),(798,247606446115881701997610811420),(801,3318099),(802,16443482301),(803,14942313105852063088706),(804,282282369181081207639739269186),(805,94905289007684416478355482),(806,1657393390201667677),(807,837753099548024890),(808,12359597778953730048014),(809,15052993570294320398402),(811,1504261106326790231),(812,309517049602583660626455158798),(813,15638077608),(815,23287382030),(816,94905288935628472513347613),(817,1612380482799722594),(819,10551929453568162258970),(820,2744382),(821,3514703),(822,1094478076094881962),(824,1053945129424298158),(826,6174523424),(828,819750799357239312),(829,7160148675660757293087114060447774),(830,3514711),(831,3383643),(832,3416411),(834,3514715),(835,2515266406971510306941989988876316),(837,2842686),(842,68725584150560),(843,3473470),(845,481935743771099198),(848,414381199000584218),(849,1053944579802652841),(850,102816283861146),(851,3416427),(855,36271648796553706417479720),(856,968375087236792473),(857,13651153631026661179442),(858,7895931630504640978999),(860,3481963),(863,1058448728514674830),(865,1053945129088696474),(869,1040456873416392902),(870,68726657892400),(873,1670904189016703036),(874,3416435),(875,819723859510845494),(880,1382641371768307722),(882,423423250617575216097838481433),(883,102816753819802),(884,37783396492986990186651673),(887,1094498966815842487),(888,133605831188693),(889,12359597770156563185678),(891,73450877442072918235619495),(892,22367710486281730232893454),(895,463919145969516558),(896,6174736446),(897,10551816850933027127313),(898,563013732276879420),(899,3440702),(900,93694961032856553415655455),(901,2809918),(902,133602609111139),(1050,1094495120471548102),(1051,13429788191944845393964),(1052,196819561537603),(1053,196819561537571),(1054,125359158403281),(1055,91276186993368266130579473),(1056,3383655),(1057,2941231),(1058,126454038577241),(1059,1035911485299957849),(1060,3449209),(1061,3088753),(1062,1094503917638443206),(1063,1026940026482163865),(1064,102266796490815),(1065,34760011924706101771370518),(1066,544999333566283808),(1067,544992735422513184),(1068,544999332492279840),(1069,1693419988130259032),(1070,8486484160886587252763),(1071,2892063),(1072,13023680556810107011086),(1073,3383358),(1074,2028456387322249135360833805762570),(1075,396364600662482975),(1076,544999332492329016),(1077,22415990798),(1078,10738720922),(1079,5906087968),(1080,36573843430029008950460454),(1081,16443408569),(1082,2892091),(1083,3481959),(1084,10201276503),(1085,3088446),(1086,3088695),(1087,87421443293326),(1088,1026940026280878283),(1089,563008783400697870),(1090,3022910),(1091,3547423),(1092,91277699689437103546294314),(1093,1094477526137757846),(1094,37782879745444551265214478),(1095,1094478076094898346),(1096,3506238),(1097,11179006149439151882254),(1098,8670739917045080899614),(1099,101167351095319),(1100,193519952273425),(1101,127008761258150),(1102,10551947470165694996494),(1103,91277847263391892245962766),(1104,127558852591791),(1105,129205167063215),(1106,968374535870169230),(1107,1094498968695120022),(1108,68726658236478),(1109,14020088512500382261301),(1110,1657391190573965353),(1111,4612231012813084606502),(1112,102266998014131),(1113,129205167055009),(1114,1044962122311065775),(1115,125356742115481),(1116,209463139827744),(1117,968361891486441614),(1118,1612355193965133894),(1119,37783396497471344669335577),(1120,3514721),(1121,3481935),(1122,117657945710681),(1123,3449143),(1124,19260997664),(1125,972895729361543318),(1126,48383477940238),(1127,3416379),(1128,2028448957264014187371642338213922),(1129,3481903),(1130,11585361456711785209882),(1131,3449175),(1132,3383639),(1133,109416789780675346681192522),(1134,279249568330465294),(1135,2810191),(1136,3800425643783286341649),(1137,117659958714422),(1138,2892119),(1139,3416445),(1140,963869287847886934),(1141,14315123807345938333762),(1142,98967590600828),(1143,16309330098),(1144,13023680565607273906190),(1145,986391133402873998),(1146,1062978718233223343),(1147,1094504467595583658),(1148,3383631),(1149,1094503917571113162),(1150,48383209504782),(1151,109407581241358),(1152,27808651554922487624187926),(1153,1558357077675171866),(1154,8412701705241055862938),(1155,30226503176130749723328530),(1156,114852565094403134571905113),(1157,1044962120432017583),(1158,1040432130981970062),(1159,8929260079443331440723),(1160,1612355193964904486),(1161,309520072913346972265690398758),(1162,8633787858466026315806),(1163,8929278060856559296542),(1164,116560246309013),(1165,16309330130),(1166,279240771163570190),(1167,102816619602090),(1168,3481969),(1169,117659421843502),(1170,129206173802669),(1171,3383659),(1172,127005942538390),(1173,101717040799896),(1174,118209245339802),(1175,3449203),(1176,1657391190574424112),(1177,3383667),(1178,486447590608224298),(1179,968361341596418201),(1180,8486484158686758821927),(1181,299616552599068435315392135216),(1182,1855549573910167608),(1183,4746643452676282212101607802732574),(1184,247613398103517356855681761290),(1185,3652689537967054798858),(1186,4464634533975712595993),(1187,86869271273502),(1188,133605830893746),(1189,133602609111123),(1190,299612924825278217823925354518),(1191,1040428282691272873),(1192,121510196510876),(1193,837765196256469035),(1194,990912328639144095),(1195,5829855740959857762334),(1196,13208332681418425950255),(1197,1711436585663037469),(1198,6789163015433742418073),(1199,96216797241383),(1200,12507342870528068485154),(1201,842269349196808334),(1202,96218677321870),(1203,6235720152578331345032),(1204,279256166205636650),(1205,93698170950976262201860146),(1206,127558852821031),(1207,24697512044),(1208,1711436585058926652),(1209,1540287703315832914),(1210,1094495120404332698),(1211,202318528995376),(1212,3449191),(1213,118211594215574),(1214,14430126247),(1215,1026942225639637192),(1216,118211594494102),(1217,120410617782426),(1218,1026942225236975816),(1219,6789122479188201341073),(1220,13872496542762007986201),(1221,1914089222441615402),(1222,3122240455364105195389349438561857214248787978),(1223,2028404386284037923462673126932490),(1224,247615514129579597174357114890),(1225,1094477526070509718),(1226,102815948423322),(1227,1094495120471548054),(1228,1026938926232289433),(1229,930986526882528205913237159966),(1230,1094498968963555482),(1231,4612231017210124419128),(1232,50583440965664),(1233,1526756559844163594),(1234,127005405601934),(1235,562999986703908926),(1236,6715425585332479049791),(1237,279240771163602966),(1238,1053963273782313164),(1239,986391685037965471),(1240,1630371791766306890),(1241,396364600662294550),(1242,3357586677029776121878),(1243,563008783467921468),(1244,19260964896),(1245,3246906197744044687374),(1246,10551803340134145040406),(1247,544992733274832921),(1248,544992183519019033),(1249,170161290366630198820604923972240772694045),(1250,3394610785512663023642),(1251,716156463458951310),(1252,1099011914909311159),(1253,202317388111945),(1254,986376289995956366),(1255,48383478251552),(1256,133604757151925),(1257,1585353940453818398),(1258,1585333595462172697),(1259,12765561280205473407007),(1260,23019094104),(1261,396364600662540310),(1262,3407934),(1263,562998336093945885),(1264,562999987106463776),(1265,3121214),(1266,563013732344234046),(1267,100067236364351),(1268,127558852821191),(1269,15571149026),(1270,544999333499174974),(1271,96768768680081),(1272,59380607975512),(1273,127008023134391),(1274,4612172455569682333725),(1275,25300926568),(1276,59380607828038),(1277,279253966913945622),(1278,4464503913093844582425),(1279,14497276114),(1280,981884786002575423),(1281,15975159621249294188566),(1282,8412557571909225906343),(1283,12349530290),(1284,124806986391724),(1285,3394597274164025098262),(1286,133605831114962),(1287,8966176092744169717970),(1288,100617260703910),(1289,563013732344234072),(1290,414379550068752406),(1291,15503999081),(1292,563013732344332380),(1293,1058466873409683661),(1294,8412557571909225947281),(1295,846817485871673480282282582086),(1296,50582501195790),(1297,134704604553426),(1298,129207784677578),(1299,1089990971020861590),(1300,1062978719844090060),(1301,11812593834),(1302,1540278906819895321),(1303,4612208486567603830816),(1304,68915708536079875419930769),(1305,87971601760401),(1306,309517956149306867213540851746),(1307,202318528995432),(1308,120960976511003),(1309,118761684885527),(1310,12765709898993713274909),(1311,14430126223),(1312,810743601982406702),(1313,127008760471591),(1314,127008090284185),(1315,104580791318338377941213266),(1316,14020088512500852416604),(1317,4612231017211466842174),(1318,1693555778151940137),(1319,134704402981042),(1320,1094504467595583690),(1321,6420192083717357158428),(1322,1666456664482406450),(1323,16242221173),(1324,183624683593798),(1325,15090940893057291403282),(1326,118207567044679),(1327,87971601793169),(1328,14021182889409393819693),(1329,1630361895557636173),(1330,113643639274789055085912152),(1331,222108463186019),(1332,63144374267366975972841018894749884426),(1333,133605361385687),(1334,127008023134361),(1335,14362542169),(1336,62871706699349633019265160),(1337,8966180598543021744346),(1338,118211594469399),(1339,127008090284182),(1340,133053592027315),(1341,1089973926376063130),(1342,3394480150333721100310),(1343,6369280803736156874078513518837819),(1344,833232459302371390),(1345,129205167038618),(1346,202318528970829),(1347,916142128071780891859564265587),(1348,120960977158219),(1349,111838699131638170830815314),(1350,1053963273782263962),(1351,1094477526137757862),(1352,193522435358749),(1353,123315045737121698873409602),(1354,127008090284191),(1355,118761685827743),(1356,6774587281134452704859812604198978),(1357,1089970077414260853),(1358,1089973376687194255),(1359,1089998115900416159),(1360,1504321037227180175),(1361,12323397936965664063638),(1362,127008090284215),(1363,193522435809365),(1364,8929215044004330766538),(1365,8929070911221921120426),(1366,47833453682713),(1367,2028392006581302911773276692037642),(1368,522480785270915134),(1369,101716369547318),(1370,12618090917005437370455),(1371,87971601760283),(1372,4243215057748501389374),(1373,563008784273473624),(1374,127005942538393),(1375,4966563854),(1376,8412701700842472407194),(1377,127005942538418),(1378,53199119357155448965939336),(1379,9003105606939157643476),(1380,133603213639863),(1381,282282369181081190045405478946),(1382,1058470170803519662),(1383,8412557571909225906344),(1384,193520220741649),(1385,59379533873184),(1386,8412701696994047139994),(1387,13651153627726985224245),(1388,14020088512500852293692),(1389,8597223195222067519686),(1390,10551929453568162258958),(1391,1026942225639629000),(1392,127006881923177),(1393,14564376781),(1394,128107669012692),(1395,103916332564659),(1396,124806650757288),(1397,58829979500558),(1398,59380607942688),(1399,193522167373856),(1400,133055538471123),(1401,1040456873416532166),(1402,3039575),(1403,23690281008),(1404,57180510617632),(1405,12618090910408166268950),(1406,202318260527152),(1407,8412557571359201657000),(1408,4612208484366701297693),(1409,25569361968),(1410,1058448728716075162),(1411,986388934446801053),(1412,309521584144417456451582492706),(1413,1693419986250702873),(1414,819742004069523484),(1415,28790456352),(1416,8966176092744169619654),(1417,8375664079363223412878),(1419,711654505246343185),(1420,121501940957216),(1421,103916399673407),(1422,4612231004014239809561),(1423,601709891897330404602477609114),(1424,37782879880552540019073050),(1425,309521583849251543470790049826),(1426,68725382823965),(1427,122105197404643204859756578),(1428,819742553490006070),(1429,486447590205276202),(1430,4612167954170957496352),(1431,1558304301117038618),(1432,96218408689806),(1433,68725584363582),(1434,13651113095330338922551),(1435,24698003504),(1436,100061799997494),(1437,118761685827751),(1438,15975159617400802197518),(1439,96218408820878),(1440,1089990971020722319),(1441,14020088509751536091181),(1442,1094498968963571890),(1443,8966135553749580988598),(1444,1040432681274695830),(1445,118208238706830),(1446,837748699420827695),(1447,128651182694475),(1448,1878064824006098994),(1449,15975159617400802197542),(1450,93695994050526330485137446),(1451,13060772240176380764199),(1452,1058470171944501402),(1453,1058470169796755610),(1454,15503999119),(1455,128108541436054),(1456,127008760971415),(1457,101167352037535),(1458,133055739773139),(1459,11142585555746422120490),(1460,11585118260682304167978),(1461,1711436585663029308),(1462,13651113095330943262770),(1463,86871082655759),(1464,183625354764302),(1465,1099011914909573335),(1466,279249017567961110),(1467,12617969311018801094687),(1468,62871706577752443885592712),(1469,1585335794216992797),(1470,409868250168664090),(1471,1089968428347703312),(1472,1089970077414260850),(1473,837768498281513018),(1474,96218006151318),(1475,96218006151321),(1476,1035914781552861214),(1477,981871587366625310),(1478,837769597994262591),(1479,56523923687580202316316702),(1480,133055739748507),(1481,810742502202261534),(1482,309521584107551004197323767858),(1483,990912328639144093),(1484,1094503917571063974),(1485,1094503917638443174),(1486,1693419988130259000),(1487,121510666354899),(1488,128657559011482),(1489,96217939001494),(1490,15638143144),(1491,8966086009753686999195),(1493,837755302798901281),(1494,15638143161),(1495,85772108242972),(1496,119856968712281),(1497,102260554547225),(1498,56524034363536096271450254),(1499,544992183518961681),(1501,8486340027009632518200),(1502,101716034052246),(1503,6863008549519725232191),(1504,986406528444915871),(1505,224308023312483),(1506,282281160255261575416230772770),(1507,183625623232582),(1508,968370137890807953),(1509,37783396492987537794793497),(1510,13355929156955920621615),(1511,118209245347999),(1512,972895729361543321),(1513,73147945028897312072712335),(1514,986391685037899935),(1515,14631010397),(1516,981871588574732318),(1517,8929278042715825545322),(1518,963870387493060671),(1519,34760011924705548324511766),(1520,100066228953135),(1521,1094503917571219657),(1522,8486321992267675230262),(1523,27649736808),(1524,1053925882802675799),(1525,1089954680358510679),(1526,8929061902373466046630),(1527,86867391528985),(1528,86871619870750),(1529,101167352111254),(1530,828762947488833686),(1531,828762947488833689),(1532,101167351980185),(1534,1585355589789130782),(1535,851272699154243614),(1536,1058472916629209118),(1537,8634098642579275219111),(1538,115459191160925),(1539,37782178881761390253957134),(1540,65288783476248604570755208),(1541,10551816859179431485462),(1542,85770228736031),(1543,34759975017706602023329818),(1544,120410617364573),(1545,13208386729564038815782),(1547,125356742205612),(1548,96768767614991),(1549,15772459226),(1550,833266548055834670),(1551,126452159406151),(1553,127008760987814),(1555,101167352037519),(1556,828762948562706598),(1557,1504332033686257678),(1558,247605237042488134778759692312),(1559,15436054633),(1561,6752292044732422135854),(1563,32245729223884262799930292821476816203740468232217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571129,get4 s2571129 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571129 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13660a284d90949 0x824269867b0f05 0xbfc3c38b9308fe 0x7c437284d905fa) (w 0x6c3ba80f5094a 0x19ec26944a5828a 0x5140f8878708fe 0x1dd415b8b8e828b)) (q (w 0x132c4bb44d98036 0x79426c825d09aa 0x5162528783028a 0x13a448680471441) (w 0x23d429d83b5045a 0xadc0f28b930936 0x1dd407a81450416 0x24320a2c4a50036))) (q (q (w 0x8b42748b490016 0x1dd4105849b0a76 0x247c5c9422d8036 0x1dd410580f5045a) (w 0x143a24dc4a50036 0x13a40f3804711fe 0x6ec547825504b6 0x82c11683550936)) (q (w 0x129400d877501ea 0x145449a4145828a 0x126e3c18543122e 0x13ac611893f0f01) (w 0xca416e888f05d6 0x1dd417e8b930686 0x10442da44d98036 0x251c4fb859c8823)))) (q (q (q (w 0x1454274853b0a82 0x1e043c2878709fe 0x24cc2b684db1846 0x251c5f8859f0dc6) (w 0xca413c82dd09b2 0x1e143c3862505d6 0xbf45c98343111e 0x2a4a26cc01b0eea)) (q (w 0x16142c384a50b8a 0x1684585851d0f12 0x1df43b787770b3e 0x2fc4109873305d6) (w 0x1e1c00d8775040a 0xe5c3a8467b8c4a 0x12bc25f83b50ef6 0x150c25285310952))) (q (q (w 0x1b9600d87750f12 0x1e0c33d86e3124e 0x13640f882050412 0x6c3ba82fd1726) (w 0x118c1d2897e89b3 0x161c468467b88be 0x63425f875091ff 0x24d62398afa921b)) (q (w 0x143a26cc2ff09b1 0x216249fc4e7072a 0xd9c01c4a8f88fe 0x136600d877509b2) (w 0x309a549c0f50f11 0x281c5494b15801a 0x17ac12a4ba989b2 0x1dd4549828d0efe))))) (q (q (q (q (w 0x24ea5dccba90036 0x14542814bfb8a86 0x245c2b686d910ee 0x72457f8781045a) (w 0x251c5dc81ab0376 0x9e43c384d90efe 0x2a4c5d482930f0a 0x2a4a0ddc01b0eea)) (q (w 0x12fc56c422d8382 0x136c2b689330dea 0x1e1c00d877516b6 0x1d443c289470f12) (w 0x157411f86e496b7 0x150c3b8850d0a26 0x24842b689170f02 0x1bd437e89271266))) (q (q (w 0x1e0c27585430b5a 0x251c57f822d16b6 0x6ec1a283430f12 0x9e414983230f0a) (w 0x6c3ba877f1752 0x244a0ddc3311526 0xca2116c57f0a2a 0x8fe00d87750376)) (q (w 0x2484372ca370f11 0x1e0c48b856d0db2 0x2a4c0dd888f0f0a 0x8fc13c801b0eea) (w 0x8c429d423f8a6a 0x2ff45f8423186aa 0x216c118836b1227 0x1b3c36488c11092)))) (q (q (q (w 0x13fc274878709b2 0x1dd454981bb111e 0x1b3e3c4823f0036 0x157448bc2630e25) (w 0x12942a08771121a 0x13641b5853b1456 0x1e2436783510376 0x223c27f84e9047e)) (q (w 0x6c3ba8a930376 0x2d84173423f8a6a 0x1e0426c81cd094b 0x266a29aca93047e) (w 0x2a4c26c80bd17e2 0x1b8c0e682e70d9f 0x14d426d856d1266 0x8fc3c0832904f2))) (q (q (w 0x223c3c2878709b2 0x6c3ba8a930376 0x6ec4478785128e 0x6ee00d87751526) (w 0x304211fc3b5094d 0x734611453587fe 0x1e1c24d8781121b 0x2bfc54184eb0f12)) (q (w 0x6ec19381f10efe 0x1dd45498ba90526 0x17ac614449b8036 0x70414684d90efe) (w 0x1dd45498ba90936 0x24cc543499b8036 0x1b3c3a8877b0dc6 0xb9c25484bf095e)))))) (q (q (q (q (q (w 0x251c3c3816b028a 0xc8426c836b0f12 0x2ea40e082930f0a 0x83c00d87751526) (w 0x126c0ce81bb1336 0x1dc45f888e0828b 0x1dfc2b587131336 0x3243bc80a10606)) (q (w 0xb9c009850f0f02 0x2a4c5d481c109b2 0x5140f3801b0eea 0x70c57f41458936) (w 0x2b620ddc2e505ce 0x252c2d741c193c6 0x1a1437a849b892a 0x253a26cc89110c6))) (q (q (w 0xe2c28346cf84da 0x156c58485ae91c3 0x1c0436286f508f6 0x1e043c3851510c6) (w 0xcc40a2876f0eee 0xd0c1a08b93039e 0xd143a88789097e 0x1e1423487829297)) (q (w 0x11a44db8782929f 0x1e1a4cdc4bf028a 0x252c4cd87850382 0x1d441988145097e) (w 0x1b3a4a5c789068a 0x11c42cd499b8416 0x2532238ca351646 0x253617a84730156)))) (q (q (q (w 0x15b24f1c28305ad 0x79457446d38da6 0x4c0dd41e5856e 0x70c286851103d6) (w 0x6c01c873a96b7 0x2ee63a281a89753 0x16fa608c8130351 0x1e8a60ac2ff15d2)) (q (w 0x200a3d1c0630036 0xd5c3dc4c2189ba 0x2ac5ef4c258036 0x2cc053873e97bf) (w 0x1ee40fd87c6984f 0x5e40bb870e9853 0x30d602181469863 0x1f425aac01b16a9))) (q (q (w 0x30e639d87750152 0x309c39c80a90f79 0x30ee23f84d0984f 0x14c261ec80f0351) (w 0x2d4c2d94c3f876a 0x1f2c0d9882496a7 0x260c33d84a09883 0x6c34b467b883e)) (q (w 0x311605982d89887 0x332623c2eb06d5 0x82444740cd8036 0xd7c17e8c151893) (w 0x313602a82489897 0x82c19483611455 0x5a41b38b14989f 0xba2628c0c310da))))) (q (q (q (q (w 0x2ef606182e5177a 0x16b2502ca0505cd 0x1a7c2be85c50a9e 0x314e26d84e30aee) (w 0xc5c18c80310401 0xfac2ab4c558036 0x74c153819a98af 0x10fc2c74c5989ea)) (q (w 0x4f401f84c698b7 0xd6c0a24c5d8282 0x31862a18bcc98bf 0x318e19482dd04a9) (w 0x962632c2930af1 0x12c0ab4c67837a 0x31ae3778ac898d3 0x279243dc87b0b39))) (q (q (w 0x161c5654c6d8a82 0x16c410e8acb8afe 0x12dc3234c6f8b5e 0x8241818ace98e3) (w 0x1fea567c7f30a76 0x31ce34b892115fa 0x11d423d857f0c91 0x1f42324c5a10b3a)) (q (w 0xdac14f8345062e 0x29bc23d818b146a 0x168c29d89ed03e2 0x12dc3ae855b0a82) (w 0x136c3c88c6f097e 0x239c2d985cd0fee 0x75c175825d13ba 0x1a5c4908a850c92)))) (q (q (q (w 0x14543fe87071092 0x31cc3f187f10ff6 0x11d423d864698eb 0x86c0cd8acb13da) (w 0x19240eb8c75054a 0x24844248c73150a 0x1fc43f186970e0e 0x1ff43fd85150f22)) (q (w 0x82c1188a2a9597 0x15f44e4812898eb 0xbac5fc8a6e98ef 0x1fec28a859d10b6) (w 0x1fbc583875c98f3 0x1344583c4af097e 0x1c7c0c38183118a 0x2484460856104c6))) (q (q (w 0x31dc63c86eb0dda 0x31d43d38bdd18be 0x1f443fd85150ffa 0x136c3fb8acb0036) (w 0x2b2e16a87bc8dd7 0x1ff261fc1f1187d 0x14543758c799152 0x61401c4c7b8ff6)) (q (w 0x31f663b8a6f01ea 0x1ef407a86b50071 0x6c3e882eb1592 0x31f42d04c7f8ffa) (w 0x6c3e887fb0b3a 0x31fc4fb8c7d8ffa 0x31ec3fe85430a2a 0x1fec37584dd0ff2))))))) (q (q (q (q (q (q (w 0xb410146eb89b6 0x31ee362897693ef 0x31fe25d84b70ca5 0x320610981f106a9) (w 0x922641cc55062e 0x135a4fbc24513ee 0x12ec6384c8588f6 0x1444007825898e3)) (q (w 0x1bac3fa84db0392 0x322634e84e0990f 0x2f162bf85871789 0x724611819d16b5) (w 0x6e60dc82449917 0x4542518c3f0659 0x32366388c88987f 0x321a521ca430489))) (q (q (w 0x136c0e48c2304da 0x308a643c6eb0fea 0x1922647c50d03c6 0x1342648c5630a9a) (w 0x324e63889099212 0x1fe462983350b89 0xb545aa827904f6 0x144c28f850d0356)) (q (w 0x1e4426f8c910d3e 0x16cc31587f509b6 0x218c36286e30dea 0x1f8c3f886eb0ff6) (w 0x1ef44bb8c958ffa 0x1ff443186c5190e 0x14ec5e28c6c990f 0x18040dc81f103e6)))) (q (q (q (w 0x1a7c28e851f18e2 0x137c6488c950d3a 0x234c26d87910fee 0x218c36286e31886) (w 0x1f8c3f886eb0ff6 0x31b664387a70ffa 0x150c0fd8a430ab9 0x234c64387a718da)) (q (w 0x1bac3fa84db1886 0x290e43186c50ffa 0x153c2d685970ac5 0xbbc2e24563866a) (w 0x2d845a44c6d85e6 0x22b42e24c878392 0x7c429d85411156 0x1e9c25281ab048a))) (q (q (w 0x1ef462188d3190e 0x137c34f856318da 0x136c3c887f10fee 0x1fec3fe86eb0fea) (w 0xbac43186f50d8a 0x218c36289771486 0x285c64845638ffa 0x1f8c43186c50dc6)) (q (w 0x1bac3fa84db0fe2 0x1ff2521c7fb0ffa 0x153c6364c918d9a 0x129428987bd0aba) (w 0x136c3c887f10a1a 0x1fec3fe86eb0fea 0x32044fb4c9585d6 0x32540d58611048a))))) (q (q (q (q (w 0x1e9c30588630d8a 0x137c5218c750d3e 0x158c3e88c910fee 0x16aa2b1c6eb09b6) (w 0x2a143244a4398e2 0x13442ca89e48c93 0x192428e855918e2 0x1fc43f184df0d3a)) (q (w 0x158c3fd87fd0dd6 0x218c37186c50d1a 0x144c0e5850c8c93 0x1fd426d864918f2) (w 0xc045654c818dd6 0x63c0cd836b0542 0x16b45378c710662 0x2f1438f886913ca))) (q (q (w 0x32043d3825f04c6 0x147428f850d0356 0x16cc3158c790a26 0x1fc43f186490a86) (w 0x1bac3fa84db0f22 0x158c12e87fb0ffa 0x4a2324c8630dea 0x16b413c828318a6)) (q (w 0x31b410d854f1906 0x16cc3de85cd05de 0x8ec63a8c870fa2 0x1fd426d87910fe2) (w 0x218c37a87fb0ffa 0x158c32481d705d6 0x137c34f860b0fee 0x11ec2cd4acb8dd6)))) (q (q (q (w 0x31bc2ac8c5398e2 0x15042d64c6f9156 0x1cfc63787d1159e 0x17143de82a505ee) (w 0x1e9c12f8c6d178a 0x137c34e869f1596 0x1e443f887e30fee 0x1fec3fe86eb09b6)) (q (w 0xbac43186f50dc6 0x2b2e2b1864903ae 0x2c9a567ca370ff9 0x27942d68c710436) (w 0x165e0eb851d0b2e 0x1f8c5658543159e 0x1fec3fe87910fe2 0x192443186f50d8a))) (q (q (w 0xbf40dd45638ac6 0x8245ad80c311d2 0x1fd426d87f30a76 0x2f7400d87d10dd6) (w 0x19262b187a718be 0x136c63e884b0ac1 0x2c0c2d5484b8ac6 0x2c0e28e8c711597)) (q (w 0x31dc32485411096 0x1f8c63a8bdd0ff6 0x6c3e884db0fe2 0x137c34e87f70ac6) (w 0x18945fb484b8dd6 0x1bec424859f14de 0x1c7c0c38b070b56 0x317c3fe884b04c6)))))) (q (q (q (q (q (w 0x1fec63b86490a82 0x1fdc63a8bdd0f4e 0x136c2b1801b0fa2 0x212462985aa9097) (w 0x158436386c911ce 0x1a743fe87f10fc6 0x19242a086eb09be 0x31d45ee87fb18ee)) (q (w 0x158c00d87d10fee 0x1fc43f18b0309b6 0x1bac26f869d0ffa 0x1fec63b86490a82) (w 0x1f443fb8c7517ba 0x192626d85630036 0xdac05c83430375 0x1c7c17b81870e7e))) (q (q (w 0x98412f82630b8a 0x212c175864904ba 0x1e9c5ee8c5f0ff6 0x1fdc26f8c750d3e) (w 0x136c3c887f30fe2 0x6c3e886eb0fea 0x187438f40b98ac6 0xe40c281870e7e)) (q (w 0x192600d87d101ea 0x2b2a363c62517f1 0x187438f8187160e 0x1e9c62f86c70e7e) (w 0x1fcc3248c8b18ee 0x1f4437587f509b6 0x150c3fd85630036 0x2f12324c7fd0172)))) (q (q (q (w 0x1c7c547826704ca 0x1ad40c281870e7e 0x1ef407a803902d6 0x6c3e887910fe2) (w 0x230426842658ff6 0x61c5838a128d93 0x98c363871f118a 0x322c63b87a718be)) (q (w 0x2e42a1864904ca 0x1bac3fa84db0fe6 0x1ff42b1801b0fa2 0x3c0f140b98ff6) (w 0x22d40e485111846 0x15762d2855c84cb 0x6e62de85fb0371 0x16963fc81291669))) (q (q (w 0x5922fdc1150eb9 0x6d4281464980b6 0x12c433a41b58a2a 0x16de2db86e29097) (w 0x277245ac33106d5 0x1ae42974a138daa 0x150c0f88b2a9597 0x2c1e28a84089607)) (q (w 0xfc2593c4af09a9 0x142c29c8385076a 0x15842af85130a82 0x1fd434b89211186) (w 0x1ff436687f718e6 0x2cd636687f69657 0x72417184751501 0x1ef413c827f146a))))) (q (q (q (q (w 0x29342d2856d0a3a 0x1b5442485610abe 0x1a5c4ee87071242 0x1fe409488a30fa2) (w 0x2e43c887e309ca 0x2cd459587fb0ffa 0x12dc2684a818ffa 0x15842af8b2308ea)) (q (w 0x1a5c44889211182 0x1fec3fe87910fc6 0x9b413588e9053a 0xa444744a819502) (w 0xd84136826b0652 0x210428181ab04aa 0x1f4410585610d8a 0x13a428a8b071886))) (q (q (w 0x2cac54087f509ce 0x323a540c7fb0172 0x2cae0e58b0796ba 0xb8c12a8207182d) (w 0x15b43de82790392 0x4a44ee86d50b4a 0x1f4459584e50ff2 0x1fec05c87f31146)) (q (w 0xe322d2ca8104ba 0xfd41c6c5c30caa 0x1ef416a82d90106 0x95c0d581c9008e) (w 0x147401a81f104aa 0x2b3c4d8852f0b2e 0x248446186b911ce 0x16cc34b89dd0c56)))) (q (q (q (w 0x1f8c2d287f70a86 0x1ff405c87910fe2 0x13fc540825d0ff6 0xbbc30081b48b2f) (w 0x167423a8a350ca6 0x156c1c48b0913da 0x2a1445e850303a2 0x1c1c49088771092)) (q (w 0x1e443f887e30d2e 0x2a0411d87fd0172 0x1fec2cb87f50a2a 0x14342898560836b) (w 0x7c459b853a8b2f 0x18542cb81ab048a 0x1e9c34b89210b66 0x23142cf45a5836a))) (q (q (w 0x195617182eb0602 0x147451a847509a1 0x2a062b0855f149a 0x157c54084b71645) (w 0x1e443f1827d0ac2 0x212434b89210ffa 0x15b444888c10e0e 0x4a44ee86d50ff2)) (q (w 0x59a540c0b90ff6 0x1c7c3bc81870186 0x924023804f00aa 0x2a043de86550356) (w 0x1fe4094856d04f2 0x1fec05c85a509ca 0x277436a85b30c2a 0x6d43d387071092)))))))) (q (q (q (q (q (q (q (w 0x2b6c1d8807a8b4b 0x1de428586cb030e 0xfc40238055070a 0x156a567c7f307e6) (w 0xed429c8541142e 0x1a5c4618921159e 0x1e9c2d282630e3e 0x11ec51a4a17836a)) (q (w 0x16742cd829f08ea 0x25842094acf8ab2 0x16b425784b70542 0x15b40458acf13ca) (w 0x13943fc81291562 0x1694130825f142e 0x1c1c36a88e71092 0x1e443f887e313ba))) (q (q (w 0x1e9c3fd87fd0172 0x90461545a5836a 0x140c2ad85610a82 0x1a5c49088c310ee) (w 0x14540da87a70172 0x31b432949618ff6 0x25864b087f4942f 0x28d43e882a5062d)) (q (w 0x195456784750526 0xe2458489ed0b3a 0x1ef457e823d0ab6 0x140c0d581b3035e) (w 0x248443b8849117a 0x16cc34b87070b9a 0x1ff405c87910fc6 0x1fec28a81b50f4e)))) (q (q (q (w 0xe263fa896109d2 0x12fc3ae45a58b4a 0x2586198834512e2 0x12bc25f85fb0fdd) (w 0xcb445489090bf7 0x14bc3e881f112c2 0x1ae447388c118c2 0x150c34b89dd1122)) (q (w 0x1e9c3fd87fd0172 0x7c45b34ab1836a 0x169412e82310b2e 0x16cc30a8ab10fee) (w 0x6d43d386971242 0x15406187788b2f 0x195417281ab0492 0x2a042b687bd04f2))) (q (q (w 0x2c242cb84e50ff2 0x15842af851f0a3a 0x1ff405c87910fc6 0x16941b2825d0ff6) (w 0x16cc30a8ab10fee 0x277436a86971242 0x6d43d387071092 0x6d655887f70712)) (q (w 0x1bd45f3851d1925 0xe24455819a8713 0x1aec49388c10dea 0xe2612f854318c2) (w 0x165e58a81c704b1 0x2ba22d2c293189d 0x13a4451899b04d6 0x160c01c891f0b4a))))) (q (q (q (q (w 0x222a2d2c20b18ea 0x222e1498c4b0186 0x21b2540c1771601 0x1d74558c1110302) (w 0x222c0948a81159f 0x317c363873f118a 0x1f442d287a717ba 0x222e3fd81b50036)) (q (w 0x1d7446284bf1659 0xe40b58181030a 0x2a0600d87d101ea 0xd841a18c0304a9) (w 0xa4c48f888f0b7e 0x16c42fd832a923f 0x14bc49386f512c2 0x2e4149891f03e2))) (q (q (w 0x2a042a1801b0fa2 0x6d43fd888b0fee 0x21240d586548bf7 0x1fd437d8279045a) (w 0x4a413285ad0da6 0x2e42fd87f909d6 0x222c3fb8a810a86 0x27d2116c1b50ff6)) (q (w 0x1cfc4628acf02ee 0x8b43d38c5f0d8e 0x222c3fb85431502 0x6d400d87d10ff6) (w 0x2edc2bf8c36845b 0x2264547833b0672 0x1cfc46281f10a86 0x1fdc3fd871f0eba)))) (q (q (q (w 0x6040c286b50b06 0xe42d2816b030e 0x1fc43de8bdd01ea 0x6d400d87d10f22) (w 0xb8a2c1c7fd045a 0x81460b85fb838e 0x6c3e887f30652 0x1ff41168331036a)) (q (w 0x7c456546558b06 0x17ac2b68a2b0db2 0xa4c14687f90252 0x1fdc2a1865504f2) (w 0x2e43f985a50ff6 0x1ff40da801b0fa2 0x2ef42c146558b06 0x6d432a87a718be))) (q (q (w 0x15ac0c3836a8d6b 0x22642cf871f05d6 0x1b6c49988c10dc6 0xa4c3fc81290ada) (w 0x29bc3fd86b504f2 0x1e9c62f86c70e7e 0x8b419885830caa 0x6d400d87d10ffa)) (q (w 0x16d205cc7f30172 0x28448e4129820a 0x160e07b875c845b 0x19562a18acb1885) (w 0x10e62bd84390841 0x1d7435ac4bf0ce9 0x239c340849a8d8f 0x1b4e4908c428937)))))) (q (q (q (q (q (w 0x12fc18c8b0f0c71 0x18e600d833701ee 0x1c0a36cca6f10d1 0x6c42546db8bda) (w 0xbcc0d682d48df7 0x92c0a982da8e7f 0x2f3438685ac8f23 0x4a608081288e1b)) (q (w 0x1e4419a81ad0b7a 0x185418f831716d2 0x6c2d985cd0c56 0x1ef605685b48f4f) (w 0x7cc0fc81ad131d 0x1fce23d84d08fe3 0x1fee00d81fb12d1 0x1ca425c2611611))) (q (q (w 0x180c26f488b800a 0x16042b648998b7a 0x231634e819b09be 0x1de248fc0510b81) (w 0x42424d4961984e 0x6c08488d5095e 0x23560fd83168937 0x19524b4c39d1691)) (q (w 0x15431b4a8189ba 0x2a3e02783f28c6f 0x2b3e4ee86a70a65 0x6c4314adb89ba) (w 0x6ac05082e69603 0x1db2587c24b02b2 0xa2a596c7690afe 0x12bc404428b8dc2)))) (q (q (q (w 0x218426b46e19066 0x16ec2ef810e90c3 0xdb41b88454821f 0x90412c8062966b) (w 0x90612e80470356 0x21e0ca80870515 0x14f2145c4af0b5d 0x82c1704b378aaa)) (q (w 0xe1c23589b285c3 0x2cde1048b3696b7 0x3d454983590f99 0x19ac22683f49527) (w 0x2d9e448886f123a 0x2b4251ec40b1479 0x92a5b4c4bf050e 0x1543b94bb780aa))) (q (q (w 0x309c055873297bb 0x2a46054bf78896 0x221644285609807 0x237260bc04b0491) (w 0x246c40b48dd8366 0x30ae027872a9237 0x1ea43d98ab50f5d 0x1354265855a986f)) (q (w 0x2bde57b84d48997 0x312e39784af0e41 0x194a5eccbd90f11 0x1fa225cc4bd0972) (w 0x12f61b887e50d36 0x19460d9865116e1 0x2fb2627c2790199 0x13c42cd4c538386))))) (q (q (q (q (w 0x2cc3df4c6f89ea 0x12b433a4c738fde 0x31e601e814298ef 0x3b263ec02700e5) (w 0x4243dc4c8188ca 0x321e04b80e49907 0x92a4a9c9531055 0x176c05a48439086)) (q (w 0x176e308824a816b 0x332307c60f05b5 0x177c08640cd8506 0xfa403a410d8b76) (w 0x18461c588bc8bbf 0x2e4a645c2910655 0x15c2647c349068e 0x2342648c2830816))) (q (q (w 0x23463ff87930fca 0x325641684af1009 0x126264bc4e51451 0x1d621e3c107078e) (w 0x6cc6094c9982da 0x1b1e36387fc9937 0x1c4264ec46d10d1 0x245a64fc16d02e6)) (q (w 0x1854443824902ae 0x303660687889943 0x328e0cf81a304ed 0x2c5e64f8b170e25) (w 0x1e2264fc0550ee9 0x30943d14ca592ee 0x614654c039194f 0x13ec0d44cab93ce)))) (q (q (q (w 0x26f60b689bc995b 0x1cc1ec802907f1 0x3dc388402980f2 0x1f4203cc2630e36) (w 0x13745e645838b06 0x1c3c1398bb8995f 0x1cc2658c17302e2 0x1d42659c17102da)) (q (w 0x32d6659873302ee 0x32de40481090fbd 0x6a265cc8010351 0x5ec3884cbb8e4a) (w 0x20ca618cc310e62 0x1cea65ec74f08fe 0x12fc3b54bb39766 0x13542578cbc997f))) (q (q (w 0x1d3c23787fc9983 0x32fe65f88329987 0x1de2660ccc109ad 0x1dea38fc71f18d2) (w 0x31a6078811502ae 0x33160b9817b0e65 0x331438981710e1d 0x33260278720998f)) (q (w 0x1c8466482630491 0xb7616e8c229997 0x1d04666c4af0e9d 0x1c04667cc4b02f6) (w 0xfca669ca6f19a3 0x201a664c4971992 0x1d7c4058793050e 0x27266ac7e51012))))))) (q (q (q (q (q (q (w 0x335e09e8143088a 0x63466cc27306d5 0x33761a58b8099b7 0x337e2b08b230abd) (w 0x33861a6834b1971 0x218662f8b6f10c1 0x31aa200c2630801 0xd0c6244ce389ca)) (q (w 0x70c27284a499cb 0x129c2b98a24894b 0x25ec1734ce78946 0xc7618e8a0c92f7) (w 0x223602582631119 0x33066608bb109ad 0x202a66dc34d19b5 0x1f4a674c7e10212))) (q (q (w 0x2842675c7e1095e 0x305237bc19f0dee 0x33945648a1185fa 0x7344c94c158526) (w 0x16fc2738ce58192 0xa4c60a8671036a 0x12fc07b8b2099db 0x20cc31c876a9643)) (q (w 0x317c6264cef8fbe 0x33c602a88cc989b 0x20cc396888d1055 0x7ec4164cf38fbe) (w 0x254c5404cf58fc2 0x20cc41788251056 0x5c443749538fbe 0x21ba67ccc5f19ef)))) (q (q (q (w 0x67c6294cfb98be 0x1c6c2a18cae98a7 0x32be394872b0e5e 0x203a67ec4f90a15) (w 0x188c57f8a9b10b6 0x6341b54cff851a 0x21ac2304d01868a 0x154681c0a110d7)) (q (w 0x29bc232817116ea 0x317c448866b0196 0x218c49e4cf999f2 0x118c1d2848c927b) (w 0x145449e43a588be 0x341e0c681409a0b 0x1c0432a851d1919 0x11a43c181fb1152))) (q (q (w 0x1df43bb8c5f09fe 0x11a62b287870f12 0x1c0443185a317cd 0x1e025f3c51513da) (w 0x1dd43c38be708d2 0x11a667c8c5f0f12 0xdaa16ec2dd1291 0x166c5ff8b2312de)) (q (w 0x12dc36286e318a6 0x1c0443182eb05ee 0x11a43c28947133e 0x32d43c38be70f02) (w 0x32c62f8cfb02d6 0x33e43c4876f0eee 0x2e4a234ccf917de 0x21ba4a4ca07051e))))) (q (q (q (q (w 0x33e40658c5f17e2 0xdac2b58ac292df 0x32d466283450e26 0x1dfc065896f02d6) (w 0x27b2065c46919f2 0x1e045f78787128e 0x317c56487850196 0x1e0a065ccf908d2)) (q (w 0x338c44784db1606 0x317c4cf87850dde 0x2e4c1a182eb0f12 0x11fc23482ff05fa) (w 0x25be67c80cb0f0e 0x1bbe62484e70ddd 0x11fc4b7899f0f0a 0xbfc5c987870686))) (q (q (w 0x1e2406582eb05fa 0x32e2348cf918be 0x11a65dc834b1969 0x12c26b826311e1) (w 0x25be272890c91e3 0x2b0e5dc828f140d 0x2c84387873119b6 0x317c4b78749111a)) (q (w 0x2c0e065874f0e76 0x6341b583310ff5 0x1d24446870f04ea 0x9e431c8731094a) (w 0x317c58181c305c6 0x1296065873b0e9e 0x6ac122860d18f5 0x1d2412e82e303f6)))) (q (q (q (w 0x2ee44b7836b051e 0x1cec3a78c5f08d2 0x32d466d816b0196 0x1836106835488d3) (w 0x1fec3a4496f89ca 0xdac13c833112de 0x11a40e1827505c6 0x5cc65a870f19b6)) (q (w 0x8ec39d84a502d6 0x223439244698196 0x2e0c4768c110352 0xb9c0d588f0894b) (w 0x1c32392c04b045a 0x1fec37a86a704f2 0xdac198886313ba 0x23c61a7836a8e1b))) (q (q (w 0x1c7a234cabd08d1 0x23122c1cc5f0b06 0x664455827f0a86 0x31c4318819985f6) (w 0x1b542cd851d0a3e 0x277438086e30dea 0x1d342bf899f10c6 0x1cf439d874f0e96)) (q (w 0x26aa318c7430e6a 0x1b407880e50142 0xc3a38fc1470282 0xd344b7cae9195a) (w 0x2af43184b038696 0xb1462f80cb09fe 0x2c94397446988d2 0x2c5c392c7250e22)))))) (q (q (q (q (q (w 0x1b1466f4b2598be 0x23125f7c863096e 0x12c587427f84fe 0x233c3254b0f82e6) (w 0x2a9453745e58bca 0x11a655e846908ca 0x2462325ccbf0ce9 0x1ac422f80e90876)) (q (w 0x22343874c498182 0x314e39d874f0e92 0x313263dc25d06d5 0xb9c0ab81ab00f2) (w 0x1a640508615110e 0x158203cc4d710c2 0x1b14430c51504c6 0x1d34387874710c6))) (q (q (w 0x25ea626c0cb18be 0x2f9c397497b8182 0x21bc0b987270e5a 0x2d9a646c46918be) (w 0x11b439681730096 0x8c42b9897b0172 0x2c0c1b58277044a 0xc0c0c5823b140e)) (q (w 0x11a46268c5f191a 0x317c5b7807896cf 0x6d203ccb67162e 0x9e4677846d17a2) (w 0x1e4646c465140e 0x313462f8b67162e 0x894118407988d2 0x2c0e581836b04ee)))) (q (q (q (w 0xd540d581f1176d 0x2c0c0cf819d17da 0x13a46268b250316 0x1e462f85b30c2a) (w 0x192a592c23b08d2 0x317c58b858308da 0x1cb40f88b0e8b07 0x2e40ce846d06aa)) (q (w 0x2f442c1818b1606 0x172c30a8b2508ca 0x1e427488910b66 0x11a46268c5f0476) (w 0x160e5b7824680f3 0x17cc1ba854f1395 0x16142c382fb0c5e 0x2a14371885b127a))) (q (q (w 0xbee43186c50a2a 0x1d042328a6b14dd 0xdac198849b05f6 0x63456181cf04ea) (w 0x1cd43a182c519b6 0x16cc2e689dd0e7a 0x26f21bac74d0e8e 0x32cc3988639112e)) (q (w 0x156c2a0830e8c5f 0x336c1ba84e90a2a 0x224436285cb0c5e 0x1d3c3a6874710c6) (w 0x32c62f823b0e76 0x25ba187c07908d2 0xc0c1baca07051e 0x1454442463999b6))))) (q (q (q (q (w 0x18e611d8638912f 0x25be3b5816d19dd 0x5b46068be70ec9 0x281c13c896f19f6) (w 0x11a403c8c5f0c72 0x9d447849bd861e 0xa2478c19f033a 0xa61198925162a)) (q (w 0x25ec05c846d1379 0x89c11a853b0ae6 0x9e4139896f06d6 0x18e44788a0706ea) (w 0x1e4187818f0476 0xdd614c8a068467 0x7c430a8055048d 0x97411889258b66))) (q (q (w 0x281c1ba82b106d6 0xc3c0c7823309d2 0x1e603c846918be 0x32c03c8c5f18a5) (w 0x150c13a870c8467 0x336c0c68ac3061f 0x1d3c39d8c5f0466 0x8ce06580790e92)) (q (w 0x1cc431780f70bc9 0x8cc540874a8bcb 0x1d243a381fb0bca 0x1e4065873b0e9e) (w 0x2234393423388d2 0x17963ec88271042 0x1cbc39485431261 0x218c36288610c5f)))) (q (q (q (w 0xd341b5825d0bca 0x281c14784a519e6 0x1fec39444a58316 0x12c116470d8e36) (w 0x77c31782e702e6 0x8b643186c504ba 0xdac19888610e19 0x9e443186c5045a)) (q (w 0x12942f286f719e6 0x31ec498422d8316 0x218c3fd86c50662 0x2e0c476880f0a86) (w 0xa3c31181a91822 0xc0c252ca0704f2 0x317c0c5822d19b6 0x8b6119807908d2))) (q (q (w 0x8cc62f8c8d0e49 0x1c3611685e5962e 0x209c4108b210ec9 0x323443747258fb2) (w 0x223662f822d0466 0x5b43b387fb0eb1 0x9cc1b58331111a 0x23c45038279094a)) (q (w 0x317c116870d031e 0x8b6119807908d2 0x129641389771041 0x1c3612e88630d8a) (w 0x11942368bd10171 0x1c7e58c871e911b 0xc7a4bdc54317b5 0x16cc30a889f029a))))))))) (q (q (q (q (q (q (q (q (w 0x25ec4168cf50fc2 0x223438f893110b6 0x254c12e82770e1a 0x68c1a5809706d6) (w 0x8ec503837504f2 0x218c37186c50316 0x20842bf8b6a8e1b 0x20c238fc8271046)) (q (w 0x20ec28182fb0ace 0x1c1c4bc851510b6 0x114443186e318de 0x1ac405080b9166a) (w 0x224433e82c505ca 0x254c446871f0532 0x6ac0ef836b0662 0x1c340cf81cf17da))) (q (q (w 0x8ec0c588630dea 0x11a403c80cb18be 0x179414cc22d0466 0x1c9412e889685f7) (w 0x9e4158836b12de 0xbec0c78a0706ea 0x317c119822d0532 0x1cca03cc46900f2)) (q (w 0x8b603c80cb157a 0x18e44a4830f0f05 0x1b14430871319b6 0x317c0c5878710c6) (w 0x1dd43c480cb0e66 0x8ce03c822d0f02 0x2524139802906d5 0x25c4389878311e2)))) (q (q (q (w 0x1b1437a8bfd10c2 0xcdc3c388630d1a 0x317c1198751097e 0x1dd43c480cb0e66) (w 0xa603c822d0f02 0x1e1c4a3888d13d9 0xa43c280cb0e66 0x1e4116878118be)) (q (w 0x22ac1c481b88053 0x185436286f5115a 0x150c63086bd124e 0x136c272874903f6) (w 0x317c16284ff05ba 0x1d3439e87350e86 0xbfc17e8bb90426 0xa4180873b0e9e))) (q (q (w 0x740ee40798196 0x17440cd81af04c2 0x16742fa86470b0e 0x11d423d8861150a) (w 0x1c1c49e86c50dc6 0x1e43a3851510c6 0x1cd43a182eb18be 0x2ee4109874d0e7a)) (q (w 0xc043a782ff05fa 0x28d200ec0cb0052 0x7042d68c7104fe 0x1b5443186f50afe) (w 0x28d4521407993ba 0x150c03c41af8336 0x147c0d783331156 0x1b8c37a859d0a2a))))) (q (q (q (q (w 0x267c431847508f6 0x317c00e874b0afe 0x1cf439a874305d6 0xbf45dc82130e9a) (w 0xc0439d874f05fe 0x2be200ec0cb0052 0x21843c3402984c6 0x6be065874c80f3)) (q (w 0x13520dcc54313c9 0xc0455e41dd997e 0x6ac60b872c845b 0x2f450382e70ad6) (w 0xd140c5836b04ba 0x18540ee881b0602 0x6bc43185b30d1a 0x34020d7c01d18be))) (q (q (w 0x1dac3968233943a 0x5cc3a683011036 0x7406581af02da 0x31a40f8821e835f) (w 0x317c0258b27161e 0x6ec00882e284ff 0x340414cccdb0ad6 0x9fe3a2827f0e1e)) (q (w 0x158c205840f021d 0x15b42b780c900a2 0x28413c891d1356 0x6740e181bb05c6) (w 0x1d1439a830b04fe 0x218c346811d0e7a 0x16cc30a88910b96 0x2b243a589dd0daa)))) (q (q (q (w 0x15fc0658c5f003a 0x32c00e8ac90e96 0x33b443c89a08377 0x70e00e8c5f0476) (w 0x6ec13fc6b50e61 0x32c3a781af18be 0x2184119870e8377 0x7462f88630d8a)) (q (w 0x8ce06587470e8a 0x6bc62f81bb04fe 0x1cc20ddc0cb0e9e 0x12bc25f8741022a) (w 0x1d3c14981c30656 0xbf417f8bb90686 0x70e00e80cb0376 0x1b6413fc4651549))) (q (q (w 0x1d2c2bf82b1933e 0x1d3c0d78c5f0386 0x70e06581bb05d6 0x1bbc3a5857f10f5) (w 0x70c3a3851505f7 0xbf417f8bb90686 0x7462f81bb05d6 0x6ee065874f035e)) (q (w 0x7344c9800b1115 0x1bdc6588bb9007a 0x5ac1498ce30ce2 0x70e65981730e1e) (w 0xa661a2829906d5 0x15fc14c82eb0561 0x1d3c3a281c30e96 0x32cc0b581730e1e)))))) (q (q (q (q (q (w 0xbfc17d8bb88387 0x145411982eb05fa 0x32cc1a281c30e8e 0x317c11d874f0376) (w 0x6ee0d7801d0196 0x6ea0e1c4bf0ec5 0x70c5244233845a 0x2e044768c110352)) (q (w 0xac631787268387 0xbee07881570096 0x6a2187c893048d 0x11b436343758ec6) (w 0x2894554438990de 0x2b22207c37d0796 0x82413b44698602 0x62c1b545638462))) (q (q (w 0x11944654567868a 0xe261c4886f0182 0x13a418085630ace 0xbec10f45d18606) (w 0x97413b81a5044a 0xe2411d83010ace 0x172c43186c50602 0x8cc23485d11122)) (q (w 0x317c00e81af0376 0x87e0dd83030476 0x33fc05e801f1901 0x9de0c7830119b6) (w 0x11942368c490dd5 0x2a6c67f880f0ada 0xc04139856b1702 0xbee1468279031e)))) (q (q (q (w 0xdac1a1832106a9 0x13a4180827705f6 0x2db44074277831e 0x15ac5c08a9b1822) (w 0xa3413c8d0119b6 0xbec1a1836a8643 0xa3413b83210386 0x70e0c78301140e)) (q (w 0x11942368c490369 0x70c13a856710de 0x1bd436a821f031e 0xc0443189dd0dc6) (w 0x317c00e81bb08d2 0x33620dac1af0466 0xc0c2b141c38686 0x8b427487270c5e))) (q (q (w 0x159c12e88630d8a 0x5cc1808c5f162e 0x6bc0dd81b508d2 0xd4210fc23b003a) (w 0x218c28a8d010d8a 0x281c57f880f0ec6 0x740b581c318be 0x5b410f82330606)) (q (w 0x6bc0dd8301036a 0x218455e8780835f 0x1c4c3c388630d8a 0x32c399830118be) (w 0x252c51841b5835e 0x6d4180877f031e 0x32c00e81af0e66 0x32f425f8bae803b))))) (q (q (q (q (w 0x1a34618886f09aa 0x150c30e40cb90c6 0x6d65f487f6835f 0x1f420ddccd310dd) (w 0x6ba10fc73b08de 0x1c6c3ed87df04c6 0x8b63f081af8e76 0x218438742338036)) (q (w 0x674306427788fe 0x2fd217dc1811606 0x740c083038186 0xc84618886e8643) (w 0x330443a866086a3 0xb944cb82791762 0x2ebc5d98a6f018e 0x741a88465197a))) (q (q (w 0x2132190c3211862 0x14543ec84e513d2 0x6bc0bd80290a26 0x1f8438d87df1766) (w 0x6be190801b0e76 0x21ba190c0c717e9 0x2a7c00e435182f6 0x18c2234c1af0713)) (q (w 0x1c9a2b1c17b10c2 0x29bc26b8563195e 0x60417d832112a6 0x2484274801d058a) (w 0x218c34686970d72 0xbee0d7823b08d2 0x21bc32582771089 0x1a5c49082fb1862)))) (q (q (q (w 0x2a7c3ec427788d2 0x2ecc0bd80290a2a 0x6c39d871b0fbe 0x6be00e81af04ee) (w 0x2d8a13bcbd70e01 0x30c51942fb839a 0x6bc2b1c18708d3 0x6be00e8bf9003a)) (q (w 0x8ce1198a6f0375 0x2eea16ec4e505b9 0x8cc16e81bb0036 0x21ba119c2eb14de) (w 0xefc230846519a2 0x59c089800f0466 0x740c080c302c6 0x8ce0d782ff0602))) (q (q (w 0x8b42b5c01b10dd 0x1746537886e845b 0xd9c0d745e59862 0x29bc16e822c8c1b) (w 0xc041198c3105fe 0x2e9c4f9422d835e 0x7411680c702c6 0x28fa116c60d0466)) (q (w 0x59c08c82dd883e 0x6c2f280c702c6 0x8cc306822d1776 0x6bc18082eb003a) (w 0x22fa116c01d0ac6 0x1f743ef87590afe 0x8ce00d873b0fc2 0x604175816b0196))))))) (q (q (q (q (q (q (w 0x6bc180822d003a 0xe2611683888197 0x18360638a9d02cd 0x30c0b181130375) (w 0x29bc5dd801b0bca 0x7406583890c1a 0x8b40d7830105d6 0x6c5d582328197)) (q (w 0x742b180ca835f 0x188c54d83528197 0x8dc62b41bb9772 0x8ce0c88c58845b) (w 0xc6211bc2c517ed 0x6c18d43198036 0xc5e00d83168637 0x227a1aec01b06b9))) (q (q (w 0x203c2f543898036 0xc36278830c8ac7 0x26fa2f2c193155d 0x65c5e2460d82f6) (w 0x18c60ca87f08c3b 0xc7a31cc35711b9 0x6544c7431f8036 0x53e00d814e8c97)) (q (w 0x29fa307c3570c1d 0x6c60346618036 0x1af61ad87908d63 0x3352363cc5f1941) (w 0x13942ba46d98ffe 0x1c360c288ba8dd7 0x311238fc1811399 0x6c4f1472586b2)))) (q (q (q (w 0x1cfe1ab873e8f23 0x2352384c3590e11 0x13d430e47f18036 0x21d61ad8c028c3b) (w 0x194243dc35b16e9 0x2f4c0b3465186ae 0xd8c195488b82c6 0xd9c14982e502ba)) (q (w 0x224e628801c911b 0x108c21b837d1519 0x100441444239742 0x271420588310e56) (w 0x29bc43784d30db2 0x6140c3816b0172 0x45c5eb888d01e2 0x740c080cb1126))) (q (q (w 0x19fc48186d88803 0x13a4346886f0a7e 0x29bc19382fb09a6 0x45c5eb840105ca) (w 0x5ac44980f102ba 0x32c44681850302 0x2da441442fb803a 0x1d9c3cc8811105a)) (q (w 0xdc459787291056 0x1a3436c867f138a 0x3c408b8bd709ae 0xbea200ca6f10de) (w 0x7418182fb86ce 0x223608b886c8607 0x1006618840110d9 0xd140b182df0655))))) (q (q (q (q (w 0xc0420082df8222 0x7406582fb0606 0x100617d801d08d2 0x15542ad83b30705) (w 0x694104853d0a82 0x3c66481bb076a 0x11240b383fb0006 0x30c47c867f1242)) (q (w 0x1a3434984270136 0x132443684d301e2 0xbac16f8c3117ae 0xc04537848905fe) (w 0x223418182fd0b22 0x32c200801d05f6 0x26e00e82fb08d2 0x7404d82931779))) (q (q (w 0x2c54452409b8196 0x31c08b8a268377 0xd9c06382e70376 0x222c04d80cb003a) (w 0x7404d80c70196 0xd0c0e686ee8377 0xa4c4c982e51422 0x32c04d80c70376)) (q (w 0x8ac0d4409b803a 0x1c6c0bd873a818f 0x1a0436a852a8197 0x8ae08a86a48377) (w 0xb7e0fd82630e51 0xb9649e899f185d 0xbee1a183410c45 0xc0e1a183411701)))) (q (q (q (w 0xdaa111c3450445 0x100665183b38696 0x114c57d838b1005 0x112611a8354884f) (w 0x11a646c89350f51 0x207c40b8bfb101d 0x204c13c8aff14ae 0x724611448995fe)) (q (w 0x207e23687d08a57 0x16de2a184dd0b6d 0x15fc42d85f90dc5 0x1f743ec8c3908e6) (w 0x1f7c39d87d10fc2 0xd0c10583548bf3 0xd041a18a408fa3 0x11b43fe488b8f46))) (q (q (w 0x210433182e29127 0x16fa331c6c504f2 0x227e14984e70ce2 0x30f2452c2630e4d) (w 0x22b654d859d0a2a 0x150c49d86631261 0x1f642bf84dd0a2a 0x6c3f087dd0fb6)) (q (w 0x1e24026872e8cc7 0x1584425855a917f 0x145441c883b0b3a 0x212e20f849e9073) (w 0x27b246ac09b0f6d 0x23763c38781028a 0xc5a308c4dd0c21 0x952478c33103e2)))))) (q (q (q (q (q (w 0x11b431142118422 0x207c3ef490391d2 0x24d62588808903f 0x1ecc28a857f10a9) (w 0x26c49187b50f5e 0x294a49dc16b11aa 0x5ac50c8855097e 0x14542bf85431293)) (q (w 0x1ed43d787b30f62 0x28124a9c8d50136 0x1cdc29d80c10412 0x21544a4847f0a82) (w 0x15fc3d6836702d6 0x1ed43d787b30a2a 0x13a449d89530136 0x270c3aa493b91aa))) (q (q (w 0x1eac0b581811866 0x270a4a4c7a50f16 0x7342874953897e 0x21545568513070a) (w 0x254c3aa818b0e6e 0x1ecc2bf89490ee2 0x18c3d5878b0f4a 0x2e404d89230f6a)) (q (w 0x73649d816b11aa 0xd9c494c0c91251 0xd9c564893b039a 0x23644468c36839b) (w 0x25260b984d69277 0x159a4a9c16d12a5 0x5c439b8301143a 0x254c3aa885512df)))) (q (q (q (w 0x24ec3b889490e2e 0x216c37186ed1182 0x2e40e687af0a2a 0x1e2c3d687ab1246) (w 0x1ecc2bf80630f4a 0x216e46a809b0f6a 0x102c49981bb1515 0x1ea434f868d0d1e)) (q (w 0x30cc446835d09a2 0x2e446a82c50292 0x6ee27f80630f66 0x216456982eb18f5) (w 0xbfc486435d82e6 0x150c1ae87170532 0x15fc3d684eb0f62 0x1ecc4a98755068a))) (q (q (w 0x18c3d5878b0f4a 0x100c591490d8f6a 0x100e05482f708a2 0x23642018abd0e6d) (w 0x216442a868d05d6 0x1e2c0b9894906ba 0x11a21aec57f0f4a 0x2a0c37180a9022a)) (q (w 0xc0460e859f0e6e 0xd7438b829905d6 0x254c3aa8345121a 0x15fc42d81bb0ee2) (w 0x1eb43c587a50f66 0x248c3da80630f56 0x73446a80b90136 0x6ee1df83208153))))) (q (q (q (q (w 0x252442a896f0e2d 0x254c37687551182 0x1e2c3d687ab0b36 0x1ecc2bf80630f4a) (w 0xa663da87af0a2a 0x1cdc06083011195 0x1dc414c846508fe 0x26c3da80630376)) (q (w 0x30605481cd11aa 0x12a42578a870f51 0x1b8c0b883531266 0xbac180859f0e6e) (w 0x254c3aa83451252 0x15fc3d2878b0f56 0x6ec3b888d50f66 0x26c3da827f00c6))) (q (q (w 0x2a60e680a90182 0x66a060cc15113d 0x16842c3851d1926 0x1bd439b8b0b0b3e) (w 0xbac18088491182 0xdac35b86bb124e 0x84c0f882250a5e 0x29042a1888f09b6)) (q (w 0x19c43d8888b0b7e 0x1e940608ce30dee 0x248c3da87ab0f16 0xa4c0e688d50136) (w 0x30405441bb8152 0x2a605481bb19ca 0x1e8a060c27506d5 0x2372054c0a90136)))) (q (q (q (w 0x1e1c3c2894708da 0xda41b385968377 0x2bfc244881a839b 0x974135826d05c6) (w 0xdaa13fc39d038e 0x9fc3e8820b0462 0x2fcc05484e9039a 0x16dc45641cd8152)) (q (w 0x188c6088c3d11da 0x318c0f882051702 0xd9417f835f1146 0x2a40e682eb05fa) (w 0xd7c3778a10839b 0x7360e682931592 0xb8c4b4828d0bd5 0x814631427f8392))) (q (q (w 0x9fc1b2835f1412 0x2a40e6826509ee 0x6c33187de839b 0x11b44a482b084ff) (w 0x20cc4bb882a851b 0x5c4662870e8533 0x17e4537801b10de 0x9c406181bb017a)) (q (w 0xac605c81cd0152 0x2304490828d0531 0x6ec13f88910d2e 0x944126816706aa) (w 0x9ac1b4825d05ce 0x13a40e680a904e2 0x12920ddc0b90562 0x1a5c490829915fa)))))))) (q (q (q (q (q (q (w 0x324173427f84fe 0x97413f8231049a 0x2a40e681bb09d2 0x14542048c428377) (w 0xa3c5c185630c46 0x17ec136826b04ba 0x6ee0dd80a9039a 0x1184126c46510dd)) (q (w 0x2a40dd859684ff 0xa36236886e8377 0x2be214cc9ed0ec9 0x331c537890b0a26) (w 0x2a7c55e80c90026 0xa3c138825d039a 0x25a45a484f70bd6 0x2a40e4826505c6))) (q (q (w 0x331c2e840c98376 0x3c1ce827f0036 0x2eec00d805d198e 0xd940e3825900b2) (w 0xc0417581cd0152 0x29bc42b41bb8192 0x242c2b9851313e6 0x17400782e9198e)) (q (w 0xc04175839d00b2 0x282410384eb04b2 0x14ac1b281c904aa 0x32417f80a90376) (w 0x1f7c32a882a84cb 0x7c410382651066 0x14ac12a84db1412 0x73405481bb0392)))) (q (q (q (w 0x32606482ff06ca 0x1de03d813500ed 0x4d63cc87e91469 0xa2a0ddc05b138d) (w 0x214a0e4c4af1172 0x117c05c41cd8962 0x95a132c46508da 0x10f44ff42318462)) (q (w 0xa2e597878284ff 0x131a147c4dd0aa1 0x33f457942b18de2 0xb9e1ff86b285c7) (w 0x1e4211bc23712c1 0x261451242e990fa 0x4d217ec6f1141a 0x31451941358a86))) (q (q (w 0xc86006850e85ff 0xd4e1be841d1359 0x39c07682b9013d 0x20b4597880a86bb) (w 0x102617a87488807 0x11a6007800b08c1 0x12263bd869b0f05 0x1a2c252c1090929)) (q (w 0x2cbc18989708963 0x1ae434286f50a62 0x6c621889110c6 0x1362295c3c10a86) (w 0x131a26cc01b189e 0x1cba2cbc37706f2 0x6cc2ed45b7951e 0x13941f382b08ba3))))) (q (q (q (q (w 0x3fc26c42b194e6 0x2ec55040ff866e 0x20ac61d87490e1a 0x2244460866b0a56) (w 0x15410044d98036 0x214305831f02b6 0xcd420a86530116 0x126c23a83c3076e)) (q (w 0x1fcc08489d7094a 0x204441587830e02 0x230425e84d90a56 0x224444385cd0d02) (w 0x159422585b313ba 0x22a225ec4a90036 0x136638081b90b2a 0x12a425e8809100a))) (q (q (w 0x1fcc58444bd8036 0x14aa2edc7970a57 0xdbc2ed85151076 0x14ae4ff83ff0926) (w 0xb622edc8450e01 0x2f9a2fcc2f30362 0x14ac2ed85f91652 0x16cc31585b10b5e)) (q (w 0x23044ee88e70d02 0x6c38389791122 0x14f2295c0bb0142 0x335c0d1805d041a) (w 0x58c05d852b0662 0x324185818102ca 0x124c1da849501e2 0x277434089ff07fe)))) (q (q (q (w 0x11d4483452b8036 0x1e043b78be70fe6 0xf9c1f4852b0efa 0x125424984c70216) (w 0x27fc1ff8437094a 0x277434084c90952 0x12f415888911182 0x11f4483452b8036)) (q (w 0x2a8c05d874d08ee 0x124c3c380f10216 0x27fc1ff84a5092a 0x14ac38088190f3a) (w 0x277444886810cd6 0x1672085c01b0952 0x2c2451a85af054a 0x180c271850303a2))) (q (q (w 0x1fcc2b0847511d6 0x25e45428be70ab6 0x239c46086c50dc6 0x277444888630e0e) (w 0x14a400d85650952 0x14543c987ff0fca 0x202425e82b11006 0xe14155410b8216)) (q (w 0x24845e3852d146e 0x1bd437e88f9124e 0x7461e089710a86 0x592155c8cf0935) (w 0x1a0424a80f108d2 0x6c254818113ba 0x126c25887888937 0x12a426489ff07fe)))))) (q (q (q (q (w 0x42e085880b0036 0x42c232801b0e01 0xf044d8410b8952 0x12961c889988937) (w 0x230441589d50e91 0x27aa258c8910d36 0x293a25ec4f709f2 0x236a149c9c90526)) (q (w 0x6e434d86a70afa 0x1a82295c3c113ba 0x6cc38c45db81e2 0x8140d445f98e4e) (w 0x29c43d45fb8522 0xcb42fd832a8c17 0xef60e583bc8bf7 0x83a331c3ff08b9))) (q (q (w 0x44449b4671807a 0x1bd44848a368d17 0x1aec49388c10d8a 0xe5445046b78a86) (w 0x1bbe0e585108d77 0x309429546f7872a 0x14ae3ed87e10f46 0x1adc4d884db0ded)) (q (w 0x1f6c3f087df0782 0x15cc51f46fd8952 0x7ac1b5812b0656 0x143c293826d03c6) (w 0xd141ca81cb0dee 0x26c29546fd8dfa 0x2fc246452b8f46 0x27fc231843d0e1f)))) (q (q (w 0xffc25485da8e2f 0x176e2cb83950e2e 0x176c19585730d95 0x14ac67289e7068a) (w 0xe5438b84a90216 0x10dc263837f0b2e 0x1bf42958ab10e2e 0x12a408584c90b2e)) (w 0x52b872a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(13,516155),(14,12282216495),(18,7969898751338826875028),(20,468422742912532497),(27,12215115830),(28,102816552321087),(34,53199082463666751791022216),(49,11677450286),(50,3167086949730206889318536343312767618132377617),(59,62871116281940435107168392),(60,13577515263619357720593),(63,15089733922307694649371),(67,34456821090472030252523530),(74,102816485294234),(77,1499183),(84,1499310),(90,14462634693044667080722),(92,1753174),(96,846777896358117521),(99,1067478468093370536),(100,183),(101,837753103238774817),(102,517946946456313882),(104,486447589735399466),(121,15089733908563597959195),(122,100066162352191),(127,8965680620359905665053),(133,1094496220117393467),(134,163425615864568328805763137546),(135,222849156487367541195838472202),(146,703177750965524787600633831443),(147,100066296061983),(148,14351864159359312584731),(154,70726772624412777812230184),(162,10603716638),(167,32989308600346),(186,414378999171719190),(193,10671562897),(204,2476797177598539945268245632101397246910517682602154147864),(205,14905419600110310195234),(215,8929061886978221924408),(218,1053959970750283865),(219,1324114368627277863),(220,563013732277125182),(221,788217356233130129),(224,4612231017210392854588),(225,842274296999182481),(228,4612208486017848016928),(230,34759975017706602023329814),(232,8522958770837281005628),(238,193524516454432),(241,128104850071694),(242,8375664084311025746090),(255,19949416053143706691321866),(256,10994736874783114616842),(257,10994736881380184383498),(264,8633913992795529773222),(271,963872585039945786),(273,120409073991837),(277,120409074057373),(278,1941645),(280,1058470168991449230),(281,1819518574713471015),(283,7896026205551489114135),(287,120410617364555),(288,34088149114895),(294,14563131424),(295,981884784928833599),(306,115458788237401),(315,119857237131326),(319,121510465020114),(323,480499473734255568198226914068165044748317),(324,11289920813158069854226),(325,104580717184511244448808986),(326,66526292459552),(327,13355960682153648021546),(329,1094498968493580471),(332,69518990556991507418038300),(337,3357703783264471457818),(341,126039482375444899532595231),(342,127243722429311588778786836),(344,1094503917571252442),(347,102816753819818),(351,16443408573),(361,874016801191291753827765051447),(366,133605361377423),(367,8633724777281293246507),(368,1058448728514674833),(369,127008761389254),(370,8486047272689130258488),(371,13651540942794041221170),(372,13909362977973501091862),(380,164713282643592123120496281013406914592793),(381,103916399558776),(382,8966176091094768132296),(383,118208238706833),(385,1089975026223218802),(390,297137347494716228791800496162),(391,153519073715405641344901922830),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,133605831155922),(399,32438948806682),(400,127558852591759),(424,48382672576529),(425,1094503367077224661),(426,129207784276138),(430,65289816399338940839149704),(442,810742502202245148),(452,11142315338119512449038),(454,252565762575990229080561827850),(459,990912328102273181),(462,11812593815),(464,819754100107386934),(465,118211527385238),(466,968390482211307670),(467,128107534688406),(473,828761849050955933),(478,127005405601937),(479,118209916428351),(483,12765628834200420605963),(484,12175328519691929477130),(491,1094503917571219669),(494,129207784546474),(495,111611974123661),(507,3394610782213591580686),(509,1712272),(510,96768768688297),(512,6789217066325919375504),(513,12766200861174904094746),(514,1053944579131490446),(516,8633760840166997958711),(518,6899875013320668069918),(519,8929282601847367581901),(520,117572279118532840689778698),(521,12470404365078758055954),(522,282280555275775397087943393298),(523,12470512453668838203410),(529,1089999767382704282),(531,103371644061172647422779414),(535,1044962122311000233),(537,12214255646),(540,1094498968896454834),(544,30226503189645946853589026),(548,1067482319471222954),(557,1058470171877269679),(558,972895731106103367),(564,14497276047),(568,511805451490984385436834557390216818393122),(580,70730203939491268247666718),(581,851280396406726710),(589,1630371791766306907),(594,1026938926232314009),(600,70727768672035413424586784),(604,15052993575241854238749),(606,1892581),(610,1026942225773822109),(612,14832844956),(613,59380607975456),(620,563016481056194622),(623,194620672491619),(624,194621209362531),(625,194621209395299),(627,15705358563),(628,16242229475),(629,16242262243),(653,13208413748962376736809),(657,13282196222757367775272),(658,15638249672),(659,15638003880),(661,73450877658268243022504027),(666,120406858768467),(680,1630361895557619754),(681,61147003124510512802469198710606200898),(683,15906472108),(686,13577366652532061347888),(689,1035926882221416550),(691,842274297200484505),(692,4464575984983681204246),(693,5906063392),(705,91279729200584229332049962),(709,13724918087124272185396),(710,4243233078742872473638),(711,16443654356),(712,16443654324),(713,16443408564),(715,14832845001),(722,129205167054911),(729,3539006),(730,1751936541212688394),(731,1504281448701050927),(732,1769950939722170378),(733,1787965338231652362),(734,14315123789751604543522),(735,133605830852786),(736,1823994135250616330),(737,1842008533760098314),(738,15089887040847405711394),(739,1053929182612791326),(740,2941239),(741,3514655),(742,3547451),(743,91819959640206),(744,3800308532600788828174),(745,3514641),(746,3547409),(747,2028466291749516060052333485236239),(748,3394610785512663367712),(750,3547417),(751,66800826302568819349110920),(752,3547421),(753,3383583),(754,247606446115881703097323814922),(755,2810143),(757,125356406612143),(758,2351166),(759,14499591230488700059682),(760,14647165183078376472610),(761,14794739135668052885538),(762,14499591248083033849922),(763,15680218901995577753612),(764,8486322008206566809616),(765,73450656103665879947215002),(768,3350823),(769,3187043),(770,3186987),(773,247723820176367641),(774,544992733274775569),(775,16624574905800796888285198),(776,13208413755560050876503),(778,3547439),(782,37783396502000237560561704),(783,133056342933609),(785,98967590600824),(786,12416393279),(787,14832607381),(788,4464575987180556722193),(789,3547447),(790,125357010673832),(791,111229809129357253850562576),(792,247607957310063223079140941863),(793,3350841),(794,3121467),(795,183632065323039),(796,463901001410535438),(797,1693419988129865753),(798,247606446115881701997610811420),(801,3318099),(802,16443482301),(803,14942313105852063088706),(804,788217906391629969),(805,247607957310063223078939590666),(806,1657393390201667677),(807,837753099548024890),(808,3800421122591540240398),(809,15052993570294320398402),(810,563008783870550058),(811,1504261106326790231),(812,309517049602583660626455158798),(813,15638077608),(815,23287382030),(816,777500098112323837167787278395),(817,972895727079022663),(819,10551929453568162258970),(820,2744382),(821,3514703),(822,1094478076094881962),(824,8633859946850014077069),(826,6174523424),(828,819750799357239312),(829,8966144560948835467414),(830,3514711),(831,3383643),(832,3416411),(834,3514715),(835,2515266406971510306941989988876316),(837,968376734893449369),(842,68725584150560),(843,3473470),(845,481935743771099198),(848,414381199000584218),(849,1053944579802652841),(850,102816283861146),(851,3416427),(855,36271648796553706417479720),(856,37782178881759740986515470),(857,13651153631026661179442),(858,68723637747741),(859,1634875392333275228),(860,3481963),(861,127558852731055),(862,6288294709540321106910483858055195),(863,1058448728514674830),(865,1053945129088696474),(867,1072103831903888079218748375054),(868,28790456408),(869,1040456873416392902),(870,68726657892400),(871,127005338452137),(873,3022907),(874,3416435),(875,819723859510845494),(876,874058815791048187406661124159),(877,279240771163602961),(880,14630715485),(882,1657411531472437278),(883,102816753819802),(884,37783396492986990186651673),(885,1099011915513651410),(887,127008761233583),(888,133605831188693),(889,12359597770156563185678),(891,127008761372847),(892,22367710486281730232893454),(893,50031738748957),(895,463919145969516558),(896,6174736446),(897,10551816850933027127313),(898,563013732276879420),(899,3440702),(900,11437373169657520209951),(901,2809918),(902,118208171548814),(903,977399330868101271),(907,995413729243365574),(911,120407194837134),(914,11437373169657520111647),(927,11437526291494759424041),(968,11437499272096421175318),(977,12483674158),(979,20771215838525594552040946039781605407),(990,117570471175457090184601610),(1016,11585037196439035723823),(1017,193522167414857),(1021,481918149437308975),(1039,117660227149882),(1050,1094495120471548102),(1051,13429788191944845393964),(1052,7627097243045415205806415356035119),(1053,196819561537571),(1054,125359158403281),(1055,91276186993368266130579473),(1056,3383655),(1057,13245041493941697167374),(1059,1035911485299957849),(1060,3449209),(1061,1094495670428688586),(1062,1094503917638443206),(1063,1026940026482163865),(1064,102266796490815),(1068,544999332492279840),(1070,8486484160886587252763),(1071,2892063),(1072,1657391190238421009),(1073,3383358),(1074,2028456387322249135360833805762570),(1075,396364600662482975),(1076,544999332492329016),(1077,1504321037227180046),(1078,10738720922),(1079,5906087968),(1080,36573843430029008950460454),(1081,16443408569),(1082,10551929449170115747865),(1083,3481959),(1084,10201276503),(1085,25840670990358),(1087,87421443293326),(1088,1026940026280878283),(1089,563008783400697870),(1090,6979829808),(1091,3547423),(1092,91277699689437103546294314),(1094,120409073909919),(1096,3506238),(1097,117656066662489),(1098,8670739917045080899614),(1099,66527366201392),(1100,262474119626695491017844785186),(1101,127008761258150),(1102,10551947470165694996494),(1104,127558852591791),(1105,129205167063215),(1106,1035907085977919535),(1107,1094498968695120022),(1108,68726658236478),(1109,14020088512500382261301),(1111,4612231012813084606502),(1112,102266998014131),(1113,129205167055009),(1114,101166882226237),(1115,125356742115481),(1117,968361891486441614),(1118,1612355193965133894),(1119,86871083286543),(1120,3514721),(1121,3481935),(1122,549957784193497929607120731413282958934050),(1123,3449143),(1124,19260997664),(1126,48383477940238),(1127,3416379),(1128,539769061058762446553242501160),(1129,3481903),(1131,3449175),(1132,3383639),(1135,2810191),(1136,1612345298024849446),(1137,117659958714422),(1138,2892119),(1139,3416445),(1140,963869287847886934),(1141,14315123807345938333762),(1142,98967590600828),(1143,16309330098),(1144,1414234198319259698),(1145,986391133402873998),(1146,1062978718233223343),(1147,1094504467595583658),(1148,3383631),(1149,1094503917571113162),(1150,48383209504782),(1151,170161290407195015609613930756355599433762),(1152,27808651554922487624187926),(1153,963869287847886937),(1154,8412701705241055862938),(1155,30226503176130749723328530),(1156,114860939934234144244834396),(1159,8929260079443331440723),(1160,1612355193964904486),(1161,12987232994301338918942),(1162,8633787858466026315806),(1163,711647909250457630),(1164,116560246309013),(1165,15369650290),(1166,279240771163570190),(1167,122406174417886809864421391),(1168,3481969),(1170,770149624362426399),(1171,3383659),(1173,101717040799896),(1174,118209245339802),(1175,3449203),(1176,1657391190574424112),(1178,119854821253149),(1180,8486484158686758821927),(1182,544992735422562360),(1183,1053969871388991654),(1184,247613398103517356855681761290),(1185,3652689537967054798858),(1186,4464634533975712595993),(1187,86869271273502),(1189,103916399476766),(1190,36573843357957120254591001),(1191,1040418382992457758),(1192,121510196510876),(1194,990912328639144095),(1195,5829855740959857762334),(1196,13208332681418425950255),(1197,1711436585663037469),(1198,6789163015433742418073),(1199,96216797241383),(1201,842269349196808334),(1202,96218677321870),(1203,6235720152578331345032),(1205,93698170950976262201860146),(1206,127558852821031),(1208,1711436585058926652),(1209,1540287703315832914),(1210,1094495120404332698),(1211,202318528995376),(1212,3449191),(1214,14430126247),(1215,1026942225639637192),(1216,118211594494102),(1217,120410617782426),(1219,6789122479188201341073),(1220,13872496542762007986201),(1221,1914089222441615402),(1222,3122240455364105195389349438561857214248787978),(1224,247615514129579597174357114890),(1226,102815948423322),(1227,1094495120471548054),(1228,1026938926232289433),(1229,1058472918575866025),(1230,1094498968963555482),(1231,4612231017210124419128),(1232,50583440965664),(1233,1526756559844163594),(1234,127005405601934),(1235,562999986703908926),(1236,6715425585332479049791),(1237,279240771163602966),(1238,1053963273782313164),(1239,986391685037965471),(1240,1630371791766306890),(1241,396364600662294550),(1242,3357586677029776121878),(1243,563008783467921468),(1244,19260964896),(1245,3246906197744044687374),(1248,544992183519019033),(1252,1099011914909311159),(1253,202317388111945),(1254,986376289995956366),(1255,48383478251552),(1256,133604757151925),(1257,1585353940453818398),(1260,23019094104),(1261,396364600662540310),(1262,3407934),(1263,562998336093945885),(1264,562999987106463776),(1266,563013732344234046),(1267,100067236364351),(1269,15571149026),(1270,544999333499174974),(1271,96768768680081),(1272,59380607975512),(1274,4612172455569682333725),(1275,6126025544605040431963892701560870),(1276,59380607828038),(1277,279253966913945622),(1278,4464503913093844582425),(1279,14497276114),(1280,981884786002575423),(1281,15975159621249294188566),(1285,3394597274164025098262),(1286,133605831114962),(1287,8966176092744169717970),(1289,3039294),(1290,414379550068752406),(1291,20106601885204116591857456178595725346),(1292,563013732344332380),(1293,1058466873409683661),(1295,846817485871673480282282582086),(1296,50582501195790),(1297,134704604553426),(1300,1062978719844090060),(1301,11812593834),(1302,1540278906819895321),(1303,4612208486567603830816),(1305,87971601760401),(1306,309517956149306867213540851746),(1307,202318528995432),(1308,120960976511003),(1309,118761684885527),(1310,104576695600647841765384221),(1311,14430126223),(1314,127008090284185),(1315,104580791318338377941213266),(1316,14020088512500852416604),(1317,4612231017211466842174),(1318,1693555778151940137),(1320,1094504467595583690),(1322,1666456664482406450),(1323,16242221173),(1324,183624683593798),(1325,15090940893057291403282),(1326,118207567044679),(1327,87971601793169),(1328,14021182889409393819693),(1329,1630361895557636173),(1330,113643639274789055085912152),(1331,222108463186019),(1332,63144374267366975972841018894749884426),(1333,133605361385687),(1334,127008023134361),(1335,14362542169),(1336,62871706699349633019265160),(1338,118211594469399),(1339,127008090284182),(1340,133053592027315),(1341,1089973926376063130),(1342,3394480150333721100310),(1345,129205167038618),(1346,202318528970829),(1348,120960977158219),(1352,193522435358749),(1353,12215107647),(1354,127008090284191),(1355,118761685827743),(1356,6774587281134452704859812604198978),(1357,1089970077414260853),(1363,193522435809365),(1365,8929070911221921120426),(1368,12550660253),(1369,101716369547318),(1370,12618090917005437370455),(1371,87971601760283),(1372,4243215057748501389374),(1373,563008784273473624),(1375,4966563854),(1376,8412701700842472407194),(1378,53199119357155448965939336),(1379,9003105606939157643476),(1381,1914089222441812010),(1382,1058470170803519662),(1383,481939041164967978),(1384,193520220741649),(1385,59379533873184),(1386,8412701696994047139994),(1387,13651153627726985224245),(1388,14020088512500852293692),(1389,4243233078743140909098),(1390,10551929453568162258958),(1391,1026942225639629000),(1392,127006881923177),(1393,14564376781),(1394,128107669012692),(1395,103916332564659),(1396,124806650757288),(1397,58829979500558),(1398,59380607942688),(1399,193522167373856),(1400,133055538471123),(1402,3039575),(1403,57180779053088),(1404,57180510617632),(1405,12618090910408166268950),(1406,202318260527152),(1408,3383355),(1410,1058448728716075162),(1411,127008761045158),(1412,309521584144417456451582492706),(1413,1693419986250702873),(1414,819742004069523484),(1416,8966176092744169619654),(1417,8375664079363223412878),(1419,86871888756769),(1421,103916399673407),(1422,4612231004014239809561),(1423,601709891897330404602477609114),(1425,309521583849251543470790049826),(1427,193522435842080),(1429,15503999151),(1430,1089956879851757596),(1431,1558304301117038618),(1432,96218408689806),(1433,68725584363582),(1435,1058458625931436205),(1436,100061799997494),(1437,118761685827751),(1438,15975159617400802197518),(1439,96218408820878),(1440,1089990971020722319),(1441,14020088509751536091181),(1442,1094498968963571890),(1443,8966135553749580988598),(1445,118208238706830),(1446,837748699420827695),(1447,128651182694475),(1448,1878064824006098994),(1449,279249568330498086),(1450,11437499272096421175334),(1451,13060772240176380764199),(1452,1058470171944501402),(1453,47833655017494),(1454,15503999119),(1455,128108541436054),(1456,127008760971415),(1458,133055739773139),(1463,86871082655759),(1464,183625354764302),(1465,1099011914909573335),(1467,12617969311018801094687),(1468,62871706577752443885592712),(1469,1585335794216992797),(1470,409868250168664090),(1471,1089968428347703312),(1472,1089970077414260850),(1473,837768498281513018),(1474,96218006151318),(1475,96218006151321),(1476,1035914781552861214),(1477,981871587366625310),(1478,837769597994262591),(1479,56523923687580202316316702),(1480,133055739748507),(1481,810742502202261534),(1482,309521584107551004197323767858),(1483,990912328639144093),(1484,1094503917571063974),(1485,1094503917638443174),(1486,1693419988130259000),(1487,121510666354899),(1488,128657559011482),(1489,96217939001494),(1490,15638143144),(1492,819743103312715800),(1494,15638143161),(1495,85772108242972),(1496,119856968712281),(1497,102264782659642),(1498,56524034363536096271450254),(1500,810742502202212376),(1503,6863008549519725232191),(1504,986406528444915871),(1505,224308023312483),(1507,183625623232582),(1508,968370137890807953),(1509,37783396492987537794793497),(1510,13355929156955920621615),(1511,118209245347999),(1514,986391685037899935),(1515,14631010397),(1516,119857371389982),(1518,819741997224288271),(1519,34760011924705549868072985),(1520,100066228953135),(1521,1094503917571219657),(1522,8486321992267675230262),(1523,563016480787726398),(1525,1089954680358510679),(1527,309521583258780080631049486370),(1528,86871619870750),(1534,1585355589789130782),(1535,851272699154243614),(1536,1058472916629209118),(1538,115459191160925),(1539,37782178881761390253957134),(1540,65288783476248604570755208),(1541,10551816859179431485462),(1542,86871888592929),(1543,34759975017706602023329818),(1544,1053941280395296874),(1545,13208386729564038815782),(1548,96768767614991),(1549,15772459226),(1551,126452159406151),(1552,8486484121854260568154),(1553,127008760987814),(1554,102266795712559),(1555,963870386016215063),(1556,8633913996085943459883),(1557,1089950282311655439),(1558,247605237042488134778759692312),(1559,15436054633),(1560,85772108693537),(1562,544755279439118145865691332752),(1566,1035926881885814886),(1567,896335087443214807461178212459),(1568,1035927977906790439),(1569,3473467),(1571,103365905481785),(1573,119856431865872),(1578,777516413555760094553181634604),(1581,16443654361),(1582,539805937133561809179447034001),(1583,10603716655),(1584,13356005718149585920047),(1586,1099011913835569335),(1587,96768768680078),(1589,133605830910135),(1590,123617129618052973334986786),(1591,206716307021912),(1592,14942425704639981224002),(1593,8043744286519219970071),(1594,129207784399023),(1595,50032946954272),(1596,66497856833787026402918545),(1598,53198971783200660266270860),(1599,15053106169082238533698),(1601,6863008500583537827867),(1602,193522167259168),(1603,55617266144289887205113992),(1604,222109000056931),(1605,1094478076094881946),(1607,6973711525362110013470),(1608,111829881506892948957519927),(1610,128657491050589),(1611,8966180598543021719756),(1612,837755296490463263),(1613,108203104088588605979025455),(1614,544999332425220152),(1615,837756396002205711),(1617,99517682008208),(1618,1657411531471978526),(1619,102266796621887),(1620,100067236380735),(1621,100067236323391),(1624,6641625096038660710431),(1626,86871888822305),(1627,981886981401468955),(1628,981883686357368922),(1629,810742502202146832),(1630,10201563225),(1631,10469965917),(1632,193528677466144),(1633,117657945735257),(1635,86871620321313),(1637,91281942809888468580556838),(1638,83569125580824),(1639,981868291314917409),(1643,56826155070416369027842188),(1645,101166680875153),(1646,8929075406574271570034),(1648,981888633891168346),(1651,8966176086145354850458),(1652,981886981669904411),(1653,119859250438202),(1656,396357452293210143),(1659,48382672625689),(1664,842274297200484497),(1665,1504321037226139662),(1666,544992185666748472),(1667,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571129 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc13681f11455 0x1bdc49f84db0a4e 0x280426c45db8396 0x1adc2ed87a90136) (w 0x201440485430b2e 0x14ae254852b1016 0x124c3418921146d 0x1f7c3ec83c10a2a)) (q (w 0x176e25487db0fc2 0x159a341c1111259 0x5ac25846fd860e 0xa442f586fd19ae) (w 0x1254078832b0bf6 0x31ac54989dd0d02 0x1f1a258c34509ce 0x1a6c02a88210ba2))) (q (q (w 0x1254078832d03e2 0x122403189dd0d02 0x2ac425882931526 0x131c1bf83e9068a) (w 0x132408584a90bb6 0x139c3788a0d07fe 0x272412742938a56 0x28645d8857d0d16)) (q (w 0x150c28a84d91576 0x1f4c40288091006 0x42c25482931016 0x93e29584e70992) (w 0x1c6c3148b870e75 0x9a2149c1811792 0x146c2fa854f0c32 0x11ec542855b0ac2)))) (q (q (q (w 0x5cc362897908ea 0x1a5443187070e02 0x1ee4149877501ea 0x8ec3f087cf0faa) (w 0x1f6426d80c90a2a 0x12a42cb82b105fa 0x1f7c3eb824f0992 0x10dc13f40f58216)) (q (w 0xa4e12f8a1684ff 0x1c0444b883908ea 0x1fcc13f84c707a2 0x230436286e312f2) (w 0x309444888630e0e 0xac43ec809b0f72 0x1f843ef80f50f46 0x12a43c787d50f9e))) (q (q (w 0x23d207ac24f0216 0x131a244c3e707b6 0x3d4127848904fe 0x2422c80e48963) (w 0x15e438b848d10e6 0x4c424a83ff13fe 0x12a419580f10256 0x160a095c27f068a)) (q (w 0x62c37e807504ba 0x28fc38b848d0012 0x7c42b981a913fe 0x2ac417e8b370a7a) (w 0xfa41f383e104fe 0x234c095829107b6 0x18c4ee86970d02 0x9fc2638ab113ce))))) (q (q (q (q (w 0x132407a824f0b2e 0xe0426340f58962 0x110c632412b86fe 0x2a407a4131886e) (w 0x1c0207ac4b10256 0x210c281412b88ca 0x1ea40f881b300aa 0xf9c1ed84890a7a)) (q (w 0x9fc28a84db098e 0xbf43bd8a931006 0x202455885970562 0x1f4c400824f0992) (w 0x9fe07a87bf0216 0x131c244809b0f51 0x3d43e9827f0262 0x1e0a04dc10b049e))) (q (q (w 0x197c24940f59716 0x18d456c410b8782 0x8dc3b941318632 0x179c22a4237984e) (w 0x9fe1c58454849f 0x2d02158c04d02b1 0x11f432942fd8016 0x6045a543db88ee)) (q (w 0x201c0bf89cc87cf 0x5fe25f84af0ed2 0x13521f4c05507e9 0xf641fc4443895a) (w 0x3de07b815687f3 0xfcc63f80330b85 0x26e4605445989aa 0x10ac044894088ef)))) (q (q (q (w 0x1226236870088fb 0x5ec395817f1061 0x2fac380417f8e96 0x1f7400d83e70ff2) (w 0x2e021f3c1650222 0xd341a5813312ce 0x15c0bf83e6891b 0x1d2c0bd872b02d6)) (q (w 0x2dc3a5417f816e 0x5fe0bf876902ee 0x2e021f3c05502b5 0x25c0398cdb04ea) (w 0x2e0206bc0d701b2 0x9d407780d9860a 0x1cc0a3883d04e6 0x12c640b80d700ea))) (q (q (w 0xb0a263cb331061 0x201c08a829b18b6 0xc140778465098e 0x1e1409382751702) (w 0x1da4096803d091a 0x36618380d8898f 0x12c401e84c706d6 0x2c05e8005091a)) (q (w 0x12363b4872b0e96 0x16c401782190c95 0x56c18c831b092e 0x221c2e6867f11ce) (w 0x134434c868d0d1e 0x12844038109095e 0x11941d48487086a 0x1f24093807b01de)))))) (q (q (q (q (q (w 0x205405e8005017e 0x20c40e780a10fd6 0xd2c09b813b1702 0x34041b587dd0662) (w 0x196205ec03d01b2 0x29ec338852900aa 0x20c42c782c30536 0x119421e884f0ff2)) (q (w 0xd2c604801d1a0e 0x1ecc5c0835b012e 0x974138827500da 0xf401f80d9017a) (w 0x763b48785102e 0xd2c5c0827518f9 0x7406b813d069a 0x17b40ad401d8ed2))) (q (q (w 0x1234005801c817b 0x5cc0b6874b0e56 0x5ac0bf878502e2 0x35e24487f8803b) (w 0x1f41f083830746 0x12a422280dd105e 0x336c0a1813d0c4a 0x205c139803d069a)) (q (w 0x2b04599880682ff 0x11941d488811062 0x1f74076807d0036 0x2e0413a86fd004e) (w 0x36440b8099012e 0x9c66e429b82fe 0x36414d80e5027a 0x3045c0429b82fe)))) (q (q (q (w 0x36404b81370183 0x1b41d98b808587 0xa6c16180e5004e 0x1cac3b4817f01b2) (w 0x58c3c2817302da 0x3920bfc01d02d6 0x4cc096836b00da 0x2a40938700825b)) (q (w 0xdac0a382710952 0x9c2328b810696 0x2a606c80e501d2 0x2a409780970181) (w 0x21c2054c0d9025a 0x208c30f838b0366 0x1ecc3fc850f08da 0x164234800f001a))) (q (q (w 0x384039807d0cb6 0x30641782eb01ba 0x49e073883d00f9 0x49c071845f01ad) (w 0x3040a384a91722 0x1894180882f0f92 0x9cc01e834d19b6 0x1da440b80a9033a)) (q (w 0x5ac0b9816d0e56 0x2cca054c17f003a 0x306076883108ca 0x18e42b08ae11045) (w 0x1f2443182630d8a 0x6c3d980c10602 0x174007800d0006 0x60c3ee88070e56))))) (q (q (q (q (w 0x59c02381110226 0x5e402b872a8183 0x1e140b380c10ed2 0x740b5817f0152) (w 0x1e14519872a8153 0x2a43a5817102f6 0x51a00ec16b003a 0x147447f40a980de)) (q (w 0x4fc06f807c8183 0x4b6105896481af 0x58a09fc1fb063d 0x98c41f417f830a) (w 0x114214dc14918be 0xb0e37183ff11b2 0xc065b888df1569 0x2aaa1d1c40b0d41))) (q (q (w 0x1bcc1f943b3856e 0x1236509856c890f 0x3fa24bc4a909a9 0x2d444ee40ff896a) (w 0x64c0cb85328963 0x13264c58696898f 0xcb2295c00b01cd 0x9ac5154583868a)) (q (w 0x1540ab4597840a 0x13261e084c88bb7 0xca2079c0f302ad 0xe43dc45e7841e) (w 0xb7c5a646298036 0x194a16fc2490496 0x195a31ac46708d6 0x239457d46578cd2)))) (q (q (q (w 0x276a32fc46f09ae 0xcec2de469b8716 0x7456e46f38672 0x2c6a38bc7c90f0a) (w 0x280c2d947718192 0x1f462bf856c8f47 0x1fa23f2c283063d 0xdce1b783730a5a)) (q (w 0x114c22a8429082d 0x208e1ac8144902f 0x25fa41fc3d914e1 0x3a607280e9075e) (w 0x2a20aac85f02a9 0x63c03e407180e2 0x2cc1278adc8153 0x128c4a884a6849f))) (q (q (w 0x210e59e85b2875f 0x21163c081710e8d 0x1142372c6e50f05 0x1c1c46b89a10a6a) (w 0xfe61d583f890a7 0x227242ac20b0a75 0x13438c48578bda 0x217e1cd855a90b7)) (q (w 0x2f60a488230179 0x21c623780ab08a5 0x57e0af81cb0d7d 0x134a43ecbc10845) (w 0x13ec063488b88da 0x223e026872c818f 0x15f42bd82c31311 0xc1c1b542c38aee))))))) (q (q (q (q (q (q (w 0x222244ec18f04ea 0x6c07b488986ae 0x12961bb84a481ef 0x26d2187c35b061d) (w 0xdc423e489f8036 0x3ce1ac80f288fb 0x1292456c20b04ad 0xd5c2e8437b86f6)) (q (w 0xd6e1ad8476894b 0x93a0e8c4af03a1 0x11b4415424f8716 0x174605b8ba288ef) (w 0x21b245cc6450af1 0x17c00b48cb8226 0x9fe059827e80bf 0x235654a839505c5))) (q (q (w 0x1aca46dc3351685 0x12bc3a048dd8816 0x135c26a846f1986 0x2c743c348df8896) (w 0x242e0648a9291ff 0x1e222abc5571451 0x23fe399877b11fe 0x24363a080a70f7d)) (q (w 0x28aa491c2f510d1 0x2f6433a4929840e 0x2d3c40549339526 0x21a49dc3f3126f) (w 0x211c2ce493f853e 0x211e383884910d2 0x25263c08b9d0f0d 0x254644885cb0bb5)))) (q (q (q (w 0x270221fc43f0b25 0x2586404895385ea 0x129a4b2c11b0281 0x14fa4b3c4a316ca) (w 0xbe2063c539018e 0xbde23c848105ee 0xbe63e280b30f01 0x1d1a0bac0ab02e9)) (q (w 0x25cc22887c50156 0xf4c1b78a9888f3 0xe2c17c448187e2 0x2272227c451089e) (w 0xd1465a453f9296 0x8dc239869a92d3 0x34143c344738ef2 0x5ac1b58bf105d6))) (q (q (w 0xef43c08969028a 0xc145c7496984e2 0xd0c5c9496f86d6 0x9c429f896f0682) (w 0x25be0e5825a8a7f 0x14fe0b5853f12d1 0x1644b4c01f1589 0x1ccc0a2847292e7)) (q (w 0x13c131865088e7 0x25ee1e083f28ca3 0x25fe07682b901cd 0x1efa4c2c1fb029d) (w 0xa643b549899906 0x1fbc30888028533 0x1d5a308c809100a 0x26a3f7c2f50192))))) (q (q (q (q (w 0x1fbc398498b92ea 0x135409180668fdf 0x117a033c5d31182 0x226a091c41b0906) (w 0x13941c78be31676 0x1f6c26e87d88ba7 0x264e5f287c6931f 0x80a4dac1fb1111)) (q (w 0x1c2c22a42038c12 0x26fe28a8c9a937b 0x19b24e1c3411915 0x2f8c1c1466d8682) (w 0x12bc24449c587ae 0x42e257810a938f 0x1cba4e4c43501cd 0x2376390872d11ba))) (q (q (w 0x20924e6c9471291 0x14e23fac7f515de 0x272229cc3df045a 0x128c5eb443b8876) (w 0x11d438049c98952 0x299442f49d5896e 0x1fce3f9847b0a3a 0x2d8218ec31d13fd)) (q (w 0x2c7c67349d78022 0xd543af8295064e 0x67c0ce89c70b7e 0xe541c98c230eba) (w 0x1db43b58763002a 0x1d54064875706ae 0x2cc1ad43939656 0x5a41ae875102d6)))) (q (q (q (w 0x253424e846d0e62 0x23ec50684210eba 0xddc1bc83a70356 0xe4c36582e30a22) (w 0x1d8c28988a90ece 0x275c5ae876d0ed6 0x1d5c595875506ae 0x1d421bcc9eb0192)) (q (w 0x21c4059873110fe 0x1d5c3b5846d08a6 0xd745d743938192 0x2f5c33a870102d6) (w 0xc744538457083e 0xe1438583930172 0x1d521aec00f0026 0x242c1ab8167167e))) (q (q (w 0x54009800f06ba 0x2cfa009c0c90eae 0x1d643aa803900ba 0x1d5c00d890b06ae) (w 0x32d44e0435d8192 0x1dac05f87ef0e62 0x1dac236869a8727 0x2e40628392874f)) (q (w 0xe4e00b80a1074e 0x118416e846504ed 0x4c1ae83930016 0x193213bc3790eca) (w 0x1a5c24482991242 0x1dac23687650a2a 0xd7413b875d0533 0x1d9a13bc3790eda)))))) (q (q (q (q (q (w 0xe2c3aa88af0b4a 0xa6400d83570eb2 0x1db406487570ed6 0x19fc52343938eca) (w 0x27c43b3868d0a82 0x1d7c5eb8abb09a2 0x11841ff841f08ca 0x441c980b9063a)) (q (w 0x145400982770356 0x1db43b583790eca 0x11842328be68027 0xd743b282990172) (w 0x2400380050a22 0x163b5876d0026 0x4e1d881ed0a4d 0x2e720f6c66907e9))) (q (q (w 0x194c584854f18da 0x11ec542855b0a36 0x275436286e312f2 0x1454431870717ce) (w 0x1d4c3b084e50eca 0x1426d876b0eb6 0x327213bc0c90eae 0x31b42e2875d0b0e)) (q (w 0x14bc1da82151096 0x12a45eb8c7f1362 0x13640ec851d0d72 0x150c36688a90d2e) (w 0x3243ab82770ece 0x1dac3ad87530ec2 0x163b6800509b6 0x32401c81851619)))) (q (q (q (w 0x1d643b587ef04ef 0x9dc3ac42998036 0x72c3b242778036 0x5ac3aa89c106ba) (w 0x3243ab803906ae 0x1d6414c82770e62 0x1414cc76b0036 0x19ac25d8a98800b)) (q (w 0x22a434a88910cea 0x1d6c3b082770eda 0x29dc3b2876b0a2a 0x2e405f8461070a) (w 0x11b45d7847508f6 0x12c21aec4650ed6 0x293451a437987fe 0x12c436286e30542))) (q (q (w 0xffc43181c11496 0x133c05c80bf08be 0x2cb4236847508f6 0x1d6c3a98baf0eda) (w 0x11943b580050ed2 0x9dc5d7435d86ba 0x2ed40b4427786ba 0x31b20e3c05d038e)) (q (w 0x275463f8b2314c2 0x1bd436282ef0e02 0x218c371859b0a3a 0x2cb41c9c99f06bb) (w 0xa6406487570eda 0x1dac002876904ee 0x163ad87530ec2 0x322213bc4490a75))))) (q (q (q (q (w 0x7ec1c48889123e 0x247c25284e08533 0x9842de819b0c06 0x7ec630829904be) (w 0xe9e57388b88533 0x10121d8c0bb02fd 0x16240cd444980ba 0x115e28b85190ca6)) (q (w 0x2ad2103c2071705 0x2f84485451191ca 0x254c3da45178192 0x32ac39b80c90f42) (w 0x324654816b0a2e 0x11c06281688b13 0x1ec4597897b01e2 0x1354346867f11f2))) (q (q (w 0x5ac247818117ae 0x32405c890b1952 0x139446a46cb8a2e 0x1ed423f82870f66) (w 0x2e42c487af0d96 0x5ac2478bd709aa 0x1cdc3c587a50f56 0x60428b87551956)) (q (w 0xa1e48580c91952 0x15042a48c970f61 0x26441e8803b0bee 0x1ebc2208b7d01fa) (w 0x2f7c1c583870f66 0x1d541438871145a 0x1e843d5878b0e6e 0x1a3434988d90a2e)))) (q (q (q (w 0x61c5eb867909aa 0x32ac654816b0302 0xee064890b091e 0x6fc42a820711ed) (w 0xe142d58b990a82 0x15ec438857d056a 0xffc46c88e70dd6 0x134c505868d0d1e)) (q (w 0x6c0bb846f0156 0x4640b0420789ca 0x1cec0c2805d016e 0x116a0b0c48f0036) (w 0x81c0b0428789ca 0x6c24782870f72 0x12bc01d80c91216 0x2ac5054161823a))) (q (q (w 0x1f7a103c17708de 0x19dc08f88e715b2 0x102c57d81cd1202 0x303a0e6c01b095e) (w 0x6ec38d8179156e 0x61401d81cd0142 0x1ee420582070e76 0x242c00d84af0192)) (q (w 0x112c00d87dd103e 0x18b40af832c8377 0xe4105899b1836 0x242c24781610376) (w 0x22b20afc03b0192 0x11042b18a21008e 0x81c5ad890f0cda 0x5ac0c287470156)))))))) (q (q (q (q (q (q (q (w 0x1f6440680390416 0x6c247815f0f8a 0x12bc01d80c91216 0x5862d2803a82bf) (w 0x5ac0c289450e75 0x6ba0ddc0c90f72 0x1f7c3dc8ba905ea 0x2e3438641af8036)) (q (w 0x15fc0dd81af039b 0x242c08e80c90fbe 0xfb20d7c01b0fba 0x6bc01d43ed876a) (w 0x139437b41af895e 0x2e40b087d9035e 0x57e01d801b02be 0x6c0af81610f1d))) (q (q (w 0xa1c5ef876882bf 0x6143b287570e62 0x123c01c816b0302 0x1aca0d7c0c91216) (w 0xb341638afb15ea 0x1b2437642878816 0x207c2bf82870b3e 0x1ee405c84af0fbe)) (q (w 0x6c3ee801b0192 0xa1c2728b2a850f 0x6c05c81af0fb2 0x6be0af84af0076) (w 0x1d640c08b8d1695 0x6c0af81af02c2 0x57e01d80c91216 0x59c0b481810231)))) (q (q (q (w 0x3245c68119818a 0x58601d890b091e 0xc04233846b120d 0x6be205838b07ee) (w 0x1a342498aa7120d 0x12bc33288f90d02 0x18d42888aa6850f 0xa1c1f883b7120e)) (q (w 0x2ad2143c40b0716 0x170c143846b13b2 0x6be25781af0092 0x138c47c8a5b0d3d) (w 0xe2c26882d30d1a 0x207c50a80b1035e 0x1f543c784af0a52 0xe2c00d87b90f9e))) (q (q (w 0x3240af81610172 0x61c1ce81668163 0x2e34058871b04e2 0xec064890b0036) (w 0x8c433684e88163 0x58610588ad0bd6 0x13fc0588c1b00ba 0xec485848f02be)) (q (w 0x207c1c28a968163 0x12bc55d89f908ca 0x1f6c2a183c11216 0x6ea0afc01b0162) (w 0xcc410b836b0c3a 0x1f644d8853103a2 0x145428f84af0d6e 0x1f7c1e0890b02be))))) (q (q (q (q (w 0x6c05887db0a86 0xda42e7825a82bf 0x220c068804703e2 0x242c2a1815f04ba) (w 0x6c05887db0076 0x12bc35b849a81a3 0x1f743ed82c309b6 0x1a8c18482af0dd2)) (q (w 0x1cec055821f05d6 0x242c1df80b90f72 0xec058801b0fbe 0x34606880c90c4a) (w 0x12405280931281 0x148403480d301aa 0x20aa00cc4f10032 0xce42f2404988fe))) (q (q (w 0xb4044810d03b2 0xdcc298855f0b62 0x25ec5978493098e 0x19fc493892111ce) (w 0x1a34349868f11f2 0xec11d81490036 0x123c0c08bd70162 0x242c06480d10072)) (q (w 0xee2a183c109e2 0x2c4024806989aa 0xe40c08bd702d6 0x123c48580c901a2) (w 0x5ac2a184ca8127 0xe4247818117ae 0x34e48580c901a2 0x24e04980b10092)))) (q (q (q (w 0x1d2426a803b01a5 0x2f5c0c2816b0162 0x34401c848f0302 0x1a201dc90b0192) (w 0xe40c08bd702d6 0x123c48580c901a2 0x22407e85b480d3 0x162a086cb7d0bb2)) (q (w 0x10b4329851d0822 0x16d20afc6df09e2 0xf0c0af82a301f6 0x16f42e2810d076e) (w 0x16ac19d833903b2 0x24c0b589f515a6 0x1fa43cc84f10076 0x1d9c568868f11ce))) (q (q (w 0x2c403481870e52 0x34401c818117ae 0x436247890b0192 0x115c2c3839f0a45) (w 0xbb404881c901aa 0x170c35685bd0de6 0x13c42dc85b50b82 0x101c1cf8a3481ab)) (q (w 0x29424a8339019e 0x5ac07d8125011e 0x1e643e3803b0126 0x1a642f085dd0fd2) (w 0x1d9c568868d0cfe 0x2c403481870e52 0x34401c818117ae 0x434247890b0192)))))) (q (q (q (q (q (w 0xf0c07e8b7c811f 0x24c04780d4819f 0x17743f487990f8e 0x1a64086854d0a9e) (w 0x1ca42478bd715a2 0x1a43b380cf0076 0x242c0c380b10302 0x324068803902d6)) (q (w 0x23c1788018811f 0x1774086854d0ab2 0x1ca456886990baa 0x1f1c3cc87e90ece) (w 0x2f5c0b580b100d2 0xe40c3848f0302 0x24c48580c901a2 0x24403240198076))) (q (q (w 0x2942da85bd0de6 0xbd44154065931a 0x99c2ee85e100ca 0x2bdc34c854f0a9a) (w 0x1ca45688aed019e 0x1e643f488110ece 0x24c00c80d30f8e 0x61c0b580b10076)) (q (w 0x34401c818117ae 0x66247890b0192 0x64c0cb85510f31 0x1961c580b88077) (w 0x64c01a8a690be1 0x1814270852f0a5a 0x9a430b861b0c06 0x86c0ec84f10a2a)))) (q (q (q (w 0x1b3445486b911ce 0xd62a1869713ba 0x1a60c981970a5d 0x1b6a047cc2b1085) (w 0x1743c2890b003a 0x2dfc07881cb04b6 0x266c18188a3065a 0x24663a84e90416)) (q (w 0x1f241ab87b310fa 0x242c00c88070192 0x24e00d87dd1062 0x20c2052c0c3038d) (w 0x208c08b88070032 0x1f7404980c90f92 0x1a5441840938036 0x61c52f40b18126))) (q (q (w 0x60435a87688187 0x328c1b5816b1062 0xdaa067c0930186 0x34665180b102d6) (w 0x1fe441789fd0e95 0x3440c382ff0306 0xabc0678117100e 0x1f240498a79052e)) (q (w 0xd6a067c2790192 0x29c00e882f08fe 0x1e143d980c90f92 0x19c30940d1819e) (w 0x12c131829b061e 0x1da453d81f100cf 0x3240c7818b0e56 0x29ea069c01d0f0a))))) (q (q (q (q (w 0x34c1b5825d124a 0x1ecc04980d10e96 0xabc53c80cf0f0a 0x2542068c0c9052e) (w 0x1ecc00e80f10126 0x33e06880cf0f0a 0x34644380930b65 0x1ecc049801d0bb5)) (q (w 0x120c04f40d181a2 0x1fe405080ed01ca 0x524049871702b2 0x11402388c9003a) (w 0x12fc033872b004e 0xd8c1af836103e2 0x1da41a183030682 0x74352832b065e))) (q (q (w 0x1ecc06880f11062 0x5fa033c0cf0192 0x98c04740d1816e 0x1ecc049832903e2) (w 0x2572047c72b019e 0x6141a1830301b2 0x60c0688111011e 0x21ba033c0670f0a)) (q (w 0x1d2c049882f08fe 0x2c2033c01d00ce 0x1da2047c807003a 0x23c41884bf1196) (w 0x2c6049801d0cea 0x128c3fc815d08c1 0x11945f584a9070a 0xd4433a83f5076a)))) (q (q (q (w 0x1cac615874b07e6 0x19ac0588187030a 0x743d980931122 0xe64475408f811e) (w 0x13541f4843107a6 0x4a402a886f07e6 0x172c33588c102ae 0x1e1402a801d1122)) (q (w 0x20543f5879b011e 0x1ecc03387dd0126 0x110c1ed886e80cf 0xfca047c8911182) (w 0x1262058c4a91512 0x1a1408189ab010a 0x62406b40cf9122 0xe2c236845281a3))) (q (q (w 0xed42548a2081a7 0x127a06ac4a70942 0x178c1da868d092e 0x3540788157090e) (w 0x19c0be8b8681af 0x4400586be81b3 0x3ee02383f28023 0xd43c2804d07e9)) (q (w 0x1d2c382838501b2 0x187c23f85950a16 0x22a43b48513105e 0x13ac41488310d6a) (w 0x1a5c46180670476 0xd600e809310de 0x228c0cd83330fb9 0x7642ac85ad0436))))))) (q (q (q (q (q (q (w 0x36603388150f36 0x315413d8b23105d 0x32404887c90fba 0x1e6c2af85a90a9e) (w 0x1b14033823b0fd6 0x24c4ee88cf10c6 0x20ba07ec8310a52 0x1bd407e80d90b2a)) (q (w 0xd4437843110c6 0x19d43f58c710c12 0x20c440a801d0126 0x1f7413d8c5481b3) (w 0x8ec06480910f92 0x2774467852900ce 0x293441740918126 0x8742d180910b8a))) (q (q (w 0x3642ad85610b52 0x1e6c6388c7f0c12 0x1c1c42488150fd6 0x24c33a88630d8a) (w 0xd64188035003a 0x21bc01a847b105d 0x2c8a01ac01d0126 0x2e042b0855f053a)) (q (w 0x1fac3cd826b04da 0x218c362825d00ce 0x21bc01a86750862 0x20bc418801d0126) (w 0xd63398816803b 0x2b62033c16f0561 0x1d02048c121023e 0x1982049c74f0032)))) (q (q (q (w 0x3f600e80d9883e 0x1c12086c3370381 0x19a45e341218afe 0x13468182b0824b) (w 0x11ac22083f082bb 0x19ac1c5869b08aa 0x23aa0afc8910cfa 0x1e9a0b7c4ab095a)) (q (w 0xc54252417d83f6 0x28402a82db017a 0x6cc283838508c6 0x2d1c26d84e50e8e) (w 0x18ac20f873b0e72 0x32434b88770b66 0x9ec140829882ff 0x5f430a86b90506))) (q (q (w 0x720c4c5b30d2e 0x18dc56641af968a 0x19ac497856d09b6 0x6ee39b88910e0e) (w 0x5ac658830906d5 0x18dc29e41c98192 0x62462187491186 0x9c41168737041a)) (q (w 0x8ac1b581470e76 0x68c15a82bb0582 0x1ce43a1873d0e6a 0x7463a780c91752) (w 0x164c116c41f1445 0xbfc39981d10b22 0x8b42c841d182d6 0x7460e8834b057e))))) (q (q (q (q (w 0x1cdc0dc817f0e91 0xad41b5822b04e2 0x19142c988730b1e 0x15f40e884a90986) (w 0x1ccc3a780c91752 0x27fa0e8c16b05fe 0x3245d4841f0256 0xde44ff422d8952)) (q (w 0x7439d82830463 0x99e39c84a90256 0x45419582790461 0x742bf812b04ce) (w 0x1d343a78ba9045a 0x2422095c4a90192 0x167426784751646 0x1b8c346857f133e))) (q (q (w 0x6ea116c8630dea 0x18fc19e830b0506 0x27943a482210be6 0x1d0c39a81b90382) (w 0x15fc0648739023a 0xdac12e827117de 0x1cd411682eb05e6 0x5ac3a78ba90e7a)) (q (w 0x6ee00e80c90e72 0xfc39b817f1359 0xacc1b5814704e2 0x107c2bc8b971162) (w 0x2ea43a6812b0376 0x74417f87330192 0x22c2095c29d02d6 0xb7403d417f972e)))) (q (q (q (w 0x15e44ff817f107a 0x14320bfc745083e 0x24bc13e81bb94aa 0x15fc383822d108e) (w 0x7ac0f4817f003a 0x9d41b582eb03c2 0x1cd4095874d0392 0x3245d487390e7a)) (q (w 0x5ac17f87330e9e 0xe9c06c412b83a2 0x14d206cc331083e 0x3340e0856f01e2) (w 0x36400e857f0506 0x16cc38385cd125e 0xcc41a2873b0e9a 0x2ea439c81d10256))) (q (q (w 0x3660b5874f0192 0x5ac06c88cb198d 0x4ae17f8c3081b3 0x3660b580d9196a) (w 0x1194050845d07d1 0x1c0405e83ff0cd6 0x1ce402a86a11122 0x3245d487330192)) (q (w 0x3643a0810902d6 0x5fe0b582ff0e66 0x3340e4c2ab0039 0x14542ae41d18212) (w 0x18643a3884704d2 0x78435185ef1736 0x1d0c39a81cf03d6 0xbac39b88630d8a)))))) (q (q (q (q (q (w 0x7844e88bb883c3 0xbac495822d003a 0xcc419a833306d6 0x12bc35083ff03a2) (w 0x1cd439b82710e9e 0x42418580610e7a 0x1d044ee82ff0e66 0x2ea439c874d01b2)) (q (w 0x5fa030c16b0192 0x3643a08061199a 0x1e1c0b9872c80c3 0x1ebc1ab87c482ff) (w 0x7862bd801c83a3 0x20220f4c2710e59 0xbea0f5c82b15d6 0x25440d85eb07fa))) (q (q (w 0x25f412d4221865a 0x99e10582208463 0x1d3444380a700cd 0x2e942b080eb0da2) (w 0x974450851306b2 0xecc39680111146 0x2aac159819f0f96 0x1e1c064820b1732)) (q (w 0x9a62748c7480cf 0x206c13482910bd5 0x3c00180671146 0x228c128805d00b2) (w 0x17aa033c2670646 0xca440d8a2b0682 0x1f2a033c20b00ce 0x94602e88230192)))) (q (q (q (w 0x172c1f98a390e05 0x1a5c44884a91186 0x1e1c12880470cea 0x17402c817f0e5a) (w 0x94402381ea84cf 0x183a033c06704ce 0x7ae0c981950322 0x946259854d13c9)) (q (w 0x1e8a133c34715d1 0xd5c3f282830486 0x9a602785f88487 0x7213dc41f0039) (w 0x15dc00e42878522 0xa662ba801c8523 0x72151c5790039 0x159427542ab89ca))) (q (q (w 0xafe2b9801c856b 0x109214bc565052d 0x106c00e42c38aca 0xb3620e801c858f) (w 0x13a2169c9750039 0x267400e42ed8aca 0xbee506801c85e3 0x72180ca0f0039)) (q (w 0x1bc400e4303909a 0xc3e528801c8613 0x72191c8350039 0x2c4400e4347958e) (w 0xd7e1eb801c86b3 0x29ea1b0cb470039 0x16fc00e43638aca 0xde6535801c86e7))))) (q (q (q (q (w 0x295a1cfcb730039 0x159454d43a78aca 0xede4cb801c8767 0x721dfc67b0039) (w 0x159436c43c38872 0xf6e673801c87af 0xbf21f4c565081d 0x26c00e42fd8aca)) (q (w 0xd4e1a9801c8137 0x721fbc84b0039 0x3fc00e43fd8bf6 0x101e2b2842281ff) (w 0x72207c5651555 0x159457844119736 0x1076477801c8837 0x7220fc56512cd))) (q (q (w 0x174c00e44239316 0x10e64e1801c884b 0x72220c66d0039 0x48c00e4453938a) (w 0xc7618e801c8247 0x46200ec2dd0039 0x258440142dd80ba 0x19fc24a87bf0e82)) (q (w 0x71a22bc4d50d1a 0x106c4be41c7818a 0x106e00a8117152e 0x7841ff8bd708ad) (w 0x3c451583270836 0x1a0c38681c702d6 0x45c0b381cb09ce 0xda402e80c5125a)))) (q (q (q (w 0x2cfc02e80c502ce 0x22cc02e80c502ce 0x71e02e80c502ce 0x106e3df80190f99) (w 0x115e40280191059 0x2b2a22ec27b1741 0x14ba249c69709ba 0x1a5c35c84c91842)) (q (w 0x125e2368808892b 0x1edc03180190f51 0x12ae08d81428937 0x1e0a259c5151825) (w 0x4fa261c76702da 0xdc54944cb8506 0x134c23289a089a7 0x139425f87cc89cb))) (q (q (w 0xbfc38c44e58eae 0x5ac0b681790ee6 0x432272c75709ca 0x22343df410d897e) (w 0x2441d187b90ee6 0x12fc086816b02da 0x1bd43ab846513be 0x2e426987cd10c6)) (q (w 0x2bea048c7cb09ca 0x12a45cb44e58e16 0x9e435983ff0e02 0x11943e5822b0f9a) (w 0x18a4383892f0122 0x119459c87008123 0x24604887bf0c52 0x76c19a83331859))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c4cf81c10b36 0x1f2c232878d0f82 0x11944d081710f9a 0x13a631488630dc6) (w 0x662275c46519ed 0x147432986470c66 0x166c0ed84eb13da 0x1b5c4cf84bb096e)) (q (w 0x1e343e084e90f9a 0x1b8c3e584650f76 0x1c1c49788630dea 0x2443dc87730c52) (w 0x6660b884328123 0x76e43a846f1371 0x1dca274c1730865 0xde3ab803702da))) (q (q (w 0x3a61be844501d1 0x9c43d08bdd180d 0x119442780b70172 0x18a43e180ef01ca) (w 0x111612e87cd02d6 0x1114275c0970741 0x5ac03a807b007e 0x4dc1b54075806e)) (q (w 0x2412222c03702d6 0x10d43df836b0266 0x2e43e58383138e 0x1114077884f0752) (w 0x1f340b586290f86 0x1be037803707ca 0x20f4038834b0741 0xdc0b587c301de)))) (q (q (q (w 0x1d4037807309d6 0x1f1a037c03702d6 0xd643df83ff0216 0x24429283f708c6) (w 0x3b41d583f915ca 0x34007800b03de 0x122c02387cd0f86 0x4e40b5836b006e)) (q (w 0x1ac04c805706d6 0x1ae0b5803700de 0x1ac038c00b01c9 0x1c2035c06f02d6) (w 0x1f2037c06f02d6 0x1bc035816b088a 0xdc03780970742 0x122c093814680d7))) (q (q (w 0x1f0c18283070742 0x38406d803702d6 0x1ac01b8ab3007a 0xdc01e8ab280df) (w 0x2c039407180d6 0x1ac0b583050742 0x12ec060407580e2 0x122449e886904c2)) (q (w 0x1f043dc86b113aa 0x5ac31487bb0f1a 0x12a426c40918f9a 0x45454181430f8e) (w 0x238c4e387bf0122 0x25cc23487a10172 0x1f2c17587cd0c52 0x2acc10983070916))))) (q (q (q (q (w 0xe84039804700d6 0x5ac03a807112fe 0xde00f803700de 0xde01b84e90e31) (w 0x1ce2035c2790545 0x21ea01bc0370332 0xffc17d406f846e 0x1d61e5839680e3)) (q (w 0x332048c2ab18e9 0x12c31c40c181e2 0x36e0db82d48097 0x1ee43df88570ee5) (w 0x22dc00f80ee8217 0x4e62368d04824f 0x1d7a0ccc2430179 0x984124421382da))) (q (q (w 0x5443de85bd035a 0xcfc10d824682a3 0x15b2121c313054a 0x7cc19fc4df0466) (w 0x190412183170ff6 0x4040d985c10d3a 0x27ec16d8105029a 0x18ac30a82830332)) (q (w 0x1c1c49785b30b9a 0xe865ab856c8487 0x1a7415282a916aa 0x7cc0fc85c102a2) (w 0x52c09f80cd0fca 0x18ac4978243015a 0xa0c2d987070c2a 0x111c160809e8297)))) (q (q (q (w 0x242c0aa8b7a8487 0x1d5c07887730f9a 0xdc5cb84a112aa 0x119413d84630142) (w 0xbea0aac3610646 0x273a152c30904f6 0xed41c2837908ca 0xdc15283f702aa)) (q (w 0xe54387846282ab 0xddc1be83cb09ce 0x9ec1bc83f702aa 0xb0615589ac854b) (w 0x139c008835b0f41 0x55401b80a10582 0x9ec4aa877308ca 0x1be2160c379054a))) (q (q (w 0x1afc48587a117ba 0xb042318385135a 0xdc4aa8773054a 0x128407883f7076a) (w 0xa9613d897d003a 0xdc2318385139d 0x11941fb83b504f6 0x26ac3b942c186f2)) (q (w 0xa943dc801b018a 0x3c416080a1006e 0x1aa152c27b0942 0x28bc18c806b8afa) (w 0x1f3401b87b9066e 0x1e8417084e68583 0x23f45ee839510b6 0x29d43b98037070a)))))) (q (q (q (q (q (w 0x1dcc485897d14fa 0x108c07882c1022e 0x9ec2628adf0eae 0x1a642e684a902aa) (w 0x11943e182a509ae 0x47426642c1806e 0xa941608377087a 0x1f1c29b85828583)) (q (w 0x1f3416983b51362 0x136c1608757022a 0x135c346892702aa 0x19d20aac03708ca) (w 0x12a43dc801b006e 0x5561bc8155054a 0x19d43358a591531 0x15ac233846b1122))) (q (q (w 0x123c01b87bb0f82 0x1ee400d81550172 0xdc43742a58a52 0x11343dc801b0583) (w 0xa9615281550172 0x93626980370499 0xcac0a082b3052d 0xb861ab841a85a7)) (q (w 0x202c40482f5133d 0x12c217dc0ab09ca 0x13942bf899f0596 0x1d043a7874d0816) (w 0x8c07242cb8e72 0xc2602e896e8047 0x59c15a81cb16c1 0x26941b481670022)))) (q (q (q (w 0x3241b1437780ba 0x144c1c288a08757 0x1c6c065860d1366 0x1cec17a80ab0c9e) (w 0xf9600d87b90fbe 0xf941dec2710779 0x150c24943e58172 0x69c14a841c87f3)) (q (w 0x142c1c28bc68847 0x111627c84f7101e 0x111e3298c6d1071 0x86c32386410679) (w 0x24c44e583bb01f2 0x11144d386a11726 0x246c1a383ff038e 0x26dc52485870b0a))) (q (q (w 0x13dc40084af0372 0x1f9c276838109fa 0x1bd4362881b0616 0x150c34b88c310c6) (w 0x69c0d281a111da 0x5ac446877e81f3 0x23a4481888b16ee 0x292448d839f07fe)) (q (w 0x3243e184fd09ee 0x69c0d281a111da 0x218c37a868d1036 0x30fa19ec70711ae) (w 0x12a425f8763068a 0x150c4ee86a7067a 0x69c0d281a111da 0x2a1414982d4867b))))) (q (q (q (q (w 0x6cc49889cb04f2 0x30f42c2841d0a2a 0x18c4f581b91492 0xcf440080f9095e) (w 0x13e427684f70a86 0x3243e187e70f2a 0x69c0d281a111da 0x218c37a86c51036)) (q (w 0x111a07cc5b30c56 0x2a1448889d50fe6 0x222428a81b304be 0x18c25e81f1187a) (w 0x3e440988550a76 0x1b14371861512f2 0x218c2d987070d1a 0x1e5427d84ed09ee))) (q (q (w 0x23b406487c30fce 0x206c0d381a50342 0x45c1e783ae81f3 0x1eb4400818110aa) (w 0x26a41ab80190072 0x1f0c27d837f09ee 0x6940d088ed0192 0xe4a07cc0f9034e)) (q (w 0x1f0c3f3879509da 0x69c0d28bbf11da 0x108c1d3881b0342 0x156a149c0c901f2) (w 0x1e541778599146a 0x23b44ea87c30fce 0x6840d381a5177e 0x2c0436286e3149a)))) (q (q (q (w 0x3e421183a70fae 0x206c149847b0192 0x2d544b6880e8527 0x1b8c3158293173a) (w 0x206c1d38b010b66 0x3e43eb8bbf0846 0x6940d084f7034e 0x3e606487c309f2)) (q (w 0x20ca025c2630095 0x5cc39041a19126 0x1ca40c4872e834b 0x1c6c38e87230e2a) (w 0xa4e48887de834f 0x26a19ec4a909a1 0x9a459e43478586 0x1efa134cb530b66))) (q (q (w 0xbec01b87cd13c2 0xe0a165c2e10596 0x3e444042fb81f2 0xe0607c884e86ff) (w 0xc021c1c0f91331 0x3e40d4430181f2 0xe4e07c883c8353 0xd621cfc0f90989)) (q (w 0x3e4560435981f2 0xebe07c85ea874f 0x2b521ddc0f9077d 0x3e41fe43bf81f2) (w 0xff607c88b6879f 0x58220ec0f908a5 0x3e4074416181f2 0x3e607c812681d3))))))) (q (q (q (q (q (q (w 0x105a093c0970279 0x26f421480891346 0x26ac015838b0d36 0x9e42464089923a) (w 0x110419484db128e 0x1b343c1889518ea 0xd040a2823b0f12 0x9b41358b930eea)) (q (w 0x10bc3c0441784ba 0x14bc289851509b6 0x1e0c3c485c70dca 0x277435388630d8a) (w 0x2e4c51581f1028a 0xf3a206c8a3081a 0x323c08a821b0242 0x2f6463887510336))) (q (q (w 0x136428e851f097e 0x5143b788a90d9a 0x1e0c3c487770efa 0x516206829d033e) (w 0x81a10dc89b05f5 0x1fb439e875b097e 0x71c0c281810fc6 0xfc21b8c3711046)) (q (w 0xd5c1b7836d0cd2 0xdc401c440d8f4a 0x6c3e7840d058a 0xdb41f842c59122) (w 0xb16162866b06de 0xdb6155809106c1 0xb1616280c90f75 0x55a1b7c4210601)))) (q (q (q (w 0x170a1b8c053020e 0xf3a051c2c50146 0xcc1c6426784ce 0x23f44dd80810736) (w 0xb1402a8cf106b6 0x1404331857086b7 0x20dc63686c0871b 0x8762ad8561043a)) (q (w 0x15e062805702d1 0x4b44b180950351 0x60417f412d8416 0x117c21e83a482d3) (w 0x1f7c4a987d8881b 0x108e00d87b90e76 0xb6c392802b127d 0x221c315866715ba))) (q (q (w 0xaac1b9442f858a 0x11160b88788887b 0xd661ca842506b1 0xe5417182bf08c5) (w 0xb8424d42e394ee 0x1cdc1ab873885c3 0xd5c3e544259956 0x12fc5e587b4888f)) (q (w 0x2f843d087550f6e 0x32a40c0816b084a 0x242a229c0c913ce 0x2142245c453038e) (w 0x32a0e6c0c9039a 0xbd442c816b1792 0x1cec3ef8bb30afe 0x1ee442887e1039a))))) (q (q (q (q (w 0x32400d84530916 0x1f641f28ca68197 0x1f7c17a821f0ad2 0x32c05c873b0156) (w 0x73600d80c90f72 0x329c0e68185170d 0x101a0e6c90b0192 0x32c48581cd022e)) (q (w 0xf9402e812c87cb 0x114c0e6890b022e 0x197c1eb88de825b 0x24c5eb80ab08de) (w 0x6140c0812d0836 0x2e40e6803902d6 0x32e06480cb1216 0x202c39785450bad))) (q (q (w 0x2bb43cf881d1276 0x2f5c0ba412d946e 0x26ba0bac41b0126 0x45c5d08771057e) (w 0x143c1c28175039b 0x2e40c081850a1a 0xe40658091038e 0x2c1a1ebc1cb0192)) (q (w 0x73437743e58a12 0x2440e583d707ca 0x248409641cd8196 0x1a4c1c38a0b11f2) (w 0x5d423780ab0d1a 0x24c5eb845711be 0xf5c28981cd0836 0x6140b580cb0122)))) (q (q (q (w 0x2e401c81870302 0x2e82048c0c9038e 0x81c40183ff022e 0x1d943a38019097e) (w 0x6141c58c1f0f8a 0x71c05c80390302 0x11e200cc0910192 0xffc53784d711ca)) (q (w 0x640ba81171742 0xe40c0818502d6 0x24406481c70172 0x6402e81608033) (w 0x660648a930122 0x1e82048c4470f69 0x145423f89530052 0x10940b581d10122))) (q (q (w 0xe44f381870cf2 0x1f32014c0190192 0xe1418187c712ee 0x98c57c88fd0a26) (w 0x19e40658357009e 0x135c34989210052 0x1094048847f02d6 0xe400c89e7030e)) (q (w 0x5420840938192 0x14bc3d8812d8606 0x16c40f8833b0c3a 0x1dc425f8b0917aa) (w 0x144c28e82e10f6e 0x1e2c31d82f50b42 0x2c2c04987a10eaa 0x1a4449388e71092)))))) (q (q (q (q (q (w 0x11fc26b868d0d1e 0x60401484ff0122 0x5ac00c89e7084a 0xb1406580c90072) (w 0xa61558b2a8033 0x32400c80cb194e 0xe40e584488073 0x32400c8851194e)) (q (w 0x2e410f85688073 0x1cec05080c505ea 0x1f643dc8b8702ce 0x17400d87df0072) (w 0x32400c8ca710a2 0x5ac0c284228037 0x6442880390036 0x6e33480198192))) (q (q (w 0x6440cb88e10f2d 0x6414687868073 0x24e00c88908123 0x17b2065c0190b65) (w 0x6443741758032 0xdc43de816e830f 0x5bc1cc8124839b 0x2afa092c2c50032)) (q (w 0xb1443241d18032 0xd24104840e840f 0xb6c2e08232843f 0x6416280b30e12) (w 0xc0e198831685c3 0xd5e12a88f106d5 0xe8a1ebc01910c5 0x6443443a38032)))) (q (q (q (w 0xb1400c81cc87cb 0x6412441cd990a 0x91e00c82468493 0x92a122c0190489) (w 0x640ac424b8032 0x55e00c815682b3 0xb5a0adc01902b5 0x6416c42d78032)) (q (w 0xb5600c82d485b3 0x247216dc01905b5 0x644d044118032 0x108e00c899e8837) (w 0x27ea212c01913c1 0x6438044478032 0x114e00c87068893 0x1a5a22bc01913b9))) (q (q (w 0xb142dd446f8032 0x6162800088f3 0x170a245c2c50b81 0xb142a9448d858a) (w 0x12f616286868937 0x23aa262c2c50c8d 0xb1432944cd858a 0x13a616285f489a7)) (q (w 0x16e2275c2c50b69 0xb1452d44ed858a 0x13e600c89aa89ef 0x2ae227dc2c51469) (w 0x6403144fd8032 0x14061628b2280c7 0x1fa283c2c51611 0x644b5407f858a))))) (q (q (q (q (w 0x7fe16281fe8a13 0x1632285c0191151 0x6433a450d8032 0x145e00c89ec8a23) (w 0x27da290c0190cb1 0xb1423845238032 0x14d61628c7088e3 0x31fa0e0c0190381)) (q (w 0x64366453d858a 0x1526162891e8a8b 0x192a2a9c2c50f79 0xb14094455d858a) (w 0x158e00c8ada8253 0x2d4a2b2c2c50c61 0xb1425c45698032 0x43e162810e8973))) (q (q (w 0x31da120c0190481 0xb14043456b8032 0x15be00c8cca810f 0x3412172c01905c9) (w 0x640dc45738032 0x15d600c8be68373 0x277a2bbc0191279 0x6444b45798032)) (q (w 0x161600c86a08af7 0xac226cc01909b1 0x6424442b18032 0x116616284588913) (w 0x3ca16fc01905bd 0x6452540f3858a 0x163600c869a8b13 0x2b3a2c7c2c50c69)))) (q (q (q (w 0x6426445918032 0x164e00c86b48993 0x121a2ccc0190cad 0x6442944878032) (w 0x12c600c84b08b3f 0x248a17bc2c505ed 0x6447f45a18032 0x16ae00c89d48b4b)) (q (w 0x23e1628019011d 0x22122d9c019138d 0xb141ae45b58032 0x641a8435d8032) (w 0x35e00c80d686a3 0x2542067c019019d 0x640af45b98032 0xb1400c818882bf))) (q (q (w 0x94600c82508313 0xa320b7c2c502dd 0x640ae428d8032 0xb1400c822c82bb) (w 0x48600c8120845b 0x9a20bec2c502f9 0x640f642698032 0x43600c810c83db)) (q (w 0xfe209cc0190271 0x6408543f98032 0x16ee00c89bc8217 0xf9a2dfc0190d29) (w 0x644db43e78032 0x124e00c84928b83 0x54224ac0190929 0x36a0a8c2c50032)))))))) (q (q (q (q (q (q (w 0x6416040db8032 0xb1400c814a8583 0x69e00c81a68297 0x22616280190111) (w 0xd6a162c01906e1 0x64217435b8032 0x6600c84e486e3 0x111a1f0c3e10bbd)) (q (w 0x2e7a035c3e500d6 0x71c16e4347868e 0x76e0b881da85bb 0x148210fc1a3043d) (w 0xc4c123442f8a8a 0x69e0d387128627 0x1e638980790f01 0x5cc3c189171949))) (q (q (w 0x1d442c9878889cb 0x170e43d80628a43 0x2d722e7c27b0941 0x7c41f45d3856a) (w 0x5cc1cf872f07ee 0xedc4c08381181a 0x1e240b5827b003a 0x321a2eac4450e9e)) (q (w 0x9d413988ed07fa 0x1cbc00f803f00e6 0x1e240b58c0d02e6 0x48c1bd82fb0baf) (w 0x24ea2ecc4450e9e 0x1b1410e401b8036 0x209c61783d70ae6 0x1f3400d852906b2)))) (q (q (q (w 0xe041e888330192 0x1764023846908ca 0x2074222874f0baa 0xb0c231421d8f3e) (w 0x12a43f0838500ea 0x2074224814b07ea 0x230c02a837d0f3e 0xfd203ac16d08de)) (q (w 0x154606807514ba 0x1d623788c30f12 0x1e240b885d70e9d 0x1d403180590bab) (w 0x8743c481730e5e 0x174c4df882680eb 0x1cbc2ea805900c6 0x114c4bc882d02e6))) (q (q (w 0x1e2406487cd00ea 0xbea02cc21d1066 0x39a03ac0990722 0x303423080750012) (w 0x1d3c02c838102d6 0x172416c4059888a 0xedc1c280a11222 0x8640ff40758646)) (q (w 0x87602788cc8433 0x20ca191c0f10b71 0x163a1c8c7fd051a 0x5d41f345c994b2) (w 0x174e33e809282eb 0x175618b80310631 0x1d3c2ebc4af0891 0x13ac2de45d98e82))))) (q (q (q (q (w 0x30c402e871e8bb7 0x32ea2eec271198e 0x32a2efc34d0696 0x15406b45e18c56) (w 0x17ae23281868bcb 0x20742e588c10399 0x16120e6c4af0f3e 0x40c24645ed81e2)) (q (w 0x1f0404780a309f2 0x24c2e582c50f1a 0xfcc1e98510811f 0x5ba051c0930cd6) (w 0x12441f8839909d6 0x1622081c2c50206 0x11d4266416f895e 0x172c1628553030e))) (q (q (w 0x119422444918126 0x17c664c87748bdf 0x17ce3a681710f0d 0xdc17a84230889) (w 0xd7c1a944458192 0x14241d2840d108a 0x1ac13c89ff0142 0x18ac01b827b0546)) (q (w 0x5143ba43538196 0x300407e835304ba 0x12a42d38bd90abe 0x15f42c38501108a) (w 0x11242d586c50b9a 0x32c2d085770aea 0xbd45f8876f07ae 0x5c43c480370be6)))) (q (q (q (w 0x5c42f98bf1088a 0x6cc16a40fd8192 0x2ebc5eb8448828b 0xd7e17f8c4a86a7) (w 0x134423f81690e59 0x5ec0b5835306be 0xf5c34680fd02ee 0x5ac465812a82d3)) (q (w 0x168207ec0fd02d2 0x5ac5a5412b8afe 0xccc0fc815082d3 0x32c06687e50c2a) (w 0x32401b814b0332 0x54419a80cc82a3 0x42406480370296 0x3244958cda8297))) (q (q (w 0x1d3c0e4845682a3 0x34041b5873b0662 0x1d220bdc74104ea 0x25ec1da8541061e) (w 0x1d1c02a83f30abe 0x24c362866b0af6 0x18c12e874107ae 0x2ee41a5836b04e2)) (q (w 0x364399874d02f6 0x32d4663815102d6 0xabc151417b81fa 0xffc2f642af8576) (w 0xabe15c82af0282 0x2742c280f118b9 0xabc4ff83ff058e 0x5ac04d85d908ca)))))) (q (q (q (q (q (w 0x12bc0bd8cc7196a 0x3f406c87410e9e 0xd14030873a813b 0x331c65a80fd013a) (w 0xa0c257813080c3 0xd1439d874f0212 0x1314462409d8662 0x9f423d8475173a)) (q (w 0x108c371892f0a9e 0x114c0b7822d04a2 0x12bc2bf81b907ae 0x1cd43a182eb0e9e) (w 0x3643a0874d00c2 0x2ee40e780c9006e 0x331c07e8cb502a2 0x5ac5dc827506d6))) (q (q (w 0x18404e8cc702a2 0x1d0465a87330e9a 0x32401b80fd01b2 0xbcc2a7863c82f7) (w 0x12bc11681c102de 0x47439a87430e9e 0x52c0648037196a 0x5ac1b5827100c6)) (q (w 0x47466387350e86 0xdc65a8733013a 0x8b43a7409d8192 0xa7404e82eb0e6a) (w 0x3643a0874d00c2 0x11a2030c0fd02f6 0x5a42ec809d88ca 0x18607e80d900c2)))) (q (q (q (w 0x16f206cc2fd06b1 0x7e42b684eb09ea 0x3f60c9828303e6 0x52e0cc8c9f0179) (w 0x1f41ec83a705f9 0x12141c0803f00e6 0x7243474169804e 0x20cc40487df09a2)) (q (w 0x2f20b7c7870dc2 0x12bc02c417b8aa6 0x22ac42f88d08393 0x15142a18655042a) (w 0x15d4401830f192a 0x1b140e4880b096e 0xfd467583d70dea 0x24c346866b09a2))) (q (q (w 0xa4426d816f07ae 0xf440238169087e 0x1cc1f183d9074e 0x34423284850702) (w 0x4bc0768627026e 0xcc414a80bf01ca 0x227401383070dfa 0x1840cf81cf04ea)) (q (w 0x23b2068c16b0192 0xdac0a18305007a 0xd2c1a688ec82d3 0x5bc08d816882df) (w 0x5a60b5806101a2 0xc1465c803d0955 0x5a42578ce106d6 0x12a4068816b00c2))))) (q (q (q (w 0x51c070846882d3 0xdac1fe81c9807a 0x25a41fe806084a3 0x5ac1b584a904a2) (w 0xecc258425180c2 0x128213ec3ff0506 0x2e0c1b0827d0182 0xcc41a5834d15d2)) (q (w 0xdc254816904a2 0x188a060c0d10192 0x5bc57483610382 0x324198834b069a) (w 0x28ea0b4c0c101a2 0xf9422384b108ca 0x23b45c182830afe 0xdc574862306c2))) (w 0xc1417580d10192 0x1840b5816906d6 0x4a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(2,1277980),(8,129205167054999),(9,1908873),(12,517963990832963606),(13,128657491197966),(14,120410952818802),(17,6789163015433339715732),(18,7969898751338826875028),(20,129208119844978),(26,1010262439420710375717817466898),(27,12214255649),(28,196828017123363),(29,199027308847139),(34,53199082463666751791022216),(36,128649974718489),(37,463901001343295505),(43,118208171557009),(44,968360791370596385),(47,59848248285546204701524104),(48,14429650977),(49,1425454),(50,14362140743),(51,102816082419832),(52,199018853261347),(53,63473070155292609173970966),(55,64684246675877798286196767),(56,124259041951827),(58,4442382558280914536942346432864294),(59,62871116281940435107168392),(60,13577839553035607859230),(63,1842004685469507611),(67,4206118886174890352650),(68,282281462117727544507394940950),(71,6715024700085329190937),(72,86867257327646),(73,428),(74,102816485294234),(77,121510666362994),(78,14429577305),(81,5167644686),(82,102816619552927),(84,7674638252319962136712),(88,1504322682400514062),(90,14462634693044667080722),(92,1753174),(94,247715023680618510),(96,532370438437291167471528288289),(97,10671571089),(99,1058470170803470504),(100,183),(101,432),(102,517946946456313882),(103,409868250168680467),(104,7932861146904088682529),(105,1540297599927115798),(106,986403777450082318),(107,986403769262792718),(108,1058472920656568463),(109,767611684168065468537604784168),(116,8154420248466060157078),(121,1012721392360838498943123038222),(122,1053962170175938590),(123,10551803340134145040398),(124,7969768146949633114257),(125,22415532106),(126,61479127524810860449049741262502297618),(127,563012631691485213),(129,55501069840783000811565549264528728091),(133,65893320177534707198853134),(134,563016481592795165),(135,27202970916779489044348938),(140,981902928750305422),(144,563016481593188412),(145,968391028141899890),(146,14315155341340563955801),(147,56826191963904516446953612),(148,1751932692922097691),(149,4612231017210124361753),(150,129208187412594),(152,309521584070553912365539541018),(154,70726772624412777812230184),(156,66527366406200),(159,481917599077490714),(162,11437445227251558137903),(165,460561451427035100888181194774),(167,32989308600346),(168,95118293139601),(170,986406528108871734),(171,1288047087694594062),(172,1288047087694561294),(173,1288046537603203086),(174,100955858448327417111240721),(175,3800479689180522496022),(176,1058472368820052110),(180,4442380074545216494669709486202913),(183,103915124400252),(186,25840603840534),(189,117570065252510226796625930),(190,2535566149850188328264132368547871),(191,86871083253793),(193,10671562897),(195,720928),(196,309517352276634317414853787679),(204,34758794277445106609111062),(205,14905419600110310195234),(208,14362312793),(210,981863889644036127),(211,70729023347899136326623248),(212,12081004712),(215,1017933926738837618),(218,1053959970750283865),(219,1324114368627277863),(220,68727262240860),(221,111834198644026181065531442),(224,563016481593065532),(225,842274296999182481),(227,118210050777247),(228,36558131067671345587750114543952601231),(230,1062189127144403873910768263191),(232,606222),(237,47831910178841),(238,193524516454432),(240,124258908258418),(241,128104850071694),(242,8375664084311025746090),(244,97318524092432),(245,247723820377620494),(246,573454),(255,2140029502325308669962),(256,10994736874783114616842),(257,14905446625006609326090),(259,247614305093047990154204168202),(264,8633913992795529773222),(265,981870486713802783),(268,4021651442138723008522),(269,1040455772965273766),(270,396357452293210129),(271,8670811987840976789619),(272,842269348995481720),(273,120409073991837),(277,120409074057373),(278,37783396492967746384183329),(280,968389380351017102),(281,1819518574713471015),(283,963870386419859479),(287,120410617364555),(288,3288653839),(289,16442949781),(290,1360113478899417126),(291,1360113478899417102),(292,1360113478899384334),(293,1360112928808026126),(294,14564114486),(295,31133049957870934872547342),(296,4442380073638153177062864904658977),(306,115458788237401),(307,562081301574764766021884788850),(308,8486322008206633984042),(315,129207784415402),(317,120410953375858),(319,12618036865013211652127),(323,102816485367922),(324,11289920813158069854226),(325,104580717184511244448808986),(326,8120885280),(327,13355960682153648021546),(328,134155586650226),(329,13208706482936276795430),(331,100067639189619),(332,134155586912370),(333,1360112928807968785),(337,134154512908402),(338,71032472414033342697488407),(341,129208120270962),(342,127243722429311588778786836),(344,1288047087694561297),(346,15705333875),(347,102816753819818),(351,124808731189362),(352,12214534198),(353,119860996235379),(354,1288079523354763275),(357,65893172468450491483480111),(358,120410819158130),(361,544750443698991235197847158899),(362,1396146674501828646),(363,1396146674501828630),(364,1396146674501730326),(365,1396146124410372118),(366,119861197267103),(367,91282533294879697443012622),(368,51509958094007308731010578846201298954),(369,1040449723436286066),(370,1035894442466934840),(371,13651540942794041221170),(372,13909362977973501091862),(374,15436898419),(376,1017933926604423282),(379,299611715936415142285970522137),(380,8486322015906839584791),(381,14228750536),(382,119861197004915),(383,118208238706833),(384,1058472920253874290),(385,1414234190802993194),(388,127005338452127),(390,297137347494716228791800496162),(393,91276150149420264703877134),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,124259244064882),(399,32438948806682),(400,127558852591759),(401,85215305531423),(414,23624130648),(415,67133519155187911042231414372339908647),(419,121510666338515),(424,5905784849),(426,129207784276138),(427,777481961752963220729441509426),(428,129208120172658),(429,259998239105344323154411257887),(430,309521584107483444703006220322),(431,8043748778028850454544),(432,8338914727845095194738),(433,842273197286178931),(438,71032915284528045936205938),(439,8671010166018542305394),(440,8782565635006407006921444039057430),(441,124256894992498),(442,810742502202245148),(443,1040434330005135475),(444,120411020517490),(445,14430052505),(447,119311240405195),(448,119311441690777),(449,118211191816345),(452,11142315338119512449038),(454,61484056442545548688442607980019204146),(456,14362312736),(457,14832836817),(459,990912328102273181),(462,11812593815),(463,121510733349021),(464,7505368049962024103468111245991975),(465,517964540790104090),(469,102815746965619),(471,12081045679),(472,118208171557017),(475,986407080079573106),(477,986406526230118514),(478,15503581329),(479,986399382491603098),(481,1017933376915914866),(483,12765628834200420605963),(484,12175328519691929477130),(487,6936818041063652671602),(491,413),(493,8670956114024571551858),(494,129207784546474),(495,111611974123661),(496,8154384206473894936712),(499,1288055334031802390),(500,8670987648570161209459),(502,8707854109071897624651),(507,990912328974811250),(508,563013182521401386),(509,1712272),(510,12416549017),(512,6789217066325919375504),(513,12766200861174904094746),(514,1053944579131490446),(515,1053962723690496115),(516,8633760840166997958711),(519,6936818044912748806259),(520,17594266599438),(521,12470404365078758055954),(522,282280555275775397087943393298),(523,797233351915683870),(525,6174736416),(526,1058472920589369458),(527,986405979695562867),(529,563016481593032760),(530,68725584363552),(531,103371644061172647422779414),(535,4612082383026573926414),(537,12214255646),(540,102816485163122),(541,7859263322892843270280),(542,1058472918106128498),(543,16443449524),(544,102816485294194),(545,193520154026016),(547,30790016974870),(548,753752),(551,103371643899066700337438802),(553,420),(555,416),(556,58492806448859153689008830083917561870),(557,1058470171877269679),(558,1053962723757604978),(564,14497276047),(567,424),(568,62476251402708054862894843430483329058),(569,64684246675877803252834334),(571,128649974718551),(572,218255339962378),(574,247616118444883924500303011850),(576,826975986466621510296661459014),(579,333283966692048910),(580,8120926295),(581,222653386473482),(582,224852409729034),(584,20106601902535277141803227785355059223),(585,517973337956999210),(586,8486484121854327742506),(587,119852807954519),(589,7464233779847474707332665858228296),(594,463901001343385614),(600,63779392602162),(601,13208413755560050876454),(604,1837523629790265373),(606,307039356319764441765379637276),(609,1053929184693141537),(610,1824012830304206920),(611,199018785882147),(612,59380809293866),(613,4243233054552609906714),(614,1747451636638908488),(617,1837523629186318408),(620,68727597785180),(623,194620672491619),(624,194621209362531),(625,194621209395299),(626,111229809192420289259249681),(627,15705358563),(628,1769969634775760968),(629,213857293451274),(630,216056316706826),(635,1842155870734270482),(636,17594266632214),(637,37782953631507184999530530),(638,517970588104065111),(640,37783396465973088802471970),(643,37783396502004084039286818),(645,8389484648),(646,517972787932479526),(648,753696),(651,66528238952536),(653,13208413748962376736809),(656,86871887839262),(657,747805852612901954708832616486),(658,15638249672),(659,15638003880),(661,7969714099905478385800),(666,1824026575273435208),(668,1058470168789909645),(670,1837537374155546696),(671,6899870500373311791134),(674,8389484592),(676,14942074387581001416719),(680,1630361895557619754),(681,14351814606019314769930),(683,1058470171877408940),(686,30225322453892447099748362),(689,517972787932512298),(690,30225322453892447301099559),(691,842274297200484505),(692,26391433527334),(693,6107537440),(695,11142815284410213326886),(697,66527366414392),(700,68725382578205),(701,8121016368),(705,102815746990234),(706,50583642456090),(708,563016481593196636),(709,13724918087124272185396),(710,56630755123222),(711,1837523629521952844),(712,58830449360938),(713,8388870173),(715,12550791341),(716,58830785044567),(719,8080367507011749019670),(722,981871590386171934),(729,68727597654103),(730,852016),(731,1504281448701050927),(732,25840670990362),(733,47834259308566),(734,14315123789751604543522),(735,8389353504),(736,68726658138172),(737,95659659354134),(738,15089887040847405711394),(739,1053929182612791326),(740,123322756476144509801652294),(741,3514655),(742,3547451),(743,990912328974418034),(744,96217939001497),(745,343),(746,1414163272303001611),(747,8389353560),(748,119856968695832),(749,30225064149929771279728650),(750,986385636918493217),(751,851272699087028240),(752,311),(753,3383583),(754,986403770269433887),(755,8633923006042299809964),(757,1777696),(759,1777756),(760,837756402578964513),(764,8486322008206566809616),(768,3350823),(770,3186987),(773,247723820176367641),(776,108207494967683582631239770),(778,3547439),(785,98967590600824),(789,3547447),(791,111229809129357253850562576),(796,463901001410535438),(797,1693419988129865753),(801,3318099),(804,788217906391629969),(806,1657393390201667677),(808,463918594066341905),(810,563008783870550058),(813,15638077608),(819,10551929453568162258970),(821,3514703),(824,8633859946850014077069),(830,3514711),(832,3416411),(834,3514715),(837,968376734893449369),(850,102816283861146),(851,3416427),(855,36271648796553706417479720),(857,13651153631026661179442),(860,3481963),(861,127558852731055),(862,6288294709540321106910483858055195),(863,1058448728514674830),(865,1053945129088696474),(867,1072103831903888079218748375054),(871,127005338452137),(873,3022907),(874,3416435),(875,819723859510845494),(880,14630715485),(882,1657453316336844830),(883,102816753819802),(893,50031738748957),(894,842269898684211353),(895,463919145969516558),(900,11437373169657520209951),(911,120407194837134),(927,11437526291494759424041),(968,11437499272096421175318),(1000,13651153631026661310514),(1010,517946396431958042),(1016,11585037196439035723823),(1018,1585393527033741344),(1035,846853145309220564801958363154),(1039,117660227149882),(1053,196819561537571),(1056,3383655),(1058,1035914785915191329),(1070,8486484160886587252763),(1072,1657391190238421009),(1075,396364600662482975),(1077,1504321037227180046),(1078,10738720922),(1080,1540278906014588953),(1083,3481959),(1084,10201276503),(1085,25840670990358),(1091,3547423),(1092,11142297321521979711530),(1095,79172890517519),(1100,262474119626695491017844785186),(1101,127008761258150),(1102,103365435662481),(1103,409860003831472150),(1106,1035907085977919535),(1109,14020088512500382261301),(1112,102266998014131),(1114,101166882226237),(1117,968361891486441614),(1118,1612355193965133894),(1119,86871083286543),(1120,3514721),(1123,3449143),(1125,120407261962397),(1129,3481903),(1130,127008761372831),(1131,3449175),(1132,3383639),(1133,14020088509751536082989),(1134,111833681743350910123655184),(1137,117659958714422),(1139,3416445),(1145,986391133402873998),(1146,1062978718233223343),(1148,3383631),(1158,8043600154838469697559),(1160,1612355193964904486),(1161,12987232994301338918942),(1162,8633787858466026315806),(1163,711647909250457630),(1164,116560246309013),(1172,129204428857517),(1173,101717040799896),(1175,3449203),(1177,981884784928358430),(1178,119854821253149),(1179,128657491198027),(1180,8486484158686758821927),(1181,1504330933032943630),(1185,3652689537967054798858),(1187,86869271273502),(1188,13872987458213081710622),(1189,103916399476766),(1191,1040418382992457758),(1193,544992183451910169),(1195,5829855740959857762334),(1196,13208332681418425950255),(1197,1711436585663037469),(1199,96216797241383),(1202,544759510679549847462653173908),(1208,1711436585058926652),(1211,202318528995376),(1212,3449191),(1215,7969808679346279465096),(1217,120410617782426),(1218,481918149437284378),(1219,6789122479188201341073),(1220,8043618185727237677083),(1223,8634112156672665083962),(1225,8634112154473641828406),(1226,102815948423322),(1240,1630371791766306890),(1242,91277847448039477437923375),(1252,111061144649821),(1253,202317388111945),(1254,13872987458213014601758),(1257,1585353940453818398),(1259,15503999127),(1269,15571149026),(1271,96768768680081),(1279,14497276114),(1293,1058466873409683661),(1295,846817485871673480282282582086),(1301,11812593834),(1302,1540278906819895321),(1307,202318528995432),(1309,118761684885527),(1310,104576695600647841765384221),(1311,14430126223),(1314,127008090284185),(1316,14020088512500852416604),(1329,1630361895557636173),(1331,222108463186019),(1334,127008023134361),(1335,14362542169),(1339,127008090284182),(1345,129205167038618),(1346,202318528970829),(1352,193522435358749),(1368,12550660253),(1378,53199119357155448965939336),(1382,1058470170803519662),(1387,13651153627726985224245),(1390,10551929453568162258958),(1393,14564376781),(1395,103916332564659),(1396,124806650757288),(1398,59380607942688),(1399,193522167373856),(1405,12618090910408166268950),(1406,202318260527152),(1408,3383355),(1410,1058448728716075162),(1417,8375664079363223412878),(1419,86871888756769),(1427,193522435842080),(1429,15503999151),(1432,96218408689806),(1446,837748699420827695),(1450,11437499272096421175334),(1452,1058470171944501402),(1454,15503999119),(1455,128108541436054),(1463,86871082655759),(1464,183625354764302),(1467,12617969311018801094687),(1468,62871706577752443885592712),(1473,837768498281513018),(1474,96218006151318),(1475,96218006151321),(1476,1035914781552861214),(1479,56523923687580202316316702),(1481,810742502202261534),(1482,309521584107551004197323767858),(1486,1693419988130259000),(1488,128657559011482),(1490,15638143144),(1494,15638143161),(1495,85772108242972),(1497,102264782659642),(1505,224308023312483),(1510,13355929156955920621615),(1511,118209245347999),(1515,14631010397),(1516,119857371389982),(1518,819741997224288271),(1528,86871619870750),(1534,1585355589789130782),(1535,851272699154243614),(1536,1058472916629209118),(1538,115459191160925),(1540,65288783476248604570755208),(1542,86871888592929),(1544,1053941280395296874),(1548,96768767614991),(1551,126452159406151),(1553,127008760987814),(1555,963870386016215063),(1556,8633913996085943459883),(1558,247605237042488134778759692312),(1559,15436054633),(1562,544755279439118145865691332752),(1566,1035926881885814886),(1568,1035927977906790439),(1569,3473467),(1571,103365905481785),(1584,13356005718149585920047),(1587,96768768680078),(1590,123617129618052973334986786),(1591,206716307021912),(1593,8043744286519219970071),(1594,129207784399023),(1596,66497856833787026402918545),(1602,193522167259168),(1608,111829881506892948957519927),(1610,128657491050589),(1613,108203104088588605979025455),(1615,837756396002205711),(1617,99517682008208),(1626,86871888822305),(1627,981886981401468955),(1630,10201563225),(1631,10469965917),(1632,193528677466144),(1635,86871620321313),(1639,981868291314917409),(1645,101166680875153),(1648,981888633891168346),(1652,981886981669904411),(1664,842274297200484497),(1665,1504321037226139662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571129 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdec562839f0391 0x184128827d803e 0x5a60b5816906d6 0x259422f8437068d) (w 0x38c1c98b7884a3 0x9464b282510702 0xdcc08d8c7915d1 0x38422f82c3068e)) (q (w 0xc1445882510132 0x18405f80c906d6 0x9460b480d102d6 0x42414181310c45) (w 0x5bc5c18ae906e6 0xd345ff8ce115ce 0x5a412883310696 0x34406480370182))) (q (q (w 0x7c17e8ac48183 0x2b1404d81c88263 0xd142b38131003e 0xd1418281a904fa) (w 0x5ac03080c10ace 0x9cc0d440c181a2 0x25c05f89868263 0x3440b58131060a)) (q (w 0x782060c0610182 0x5b45c940d187fe 0x304002413186ea 0x24a43c1416982da) (w 0x2e3c2f883370b82 0x1d20b7c751097e 0x3fc2b9877b08ca 0x9e42f082d480eb)))) (q (q (q (w 0x1d43ba82090652 0x1e1c60087810366 0x72619c81c080eb 0x130a0f0c4bf045a) (w 0x18c0f0807509b2 0xbac60684bf02de 0x32401b87510ede 0x5a4139836b0f0e)) (q (w 0x18444e813102d6 0x251c5ca40758182 0x14ec3c141698f0e 0xa0c0b485c109b6) (w 0x15f457382a282d3 0x1bd43bd85af04f6 0x3fe19883d701fe 0x30342f884bf02d2))) (q (q (w 0xdc1a18227046a 0x1d4403a83310192 0x252c1a741698182 0x1d60b480750182) (w 0x1d40b4c16d0009 0x15ec3c040758182 0x1e1c2e0810d129e 0x1e1a0b7c4bf066e)) (q (w 0x9740b7410d821a 0x12fc08680ff06d6 0xc14064816b0eea 0x3034002806100ea) (w 0x304002816d0182 0x3004444878081ff 0xa1c22085e703e2 0x43603183410346))))) (q (q (q (q (w 0x181429182c90741 0xbcc63685bd0d3e 0x7041168a490676 0x1854497810d0afe) (w 0xf5c06584530dea 0x1df43b78787097e 0xc2c14e80c9006e 0x18c002825d181a)) (q (w 0x5ac1a0836b04e2 0x18403a830501fe 0x22642b640758182 0x5b403a40ff8e7e) (w 0x5ea03ac0c1000a 0x7cc0d685bd0252 0x1854123824903f2 0x100458b40c18196))) (q (q (w 0x5ac030830500ea 0xd1c0048462821b 0xdec07280e9073e 0x5cc39440e9817e) (w 0x23d420b854502df 0x1641b5825d0616 0x51c1f583df017e 0xc1408680e9186a)) (q (w 0x5ac0d18061012e 0x5ee03a8b170696 0x10141fb82ed0a71 0x1aec1ef817b0236) (w 0x5040a380070006 0xdec07480e50a4e 0x25c1a5810d017e 0x5ac0cf81a3060a)))) (q (q (q (w 0x3a603a8b1700c2 0x2fc1fe80230351 0x2600484608047 0x8c020838101ce) (w 0x1840b58147017e 0x4360748075162e 0x5ac086834d0045 0x3a403a8b1700c2)) (q (w 0x121405f8024821b 0x2c5c030816b073e 0xcf2012c10d00ea 0x5ee23283d70d1a) (w 0x87c2a2816f0b8d 0x12a458b809b0b12 0x8bc09e811b02fe 0xd3401280c904ba))) (q (q (w 0x5ac02c80e90046 0x2fc03a8b17021a 0x5cc393411b80c2 0x1b8c53b8949173a) (w 0x12a422483d708ca 0x9404d857f05d6 0x5fc05f810d00b2 0x8c1a6811b06d6)) (q (w 0x1840b58b1701d2 0xe3c17d402580ea 0x1cbc0b9878880b3 0x46e05f8060821b) (w 0x1840b5800901d9 0xccc15640098236 0x6ac02f413d8b0e 0x2dbc06586150492)))))) (q (q (q (q (q (w 0xe145b781ec80bf 0x17c031816f80ea 0x97400480df0236 0x5ac1b5826b00c6) (w 0x3a401281a9069a 0x17e0308075162e 0x4f20cfc4e5034d 0x1c6c060856505de)) (q (w 0x64c12484530e26 0x3060658615048e 0x159460085a30375 0x1dd43c0855f09a2) (w 0x91c12480c102e6 0x31bc0cf8b6f0c72 0x1b143718615125e 0xf5c06584530d1a))) (q (q (w 0x5fc12e81e703be 0x144c2da40c188ca 0x185412481ab03de 0x15fc21e413d8196) (w 0x67e2898b5f0b36 0x140c2bf83591149 0x14d40cd41bb8b36 0x14742ac88ab0b62)) (q (w 0x7c41aa84db0376 0x67c0f781ab0496 0x1b8c37a861512f2 0x97c3918715034e) (w 0x5cc1eb80cb08a6 0x2dbc09e8917169a 0xa54060836b0662 0xdc0bf808d02d6)))) (q (q (q (w 0x1194074811b0192 0x18400480df00ea 0x17c0e7819d004a 0x1c9c0b98078811b) (w 0x7c4207832905c6 0x18e43628615048e 0xdc07483d70196 0x2c5c1a2811b0192)) (q (w 0x159c5b7825d00ea 0x1d458b8061011a 0x36429b83be80f3 0x95412c8b5f16ba) (w 0x6f41088b1703de 0x9b41b58567025e 0x17c0ce807900c6 0x5ac004848501be))) (q (q (w 0x1d458b8061004a 0x11a412c40098236 0x3840b7846080bf 0x46c03080250012) (w 0x94070805f00c6 0x54004836500c2 0x24070811b08c2 0x1d40868061004a)) (q (w 0x5600e809a8013 0x200c41384af09a1 0xf5c31c850f0d1a 0x4bc1b5825d03ce) (w 0x8c1fe81a9013e 0x74007800d008e 0x11a4232805d00c6 0x22ec1d880bb0246))))) (q (q (q (q (w 0x1041f683f28047 0x1a3433584d117ae 0x15541fd83d70126 0x15ba012c37309ce) (w 0x32c2c286151272 0x9414a868b17ae 0x8c0ce85270a1e 0x18c00a846507fe)) (q (w 0xdec2348383147e 0x174006800f003a 0x3c445d80470192 0x32401b82ff0762) (w 0x56030800902d6 0x328c07282bd06d5 0xbfc02e80030047 0x5ac45d8015060a))) (q (q (w 0x5603080090176 0xb7a011c3050045 0xbb41728acd1882 0x3941758bad0a1e) (w 0x32c30a8023013e 0x120c08b8113093a 0xbf451f806308ca 0xc006800f08d2)) (q (w 0x2ec06482ff00ba 0x8e1d888bb008e 0x54030800902d6 0x5612980628013) (w 0x1222012c5070ab5 0x1b14371859b0c9a 0x1082020c46d07ae 0x17e004816b0876)))) (q (q (q (w 0x128c030cc950891 0xe4c04c812f06fe 0x2c07680e508ca 0x9d4013807300fa) (w 0xd341a58c11060e 0x64402407582d6 0xbec21a84a10546 0x2b9c00580770752)) (q (w 0xd1406480090172 0xd341a58c1104ea 0x39421f80a108ca 0x4dc099803f01de) (w 0xc1c01380750276 0x5ac1a5834d1822 0x9e07883e68033 0x2dc3c1817b0282))) (q (q (w 0x39404980a10b96 0x9c403680631812 0x3044182809706d6 0x6444e816b007a) (w 0x17bc66d80f8807b 0x304404b81470952 0x6444e816b19b6 0x38c054406d807a)) (q (w 0x14ac56240758726 0x5ac0a38075003e 0xc146088273007a 0x1d600c889d00da) (w 0x19ac1fa83850641 0x196c09c80931042 0x374562807d008e 0x20ac608827300ea))))))) (q (q (q (q (q (q (w 0x5ac03682eb060a 0x6444e80090172 0x232c0304019807a 0x1e0c0da816b007b) (w 0x2400c874902e2 0x5cc01e87828033 0x11dc00c872902d6 0x1d2200cc0090172)) (q (w 0x5e439481770306 0x6600c87670986 0x11dc3fb403d830e 0x1b623488ba80c3) (w 0x614415846d0fee 0x161203ac03d08ca 0x20b203bc4f91476 0x27fc1ff80798d66))) (q (q (w 0x1f6c14184570daa 0x1f641580c90f8e 0xffc22b86d500f1 0x8ac64a84d480f3) (w 0x644ff807904f2 0x1f41eb868d1056 0x1f6179859c80f3 0x11ec23a81350a02)) (q (w 0x1e642bf857912b6 0xf5c37a86e30032 0x27e1ff84b0811b 0x20b425f81c90119) (w 0x3243e380790ece 0x119401e40799056 0x17ac1db407980f2 0x1e400c80bf011b)))) (q (q (q (w 0x40c24884f880f3 0x14442e5866b095a 0x1e640c3809308f6 0x2a640280191022) (w 0x3243e3882b00f2 0x61c03080750f06 0x3c42cf40618032 0x184024874880eb)) (q (w 0xcc2c8403d807a 0xa0c16d40498062 0x75c0e9824480c3 0x2bc22684f680f3) (w 0x3062cb8062815f 0x18a06cc20500c5 0xd241e740dd9656 0xd7421140df84ce))) (q (q (w 0x1e0427e877a81c3 0x9ac49440e38ef2 0x6dc24585fe81d3 0x14c08280bc81df) (w 0xbcc0db85fd09da 0x18ac141879105b6 0x2cc03040f98196 0x207c21287e080c3)) (q (w 0x172426a411b8fa6 0x644125412f815e 0x238c16041338326 0x4de28a8040826b) (w 0x202441285991055 0x4ee05984f88273 0x172c3c382b10e59 0xfd209ec093051a))))) (q (q (q (q (w 0x19ac2268787111e 0x24c09e8187051a 0x50605982a4827b 0x20920b7c8d9089d) (w 0x11b43ce81718112 0x2bc2c7417b830e 0x67e246869e815f 0x2cc43d41a789c6)) (q (w 0x6de0c48804836b 0x1ee40ddcc850921 0x230422187d50fbe 0x7343e641c18126) (w 0x13e428886e1095e 0x11940ae41c98126 0xa242a4862082bb 0x13520e7c2a10106))) (q (q (w 0x122c30441df8976 0x19ac0ae41e18402 0x32c0498187110e 0x15c40cf84de82bb) (w 0x14a425484a107fe 0x1fc0ef858e833f 0x61c1eb84f90d1a 0x1f2c41980b303cf)) (q (w 0x156a0f6c8190f3a 0x135a0fcc4f109e6 0x77c64284d308ea 0x2d540ea80da840b) (w 0x8143008c6d0b3a 0xa0c2bf88db02fa 0x7561dd80b881b7 0x13e203ac07509f1)))) (q (q (q (w 0x2b4246421180fe 0xc5416d421f8422 0x11b40598074845b 0x3184419422f8172) (w 0x173c05c42359056 0x94614680b8848b 0x42409487ff0b79 0x99e029815684a7)) (q (w 0x1b1423a847b0935 0x9ae1eb8511030e 0x4240e4427d8faa 0x7dc2a5852e8393) (w 0xc4417384a08513 0x15fc2c485ad0952 0x40c26a429581e2 0x28405981d48543))) (q (q (w 0x5060a080b883ab 0xa8e26b846506f1 0x12bc212846500ed 0x13d427985ac80ef) (w 0xab61e38552854b 0xd2157c04702b5 0x1154029808b091a 0xd633e85cb02b6)) (q (w 0x1f82045c6d303f1 0x13aa0adc7d30b7e 0x172c09280cf058a 0x24c0c385110782) (w 0x33e3ea878f0fb6 0x1a644438d0302b1 0x61a092c68d11f2 0x1f641c58089025e)))))) (q (q (q (q (q (w 0x19ac1eb868d0faa 0x114c4bc80390126 0x1e6432a879e8073 0x2ba097c193032e) (w 0x1f3416081e703be 0x1a343e087b90f1a 0x2be049866b07ae 0x3be0e9819101dd)) (q (w 0x84434682051015 0x227c3ff879307ae 0x5660ad889f1012 0x81410f807f04cd) (w 0x20243c987ff1016 0x172c1eb868d0392 0x79e06481d38126 0x7063c781c10fa5))) (q (q (w 0x566064815903ce 0x5643df81c90f71 0x1c8c06d41598192 0x9c4100888f117e) (w 0x11c23c82570c0e 0x64c0f88217005a 0x5243f280cd02ae 0x1bd4371868d015a)) (q (w 0x231c04985cb1602 0x21aa06dc06308a6 0x7262f580930cd6 0x28427f80db02a6) (w 0x10c426040db82ba 0x22c0c4818709aa 0x197434481d10792 0x28c07b807f020a)))) (q (q (q (w 0x36c02a81330b72 0x32c34685cb0c2a 0x22e2478b010126 0x1234029845902ad) (w 0x1e3c3ea87e1040a 0x1a342e5866b190a 0x1f7c05683d70126 0x2cc05c808b01b7)) (q (w 0x106402c408b82b2 0x7a202cc45f08c2 0x6ac0c8825901f2 0x134080806305b6) (w 0x13e443d88c7008e 0x13fc14184530822 0x123410287e081ef 0x9640d582db050a))) (q (q (w 0x134031871b04e2 0x1a34463804700a6 0xf5c229841110f6 0x3dc3ef878f0faa) (w 0x284046408b8116 0x2cc05c808b02b2 0x9ec1b68ba0811b 0x11b40f640f78192)) (q (w 0x3c407b80b9030e 0x3de0ac80c909f2 0x3c425485cf103d 0x3dc27c8511030e) (w 0x23404585c302b2 0x1d623680748117 0x1e4408080ef05b5 0x93453b408d8506))))) (q (q (q (q (w 0x3be09a80a10192 0x1f3207bc08b0192 0x1a3407b8211040a 0x1ee43e087cb07ae) (w 0x22e064808b0f1a 0x2f0a07bc1550269 0x7ec2638591091a 0x20aa07cc4570d4e)) (q (w 0xe0402c41598812 0x202c2bf880880b3 0x2b8c20e415d8ada 0xbd4174863a83a3) (w 0x20243a0880b0afe 0x137c07e41e7921a 0x114c49782470712 0xdaa07ec0cb0c2a))) (q (q (w 0x7a612e823d0606 0x3f426f82a70ad9 0x1fc34f81e90712 0xbac0f58061035a) (w 0x231c49786150b9a 0x32c223814d0202 0x524141814b08a6 0xdc059816b09fe)) (q (w 0x22c00480b90192 0x2ddc1e9847c81fb 0x19f44338449070e 0x207c0d6c0330126) (w 0x7b6049866b07e6 0x1f543c78c9f0296 0xdc059814901fa 0x22c00480b90192)))) (q (q (q (w 0x43426d87d081fb 0x9b41388c2302fe 0xbac03081ab06ae 0x111c463892f0b9a) (w 0x52414184530196 0x32401b80b302d6 0x3820a5c0090172 0x1f7c40f87e10afe)) (q (w 0x240a587d50f1e 0x18c064808b006e 0x1a7c19f40e181fa 0x40403f81f30916) (w 0x3343f885d5062e 0x1734229892f0506 0xc4a07ec1910196 0x7a407e8199029a))) (q (q (w 0x32c2e6861502d6 0xa0c059844705d6 0x2e422988c700c2 0x3f606480370012) (w 0xbd40ac89b10e9d 0x115c3538a6f00d6 0x7ac3ff81b68297 0x2cc0a6810919d2)) (q (w 0x1c220acc0090172 0x56401b419985d6 0x4240d241598192 0x13cc23384cc834b) (w 0x2f341c38b770772 0x129c270881707fe 0x1fc1da869f0ce6 0x4040f580f90252)))))))) (q (q (q (q (q (q (q (w 0x2cc078814d020a 0x1a9c049867d0032 0x123c00480b908ae 0x24c2e580b307ce) (w 0x38427f80090172 0x324045803700c6 0x3e40ac83e681f3 0xdc05980930b96)) (q (w 0x22c00480b90192 0xed456640f980c6 0x19ac1f3814d07e6 0xdc05980930b96) (w 0x22c00480b90192 0x38407c82ab00c6 0xbac0d5835681f3 0x114c463844705b6))) (q (q (w 0x81a094c0cb0b9a 0xffc2dd8b7708ce 0xed41dc84f3094e 0x65418a85330a5e) (w 0x1a9c049867d0166 0x40408280f108ae 0x9c44bb810c82b3 0x136c0ac41b784ba)) (q (w 0x2405c80191656 0xbac45a4159806e 0x7c416c831b03d3 0x11c12c82570356) (w 0x231c059816b017a 0x2e406585cd08a6 0x80606480370012 0x5ac05981590251)))) (q (q (q (w 0xf5c36281b70402 0x32401b80090172 0x22c07c80190292 0xfcc24b81ac82b3) (w 0x53408481590ffe 0x6dc09481950402 0xf5c04986c50cd6 0x2cc0b581490032)) (q (w 0x2405c80c9006e 0x3e401480f90116 0x7b405c402981c2 0x1f5406480370012) (w 0x2f404580290f1e 0x32401b80b3193e 0xa40a480090172 0x1c6c1de808b00c6))) (q (q (w 0xa6045802902e6 0x1f1c61486550f99 0x5f4413408b9326 0x1af40c881b3101a) (w 0x7ec04582830996 0x32c30a8453118e 0x22e0648029007a 0xdc07e81b300c1)) (q (w 0x38606480090172 0x22c1b080af0171 0x32401484e700c6 0x20340c4882681f3) (w 0x1574152881c81fb 0x98412f82db0622 0x4bc07e89b50366 0xf5c37a803d020a))))) (q (q (q (q (w 0x32c30a8453118e 0x24c2e586670166 0x97c2ae415980c6 0x56407c417d84c2) (w 0x18c04583610172 0x3e601480c909ce 0x7ec25281eb01f9 0x97462382d882b3)) (q (w 0xcc407e89b50366 0x53409f8985032a 0x185422988c702b2 0x32401b816b0196) (w 0x3e40acc0370166 0x139c06483610172 0x18c045803d0052 0x4fc0e7898481f3))) (q (q (w 0x1e340a4810b113e 0xf406489890f7e 0x22e07c80630116 0x33a43c987ff0311) (w 0x13bc281410b8212 0x25e407e817d09e2 0x7ec2b4819508a6 0x4fc0ab82d100a2)) (q (w 0x24c2e5810b09f2 0x18c01e80290116 0x56405c408b81f2 0x324031808b0012) (w 0x1f2a045c03d0052 0x1f1401e8a370a2a 0xa41eb86c50192 0x176a07cc0c90f9a)))) (q (q (q (w 0xe3404282a90a32 0x25e418c85710ada 0x32c2e68453125e 0xa5441240858142) (w 0x1bd401488270a86 0x3f6229892f07ae 0x15c42b6842d0825 0x19cc07e84dd0217)) (q (w 0x114c49780b300fe 0x4bc14181010212 0x151c0fb849281fb 0x23426e856d0466) (w 0x3f43c882db0916 0x24bc463823b025e 0xa0c080810508a6 0x3f60148824811b))) (q (q (w 0x2cc084812f0111 0x2e4059807501fa 0x139c064808d06c2 0xa407c808b007a) (w 0x23629e84d48113 0x1fc3ff83d70d1a 0x33a43c985431396 0xf4084808910ba)) (q (w 0x22601483d70d8a 0x20942bf851f00f9 0x203441383330b7a 0x4337810b09ba) (w 0x85c0c981fd09d6 0xd8406682830fca 0xf5c37180c9091e 0x605c8453125e)))))) (q (q (q (q (q (w 0x1f64018077104d 0x119428d86e10835 0x13d415480850b7a 0x85c0fe856d0aa6) (w 0x33414187e509ba 0x13e4229892f12f2 0x236246808c810b 0x234017802d0a61)) (q (w 0x150c03b89cb0ffe 0x1a9c1eb86c50d1a 0x24c2e5815708ae 0x105415684cc805f) (w 0x20cc0c3847b08ea 0xbc405881d0ad6 0x1a1401e812f010a 0x2b404985cb0cce))) (q (q (w 0x2b4000807d09f2 0x22433384f90172 0x24c2e5803d09ce 0x2dda000c02901f2) (w 0x11b414a827901a2 0x150c13888250252 0x139c40188270e4e 0x22c0b9816b007a)) (q (w 0x1bd401b80b90166 0x24bc049867d07ae 0x324000800908a6 0x158a042c1090052) (w 0xb8425381f7076a 0x15c42b6819107fe 0x2e414184dd00c2 0x3c406480370012)))) (q (q (q (w 0x192044c101020a 0xccc2c540658012 0x11b436e81b90b82 0x219c32184cf08ce) (w 0x2e40598065102e 0x424049867d006e 0x231c49780890202 0x196064800908a6)) (q (w 0x6845bb82f100e1 0x32401b80090172 0xf4273808900ca 0x24bc46380930cfa) (w 0x3c4014800108a6 0x4dc65b4065810a 0x214032807199d2 0x19600080090172))) (q (q (w 0x21639382710401 0x231c3f2895f00c1 0x2cc05e804708a6 0x9c4317872c80c3) (w 0xf5c362820104ba 0x40328173010a 0x1352000c0290116 0x4140788283033e)) (q (w 0xf5c34687970202 0x8ba032c453125e 0xf5c34688250546 0x19401480c90f8a) (w 0xa442e80c90f8a 0x54c1f940658002 0x2161da80930cd6 0x9045988afd111d))))) (q (q (q (q (w 0x104416d80470356 0x231c58086c5010a 0x2d64032828308a6 0x401482ed01e2) (w 0xffc132859a810b 0x1454359857f017e 0x1b8c0328cb703ce 0x324229892f1602)) (q (w 0x4240428ce90506 0x61c235808c80cb 0x1e4c3ff80650172 0x414084808519d2) (w 0x196580868d0202 0xb041f883990119 0x26243e68b59076a 0x19ac03287c10f1a))) (q (q (w 0xbb458080930d1a 0x3c400080290192 0x1442032c101020a 0x5ea042c5cf0952) (w 0xa404280b90166 0x19408480f103a6 0x3dc4c440858192 0x1960648065010a)) (q (w 0x64c016821703c1 0xb606687e5015a 0xbdc23d84e90169 0x166c5ce8a8508ea) (w 0x1f043e586d70a2a 0xcd405780c90f1a 0x7c418f814f0106 0xbb407483550f9a)))) (q (q (q (w 0x1f1458086e30d8a 0x24c2e58157005a 0x8ec032802909f2 0xb606480010a52) (w 0x12a41fb85370461 0x9ec1db84650836 0x55c023814106c2 0x24c27c85cb0142)) (q (w 0x403280c9005a 0x20e03b87cc805b 0x216064802d03a5 0xa3406480830171) (w 0x32404287bf0f96 0x35a016c02d00ca 0x75c4a182a7013e 0x129431c8b5503e6))) (q (q (w 0x19cc08584df0366 0x54c099807f0d3e 0x24bc29481050202 0x2cc24780cb0c2a) (w 0x231c141800110f6 0x16e4016806308a6 0xdaa032c02d00c6 0x63c31c825d04ee)) (q (w 0x54c48681f105d6 0xb6c35e8b550e42 0x42442e89390096 0x114c46380630192) (w 0xa417680cb0c2a 0x403285b90506 0x2222032c02d00c6 0x21ea03fc31502fa))))))) (q (q (q (q (q (q (w 0x20e2dc80f103aa 0xb5412982ef196d 0x18e418a81f304c2 0x114c4638153094a) (w 0x324014893910ba 0xb6a042c1090f26 0x24e43ff808500fe 0x324084810510ba)) (q (w 0x32c30a8453118e 0x65c0d3407f8052 0x20c03f85b8810b 0x196016806300ca) (w 0x26245ee80b109a9 0x1fe031814901e2 0x16e2041c47b030d 0x24c346866b00fe))) (q (q (w 0xb406480631602 0x10c093402d80ca 0x177458b85df0352 0x4a40b5826d04e2) (w 0x3a4064803702d6 0x10c07880608087 0x2e4059814907d2 0xa0c17681730012)) (q (w 0x382021c0c9006e 0x10e02180630bc2 0x209423681ad07e5 0x2e2032c80d0f2e) (w 0x24c335800916e2 0x19ac01b80b900ca 0x53406480090126 0xa0425d820680ff)))) (q (q (q (w 0x114409488270856 0x1124029827110ce 0x1e5c412872708da 0x2e4059816b101a) (w 0x24c33e8173006e 0x4a2044c0c90012 0x5fc138838b006a 0x2cc0b581490f3a)) (q (w 0x32401b80090172 0x19f404480d30126 0x2e405980bd0126 0xd606480370012) (w 0xb4021848f00fe 0x1292000c0010052 0x2e2021c1b3045a 0x24c335803700ca))) (q (q (w 0x53401480c90012 0x2e4059814d0086 0x114c4638063006e 0x32401680090002) (w 0x19605981748087 0x2e400080630086 0x32401680370012 0x4a413881a48003)) (q (w 0xa0c070806300c2 0xdc05c80b302d6 0x2422988c70002 0x2172021c0c9005a) (w 0x2400080b900e2 0x57a000c029005a 0x2405c879d1032 0x19f401a808901a6))))) (q (q (q (q (w 0x2e405980bd0126 0xd606480370012 0x6ac0a781e905b1 0x231c12b825903e2) (w 0x4dc05c406188a6 0x19403140718012 0xa40218001006a 0x32401b80090172)) (q (w 0x306416d4001805a 0xb622988c70822 0x164429682850431 0x128c1ff83b50ae2) (w 0x13543e984a90942 0xf5c34687b9019e 0x115c3538453125e 0x43ed80c9131e))) (q (q (w 0x1f6c4c780490052 0x3c411d80010052 0x1f4c01c8244806b 0x61c26a82a10952) (w 0xf5c346878f0faa 0x3c4049866b0b96 0x401480350073 0x133464287de806b)) (q (w 0x14c2188a630aa6 0x1e3c3ea818709aa 0x1a9c1eb868d0fb6 0x24c2e5815708ae) (w 0x3243dc803509f2 0x10e0008029131e 0x10c03fc3610381 0xd427c86670172)))) (q (q (q (w 0x24c2e584e70f72 0xd600080290192 0x25e43ed84b30fbd 0x3243dc81b308a6) (w 0x2e2021c0290fb2 0xa427380b300fe 0x18c02180c90f72 0x21a03fc001006a)) (q (w 0xb6c16c8051053e 0x10c03f84f90822 0x1f6401a80630366 0x32422988c70f72) (w 0x1f8201ac0010052 0xa43ec87df00e2 0xd600080350087 0x14623183850525))) (q (q (w 0x2143e9810700ed 0x25e4028850304f6 0x945ce405188a6 0x145402881b1059e) (w 0x2e43ef87e10106 0x1e3c05080b3015a 0xd429487b90fb2 0x41eb86e30d8a)) (q (w 0x13e2012c0290192 0x401480250072 0x80a012c0010086 0x18e401882150916) (w 0xc60568153094a 0x12343ef820504f9 0x32406d87b88073 0xcc1f940438002)))))) (q (q (q (q (q (w 0xe2019c05302ae 0x1c6c138802d050a 0xac64f82b100c6 0x52402184f90822) (w 0x1ee43ec878f0faa 0x1a3401280350a52 0x404985cb07ae 0x1632012c0290192)) (q (w 0x2405c80b3103e 0x1ee401487d9004a 0x182000c0010192 0x13ec2ad402584e2) (w 0x145417782f30053 0x1e243c389cd190a 0x1b1437185110862 0x1e0458081870d1a))) (q (q (w 0xae000876f0eea 0x13541c581f90901 0x16da016c46b08ce 0x232c17f80050b26) (w 0x24c3358acd076a 0x2740c3403580c6 0xd201cc0c502ce 0x29bc0c34035979e)) (q (w 0x232c1468cbe8087 0xd4028c0b909aa 0x24c460802b05da 0xd606489328057) (w 0x2ecc0c340538002 0xdac011892a80c3 0xf741068225044e 0x32416e8acd079a)))) (q (q (q (w 0x8e015805305da 0x14e26a828d0dc1 0x1de05c80931182 0x15b2011c02b0046) (w 0x1e244a3853514ce 0x114c0418511125e 0x1df43ba87870506 0x142015c4ff0002)) (q (w 0xac04988c10072 0x462011c0230a52 0x8c000803505fa 0x14c580868c8057) (w 0x8c01580b90236 0xa0c648815c8047 0x1314214841a8057 0x15b426f869d0a6a))) (q (q (w 0x1e1c64289470d66 0x77c229892f0efa 0x14604988c10f12 0x134c2c085470b89) (w 0x298c2b684310ab6 0x135428a80830a36 0x1e1c1418915030e 0x1df43b787750f02)) (q (w 0xf5c36280931182 0x1a9c229892f12f2 0x2e14031407f88ae 0x18425980bb0366) (w 0x21b2030c7d90fbe 0x2f3c03184cb01e2 0x114c4bc8061010b 0x186000803d00fe))))) (q (q (q (q (w 0x2dc465f80470e3d 0x13540c3846d0fea 0x230433580610172 0x401e807f0126) (w 0x56c04280b880c3 0x403f806100a6 0x8c04988c1007a 0x11945228bf080c3)) (q (w 0xad400088d5030e 0x1c7a03fc02300c2 0x61c2368cbf16ba 0x2e404884d500a6) (w 0x230415a800100fe 0x8e03080230126 0x12bc05c82a30ef5 0x1444135828d1182))) (q (q (w 0x253c3c0877d0126 0x2e2030c0010a52 0x1e1a03fc2a3005a 0x186000802300c2) (w 0x2161468bcf0171 0x21e04988c10545 0x22626a886106bd 0x22440185bf104d)) (q (w 0x18c14680b9010e 0x23040308023010a 0x2161eb86c50126 0x14a437d807f1269) (w 0x1f7c1eb86c50cd6 0x1fe04988c109aa 0x1fc3b588cb0dc1 0x2140c3882509aa)))) (q (q (q (w 0x24c46080610046 0x275c5ae816680ff 0x1fc043c2ab010b 0x66a011c0610046) (w 0x165429a88ab11b6 0x321426a85430a3e 0x1e1c3c486e5030e 0x23043be876f0eea)) (q (w 0xf5c37a86c50126 0x7643578a1e80c3 0x28dc2a281df0226 0xa3423381a1197e) (w 0x24c460867d030e 0x135425483d70d8a 0x230403080390172 0x8c01e80010126))) (q (q (w 0x11940368cc08073 0x2e404988c1030e 0x24c03088c100a6 0x8c01c803d0002) (w 0xe62df87be8047 0x8c030c0010865 0x32403040238192 0x8c489878880c3)) (q (w 0x40c380931182 0x98c0d9824880db 0x13e3888765009e 0x1403fc5931979) (w 0x1b40c08185030e 0x1fc0c340238046 0x1e1c5f8812a80db 0x8fc2c8407f8e66))))))))) (q (q (q (q (q (q (q (q (w 0x114c497857107fe 0x1c445d783508113 0x2a4465e408b8e62 0x18a045c1870116) (w 0x82c031408d84e2 0x27e0e58062813b 0x18a057c1bd00c5 0x954031405d80ba)) (q (w 0x2d612c80628163 0x18a05dc23b041d 0x9b403140c584b6 0x16e02d8062819b) (w 0x18a067c1bf00c5 0x2cc403140d184de 0x386589806281b7 0x18a07bc3af00c5))) (q (q (w 0x116c03140f9970e 0x40635f806281fb 0x18a082c39d00c5 0x319c031410783c6) (w 0x42e0f280628213 0x1b0a089ca2b00c5 0x8ec33841198476 0x49e35d80628237)) (q (w 0x18a094c64900c5 0x8ec2f3412b960a 0x4de2e88062825f 0x18a09fc53f00c5) (w 0x31d4031414193de 0x5360b080628293 0x18a052c0a500c5 0x88403140118022)))) (q (q (q (w 0x19e0338062829f 0x18a0a9c30900c5 0xddc0314159838e 0x57620b806282b7) (w 0x18a06fc0df00c5 0x3a4031415f8d9e 0x96012806281d3 0x1e22031c0090171)) (q (w 0x1e1c0b0c78100e2 0x5ee011800102eb 0x2842c680b710f1 0x5ac5b8804702ce) (w 0x5f6049866b00c6 0x112425f88cb0ec9 0x606412882708da 0x209440185b3104d))) (q (q (w 0x21c4488874c8313 0x114c46b89790716 0x8a0c9c1b300c6 0x6040bec17b02fa) (w 0x5ec011806302d6 0x5ec0be818882f7 0x920bdc02300c6 0x16c07881670142)) (q (w 0x1c440140258252 0x16a4244405b8b66 0x12243964129979a 0x29bc66784d082fb) (w 0x137c14187d08303 0x13820c4c4ff129e 0x66c14488db128e 0x1a740c485431156))))) (q (q (q (q (w 0x147c37a892f0a6a 0xf5c22986b90a3a 0x13fc2248c430082 0x11b43c4877d0ede) (w 0x43ba80630f0e 0x12000c17b0046 0x1f8422484bf1196 0x2440f800102d6)) (q (w 0x175c3e941898046 0x2440f87e10312 0x5ac46541898046 0x1d3c0c1872e832b) (w 0x67e5378448832f 0x12fc0cf818302f9 0x140bb8179032e 0x5de0318009032a))) (q (q (w 0x2120bec0010046 0xaaa0cac02b09b6 0x24bc04284db0056 0x8c031816b08a6) (w 0x5f40c4800102f6 0x136c0a5402b807a 0x126404280b707fe 0x59c0ca80f10142)) (q (w 0x24ec49b804702ca 0x114c49788331016 0x24c33584570d02 0x5ec0b581948297) (w 0x114c49781890002 0x59e011806302fa 0x136c11a82f500d5 0x2ac51683ff010a)))) (q (q (q (w 0x940c18a6f0bb2 0x115c353845311ae 0x5ac00480630a52 0x1ae0048180804b) (w 0x136c4c281290469 0x21b404280f901e2 0x52c0b3802500d6 0x40bd800902d6)) (q (w 0xf5c34685290312 0x5f401584570d4e 0x6030802300c6 0x8e27a84ef0ad9) (w 0x96155801313d5 0x2bb2015c27b01ad 0xe43e6406186b6 0x24c33e84268073))) (q (q (w 0x216185800080d7 0x2ae00082ed0291 0x2ba406680af0161 0x52404e80c10882) (w 0x12e2055c0ab0002 0x2c626a83ef01e6 0x14c425483b5072d 0x209441385430b12)) (q (w 0x8ac13c808909ba 0x423786b9022a 0x20941fc883281af 0x4a60b6813e81e7) (w 0x1f343c4879f0161 0xfe42c888bd09e6 0xf5c34684dd0926 0x11bc43b80cb110e)))))) (q (q (q (q (q (w 0x164c41340b18106 0x2c5a058c0b1027f 0x3cc05881298252 0x7c401e80d7000a) (w 0x88c00040d78002 0x20402481fe8297 0x5402381570822 0x15840d5825d042a)) (q (w 0x137428a84b30dca 0x32c44383d70d8a 0x4fc042846f10ee 0x4a400040158162) (w 0x12400a81dc8093 0x1a3401e814b000a 0x20605580d707ae 0x206bc3f90f11))) (q (q (w 0xd040004129850e 0x5ee104800082cf 0x204ec09d0001 0x45c0004115822a) (w 0x5f61938000822f 0x2088c1110001 0xca40004181868a 0x65619680008313)) (q (w 0x20cbc32b0001 0x36400041a5865e 0x69e1a1800081b3 0x20d6c3250001) (w 0x38400041b19506 0x6de1d5800081c3 0x20dec9950001 0x40400040fd81fa)))) (q (q (q (w 0x6fe37380008203 0x20e0c2b70001 0x42c00041c79296 0x43e042810e8217) (w 0x20e5cd010001 0x1bf400041c38386 0x74e5588000839f 0x208cc1190001)) (q (w 0x103c00041d5872e 0x4ae095800083af 0x20eec5830001 0x4bc00041df8d4a) (w 0x3060608000825f 0x20f0c3630001 0x110400041e38872 0x5260a4800083cb))) (q (q (w 0x20a6c14d0001 0x29400041e78456 0x460088000814b 0x20a7c14f0001) (w 0x19c0004095812a 0x7a6169800080cf 0x20acc1590001 0x2140ae415b82b6)) (q (w 0x37e06f800082bb 0xdc2000c8f30001 0x21401841eb810a 0xed425481d48063) (w 0x6bc0be845c810b 0x11b40b7868c835f 0x223c127416f95de 0x5020b7c16f104a))))) (q (q (q (q (w 0x6440b840d181a2 0x123c05981eb00ea 0x2e409a80910196 0x20427381af00eb) (w 0x9ec18e40918156 0x20405584e70283 0x646146814e82e3 0x3c408a86670a41)) (q (w 0x32c09a88870322 0x24604881710172 0x21e423681cf0ed5 0xffc0d4844f019a) (w 0x5c606c8ba103c6 0x18c0b881150009 0x64608e804882e3 0x2ac0c885d302e1))) (q (q (w 0x1d92040c0810122 0x644606876b00e2 0x32404880810296 0x1e1c13f88248103) (w 0x2e422788e308da 0x1f141fc87cc8123 0x12f414788268157 0x125423a83d50a86)) (q (w 0x8c0c384d50106 0x11bc35c83d70d1a 0x20e0798453125e 0x6040418279032d) (w 0x20e07980b1000a 0x102c0718c7300d5 0x24031809108da 0xf4079808300d7)))) (q (q (q (w 0xbb40a480930cfa 0x12041c08103e2 0x52400a80b183ba 0xf4035814f05da) (w 0xbb40a480930cfa 0x560408083029e 0x330400183fd03dd 0x364082810916be)) (q (w 0x78c07b81a9015e 0x2e41eb868d01b2 0xf5c346801500a6 0x73c002406b8102) (w 0x8dc0694083819a 0x2be0318009108a 0x3640f180830351 0x64409c80af01a7))) (q (q (w 0x24c33e806b00c6 0x5600a8081013a 0x774035cbd70a21 0x2c2071c0150102) (w 0x5600a80e30322 0xd40ab80470299 0x3c404080cb110e 0x73420140e3802a)) (q (w 0x145441d802f1016 0x11bc43b80930d0a 0x20ca082c4f9015a 0x2b4082879d005e) (w 0x2a4415402f89f2 0x14c05c807d005e 0xf5c34680350072 0x54078808101c6))))))) (q (q (q (q (q (q (w 0x102c07e8610802b 0x20c057402f85da 0x5340f2806715d2 0x64404e80fd01d2) (w 0x24c33e8091005e 0x24031846f10ee 0x219c02d8c1e805f 0x4e40b0806308da)) (q (w 0x5401b8063005e 0x70407240158102 0x40a008c09d0022 0x221c0c384d50076) (w 0x19ac1eb868d0196 0x7e423786b90126 0x135a017c3d70d8a 0x32400a402d805a))) (q (q (w 0xee0ac8076802b 0x45c0ac813714dd 0x28402e800080a7 0x56405c80530b3e) (w 0x592000c015022e 0x4029c16b00ba 0xec000c015022e 0x54029803b802a)) (q (w 0x1f607c819e80a7 0x14c0888bd702b2 0x5401d816b0002 0x6a407b81088003) (w 0x35c3c1401583c6 0x171c264403b8f02 0x14e3c187890ef6 0x402040c0ab0f8d)))) (q (q (q (w 0x20aa001c003000e 0x374000400781e6 0x4ac048c2b50107 0xed44e484d48153) (w 0x64404985911182 0xdcc002803d09b6 0x2a409581e303be 0x242054c1a503e2)) (q (w 0x28fc12840ab813a 0x37400a82bf00ce 0x2a406c80010156 0x34c0688cc6802b) (w 0x1404182b501be 0x5604e80150322 0x540de406783c2 0x20c0af81a88107))) (q (q (w 0x5403380a90252 0x4ec3e540158002 0x41c5d240678f0e 0x20e1bc801d024e) (w 0x2840ab8047002d 0x5e04984f90b96 0x14a041c0830001 0x49c1ca8013002e)) (q (w 0x20c04e81f1013e 0x2ac000801501e2 0x19e57780668027 0x24c46080f10172) (w 0x12009c0150026 0x1c82024c1150092 0x13400c80db0aa2 0x7c41e1809f09b6))))) (q (q (q (q (w 0x11bc35c80090002 0x18c05980bd008e 0x14c078809d02fa 0x54024803703e2) (w 0x4e04e80ab0026 0x314007801702b9 0x4089809f0006 0x3e009801501e2)) (q (w 0x56060816715d1 0x42007c00f0121 0x2341598cc70006 0x42c00a836b0312) (w 0x57c060814915d2 0x3c009816b0002 0x3040d440038122 0x3e000815f03ca))) (q (q (w 0xe06480130006 0x1dec3a884b50515 0x17405a40118f12 0x3640d480cf019a) (w 0x3a009c0030002 0x78a007c01303c2 0xc000800f02b6 0xda45eb807c801f)) (q (w 0x17406e80e102b2 0x3c08b811102a6 0xc05280030002 0x245c14d85f88003) (w 0x234c5b782690496 0x3ec022400388de 0x63c036400f876a 0x14049866b001e)))) (q (q (q (w 0x3c5ac806a801f 0x1417681c702da 0x5ec0d482750042 0x7c4001819703be) (w 0x65a007c2970002 0x208441381210662 0xec02a8007094a 0x414b800f0102)) (q (w 0x30bc64d400783e2 0x3e3e68827105a 0x1cba003c00703c1 0x1f343c488270096) (w 0x104401881568027 0x234c04985cb0266 0x5e02a801588de 0x3fc12f854f0abd))) (q (q (w 0x231c1eb86c50afe 0x2094229892f0046 0x5c00cc797104e 0x63c03f4021853a) (w 0x222412e891706d6 0x9e401087810f12 0x2540df819703e2 0x11bc469800702ce)) (q (w 0x30b2010c5290002 0x156c2a6854f05ee 0x14545ce851700f2 0x1f043c687cb0dae) (w 0xa7404a81f10f9a 0x234c1eb86e30d8a 0x1c01087c508de 0xfe401e40218002)))))) (q (q (q (q (q (w 0xc60f880948047 0x11bc43b800f0046 0xed42518494801f 0x150c23786b90a62) (w 0x209c4108a490952 0x209401883d70dea 0x1c0008021001e 0x860d98568801f)) (q (w 0x8e23788d3048d 0x9e412e80210031 0x59c0df819706d6 0x2540f88529053a) (w 0x3c01b816b000e 0x2ec04a400f8002 0x400780070346 0x3e2dc8772800f))) (q (q (w 0x660008323000d 0x145c1cc84750051 0x273428a891105e6 0x1e240d98787128e) (w 0x643b787810ee6 0x11bc36286e310ee 0xa614e800107ae 0x22743c389571399)) (q (w 0x5ec01081a9122e 0x1b8c3c081f1035a 0x71c0eb403187ae 0xa400c87730062) (w 0xb2014c0070002 0xb633588c10d8a 0x24c460853509a9 0x66c0d9850d0736)))) (q (q (q (w 0x2b5c3be803b03ea 0x114c4978789122a 0x1e0c64d85190ede 0x1e04014846f10ee) (w 0x3c400780010032 0x1042007c001000e 0x2840e440198166 0x104405980b90822)) (q (w 0x148413c81e68053 0xa4018c03500a2 0x154007852909fe 0x13fc01840298002) (w 0xa6014800f0a52 0x16044a183c507e5 0x97c16880890962 0xffc011824b04c2))) (q (q (w 0x1640db898303e2 0x32c30a80930cd6 0x1d3c00d80a10002 0x29c056882d1066) (w 0x50c08d81948063 0xbc019810e8077 0x24c33585cb0b26 0x2b406586150266)) (q (w 0x24c2e581570822 0x2e420880310002 0x172c0ab80f115ba 0x400780550126) (w 0x3d41f9402f8052 0x14841da81d48063 0x24c335803107e6 0x1e0c4a381b90952))))) (q (q (q (q (w 0xa601787890052 0x634018c11503d1 0xd429084a90302 0x2dbc04988c109aa) (w 0xa6000802f0052 0xbe40581a115f5 0x256c5fe80310ea1 0x21ea018c1c700fe)) (q (w 0x2c9a019c00101de 0xcc0074047824a 0x3e06480290ee6 0x6ac44d8537083d) (w 0x9e40f482db073e 0x4540f3814b0302 0x5a401b800902d6 0x32c31580370166))) (q (q (w 0x12014c00f00c6 0xce0318213147a 0x237412e82eb0395 0x7c413c8023088e) (w 0xf9c07880b103be 0x24c2e580b300aa 0x4740318453125e 0x2cc017803302e6)) (q (w 0x24c342867d006e 0xa4011c00900c6 0x101a014c001001e 0xa40048169022a) (w 0x40078023001e 0xdc03280628047 0x8c00380f10002 0xc2003c0c9001e)))) (q (q (q (w 0x12a45ec84b708e2 0x108c224851f05de 0x230437186f50082 0xdc3b7809307ae) (w 0x11b44a387890192 0x3c00380630f0e 0x68410e872e800f 0x2e453782ca801f)) (q (w 0x24c460808a8047 0x1c1d881d300ae 0xed42c9800e8053 0x3240028023083e) (w 0x21b40c2802903a6 0x3e00380010186 0x3c08b811100d5 0x21b4003400f800e))) (q (q (w 0x8a014c00f02d6 0x5e439040238192 0x60c03183a30ebe 0x4445eb80f10046) (w 0xa40008009022e 0x2003c00f000e 0x8e053800f90f6 0xa600085e50f01)) (q (w 0x4600835900dd 0x1d1a017c0c9000e 0x55401c4031802e 0x14a401180308067) (w 0x1e1a011c02f0002 0x8c399878112a6 0x3240038033005e 0xac3a040238086)))))))) (q (q (q (q (q (w 0x1842328125164e 0x15439a80070896 0x11c3df402b8002 0x2e4030815508ca) (w 0x1e34003800103b6 0x1d3c2a1802a805f 0x401e84ff0c16 0x8c064800100de)) (q (w 0x1f1c2a1802e8057 0xac5ee87390f9a 0x13fc00080230192 0xf5c34689d28057) (w 0x28c0dd402b8056 0x5043a1874d121a 0x234c61380a70266 0xf5c237800f0d1a))) (q (q (w 0x15406484e7000e 0x23c3df400f8002 0x1ce443d8c2702aa 0x40118007001e) (w 0x1692007c0c90056 0x1e043c384730282 0x8c01584e7001e 0x1352007c0c9000e)) (q (w 0x24dc2db402397ae 0x9ec60284d48057 0x3c0e98023022e 0x10c00383d70d1a) (w 0x1c841318544801f 0x71410d40239016 0xf6c0d482f10796 0xaac0f381150252)))) (q (q (q (w 0xdf41b7402f800e 0x1c155802f0aae 0x2112017c00f0012 0xdc000802f0326) (w 0x32d466381510192 0xbac223402f801e 0x4a40d482750396 0x4017812f04f2)) (q (w 0x2411b8037000e 0x331c0a881810192 0x21a017c00f196a 0x2f5c0cf4031800e) (w 0xbc0bb800e8067 0xbc0e980328083 0x3e00780410012 0xb2017c00706b1))) (q (q (w 0xde2016c6a91082 0x6d40004033800e 0x200a021c0b90083 0x19444124017802e) (w 0x12632d807a808f 0x3b41838365025a 0x1c012800f031e 0xed407884868097)) (q (w 0xc1c1fe80c70362 0x300400780ed12fe 0x2d740258b6f004a 0x400382ab13ae) (w 0xa641668918809b 0xd9c07582430522 0x14600780070316 0xff458b817b0295))))) (q (q (q (q (w 0x12c02880ed009a 0x74401289d716ba 0x1c00782ab005e 0x1c13d8a6c809b) (w 0x2d740394051801e 0x2e840de82bf0452 0x63c00080070232 0x14e139800f003e)) (q (w 0x2d7413a814b0089 0x14c15f81a90176 0x40f181191742 0x3c00f818f000e) (w 0xf5c346806680a7 0x14405c805301e2 0x122202bc04d0192 0x1c2424f87870952))) (q (q (w 0xed40c48279057e 0x136c29789b103e2 0x114c4638543006e 0x15c60684570d4e) (w 0x2e401e8053022a 0x13402880c9000e 0x63c0e182eb034e 0x1244f54059801e)) (q (w 0x674139805916ba 0x126007801f031e 0x71c02280b3055d 0x794098889d04ea) (w 0x24c2e580490176 0x3c408a8057006e 0x14405c801f00a6 0x1c064800f031e)))) (q (q (w 0x2e2024c001009a 0x2141f9404d827a 0x2c5c049866b0912 0x14405c804d02fe) (w 0x126000804916de 0x7c1c083e11435 0x1c13d8033003a 0x149200ec00f031e)) (q (w 0x2c0f780ed075a 0x112005c00f001a 0x6a413a800b0396 0x3c0c7801f07fa) (w 0x1c0d881e30017 0x1b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,8486322015909657829418),(2,1277980),(3,115),(4,1761313),(5,126455918198929),(6,129208052564113),(7,152),(8,104580717454763510336831514),(9,8486322015909658460207),(10,32040334496790677473714190),(11,569518308439559021576231059487),(12,391843406298734606),(13,128657491197966),(14,129207314866321),(16,463901001410535466),(17,981863890785353775),(18,129208119533682),(19,1288114708733485078),(20,8486488677684112834592),(21,12323479003407217295407),(22,13245239683114848673824),(23,15772475607),(24,129208119722143),(25,14698610903),(26,119857370890270),(27,12214255649),(28,119858981683232),(29,579422436242333207234568396847),(30,1917034),(32,47832447057951),(33,117651435421727),(35,8486042753694125383697),(36,15503941790),(37,8671010164914735161486),(38,117658348552224),(39,91282385585819119482429468),(45,8486484127352758132769),(47,8043730759781446647841),(49,704545),(52,199018853261347),(53,14631010336),(56,68727597752353),(58,69521315265615848748761120),(59,14631485472),(73,428),(77,121510666362994),(92,1753174),(93,128654404575279),(94,247715023680618510),(100,183),(101,432),(106,986403777450082318),(134,86871083286561),(138,14698127515),(139,14698143899),(145,968391028141899890),(148,12148170866),(154,14362787894),(159,126450682560541),(160,124259512541298),(162,11437445227251558137903),(165,14698234013),(170,986406528108871734),(179,1548469),(183,4665404866772067004857263077982239),(186,126454440665118),(189,15772000427),(191,86871083253793),(192,1548445),(193,10671562897),(196,12617924778),(203,12617924762),(204,11437814539463432749087),(211,1548461),(212,12081004712),(216,15772000410),(220,68727262240860),(225,101166680899729),(231,96768365928601),(232,1058472920589451378),(233,1302685),(241,12147966066),(242,12148097138),(243,14698299549),(317,120410953375858),(341,129208120270962),(363,1396146674501828630),(380,8486322015906839584791),(381,14228750536),(384,1058472920253874290),(390,297137347494716228791800496162),(401,85215305531423),(441,124256894992498),(445,14430052505),(448,119311441690777),(456,14362312736),(510,12416549017),(535,4612082383026573926414),(547,30790016974870),(555,416),(580,8120926295),(620,68727597785180),(627,15705358563),(645,8389484648),(674,8389484592),(735,8389353504),(736,68726658138172),(741,3514655),(753,3383583),(789,3547447),(808,463918594066341905),(821,3514703),(834,3514715),(851,3416427),(867,1072103831903888079218748375054),(895,463919145969516558),(1102,103365435662481),(1120,3514721),(1129,3481903),(1137,117659958714422),(1139,3416445),(1177,981884784928358430),(1196,13208332681418425950255),(1208,1711436585058926652),(1217,120410617782426),(1259,15503999127),(1352,193522435358749),(1390,10551929453568162258958),(1419,86871888756769),(1454,15503999119),(1463,86871082655759),(1464,183625354764302),(1476,1035914781552861214),(1515,14631010397),(1516,119857371389982),(1536,1058472916629209118),(1542,86871888592929),(1566,1035926881885814886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2571129 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x6cc28a802d0a09 0x1dcc3c087871712 0x3240248001091e 0x7c0208134803f) (w 0x32400e80b90a52 0x1060a282f8805b 0x9e406584470c56 0x70c0bd82eb0312)) (q (w 0x3c0c78001034e 0x1e02022c0c9006e 0x7c412e802102da 0x2c0b381e506d6) (w 0x454022800507fa 0x63c0008007001a 0x7405c8049001e 0x36064802d006e))) (q (q (w 0x124273814100e9 0x76064800d000e 0xbac13c804105ad 0x40d181c306e6) (w 0x324007818f000e 0x2c05d81e48043 0xdc065862b0042 0x50405c8001003a)) (q (w 0x34003804909ce 0x2a44027400d8192 0x17a42f188d30d1a 0x1c4c3288780803b) (w 0x765b7801d15ba 0xe1436386ab12b1 0x2fc4c1846301e2 0x5040d9838109b6)))) (q (q (q (w 0x55413d80290066 0x2dbc00780070012 0x3240248001001a 0x4541ff80d48013) (w 0x345b7801d02de 0x7602480c90002 0x743e288e30dfd 0x14a45b78391003e)) (q (w 0x400680090172 0x73a00ec0490192 0x4a40bd81a904ba 0x11b40f3814b085e) (w 0x74086817f162e 0x3c00380090172 0x26000800d16de 0x139c0a0800d0099))) (q (q (w 0x2600480070092 0x2c5c0a581f10005 0x4024800d0012 0x2d7402540038192) (w 0xaac01781d113ae 0x5409f4009800e 0x400280550002 0x5ec2aa8238801b)) (q (w 0x51c04b800b04e6 0xdec09182fb007e 0x26c0068181017e 0x3c0c78529000e) (w 0xc00480391266 0x24cc01c80430192 0x1e1a005c0c90006 0x140b6878100e2))))) (q (q (q (q (w 0x78c61e400d981a 0x19ac0788b710362 0x2cc0038093017a 0xdc031800100aa) (w 0x60444e81750192 0x24007800b001a 0xc00c80388013 0x3004004800116de)) (q (w 0x324003802f0172 0x39c04c83008017 0x2c0b58b1700be 0x9401781d113ae) (w 0xc00780070556 0x16fc00b400b8012 0xe449985290026 0xc000800b0012))) (q (q (w 0x16c0bf400d8192 0x2c0068063021a 0x1aa004c0090006 0xec000400b8006) (w 0xc8c0c0800f031e 0x1dc00380010136 0x2c0018009006a 0x47c0b680108017)) (q (w 0x2f5c6068971000a 0x239c0498685007a 0xc004800b08ae 0x9e40cc81c2800b) (w 0x1c0f181970352 0x9c007889d031e 0x172c01b80630166 0x2c065862b0126)))) (q (q (q (w 0x140c080010192 0x1e245ec84d8800b 0x2401e80050f0e 0x16fc01140058006) (w 0x2401e80030036 0x1e002800116de 0x5fc01184af09b1 0x1c01e8005021a)) (q (w 0xe00180090002 0x61408b80b702c5 0x1ac002c003001e 0x3a003c00303a6) (w 0x97c18640098306 0x11ac03481d90552 0x150c28581b90a8a 0x122401584d10b82))) (q (q (w 0x115c33588c10d4e 0x13fc018803d0126 0x18c000800f030a 0x1400481d317ae) (w 0x1cb2005c003000e 0x240058489008e 0x18c01b800517ae 0x74c0648001000e)) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h56 h59 h61 h67 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2571129 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4126,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1046,Z2065,Z3506⟩,⟨(R u1 Z417 1),Z1247,Z2243,Z3735⟩,⟨Z630,(R u96 Z1426 96),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u96 Z806 96),(R u98 Z1742 98),Z2969,Z3975⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4153,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u18 Z1094 18),(R (R Z2112 u73 73) u97 97),Z3560⟩,⟨Z512,(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3784⟩,⟨Z675,Z1478,(R u56 Z2666 56),Z3908⟩,⟨(R u82 Z909 82),(R Z1824 u40 40),(R (R Z3096 u59 59) u64 64),Z4017⟩⟩,⟨⟨Z293,Z1135,(R u98 Z2158 98),Z3603⟩,⟨Z548,(R u82 Z1334 82),Z2354,Z3817⟩,⟨Z720,(R u96 Z1527 96),Z2753,Z3930⟩,⟨(R u67 Z951 67),(R u39 Z1866 39),Z3325,Z4042⟩⟩,⟨⟨Z353,(R u56 Z1189 56),(R (R Z2221 u111 111) u123 123),Z3675⟩,⟨Z607,Z1381,Z2512,Z3854⟩,⟨(R Z771 u95 95),(R u128 (R u96 Z1647 96) 128),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3953⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3458,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4131 u124 124),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1058,Z2074,Z3524⟩,⟨(R u1 Z424 1),Z1259,(R (R Z2272 u112 112) u124 124),Z3749⟩,⟨Z634,(R Z1444 u124 124),Z2623,Z3884⟩,⟨Z814,(R u39 Z1752 39),Z2984,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3577⟩,⟨Z519,(R u18 Z1306 18),Z2329,Z3791⟩,⟨Z697,(R (R Z1495 u95 95) u125 125),Z2700,Z3913⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),Z3197,Z4024⟩⟩,⟨⟨(R u39 Z304 39),(R Z1154 u55 55),Z2166,Z3632⟩,⟨(R u67 Z558 67),Z1343,(R (R Z2378 u112 112) u126 126),Z3828⟩,⟨Z724,Z1534,Z2761,Z3935⟩,⟨Z961,Z1877,Z3335,Z4047⟩⟩,⟨⟨(R Z378 u40 40),(R Z1203 u32 32),Z2226,Z3684⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3861⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u96 Z1652 96) 128),Z2922,Z3958⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3464,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4143,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1074 u69 69) u81 81),Z2083,Z3540⟩,⟨Z471,Z1268,Z2285,Z3760⟩,⟨Z647,Z1453,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1781 67),(R (R Z3013 u124 124) u126 126),Z3995⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4166 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3586⟩,⟨Z528,(R u82 Z1319 82),(R u48 Z2333 48),Z3800⟩,⟨Z704,Z1500,(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨Z926,(R u98 Z1841 98),(R (R Z3201 u61 61) u64 64),Z4029⟩⟩,⟨⟨Z314,Z1161,(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z588,Z1355,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3832⟩,⟨Z729,(R u63 Z1566 63),Z2773,Z3940⟩,⟨(R u18 Z971 18),Z1905,Z3352,Z4054⟩⟩,⟨⟨Z399,(R u96 Z1216 96),Z2231,Z3704⟩,⟨Z618,Z1402,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),Z3963⟩,⟨Z1023,(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3489,Z4116⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4149 u124 124),Z158,Z158⟩,(R u18 Z1083 18),Z2091,Z3546⟩,⟨Z498,(R (R Z1286 u73 73) u81 81),(R (R Z2302 u47 47) u61 61),Z3764⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1470 u61 61),(R u56 Z2654 56),Z3901⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),Z3091,Z4007⟩⟩,⟨⟨Z251,Z1126,(R u98 Z2151 98),Z3595⟩,⟨Z544,(R u82 Z1328 82),(R u48 Z2342 48),Z3806⟩,⟨Z716,Z1519,(R (R Z2747 u119 119) u125 125),Z3923⟩,⟨(R Z941 u3 3),(R u39 Z1855 39),Z3319,Z4034⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1180 u95 95) u119 119),Z2205,Z3661⟩,⟨Z594,(R Z1366 u59 59),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3839⟩,⟨(R Z749 u47 47),(R u63 Z1572 63),(R u56 Z2872 56),Z3945⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3417,Z4059⟩⟩,⟨⟨Z403,Z1235,Z2239,Z3719⟩,⟨Z622,Z1414,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u48 Z792 48),(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z3970⟩,⟨Z1037,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3496,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4127,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1048,Z2067,Z3510⟩,⟨(R u1 Z420 1),Z1248,Z2253,Z3738⟩,⟨Z631,Z1428,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2972,Z3976⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4155,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1095 18),(R (R Z2114 u73 73) u97 97),Z3566⟩,⟨Z513,(R u18 Z1296 18),(R (R Z2326 u111 111) u125 125),Z3786⟩,⟨Z680,Z1479,Z2671,Z3910⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z3194,Z4018⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1141,(R u98 Z2160 98),Z3612⟩,⟨(R u67 Z555 67),Z1337,Z2362,Z3823⟩,⟨Z721,(R u96 Z1528 96),(R u56 Z2755 56),Z3932⟩,⟨Z952,(R u39 Z1867 39),Z3327,Z4043⟩⟩,⟨⟨Z361,(R u56 Z1192 56),(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z611,(R (R Z1389 u95 95) u123 123),Z2513,Z3858⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 (R u96 Z1648 96) 128),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3954⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z3460,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4132 u126 126),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1064,Z2076,Z3525⟩,⟨(R u1 Z426 1),Z1260,(R (R Z2274 u112 112) u124 124),Z3756⟩,⟨Z637,Z1447,(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u96 Z815 96),(R u39 Z1763 39),Z2989,Z3981⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4160 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3579⟩,⟨Z522,(R u18 Z1308 18),(R u48 Z2330 48),Z3792⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),Z2706,Z3915⟩,⟨Z917,(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨Z308,(R Z1155 u55 55),Z2170,Z3633⟩,⟨Z565,Z1344,(R (R Z2379 u112 112) u126 126),Z3829⟩,⟨Z725,(R u96 Z1538 96),Z2762,Z3937⟩,⟨(R u67 Z962 67),Z1886,Z3337,(R Z4048 u124 124)⟩⟩,⟨⟨Z389,(R u96 Z1210 96),(R u48 Z2228 48),Z3686⟩,⟨Z615,Z1394,(R (R Z2539 u81 81) u97 97),Z3862⟩,⟨Z777,(R u96 (R Z1653 u95 95) 96),(R (R Z2933 u59 59) u61 61),(R Z3959 u124 124)⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3465,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4144,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1076,Z2086,Z3542⟩,⟨Z472,Z1274,(R (R Z2297 u47 47) u61 61),Z3761⟩,⟨Z648,Z1455,Z2647,Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1782 67),(R (R Z3017 u124 124) u126 126),Z3997⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4167 u124 124) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),(R u34 Z2137 34),Z3587⟩,⟨Z531,(R u82 Z1322 82),Z2337,Z3801⟩,⟨Z705,Z1507,(R (R Z2726 u55 55) u61 61),Z3919⟩,⟨Z935,Z1850,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z4031⟩⟩,⟨⟨(R u39 Z315 39),(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z590,Z1358,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3833⟩,⟨Z735,(R u63 Z1568 63),Z2778,Z3941⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3397,Z4055⟩⟩,⟨⟨Z400,(R u96 Z1222 96),Z2233,Z3706⟩,⟨Z619,Z1403,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1669 1) 34),Z2958,Z3964⟩,⟨Z1025,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3491,Z4117⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4150 u124 124),Z159,Z159⟩,(R u18 Z1087 18),Z2093,Z3547⟩,⟨(R (R Z506 u66 66) u73 73),(R (R Z1287 u73 73) u81 81),Z2309,Z3765⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1471 u61 61),Z2656,Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨Z262,Z1129,(R u98 Z2152 98),Z3596⟩,⟨Z545,(R u82 Z1329 82),(R u48 Z2343 48),Z3808⟩,⟨Z717,Z1520,(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z948,Z1860,Z3321,Z4036⟩⟩,⟨⟨Z334,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3665⟩,⟨Z601,(R Z1367 u59 59),Z2488,Z3840⟩,⟨(R Z750 u47 47),(R u63 Z1573 63),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3947⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3424,Z4060⟩⟩,⟨⟨Z404,Z1236,(R u48 Z2240 48),Z3721⟩,⟨Z625,(R Z1415 u32 32),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨Z1038,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3498,(R Z4122 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4128,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1051,Z2070,Z3517⟩,⟨(R u1 Z421 1),Z1251,Z2258,Z3739⟩,⟨Z632,(R u96 Z1432 96),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R u96 Z809 96),Z1746,Z2977,Z3978⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z4156 u124 124),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1103 82),(R (R Z2115 u73 73) u97 97),Z3572⟩,⟨Z515,(R u18 Z1299 18),(R Z2327 u125 125),Z3787⟩,⟨Z694,Z1481,(R (R Z2694 u120 120) u124 124),Z3911⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z3195,Z4020⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1151 u55 55),(R u98 Z2161 98),Z3613⟩,⟨(R u67 Z556 67),Z1341,Z2364,Z3826⟩,⟨Z722,(R u96 Z1529 96),(R u56 Z2756 56),Z3933⟩,⟨(R u67 Z953 67),(R u39 Z1868 39),Z3328,Z4044⟩⟩,⟨⟨Z365,(R u56 Z1198 56),Z2223,Z3682⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),Z2525,Z3859⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 (R u96 Z1650 96) 128),Z2912,Z3955⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),Z3462,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4141,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1070 u69 69) u81 81),Z2077,Z3536⟩,⟨Z459,Z1262,(R (R Z2275 u112 112) u124 124),Z3758⟩,⟨Z639,Z1448,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u96 Z817 96),(R Z1770 u3 3),Z3001,Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4161 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3582⟩,⟨Z524,Z1311,(R u48 Z2331 48),Z3794⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),(R Z3916 u124 124)⟩,⟨Z922,(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u39 Z309 39),Z1156,Z2179,Z3635⟩,⟨Z571,Z1347,(R (R Z2381 u112 112) u126 126),Z3830⟩,⟨Z726,(R u96 Z1540 96),(R u56 Z2767 56),(R Z3938 u124 124)⟩,⟨(R u67 Z963 67),(R (R (R Z1900 u69 69) u97 97) u103 103),Z3339,(R Z4049 u126 126)⟩⟩,⟨⟨Z391,(R u96 Z1213 96),(R u48 Z2229 48),Z3697⟩,⟨Z616,Z1397,Z2541,Z3863⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),(R Z3960 u126 126)⟩,⟨(R u82 Z1012 82),Z1955,Z3467,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4147,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1077 18),Z2088,Z3543⟩,⟨(R Z484 u2 2),(R (R Z1282 u73 73) u81 81),(R (R Z2299 u47 47) u61 61),Z3762⟩,⟨Z654,Z1464,(R u56 Z2652 56),Z3898⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1792 67),Z3085,Z4002⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1120 82),(R u98 Z2145 98),Z3589⟩,⟨(R Z536 u3 3),(R u82 Z1323 82),Z2339,Z3803⟩,⟨Z711,Z1509,Z2732,Z3920⟩,⟨(R Z938 u3 3),Z1852,Z3317,(R Z4032 u124 124)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3651⟩,⟨Z591,(R Z1363 u59 59),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3835⟩,⟨(R Z747 u47 47),(R u63 Z1569 63),Z2789,Z3943⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z3399,Z4057⟩⟩,⟨⟨Z401,(R u96 Z1225 96),(R u48 Z2235 48),Z3716⟩,⟨Z620,Z1404,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z3965⟩,⟨Z1027,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3493,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4151 u126 126),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u18 Z1089 18),Z2096,Z3553⟩,⟨(R (R Z509 u66 66) u73 73),Z1288,Z2320,Z3773⟩,⟨Z671,(R Z1472 u61 61),(R u56 Z2664 56),Z3904⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),(R (R Z3093 u59 59) u64 64),(R Z4013 u124 124)⟩⟩,⟨⟨Z287,Z1130,(R u98 Z2154 98),Z3601⟩,⟨(R u67 Z546 67),(R u82 Z1331 82),(R u48 Z2344 48),Z3809⟩,⟨Z718,(R Z1521 u32 32),(R (R Z2750 u119 119) u125 125),Z3926⟩,⟨(R u67 Z949 67),Z1861,Z3323,Z4039⟩⟩,⟨⟨(R u67 Z343 67),Z1182,(R Z2218 u111 111),Z3670⟩,⟨Z605,Z1369,Z2499,Z3848⟩,⟨Z751,(R Z1574 u32 32),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3950⟩,⟨Z995,(R u98 Z1937 98),Z3439,Z4062⟩⟩,⟨⟨Z405,Z1239,(R u48 Z2241 48),Z3722⟩,⟨Z627,(R u96 Z1421 96),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨Z804,(R u98 Z1739 98),Z2965,Z3973⟩,⟨Z1043,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3500,(R Z4123 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4130,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1053,Z2071,Z3521⟩,⟨(R u1 Z423 1),Z1256,(R (R Z2270 u112 112) u124 124),Z3745⟩,⟨Z633,(R u96 Z1437 96),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u96 Z811 96),(R u39 Z1751 39),Z2978,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z184,(R Z4157 u126 126),Z184,Z184⟩,(R u82 Z1107 82),(R (R Z2116 u73 73) u97 97),Z3575⟩,⟨Z518,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z695,Z1490,(R (R Z2699 u120 120) u124 124),Z3912⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z3196,Z4023⟩⟩,⟨⟨Z300,(R Z1153 u55 55),(R u98 Z2163 98),Z3620⟩,⟨Z557,Z1342,(R (R Z2376 u112 112) u126 126),Z3827⟩,⟨Z723,Z1532,(R u56 Z2757 56),Z3934⟩,⟨(R u67 Z960 67),Z1872,Z3333,Z4045⟩⟩,⟨⟨(R Z377 u40 40),(R u56 Z1201 56),(R u48 Z2224 48),Z3683⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3860⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 (R u96 Z1651 96) 128),Z2920,Z3956⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3463,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4142,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1072 u69 69) u81 81),Z2080,Z3539⟩,⟨Z460,Z1265,Z2276,Z3759⟩,⟨Z643,Z1449,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u96 Z820 96),Z1780,(R (R Z3012 u124 124) u126 126),Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4165 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R u34 Z2126 34),Z3585⟩,⟨Z525,(R u82 Z1316 82),(R u48 Z2332 48),Z3799⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨Z924,(R u98 Z1840 98),(R (R Z3200 u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u39 Z310 39),Z1158,(R (R Z2191 u47 47) u59 59),Z3637⟩,⟨Z587,Z1349,(R u48 Z2448 48),Z3831⟩,⟨Z727,(R Z1551 u126 126),(R u56 Z2768 56),(R Z3939 u126 126)⟩,⟨Z970,(R (R (R Z1901 u69 69) u97 97) u103 103),Z3341,Z4051⟩⟩,⟨⟨Z395,Z1214,(R u48 Z2230 48),Z3703⟩,⟨Z617,Z1398,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z3961⟩,⟨Z1021,(R u39 Z1971 39),Z3488,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4148,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1081 18),Z2089,Z3545⟩,⟨Z497,(R (R Z1285 u73 73) u81 81),(R (R Z2300 u47 47) u61 61),Z3763⟩,⟨Z660,(R Z1469 u61 61),(R u56 Z2653 56),Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z3086,Z4005⟩⟩,⟨⟨Z249,(R u82 Z1121 82),(R u98 Z2148 98),Z3591⟩,⟨(R u67 Z543 67),(R u82 Z1325 82),(R u48 Z2341 48),Z3805⟩,⟨Z714,Z1510,Z2745,Z3922⟩,⟨(R Z940 u3 3),(R u39 Z1854 39),Z3318,(R Z4033 u126 126)⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1179 u95 95) u119 119),Z2198,Z3654⟩,⟨Z593,(R Z1364 u59 59),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3837⟩,⟨(R Z748 u47 47),(R u63 Z1571 63),(R (R Z2805 u120 120) u126 126),Z3944⟩,⟨(R u18 Z981 18),(R Z1929 u40 40),Z3412,Z4058⟩⟩,⟨⟨Z402,(R Z1231 u120 120),(R u48 Z2236 48),Z3718⟩,⟨Z621,Z1410,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u48 Z790 48),(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z3967⟩,⟨Z1032,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3495,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4152 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1093 18),Z2102,Z3559⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z674,(R Z1473 u61 61),(R u56 Z2665 56),Z3907⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R (R Z3094 u59 59) u64 64),(R Z4015 u126 126)⟩⟩,⟨⟨Z288,Z1131,(R u98 Z2157 98),Z3602⟩,⟨(R u67 Z547 67),(R u82 Z1332 82),(R u48 Z2345 48),Z3813⟩,⟨Z719,(R Z1526 u32 32),(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨Z950,Z1862,Z3324,Z4040⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R u56 Z1186 56),(R (R Z2219 u111 111) u123 123),Z3672⟩,⟨Z606,Z1370,Z2511,Z3849⟩,⟨Z752,(R u128 (R u96 Z1645 96) 128),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3951⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z3445,(R Z4063 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z1242,(R u48 Z2242 48),Z3733⟩,⟨Z628,(R u96 Z1425 96),Z2594,Z3878⟩,⟨Z805,(R u98 Z1740 98),Z2966,Z3974⟩,⟨Z1044,Z2064,Z3505,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
