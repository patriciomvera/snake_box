import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 1657386792527921200) (lf 1597626)) (node (lf 10403111059) (lf 1745101) (lf 3482023) (lf 136354072559706)) (node (lf 106113677893777) (lf 8043744303020015894674) (lf 3408241) (lf 106113677893777)) (node (lf 15906218155) (lf 63229100089443) (lf 123155772080156) (lf 15906218155))) (node (node (lf 13355835527) (lf 136902151184537) (lf 68727329415253) (lf 14362869846)) (node (lf 47830433718279) (lf 8486466154191170060422) (lf 3309867) (lf 131956831289446)) (node (lf 1384611) (lf 118761685926086) (lf 3539321) (lf 1384611)) (node (lf 106114751783085) (lf 1612345848116297798) (lf 13825761358) (lf 106114751783085))) (node (node (lf 13624270987) (lf 139101174472891) (lf 136904835801273) (lf 15436636262)) (node (lf 119307817394327) (lf 129206509461643) (lf 3424599) (lf 119307817394327)) (node (lf 127005875314855) (lf 9150562459341049888920) (lf 13087408144) (lf 127005875314855)) (node (lf 1378130076700524562) (lf 66528037642313) (lf 1425475) (lf 1378130076700524562))) (node (node (lf 113811198697611) (lf 106115490054320) (lf 1135040162709586106) (lf 131955220676686)) (node (lf 121508719730837) (lf 7583948817) (lf 3514795) (lf 121508719730837)) (node (lf 15637749897) (lf 68725718556701) (lf 113259898847256) (lf 15637749897)) (node (lf 12685090997) (lf 1630362445917274154) (lf 1491011) (lf 12685090997)))) (node (node (node (lf 1597575) (lf 101717107974297) (lf 16175136944) (lf 15033909344)) (node (lf 14161240211) (lf 56630687899719) (lf 3522845) (lf 128657893703776)) (node (lf 123708011454609) (lf 14832804051) (lf 3539313) (lf 123708011454609)) (node (lf 8707709976289488486540) (lf 8634112179769926238370) (lf 133051376877596) (lf 8707709976289488486540))) (node (node (lf 13745036271623) (lf 12685107379) (lf 139104933028083) (lf 1876160)) (node (lf 118207768879251) (lf 15638143177) (lf 3350935) (lf 131957099724906)) (node (lf 1482921) (lf 1777753) (lf 3391869) (lf 1482921)) (node (lf 97318524493969) (lf 128108608413863) (lf 15436374118) (lf 97318524493969))) (node (node (lf 15944059559947) (lf 139100906021037) (lf 136904768684216) (lf 16241279043)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3359067) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 1558296054712647754) (lf 126453501706256) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 136904835915977) (lf 14631157850) (lf 102816619585683))) (node (node (lf 927837190414786698) (lf 581699) (lf 1711436585663037500) (lf 123159664394326)) (node (lf 188431) (lf 7583899665) (lf 3408231) (lf 188431)) (node (lf 96218878664843) (lf 139103322218709) (lf 131951596797976) (lf 96218878664843)) (node (lf 16443220149) (lf 1062978719843958954) (lf 14631223386) (lf 16443220149)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 1666395641519816754) (lf 15704997994)) (node (lf 29139004497941) (lf 98530627489893313900199942) (lf 3522847) (lf 138553498501216)) (node (lf 352291) (lf 16443482325) (lf 3473779) (lf 352291)) (node (lf 96218744414351) (lf 860261) (lf 1425571) (lf 96218744414351))) (node (node (lf 900812294652502150) (lf 12550758555) (lf 9298276040563618513108) (lf 16241918066)) (node (lf 118209782145159) (lf 58829979623499) (lf 3293509) (lf 133057014022256)) (node (lf 1876149) (lf 66526963769369) (lf 3506557) (lf 1876149)) (node (lf 132503030849681) (lf 127558852591782) (lf 16241279011) (lf 132503030849681))) (node (node (lf 918820095555379338) (lf 106115557073053) (lf 2072795) (lf 16913031292)) (node (lf 6107127819) (lf 1504245711217672206) (lf 3490139) (lf 6107127819)) (node (lf 89464347826477860678582280) (lf 14832853195) (lf 136349106503696) (lf 89464347826477860678582280)) (node (lf 1482805) (lf 132506789159081) (lf 15436464230) (lf 1482805))) (node (node (lf 88520417992845) (lf 1728707) (lf 139104664527037) (lf 136353804124246)) (node (lf 2214830097) (lf 63228026200147) (lf 3359083) (lf 2214830097)) (node (lf 129204361715851) (lf 1843297) (lf 10940022812) (lf 129204361715851)) (node (lf 101717107957911) (lf 68727060930605) (lf 15436529766) (lf 101717107957911)))) (node (node (node (lf 4764852231) (lf 106115288703129) (lf 1099011914909499570) (lf 16912957564)) (node (lf 954862087519248530) (lf 127008023109831) (lf 3326245) (lf 16242221170)) (node (lf 1400995) (lf 1540279456911474710) (lf 3424633) (lf 1400995)) (node (lf 96768768655502) (lf 1941733) (lf 1523875) (lf 96768768655502))) (node (node (lf 9597722763) (lf 68723570745373) (lf 1693419988130267224) (lf 14362894422)) (node (lf 48932092846101) (lf 129206509478091) (lf 3440975) (lf 138554706460786)) (node (lf 100617059377319) (lf 136903762043081) (lf 11678122000) (lf 100617059377319)) (node (lf 132504104607913) (lf 62129454243913) (lf 16912769148) (lf 132504104607913))) (node (node (lf 96216999387275) (lf 106115557171377) (lf 1990843) (lf 13825253454)) (node (lf 120409073868939) (lf 13893157006) (lf 3408225) (lf 120409073868939)) (node (lf 12416589993) (lf 68725987057755) (lf 12215058456) (lf 12416589993)) (node (lf 7852171285) (lf 1925227) (lf 16644423800) (lf 7852171285))) (node (node (lf 3422724115) (lf 1679555) (lf 3293443) (lf 126458467762266)) (node (lf 6509830161) (lf 63228026183699) (lf 3506539) (lf 6509830161)) (node (lf 4094009387) (lf 123709823844512) (lf 12886179868) (lf 4094009387)) (node (lf 101167352135846) (lf 132507057627309) (lf 16644489336) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 66524279119897) (lf 16175169768) (lf 13825949774)) (node (lf 12013723795) (lf 1876181) (lf 3547567) (lf 138553095848026)) (node (lf 123708011454621) (lf 8929206032956583854226) (lf 3441009) (lf 123708011454621)) (node (lf 12685025453) (lf 106993846205060452603936802) (lf 15369207836) (lf 12685025453))) (node (node (lf 11208417415) (lf 9150418326558640242840) (lf 68727329415221) (lf 14631305306)) (node (lf 5838659603) (lf 860233) (lf 3162419) (lf 133056342933606)) (node (lf 1417379) (lf 118761685926038) (lf 3187075) (lf 1417379)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 14362632278) (lf 97318524526737))) (node (node (lf 11476885643) (lf 103916399665309) (lf 136905574121688) (lf 15705071722)) (node (lf 119309428072601) (lf 8634058124478226456770) (lf 3473751) (lf 119309428072601)) (node (lf 100617059360903) (lf 9150593986187708924056) (lf 113259361976336) (lf 100617059360903)) (node (lf 102816619602099) (lf 66528037642281) (lf 1597614) (lf 102816619602099))) (node (node (lf 113811198697607) (lf 106115490054304) (lf 2072701) (lf 133054732320846)) (node (lf 8117414155484147122316) (lf 7584096333) (lf 3162467) (lf 8117414155484147122316)) (node (lf 1400875) (lf 68725718491165) (lf 117657945423896) (lf 1400875)) (node (lf 12416622741) (lf 1630361895557480490) (lf 1597622) (lf 12416622741)))) (node (node (node (lf 1204363) (lf 136901614297269) (lf 132506990739632) (lf 1523813)) (node (lf 14161436819) (lf 56630687948871) (lf 3359007) (lf 131956428636256)) (node (lf 864779649611399312) (lf 16443416787) (lf 3359091) (lf 864779649611399312)) (node (lf 97318524510375) (lf 8929260084949279064226) (lf 136349911810076) (lf 97318524510375))) (node (node (lf 22541666230281) (lf 12685107371) (lf 136905641320629) (lf 15436611686)) (node (lf 100615582834823) (lf 14564270217) (lf 3547567) (lf 133056611369066)) (node (lf 1876137) (lf 66526963769431) (lf 3416479) (lf 1876137)) (node (lf 132503030849705) (lf 127558852821190) (lf 15704809578) (lf 132503030849705))) (node (node (lf 24740957921293) (lf 139100906021021) (lf 1121530463204868280) (lf 16241942642)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3391835) (lf 7969822190145161560200)) (node (lf 8486322021408760414342) (lf 1558296054712647706) (lf 128652524994576) (lf 8486322021408760414342)) (node (lf 133603213631667) (lf 136904835915945) (lf 15033811040) (lf 133603213631667))) (node (node (lf 927837190414786694) (lf 811075) (lf 1711436585662906428) (lf 15369683030)) (node (lf 1288047087359016974) (lf 7584096273) (lf 3457383) (lf 1288047087359016974)) (node (lf 129204361732267) (lf 123709890928797) (lf 133051108442136) (lf 129204361732267)) (node (lf 16443154581) (lf 1941613) (lf 15033876576) (lf 16443154581)))) (node (node (node (lf 1597587) (lf 101717107875993) (lf 1666395090623021106) (lf 16107651184)) (node (lf 46731190542357) (lf 118211393167559) (lf 3178789) (lf 15436914790)) (node (lf 417827) (lf 14832803989) (lf 3506547) (lf 417827)) (node (lf 792729753094504590) (lf 958565) (lf 1490979) (lf 792729753094504590))) (node (node (lf 1138699) (lf 846779546229620890) (lf 9150688575524852891828) (lf 16644571256)) (node (lf 819738705199775878) (lf 58829040082955) (lf 3342661) (lf 136355548954736)) (node (lf 1026919682631073954) (lf 123709622509781) (lf 3539325) (lf 1026919682631073954)) (node (lf 106114751766673) (lf 127008761233574) (lf 16241680498) (lf 106114751766673))) (node (node (lf 1171471) (lf 139101174472877) (lf 2072763) (lf 117661569302606)) (node (lf 102814874558611) (lf 13893189830) (lf 3539291) (lf 102814874558611)) (node (lf 11879653543) (lf 1810525) (lf 138548129792016) (lf 11879653543)) (node (lf 4094074931) (lf 8855486620552901755048) (lf 15704899690) (lf 4094074931))) (node (node (lf 792713258540826760) (lf 1859779) (lf 1139544861982818492) (lf 138552827412566)) (node (lf 6509830173) (lf 63227623530515) (lf 3391851) (lf 6509830173)) (node (lf 8633859947400709554314) (lf 1585320401323098144) (lf 11678220316) (lf 8633859947400709554314)) (node (lf 101717107859607) (lf 139104396091627) (lf 15704965226) (lf 101717107859607)))) (node (node (node (lf 11208302727) (lf 136902151184565) (lf 2007157) (lf 1572931)) (node (lf 1237015) (lf 118211393151111) (lf 3211559) (lf 16644874360)) (node (lf 1466531) (lf 1540279456911376406) (lf 3449251) (lf 1466531)) (node (lf 96218677297294) (lf 2007269) (lf 1572899) (lf 96218677297294))) (node (node (lf 11476770955) (lf 106115557187765) (lf 1693419988130267192) (lf 14631329882)) (node (lf 84628054252200188107210772) (lf 113813212455051) (lf 3457359) (lf 138555109113976)) (node (lf 96218610196615) (lf 136904298930389) (lf 12214992912) (lf 96218610196615)) (node (lf 132504104607889) (lf 62129454243881) (lf 1491118) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 106115557171361) (lf 1925339) (lf 15369617486)) (node (lf 981870491076804746) (lf 113813011087502) (lf 3440993) (lf 981870491076804746)) (node (lf 11879653513) (lf 53332555816989) (lf 12483493912) (lf 11879653513)) (node (lf 12416622771) (lf 59930565173323) (lf 16912859260) (lf 12416622771))) (node (node (lf 1812127763) (lf 1745091) (lf 3326211) (lf 128657491050586)) (node (lf 53328528777241) (lf 118211795902611) (lf 3539307) (lf 53328528777241)) (node (lf 7315234859) (lf 15101296800) (lf 13087506460) (lf 7315234859)) (node (lf 101167352135830) (lf 139104127393965) (lf 16912924796) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 66524279021593) (lf 132506990739632) (lf 14362820694)) (node (lf 14161207443) (lf 1026937276964864194) (lf 3383707) (lf 15369764960)) (node (lf 106113677861009) (lf 8929206034056095482002) (lf 3457393) (lf 106113677861009)) (node (lf 15906250925) (lf 106994141352965631956762658) (lf 126454307012636) (lf 15906250925))) (node (node (lf 13355901063) (lf 9150449853405299277976) (lf 68727597867093) (lf 15033958496)) (node (lf 5838659591) (lf 14564270279) (lf 3277107) (lf 136354877866086)) (node (lf 1482915) (lf 118761685827734) (lf 3219847) (lf 1482915)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 14631067738) (lf 132503030849709))) (node (node (lf 13624369291) (lf 139100906021045) (lf 136905574121656) (lf 16107044931)) (node (lf 6789122479188201341064) (lf 8634058123378647646346) (lf 3490135) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 1794139) (lf 119856431841296) (lf 127005875364007)) (node (lf 100617462112403) (lf 136905372803303) (lf 13825851470) (lf 100617462112403))) (node (node (lf 783705509597364358) (lf 106115489988768) (lf 68727329366077) (lf 136353267253326)) (node (lf 221207) (lf 7583932433) (lf 3342691) (lf 221207)) (node (lf 1342096881098178570) (lf 123709890978005) (lf 123155503644696) (lf 1342096881098178570)) (node (lf 16443187381) (lf 15906726091) (lf 13825917006) (lf 16443187381)))) (node (node (node (lf 1335435) (lf 106115288719529) (lf 1990771) (lf 1876154)) (node (lf 7748434236364146507923) (lf 56630151012359) (lf 3408159) (lf 133055940280416)) (node (lf 1008894837687255184) (lf 14832836821) (lf 3391859) (lf 1008894837687255184)) (node (lf 97318524510351) (lf 8929278099347788546210) (lf 138548935098396) (lf 97318524510351))) (node (node (lf 40133852274697) (lf 12550824107) (lf 139104933028021) (lf 15705047146)) (node (lf 118209782161559) (lf 15638012041) (lf 3178821) (lf 136355146301546)) (node (lf 1482925) (lf 53332287348761) (lf 3441021) (lf 1482925)) (node (lf 106114751783057) (lf 127558852821158) (lf 16107044899) (lf 106114751783057))) (node (node (lf 86321394720907) (lf 106115557138589) (lf 2072819) (lf 16643981379)) (node (lf 1269787) (lf 15906611405) (lf 3440987) (lf 1269787)) (node (lf 3288670247) (lf 1558296054712582170) (lf 131951059927056) (lf 3288670247)) (node (lf 8929043885775664726162) (lf 136905372803273) (lf 1425509) (lf 8929043885775664726162))) (node (node (lf 1140973581) (lf 1630403) (lf 1711436585126035516) (lf 131955757547606)) (node (lf 1318945) (lf 1728595) (lf 3506535) (lf 1318945)) (node (lf 102816082649227) (lf 139103322218701) (lf 136349643374616) (lf 102816082649227)) (node (lf 9002857885867424759956) (lf 68727060930667) (lf 1491045) (lf 9002857885867424759956)))) (node (node (node (lf 873787397950750854) (lf 136901614297257) (lf 16443662515) (lf 16241868914)) (node (lf 117110136348821) (lf 113812943986823) (lf 3195173) (lf 15705350250)) (node (lf 811043) (lf 1761367) (lf 3375481) (lf 811043)) (node (lf 96768768688294) (lf 1876195) (lf 1491107) (lf 96768768688294))) (node (node (lf 5033385995) (lf 1548349) (lf 9298262528114529304756) (lf 16913006716)) (node (lf 963853893275631750) (lf 58829979639883) (lf 3211591) (lf 138554572243056)) (node (lf 1368103) (lf 123709622509769) (lf 3383707) (lf 1368103)) (node (lf 132504104607917) (lf 1908841) (lf 16643981347) (lf 132504104607917))) (node (node (lf 1140973575) (lf 139101174472861) (lf 1990891) (lf 119860592590926)) (node (lf 102814874558603) (lf 113813011087502) (lf 3318163) (lf 102814874558603)) (node (lf 12416524455) (lf 53332555817045) (lf 10939990040) (lf 12416524455)) (node (lf 7852171315) (lf 9150634525732254580904) (lf 16107552880) (lf 7852171315))) (node (node (lf 792721505079378060) (lf 11953940565911115726914) (lf 3162371) (lf 123159932829786)) (node (lf 2214797329) (lf 63228026216531) (lf 3441003) (lf 2214797329)) (node (lf 8633913990596238000266) (lf 123709890961569) (lf 12215091228) (lf 8633913990596238000266)) (node (lf 100617327796375) (lf 132507057873069) (lf 16107618416) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 106115288604825) (lf 68727597867123) (lf 1597632)) (node (lf 1677910023) (lf 7896134315035445444742) (lf 3424553) (lf 16913309820)) (node (lf 1859747) (lf 1540278906820018198) (lf 3473785) (lf 1859747)) (node (lf 1450033) (lf 1892455) (lf 1573027) (lf 1450033))) (node (node (lf 10403045515) (lf 106115557187757) (lf 1693419988130136120) (lf 15033983072)) (node (lf 84628054252200188107210760) (lf 129207314800843) (lf 3359063) (lf 84628054252200188107210760)) (node (lf 127005338443943) (lf 123709622395033) (lf 12483428368) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 66527500755017) (lf 1523886) (lf 8855234388183685070992))) (node (node (lf 113809185431687) (lf 106115557105825) (lf 1925307) (lf 126457662455886)) (node (lf 85837127663781805736280084) (lf 7584096335) (lf 3473761) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 68725718605853) (lf 12886147096) (lf 15637815465)) (node (lf 12685058227) (lf 1630362445917470794) (lf 1523894) (lf 12685058227))) (node (node (lf 5570453523) (lf 1679561) (lf 3350935) (lf 131956025983066)) (node (lf 53328528777233) (lf 133604958691475) (lf 3285391) (lf 53328528777233)) (node (lf 11879686315) (lf 15101264032) (lf 113260167282716) (lf 11879686315)) (node (lf 101167352037526) (lf 9298240007368016167116) (lf 1573050) (lf 101167352037526))))) (node (node (node (node (lf 1335431) (lf 106115288719541) (lf 16175169712) (lf 14631256154)) (node (lf 12013756563) (lf 1630279) (lf 3522841) (lf 126458870415456)) (node (lf 123708011454617) (lf 14564368595) (lf 3482023) (lf 123708011454617)) (node (lf 15906349229) (lf 133606435250403) (lf 131951865233436) (lf 15906349229))) (node (node (lf 13356032135) (lf 103916399648939) (lf 68727597867061) (lf 1572965)) (node (lf 100615582834835) (lf 15638012103) (lf 3309875) (lf 138553901154406)) (node (lf 1417385) (lf 118211594469526) (lf 3375485) (lf 1417385)) (node (lf 106114751783081) (lf 1612345298024710182) (lf 15033720928) (lf 106114751783081))) (node (node (lf 13624500363) (lf 103916399599773) (lf 136905573990584) (lf 16107724912)) (node (lf 7969822190145161576596) (lf 1679437) (lf 3539287) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 51133398278219) (lf 123154966773776) (lf 127005338427527)) (node (lf 133602945179827) (lf 132506789404841) (lf 14362722390) (lf 133602945179827))) (node (node (lf 927820697673220230) (lf 106115221553312) (lf 1711436585663037532) (lf 138552290541646)) (node (lf 221199) (lf 7584096329) (lf 3359079) (lf 221199)) (node (lf 102816082665643) (lf 123709890977997) (lf 15369175064) (lf 102816082665643)) (node (lf 12685058197) (lf 15772442795) (lf 14362787926) (lf 12685058197)))) (node (node (node (lf 1597579) (lf 106115288719513) (lf 1666395641519816786) (lf 15436562534)) (node (lf 15944596496403) (lf 56630687883271) (lf 3440927) (lf 136354475212896)) (node (lf 319523) (lf 16443449557) (lf 3424627) (lf 319523)) (node (lf 97318524477583) (lf 827491) (lf 1425443) (lf 97318524477583))) (node (node (lf 900812294115631238) (lf 12550824091) (lf 136905641074869) (lf 16107700336)) (node (lf 118209782145171) (lf 1663051) (lf 3195205) (lf 138554169589866)) (node (lf 1876141) (lf 66526426882073) (lf 3473789) (lf 1876141)) (node (lf 132504104607919) (lf 1044962122311188646) (lf 16107462768) (lf 132504104607919))) (node (node (lf 95117487743115) (lf 139101174472885) (lf 2072811) (lf 16644595832)) (node (lf 6107144219) (lf 1695823) (lf 3473755) (lf 6107144219)) (node (lf 3825541159) (lf 1558295504352788506) (lf 133050571571216) (lf 3825541159)) (node (lf 8929061900174174208146) (lf 136905372803241) (lf 1876142) (lf 8929061900174174208146))) (node (node (lf 3288473609) (lf 1663171) (lf 16980549821) (lf 133055269191766)) (node (lf 2214830105) (lf 63227757764691) (lf 3539303) (lf 2214830105)) (node (lf 129205167055019) (lf 9298154428528259072156) (lf 138548666662936) (lf 129205167055019)) (node (lf 101717107957927) (lf 68727060930637) (lf 1876150) (lf 101717107957927)))) (node (node (node (lf 4764803079) (lf 136901614297241) (lf 16309313715) (lf 16644522104)) (node (lf 954848893111279762) (lf 127008023060679) (lf 3309861) (lf 16108003440)) (node (lf 1368227) (lf 1540279456911474758) (lf 3408249) (lf 1368227)) (node (lf 96768768688270) (lf 1908965) (lf 1523747) (lf 96768768688270))) (node (node (lf 5033517067) (lf 68723570810909) (lf 2039929) (lf 13826023502)) (node (lf 1253401) (lf 58829979607051) (lf 3408207) (lf 136355683172466)) (node (lf 1324080283297005574) (lf 136904298930391) (lf 10939924496) (lf 1324080283297005574)) (node (lf 106114751733905) (lf 66528037642343) (lf 16644333688) (lf 106114751733905))) (node (node (lf 5301739535) (lf 9298010295745849426076) (lf 1990875) (lf 123159127523406)) (node (lf 120409073868947) (lf 13893189774) (lf 3375457) (lf 120409073868947)) (node (lf 15637749927) (lf 53332555817037) (lf 11678187544) (lf 15637749927)) (node (lf 4094107701) (lf 9150666052578913616040) (lf 16241770610) (lf 4094107701))) (node (node (lf 1204243) (lf 1646787) (lf 3260675) (lf 15369715802)) (node (lf 6509830169) (lf 63227757748243) (lf 3457387) (lf 6509830169)) (node (lf 1417261) (lf 15101296856) (lf 12483526684) (lf 1417261)) (node (lf 828762948696850582) (lf 139104396091565) (lf 16241836146) (lf 828762948696850582)))) (node (node (node (lf 11208351879) (lf 136902151184553) (lf 66528306159701) (lf 13825998926)) (node (lf 5838675991) (lf 8486430125394151096454) (lf 3162411) (lf 128658296356966)) (node (lf 10773348927599370633250) (lf 119311441649815) (lf 3506553) (lf 10773348927599370633250)) (node (lf 62125695639569) (lf 57731273482311) (lf 1597603) (lf 62125695639569))) (node (node (lf 11476787339) (lf 106115557187741) (lf 1693419987324829752) (lf 1876163)) (node (lf 101715631349911) (lf 120410416439435) (lf 3408215) (lf 101715631349911)) (node (lf 100616656707719) (lf 136904298930329) (lf 12886081552) (lf 100616656707719)) (node (lf 1466419) (lf 66527500754985) (lf 1573038) (lf 1466419))) (node (node (lf 113811198713999) (lf 106115288670369) (lf 1794235) (lf 128656685744206)) (node (lf 85837127663781805736280076) (lf 6510206993) (lf 3490145) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 68725987057693) (lf 13087473688) (lf 15637881001)) (node (lf 16443154611) (lf 1630362445917470762) (lf 1573046) (lf 16443154611))) (node (node (lf 10134659219) (lf 1745097) (lf 3449251) (lf 133055537627226)) (node (lf 106113677893785) (lf 133605092909203) (lf 3375473) (lf 106113677893785)) (node (lf 12684992683) (lf 1859683) (lf 119857237147676) (lf 12684992683)) (node (lf 100617260679318) (lf 9298226494919463764140) (lf 1523779) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a273c53509cd 0xcc42b446bd8a6a 0x19235fc6b30d16 0x17c16b46c1807e) (w 0x1b1628d85188d87 0x1b1e28c851b0a05 0x136a364c01d05b1 0x10e2365c5190a36)) (q (w 0x146421e46cd876e 0x139c28a46cf88fe 0xedc36683a10da3 0x12c426a84968da7) (w 0x13aa36ac275023e 0x1b5e1d384eb8902 0xb4a36cc28705a5 0x55c1eb46db8532))) (q (q (w 0x1b7e01e82d68dbb 0xb62241c4830921 0x5bc0cd405d80ba 0x1a3c17585508923) (w 0xa1c16d46e18d66 0x1b9614382d88dc7 0xf52251c5230945 0xb4a373c2a70752)) (q (w 0x1b1c20046e98576 0x1bae1f683b7087e 0x1862376c1450759 0x4ca377c635047e) (w 0x92c2fe46f18432 0x1362125c6ef04aa 0x5212ac5290a56 0x149a31cc6390b46)))) (q (q (q (w 0x138426f4485890a 0x12ee28384ba89bf 0x1a6c110833f0895 0x99a225c3970736) (w 0x121424546ef8372 0x132629a84c88917 0x169400a46f389ae 0x132429345a58c76)) (q (w 0x16e432880148c77 0x18742ce80148ca3 0x169c31e80148b3b 0x18042cc80148b4f) (w 0xdb41b482848b33 0x18f610e86f086db 0x12f2260c51b0981 0x1bc628a84bd8a6a))) (q (q (w 0x5237ac43d0636 0x12e237bc5e30b2a 0x68413246f98982 0x17e237ec2530df7) (w 0x1bfe2f585e70656 0x4ca294c52b0a51 0x16ec380c23b034e 0x60c2ee85ef0b2a)) (q (w 0x168c38085c68e07 0x1c060c186050cd6 0x176c382c1a10265 0x18f2383c69d0b72) (w 0x17742f78595047a 0x1c1c0d385da8b2b 0x19ac2d181328c7b 0x1a742dc81328b47))))) (q (q (q (q (w 0x47c23e84988b73 0x1266214844688fb 0x7fa335c1a70e09 0x652382c1170236) (w 0x9c4193470782de 0x6bc130470984da 0x1c3629584ca8e17 0xdb41bb470f897e)) (q (w 0xe9427584c286db 0x57409947118636 0x60c223844903d2 0x45c08d81f88e27) (w 0xcfc22587130e2b 0x41c1318267086e 0x38404c444b841e 0x192070c1e70626))) (q (q (w 0x19616c82d30082 0x7e2189c26d0541 0x1fc070471383ba 0x514389866a81c3) (w 0xaec16b47158e2a 0xec60a283b08577 0x18c238bc1450335 0x117c22c862305ea)) (q (w 0x9b413983b28e33 0x1c761db83a48e37 0x16462c885c30029 0x1c1638487050029) (w 0x168631b85a10029 0x18de030816d032d 0x52238fc1a50811 0x55c2044149822e)))) (q (q (q (w 0x77c20a81ce8e43 0xe5c1cd84448e47 0x29c0e481fa8e4b 0x1ca615484088e4f) (w 0x19d2240c4810a09 0x14162c0869106ba 0x1454278c53509e1 0x49c09682228b03)) (q (w 0x143e28d850e8447 0x101a29ac5350a15 0x57c204472b87d6 0x1cbe29a84fe8e5b) (w 0x95a242c4850a15 0x145421f450b83c2 0x11ac23f852c8e63 0xe641ff447f8a32))) (q (q (w 0x1cd601282d88e67 0x119c39bc5290a2d 0x11d239dc43b0e73 0x424984758a46) (w 0x107c21e473d823e 0x1cfe295850c883f 0x10443a0c5350a29 0x143429584e88e87)) (q (w 0x1d1620983a70a1b 0x14b23a3c2ab005d 0x14a428046cf8d9e 0x1d2e0be81748e93) (w 0xe2a3a6c41d08d5 0x119a1c5c11d072a 0xbac330474f86be 0x10ce18784328ea3)))))) (q (q (q (q (q (w 0x65a27bc50709ed 0x65a283c17f0306 0x14ac279475382a6 0x1d561f6846c89e7) (w 0xc8c14983330509 0xa4c1924757864e 0xc241bb4759866a 0x1d643ab8285060e)) (q (w 0x1d66170862e8eaf 0xa123adc29905b5 0xe041d3436786ce 0x107422186328ebb) (w 0xb8429f475f8836 0xf523b1c62f0ec3 0x1d96201840702ba 0xa123b3c3270c41))) (q (q (w 0xc9a3b4c333066a 0x1d0421e476b8536 0x49c112476d881e 0x1dc6169861e8edf) (w 0x110c22481e50869 0x1dce197843c83cb 0xf4a3bac2d70c3d 0x110e221844702be)) (q (w 0xb520b8c1710335 0x155400a42d5803a 0x78413245558abe 0x11d4256455f84ce) (w 0x5223ac2750002 0xd041be41218242 0xe22256c27d0502 0xa9414e4389872a)))) (q (q (q (w 0x1dde103866a853b 0x1ddc3bcc1c503f5 0x14ac246466b8cd6 0xac10280bc891b) (w 0xffe16683fe8a57 0xf723bbc2f50bcd 0x3fc131477b87da 0x123624684ca8efb)) (q (w 0xad4265c0cf0699 0x116c22a83028eff 0x1e0e14c83268f03 0x1923a9c7530335) (w 0x1b7a032c2d9003e 0x1bcc1b946df808a 0xbac29c47858696 0x1e2616e85ca8f0f))) (q (q (w 0x9d23c5c33106e5 0x138426244b38966 0xc840128322898b 0xb5c01082d28f1b) (w 0x1dac14d82d48f1f 0x1dae0af826685ab 0x13323c8c10704c5 0xa8228cc5190a36)) (q (w 0x110a150c2d30f1e 0xcdc1bb478f866e 0x7ec01181488f27 0x72c2dd479583f2) (w 0xb8429c47978b7a 0x1e6e1db83a08f33 0x1e7626d84c10631 0x119a3cfc1410759))))) (q (q (q (q (w 0x1b741d947a18e92 0x8440fe46dd8756 0x1e960ab83d28f47 0x1e262e287890ba9) (w 0xc8419380ad0685 0x12c625882748f4f 0x16fa268c4e109a1 0x1e6c2ea44e1820e)) (q (w 0x8d413047a98ba2 0x1eb614c83208f57 0xe8a3d7c1090b7d 0x8442df47b1826a) (w 0x84422347b38b76 0xe2e139838a8f6b 0x73a1c4c11d0711 0xe6c21841cf8236))) (q (q (w 0xc0613883008863 0xe3221ac39b0869 0x46c0e6438d823a 0xc0e1388302839b) (w 0x5ca0bac11902e9 0x9c418241738232 0x52e08b814a860b 0xa7a373c3970dcd)) (q (w 0x9bc162429f84da 0xb0e13782c2858b 0xf5a1e9c39707a5 0xe641fe43d7872e) (w 0xf561cb83d487fb 0x10ca391c11b0e45 0x4643a5439b8736 0xa76136829c8867)))) (q (q (q (w 0x7023a5c2710f01 0x43c09b41138226 0x4de0888164821f 0xe120b2c2690521) (w 0x4541c141c1822a 0xa461078594822b 0x19aa12cc2590e29 0x1c243ab43838022)) (q (w 0x11e623c8000870b 0x223dc47b0001 0x124c08f400188ee 0x124e24a811e88ef) (w 0x54208fc497023d 0x12bc13a4151893a 0x54628d815084eb 0x1222243c4ab090d))) (q (q (w 0x148c27144898956 0x125e291849e892b 0x9d2249c5250925 0x13f400042758a4a) (w 0x11e626a84788003 0x11ea24ec4d50961 0x45c00a447b8952 0x4960928014822f)) (q (w 0x5208ec11d0029 0x46c00a41198232 0x48e09180148237 0x5224fc5a90029) (w 0x16bc00a44a98b66 0x12be2b880148957 0x52258c5b70029 0x14dc00a44d58b56))))))) (q (q (q (q (q (q (w 0x1e0038132802b 0x4ca006c00d0265 0x167c09940118022 0x70613581c08267) (w 0x70208ac26b0229 0xe3c08a41c1871e 0x9ae1398388822b 0x1b9a1c4c3950719)) (q (w 0x9cc08e438d82ae 0x4ce31f8132823b 0x12a21c7c641093d 0x191c255449f8c96) (w 0x12ae2bd84ae8953 0x1352257c64f0961 0x150400a44b18c86 0xcbc2708556802b))) (q (q (w 0x12de38684b689ab 0x61409383d50811 0x16f2271c7650e66 0x1c08d44fd88b2) (w 0xd4c1bd451b801a 0xef41df86d48a47 0xefe23c84a6877b 0xb12253c6f905a1)) (q (w 0x149616c82d30082 0x100c20481850e65 0x14de15782d68807 0x9922a0c63b0699) (w 0xd743bf457184a2 0x165608487988af7 0x1d24234459f8b7e 0xad436d85c48b53)))) (q (q (q (w 0x1c2c845ab855e 0x119a2d7c00d0022 0xe041f6840f090a 0x8d413245b3883a) (w 0x18fe10785568b6f 0x119c320c52909d1 0x190e1c083ed0f52 0xc6231dc63b0695)) (q (w 0x27c323c34b0e1e 0x16ba325c2f5065e 0x19ae2e7821b043e 0x174c373c45d0b79) (w 0x190a2d9c5b30df3 0x1be42e885d5083a 0xbd42e38321050e 0x16ce2ea85d10b66))) (q (q (w 0x149c25e84d5062d 0xfb436e8467050e 0x16f422e85d30712 0x10742e785c305ea) (w 0x175427e85d70bb2 0x167e2cf85d48c87 0x119c37cc3ed0df1 0x1eb42cf85c48e13)) (q (w 0xdf42d986430b8e 0xd4c27e85d70bb2 0xd942e48309061a 0x173c14283690bb6) (w 0x49c1ea459f8b86 0x1b9c3b2840307fe 0x170c2e7828506d2 0xf6c23343ff8b3e))))) (q (q (q (q (w 0xf6e2948349081e 0x145428b84c90a6a 0x135421c45b3883a 0xdf420183b50b66) (w 0xbd42de845d0ba6 0x172418683530b8e 0x175c2ec841d06ca 0xa141b485db09fa)) (q (w 0x13562cf85c30b9e 0x133c02b84bb05a1 0x16fc084857b0a72 0x11742e9837d056a) (w 0xc842e282870b7a 0xc341ff84d50f5a 0x17241b585730612 0xa141b485db06ca))) (q (q (w 0x111a184c5c30b9e 0xc3418883090f66 0xc262e185cf050a 0x33c325436586ee) (w 0xdae00f811686d3 0x10f2184c30906f5 0xd741b443ff88fe 0x16fc081857308ff)) (q (w 0x164226ac4e10aae 0x16043bd40418082 0x160620e83810d9a 0x176a2cfc15d0ed5) (w 0x13562de84d508a6 0xfbe1f883ef0da9 0x99c13181830379 0x190e0df84108b67)))) (q (q (q (w 0x1354387c45f0b91 0xccc2e383090b7a 0x170c2e7828506ca 0xc2627e85d70bb2) (w 0xcce0da823d04c9 0x15ec246c48d01d5 0xc2419d836489ab 0xc262e185cf050a)) (q (w 0xcee067835d0695 0xc9a1b2c20f0ef9 0x841934715850e 0x1d5e08185be8e93) (w 0x119a2d7c5cf0b5d 0x214181476b87da 0x175a3bec3250642 0x1ea62e9878188aa))) (q (q (w 0x11ac3d9c25506e5 0x1dae20e876a8f6f 0x1ee61d982a70759 0xc5a3cec79d06e5) (w 0x11742e947bb8516 0x32407080ca8f7b 0xa5c3be40e184c6 0x72c0fc429784fe)) (q (w 0x32c03f80988f7f 0x844130407f8192 0x32612a846c8133 0x7fc0fe81db039d) (w 0x1f0e19484468f83 0x111a1e6c3cd0509 0x82c22247c5886a 0x125c09b47c7885a)))))) (q (q (q (q (q (w 0x7240ff47c988ee 0x1f360f484348f97 0x1f3e13f82810611 0x10d23c9c2c90f25) (w 0x1eea3e8c3d30252 0x8f413047bb85ea 0x1f560e587948fa7 0xb4a36cc2af0db1)) (q (w 0x5741e947d7855e 0x1f6e20d84448fb3 0xc923eec2990755 0x522364c29b0d92) (w 0x1b8a3efc3cf078a 0xb62371c31d00a6 0xa6436d86c90082 0x10404283248083))) (q (q (w 0x1df2020c7ad0532 0xdca149c27f0526 0xbb419346cb8d96 0x9d613a84b48fc3) (w 0x98a142c2fd0509 0xb0416b42fd8422 0x1f8e0f88418896b 0x6d4203818704c9)) (q (w 0x1f9e15782da8fcb 0x115429282a70805 0x44a201c27d08ae 0xc1c18144a5894a) (w 0xc9404287ac8fd3 0xaa436e47eb8532 0x131428947ed8756 0xa5614a82d88fdf)))) (q (q (q (w 0xc5a3f8c2f50631 0x146421d431785ea 0x1fce22c85d68a33 0x132a3fac1bf03f1) (w 0x10b422347f789a2 0x1fee11d85bc8ff3 0x5740c187fd8b5e 0x1ffe220826704c6)) (q (w 0x136429486f908d9 0xca42ea835906e6 0x200622f85bc8df3 0x1c22401c1010ae5) (w 0x9840ce840108ca 0x14a437c8465846a 0xdcc26e84d90902 0x175440085c906b2))) (q (q (w 0x3b422083b50652 0x201611f85bc8df3 0x3261af80c906e5 0x172c2ed86f90ffd) (w 0x1f4c11d85ae8df3 0xfb420e87a88fff 0x1364294846d08d6 0x20142b9835f06e6)) (q (w 0x99c13080ed046a 0x17641eb815d02be 0xca42e585db0baa 0x10d237cc6f90552) (w 0x201e22287a9861e 0x98408081bd025a 0x1f6c384480984c6 0xd7c1b984d90a52))))) (q (q (q (q (w 0x175440487db8ae6 0x98c07683290bb6 0x202e0db87869013 0x202613085d51012) (w 0x14e40db81b30b5d 0x2024222842b05d6 0x1be42e582610baa 0x20360f484449013)) (q (w 0x175407688050fb5 0x202c2d747db8bb6 0x1f6c13381831017 0x1f6e40683290baa) (w 0x1eda406c35f0f6d 0x202207ec35f01fa 0x1be637c85cb0fb6 0x1e1a3dbc2110b75))) (q (q (w 0x1edc37c47db8366 0x202608087868df3 0xdcc26c85290e11 0x3b4404857306be) (w 0x1c2420e87808e13 0x8e436a47098652 0xb8c17383c3084a 0x14a4200846708da)) (q (w 0xdcc26e84d90902 0x15cc2d7835f03a2 0x14e40db81010366 0x163c2e085cd05d6) (w 0x174a171c0ed033a 0xb8c36ac3ed0e12 0xca42e5826104c6 0x6dc3fe42e38bb2)))) (q (q (q (w 0x20142b980fd0a72 0x60c11a85d7083a 0x3f6133832908aa 0x1c260c1824d1015) (w 0x14c426f80f306e5 0x15cc1af853188da 0x3f42e983ed0e12 0x3f611a832904ce)) (q (w 0x136429486d508d9 0x20142b9835f06e6 0xb8c11a80fd01da 0x3f62ec83290b96) (w 0x103c20882f30225 0x11dc27284a3022a 0x8dc1e183ef08fa 0x1b1423584390d9a))) (q (q (w 0x136426d85350a52 0x15cc1af837309ae 0x173420e82e71012 0xfb4076858f0b82) (w 0x1fec405411587e2 0x174c1f6853085c7 0x3f607e85d485cf 0xbac2d781b30a71)) (q (w 0x9940ac85bb040e 0xfc627e85d685e7 0xb9a1ffc41d07fd 0xd7c1ff85d708aa) (w 0xbcc11a88050ae6 0x2024173c2010652 0xf7c15981368947 0x125c25981c10ef6)))))))) (q (q (q (q (q (q (q (w 0x8e423b847d092a 0xfbc22a846d0ba6 0x107421384250bae 0x10f41db83c30782) (w 0x13c429486c5087e 0xdcc26b84d909b6 0x3b4251857306be 0x163c2e085cd05ce)) (q (w 0x176407e82010652 0x172c2ed85d50df2 0x107408a846681fb 0xf0c102843e822b) (w 0xd7c40185388383 0x18fc2dd42b385d6 0xb8a1e0c0f705cf 0xb8e13182670306))) (q (q (w 0xf0e1af88050ae5 0x11aa171c2e30ba9 0x111c1da841b08ca 0x14a426e84810892) (w 0xfbe076837309b2 0xfbc2ec81150fe5 0xdcc26c85290b7a 0x3f417185d501da)) (q (w 0x52208ac5db0b96 0x7ec0fc80b10082 0x16bc19681c30b8e 0x14e408281b30aae) (w 0x57416e82eb0b8a 0x1062de85bb0892 0xcc42ab81050f0d 0x98402083ef8bb2)))) (q (q (q (w 0x119611481f88083 0x1ffc2dd844902ae 0xfbc020825d0b7a 0x3f417185d5022a) (w 0x20042e440418b96 0x172c2ed804106b2 0x3f63ed866a8083 0x1b1421e841d07e1)) (q (w 0x8f4335411589b6 0xf041b942e38b7a 0xbcc17185d9022a 0xf0c17943c18402) (w 0x16ea179c5d50782 0xcc417343c1841e 0x3f413242e78bb2 0x175417982e705c6))) (q (q (w 0x176c08a837281fb 0x1edc2ec80ed0402 0x176c2e5804101fa 0x10407e85d50566) (w 0x176207ec5db0b96 0x155c07e83310f6e 0x1062e580410782 0x3f60118085022d)) (q (w 0x14ea08ac2eb0a75 0xb7c2f542b385c2 0xb9e19885f885c7 0x1bda179c05f032d) (w 0xf0e2f78011001a 0x1e121f7c41d081d 0x1c1e143f186b6 0x10240ab81948787))))) (q (q (q (q (w 0x12560d2819688ef 0x66a24bc3070601 0xd9a251c7530296 0x10cc0cd430d861a) (w 0xb8c29d43678332 0x10ce25e873085c7 0x129e14584a70f75 0x15c21e1c5ef0785)) (q (w 0x1b441d244dd8366 0x55c0a544e5887e 0x15c636286cc8a63 0xf0a09ec13d0329) (w 0x101a2c7c23d0476 0xacc2fa45c18306 0x86410e83c28567 0x17614d805c8c7f))) (q (q (w 0xa6e0f287d10885 0xc92221c50d081d 0x1822335c32101fa 0x69420346d188be) (w 0x143628684108dab 0x1be63668741081d 0x46a384c7e90649 0xa9414f47318106)) (q (w 0x10ea3a0c3270646 0xb842a347818d8a 0x1e1e1e285308a8f 0x66a3dbc14503f9) (w 0xeca3e8c119022e 0x1c2419347db8532 0x1ff6392869a8ff7 0x596134827502c9)))) (q (q (q (w 0xe541cb87dd0d25 0x9d60da87d284d3 0x1ffe15482a70649 0x200600f80210765) (w 0x12a2401c2ff0711 0x562d3801505d6 0xa643c188030765 0x20161a183229007)) (q (w 0xf82404c4350889 0x1cdc23445378a6e 0x1b3e367876a8e6f 0x32405c2a70625) (w 0xa94189480f8312 0x20461c08410854b 0x1792409c2e10a79 0x3e429f481585c6))) (q (q (w 0x112c30b40f98c4a 0x156c2ee85fd0c12 0x4dc23c84a0902f 0x34003849e826f) (w 0x68400344798d32 0x68428d44a1834e 0x5fc0ba4819834e 0x1bea40ec1951037)) (q (w 0xa442f5863f020e 0x1c2cc463f841e 0x17d240fc60d001a 0x992410c2e1080e) (w 0x652148c1070522 0x340038119022e 0xcac3c248238266 0x65401e836a904b)))))) (q (q (q (q (q (w 0x178c0b3836b832e 0x1bfc17a87848bc7 0x17dc1ac88278bce 0x11642f483230bf6) (w 0x178c06b808908a6 0xc8c41345e3819a 0x17a41af808b019e 0x117c2fd85f7039a)) (q (w 0x178c119845308b2 0x3fc061863f0aea 0x59c13280ed017e 0x86410783c3047a) (w 0xf04148821d0442 0x14f205fc20f0bba 0x207a061c60305be 0x6841e142918022))) (q (q (w 0x2fc10e8219041e 0x8cc22c81cc817f 0x83c05f85ba839b 0x8660088822817f) (w 0xf0615a85410ea9 0x10ea2a0c7430875 0x442ce45e38e6e 0x59c0b680070c7f)) (q (w 0x3431f47438c52 0xdaa31fc629000e 0x114c2fe481f834a 0x7fa413c0bf1047) (w 0x1e02414c1430156 0x119c315852d076e 0x15e40cd835d028a 0x20a42ce80d5007a)))) (q (q (q (w 0x107422f8623045e 0x18b41f684590c62 0x1842ce422f88ba 0x14fc170861f00c6) (w 0x7bc0ca819b0346 0x18cc100822f0466 0x18fc2df8743042e 0x18d42ef82090426)) (q (w 0x68e05f85fd104e 0x8be0ca81ef0465 0x68c31781a5103e 0x16fc2fe87430c3a) (w 0x177c10482130c7e 0xa1c3b341a3817e 0x139c19d83a705ea 0xfac36a47678992))) (q (q (w 0x149c3b584670c5e 0xd7431583810ece 0x15e409a8145083a 0x7fc31686310c46) (w 0x116422f808901a6 0x29c0e4823308ba 0x1d0c10b86330346 0x84c31f85bf0bfa)) (q (w 0x209c31a85df0412 0xedc2f141a3817e 0x101c31785e387da 0x18c40a2841d0c56) (w 0x117422c81950c5a 0x8d40c181870c66 0x18fc41386350346 0x85c10985fd0e86))))) (q (q (q (q (w 0x8042df85df0412 0x8ac0ca40bf817e 0x84e0c084068347 0x188210bc6cb0879) (w 0x6523b3c62b0516 0x20923c0c15902aa 0xfdc36a482585ea 0x20ae16f85ca904f)) (q (w 0x20b60ac81550325 0x163216fc2df0ea1 0x18222c6c35906b6 0x184c3a8c53d05d6) (w 0x20c6175853c905f 0x3ec2bb48338c26 0x1ffc1ea48358ab6 0x20e61708602906f))) (q (q (w 0x20ee304835b0aed 0x7fa41ec2dd0a99 0x87c003483f8286 0x11043ee48418436) (w 0x22c0e648438fd6 0xc0c40248458466 0x2112402c27d0502 0x1a0a422c23303b6)) (q (w 0x15fe2c6857f06be 0x16362a9841d0a9d 0x1a0e198841d042d 0x5ca3fdc4590ff5) (w 0xbd4323417388ba 0x8ec131484786ba 0x98c38182669093 0x212e0d681148e07)))) (q (q (q (w 0x1a2a426c22b0f01 0x213e32b85478a8e 0xb7e16f883d0a85 0x9fc1b74543909e) (w 0x15fc282483d84fa 0x20f641e837a8a0b 0x17a2427c2650bbd 0x214e1ae885188be)) (q (w 0xf0c2dd884d04cd 0x177c427823d0476 0x1c0e38185de909b 0xdec19483530d9d) (w 0x17ac367c41d06fa 0x11642f985f705d6 0x86c2fc820108ba 0x6bc2fa81ad0a76))) (q (q (w 0x17ea427c5bb0bbe 0x994381884f08a6 0xf0a381c5df0476 0x1c0c42681a1034e) (w 0x2ca381c5df0b76 0x64a3c6c3230f1a 0x21360d4813b00b6 0x117422c83890759)) (q (w 0x740118198909f 0xfa422a838a90ab 0x111c15487a48717 0x1e9422443e9888a) (w 0xfa421a830f04fe 0x21660c581f890af 0x98242dc3b70801 0x217610f82418482))))))) (q (q (q (q (q (q (w 0x70c0ed870b0b75 0x184031873083b7 0x217e0cc81f903fa 0x12ca1d0c4430741) (w 0x1702221c47d05d2 0x8443e945c1830e 0xc4c164852490c3 0x8440fc42a18542)) (q (w 0x185c197855a90c7 0x17e4197855890cb 0x21a6108844890cf 0x21ae195832f0ac9) (w 0x21ac2b6832d0d1d 0x19a4198856290d7 0x21b610682668ac7 0x158c338486f834e))) (q (q (w 0x77c0fc456390d6 0x21ce382863890e3 0x2d2242c48508d1 0x21604288758286) (w 0x21de28884eb0745 0x982320c6410745 0x65243cc1a104a6 0x20c0e7487b807e)) (q (w 0x66243ec1fd03f2 0x119443e487b90f6 0x68e0d185dc88cb 0x104a43fc4650b76) (w 0x1fbe17a87f10fde 0x22060ae81570331 0xb5a441c80b05b1 0x1e42442c27d058a)))) (q (q (q (w 0xa9c22442218442 0x59c11742a78642 0x98410682070432 0x9ce1398388845f) (w 0x177207ec27101f9 0xe5c3d243898e06 0x146e008851a8f23 0xa9a3d2c0b1107d)) (q (w 0x44409b42a78672 0xfa639283e8826f 0xef2401c0131005 0xc03543918722) (w 0x4cc28d406980d2 0xce619c829280d7 0x76a1dec45f0ff5 0xd41df41db83ba))) (q (q (w 0x1ec05081d50226 0x104c207834b0692 0xd61c082f50fe2 0x61403dc2230fa5) (w 0x44e30682908143 0x1f020c2c01d0e91 0x10220eac5dd0286 0x206c0c943498362)) (q (w 0xfc617a83f0877f 0x146e01383a90a61 0xe5c0c382190b5d 0xdca3a4c409080e) (w 0x147c1af87fb89be 0x81c12782609037 0x21ec0c08174907f 0x81c1304887832a))))) (q (q (q (q (w 0x98438982569113 0x83410382188e27 0x223613e87329117 0x7ea447c3591049) (w 0x222c10c826103ba 0x84e10981969123 0x224e10682070b5d 0x22560e780050291)) (q (w 0xe661cb83990809 0x101a202c29f0649 0x61c36a4897910e 0x226e00e81fc9133) (w 0xfa2446c88d07a9 0x11c16b489d828a 0x228644e81fc913f 0xf5a451c3e704e5))) (q (q (w 0x19721ebc3ad0f72 0x15422a4c54905c2 0xc6a3dcc66505c2 0x10ce14583b70866) (w 0x229635383b70d75 0x98a087c49b021d 0x1e84200449b9126 0x1cd603187348f43)) (q (w 0x1ada453c73103f1 0x1f42351c6a3076e 0x4cc250800d0022 0xe3a3e8c1a1034e) (w 0x684250800d0022 0x18ac10388a9834e 0x4425748ab8d26 0x22b634d8007001a)))) (q (q (q (w 0x5640d082070422 0x22c615a834e915f 0x19be337841d0ce5 0x322339c2b507c5) (w 0x1e1c0ca48b387d6 0x85a111c1670446 0x207c0e647878662 0x24002812d02ce)) (q (w 0x1b2e365843e916b 0x11da45bc3f7080d 0x8ec00884778456 0x6bc1cc822f047a) (w 0x7e409c81129173 0x96c45dc24d04a2 0x1c2c0f98896917b 0x225e04181af117a))) (q (q (w 0x222c0f9816b0329 0x1c2a45ec1af0732 0x22e444b88bd1176 0x186244bc0810106) (w 0x22ee1f583f30192 0x1d24064824f0c31 0x4e40f9870b046a 0x22fe0d7840707d6)) (q (w 0x22f445d82350e15 0x15dc20388bf110e 0x6bc304832d112e 0x22e42ad860501da) (w 0x225e0538081015e 0x5ac45e83f30e25 0x6bc2038195110e 0xb2e165873287e7)))))) (q (q (q (q (q (w 0x93c30182d307ca 0x1c440c387490516 0x7cc307880b0e16 0xfcc09a8139028a) (w 0x26c2048407076a 0x61e30281af10aa 0x1c2c22381e90e91 0x4e40f9832910ca)) (q (w 0x225c08183f3030e 0x2bc05388b90c0a 0x163a0c3c081035e 0x6bc1f2c70b08ee) (w 0x214c20e873a87e7 0x114c10d85fb0bf2 0x88c22c83c30bee 0xfac1f9820102be))) (q (q (w 0x6bc2048407076a 0x6bc42a81070bba 0x1bfc0644477830e 0x8d42c785fb079e) (w 0x2fc054870b0482 0x322054c5eb035e 0x163c2fd83cf05ce 0x6bc3858241046a)) (q (w 0x1a0e34185f885cf 0x117c10d85fb0afe 0x11641e185f708a6 0xb9c100815f0446) (w 0x101c1f580a90ab2 0x15d423b85eb0812 0x177407681af10aa 0x86c34140a9830e)))) (q (q (q (w 0x17a40af83590786 0x117c0b384090bf6 0x17ac10085f708a6 0x1c2c22c82330ab2) (w 0x2a411f80ff0206 0x6bc07681870bba 0x222a054c0830102 0x99c13283891132)) (q (w 0x16620c3c1af0732 0x7cc0ca887b02ce 0x6bc42a83991116 0x88c44c870a8447) (w 0xc821c4c1870152 0x9fc39487330e96 0xc861c683d504fa 0x101c19083370f69))) (q (q (w 0x51408380b50812 0x4e4089824f03d2 0x6bc42a859910f6 0x2a4111870b0712) (w 0xab40184321830e 0xec2048073055b 0x21540868059032e 0x11de0d7887b0272)) (q (w 0x185c203832b1165 0x2b40608605088e 0x1864190860908ee 0x7a4126824f0aee) (w 0x166443d81390226 0x8d40d7885501da 0x61c05482230e16 0x9e427143218712))))) (q (q (q (q (w 0x4841e883cf078e 0x65443d840902de 0x90411d82190272 0x88c38583890642) (w 0x2a40d788550732 0x41c40a4223830e 0x1bdc0598637020a 0x215405482230bba)) (q (w 0xf92054c187035e 0x88e0d785dd017e 0x1c2a0d1c1af0345 0x6bc09d81a30e5a) (w 0x219c1de85e68277 0xad442841a3800a 0xfac41043218be6 0x1454278832107c2))) (q (q (w 0x10241da81a3087e 0x16c01085f30a76 0x6540cc816302de 0x21042fc82010152) (w 0x88c0d78399116a 0x177409d858f0e16 0x9f422987328347 0xc860d7840707aa)) (q (w 0x65c0b781af0812 0x21040d18147003e 0x1c2c0d78399116a 0x68e2ee813b0b1e) (w 0x51c204829507a9 0x68c2f280630332 0x163c38588b51082 0x17740d783990276)))) (q (q (q (w 0x6641c682d88277 0x334176808c828f 0x120c25e80eb0632 0x27c21f85210a2a) (w 0x64440185e710ce 0xed4190814700a6 0x2a40c380ed0812 0x78c0ed82230ab2)) (q (w 0x4410d85f90402 0x5b437b81af0732 0x163c38581670276 0x57c1f941478bba) (w 0x17740d781470812 0x107428c857a828f 0x114c22f85fb0bd2 0x80422c81a38bee))) (q (q (w 0x163c1e2870b0bf2 0x19c0cc88810296 0x17740c381af0212 0xa561da85e50276) (w 0x86c22c81a30bf1 0xed4100815f0022 0x68c39582e68347 0x6bc1cc82950bd6)) (q (w 0x15642ee818701da 0x179409d86f70446 0x6bc20481a38aea 0x17740b681670be6) (w 0x40c1714295828e 0x51c2f282950202 0x76c1194147830e 0x1774005803d039a))))))))) (q (q (q (q (q (q (q (q (w 0x27c196879c852b 0x17a42f3835905ea 0x117c3c185f70bf6 0x34c422845908a6) (w 0x52c14a86f700ce 0x40c38585eb0f02 0x61c076823f0202 0x88c2ac85dd0152)) (q (w 0x6bc0cb81950276 0x114c05082ca85c7 0x146c29883c505a6 0x2860d78409080e) (w 0x177414a87210b1d 0x6bc0a38197032a 0x14c41e2807a852b 0x28414a84090346))) (q (q (w 0x17cc0a3819505c6 0x4ec11185dd035e 0x1d2203dc5dd08ba 0x1492050c1af0476) (w 0x222c13e83f508be 0x26438583d5071a 0x6bc1cc84070142 0x224209dc1450272)) (q (w 0xf4033414790c2 0xe64050813b045e 0x2860a18139035e 0x4ee24f888f0ca1) (w 0x6540cb80a10811 0x862050c1af00f6 0x19c20d1c23d0476 0x1adc33286810f76)))) (q (q (q (w 0x12f4362843f0d4a 0x19d2111c4d709b6 0x19a4346868f0c96 0x158c11183730aca) (w 0x117c1da87ff0a0a 0xfe420484e308b2 0x42402f83f507ee 0x2fc44580cd0202)) (q (w 0x1c2c11780a10402 0x5140a384070346 0xe640ca81970272 0x2a40c380ed035e) (w 0x4e40fb40a180f6 0x222c38582270346 0x6bc1cc80a102ce 0x2242050c07b0152))) (q (q (w 0x4e405481af0732 0x51e385889900f6 0x1494169835106ed 0x1024271838d0e52) (w 0x68e1cc805f021a 0xa2c432809f0e21 0x20dc30242238ab6 0x102430783b50446)) (q (w 0x2fc09a81a30c06 0x106420182848347 0x186420d841d0c2a 0xe0430a42238026) (w 0x139c1da83a308ae 0xd6428a84090c0e 0x16641118217087a 0x182419880c300c2))))) (q (q (q (q (w 0x9ac0d181010206 0x18641fa83f90c22 0x84c41386d50c2e 0x222c10881ef0ab6) (w 0x183c0a38201017e 0x4d409c8143028a 0x61c07681af0732 0x286050807b0152)) (q (w 0x30e44581810da9 0x2a403d80a103f9 0x65403d83990186 0x218203dc1af0142) (w 0xc3c3e640a1836a 0xf3c04c8869088a 0x72c03581b910ba 0x284108872503b6))) (q (q (w 0x2a603d85bd0b76 0x10240dc80a10b5d 0x7ec0fc80230fbe 0x16f42dd82110152) (w 0x5cc11940c380f6 0x9ca0a3c00b0102 0x2d418f83ab08ba 0x10ac13180c1028e)) (q (w 0x6e40a480c30476 0x1f7c43484450812 0x2a40fd81f90046 0x16ec2de82110142) (w 0x38c08640a980f6 0x7ac21887cf0622 0x1f3c04a810c8187 0x25c3ab882a812b)))) (q (q (q (w 0x171406181ed012a 0x10c01d875b0a72 0x51c05a86c1008e 0x8c0a485bd025a) (w 0x4a42dd81f903f6 0x25c21881ec8077 0x8cc06a810d0f9e 0x16f409681470076)) (q (w 0x114c22c85bb03f6 0x9840dd82630152 0x51c0fc80230b22 0x8ec2dd820703f6) (w 0x1ec2de812d03b6 0x11e06788248077 0x17242b985cb0b8e 0x117c28285d70bb2))) (q (q (w 0x2b407f845908a6 0x2a40fd803b09c2 0x8ec13180ed03b6 0x1ec2dd82070b7a) (w 0x25605681fa8077 0x1ec0da81b90b5d 0xccc44940978076 0x1ec2dd85bd04ce)) (q (w 0x224c2dd40c3812e 0x1ca41bb40e380f6 0xfdc1fc836f0612 0x52608187cf080e) (w 0x176c28f83590ff5 0x101c1da83f7087e 0x5242e583310812 0x17242ec820101da)))))) (q (q (q (q (q (w 0x2a403d80bf0aae 0x2a607180c3012e 0x16f405487d30b5d 0x2a604b803b00f6) (w 0x1164204815710fd 0x16f4054820d04c2 0x25c01d807b0b76 0xcc41af82168077)) (q (w 0x16f422f803a812f 0x1f742e8403b80f6 0x10ec2e283b5076e 0x14b426486c50efe) (w 0x192c23385c70a4e 0x17241f6835d019e 0x117422f85d304e6 0x176c01d85d5081a))) (q (q (w 0x1fcc08185730b7a 0x1b3c2eb407b8b7a 0x175422e84590ba6 0x176c03d85bd0076) (w 0x2a629183fe80f7 0x2a2061c7bf08c9 0x1efc03f85d70652 0x8fc2d7815302b6)) (q (w 0x98c11a81830476 0x1f3c05f84e104ce 0x1fc03d855680ff 0x1ee2ed85bb0b7a) (w 0x11141ae83b50f41 0x174c21a85c907da 0x15cc22e845908be 0x4b411e82630206)))) (q (q (q (w 0x67410887cf0baa 0x5743df880880ff 0x98a054c12902a6 0x16bc0de823b0212) (w 0x8443e7807f0152 0x1724067884680ff 0x11140ab846481c7 0x8ec10887cf086a)) (q (w 0x218411d85af09fa 0x11a203fc07f0132 0x5261f683810c82 0x5ce197828b0e21) (w 0x17441db81490f79 0x17542de81350282 0x8d42ec85bb0bb6 0x16bc27e84650bae))) (q (q (w 0x80413087d30476 0x176c03f85d900f6 0x60601d85bd0b76 0x8ec2d781530185) (w 0x16ec2de80c38306 0x13242d5834c830f 0x119c32585270b8e 0x17241f680cf06ba)) (q (w 0x116422f85d30bae 0x98c081857308ba 0xec2ea85bd030e 0x30c13141878bb2) (w 0x16f40c3855709c2 0x54c3df40c38b76 0xd1c3b541878faa 0x14a41ee81a3881e))))) (q (q (q (q (w 0x13fc28084f10a6a 0x17241f683810802 0xedc22e845f0ba6 0x30c2e881870bae) (w 0x1ec1008181033a 0x16ec2de807f0bb2 0x1ee2ed803b0baa 0x6cc2d788931091)) (q (w 0x8f4449407f836e 0x1fc061c26704ca 0x10743f9407f8212 0x175a0c0c2110bb2) (w 0x2a43df85d9083a 0x30c0c085b302a6 0x27c22f80e28153 0x1ed419483370b8e))) (q (q (w 0x15cc20d841d0bb2 0x2a408385570206 0x1ec3f987cf00fe 0xec2de85bb0bb6) (w 0x1a6420e869c80f7 0x107423c407f8d36 0x3400884af0ca2 0x1992054c07f000e)) (q (w 0xadc09b40c385c2 0x3ac1a683df013a 0x13a424184d109e6 0x622071c4ef09da) (w 0xb1c028c3fd00a2 0xeec1dc811f093a 0x1a941c080e30746 0x51402983ed06ba)))) (q (q (q (w 0x65c3568681026a 0x117422f80cd032a 0x12bc03b81c90466 0x16d4359816702ee) (w 0x8ba0c0c58b0c9a 0xdaa0ddc23d0342 0x140a0edc00f0016 0x67c015840102a2)) (q (w 0x546174849c8057 0x10941f6802b0885 0x153c355856b084e 0x19242d886b70d46) (w 0x15b2015c3930d62 0x107421084230302 0x117402882c70056 0x65409a8143028a))) (q (q (w 0xe4c05f82010076 0x42408180ed02ee 0x1fc0dd81db04ca 0x2a40d0823d02ce) (w 0x81c108820d08b2 0xc8c337402b80f6 0x3ac21f809f0652 0x13bc27384830a2a)) (q (w 0x117435783810746 0x7cc04488a50d4e 0x6543288135028a 0x14c066820100c6) (w 0x2fc2b786b90d76 0x60417086668303 0x65c01586b50aa6 0x3b408481bb03b6))))))) (q (q (q (q (q (q (w 0x68411e816704ca 0x81c01d807f0152 0x1ec22c820d0422 0x14004836a8057) (w 0x6ec0ed819700ce 0x9940848167025e 0x2611e807b0342 0x10ec1f6835d0e71)) (q (w 0x1aac35c85890cfe 0x60635886b70d46 0x7ae33c835d0b09 0xd04193828709ca) (w 0x7b61a983770652 0x19ec38e86d90699 0x139c264876b0d3e 0x84e28b85290a2a))) (q (q (w 0x7ae0f683b703d5 0x7b61bb83230541 0x1aa20f5c1eb0425 0x1a9a109c6a10eba) (w 0x139c109871d03d6 0xe9a0f5c43d0a2a 0xd741c083ed01c6 0x162c35286ad0d02)) (q (w 0x1acc32686bb0ada 0xd04193828703d6 0x2240c081ed0652 0xa0413c80db00ee) (w 0x1174028845f04fa 0x65409a814503e6 0x424029800900c6 0x3340ed80ed0206)))) (q (q (q (w 0x59c0dd8265032e 0x4bc0bb81a1047a 0x84405f82010076 0x26015807b08b2) (w 0x84434d88af1115 0x14a40d1877a80a3 0x145428b84f10a6a 0x1a541db83810876)) (q (w 0x1a6434e86770d26 0x1b3c25840e38d2e 0x97c31e84790952 0x222c003800d0022) (w 0x80401d845d01c6 0x834103802b08b2 0xae03d800900a2 0x1c00680110239))) (q (q (w 0x117c0154051872a 0x38e0a283d68057 0x84403d803b0056 0x81c106800900a2) (w 0xae0e1806a8013 0x3403dc011022d 0x6843e941818266 0x6ee18584348347)) (q (w 0x76e35a841d0d61 0x1a020f5c0cf01d5 0x14ca0f6c58b06ba 0x12c3aa80df0912) (w 0x62c130404b8472 0x104439784008427 0x1f22111c381076e 0x4542f5417982f2))))) (q (q (q (q (w 0x404142c103045f 0x17d42ee87030aea 0x177214ac5df0076 0x17e2150c29510a6) (w 0x982163c5f7083a 0x13e2165c21f034e 0xa540b183e10fee 0x117c2f482af0542)) (q (w 0x177422e85f307da 0xb8e2ef803b0bea 0x17dc2f3809f0fe1 0x132c26684c10ab2) (w 0x177422f85e908b2 0x149c26484ca85cf 0xb9c3c982c708ce 0xa5416483770652))) (q (q (w 0x116415781070542 0x17cc1f6845f0bd2 0x17d42ee870308ba 0x119a187c5df0076) (w 0xca42938447058e 0xe1426582e70992 0x97c119813103be 0x18dc02280b3039a)) (q (w 0xb0c16280030016 0x17a41f682e3061e 0x117422c845f0be6 0xec2fa85bb055e) (w 0x41c1508295046a 0x2ce2ee87030bbe 0x17dc2fc83690bcd 0x117c2f484590ab2)))) (q (q (q (w 0xe043cd41cd8bba 0xb4c36d82870be2 0x1dfc2fb85e50bf2 0x149c26484e7039a) (w 0xa8414a82c708ce 0x17a422c80b3020e 0x11742f983ed08be 0xec2fa85dd0e06)) (q (w 0x200437b41cd8bbe 0x111c3c788430eb6 0xb0e19b85df0076 0x8cc21781670785) (w 0x4c39880810536 0xb543c683230f5a 0x149c264833b05da 0x118c161841b08ce))) (q (q (w 0xfb413980b3020e 0x17bc2dd82350596 0xb842f28339066e 0x17a414a81090a76) (w 0xa84381845d0be6 0x7342ef803b0bea 0x4e2ee845908be 0x5b4030875b0945)) (q (w 0x2cc2dd80130006 0x42429d82e10bca 0xec2fa85dd0e06 0x1b8c07540138bbe) (w 0x134c26684830982 0x179c04f82f50696 0x17dc17085e50026 0x3b4067853b0ab2)))))) (q (q (q (q (q (w 0xa8414a803b0bea 0x2cc2ef81070212 0x117c2f4870308b2 0xec15940138bba) (w 0x63416b40b38bbe 0x7361db843a831b 0xa5619d87770bed 0x177c01d82dd0be9)) (q (w 0x8ba159c0130bd6 0x177c01d85f50026 0x5bc29b85f2845f 0x8bc02f819702c6) (w 0x17ac42584d709e2 0x177c01d85f50026 0xacc2f285dd0b76 0x1bdc3f5814a845f))) (q (q (w 0x179c2fc805d0596 0x6642ac832d0662 0xbac29d805f020a 0x18dc11783730652) (w 0x177438180ed1096 0x8d42ef803b0bea 0x179400985eb0542 0x17ca009c5bb0566)) (q (w 0x4c02ec3ed08ba 0x177c01d85f50bba 0x17d402e85dc8027 0x17aa02ec5df0076) (w 0x1c0c16e80b30212 0x177c01d85f50bba 0x11742ee40b38bca 0x17cc1c085f6845f)))) (q (q (q (w 0xe8c1db85f88567 0xd74233852709ce 0x215c15985e9058e 0x4f42f8845908be) (w 0x8fc1e185750256 0x118c12d823d0476 0xec2fa85dd0e06 0x4d4117805d0bbe)) (q (w 0xa5209ec5bb032a 0x52c22c82730fba 0x13240ca826102aa 0x17a41ae87550a4e) (w 0x65c031813d08be 0x8bc2f985dd0b76 0x177c01d85f50026 0x146c3eb84ca827b))) (q (q (w 0x1d5429384c9027a 0x4c01d85f506ba 0x177c0ca822f0be6 0x17742dd845f0bd2) (w 0x4f41428574827b 0x1774381819700be 0x16ec2ef803b0bea 0xec14285f4827b)) (q (w 0x177438185bb035a 0xeec2f8414b8bbe 0x179c259847d0fba 0x33c17a82f10096) (w 0x9cc2fb85e90676 0x1c0c076845908be 0x17b42c985e10bba 0x17cc3aa85270992))))) (q (q (q (q (w 0x177c01d85f50026 0x100415182e5076a 0x4c3aa852f0902 0x7440ce822f0be6) (w 0x14ec0d381a10786 0x4f40a58575035a 0x16ec01d85f500ba 0x15d42ee88530bbe)) (q (w 0x12e059813d0296 0x179417586c30a75 0x13c41f082dd055e 0xec2fa87550a4e) (w 0x58c02e80130bbe 0x1774025816f0be6 0x40408a405d8b76 0x1c0c02e835f0aea))) (q (q (w 0x17742ef803b0bea 0x12cc04e847a80bb 0x124047809301d6 0x122406f80dd00da) (w 0xba43aa85330906 0x33c428404985ca 0x17d407682a10092 0x5bc2f980130076)) (q (w 0x164c2f085bb0096 0x14ec08185750bda 0x17ac08385590212 0x177438185df00ba) (w 0x1260d881968027 0x12e12181c30465 0x1760d981b70055 0x8fc036c0d30465)))) (q (q (q (w 0x24e01281fc811f 0x8c09f802b03f5 0x2ce18f80b4813b 0x16fa06fc1c903f1) (w 0xf0208ac20d0f02 0xcbc3f8413d86ba 0x7e00f889a827f 0x52e19b833f0169)) (q (w 0x5560e581c30869 0x12a0d9c1430335 0x14341d1422f81aa 0xd7431d874c8487) (w 0x8cc04081fa850b 0xbd414242958392 0xa861f68222850b 0x52620e83b70291))) (q (q (w 0x1022087c493021d 0x2bc0fd42a3911a 0xb0e0a281f88567 0x227a162c4bd027d) (w 0x50401542c7807e 0x982165c1fb03fa 0x201c43442d5844e 0x1122173c3cf05c7)) (q (w 0x382187c4450f52 0x41c133837902b6 0x874083826681c3 0xc46242841082b7) (w 0x159c00680110aa9 0x12c2190c567000e 0x1a54008800d000e 0x440038118865b)))))))) (q (q (q (q (q (q (q (w 0x3400385a08667 0x7e219fc65b0022 0x114c2de41c5838a 0x7e41e143418e16) (w 0x1ac0088007022e 0x4cc21b87fd001a 0xd1e1a0824f04a6 0x102a1a8c50f091d)) (q (w 0xd041e7844508e2 0x11121a0c3470372 0xad433a43478852 0xfdc1e143698cae) (w 0xd0410f82110436 0xdbe1cc821886d7 0x87c10d85af035e 0x6d4203421f8682))) (q (q (w 0x169a0dac36b043e 0x87e0068011000e 0x18121a0c1af0b79 0x10221b5c55b013e) (w 0x87a1a0c4530682 0x1c1c7421f8d0a 0xdde349800d0022 0x11e2127c24f04c5)) (q (w 0xe440743798022 0x4b43b74039807e 0xe2600b873c807f 0x20321c6c2bf01f9) (w 0x3ec064438f81f6 0xeae1e284448727 0x1d521ddc10304c5 0x86c22343bd8a46)))) (q (q (q (w 0x6c3a343c18856 0x7840f380c7018a 0x3161ac846a8037 0x101c20483f90799) (w 0x21ec42a8730818f 0xf0e0a287b703f2 0xf1e1f481df10ad 0x12641a382a90fb1)) (q (w 0xf4c1548446879b 0x1e7a1e8c7c7085a 0x7840fc415f82be 0x4e443e43d583ba) (w 0xf9604d81fc87c3 0x774094801b03ed 0x7de03087528037 0x17ea1f9c0630335))) (q (q (w 0xb7433340138026 0x4cc006833287eb 0xde634c83788667 0x19f21fbc11703f1) (w 0x15121fcc6b506b2 0x21f2201c55306b2 0xf14224440b8282 0x10360158794878b)) (q (w 0x32a210c2cf05bd 0x46c1fb402f805e 0x8240e380948197 0x35406985a68413) (w 0x108e0aa844687ef 0x10a632f83ed0cc1 0x3400380110955 0x1c00884a88863))))) (q (q (q (q (w 0xd542594435801a 0xd6433d435586ae 0xe043a243578d5e 0xed43af443d8516) (w 0x926124863e8887 0x15e2224c42b0889 0xadc1a740f381e6 0x73430b42b781a2)) (q (w 0x6f20e6c60f0c26 0x102096c129025a 0x3dc2ae41bd8076 0x3400385a4869f) (w 0x1a5c21a44638022 0x15841988664886b 0x118a235c6bf05ba 0xcc430b44638cee))) (q (q (w 0xd7c2c544718ab6 0x100c17583f888ef 0x100e23b86ba87f3 0x54c0ae87bf05c5) (w 0xdca23bc20d0252 0x1bba235c37108d6 0xf5443e4479841a 0x19541f88662890b)) (q (w 0x1aa247c6530afa 0x9c3a044938ffa 0xc92013c1fd064e 0x40426e44998fda) (w 0x1360268074893b 0x1d605780b10239 0x47614c82690931 0x1eb414b838d0db5)))) (q (q (q (w 0xa6413487ed0dba 0x472134c3d7073a 0x4a4205411d873a 0xa6614387e0852f) (w 0x84439280a10819 0x9fc15487c4871b 0x1e540e182e307a6 0x1b34349439d8422)) (q (w 0x10d4456802b0152 0x504232440b8386 0x6e41308129081b 0x4a417341b9841a) (w 0x8a413042e7841a 0x4cc003807a8933 0x54c130407b801a 0x181a24fc1f90f2a))) (q (q (w 0x45c43144a39076 0xc7c14e44dd8022 0x29c3bc429d804a 0x1c9442b887c89c7) (w 0x1e5444a887c89db 0x1aa40ed881089e7 0x4142a8450d8d62 0x5040ae83ac8a33)) (q (w 0x10c62c18430875b 0x9be13782c10195 0x25a28dc3ed0725 0x185430b8577083a) (w 0x147e41a855b0c32 0xc8445680a90f0d 0x5860b082ac8a47 0x51a156c6931151)))))) (q (q (q (q (q (w 0x87407041478106 0x6d60da82e681c3 0x1f220eac00503a9 0x4440bc421d8222) (w 0x25e07d80968223 0x31a00dc1e10035 0x84417140c7825e 0x5e6392885681f7)) (q (w 0x16f2171c725078d 0xfb43a741d583aa 0x10d42dc80a90862 0x143435042e7865a) (w 0x8438443c78d66 0xfc42c34021830a 0x616358867d0cda 0x12f426485350069))) (q (q (w 0x181c251878b09ae 0x18542cb86170ab6 0x184430285ff0c1e 0x21b201ac3710ac6) (w 0x81c127450d836e 0x19d41b484a6849f 0x1cfc1ed43698cae 0xe7c20743db8e1a)) (q (w 0x14d436283170872 0xbd4293852d097a 0x129e22d8606873f 0x149c2ad82c50c0d) (w 0x219430242c58e9a 0x216a1ffc3ff0a4b 0xd742bb45318902 0xffe1ff85378c0e)))) (q (q (q (w 0x44a047c1c9011d 0x944456453b841a 0x8ec4564559849a 0xc341bd4561847a) (w 0x1c00684dc861b 0x8ec23b81330926 0x60c1088725086e 0x4a40ae80fa800f)) (q (w 0x941d785d088ef 0x7240df80b50446 0xfb40fc81fd09c2 0x1042ec85d3083a) (w 0x5742eb85d50b7a 0x6740d3863d02a6 0x1376139820d0252 0x104270c13908c9))) (q (q (w 0x83426e82610252 0xc463fa83108acb 0x10741f68381026a 0x176c2e885678292) (w 0x175c2ea85d90ba6 0x64c00f80b48ad7 0x7e40fe82270106 0x40c12b856b0272)) (q (w 0x49c094856502b6 0x83426e8261046a 0x4a426e8261081a 0x1b1c366415b841a) (w 0xda4343440d90b6 0xda6334868d0d12 0xa1226ec7370d99 0x69c3734285819e))))) (q (q (q (q (w 0xd64162456582b6 0x1854304836b0c0e 0x185c11a86050496 0x5bc12b80ff08b6) (w 0x4a40208139032a 0x92e1068261024e 0x176c2b982850b91 0x4e438342858bae)) (q (w 0x171c22d8284858b 0x40c12b82c50bb2 0x56c09381290496 0x8342b28261046a) (w 0xd601a860882b7 0x804125c523043d 0xb9c195839e8a47 0x168c054837908c6))) (q (q (w 0x70c34281a1055a 0x150a1cfc1a10056 0x36c022803d05ae 0xe7c42c82950466) (w 0x11c30a439f835a 0x18242bb86070c0a 0x6b428286e1073e 0x7ea023c25f01da)) (q (w 0x216414a81f910ea 0x136c362840b073f 0x1a4a205c56306e6 0x1a7434c86970542) (w 0x1fe0df802b00fe 0x6742058357073e 0xfb420e840c8543 0x1a2c344868706af)))) (q (q (q (w 0xa84205c6910d1a 0x102c419819d0ac6 0x3fc3708563033a 0x68412f81ad008e) (w 0xb740c2404781da 0x8cc0668369091e 0xff413c81230392 0x1c402c805b0312)) (q (w 0x59c0cb805300be 0x158c076803501da 0x3b4282810d0a46 0xbac0ed4123841e) (w 0x10d20c2c2170b1a 0xfe40c2421785d6 0xbd41c086f8830b 0x1a243438675083a))) (q (q (w 0x1a44334868d0d16 0xd643ce4279830a 0x15b434082f5013e 0x1adc34786710d76) (w 0x158c091810104f2 0x22241308201041e 0x1040ad80ed008e 0xac03f8694808f)) (q (w 0x48e22f883280ff 0x1043688261035a 0x25c2184279808e 0x25e05485b90642) (w 0x83c100845f0a3d 0x9e436881230202 0x56c13980e3008e 0x117441740478082))))))) (q (q (q (q (q (w 0x61213cc261035a 0x1174304418588b6 0x40422e851e8543 0x80407682a1030a) (w 0x9e41078563041e 0x117430b8041008e 0x6742984047808e 0xcbc36682610a3a)) (q (w 0x155c20e800907da 0x174c2ed85c70ba2 0x6162eb85d50bb2 0xe7a000c0010949) (w 0x9840d1819d00fe 0x41c0ad81850012 0xac1cf4279808e 0x2434d82610346))) (q (q (w 0x41c0ad818504f2 0xcbc1ab4185808e 0x186430a86130c1e 0x9e6308855b0c0a) (w 0x160437a86d90c05 0xdac432841d0866 0x186430a86130c1e 0x98410086110c0a)) (q (w 0x61430b8279033a 0x129a0c2c047020e 0x1b3428a84bd0fe2 0x183c1b5832f083a) (w 0x181430c86150c26 0x117413cc6170ab6 0x11c08381850543 0x15cc23f870e830b)))) (q (q (q (w 0x17642de85d70bb6 0x9cc07185c70aae 0x7c04180b486af 0x65412f87b703f2) (w 0x51407183e70e2e 0x6141ab845d0b7a 0x56c0238103020e 0x6161f680c8808f)) (q (w 0x2a42dc832b1019 0x8f410f84310b46 0xd5e11a823f0476 0x18242bb832b0309) (w 0x184430286190c26 0x44a1b4c0ed030b 0xd5c1b4824d04a2 0x21aa1b4c23501da))) (q (q (w 0x162c06482eb0a32 0x156435d868f01da 0x1aec35986ad07da 0x32611a83690ce2) (w 0x15dc195841d1019 0x181430c86150c12 0xd5e076823506ae 0x185c1ab80ff04f1)) (q (w 0x1192064c0c908ba 0x104064814507aa 0x326023825b02b6 0x14b436286cd06ed) (w 0xc841f6832f08d2 0x168c05485b9086a 0x8d411d823d065a 0x219420e84dc84f3))))) (q (q (q (q (w 0x1854309860f07da 0xd5e30886050c32 0x185a1b4c23504f2 0xa8615083690ac2) (w 0x16f411d823d0b5d 0x51438d83c286d3 0x41c150836906ef 0x11c12d825d0192)) (q (w 0x1822023c03b02b6 0xa8c20340c98a3e 0x15dc1c9855a82b7 0x87a151c6190c12) (w 0x81c457839f812e 0x6840d382630402 0x117413c856087f3 0xfe60d383f9080f))) (q (q (w 0x83410f80971159 0x994133823d0402 0x15c21fcc3f90abe 0x2a4156852d0656) (w 0x10d410f82e7115a 0x69c11d845d0e02 0x83c13382630346 0xf5a173c04107f2)) (q (w 0x1c6c139884f0b3e 0xcb21fcc45d028a 0x18f422e84350dd6 0x6740d088ab0ac6) (w 0x8041038159115e 0x8fc131826506ca 0x10402383f905ce 0x69c103811285cf)))) (q (q (q (w 0x81c13143658342 0x38c1ca805104b2 0x20ba028c1a1034e 0x83c0644259835a) (w 0x32612c82670402 0x98c1cac24d0225 0x6840d380c906ca 0x99c128853a8817)) (q (w 0x324205855f04ca 0x326023804105ce 0x14a413182350e99 0x1b341a985170012) (w 0x155c20e832f06f6 0x17642ed85c70ba2 0x11c06485d70baa 0x168c19786ea85cf))) (q (w 0xcb431e8321086a 0x80410388af1156 0x69c0ce826308ba 0xb9c0d384070342) (w 0x2e7808e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194714727321077628934),(3,76171513983568989845381297),(4,9298172429181195329719),(6,1026919682631073931),(8,1026919682631073939),(9,2064566),(10,8855446041971129401478),(13,57128497300361709953925264),(15,101167351849095),(16,73148055835457595490033799),(19,69521167673662056447795350),(21,8412557571359201657000),(23,4381495706021261492624337325392006),(26,337600321879096816841274747573954401206304),(28,584376614251204040031361687691),(29,1974465),(31,1116998273120706712),(32,1135039062526664878),(35,76171477310770968465432737),(36,1085463728873414798),(37,6899906541816393212058),(38,6493974576207536177291),(40,614090803557990551499536982176),(46,68915893003520062491336849),(50,932353986195153040),(52,113261375783055),(53,1026919683100868776),(54,6936818042713054355603),(58,1022435325195247754),(61,1026919682631073959),(63,23021416409799551524972922849677535846072304214064),(66,64685316699636716562219159),(71,7121285486198928941203),(73,896317493198766215),(74,968375087236792473),(75,343045836832964138050997653887223339950136),(76,1121502422705299632),(78,68915671629080378624761991),(80,9187564022332975931565),(84,76171477310752275358351477),(89,8006783227888810475654),(95,1515673),(97,1117005965339533329),(98,14020088509750865256508),(99,9187564032778806100141),(100,623996742129952884303647482039),(101,7158165463545855164550),(111,842274297670320275),(112,1013428676367556761),(113,74962256293718160435437736),(121,105563586043937),(124,123158188392481),(125,76171514204269011489185972),(126,116009685147786),(135,30225064149929771615404038),(136,3689623562909368254474),(137,102266662387880),(138,101717107884201),(139,873790146729820294),(140,873792345753075846),(141,873796743799586950),(142,74962256293718162583183510),(143,14905419600110310195234),(144,873791246241448070),(145,131956093354081),(146,873797843311214726),(150,1080963428250927248),(153,107214464712872),(155,2435168399753973153798),(157,343044837964751978963703097362079220498458),(158,309519165923762284773637333018),(159,103367622207080622914215958),(163,6936818040514165268627),(164,309521584070648513799190446118),(165,9187491977930661314694),(168,122407908650548009623896081),(170,9298262511619103187123),(173,623996742093032377854448730280),(175,1040455771153162409),(176,128103306305670),(178,247614002861602096447494873094),(184,1058442130840731787),(185,299612925378793142669138927638),(186,1053944578930204810),(188,623997044361407791257462669479),(192,8412526040113757872262),(194,41875550224953372524872276474119815200),(195,73450729886136926427553966),(198,932356185419800747),(209,869297544769167533),(217,824254950485901447),(218,9187568552321285021865),(220,8929309626192165789865),(221,1135041812513841332),(222,138553499066542),(224,13872496541112807530521),(226,828762948898177171),(230,113648177709826069249294392),(231,1089973376486105234),(234,133053390438535),(237,9298249016208954138736),(242,76171514204269013838266580),(245,10551947455322086621198),(246,9150566931049000927325),(251,932341341543014539),(260,1094492919233421465),(265,7121289990348647784615),(267,8855247897882786537489),(268,8412526042313250930856),(270,3689583026114675408906),(271,1008905284121591904),(272,1121520015226929305),(273,2454458798891753094050231674617904),(279,6899906541816393212043),(288,1139516821147680944),(289,35063091988392191935791142),(292,9334917296341887910056),(293,343045836833073079192454034576456070660128),(295,1139516820879220896),(298,3121505),(300,8855446067812471546031),(308,5030636817228700979763500968902807),(309,15705358563),(311,71032029768737871476441222),(313,16242262243),(314,1085473625619234989),(316,23021416409799551524972931010295798170536035680377),(322,623994927855482471856783155260),(328,1026922981702860968),(329,8929206035155875651785),(330,6936818046012461760659),(331,8929264565456276480169),(332,118207566995527),(333,5111783787408652626005325860470984),(334,119310837670039),(335,1035941177416278150),(336,41875712504042078660502142461016342680),(337,623989486508621518314897342524),(338,1035947225669755014),(339,1121514518809747640),(342,8486371567602402451558),(345,968375087236792467),(347,1558304301049856011),(349,113813211955339),(353,1040432681274720431),(354,8670811988390934077609),(355,13892935819),(357,69823878640316744065187990),(362,7121285486749288890539),(367,131955220938849),(369,623997044361407791257462661287),(371,343045836833112708386833551039547374444696),(377,932341891634380945),(382,1121502422705299616),(384,981902380739747986),(385,1089990970819895442),(386,1089990970954113170),(388,123708749971630),(390,68917073739274661085593760),(391,9298280542513306992820),(392,3732416503301319529693231396438076),(393,1035945575462789254),(395,12618090910408166268998),(400,810742502202212376),(406,1053941280395296874),(409,1026919682631098536),(412,9187568539678377894089),(413,1558314196654506013),(415,927840490828922958),(416,139104396050625),(419,1139547611231748280),(420,132506721837201),(423,105563317608481),(424,3039519),(426,123314123386407214983479362),(427,343045836833112709596349761039575592935484),(434,7121280983699685777583),(435,8633913992245169733770),(436,106115557081256),(437,117660227665943),(438,9335079445721628868802),(439,8892141388229699272872),(443,1040432681274704047),(444,1089970077414260850),(449,68915892985502365178314899),(450,8412728725739107090582),(452,16616790161817110524716516138742267913),(453,1062978720112394410),(454,616566985831122729758635704488),(455,37783211944479808718872601),(456,2454431560583041301546289728946210),(457,37782916796574629366046745),(458,7121294495047585431709),(460,16175112368),(461,1117027414004408500),(462,41875732786451682312077987517155360936),(463,343045836833073079192454034578659120980024),(464,35063091988392191936053318),(469,1121530463808970936),(470,1040455771018895529),(472,1044962120432017583),(477,1013416031648415901),(478,114856254618867608335507516),(479,579413066993516285054074077322),(480,1121529912375124149),(481,8523269561548874842287),(482,1121528813870317752),(483,7505115550093248009750285254524978),(486,76473745663680668939780273),(488,626472924366146514227314466984),(489,1080992019110232232),(490,103916131229862),(491,9150666051479267508390),(493,1032479775976032704315389599826),(496,73146875104243433854066857),(498,101167352037399),(500,9187577558973266985127),(503,13651153631026661310546),(504,284755528844466903997535723546),(505,932341341542989959),(506,1135020364117450849),(507,8264983604474263158880),(508,5030636817228700831129318492332192),(510,1135039063399416012),(511,337596333789352310742991209687108064608312),(513,9298275991627162722397),(514,69521204589668203077222534),(527,13872496542212319518776),(528,131951059804239),(529,623997043402050974995499638963),(532,8855491110951476633678),(536,810742502202245148),(538,1080962878159519856),(542,284758551601733291994249576486),(545,7969858199698310848617),(548,1121529913448792245),(549,1121520015226888345),(562,8929075413172348158118),(565,871584749913088801011032358944),(568,1116994972370608217),(570,2028448957264014187361744988487686),(571,76171514204247570341306537),(572,1085473625350676640),(573,15089733908562725388294),(574,15089887040847405711394),(575,37783396492986990186438681),(576,3481969),(577,3547423),(578,8929075414271926919334),(579,3547417),(580,3547421),(581,3121439),(582,1562766664628617230),(584,1058448728514674830),(585,6789212565475876470904),(586,1085463729074946190),(587,981904030141407378),(588,869297544769200304),(589,7121289989798824870048),(590,106114483200145),(591,69520355917831526730317998),(592,8412584591307564245127),(593,1008926175781945437),(596,1080944184179867760),(597,702641815480746012),(598,9150598488137598763160),(599,1116972981198831736),(600,1053922586415644778),(601,15052993570294320398402),(602,129206508961931),(603,2842959),(605,3481935),(606,3383639),(608,3449175),(610,3514711),(612,3383643),(613,1558296054712582173),(616,3514715),(618,2535566147130843000299827396526094),(623,3514721),(624,73146985784707876111376553),(625,828762948898070675),(626,36573843430029008950460454),(627,3383655),(629,3481959),(630,5111783787408652625982233968566452),(632,3383659),(633,599232499111769452597506064552),(635,3481963),(638,1990830),(643,103915594293390),(645,9298010295746184970396),(646,869295344739156113),(647,3449203),(653,309519165923789311319203880985),(658,1117010367815549017),(660,3416445),(661,693282995252667918627511648273),(664,15680277460337686274096),(666,3383667),(667,981886983818158173),(669,7121280983699685802156),(672,36574286205938771480215602),(673,131956429406352),(675,1080987065535692879),(676,1035941173657477222),(682,684627416971264024),(687,106115020226720),(688,9150454359204419666040),(689,1117015867252736089),(691,3732416490909682300185993473220668),(693,41875712504042078808148147696525754428),(701,12765709907790410670109),(703,1135026963334570077),(704,309521584070648513799190675530),(712,95667310641286),(714,8301904123565697802319),(716,102264380407942),(718,105562915291270),(720,927821796849270862),(722,981864992377716826),(723,1008886590141939808),(724,1661896989761962044),(729,72542670448848202592682128),(731,106114684551229),(732,1135006073687965820),(736,16174784685),(753,309521584107542001946609549368),(795,932347939015483531),(796,963850593868234838),(798,1135013221050491004),(799,105565197271208),(801,1666430276203339874),(803,27808651554922487624187926),(821,7969961822627082592394),(825,13355924648408021327914),(862,3383583),(863,9150666047626010296409),(866,3449209),(868,118761685901447),(869,36573843403009611417452576),(870,13872496542763753201752),(873,36574286196931022469922886),(875,1914086473058533414),(877,127008023109834),(879,13892804747),(882,13892698183),(884,113813212414091),(885,309521583996834513706558095408),(886,1044962122311065775),(888,3088727),(889,2892123),(893,869298093920985248),(894,1139516820342284448),(896,963876435814391894),(898,7932924192900087103622),(901,1085473625686343855),(902,3416411),(904,31435871735624143372337174),(906,118211594076231),(907,1040432130981970062),(908,105565666336851),(909,15503745190),(911,132506721837229),(913,134702658117778),(914,16711983288),(915,842274297670213779),(920,873796744135131270),(922,113811198763143),(927,3416435),(928,8486470663288824971398),(929,7084391996402578055336),(934,14020088512500852293692),(936,123157785739377),(938,14020088508102268911676),(940,131954280882193),(941,1040449725315760270),(944,105562780868687),(945,131954281414735),(946,9150670557827942875336),(947,1035945574924935239),(948,8412728726839155589314),(950,36574286205935472274456632),(952,111063963533390),(953,13872496542762007986201),(954,111063560470606),(957,13356005721448725102666),(958,8929206035155875692742),(959,12765628834750780792861),(962,29319845736440270149648410),(964,131956429406382),(968,1080992019110232231),(970,8486331036855090659496),(971,16308920494),(972,95667176218703),(977,1121502422369616022),(978,968374537145409671),(979,614085967264501865862003212471),(980,1135041812513890484),(981,106115221553213),(982,1040450275608510671),(983,123706736386193),(984,1612380482799722594),(985,1715924790516842528),(986,1121530462130938039),(987,1040432681274695830),(988,1117005966950203505),(991,1094477526137757862),(992,8929061901822569136274),(993,136905573728345),(997,842273746773524627),(999,15101239470),(1000,8412584591307564245134),(1001,869297544769175725),(1005,1040455773166624934),(1006,1044962122311327951),(1009,73753441132041179422449815),(1010,132504104575136),(1011,113812742193227),(1012,1089990971155439762),(1015,34760233285634986286137366),(1016,12618090910408166268950),(1020,1139547609419415733),(1022,15369437304),(1023,128107534688406),(1024,127008760782983),(1026,5030636812392518036413970671386770),(1029,1049465171377447046),(1030,37783211944479808718897181),(1033,102264245985359),(1035,102262635233304),(1036,564559297937638673671957897362),(1037,13909408034862643019805),(1038,70729134154481968390389898),(1039,72844938756707061037490322),(1041,2072768),(1043,139104395583661),(1044,824256600088977543),(1046,833262149740863630),(1047,131956429242512),(1048,102264245985377),(1049,131953878761569),(1051,9150634525731381903510),(1052,113262180835345),(1054,9298172442926029996188),(1055,1139516820879220912),(1062,788223404620783751),(1066,96768768532615),(1069,13577348635934797389872),(1071,62569069330520607659778214),(1072,9187347846252058771629),(1073,1121502422369714342),(1074,1116994972370542679),(1076,1121523865061171383),(1079,869295345141883040),(1080,1103483076057931942),(1081,6752183951195412414550),(1083,1670892643272114214),(1084,1139516820946280621),(1085,96768768655499),(1086,8929061902373466046630),(1088,128104850071694),(1089,8597218683924583137414),(1090,8634058125027780444298),(1092,869298094457921712),(1097,869296445190422700),(1102,75264635363083714307678375),(1104,75264635363083714307678358),(1105,16242204843),(1107,58639691477378641496719494),(1109,8486335540454650929254),(1110,1116991675178483832),(1111,7121276479000144109688),(1112,12765628834200420999194),(1115,139104395591853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1319549,get4 s1319549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1319549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe4184845f1079 0x32402384ad05ce 0xcf4186828485cf 0x173c2ec836901c2) (w 0x98c11a80c90b86 0x216a070c047041e 0x117419683ed0b52 0x10d411a819d055a)) (q (w 0xa160c1823b034e 0x69c2b080a907f2 0x8ec380863d01c2 0xb9c10782630306) (w 0x2413140e1808e 0x32402380e1047e 0xfe422e827881c3 0x83c1068893115a))) (q (q (w 0x157c1328267047a 0xa82070c04701c2 0x1441b28263034e 0x9e602380e10b7a) (w 0xa3c144836308e9 0xc6c3a682ef05ee 0x145c25e85290632 0x107401986cd0a2a)) (q (w 0x17fc2cb85770b32 0x186430a86130c16 0x18425a42a18c0a 0xca4150860e855b) (w 0x26c05380ab06fa 0x6840d682570036 0xe541078263046a 0x1440d081a70192)))) (q (q (q (w 0x83c13180e10b7a 0x2dc40b804704f2 0x384064837104f2 0xd5c22d83fe8037) (w 0x185c11a86190c2a 0x157c070853b04a2 0x99c107820104ca 0x652064c0470036)) (q (w 0x32407181451146 0x16f400d8267041a 0x126a00dc04701c2 0x157c1b740c986d2) (w 0x1f9423c80c9035e 0x16f200dc0470036 0x11e00d845904b2 0x5cc38886e50c05))) (q (q (w 0xedc0fc8135031e 0x156c1b58865038e 0x181430981130c1e 0x69c12f86170193) (w 0x6c22c85bd0342 0x384083804681c3 0x51420b81f8808f 0x97c0d3804701c6)) (q (w 0x11e00d84590b7a 0x40421f881b0aed 0x18243078833076e 0x185c07686190c26) (w 0x1baa0b9c56301c3 0x121c30880bd00de 0xedc21f852108aa 0x156c1b5853d10ca))))) (q (q (q (q (w 0x181430c86130c1e 0x5cc084806f8c2e 0x11641308201041e 0x5ce00d804701da) (w 0x44c301813910bd 0x1824126825105ba 0x184c3008235030a 0x181c02981ea84f3)) (q (w 0x7ae35e84570a0e 0xba417284250965 0x11f40f585150d9a 0x165c2ff860b02ee) (w 0x7ec042841883d7 0x95c0f481c707aa 0x14f4101820503d6 0x4242bb836b00de))) (q (q (w 0x156c29282790206 0x185c30c86130c1e 0x1154135804701da 0x96c00d84590b7a) (w 0x61430b406f82e6 0x8d403780ff020e 0x6c22c845502e6 0x7641c4406f81da)) (q (w 0x7043b9831b01a2 0x130407580bb017a 0x13d424184870d8a 0x181c1f683df09f6) (w 0x165c2ad85250c22 0x1864309860b0bfe 0x2d403b86170c0a 0x105c0ff809b10aa)))) (q (q (q (w 0x8340bb80e306fe 0x58c0ba8201041e 0x65443d80530786 0x51422b81990e36) (w 0x1154076804700de 0x11e00d84590b7a 0x14f43aa81ad0b6d 0xdcc26c82eb0a52)) (q (w 0x184422b860706b2 0x8d41de406f88aa 0x67428b82650a52 0x2161db86eb087e) (w 0x99c0d381a10191 0x186430b80850402 0x115430885250c26 0x3dc03740858c1e))) (q (q (w 0x11c2de80850c12 0x14942ad86130c32 0x44a037c01b08b2 0x9940ca820d02fe) (w 0x1440a283c30abe 0x11642de860100de 0x184a037c0470036 0x94437d408588b2)) (q (w 0x99443d881c8193 0xba068c051028a 0x115c180849704fe 0x79c27188290832) (w 0x69c13181e9038e 0x44c1078267035a 0x83c13381a70342 0x11c068826b00de)))))) (q (q (q (q (q (w 0x6c22c85bd08aa 0x1b2c304401b8076 0x1ec40fc402f8c2e 0x13fc0df84e7008f) (w 0xe041f684010446 0x442037c3b7083a 0x10ec0a7803703ae 0xe8c1ee83df08d2)) (q (w 0x139c27885290d8a 0x100427f85010a06 0xedc1f68381083a 0x176c2e885d70ba6) (w 0x6742ea85cd0bb2 0x4463d5856a81ff 0x117407f80410012 0x9ec3d3414f88b2))) (q (q (w 0x3f4442817384da 0x62c11980d50196 0x7ec15981f9031e 0x1fc24940fd8f4a) (w 0x97408680fd0386 0x3f60ce81a7035a 0x8fc11582f30219 0x68c22f80fd04c2)) (q (w 0x8cc16f83f681fb 0x1fc3d281f90316 0x1ee43594175833a 0x6b412e810d02ea) (w 0x5d607e81a3034e 0xe4a0c2c5310a5d 0x15540e0c3ed0662 0x64c02c84ab0962)))) (q (q (q (w 0x10c20ebc139109a 0x70619683210382 0x7e40e4822703ad 0xfd411a81c10272) (w 0xe3a0e0c23f0476 0x76c2b485870d7e 0x8fc11a81c10d6a 0xfb409c83108383)) (q (w 0x1a2410f841d0702 0x1a3434586870d22 0x70611d82350382 0x100c3aa825508d5) (w 0x1a3c35d86b30d5a 0x8d411f810d0382 0x6c07e817504c2 0x3f6076814f0346))) (q (q (w 0xe042a780570cc5 0x120c27380eb0746 0xedc42d850909fe 0x152a0bac3ed0a92) (w 0xb5c0ba865f05c2 0xb8416b866682eb 0x20bac1750aa6 0x3ac1e3807d00aa)) (q (w 0x13a4241873f07b6 0x19142d686b109de 0x135202ac6a90d6a 0xa1c16d866100ae) (w 0x7441ae8055074e 0x153421a867d0702 0x76c35486a10b0e 0x1140ba86b10d6a))))) (q (q (q (q (w 0x8cc06680db0066 0x26c09a818f0316 0x1fc0fd82b303f2 0xb5c0614055833a) (w 0x63c0c58233008a 0x1e9415981f9095e 0x1a6c35985510056 0x69c12e845f00aa)) (q (w 0x3b40a781a30036 0x15607e81030212 0x32c0a486930019 0x4e4099832d06f2) (w 0x1e9415981f9026a 0x16e203ec2350452 0x10d203ec07d09c2 0x158203ec07d09c2))) (q (q (w 0x98411d807d09c2 0x53c0d1801b00aa 0x1584054828480ab 0x99c11d81a70c7a) (w 0x53c0d1805504c6 0x87c19886ea80ab 0x18f419684350642 0x6740d088ab115e)) (q (w 0x1f610682070402 0xd6408081230a89 0x87c1258097042e 0x7cc439407f81da) (w 0x25e31b8063032a 0x201403383fd0071 0x65422f814303e6 0xc54086808f012e)))) (q (q (q (w 0x4bc132820d040e 0x1df201cc167032e 0xa0414f834308be 0x16c0c483fd04fa) (w 0x65c01c805f00e2 0x804132807f02ce 0x2403e820d040e 0x8f411f839e80b7)) (q (w 0x65c02f866680cf 0x16e40b3803905ba 0x19c02d86910d6a 0x1f410682070402) (w 0x1bcc3bf405b8012 0x1a042c5866508d6 0x65c080805f03da 0x9940b3803908be))) (q (q (w 0x158435688ad01ee 0x16c34786bb0ada 0x81c106800900fa 0x11640a7801b00aa) (w 0x72c07f403988ba 0x83c04a81cb0222 0x90a02ac01b0072 0xac34983b70702)) (q (w 0xcb41bc84350152 0x1540d18139115a 0x7f409a81c3037e 0x83c04a81cb015a) (w 0xe622e801b0072 0x15643e815309e5 0x68402dc1a70225 0x1844037860e80bf))))))) (q (q (q (q (q (q (w 0x67430c86150c26 0x19e01c86170072 0x184c30885670c1d 0x1c541d2406f8c2a) (w 0x73c09a81f50116 0x1ba038c1dd10fa 0x98430c8617046a 0x16f2033c0670072)) (q (w 0x1be103803900be 0x216c0a680370439 0x12041d183dd07be 0x14740e984e709e2) (w 0x5dc0e685410a2a 0xedc1f683810bc6 0x18443078113083a 0x186430a86130c16))) (q (q (w 0x83410382010072 0xde01c861700ce 0x7f4058887b0e61 0x19e300813903f2) (w 0x156c15183310c11 0x1cc4030883880fb 0x7e40fe81930162 0x115c29b407f8c02)) (q (w 0xabc265408b88da 0x115c16986070a6e 0xe9414382e10c06 0x22c29384c909ce) (w 0x42429e807f026a 0x5fc128857700fa 0x98411a80670226 0xedc01b805f04ce)))) (q (q (q (w 0x16f430c861107da 0x180a033c01b0072 0x33c2bd834d0fce 0x1f630385770a6e) (w 0xa1c03e824d0775 0x13242738609074a 0x216c29e84ff05d6 0xedc0ce81ad031e)) (q (w 0xcea03ec13507da 0x106429382ed0992 0x9340f485770116 0x181c03e8261046a) (w 0x19c0e3845703f2 0x18441f6803704d6 0x19e01c85bd0c32 0x99c08281070ea1))) (q (q (w 0x16f4033820900be 0x183c01b80390036 0x17e01c86130072 0x11c4070406780de) (w 0x1f8c191406f8c12 0x115c303833b05da 0x1324362843b0836 0x216c19484ff0a06)) (q (w 0xfb41db82010dd6 0x10941b0846680fb 0x47c172815080ff 0x17fc3058237011f) (w 0x22c03e819f0b2e 0x40c29e857700fe 0xfb4100806f0212 0x81c0898177041e))))) (q (q (q (q (w 0x944045406f841a 0x6c0378265046a 0xfb4033803704d6 0x17c10682070226) (w 0x67c04740378072 0x18241be81090a7a 0x109421383290662 0x1b14200843b087e)) (q (w 0xdc297852d0902 0x165c089855b02ee 0x80401c860b0bfe 0x17c106820f040e) (w 0xe430883ed076e 0xe430780390c32 0xe430b80390c26 0x17e0d68830806f))) (q (q (w 0x11c427380710129 0x8d43a6880d0a4e 0xd7c2de805f04c2 0xedc30a841d0036) (w 0x19e0c6838a80bf 0xe1436480af04dd 0x180c03382b90ed2 0xfac300860d05c2)) (q (w 0x61423340678c26 0x183c309819d00ce 0x2e43664067883a 0x122436280dd039a) (w 0x8d43a685330a5a 0x14dc067806704c2 0x14f42de845b0c0e 0x182408381090ab6)))) (q (q (q (w 0xdc00d80ed00be 0x184c30a841d0aee 0x19a037c0390c1e 0x17c22d86090a6e) (w 0x156c0d680ef0a7a 0x95c0ee80950f2a 0x99c242818302a6 0x183c2bb806f04c6)) (q (w 0xdc00d86150c26 0x186401b84550072 0xa6419d405f8072 0x4d40f98607074a) (w 0x16f40b5819508b6 0x73428a84c909ce 0x15dc089841d076e 0xdc00d86150c1e))) (q (q (w 0xe410682070402 0xe4309805f04be 0x8d429b874c80cf 0x16f40d0826508b6) (w 0x10740e685170a52 0xdc10086150226 0xe402f820d040e 0x115401c861900ce)) (q (w 0x4a41f0405f806e 0x9440d0826080cf 0x40c080875080df 0x93402d805480e3) (w 0x1c4131826704a2 0x44a02ac03900be 0x16f202dc833093a 0x17c03881130192)))))) (q (q (q (q (q (w 0x15410682070072 0xdc22a80390c26 0xdc01c8616806f 0x4740ab8268806f) (w 0x171201cc7dd0fb6 0x9cc01c80410b2a 0xe600d803708ba 0x1752004c0090081)) (q (w 0xeb41e140398072 0x514071871b041a 0xdc22e82730072 0xa5a02ac5bd0073) (w 0xd44075405f841a 0x181c20e80cf0822 0x6fc30c86150aee 0x97c3db81f90136))) (q (q (w 0x116c38b819500a6 0x38c1bf827307ce 0x17c0768055028a 0x13f401cc0370072) (w 0x105c0d383d680ab 0x51438d81f90786 0x105c03a81fe80e3 0x83412f80e310f6)) (q (w 0xe402a814500e2 0xdf201cc0370036 0x57416583af063e 0x60c2d9812b0282) (w 0xda40db826304ce 0x9cc13382630082 0xe400d803708ba 0x13f42de80090b7a)))) (q (q (q (w 0x8ac0bf850a80ab 0x1441338265032a 0xdc01c8055028a 0x15608180408073) (w 0x8fc02a800904c5 0xf0a004c5bd0072 0x182202ac20d034e 0x1edc03a806105be)) (q (w 0x14412f81ad0206 0xf9c22e8717032a 0x154071803904e6 0xdc00d81450e36) (w 0x21ec03a40398012 0x1c40ff80d104be 0x1461c3841708b2 0x1c6c02a80e30072))) (q (q (w 0xdc00d8009028a 0x185a01cc5d90013 0x5141eb827308ba 0xe4004864f00aa) (w 0x1541eb8051006e 0x243278039028a 0x2601d801b006e 0x2200dc20d00cd)) (q (w 0xe62de803788a6 0x20bc08084510069 0x414417403581da 0x13ac0234035806a) (w 0x4fc3f784c3037e 0x18541c084510c0e 0x11e30983b70c22 0xe8c0488017021d))))) (q (q (q (q (w 0x14ac05d80bd0636 0x5dc24384bd09ce 0x10fc14885210a2a 0x11c1008207041a) (w 0x156c1b585250a7a 0x40c08381090aee 0x18441c083b7006a 0x184c30585970c1e)) (q (w 0x185c30686050c2a 0x113c07680370012 0x5e004844d0012 0x93c01b801b0225) (w 0x2401c80170dfa 0x44a00bc009089a 0xd637e824f10de 0x16c01784510945))) (q (q (w 0x182408988790402 0x20fc30b860f076e 0xdc00d800904b2 0xdc30980ed0072) (w 0xdc01a8009089a 0x104a017c0090072 0x6fc176813510ee 0x83c04a832303fa)) (q (w 0x156c1c083b7015a 0xcc430a860f0c22 0x5c227802f0652 0xdc30480370012) (w 0x22017c0370c2e 0xdc309802f089a 0x20e4149836c805f 0x11e300860d08a2)))) (q (q (q (w 0xe6c12983fb08e5 0x1ba406540518226 0x16e05880af063e 0xe0c382818f0575) (w 0x180c02d81d503fa 0x144103883f05c2 0x14f402383750ed2 0x6c084860d0c02)) (q (w 0xe400b802f0012 0xd4004844d006e 0x184c0048039006e 0x6c10c4017806e) (w 0x209c1cc883f089a 0xdc00b8039035e 0x6c07140178012 0xe4226845304e6))) (q (q (w 0xbe0048017089e 0x6bc41f88b70431 0xd040dc83970072 0x2400b802f089a) (w 0x5e0e482b28013 0x5ca017c1670665 0x21ea01ac27704e2 0x242df40378272)) (q (w 0x11e12382328073 0x1dc2028c0090bf9 0x1b4c157828705ba 0x16e20e85810702) (w 0x18d4318862d0662 0x11742ae862b0c5e 0x1c602884590012 0x18d4318805b0c59)))))))) (q (q (q (q (q (q (q (w 0x24317845d0c56 0xa1c17683a080b7 0xc8c1db841d0702 0x18c431680ad064a) (w 0x1174310862b0c6a 0x16c194832b0c5e 0x21ca02dc0710012 0x116402d4071815a)) (q (w 0xd643d980c480b7 0x16e02d805080eb 0x252026c0590099 0xcc4310855d017e) (w 0x114c02d407d8656 0x155202dc0090bfa 0x2dc112407180e2 0x1c40658121024a))) (q (q (w 0x187a01ac315006a 0x1fe31686231162 0x16e004805b0c65 0xc0c13f83070809) (w 0xcac06783f08117 0x23e31886210af2 0xdcc23d828906a9 0x1fc405280a3062e)) (q (w 0x18ac31886210656 0x131430d86270b36 0x144c1f7409189be 0x24417a83810c6a) (w 0x18c4310862d08a6 0x116401980090c56 0x246004862308ba 0x8ca04ac0ad0ab9)))) (q (q (q (w 0x135c11a85350c86 0x1d61ac837300ea 0x144414381350dad 0x2b4208832503fa) (w 0x1f42ae81bf017e 0x107403a83290662 0x18b422983810c6a 0x12203ac62b0c62)) (q (w 0x2403a404980b2 0x117401c816d0122 0x24311407588b2 0x136203ac0750123) (w 0xbd420e837307b6 0x1884316863500fa 0x18d40e483590c62 0x1d422980090b3a))) (q (q (w 0x8cc0c5815a812f 0xfc31f845303c2 0x72400b8139017e 0x25c01a80af0f96) (w 0xe403a83710012 0x24422c845d00b6 0x22e045874080eb 0xda03ac07500a1)) (q (w 0x4e40ca40378356 0x117c03a40918356 0x188a03ac0090bfa 0xac41c8408f811e) (w 0x74421c823905e2 0x10743a68785069a 0x18d4316863f0af2 0x166c31586310c46))))) (q (q (q (q (w 0x14a426b84c90c36 0xdcc26d86c509b2 0xdc40f80978afe 0x3c005804301aa) (w 0xe403a80cd0012 0x4ec31c40a380b6 0x34c04740a58b4a 0x25a047c0cd014a)) (q (w 0x7fc09c80bf007e 0x21c04080d3002e 0x24051808f006a 0xe403a80cd06e2) (w 0x21e1958620806b 0x2404380950645 0x21e01a83310652 0xdc40f802b00f9))) (q (q (w 0xc0c03882830086 0x21c1388089060a 0x2401a832b0662 0x118402d803900ea) (w 0x35c06c859c806b 0x1d400480350bfa 0xd6229805108ba 0x14201bc6df0115)) (q (w 0xd60288459006a 0x6c407980ed0099 0x10e1b8800901f2 0xd3c2ce80bf0e4d) (w 0xd401c804300a2 0xd9a01ac00900b6 0x117c22d87c1003a 0xe6002800308ae)))) (q (q (q (w 0x6640cd8159005d 0x10e13983b2805f 0x1d92002c0050041 0x8616482cd0db6) (w 0x13625482dd0b4d 0x1572028c4590bf9 0x182202dc57901de 0xad43bd407185ba)) (q (w 0x1f6214846680eb 0x21e26784f700e9 0x23e06a80d30b41 0xf3204ac2b108e9) (w 0x2bc08c409782b2 0x6ca051c1ff0f4a 0x71c24940a5803a 0x8ec38581468153))) (q (q (w 0x218c04e80b50022 0x6d4392802b03f6 0x111a008c2110142 0x10a04ec20b10e2) (w 0xb1413940a188ba 0xfc015815902be 0x2b60a287b703fe 0x1b205bc7ff07a5)) (q (w 0x21a4004406d8392 0xc615580308173 0x3a403f84b705a1 0x1fa061c2cf01ca) (w 0x12ec38682d101ce 0x30c18e84c3097e 0xf6403fc2b5059e 0x17f2061c3450516)))))) (q (q (q (q (q (w 0x1fc431140c588be 0x10fc28a84bd018a 0x27c100862f076e 0x252062c0bf0aba) (w 0x107c016802900f2 0x2f405d83e3056e 0x121c27b870d0a2a 0x131c26184bf097a)) (q (w 0x27c17a87f10fde 0x117c311402981ea 0x6c429f8029005b 0x3140cd819902c6) (w 0x18cc22c86310702 0x186c2cd86270416 0x18ac100862d0bbe 0x15742fe85bf0922))) (q (q (w 0x17f4314802f017e 0x82c01740298b7e 0x18a4014832f0c66 0x15742ef85bf0bfa) (w 0x31c05b4029817e 0x8cc229818303ca 0xc8c17f808905f6 0x18fc0e481450c52)) (q (w 0x45c00b820b0e86 0x4e42fe861d0286 0xe8203cc5df0b7e 0x10741c0862f076e) (w 0x62c31a862d0812 0x224119845302de 0xc8c41b828705da 0x78422c86310cd6)))) (q (q (q (w 0xca403c8633044a 0x7240a2862b0272 0x50c08b8017017e 0x17f42ef861d0b7e) (w 0x18bc1c086d2812b 0x1024316841d050e 0x18c40c5866b106e 0x78422c823308ba)) (q (w 0x18ac03c8633044a 0x25400b80bf028a 0x45c0e484530c6a 0x4e42fe861d0286) (w 0x1db205bc5bf0bbe 0xbb4316841d0702 0x1164046845d0c62 0x72410581e30c66))) (q (q (w 0x23610085fd0bbe 0x18bc2bc851b0c59 0x189411a824708ba 0xcdc22082330e3e) (w 0x23431f82250e86 0x4e42298635016e 0x15740e481450c56 0x50c08b8017017e)) (q (w 0x17f42ef861d0b7e 0x1c541d340b7812a 0x1174273862d0702 0x18c41ad837309ae) (w 0x1e419b84590c4a 0x5143158135007e 0x15e406b8623012a 0x5c05f80d300b6))))) (q (q (q (q (w 0x45c05b80890bfa 0x16fc2ef81430c3a 0xd24085837a807f 0x18a419a87690042) (w 0xedc31783230c3a 0x1d04193828709ca 0x5143158135106e 0x2fc10080d3012a)) (q (w 0x82c31980b70112 0x5c09c803f0c7e 0x18742df8143022e 0x1892010c5fd0bbe) (w 0x82c3198021006a 0x45c00b803f0c7e 0x5140a185fd0c3a 0x862ef85bf0272))) (q (q (w 0xd614383b10ecd 0x1d8a01fc1a90ec5 0x24401f405b834a 0xad4316816f058a) (w 0x177c2df85fd05a2 0x13041f2831c807f 0x18c417a803f0972 0x177c2df81390f7e)) (q (w 0x5741e1403f8bfa 0xd630e8767006a 0x14c248807f0c59 0xbd41a28035007e) (w 0x4e43df86310c42 0xd62fe85df0b7e 0x7dc2ce84650529 0x4e43df812907e6)))) (q (q (q (w 0xfe2fe85df0b7e 0x177c03180df0b39 0x1e62fe85bf02da 0xb6437680930625) (w 0x9cc03c8881110a 0x187c01f816d02de 0x4e43df8345006a 0xb42fe85df0b7e)) (q (w 0x6a43b040358bfa 0x1e602c8760807f 0x18bc0fb803f0c3d 0x177c2fe816d0122) (w 0x1e40c9403f8b7e 0x24430f862f007e 0x2c42ce816d03ee 0x4e401a801703fa))) (q (q (w 0xd62ef85bf0bfa 0x12407580570a7d 0x4f4269862f0906 0x16fc2fe816d0af6) (w 0x18d41228248807f 0xfe2fe8235007e 0xa340bd82f9026d 0xe9c33983dd0826)) (q (w 0x133427584f70a1e 0x18ac09a857b099e 0x35438b819b0af2 0xcc2ef861b007a) (w 0xad42df85fd02da 0x18bc024853e8067 0x33c01f813d01e2 0x141c31f822f0af2))))))) (q (q (q (q (q (q (w 0x66c0fa8233046a 0x16fc2fe816d0bbe 0x3c4246403f8136 0x1d6203cc0cf0af6) (w 0x7d40ca807f834a 0x8bc31f82470466 0x16429f80790af2 0x188c019803f00a6)) (q (w 0x177c229845f0c6a 0x16fc2fe816d006a 0x18fa019c09b0c62 0x17f411780d5008e) (w 0x14fc02b8078807f 0x13dc03a862f0092 0x18d4016857b099e 0x6fc01f85791046))) (q (q (w 0x5b401a85df0066 0xce04d85bf0bfa 0x7e402c805b0055 0x18ac0a283c30e2e) (w 0x187431480330702 0x17f40b680350bbe 0x18b2019c6310b7e 0x17f4019804788ba)) (q (w 0x126043857a8067 0xbb417a80270c41 0x18b409a8621087a 0x11740fe808b0c46) (w 0x18ac0fd81bf08be 0x177c31880330f6e 0x17f40058003059e 0x30a013c0510b7e)))) (q (q (q (w 0x1884316803385ea 0x1674315801708ba 0x16fc2fe8143028a 0x14631880270bbe) (w 0x17f400b80b10b39 0xcc1d9862a802f 0x94248862d04e6 0x18c42df85fd003a)) (q (w 0x14400b8621114e 0x177c2fe861d08b2 0x7ec2ef4027804e 0xcc3104057804e) (w 0x72c02881fc8067 0x177c2fe802700ae 0x187a013c5fd005a 0xb62df80270e6a))) (q (q (w 0x1d0c2ef818b0389 0x14601a85fd0b7e 0x7e4405819105b1 0xf0c013861f0812) (w 0x15e30e85df0b7e 0xc74209828f0001 0x117c31182f5056e 0x13e4260850f09a2)) (q (w 0x18bc1f683df09ea 0xf0c315838100ae 0x58c3a181d100a2 0x177c30d859b0c3a) (w 0x1dc31686210c62 0x17f422986350b3a 0x5e2000c5bf006a 0x52431983e903d2))))) (q (q (q (q (w 0x8d431a86310c5e 0x191a028c62b026a 0x33c1ae86330f86 0x12c0f4857908fe) (w 0x18fa025c5df0bfa 0x514028804b0b82 0x117c38c81f90c46 0x157431a8001052a)) (q (w 0x1cc404080a708a6 0x1874316802d0b3a 0x1164318809b006a 0x5c31085fd0b7e) (w 0x62fe845d0bbe 0x14416b80450465 0x1b7c00040178bfa 0x18ca016c0270c3e))) (q (q (w 0xe8c3a683b5088a 0x133c26484eb0a4e 0x7a416b82af069a 0x18fc0168233046a) (w 0x33c1ae8017034a 0x117c31886230702 0x15e4156862d08b2 0x18ac411803f0c6a)) (q (w 0x66c38b813503ea 0x40b6863700c2 0xd42ef85bf0bfa 0x88a000c0270c3e) (w 0xb8c1f68633083a 0x18bc229862d0c6a 0x6fc015849508ba 0x18a422c863103f6)))) (q (q (q (w 0x43db862b006a 0x66c31b819d0bbe 0x17f40b6861f00c2 0x45a00bc0270b7e) (w 0x7f40fd81430392 0x17f430e8001002e 0x18d2000c5df0b7e 0xcbc2298231011a)) (q (w 0x17f43a1820b0c66 0x4e400080bf0aba 0x177c2df81450c56 0x188c23f8578802f) (w 0x116422f806d0c62 0x17f421b822503c2 0x405f855d0bbe 0xe8c221840e804f))) (q (q (w 0x133419484eb0a1e 0xd7419d8647099e 0x117c3118719019e 0x18b422c86310702) (w 0x1b2016c5fd08ba 0xb42bc4035848e 0x18cc105863f006a 0x5c4118635004e)) (q (w 0x45c3158621013e 0x50c0a281390042 0x17f430e81ff026a 0x2fc2ae85df0b7e) (w 0xe42df40178002 0x1bc43b940218bbe 0x860108622804f 0x1c6431180c30c59)))))) (q (q (q (q (q (w 0xb62fe845f08ba 0x17f417a80c3008d 0xa403180210c3e 0x40f785bf0c56) (w 0x18c40e4861d0236 0x862fe85df0396 0xbc22e82731001 0x72430e811b0042)) (q (w 0x5c0e581c303de 0x17f42df85df0002 0x7bc01740218c52 0x177c00080170386) (w 0xa631485fd0b7e 0x1884014845f0009 0x72c0e4811b0042 0x177c2fe861d002e))) (q (q (w 0x188c0458032800b 0x18a4056862b08be 0x2c00185df0bfa 0x142df80610c3e) (w 0x11c3188001017e 0xb431040178bfa 0x21ec0a2862b0116 0x85431f845f00fe)) (q (w 0x14fc22c80170416 0x177c03080590c3e 0x1400580030002 0x1dd200bc5bf0bfa) (w 0x18c402283810092 0x141c31784590466 0x15e438b862b092a 0x7bc4118635007e)))) (q (q (q (w 0x5c41685df0336 0x17f4002816d0002 0xdc31040218b7e 0x8cc319863108fe) (w 0x340f0820b08b2 0x157431486230042 0x1c5c0058003017e 0x208c31a803f0af2)) (q (w 0x20b42ef819b03de 0x140b68001002e 0x17f422f85bf0bfa 0x18fa002c5fd008e) (w 0x11742fe400d8306 0x187c03c853e802f 0xfc03080590af2 0x18d4029809b0b7e))) (q (q (w 0x177c00281f11046 0x78400640218002 0x842ce80810466 0x66c0ca845f0c46) (w 0x16fc2fe80a5022a 0x177c00281f103e6 0x3600b862d0002 0x188c3b986f10fe1)) (q (w 0x117c318841d065e 0x82c31a84590c66 0x1574100874308a6 0x28c310809b017e) (w 0x187400081f103e6 0x16fc2fe816d0bbe 0x10740134017800a 0x1c6431886350632))))) (q (q (q (q (w 0x8042fe845908a6 0x157419780050136 0x8543198001017e 0x7cc0518621002e) (w 0x1874000800503e2 0x17f4006816d0bbe 0x86c22440018b7e 0xeac3d483c4800b)) (q (w 0x5e1098294801b 0x7ea010c2110011 0x1164010800905c6 0x860a284530002) (w 0x8601087a30011 0x9e10383e90011 0x84417e800704cd 0xa615483d2800f))) (q (q (w 0xb627684450252 0x1262017c16100e5 0xce43481f102ba 0x1eb405a82210081) (w 0x1a422981bb073a 0x68c11e827500ba 0x1ed4019806b0fa6 0x740e181c90396)) (q (w 0xe72019c1f10e4a 0x114c22e831f0086 0x1742d980c1016a 0x1ac3e981a304ea) (w 0x7d40e181c90396 0xcc0f88725003a 0x114c23b8498803b 0x760e5801d03e2)))) (q (q (q (w 0xaa421140338002 0x72c18783d304fe 0x69403540358386 0xde0e18091032a) (w 0x66a01cc1c90b21 0xcc0fa8039045a 0xfe0da838c8073 0x11640c82d50325)) (q (w 0xd2023c1f10931 0x11c22984770142 0x2ac0fa81cb0022 0x7c401c80250162) (w 0x5b401b40118002 0x3401f8000806f 0xdc0e181cb08a6 0x7d400881f10e4a))) (q (q (w 0x5b40fa819a801b 0xc0a019c0330022 0x1f3c02040378616 0x1743cc403982aa) (w 0x17540f887250482 0xfe2df85c5001a 0x10401c8337088d 0xfc2df800d03e2)) (q (w 0x7240088003016a 0x1143c440338066 0x70c0e4801d0896 0x34008800f03ea) (w 0x401981f10e4a 0x1fa401b84468067 0x1e2298006806f 0x1f6c3ad82c104e5))))))))) (q (q (q (q (q (q (w 0x2d422580408073 0x9840ae80350072 0xc0e5830f0452 0x740228033001a) (w 0x7d4008800f0e4a 0x114c0e481c303e2 0xf3c187400d8002 0xb2c1714011842a)) (q (w 0x1ac10a801103fa 0x4600681c30396 0x760b8806105bd 0xce0a9809710f9) (w 0xafc1b380230b31 0xaec1844039857a 0xac41dc8164807f 0xe9c00c82f505e2))) (q (q (w 0x3ac1a5834d0746 0x149c24184c909ce 0x15f41ae807d0a66 0x1954066808f0702) (w 0x8cc20d80ed0cc6 0xbf432f845908be 0x2422e823b004e 0x4e40d1865d067e)) (q (w 0x17143308667028a 0x114c09a803b0cb2 0x2cc16c40198002 0xce444140278182) (w 0x63c01380b90536 0x9e0048023028a 0x11602087af0259 0x11444e842f004d)))) (q (q (q (w 0x117c13182610012 0xec098823b08b2 0x116000845303e6 0x1042c8803d007d) (w 0x3ec0bc83c9028a 0x11422984590012 0x64000803b0102 0x26c01181f503e6)) (q (w 0x55c0a283688033 0x8ec00480fb02f2 0x114c00c84590466 0x7cc0fa80010076) (w 0x32a01ec22b0033 0x17142e18147058e 0xf4130818b02fa 0x401181f30032))) (q (q (w 0x443180088033 0x40068008807b 0xfc00c803c807f 0x182439a814a8033) (w 0x6b404e853d05d6 0xf442f80831032 0xec309860d0c02 0x84400c85bd0c06)) (q (w 0x9a01ec0010012 0x10ac216860d0072 0x2640c782fd085e 0xec108889d03d2) (w 0x9e2de80010012 0x2bc44182a50171 0x8c16b82d9004e 0x7a404c818f028a))))) (q (q (q (q (w 0x2401d8211113a 0x3aa011c5bd0002 0xfb406784670916 0x14c30886070a6e) (w 0x3b4283845508ae 0x98430c84ed0aee 0x68443c806f04ce 0x227420d80230226)) (q (w 0x84401e81450272 0xec309809b0012 0x400c85bd0c06 0x177422980128033) (w 0xaa00cc0190027 0x7f40fd81a30272 0x6401d80208047 0x4a010c0010026))) (q (q (w 0x6f2013c0010012 0xea407d402b88a6 0x49c2298065073a 0xe422980108073) (w 0x1e5c0e1802b0f5e 0x84400381fd03f6 0x842e285cf004e 0x400980190076)) (q (w 0x44c43c84ec8023 0x7ec0ef8139082a 0x84445087b703fa 0x4c00885bd0012) (w 0x46000803b0032 0x21f200cc46f07d1 0x11340334021889a 0xaa43c84027841a)))) (q (q (q (w 0x71c1e0800510c6 0x81c1ea8262800b 0x61c23b80348057 0xd61088099093e) (w 0xdc05a82a70535 0x62c22f82950296 0x2224002842d085e 0x50c0a281810476)) (q (w 0x340fc8139113a 0x1c9422581a30046 0x340fe40238422 0xde1088863001b) (w 0x2006c00d03f1 0xb8400840398076 0xf610583d08077 0x4a400482110065))) (q (q (w 0xf2c1a3805e8067 0x7e201fc0090422 0x10dc3fe849300f6 0xca022c0090422) (w 0x8440104033807e 0x112010c009107e 0x241088879004e 0x71c14e8042804f)) (q (w 0xb3c09487f9007a 0x8440fe88630022 0x1c2de40438012 0xac0f4889d0012) (w 0x8441338183008a 0x184a015c00905fa 0x1c015850d1026 0x204a003c0090022)))))) (q (q (q (q (q (w 0x184c00880070212 0xecc1f383668057 0x42429c4047814a 0xac0068145000e) (w 0x112003c0090422 0x2443080990476 0x1c01d85d48093 0x844015800d028a)) (q (w 0x8c01a40078012 0x8e003802b0012 0x8c11d845902f1 0x844015800d000e) (w 0x6401040078012 0x1c10880990482 0x21e427940198012 0xf34019803d008a))) (q (q (w 0x114c010c0090422 0x1a00cc0070032 0xae2de802388a6 0x514022844f0085) (w 0xcc015803590f2 0x1c00482110046 0xfc02240238032 0x26441f824104a6)) (q (w 0x84400380190046 0x9042de40078012 0x90401380090422 0x660048211107e) (w 0xcc00482110069 0x114c2de80190042 0x6400380408033 0x7c01280468043)))) (q (q (q (w 0x1edc01b871b0e62 0x2410881450586 0x1c8c016809c8047 0x1ff422a88550fa2) (w 0x840118019086e 0x218c0fe8083006e 0x960048211003e 0x77c04e80290889)) (q (w 0x6410884ed0036 0xdc43180210046 0xefc04c401b8012 0x1ff400f80250942) (w 0x1401b8211086e 0x2401080230036 0x218c0fe8083009a 0x1c00482110022))) (q (q (w 0x5e403880848037 0x63c04c804903d2 0xfa409c80110032 0x1c01182110036) (w 0x26200fc0090042 0x1402281a10a0e 0x8c00d81390012 0x1822002c01f0042)) (q (w 0x6b400a80170842 0x140bc81e904c2 0x8441f480110032 0x50c00480070046) (w 0x150a002c0210036 0x5600882cf000e 0x8409c81ad0091 0x540048211001a))))) (q (q (q (w 0x21a40188072801b 0x7a4022804f005e 0x16400183e90272 0x99c0828099000a) (w 0x540048211035a 0x64c0b482568007 0x99c080800307aa 0x8440d680590132)) (q (w 0x5400280190012 0x640038041001a 0x9cc00e85468007 0x2a404e829d0766) (w 0x1540d081ad1032 0x218c0fe802106ee 0x10dc3fe8011059e 0x3c00380090422))) (w 0x1600180050016 0xc00281450081 0x4c01c80070032 0x2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h95 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,(R (R Z2881 u55 55) u64 64),(R Z4052 u29 29)⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),Z3335,Z4131⟩,⟨Z817,Z2112,Z3827,Z817⟩,⟨(R u82 Z1109 82),Z2499,Z3952,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1439,Z2971,(R Z4068 u32 32)⟩,⟨Z521,Z1796,Z3524,Z4154⟩,⟨(R u82 Z901 82),(R (R Z2217 u111 111) u123 123),Z3864,(R u82 Z901 82)⟩,⟨Z1210,(R (R Z2615 u55 55) u59 59),Z3994,Z1210⟩⟩,⟨⟨(R u65 Z233 65),Z1530,Z3117,Z4092⟩,⟨Z598,Z1894,Z3719,Z598⟩,⟨Z952,Z2273,Z3905,Z952⟩,⟨(R (R Z1256 u27 27) u29 29),Z2664,(R Z4020 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z342,(R (R Z1654 u95 95) u128 128),(R u125 Z3175 125),Z4110⟩,⟨Z716,(R u40 Z2021 40),Z3763,Z716⟩,⟨(R u82 Z1012 82),Z2348,Z3928,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),(R (R Z2724 u55 55) u61 61),(R Z4036 u27 27),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1423,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4056 u29 29)⟩,⟨(R u65 Z450 65),Z1754,Z3458,Z4136⟩,⟨Z823,(R u98 Z2148 98),Z3832,Z823⟩,⟨Z1126,Z2537,Z3958,Z1126⟩⟩,⟨⟨Z146,(R u125 Z1480 125),Z2992,(R Z4072 u32 32)⟩,⟨Z542,(R u98 Z1839 98),Z3613,Z4158⟩,⟨(R u82 Z907 82),Z2223,Z3874,(R u82 Z907 82)⟩,⟨Z1214,Z2630,Z4006,Z1214⟩⟩,⟨⟨Z249,Z1535,(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨Z616,(R u98 Z1936 98),Z3733,Z616⟩,⟨Z966,(R (R Z2297 u47 47) u61 61),Z3912,Z966⟩,⟨Z1273,Z2681,(R Z4024 u23 23),Z1273⟩⟩,⟨⟨(R Z350 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z3199 u61 61) u64 64),Z4115⟩,⟨(R u31 (R u15 Z741 15) 31),(R u40 Z2030 40),Z3786,(R u31 (R u15 Z741 15) 31)⟩,⟨Z1052,Z2367,Z3936,Z1052⟩,⟨(R u82 Z1332 82),(R Z2749 u119 119),(R Z4040 u27 27),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1427,(R (R Z2934 u59 59) u61 61),(R Z4060 u29 29)⟩,⟨Z471,Z1768,Z3467,Z4140⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3839,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,(R u34 (R u18 Z2557 18) 34),(R Z3982 u23 23),Z1167⟩⟩,⟨⟨(R Z191 u66 66),(R u125 Z1493 125),Z3012,(R Z4076 u32 32)⟩,⟨Z558,Z1860,Z3639,Z4162⟩,⟨(R u82 Z914 82),Z2242,Z3878,(R u82 Z914 82)⟩,⟨Z1218,(R (R Z2645 u119 119) u123 123),Z4011,Z1218⟩⟩,⟨⟨(R Z295 u66 66),Z1540,(R u127 (R u125 Z3153 125) 127),Z4102⟩,⟨(R u15 Z633 15),(R (R Z1984 u47 47) u55 55),Z3739,(R u15 Z633 15)⟩,⟨Z995,(R u125 Z2310 125),Z3916,Z995⟩,⟨Z1288,Z2692,(R Z4028 u23 23),Z1288⟩⟩,⟨⟨Z381,(R u98 (R u65 Z1694 65) 98),Z3221,Z4122⟩,⟨(R u15 Z779 15),Z2070,Z3801,(R u15 Z779 15)⟩,⟨Z1065,Z2435,Z3942,Z1065⟩,⟨Z1370,Z2768,(R Z4044 u27 27),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1432,(R Z2962 u123 123),(R Z4064 u29 29)⟩,⟨(R Z510 u66 66),Z1789,Z3496,Z4148⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2193 u47 47) u59 59),Z3860,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z3986 u29 29),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1520,(R (R Z3092 u59 59) u64 64),Z4082⟩,⟨Z581,Z1881,Z3683,Z4166⟩,⟨Z948,Z2257,(R Z3900 u23 23),Z948⟩,⟨Z1226,Z2653,Z4016,Z1226⟩⟩,⟨⟨Z329,Z1643,(R u127 (R u125 Z3163 125) 127),Z4106⟩,⟨Z664,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3759,Z664⟩,⟨(R u82 Z1007 82),Z2332,(R Z3923 u27 27),(R u82 Z1007 82)⟩,⟨(R u18 Z1308 18),Z2700,(R Z4032 u23 23),(R u18 Z1308 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1731 98),Z3325,Z4127⟩,⟨(R u15 Z786 15),Z2083,Z3808,(R u15 Z786 15)⟩,⟨(R u18 Z1081 18),(R (R Z2484 u111 111) u128 128),(R Z3946 u32 32),(R u18 Z1081 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2795,(R Z4048 u27 27),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1410,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4053 u29 29)⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),Z3339,Z4132⟩,⟨Z819,Z2115,Z3828,Z819⟩,⟨(R u82 Z1113 82),Z2511,Z3954,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1444,Z2972,(R Z4069 u32 32)⟩,⟨(R u15 Z525 15),(R u40 (R u34 Z1811 34) 40),Z3553,Z4155⟩,⟨(R u82 Z902 82),(R (R Z2219 u111 111) u123 123),Z3866,(R u82 Z902 82)⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),Z3996,Z1211⟩⟩,⟨⟨(R u65 Z237 65),Z1532,(R (R Z3118 u123 123) u128 128),Z4094⟩,⟨Z610,Z1899,Z3721,Z610⟩,⟨Z960,Z2275,Z3906,Z960⟩,⟨Z1262,Z2665,(R Z4021 u23 23),Z1262⟩⟩,⟨⟨Z345,(R (R Z1655 u95 95) u128 128),Z3177,Z4111⟩,⟨Z722,(R u40 Z2025 40),Z3765,Z722⟩,⟨Z1023,Z2349,Z3929,Z1023⟩,⟨(R u82 Z1328 82),(R (R Z2726 u55 55) u61 61),(R Z4037 u27 27),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1424,(R (R Z2911 u104 104) u128 128),(R Z4057 u29 29)⟩,⟨(R u65 Z452 65),Z1763,Z3460,Z4137⟩,⟨(R Z824 u79 79),(R u98 Z2151 98),Z3833,(R Z824 u79 79)⟩,⟨Z1156,Z2538,Z3959,Z1156⟩⟩,⟨⟨Z158,(R u125 Z1482 125),Z2995,(R Z4073 u32 32)⟩,⟨Z546,(R u98 Z1840 98),Z3620,Z4159⟩,⟨(R u82 Z909 82),Z2229,Z3875,(R u82 Z909 82)⟩,⟨Z1215,(R (R Z2641 u119 119) u123 123),Z4008,Z1215⟩⟩,⟨⟨Z261,Z1536,(R Z3123 u128 128),Z4098⟩,⟨Z617,(R u98 Z1937 98),Z3735,Z617⟩,⟨Z967,(R (R Z2299 u47 47) u61 61),Z3913,Z967⟩,⟨Z1274,Z2682,(R Z4025 u23 23),Z1274⟩⟩,⟨⟨(R Z351 u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z3200 u61 61) u64 64),Z4117⟩,⟨(R (R u15 Z746 15) u47 47),(R u40 Z2031 40),Z3789,(R (R u15 Z746 15) u47 47)⟩,⟨Z1053,Z2368,Z3937,Z1053⟩,⟨(R u82 Z1334 82),Z2753,(R Z4041 u27 27),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,(R (R Z2938 u59 59) u61 61),(R Z4061 u29 29)⟩,⟨Z472,Z1777,Z3488,Z4142⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2161 98),Z3840,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3983 u27 27),(R Z1176 u95 95)⟩⟩,⟨⟨Z194,(R Z1494 u95 95),Z3015,(R Z4077 u32 32)⟩,⟨(R Z559 u79 79),Z1862,Z3641,Z4163⟩,⟨(R u82 (R Z916 u66 66) 82),Z2250,Z3879,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1222,(R (R Z2646 u119 119) u123 123),Z4012,Z1222⟩⟩,⟨⟨Z300,Z1541,(R u127 (R u125 Z3154 125) 127),Z4103⟩,⟨Z650,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3741,Z650⟩,⟨(R u82 Z997 82),Z2329,Z3917,(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),Z2696,(R Z4029 u23 23),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z402 u104 104),(R u98 (R u65 Z1695 65) 98),(R Z3229 u128 128),Z4123⟩,⟨(R u15 Z781 15),Z2074,Z3803,(R u15 Z781 15)⟩,⟨Z1072,(R (R Z2458 u47 47) u64 64),(R Z3943 u23 23),Z1072⟩,⟨Z1375,Z2781,(R Z4045 u27 27),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1433,Z2965,(R Z4065 u32 32)⟩,⟨Z512,Z1790,Z3500,Z4150⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2195 u47 47) u59 59),Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),(R Z3987 u32 32),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1527,(R (R Z3093 u59 59) u64 64),Z4084⟩,⟨Z588,Z1882,Z3684,Z4167⟩,⟨Z949,Z2261,(R Z3901 u27 27),Z949⟩,⟨Z1228,Z2654,(R (R Z4017 u23 23) u27 27),Z1228⟩⟩,⟨⟨Z332,Z1644,(R u127 (R u125 Z3164 125) 127),Z4107⟩,⟨(R Z666 u79 79),(R (R Z2010 u111 111) u119 119),Z3760,(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),Z2333,(R Z3924 u29 29),(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),Z2706,(R Z4033 u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1732 98),Z3327,Z4128⟩,⟨Z790,Z2094,Z3809,Z790⟩,⟨(R u18 Z1083 18),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3948,(R u18 Z1083 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2799,(R Z4049 u27 27),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1414,(R (R Z2907 u119 119) u128 128),(R Z4054 u29 29)⟩,⟨(R u65 Z447 65),(R u98 (R Z1745 u66 66) 98),Z3341,Z4134⟩,⟨Z820,Z2116,Z3829,Z820⟩,⟨(R u82 Z1115 82),Z2512,Z3955,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1446,Z2977,(R Z4070 u32 32)⟩,⟨(R u15 Z530 15),(R u98 Z1827 98),Z3559,Z4156⟩,⟨(R u82 Z903 82),(R (R Z2221 u111 111) u123 123),Z3868,(R u82 Z903 82)⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),Z3998,Z1212⟩⟩,⟨⟨(R u65 Z238 65),Z1533,(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨Z612,Z1903,Z3722,Z612⟩,⟨Z961,Z2276,Z3908,Z961⟩,⟨Z1264,Z2678,(R Z4022 u23 23),Z1264⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1656 u95 95) u128 128),Z3195,Z4112⟩,⟨(R u31 (R u15 Z736 15) 31),(R u40 Z2027 40),Z3774,(R u31 (R u15 Z736 15) 31)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2356,Z3931,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u82 Z1329 82),(R u125 Z2734 125),(R Z4038 u27 27),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1425,Z2912,(R Z4058 u29 29)⟩,⟨Z455,Z1765,Z3462,Z4138⟩,⟨(R Z825 u79 79),(R u98 Z2154 98),Z3835,(R Z825 u79 79)⟩,⟨Z1158,Z2539,Z3960,Z1158⟩⟩,⟨⟨Z159,(R u125 Z1491 125),Z3004,(R Z4074 u32 32)⟩,⟨Z548,(R u98 Z1841 98),Z3632,Z4160⟩,⟨(R u82 Z910 82),Z2230,Z3876,(R u82 Z910 82)⟩,⟨Z1216,(R (R Z2642 u119 119) u123 123),Z4009,Z1216⟩⟩,⟨⟨Z275,Z1538,(R u127 (R u125 Z3151 125) 127),Z4099⟩,⟨Z618,(R u98 Z1948 98),Z3737,Z618⟩,⟨(R u18 Z971 18),(R (R Z2300 u47 47) u61 61),Z3914,(R u18 Z971 18)⟩,⟨Z1285,Z2690,(R Z4026 u23 23),Z1285⟩⟩,⟨⟨(R u40 Z357 40),(R u98 (R u65 Z1689 65) 98),(R (R Z3201 u61 61) u64 64),Z4120⟩,⟨Z777,Z2064,Z3791,Z777⟩,⟨Z1063,Z2369,Z3938,Z1063⟩,⟨Z1337,Z2755,(R Z4042 u27 27),Z1337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1429,(R u125 Z2945 125),(R Z4062 u29 29)⟩,⟨Z504,Z1779,Z3489,Z4144⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,Z3858,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z3984 u27 27),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1500,Z3016,(R Z4078 u32 32)⟩,⟨(R Z560 u79 79),Z1866,Z3644,Z4164⟩,⟨Z917,Z2254,Z3881,Z917⟩,⟨Z1223,Z2647,Z4013,Z1223⟩⟩,⟨⟨(R u15 Z305 15),Z1542,(R u127 (R u125 Z3161 125) 127),Z4104⟩,⟨Z652,(R (R Z2006 u104 104) u111 111),Z3756,Z652⟩,⟨(R u82 Z998 82),Z2330,Z3921,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),Z2697,(R Z4030 u23 23),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z403 u104 104),(R u34 (R Z1729 u2 2) 34),Z3317,Z4124⟩,⟨(R u15 Z782 15),Z2076,Z3805,(R u15 Z782 15)⟩,⟨Z1074,Z2474,(R Z3944 u27 27),Z1074⟩,⟨Z1381,Z2783,(R Z4046 u27 27),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1437,Z2966,(R Z4066 u32 32)⟩,⟨(R u15 Z517 15),Z1794,Z3510,Z4152⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2196 u47 47) u59 59),Z3862,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2594,(R Z3988 u32 32),Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1528,(R (R Z3094 u59 59) u64 64),Z4086⟩,⟨Z590,Z1892,Z3716,Z590⟩,⟨Z950,Z2267,(R Z3902 u29 29),Z950⟩,⟨Z1231,Z2655,(R (R Z4018 u23 23) u29 29),Z1231⟩⟩,⟨⟨Z333,Z1646,(R u127 (R u125 Z3165 125) 127),Z4108⟩,⟨Z694,(R u40 Z2019 40),Z3761,Z694⟩,⟨(R u82 Z1009 82),Z2339,(R Z3925 u32 32),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R (R Z2721 u55 55) u61 61),(R (R Z4034 u27 27) u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1735 98),Z3328,Z4129⟩,⟨Z792,Z2100,Z3823,Z792⟩,⟨(R u82 Z1103 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3949,(R u82 Z1103 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2800,(R (R Z4050 u29 29) u32 32),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1421,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4055 u29 29)⟩,⟨(R u65 Z449 65),Z1746,Z3439,Z4135⟩,⟨Z822,(R u98 Z2145 98),Z3830,Z822⟩,⟨(R u82 Z1120 82),Z2525,Z3957,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1478,Z2978,(R Z4071 u32 32)⟩,⟨Z541,(R u98 Z1828 98),Z3560,Z4157⟩,⟨(R u82 Z906 82),(R (R Z2222 u111 111) u123 123),Z3873,(R u82 Z906 82)⟩,⟨Z1213,(R (R Z2620 u55 55) u59 59),Z4000,Z1213⟩⟩,⟨⟨(R u65 Z239 65),Z1534,(R (R Z3120 u123 123) u128 128),Z4096⟩,⟨Z614,Z1905,Z3724,Z614⟩,⟨Z962,Z2281,Z3909,Z962⟩,⟨Z1265,Z2680,(R Z4023 u23 23),Z1265⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1657 u95 95) u128 128),(R (R Z3198 u61 61) u64 64),Z4113⟩,⟨(R u31 (R u15 Z738 15) 31),(R u40 Z2028 40),Z3784,(R u31 (R u15 Z738 15) 31)⟩,⟨Z1051,Z2357,Z3933,Z1051⟩,⟨(R u82 Z1331 82),(R u125 Z2744 125),(R Z4039 u27 27),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1426,(R (R Z2933 u59 59) u61 61),(R Z4059 u29 29)⟩,⟨Z460,Z1766,Z3463,Z4139⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3837,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1161,(R u34 (R u18 Z2551 18) 34),(R Z3981 u23 23),Z1161⟩⟩,⟨⟨(R Z190 u66 66),(R u125 Z1492 125),Z3007,(R Z4075 u32 32)⟩,⟨Z554,Z1852,Z3633,Z4161⟩,⟨(R u82 Z912 82),Z2233,Z3877,(R u82 Z912 82)⟩,⟨Z1217,(R Z2644 u123 123),Z4010,Z1217⟩⟩,⟨⟨Z276,Z1539,(R u127 (R u125 Z3152 125) 127),Z4100⟩,⟨(R u15 Z622 15),Z1958,Z3738,(R u15 Z622 15)⟩,⟨(R u18 Z972 18),(R (R Z2302 u47 47) u61 61),Z3915,(R u18 Z972 18)⟩,⟨Z1286,Z2691,(R Z4027 u23 23),Z1286⟩⟩,⟨⟨(R u40 Z372 40),(R u98 (R u65 Z1692 65) 98),(R u125 Z3210 125),Z4121⟩,⟨(R u15 Z778 15),Z2067,Z3792,(R u15 Z778 15)⟩,⟨Z1064,Z2380,Z3939,Z1064⟩,⟨Z1369,Z2767,(R Z4043 u27 27),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1430,(R u125 Z2956 125),(R Z4063 u29 29)⟩,⟨(R Z507 u66 66),Z1780,Z3495,Z4146⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2191 u47 47) u59 59),Z3859,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3985 u29 29),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1519,Z3071,Z4080⟩,⟨Z565,Z1872,Z3682,Z4165⟩,⟨(R (R Z938 u23 23) u27 27),Z2255,Z3899,(R (R Z938 u23 23) u27 27)⟩,⟨Z1225,Z2652,Z4014,Z1225⟩⟩,⟨⟨(R u15 Z309 15),Z1551,(R u127 (R u125 Z3162 125) 127),Z4105⟩,⟨Z663,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3758,Z663⟩,⟨(R u82 Z1000 82),Z2331,(R Z3922 u23 23),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z2699,(R Z4031 u23 23),(R u18 Z1299 18)⟩⟩,⟨⟨Z406,(R u98 Z1730 98),Z3323,Z4126⟩,⟨(R u15 Z784 15),Z2080,Z3806,(R u15 Z784 15)⟩,⟨Z1076,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3945 u29 29),Z1076⟩,⟨(R Z1388 u95 95),Z2794,(R Z4047 u27 27),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1438,Z2968,(R Z4067 u32 32)⟩,⟨(R u15 Z519 15),Z1795,Z3517,Z4153⟩,⟨(R u18 (R Z900 u2 2) 18),Z2205,Z3863,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1201,Z2597,Z3992,Z1201⟩⟩,⟨⟨(R u65 Z232 65),Z1529,(R (R Z3096 u59 59) u64 64),Z4090⟩,⟨Z597,Z1893,Z3718,Z597⟩,⟨Z951,Z2268,(R Z3903 u32 32),Z951⟩,⟨Z1235,Z2656,(R (R Z4019 u23 23) u32 32),Z1235⟩⟩,⟨⟨Z336,Z1649,(R u127 (R u125 Z3166 125) 127),Z4109⟩,⟨Z695,(R u40 Z2020 40),Z3762,Z695⟩,⟨(R u82 Z1011 82),Z2345,Z3927,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),(R (R Z4035 u27 27) u32 32),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1736 98),Z3333,Z4130⟩,⟨Z815,Z2106,Z3826,Z815⟩,⟨(R u82 Z1107 82),Z2488,Z3951,(R u82 Z1107 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2804,(R Z4051 u29 29),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
