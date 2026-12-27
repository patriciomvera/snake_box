import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574599 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (lf 106113677910169) (lf 113812943986823) (lf 132506990739632)) (node (node (lf 43432789811215) (lf 13825441870) (lf 43432789811215) (lf 43432789811215)) (lf 15637749927) (lf 12470512450370236071954) (lf 3440927)) (node (lf 47832447000599) (lf 106114751766673) (lf 136904298930329) (lf 3539303)) (node (lf 102815008776331) (lf 106115288719529) (lf 1941733) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 13087752250) (lf 4764852231) (lf 4764852231)) (lf 8264866511433774596240) (lf 7047028745) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 15033401440) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 14295916693) (lf 3227955)) (node (lf 118208171532435) (lf 133603213631667) (lf 122060556288154) (lf 3187075)) (node (lf 10805813389) (lf 9150449853405299277976) (lf 1071984270166999238) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 1876137) (lf 630797) (lf 1024115)) (node (node (lf 79724190736521) (lf 16241279082) (lf 79724190736521) (lf 79724190736521)) (lf 97318524510375) (lf 122609976631447) (lf 3547567)) (node (lf 84122774184073) (lf 1515701) (lf 123709890863261) (lf 13087408144)) (node (lf 720663361889681550) (lf 105565599989932) (lf 132506789159081) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (lf 100617059360903) (lf 1071978770998018190) (lf 3293443)) (node (lf 10403111059) (lf 62126769446959) (lf 66526963769429) (lf 3490135)) (node (lf 1269787) (lf 101167352037526) (lf 123709890961569) (lf 102264782405656)) (node (lf 53330676293663) (lf 1728707) (lf 16175194343) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 118211393151111) (lf 134706483716275)) (node (node (lf 25840603750407) (lf 126458199326806) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 14430134419) (lf 3178789)) (node (lf 47830836371463) (lf 132504104607913) (lf 9150562459341049888920) (lf 3285391)) (node (lf 12550627467) (lf 136901614297257) (lf 1612345848116297798) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 417827) (lf 15638143177) (lf 2039929)) (node (node (lf 96217938911367) (lf 16241279077) (lf 96217938911367) (lf 96217938911367)) (lf 15906218155) (lf 16443482325) (lf 3359031)) (node (lf 118209782210711) (lf 8929043885775664726162) (lf 68725987057749) (lf 3416479)) (node (lf 14832345237) (lf 12550824107) (lf 1071983720075411622) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 133053792796736) (lf 900812294115631238) (lf 900812294115631238)) (lf 1026919682631073954) (lf 15906611405) (lf 942139)) (node (node (lf 720655664502898824) (lf 136355548954736) (lf 720655664502898824) (lf 720655664502898824)) (lf 96218744414351) (lf 999917878962176150) (lf 3293509)) (node (lf 119307817394327) (lf 2007221) (lf 15101321423) (lf 9664503824)) (node (lf 999887088878010510) (lf 175926222979120) (lf 8855486620552901755048) (lf 12886237248))) (node (node (node (lf 7453250302387237781643) (lf 16644595832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6715398561535624495238) (lf 6510207049) (lf 3482023)) (node (lf 14161240211) (lf 62126769446953) (lf 119311441764505) (lf 3318163)) (node (lf 10404224881745549475850) (lf 31339772813337) (lf 123709958062240) (lf 117657945423896)) (node (lf 35736342732817) (lf 1646787) (lf 16040911023) (lf 1015843)))) (node (node (node (node (lf 1597579) (lf 15369420854) (lf 1597579) (lf 1597579)) (lf 106113677893777) (lf 7896134315035445444742) (lf 134156727763122)) (node (node (lf 87420906365067) (lf 136353804124246) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 5973385299) (lf 3326245)) (node (lf 118207768879251) (lf 8855301943827497320616) (lf 14832787659) (lf 3309941)) (node (lf 10478164982626875818004) (lf 136901614280857) (lf 131407277777123) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 1466531) (lf 1663051) (lf 136905641238745)) (node (node (lf 6420178585566483398790) (lf 1015909) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1417357) (lf 1540279456911474758) (lf 3326265)) (node (lf 7896026205551489900690) (lf 3557187605) (lf 68725987057693) (lf 86871082516496)) (node (lf 1288047087694594062) (lf 102816283967642) (lf 108807751488355205353373736) (lf 15369224222))) (node (node (node (lf 1006739467) (lf 13826023502) (lf 1006739467) (lf 1006739467)) (lf 56628540203047) (lf 5302181903) (lf 1958111)) (node (node (lf 792721505079361672) (lf 16644014200) (lf 792721505079361672) (lf 792721505079361672)) (lf 1071953480082866342) (lf 1777753) (lf 3457359)) (node (lf 101715094446217) (lf 1396146674501730326) (lf 1826975) (lf 131951059927056)) (node (lf 18144022470673) (lf 12953526449) (lf 68727060930667) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 123159127523406) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 7583948817) (lf 3244303)) (node (lf 86321931657363) (lf 97318524526737) (lf 136903762043081) (lf 3490145)) (node (lf 10671595675) (lf 31339772715033) (lf 1035953273856082082) (lf 10201415704)) (node (lf 53328528744465) (lf 1745097) (lf 7584194609) (lf 13087653934)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 5973286983) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 15033253984) (lf 96216999387271) (lf 96216999387271)) (lf 102816082649227) (lf 7852433429) (lf 3457327)) (node (lf 100615582834823) (lf 102816619602099) (lf 14966939803) (lf 3424633)) (node (lf 86322065875085) (lf 136901614182553) (lf 131407143526599) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 927853687049044106) (lf 136905574121656)) (node (node (lf 7600842271574581174406) (lf 133056342933606) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360113478899417126) (lf 122610110882003) (lf 3440961)) (node (lf 1253401) (lf 12416622771) (lf 15101304989) (lf 100065222246416)) (node (lf 122606352326811) (lf 12550840477) (lf 136904835915977) (lf 133051511095326))) (node (node (node (lf 10403029131) (lf 1876163) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 1071978770998051014) (lf 3195139)) (node (lf 5570256915) (lf 1450033) (lf 66526963769431) (lf 3342675)) (node (lf 7969822190145161576596) (lf 101717107859607) (lf 1843297) (lf 85772107743256)) (node (lf 35736342749209) (lf 680003) (lf 110016382146554406048989228) (lf 15436374118))) (node (node (node (lf 1171471) (lf 13825294414) (lf 1171471) (lf 1171471)) (lf 7046897705) (lf 6510157841) (lf 3326235)) (node (lf 1237015) (lf 132503030849705) (lf 123709622493337) (lf 3342691)) (node (lf 10537361547) (lf 94300641436780481642561560) (lf 893029) (lf 10201563160)) (node (lf 88521357631633) (lf 56630687948871) (lf 1085498367919587504) (lf 11677810734))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105565330604086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954585) (lf 127008023060679) (lf 1990771)) (node (node (lf 43433863553039) (lf 123159664394326) (lf 43433863553039) (lf 43433863553039)) (lf 12416589993) (lf 133605092925651) (lf 3473695)) (node (lf 30238650327059) (lf 132504104607917) (lf 136903761928345) (lf 3211625)) (node (lf 10671579275) (lf 106115288719513) (lf 2007269) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624773776) (lf 14564270279) (lf 136905641074869)) (node (node (lf 96217938911371) (lf 868453) (lf 96217938911371) (lf 96217938911371)) (lf 7315267629) (lf 14832836821) (lf 3277107)) (node (lf 118209782145171) (lf 133602945163411) (lf 120960373571738) (lf 3219847)) (node (lf 14832378013) (lf 1531963) (lf 1071984270166999206) (lf 100066161770526))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 1482925) (lf 14832738507) (lf 1024107)) (node (node (lf 97316511015049) (lf 16643981418) (lf 97316511015049) (lf 97316511015049)) (lf 97318524510351) (lf 118211661586583) (lf 3178821)) (node (lf 101715094462613) (lf 12416622741) (lf 1008927826794610844) (lf 113259361976336)) (node (lf 8191075032088930599054) (lf 102266662387868) (lf 136904835670185) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 127005875364007) (lf 8781650092016033906830) (lf 3326211)) (node (lf 12013723795) (lf 62125695688721) (lf 66526963769369) (lf 3539287)) (node (lf 17044376608787) (lf 100617260679318) (lf 123709958095064) (lf 105563317338136)) (node (lf 18143888220177) (lf 1859779) (lf 16175194319) (lf 16241680498)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 88521223381137) (lf 127007486173319) (lf 134706483585203)) (node (node (lf 43432789794823) (lf 14362165334) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 133605092909203) (lf 3195173)) (node (lf 47832447049751) (lf 132503030800529) (lf 9150593986187708924056) (lf 3457393)) (node (lf 6862900449933387776138) (lf 136901614297241) (lf 1612345848116297766) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 811043) (lf 14564270217) (lf 1693419988130267224)) (node (node (lf 113810124955783) (lf 16242221170) (lf 113810124955783) (lf 113810124955783)) (lf 1450157) (lf 14832803989) (lf 3424567)) (node (lf 118209782145159) (lf 8929061900174174208146) (lf 53332555767837) (lf 3383707)) (node (lf 8117288054694580748428) (lf 12550824091) (lf 1908841) (lf 113260301500446))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 15906480269) (lf 876603)) (node (node (lf 792713258540826760) (lf 16107143280) (lf 792713258540826760) (lf 792713258540826760)) (lf 131403384971431) (lf 972895731106496662) (lf 3342661)) (node (lf 101715094462601) (lf 1499191) (lf 15101321375) (lf 15369109520)) (node (lf 999886538786652302) (lf 175926222979104) (lf 9150634525732254580904) (lf 1597603))) (node (node (node (lf 86321394720907) (lf 1015875) (lf 86321394720907) (lf 86321394720907)) (lf 8486285992611741450374) (lf 7583948873) (lf 3514795)) (node (lf 14161436819) (lf 62126769446929) (lf 123709622509769) (lf 3375457)) (node (lf 87421711769747) (lf 35737953558569) (lf 123709823844512) (lf 123155503644696)) (node (lf 53328528777233) (lf 1679555) (lf 16040714415) (lf 1335420)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 8486430125394151096454) (lf 133605831098546)) (node (node (lf 96216999387275) (lf 14362312790) (lf 96216999387275) (lf 96216999387275)) (lf 90068884532266470469812234) (lf 6241820755) (lf 3309863)) (node (lf 87421443301511) (lf 8855234388183685070992) (lf 14832787611) (lf 3342709)) (node (lf 10478164982626875817996) (lf 106115288604825) (lf 128108608643271) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 1859747) (lf 13893214411) (lf 136905641238713)) (node (node (lf 7600770206283894702214) (lf 1876092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1941677) (lf 1540279456911474710) (lf 3350935)) (node (lf 7896026202252887867526) (lf 7852171315) (lf 12839492372788570325020) (lf 9663963152)) (node (lf 1288047087694561294) (lf 12953542837) (lf 136905372803303) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 14362001475) (lf 1812062219) (lf 1812062219)) (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 1949918)) (node (lf 1812111379) (lf 1071953480082866318) (lf 53332287348821) (lf 3244369)) (node (lf 119307280490633) (lf 1396146124410372118) (lf 14967038159) (lf 133050571571216)) (node (lf 35736342749213) (lf 12953526433) (lf 62129722712109) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 3825541159) (lf 7584096333) (lf 3490073)) (node (lf 99516339658901) (lf 132503030849709) (lf 119311441666201) (lf 3514795)) (node (lf 102814874558611) (lf 66524279136281) (lf 1089996469384528034) (lf 131951596797976)) (node (lf 53330676293657) (lf 1745101) (lf 7584161841) (lf 117659421818926)))) (node (node (node (node (lf 1006706695) (lf 12214829110) (lf 1006706695) (lf 1006706695)) (lf 123708011454617) (lf 7047028807) (lf 112434528969722038816768052)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 837765199746654370) (lf 14564368595) (lf 3506479)) (node (lf 118207768879239) (lf 133602945179827) (lf 14161633435) (lf 3449251)) (node (lf 10537361557) (lf 7084382990303170461848) (lf 131407143526567) (lf 133051376877596))) (node (node (node (lf 110510650499207) (lf 113262583201856) (lf 110510650499207) (lf 110510650499207)) (lf 1482915) (lf 1679437) (lf 136905573990584)) (node (node (lf 7600842271574514024582) (lf 136354877866086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899417102) (lf 119311441748119) (lf 3473729)) (node (lf 84628054144109948558278664) (lf 1482931) (lf 14832803997) (lf 102264245534736)) (node (lf 88521357582479) (lf 12550774941) (lf 136904835915945) (lf 136350046027806))) (node (node (node (lf 11476770955) (lf 15436636262) (lf 11476770955) (lf 11476770955)) (lf 100616656707719) (lf 999912930287337614) (lf 3227907)) (node (lf 5570453523) (lf 35737416622125) (lf 53332287348761) (lf 3359063)) (node (lf 7969822186296669536392) (lf 100617327796375) (lf 6510321753) (lf 86871619387416)) (node (lf 53328528793625) (lf 811075) (lf 132507057627309) (lf 868387))) (node (node (node (lf 17043571204107) (lf 131955220676686) (lf 17043571204107) (lf 17043571204107)) (lf 11879653543) (lf 7584096273) (lf 3391773)) (node (lf 17044108140563) (lf 106114751783057) (lf 136903762026649) (lf 3359079)) (node (lf 12550643867) (lf 106115288719541) (lf 958565) (lf 86871887822876)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 1085498367919587504) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (lf 106113677910161) (lf 127007083520135) (lf 7852679251)) (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 11879653513) (lf 16309199059) (lf 3490079)) (node (lf 47830836371475) (lf 132503030833297) (lf 9150593986187843240136) (lf 3309929)) (node (lf 12550660251) (lf 136902151184567) (lf 1892455) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 117660227125306) (lf 10134560903) (lf 10134560903)) (lf 319523) (lf 15638012103) (lf 1103514964915290292)) (node (node (lf 113810124955787) (lf 1876074) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 16443449557) (lf 3309875)) (node (lf 100615985488007) (lf 133603213598867) (lf 122059885199514) (lf 3375485)) (node (lf 10537312397) (lf 3959840795) (lf 1044962122311188646) (lf 102265185058846))) (node (node (node (lf 110512261177481) (lf 12885770304) (lf 110512261177481) (lf 110512261177481)) (lf 1876141) (lf 15906480331) (lf 1024059)) (node (node (lf 97316510998665) (lf 1015914) (lf 97316510998665) (lf 97316510998665)) (lf 131403519221931) (lf 999917878962176198) (lf 3227973)) (node (lf 119307280507029) (lf 16443187381) (lf 1843423) (lf 117657408552976)) (node (lf 999887088878043286) (lf 105565197271196) (lf 9150666052579048063176) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 16241942642) (lf 13624369291) (lf 13624369291)) (lf 127005338427527) (lf 6510207053) (lf 3350935)) (node (lf 14161207443) (lf 35737416605713) (lf 123709622509781) (lf 3244381)) (node (lf 17044376608779) (lf 1515577) (lf 1013431976714764448) (lf 13087473688)) (node (lf 35736342732825) (lf 696393) (lf 16175194287) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 127008023044231) (lf 134156727894226)) (node (node (lf 43433863667727) (lf 131955757547606) (lf 43433863667727) (lf 43433863667727)) (lf 15637749897) (lf 16309182611) (lf 3260709)) (node (lf 87421443301523) (lf 132504104607889) (lf 14967087315) (lf 3482023)) (node (lf 1286173) (lf 106115288703129) (lf 1612345848116068390) (lf 113260167282716))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 1368227) (lf 15638012041) (lf 1693419988130136120)) (node (node (lf 113811198697607) (lf 16643981413) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 16443416725) (lf 3506487)) (node (lf 6715326495144419672198) (lf 1482805) (lf 68725987057741) (lf 83572547584016)) (node (lf 1302559) (lf 12550758555) (lf 66528037642343) (lf 117658348077086))) (node (node (node (lf 900812294652559497) (lf 12885917760) (lf 900812294652559497) (lf 900812294652559497)) (lf 30239724216359) (lf 1062970472097464460) (lf 8389566557)) (node (node (lf 792721505079378060) (lf 136355683172466) (lf 792721505079378060) (lf 792721505079378060)) (lf 131403384971407) (lf 999917878962077846) (lf 3162439)) (node (lf 119307280507017) (lf 1396146674501828646) (lf 1827031) (lf 126453501706256)) (node (lf 1318945) (lf 175926222913568) (lf 9150666052578913616040) (lf 13825064995))) (node (node (node (lf 95117487743115) (lf 1597564) (lf 95117487743115) (lf 95117487743115)) (lf 8486322021408760414342) (lf 7584096335) (lf 3547567)) (node (lf 29139004497941) (lf 91882494582086001678942224) (lf 136904298930391) (lf 3408225)) (node (lf 87421711769739) (lf 35737953558553) (lf 1859683) (lf 15369175064)) (node (lf 53330676293661) (lf 1745091) (lf 1080995317645164718) (lf 100067235512366)))) (node (node (node (node (lf 1597587) (lf 12214681654) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 8486466154191170060422) (lf 2007157)) (node (node (lf 113809185431691) (lf 15369764960) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 7852499029) (lf 3162411)) (node (lf 100615985504407) (lf 1466419) (lf 14967005387) (lf 3252619)) (node (lf 10805813403) (lf 136902151184553) (lf 128108608643239) (lf 15369207836))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10773348927599370633250) (lf 13758980235) (lf 136905641107641)) (node (node (lf 7600842263877932630150) (lf 15435907174) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 1540279456911376406) (lf 3375425)) (node (lf 7896026205551489900678) (lf 3825639445) (lf 15101305045) (lf 10939924496)) (node (lf 1288046537603203086) (lf 12953542829) (lf 132506789404873) (lf 10604068894))) (node (node (node (lf 2885902347) (lf 14362894422) (lf 2885902347) (lf 2885902347)) (lf 100617059377319) (lf 131405532717255) (lf 3162371)) (node (lf 3422724115) (lf 1071953480082833550) (lf 48934106603545) (lf 3162451)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 14967038111) (lf 136349106503696)) (node (lf 53328528793629) (lf 106115221553312) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 918828891648401546) (lf 15369617486) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046766631) (lf 6510190609) (lf 3522841)) (node (lf 117108525703317) (lf 106114751783081) (lf 136903762043033) (lf 3539297)) (node (lf 10537361555) (lf 66524816023605) (lf 827491) (lf 133051108442136)) (node (lf 53330676293649) (lf 1026937276964864194) (lf 1657386792527921200) (lf 123156980039726)))) (node (node (node (node (lf 4764803079) (lf 105565599039546) (lf 4764803079) (lf 4764803079)) (lf 123708011454609) (lf 860233) (lf 112434676543674628493180980)) (node (node (lf 96217938927759) (lf 133055940280416) (lf 96217938927759) (lf 96217938927759)) (lf 783720904639398026) (lf 14832804051) (lf 3522863)) (node (lf 118209782161559) (lf 133603213615283) (lf 122060556353738) (lf 3506553)) (node (lf 121506572230805) (lf 9150449853405433594024) (lf 127008828350631) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 117660629778496) (lf 92919001325703) (lf 92919001325703)) (lf 1417385) (lf 761933) (lf 136904768684216)) (node (node (lf 1187857) (lf 15436054630) (lf 1187857) (lf 1187857)) (lf 1360113478899384334) (lf 122610110881943) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 12148170901) (lf 14832738461) (lf 105562780467216)) (node (lf 122606352326807) (lf 12953493661) (lf 136905372803273) (lf 10604216350))) (node (node (node (lf 10403045515) (lf 868419) (lf 10403045515) (lf 10403045515)) (lf 127005875314855) (lf 1071970524325265550) (lf 3260675)) (node (lf 10403094675) (lf 35737416622121) (lf 48934106505241) (lf 3424599)) (node (lf 7969822190145161576584) (lf 101167352135846) (lf 1585320401323098144) (lf 10939990040)) (node (lf 35736342749201) (lf 1630403) (lf 131957302001836) (lf 1335402))) (node (node (node (lf 17043571204103) (lf 133054732320846) (lf 17043571204103) (lf 17043571204103)) (lf 12416524455) (lf 12396716463577138528272) (lf 3359007)) (node (lf 30238650343447) (lf 132504104607919) (lf 136904298930377) (lf 3424615)) (node (lf 102815008776339) (lf 101717107974297) (lf 1876195) (lf 10469269532)) (node (lf 123705863954589) (lf 118211393167559) (lf 132507124990128) (lf 136351119769646))))) (node (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 127008023109831) (lf 7852679219)) (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 15637815465) (lf 16309215443) (lf 3522847)) (node (lf 30238650327047) (lf 106114751733905) (lf 8265118743802991411352) (lf 3309933)) (node (lf 12550627475) (lf 101717107875993) (lf 57731273252903) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 352291) (lf 13490512009) (lf 1117027413064843444)) (node (node (lf 113811198697611) (lf 16108003440) (lf 113811198697611) (lf 113811198697611)) (lf 1417387) (lf 14564368533) (lf 3326259)) (node (lf 118208171532423) (lf 6863008549520194945170) (lf 1810525) (lf 3391869)) (node (lf 121506572181645) (lf 3959775259) (lf 1071984270166769830) (lf 105563719991326))) (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 1876149) (lf 13758980237) (lf 942187)) (node (node (lf 6493974569610265067656) (lf 133057014022256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524477583) (lf 8191327264458147414166) (lf 3260741)) (node (lf 101715631349911) (lf 1482901) (lf 15101321431) (lf 123154966773776)) (node (lf 999887088878043278) (lf 1581121) (lf 9150666052579048063144) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 127005875298439) (lf 7583948877) (lf 3449251)) (node (lf 12013756563) (lf 62126769446957) (lf 136903762043093) (lf 3293533)) (node (lf 32437673631771) (lf 35737953558581) (lf 123709958095008) (lf 113259898847256)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 16040911055) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 12214640694) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 8486466157489772093634) (lf 134156727894194)) (node (node (lf 81605370723237347941498886) (lf 133055269191766) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8560118009301034123400) (lf 8929188018558074372242) (lf 3309861)) (node (lf 100615582834835) (lf 7084346957107568115856) (lf 14967087259) (lf 3277173)) (node (lf 51129237069845) (lf 136902151184565) (lf 1612345298024710182) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 12483117114) (lf 11208417415) (lf 11208417415)) (lf 1400995) (lf 1044953874296258696) (lf 1693419987324829752)) (node (node (lf 113811198828687) (lf 16644874360) (lf 113811198828687) (lf 113811198828687)) (lf 15906250925) (lf 1761367) (lf 3522871)) (node (lf 7895918115861830975622) (lf 3825639475) (lf 53332555702301) (lf 85771570872336)) (node (lf 1288047087694594070) (lf 102816351084699) (lf 108807456308923179341512744) (lf 123155906297886))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 30239724199943) (lf 1695823) (lf 1711436585663037532)) (node (node (lf 792721505079378056) (lf 16241361010) (lf 792721505079378056) (lf 792721505079378056)) (lf 792729753094504590) (lf 999917328870719638) (lf 3211591)) (node (lf 119309428007063) (lf 1396146674501828630) (lf 1827023) (lf 9664544784)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 1941613) (lf 13825761358))) (node (node (node (lf 112710479093899) (lf 117661569302606) (lf 112710479093899) (lf 112710479093899)) (lf 8486322024707295297670) (lf 6510206993) (lf 3383707)) (node (lf 46731190542357) (lf 106114751783085) (lf 123709622509721) (lf 3440993)) (node (lf 102815008792731) (lf 66524816023607) (lf 106994141370980030466244642) (lf 126454038577176)) (node (lf 35736342700049) (lf 1679561) (lf 62129722695729) (lf 105564793733166)))) (node (node (node (node (lf 873787397950750854) (lf 131953610063926) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677861009) (lf 598087) (lf 68727597867123)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 6241820693) (lf 3359023)) (node (lf 118208171548823) (lf 92487031319405306755432466) (lf 14967005339) (lf 3375481)) (node (lf 121506840682651) (lf 136902151184537) (lf 131407277777095) (lf 10469851164))) (node (node (node (lf 84122371432583) (lf 12483264570) (lf 84122371432583) (lf 84122371432583)) (lf 1384611) (lf 13893197963) (lf 136905574121688)) (node (node (lf 7600842271574581174410) (lf 131956831289446) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189316623) (lf 1540278906820018198) (lf 3408193)) (node (lf 7896026205551422750854) (lf 7852204085) (lf 15101305037) (lf 95667175669776)) (node (lf 88521357615255) (lf 12953542813) (lf 132506789404841) (lf 131951999451166))) (node (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (lf 96218610196615) (lf 131405532684431) (lf 3187075)) (node (lf 3422773267) (lf 1071952929991475342) (lf 53332287348809) (lf 3277139)) (node (lf 7969714099905612644488) (lf 101717107957911) (lf 14966972575) (lf 9664692240)) (node (lf 18144022437905) (lf 581699) (lf 68727060930605) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 7584096329) (lf 3244315)) (node (lf 954862087519248530) (lf 97318524493969) (lf 136904298930389) (lf 3309923)) (node (lf 102814874558603) (lf 66524816023577) (lf 860261) (lf 136349643374616)) (node (lf 88521357631641) (lf 1630279) (lf 132507124990184) (lf 15369355310)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 7084274890716363292816) (lf 598025) (lf 136905641320661)) (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 837764100167843978) (lf 16443416787) (lf 3211569)) (node (lf 100615985488019) (lf 102816619585683) (lf 122060556353690) (lf 3539321)) (node (lf 14832345243) (lf 9150418326558640242840) (lf 131407143297191) (lf 10469998620))) (node (node (node (lf 110511187370119) (lf 123158187999296) (lf 110511187370119) (lf 110511187370119)) (lf 1482921) (lf 893005) (lf 1121530463204868280)) (node (node (lf 3288473615) (lf 16107044970) (lf 3288473615) (lf 3288473615)) (lf 1360112928808026126) (lf 119311441649815) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 16443154611) (lf 123709890928797) (lf 9664225296)) (node (lf 87421577519247) (lf 12953428125) (lf 136905372803241) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 1597546) (lf 11476787339) (lf 11476787339)) (lf 127004935774343) (lf 1071978770998050958) (lf 3285391)) (node (lf 12013707411) (lf 35737416622097) (lf 66526426882073) (lf 3473751)) (node (lf 7969822190145161560200) (lf 101167352135830) (lf 123710025179297) (lf 100065759117336)) (node (lf 53328528793617) (lf 1663171) (lf 130307430383788) (lf 16107462768))) (node (node (node (lf 25840603766799) (lf 136353267253326) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 1728595) (lf 3408159)) (node (lf 47830836387863) (lf 132503030849681) (lf 123709622395033) (lf 3457383)) (node (lf 10671579283) (lf 136901614297269) (lf 1908965) (lf 10940022812)) (node (lf 88521357598865) (lf 127007486189767) (lf 132507124957360) (lf 11677958190))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd2469c4870989 0x1fba46ac74705c6 0x1cf246bc2e305d6 0x1cde46b873705c2) (w 0x1bea46bc07f0575 0x1cac33e46fb8e56 0x6bc46cc6b50cfb 0x237602f845e91b7)) (q (w 0x1dca46fc72b0d69 0x2386464889b09c6 0x1af235fc66d0d7d 0x238e34283cf0cd6) (w 0x1ae4472c71b0e31 0x23a627983f491cf 0x1bba475c72b0d2d 0x1baa38cc7190e36))) (q (q (w 0x1cac38b48ed8cfa 0x1edc23d873091df 0x1b24374868e91e3 0x1ae2479c3e7046a) (w 0x19a437f48f58e36 0x1a5e46f86968dff 0x1162477c8ef0d51 0x11341fa48f7880e)) (q (w 0x1c76335871c91f3 0x1a1a47dc05d08bd 0xc841af46878cda 0x464130836091fb) (w 0x240617083ce91ff 0x240e34c870d0d05 0x24160f081dd0e8d 0x241e1188325002d)))) (q (q (q (w 0xd32484c1290395 0xd14313490b86de 0x76c07e81b2921b 0xce619c8326921f) (w 0x159a488c21b0ac9 0x23640d949138a8a 0xedc41b4915879a 0xe341244917909a)) (q (w 0x246e280815e9233 0x72248ec4ff0ad1 0x1f4c00b491f822e 0x248e051892190aa) (w 0x1af4378c6f30de1 0x1b4638686d0924b 0x22bc1cb85010c7d 0xf5231fc57f0b06))) (q (q (w 0x140c0af470d8612 0x199e33386aa924f 0x1f1c0ba8179002d 0x5a494c17b1042) (w 0x5a495c7eb10da 0x5a3e4c8390f92 0x5a3eac7d510ae 0x24623e3c8210f8e)) (q (w 0x13a447448218726 0x1a66334869889d3 0x1fba35dc6bb057a 0x62a3f7c83b0bd6) (w 0x1472474c011002a 0x1aa248cc3df07c2 0x1c74316492d8e56 0x239e473862c8e3b))))) (q (q (q (q (w 0xd44497c92d0d69 0x24ce33586ac9263 0x1a0436ec71b0db9 0x1b6a49bc4b5126b) (w 0x24e638b872b8e56 0xd4a49dc6670d01 0x5a49ec6851266 0x1a723e1c8070f86)) (q (w 0x1c74370466d8cda 0x202c1b788908d3b 0x98c1b1471d907a 0x202c26c8818927f) (w 0x1ca43934941901a 0x19ae33586848e4f 0x922342c4f50c75 0x237c36d49438502))) (q (q (w 0x20fc1b7889e8db7 0x2940e348df901a 0x20824a3c181128b 0x20861da88b30fd6) (w 0x1fac3ff82ef0491 0x197c35149499166 0x1ffa32fc68d062e 0x922346c94905ea)) (q (w 0xf9a3e9c8870fa6 0x1fac12449498d86 0x199434847eb9166 0x28c0e34665846a) (w 0x252e08681c48d23 0x151c329494d82fa 0x160c3108942929f 0x250e116863b0c7a)))) (q (q (q (w 0x15f44a8c5830c1d 0x249649283cc92a7 0x13224aac1850395 0x8c41b149578912) (w 0x28c0e54959845a 0x133a4aec18112b7 0x72a4afc3dd07c2 0xf324b0c0af0aae)) (q (w 0x152432946bb8d76 0x25960bf81c492c7 0x259e45e85b31195 0x246a4b4c40708c1) (w 0x1b44341491b872e 0x22342d988888da3 0xd24143824892d7 0x25b6155863b0c7a))) (q (q (w 0x25b4116823106b9 0xf5431485010c7e 0x3da31fc3830436 0x25b61a384ab0352) (w 0x118422c80610161 0x25be1ee84148163 0x14724b8c9370365 0xc843d24973886e)) (q (w 0x1ef432086450f72 0xf741f185a892eb 0x238e47181b292ef 0x1efe3df87f1002d) (w 0x1fc64af8959002d 0x374255819d01ed 0x21443e78016833b 0x1f3e19e80f68957)))))) (q (q (q (q (q (w 0x18324acc53d0355 0xb4a4bcc57d0b06 0x25f6053897b8532 0x25fe15e89030365) (w 0xb52135c22d04d5 0x18e24c0c25505ea 0xd7a4c1c57f0b06 0x1c2a4c2c10f063e)) (q (w 0x13643fe46698cd2 0x102c230470b8fe6 0x1ff62d585fe8fe7 0x90c1cf49878c5e) (w 0x17c0634989847a 0x7dc0e2498b80b6 0xe724c7c117131b 0x131a4c8c23d0486))) (q (q (w 0xf0a263c3dd07c2 0x16042ef49938682 0x265e0188460932b 0x1a244ccc7210ca9) (w 0x3da4cdc2350006 0xdbc422499d894e 0x1a5c1e6499f9186 0x195400149a18576)) (q (w 0x1aa41a746558cae 0x5fc3ea46578cde 0xd44477862e8cdf 0x23be24e85428d53) (w 0x268e1b6836f0eed 0x18b24d2c1850a3d 0x9442c749a786e6 0x26ae05581c89353)))) (q (q (q (w 0xf3a4d6c47b0e85 0x11ec43d49af86de 0x26ce23d87b69363 0x26d641c836f10d1) (w 0x26b643889ad10f5 0xd3a4dbc0e50389 0x26ee1e589b9925e 0xb4a4dec1870a3d)) (q (w 0xb4a4dfc2a70556 0x127c24749c184f6 0x1aac47a83ca9387 0xf7c1f085248d57) (w 0x1b5639086d491eb 0x1d424e2c2090389 0xb843fdc7fb05be 0x1cdc3fd49c7856a))) (q (q (w 0x272614883b08ff7 0x13324e5c3731095 0x273e27589cd87fa 0x1bf24e8c4870a49) (w 0x17ac22f46fd8e36 0x23de2f388f68e37 0xfd24e9c53707e9 0x11c439e49d58946)) (q (w 0x10cc1fa49d7908e 0x276e0bf81ca93b3 0x17dc2fe82870b95 0x139427583f493bb) (w 0x277e2f1865289cb 0x159a4f0c409099d 0x13f41fa49e383fa 0x279e29a89d293cb))))) (q (q (q (q (w 0xec24f4c4df0c59 0xa0c1cd49eb862a 0x18ec14585c88737 0xa1c31e49ed8c6e) (w 0x27c62f1845893df 0x27ce2f580af08c5 0x27d61af827d04d5 0x1d763b2875d002d)) (q (w 0xc4c4fbc34107a9 0x1b0a4fcc23f0486 0x1b0e1f380031332 0x15c24ccc33b064d) (w 0xd2431349fb8bd2 0x8de11b801693fb 0xd8a4ffc091038d 0x14242b44a018642))) (q (q (w 0xec2284c3ef07e6 0xaac1ea4a038642 0x24410381c6940b 0x28261a483c4940f) (w 0xfd22b8c57d0ae1 0x1042505c241008a 0x24942ae4a0d8846 0x283e24384c8924b)) (q (w 0x147c508c4a90c19 0x80c4a64a13890a 0x136c2ae4a158a96 0x18dc145863a942f) (w 0xd3c49783ce8517 0x1fb403f8738925f 0x181c32f82348fdb 0x24d425946078666)))) (q (q (q (w 0x110c28f465f835e 0x3fc0d74a198a4a 0x287619086129437 0x10e250fc21d0acd) (w 0x288628f851d00ca 0x288e1a7893b0365 0x177a473c8e70795 0x16cc2ff44498892)) (q (w 0x159a512c6510bbf 0x13e41fa4a278ca2 0xb643fe44f989fe 0x1ff61bb83cf0c5e) (w 0x112227bc4f713c9 0x27962ff85f7055e 0x28a639681d10eb1 0x28ae2a98407099d))) (q (q (w 0x17ac4e0c9c105ad 0x23ee03288fa945b 0x71a517c3210c1d 0x24cc3704a3182e2) (w 0x28ce25a8933869e 0xd3a51ac315069d 0x28e60d78a379276 0x28ee25989350365)) (q (w 0xf5249bc937035d 0x1ac0644a3d860e 0x1176328845c947f 0x290612d838706c1) (w 0xec2365c6cb07cd 0x2940e548fb91f6 0x291604a845e9487 0x15a2370c6f30dc1))))))) (q (q (q (q (q (q (w 0x1afc1e54a478432 0x71a525c6f51493 0x1aba526c1cb0292 0xc426446af8d82) (w 0xb422c4a4f898a 0xe40654a5188be 0x29560e6856694a7 0x131252bc4d10ac5)) (q (w 0x1052209ca4f0826 0x158a20ac45914a2 0xbc1354a5189da 0x296e1ae835f14b3) (w 0xd741af823f14b1 0x297608581ae94b3 0x1bbe37786dd0965 0xd7a52fc38106b9))) (q (q (w 0x9f431e4a6181ca 0x183a531c5bb0b46 0xf9a532c6210636 0xcc20846c58d8a) (w 0x18da533c5a10b46 0xdc0644a698b66 0x29b614085c894d7 0x189a364c6c907cd)) (q (w 0x29be3068613067e 0x16c2538c2090ad1 0x9d62c4858f04ea 0x14922c4c4a30a39) (w 0x42c1a745b18312 0x29d6525855c94e7 0x131253bc5450ac5 0x16cc2fb4a79880e)))) (q (q (q (w 0x29f61b683ce94f7 0x29fe1af802f06b9 0x1f3a540c3850c75 0x8cc2b847cf81be) (w 0xcae118832a8ae3 0x9ba134c22d04d1 0x160c312426f845a 0x15ce11985728c4b)) (q (w 0x1042207c3dd081d 0x8c4194441187ba 0xa6e117829a8653 0xa7214fc22f053d) (w 0xf84247429d845e 0x9b6116826c891f 0x2432193c231064d 0x160c313490d8b06))) (q (q (w 0x10e61ef84388c4f 0x17122e3c57f0b8d 0x15fc2e445c58afe 0x17362bf85cc8b93) (w 0x172a2eec5810bb9 0x8c419c45cb8afe 0x27462a689d08673 0x1fea47bc55311ed)) (q (w 0xf844e147fb878e 0x27ce2ab89f29387 0x28324fdc23313f5 0x12a44fe4a0d87ba) (w 0x29c62a58a7093fb 0x16ba528c54714a1 0x15ec30e45af8aee 0x89e11382928c3b))))) (q (q (q (q (w 0xc5a149c57b0c35 0x15e42ec43178452 0x12061ec84808bb3 0xfea129c22504a5) (w 0x8ac2b743fb87ae 0x186e2f5897c8adf 0x246a4b9c54f12e5 0x154c4f0491b8436)) (q (w 0x273e2a389ce92fb 0x2902503c54b140d 0x15242b44a418232 0x266611889989507) (w 0x159a303c57b0c0d 0x19840014a858a96 0x198e33180028cc3 0xa32cc6590005))) (q (q (w 0x1974001465b8cb6 0x197634482348007 0x8d2344c68b0469 0x1b1c1f342358d1e) (w 0x19ee394867a87cf 0x19d2339c6f30ce5 0x1c8436646758d82 0x1a3e39086948d17)) (q (w 0x1a2232cc7230cb1 0x1c5435046898e46 0x196e38a865a8d2b 0xa350c7150d89) (w 0x1c241f340038e12 0x1b0637486e687cf 0x1b22330c6e90cc1 0x1acc33c46c58dd2)))) (q (q (q (w 0x1a9e35986a68cf3 0x198a358c6b30d61 0x8b400b46638d66 0x8ee11d8016845b) (w 0x5a119c233002d 0x8c400b422f845e 0x8e611c80168463 0x5a359c7a1002d)) (q (w 0x1f8c00b46c78fb2 0x1b363ef80168d93 0x5a373c77f002d 0x1f7400b46e98fce) (w 0x5e39a80168de7 0x922004c0090491 0x4c124400f801e 0x9263e582488027))) (q (q (w 0xf6e2ba83db0add 0x15ca2b7c3e30ae1 0x15f44fd45718afa 0x15d62c189fc8ae7) (w 0x922119c3e30465 0x1ea4359424990b2 0x1b1e42d86c68d67 0x1b32364c8650d91)) (q (w 0x1e2c37346cd90c2 0x1ba643486e88dcf 0x5a379c85f0de5 0x8a430340178e82) (w 0x1c262a286528c0f 0xabc11e85cb0bfd 0x9c13545cb932a 0x3c00482308e2b)))))) (q (q (q (q (q (w 0x1c8e2f1845e8e43 0xa72394c0290265 0x1dfe1d88735854e 0xf323d0c00d01d2) (w 0x198435247cb8d7e 0x1f6632187fe8d4b 0x1f7631689390965 0x18ba3efc4330829)) (q (w 0xd3a3f1c68111ca 0x127450847e78d5e 0x183c24f861290b3 0x21962f0865290c3) (w 0x265249cc5e70ca5 0x27ee2fb85ff055e 0x6cc08481050cc5 0x71c02b81aa93fb))) (q (q (w 0x84c2b34a1182da 0x17c14e4a878a82 0x4c00487be9513 0x47c1af47bf801e) (w 0x1f643fc4a8b8646 0x1fe613d835c8fb3 0x2942546c7351405 0x10342674a8f8a6e)) (q (w 0x1f7608087dc9523 0x12ca46cc8d90795 0xac1164a938202 0x1f761b987dc952b) (w 0x1c1a54bca490dc5 0x7222ecc5d90d8a 0x1ad43fe4707812e 0x2a66340867d11ca)))) (q (q (q (w 0x23ca54dc203123d 0xc4a2eac5d70baa 0xf2a189c3d50556 0x5840d745d786ca) (w 0x2a7601684ce91e7 0x16ba3dfc7f70f7d 0x36433147f784f2 0x2a8618685fe953f)) (q (w 0x18ac31783370c39 0x18ac3fb862c866f 0x1a8437285328fef 0x2a8e1de800e8dcb) (w 0x844552c30d07a9 0x2aa622380c8954f 0x168a548c12b1521 0x26ea555c5a9084a))) (q (q (w 0x114425a4aad8216 0x2ac639581b3155f 0x1572559c0670871 0x243452c46ef8dde) (w 0xd243134a598c4e 0x2ade1fc84b0956b 0x15a23d0c0eb0f41 0x151c2b44ab98a8a)) (q (w 0x16d44fd4abb89d6 0xd7255ec3ef0bc2 0x14ec1fa4abf8642 0xcc1344ac18a7a) (w 0xfd2561c5a30b42 0x139c1fa4ac58b7a 0x108c5334ac789e2 0x13ec1fa4a678b42))))) (q (q (q (q (w 0xe5c1ea4ac98a06 0x2b360d4815e9597 0x18f2567c6250c75 0x1c1413a4ad1872e) (w 0xc7c1b142758d8a 0x2b561bf863a95a7 0x17fa56bc3890c79 0xc45064ad98bc2)) (q (w 0x2b563108ad495b7 0x180256ec48d0c25 0x148a56fc5db060a 0xc743084ae18872) (w 0x15440e34ae38c42 0x2b9e1908a5a95cb 0x194a574c0050259 0x7e40e34aeb8bda))) (q (q (w 0x108c20a4aed813e 0x10cc47b441588b2 0x16fc2d9826a91ef 0x2a4e26d8a9295df) (w 0x27f60d8816513f9 0x1162578cac10a41 0x1c642ae4af387fe 0xb9c17486648e33)) (q (w 0xba608581b285cf 0x2bd636287110525 0x275257bc4870c19 0x187c3064af98886) (w 0x149257ec48315f7 0x17da57fc48d030e 0x16f44fd4b01888a 0x1322581c5e307ea)))) (q (q (q (w 0xfcc2824b058916 0x11142e5450587de 0x172e15985fc888b 0x2c044fd4b078606) (w 0x111622289dc9603 0x1224eec3250761 0x39453c4b098186 0x2c2e2038553099a)) (q (w 0x2c362dd83990c79 0x194a587c54f1271 0x185c4734b118a9e 0x2c5608f81c49627) (w 0x18f258bc0fd1445 0xc0c2ff4b19872a 0x2c7625286249637 0x3941164b1f8c72))) (q (q (w 0x11bc4044b21805e 0x2c9632188149647 0x205a593c16b0f85 0x11c439c4b2988e2) (w 0x2cb62988a749657 0x1ce2597c5311249 0xddc40c4b3188de 0x2c9e0b68b269667)) (q (w 0x2cd6271837714e9 0x197259bc3b9001d 0xfd232ec2db05ba 0x8d229fc5410a7e) (w 0x149259cc2db05ba 0xcec1d84b3b830a 0x4c00787c2967b 0x183259fc0091022)))))))) (q (q (q (q (q (q (q (w 0xb525a0c4a50936 0xbcc1694b438132 0x2d1e2a7845e968b 0x2d26516826d05ad) (w 0x274a5a5c5671019 0x3fc4b849d38946 0x5bc0fe81c692e3 0x149c2ae4b4d8a96)) (q (w 0x2cfe4088b3e969f 0xc1c5a8c39307a9 0xefc1de8b3e96a7 0x2d5e140826c96ab) (w 0x201c3e1890715b9 0xc74310860e95bb 0x2d6e10283d496b3 0x1d60d582b100e9))) (q (q (w 0x2d761c68393167d 0x190441383211139 0x17ac230489d8c8a 0x2d860f5877a96bf) (w 0x1eba5b1c24b0579 0x13324d9c7311366 0x1aa25b2c4c51642 0x16842d485ab0496)) (q (w 0x2da617985fc96cf 0xf124edc12113b5 0x2db61558b6b8676 0x8c2498c931079d) (w 0xcfc1934b6f81c6 0x25925b8c6130c1a 0x11c43a349658242 0x2dd6243861296e7)))) (q (q (q (w 0x121c306833f0c25 0x2ddc193861296ef 0x98c1b04b79890e 0x8bc11682d696f7) (w 0xf741ef89f296fb 0x24c61b6893093e7 0x1fca337c1830cdd 0x4840e247f38bce)) (q (w 0x1da4090875c96ff 0x2e0e20385a89703 0xfd25c2c183038d 0xa444f54b878806) (w 0x2e2615c89eb86a6 0x29f25c5c983115d 0x1a5c15c4a7d85c2 0x1ad4496834c8d2f))) (q (q (w 0x1cd602f8734869b 0x2e36015802d0b51 0x2e3e0bf80e50395 0x16c4247849d0a41) (w 0x1400681329723 0x2e5624e848e9727 0x123c504856f0c1d 0x12740fb82010bce)) (q (w 0x16c45c9845f0a42 0xa9c14e800d086e 0x2e5e0c281cb0762 0x11825ccc251112d) (w 0x27ee2f189fb084a 0x25ba5cdc42512dd 0x11c439d4b9d8846 0x20fc236883a973f))))) (q (q (q (q (w 0x20c04687309743 0x1eac03f87429747 0x2dcc4384ba39746 0x2e665cc880c974b) (w 0x24c25d3c10b0965 0x2ea6170893184a2 0x20fc3d381df0e79 0x2eb60b781c49757)) (q (w 0x208c3d581670f19 0x1edc0b38798975f 0x19144504bb19062 0x14c42ae4bb3904e) (w 0x2ede0858a22976b 0x21ba5dcc46d0f55 0x1b225ddc88d08da 0x2ef6455800f0012))) (q (q (w 0x2efe17a82ef0011 0x2f0617a82ef0e41 0x1f1a5e1c2a7053d 0x2f16415800f0012) (w 0x7225e3c1850761 0x252a5e4c1130152 0x17a41364bcb82fe 0xb425e6c2d3059e)) (q (w 0x3c004822f045a 0x11b43664bcf8492 0x2f4e23688a697a3 0xb4c168805d1529) (w 0x2f56237873a952b 0x26aa5e2c0131789 0x92411749ab8aae 0x2f3e0098bce97af)))) (q (q (q (w 0x1ec4004800f0d65 0x1cc25ecc7b10026 0x4c3e44bdb88e2 0x2f764208009001e) (w 0x2f7e130811906c5 0x24325b4c5e516d1 0xb425f0c60f10c2 0x11bc41d4be38bca)) (q (w 0x2f9e39e883f17cb 0x1f2238cc7190c59 0xec25f4c17d0302 0x2aac2084beb854e) (w 0xa0c13e82d09557 0x2fbe0ff870697db 0x149450c80af0871 0x2fce23888c897e3))) (q (q (w 0x2fd6141827d059d 0x1f524d8c46f1361 0x2fde413818102fa 0x183a5fcc4710d99) (w 0x5ac5bf4bfb8ae6 0x2ffe272856897fb 0x2dfe2aa817d16fd 0x2a404e80a3002d)) (q (w 0x300e23687509803 0x30162928a190871 0x49c603c0a90395 0x276a605c5551813) (w 0x302c117848917e2 0xa642aa818511ea 0x2fc6130836293b7 0x302e1c783950011)))))) (q (q (q (q (q (w 0x1d52606c46f0e9d 0x17842b74c0f88de 0x304e1fc88089823 0x55260ac5691019) (w 0x44c01e815d133a 0x305e1428154807b 0x21c460ccb731135 0x307623787449837)) (q (w 0x300c3a14c1f90de 0x308660d8c039362 0x3012611c6111091 0x26de0068551136e) (w 0xf52612c46f10f1 0x241c5f04c27872a 0x30a60068015000e 0x30ae2648a4f0259))) (q (q (w 0x2d0a616c26505a9 0x2641674c2f84ae 0x30ce17b82571863 0x30d6014802f05a9) (w 0xd841ae8b6f0ca2 0x30e632187b4986f 0x18e431d842914d9 0xfc4536863c9877)) (q (w 0x30f661d8625094a 0x279a61fc1cd0ad1 0xa7a620c7b10f52 0x8f45f682d500be) (w 0x15a25f6c28304fa 0x17842fc4c43843a 0x11bc3984c458b66 0x17fa624c7ab188f)))) (q (q (q (w 0xbe42ff4c4b8b7e 0x1e9432587b4989b 0x31462dd85a2989f 0x159a3eec4df0fb9) (w 0x117422d4c538436 0x117610d856888b7 0x1fd262ac38506b9 0xe1431e470b8e16)) (q (w 0x136426f876a8feb 0x1ddc26d889e98af 0x138c3b44c5798ae 0x315e62b88911106) (w 0x31663b384db10dd 0x32a62dc33f06b9 0x10942094c5d885a 0x136c3b84c5f898a))) (q (q (w 0x11b43b94c619132 0x318e02f82d08ee7 0xd841ae80e30655 0x319623787aa8657) (w 0x319e1df83bd17b1 0x15a2631cc6305a9 0xa0416a4c6989f2 0x4845be4c6b850e)) (q (w 0x27ee1f789fa98db 0x302c00780130de5 0x31be1ca838f114a 0x31c626284250c79) (w 0x31ce268863d18ad 0x15f42b78259179d 0x31de2f4865298eb 0x1eba63cc5270a3d))))) (q (q (q (q (w 0x2416482873103ea 0x37c3e783b7064d 0x188e31183f481bf 0x31ee1808307167d) (w 0x31a263ec5391225 0x3cc0af4c7f8a82 0x274a640cac90722 0x44c3e149d389d6)) (q (w 0x81c2b34c83821a 0xfbc1f98506990b 0x15c61f18570990f 0x2c822b9c3e30ae5) (w 0x16042244b2187c2 0x29b62bf8a6c8893 0x29ea469c54d11a5 0x15544844a7b8bc2))) (q (q (w 0x2d761c18b5c9213 0x2d4a482c9051755 0xf7c57c4bab842e 0x320e08a8c8295f3) (w 0x2a6a53cc55314f1 0x155c5764a9b8aaa 0x28c62a88a3095db 0x1c824b2c55512c9)) (q (w 0x15445c747218026 0x2fbe0898bee971f 0x2e0a5e5c5511795 0x4ac5f84b838bce) (w 0x37e19e80de97e3 0x288219ec4f118e1 0x25e453744f19232 0x15ee2bd8af49233)))) (q (q (q (w 0x25a2510c5eb1691 0x260c61d4a6f8aa6 0x2cbe0f68b2e95eb 0x26da01ec23f0079) (w 0x91c640417f82fe 0x1f7e1f787de936f 0x194a2eac5790ba9 0x153c5cb4b498bca)) (q (w 0x2dc00280b8972f 0x4c40038134816f 0x4c612487208173 0xf209ac5e714dd) (w 0x153c3ef403d800e 0x1f7e0f98b348e43 0x1e7a537c3b30c4d 0x2f1259ac8a103aa))) (q (q (w 0x189c3074bc59056 0xa454e4c3b90c2 0x14003818a953b 0x2f0e5e182ce98e3) (w 0x1efa640cc6b179d 0x17f42bf82b3179e 0x11bc3ab4c898bfe 0x1e32646c8811917)) (q (w 0xb52647c72f08de 0x1d32648c0790496 0xdec3df4c9388de 0x16042fc47bf8702) (w 0xfe445e45f98afe 0xcec1af4c959102 0x32660148360992f 0x8b264dc16b1629))))))) (q (q (q (q (q (q (w 0x79c3c34c9d8492 0x27162a589c4993f 0x194a650c46f10fd 0x4540e24ca38aa2) (w 0x329e2b885a0994b 0x18e2654c59b0c1d 0x2b44cb4cab8692 0x4c5be4cad8bd6)) (q (w 0x9245df800f195f 0x1ba2658c2ef05ea 0x22bc004800f0026 0x2aae55585a89967) (w 0x31da65ac437168d 0x10b40254cb78a8a 0x32e62a28520885b 0x32ee1da83b3179d))) (q (q (w 0x15ba65ec32117c1 0x139265fcc3b04ba 0x9ec55f4cc18a82 0x185c4594cc395ce) (w 0x2ef2662c8af1156 0x4c374892b0c2e 0x33166628009001e 0x2400780130465)) (q (w 0xc640984cc78afa 0x332e009822c9993 0x15ba666c249001e 0xf7422c4ccf98ee) (w 0x17ac4b14415882a 0x334e2438a4e99a3 0x33560b281630cc5 0x12da66bc5450a49)))) (q (q (q (w 0x23fc3594cd98dc2 0xeec6644cdb930a 0xb5a66fc3b119bb 0xbc1af4ce18132) (w 0xd7a671c321157e 0x3396017825b1992 0x133c4af842313a9 0x119c3654ce78992)) (q (w 0x32660158c9888cf 0x33a62768501025d 0x189619083190c49 0x1ef2675c26306b9) (w 0x2c7c3fa4ced9872 0x17fa677c5bf163f 0x33ce1848cf18b6e 0x1eaa54ac1871529))) (q (q (w 0x2c7431e4cf587f2 0x33de1ca85bb0c72 0xe4c67cc21b07a9 0x137c08086a899f7) (w 0x179c4b146a986e6 0x33f61a48a2e92c7 0x33fe2a6854f0821 0x18e031806713a1)) (q (w 0x2e0625781271701 0x1db400780130eb9 0x1bca3b6c76d0012 0x2294009800f0012) (w 0xe1c12a83609a03 0x4c004822e9a07 0xd0413e82491a0b 0x30ea683c36306be))))) (q (q (q (q (w 0xe141c08d09998e 0x3c00484aa9a17 0x3402686c8750026 0x17da687cbc50c96) (w 0x20ba2c0c57f0b02 0x1da2688c6490c8e 0x1f52689c10b01fa 0x345600780130012)) (q (w 0x345e0f581e70e59 0x1d843d280ff1049 0x1d7c07f880a9a33 0x76c3a34d139a26) (w 0x225468a4d1b83ae 0x34560098bbc912b 0x22ea68ec25112fd 0x147a45dc81904a2))) (q (q (w 0x15342438a1919ce 0x109421488d29a3f 0x8c421b8c5e9a43 0x234c308859301c6) (w 0x2be4254885919a6 0x347c4e88d2107ea 0x153428f8a1911ea 0x24a44744af9890e)) (q (w 0x2342294c5f8016 0x3486085835088a7 0xf32691c0290389 0xf2a692c6b505c2) (w 0x2c62693c36d03b2 0x2344bf4d298b76 0x34b62a788709a57 0x34be16f807f11c5)))) (q (q (q (w 0x15343d7810b1105 0x1a9c3894d318aa2 0x160c2bf86368d4f 0x271c39b88469a67) (w 0x211e14183108e6f 0x1e3c2a0885509f1 0x24624e3c4ef110e 0x34d61f183e107da)) (q (w 0x29f269bc3210c21 0x13224dcc36d1372 0x15cc14e4a7d81c6 0x34ee101891c9a73) (w 0x71a69ec25705a9 0x1b1269fc54b0412 0x5b44904d418a52 0x14a43654d43838e))) (q (q (w 0x14b46a04d458a5a 0x284e50983f49a83 0x2bb26a3c09d1699 0x5ac4a54d4982de) (w 0x291621b8a449a97 0x1fca4dec48d1379 0x4640ac409b8136 0x353e04e81c69a9b)) (q (w 0x29861918a610c25 0x2aaa4bdc09312f5 0x198c6a24aab971a 0x3546298878e971b) (w 0x27fa6a9c08d0361 0x16cc31c4d5582da 0x3566280863a9aaf 0x1e3a628c25918a1)))))) (q (q (q (q (q (w 0x2a1c6344d5b82ce 0x357e236888c9abb 0x220c3a28d5d0f1d 0x7340f081dd03a6) (w 0x7643b48855110e 0x4340b581c09ac3 0x359612583529ac7 0xb3a6b3c07905a9)) (q (w 0x14e42b34d698496 0x35b6238886e9ad7 0x35be310838f0c75 0x222a2dac5b50bfd) (w 0x1b2a6b8c8250c96 0x13e42b144e189c2 0x2d5e0158b569ae7 0x6ba6bac67d0361))) (q (q (w 0xe9635a867d074a 0x147a6bbc4410d85 0x16f42ff4d798a8a 0x71c08689229af7) (w 0x2f246a14923838a 0x5ac4904d439ac6 0x2f246a189230146 0xe643e9416b83ee)) (q (w 0x2f261008b509247 0x2224446896b15b1 0x25ae12883529113 0x15046a1c4f70ad1) (w 0x15440e54d7d8ace 0x1c3e387861c9aff 0x360604480850cc1 0x1eb26c1c0eb064d)))) (q (q (q (w 0x240c15d4d859a26 0x361e10489128577 0x2b126c4cbe106bd 0x176e2fe85ff0bb6) (w 0x3e44758b6306c1 0x23ae1e689150d6a 0x1f4a562c31b14b5 0x222a185c30b060a)) (q (w 0x30d45b74b638c86 0x98c5bd835d18c6 0x2bd419f8c3c96f7 0x30de6318c369b17) (w 0xd726c6c24b0b19 0xcaa6c7c33b0682 0x8642b34d9184aa 0x3656320888e9b27))) (q (q (w 0x34ea6cbc0f30781 0x7a43c74d3b8a96 0x16cc17e8a5a9b33 0x190c4684d9b870a) (w 0xf2a6cfc8c31b3b 0x213440d8da186de 0xbac1b788169b47 0x1bd435f89250796)) (q (w 0x136465049258aba 0x369e2a882229b4b 0x24942fc8c810bfd 0x249616982950772) (w 0xba2352c6a5062d 0x1e9c41d8c818102 0x157437a8687124a 0x36a632688e6924b))))) (q (q (q (q (w 0x24946468be506de 0x153c650854f1646 0x32860fb81cd124b 0x369c65084d91b3d) (w 0x36ae46c82e89943 0xdbc17485ab0fc5 0x20ec40487ab0bfe 0x1e42a7846f1362)) (q (w 0x36b62a7887e8fc7 0x1f8e3f18daf88de 0xd9c1b582e50469 0x36ba6d8c3cb079a) (w 0x32843f18db389b2 0x32866d381f7039a 0x2c8a6dac2df135d 0xba46324db78a9e))) (q (q (w 0x2f926dcc6b50cfa 0x153c5d18db91b6a 0x24526dacdaf1b6e 0x36d43ec4dbb8216) (w 0x369c0fb81cd1942 0x297454f8ba69943 0x1eac365807b00fa 0x11bc23c884f0f9a)) (q (w 0x15742bb84950a5a 0x2394378862f0c5a 0x1af46dc867d0e56 0xdbc1e786b50d72) (w 0xb646db854f17ca 0x1f62a7888080f7 0xdbc08588e30102 0x1ec426881b0f7a)))) (q (q (q (w 0x2046d6407b85b2 0x1ee03d8dae8aef 0x212c3dd85771b75 0xb6403d84d91282) (w 0x7dc0e684af1942 0x193431545779b4e 0x12aa427c5ff0b56 0x9541308cdf0532)) (q (w 0x11bc43a8851186e 0x21462a7817b130a 0x1c7c2ae884f1361 0x1f6416f87cb0dea) (w 0x2f92427c54f10a2 0x21466d7884f0a9e 0x21444d8c54f1919 0xbe41dc8d0c90a3))) (q (q (w 0x11bc2a7887b05e6 0x1e448a4a9f88f6 0x9ec68182d701f2 0x2f9614c817719be) (w 0x30de18782a519bd 0x9ec55f864110f9 0x5ec2a78875186e 0x153c632487588de)) (q (w 0x214454f887498cb 0x190442448519362 0x15dc6d988509093 0x34822bbc1cd1b4e) (w 0xc5a43ac2e91922 0x1a8c58988e70c32 0x14c00f80d70006 0xba452e8d21069e))))))))) (q (q (q (q (q (q (q (q (w 0x1aac2a887310216 0xe8c39c836f11b2 0x1d5c399873f039a 0x1d4a30cc4d90e7a) (w 0x6cc32080f911fa 0x1d4a351c6f50d0e 0x2a7e55f88fd8c82 0xaa46728b37002d)) (q (w 0x17fc54f828119be 0x1d2c23687510bfa 0xaa60bd854f0e86 0x1d2c47f8be5002d) (w 0x2a7a59bc2d9130a 0x2cdc0bd8c3704f6 0x73439882230552 0x2a7e4c2873d0e96))) (q (q (w 0x6f41af832111f9 0x1d5c3aa8619153e 0x24ec69045778aee 0x1f643f18924953f) (w 0xe7203dc07b1b6a 0x1ea3f1c2830682 0x15440e682231b66 0x1ec30c875480f7)) (q (w 0xa540568bd680f7 0x186c56982d105aa 0x2df461488aa8c33 0x341c5898249198e) (w 0xec41dd82c9124b 0x186c30c835504c2 0x11bc686461986ca 0x2c4e16882950c37)))) (q (q (q (w 0xeec16482991249 0x2c4c1aa82610762 0xb260bd83650c32 0x28045de82f3118d) (w 0x24a41d8461995a6 0x18641aa82610582 0x2394316847b0c2e 0xe8c16c83cf0d72)) (q (w 0xb060e682c906ca 0x1bc4316864d0ab9 0xf3c35c86bd11ca 0x73416087d905be) (w 0x2f3a160c22306ca 0x8b41b142c98776 0x9240098009001e 0x11ec46543559992))) (q (q (w 0xb2645982c905e6 0x16ac4658c370bfd 0x6c4317847b02c2 0x1ad435c867d11ca) (w 0x1f6416f807f079e 0x22cc3de83550592 0xd940e684d90582 0xeec65942c18446)) (q (w 0x2f72160c2230582 0xb0611182c10776 0xb02164cda50ab9 0xdf41c381470aa2) (w 0x88a160c57700f6 0x1d2c1aa85510776 0x1ec1c3837d0582 0x1f0a03dc577028e))))) (q (q (q (q (w 0xdbc59242c18126 0x185e32187968aef 0x2c9443a82d9165e 0x1dec26c86ab11b2) (w 0x15de26c8577165a 0x18661d882a70789 0x17cc16c85ff1195 0x1ad431783cf0b56)) (q (w 0x6bc340867d11ca 0x1cac55782e88be7 0x368c44086b50cfa 0x206c3de810b0a9e) (w 0x82c6cf84d90aee 0x15de0e6807b03fe 0x231e42686431089 0x42408281650cc1))) (q (q (w 0x202404681b30362 0x1bd411a86870a9e 0x157416e82db06ea 0x1e0c2988b2f165a) (w 0x136440787c1100a 0x196c33b8168924b 0x214569c0d7155f 0x6bc3c4877d049e)) (q (w 0x2cb4690834f0366 0xdbc08588d90d56 0x2cb2492c4d9124a 0x24943d1877b06de) (w 0x234471492589b2 0x153c19688811672 0x93c18a86610c32 0xd3c0b0816502c6)))) (q (q (q (w 0x42c35585f31a42 0x1fa43cf87bd06de 0x249443588b11036 0x3602127c3a309b2) (w 0x1a1c1748a5d02c6 0x15741b386f51672 0x2c4e2988b2f165a 0x2cde174808d1b59)) (q (w 0x10fc32786410525 0x2ce433286c50e26 0xf2c16d836b06ce 0x19f439386b5079a) (w 0x135c2698b370cfe 0x20643dd85311626 0x22b43f288d10f3a 0x15dc3ec824f10ce))) (q (q (w 0x7fc10581cd118e 0x6241d8429380f6 0x9541788cc90aef 0xa6404982d705a6) (w 0x2f963ca86e70e27 0x30a655f8c630d91 0x2ef43648093137d 0x1b225dec6190642)) (q (w 0xa641a4856f145e 0x2ef65de83190762 0x1e41af83af05a5 0x5840d781b101f2) (w 0x30dc0c48cda986f 0x30a412a8263177a 0xb6437a86870c82 0x2f942988b2f0aba)))))) (q (q (q (q (q (w 0x24aa5dec8ff130a 0x13645de88b30e26 0x23ca389c8ff130a 0xec433e88f381f2) (w 0xf3466486b506be 0xb4c12a82d905e2 0x1ba414c809305ae 0x23fc38988af0f76)) (q (w 0x19043cd4713930a 0xafa5dec321115f 0xa44481c1b31206 0xd7c1d8824b01f2) (w 0x2345de8be586ba 0x30a63ec854f0f1a 0x6243738ce3115d 0x1c4c4c2877b1852))) (q (q (w 0x1f84454899a915f 0x58c23f83d90c22 0x6bc25980850112 0x186407c83490366) (w 0xc84460499b86be 0x30a44cd87b49853 0x218c3308b389337 0xd7c19087e11152)) (q (w 0x21404480f9020a 0x1aca042c1b1035e 0x2143dc818919c6 0x1904321899b02c2) (w 0x1bd437586870e56 0x157416e82db06ea 0x22bc2988b2f165a 0x136438987d9130a)))) (q (q (q (w 0x1ee623f8d36810b 0x233c3f0c6471189 0x2f94454c32110c7 0x1f642a78881011a) (w 0x22be04287bd0e26 0x6244958ce310c5 0x2164c28085115e 0x2f94046845b10fd)) (q (w 0x19c02f8a5b0b3a 0xec4116823f19fa 0xc8455f8ce30c32 0x23322cec8690fb2) (w 0x26142ce88af8c82 0x21446887bb0e26 0x16760e6820b03fe 0x338c389c1890459))) (q (q (w 0x16744578869157e 0x82c0e6808511a2 0x308a2cec98503fe 0xd24259864108fe) (w 0x21341af861901f2 0x21261908848919b 0x21241af88f31199 0x1bac39586f50d0e)) (q (w 0x1e1c29884d90aba 0x16743d3884b109a 0x7fc10581cd0526 0x1f8c43a429380f6) (w 0xe8c49287830f02 0x2cb43bd88d90d56 0x18622cec36509b2 0x292a3c0cb2d177a))))) (q (q (q (q (w 0x11a45c6484986ca 0x15742a7878d010e 0x6c408481051092 0xdf43c08161035e) (w 0x1e4c3be877b0b3a 0xd9459688d90f12 0x18622cec8c709b2 0xd3c0b083150682)) (q (w 0xd9408586ab0be6 0x172a2f9c84d09b2 0x220423688cb060a 0xe1c1be83550a9e) (w 0x22cc3de85f31036 0x21d438543558b3a 0x12bc40c8b370fc6 0x144361459d86ca))) (q (q (w 0x64c08481050882 0x18640b081af0362 0x16741be88af0642 0x134c33e892d0cf6) (w 0x2cb435a86b709ae 0x1e743dd83cb0a62 0x22b43f2884b11a2 0xd940a3835510ce)) (q (w 0x1ec10581ff0526 0x190c44c4051839a 0x1fc4bf407b9142 0x146028807a8527) (w 0x110659f85bf102d 0x12040b486790db1 0x36dc39c459d81b2 0xf5c1ec84b68be7)))) (q (q (q (w 0x19e6112835287af 0xc5c33c46d98452 0x5a433b86950cb6 0x12d402980d90042) (w 0xba452e8ba707ae 0xf2c40a810b06ce 0x1bac35f86af0e56 0x5a61d1855d0dea)) (q (w 0x92c15b82d50fb1 0x1a9233bc2d900f2 0x340233cc22901ae 0x1fc34ac7d918d6) (w 0x10fc35086d308fa 0x193c2bc85d508a2 0x19dc1e686b70e4e 0xd9c33c8353044a))) (q (q (w 0x14c03c83a306d6 0x89456944518042 0x842288d21069e 0x24b439583d7096e) (w 0xe8c029859d0216 0x173c2fe875088a3 0x193c16c80bf0be2 0x114435a8725079a)) (q (w 0x18542f982e914ba 0x135c269863b0c7a 0x1904321816909a2 0x153c045874282d3) (w 0x2fc1a9873f0cf2 0xf341e5867706ce 0x2e9c37186bf0d5e 0x2e8a045c0530216))))))) (q (q (q (q (q (q (w 0x18f434a84518a9e 0x14c2ce808b09a2 0x14a41748a5d00f2 0x205432083a302d2) (w 0x36c43a7408b8c86 0x252436a84810002 0x14b429484171a82 0xf5c2ae8ba7096a)) (q (w 0x1762000c8a30216 0x193c15185f1087e 0xa8e172874e82d3 0x351415186d90cc9) (w 0x134c31d861502d2 0x228c00084d109ae 0xf341e5827706ce 0x1b7435a86eb07ae))) (q (q (w 0x1a0433e87270cce 0x2054085808b0cfe 0xee41dd86430c82 0x153c43c4001831a) (w 0xa8e3a780810117 0x2172c0ad1859 0x1440fb820b039a 0x11f616c8c4a887f)) (q (w 0x10fc2e7cc650e61 0x297221fc20b03ee 0x195a2eac10b146e 0xf2c59f86b50216) (w 0x14c56945d98776 0x34841eb801f14ba 0x19f4496872b05d2 0x2cfc11486b50216)))) (q (q (q (w 0xe8c1dd85d90796 0x2f62114c18d039a 0xe441cc82290776 0x7dc028843f06ca) (w 0x8a410589b08453 0xd841408cdc8453 0x260c31d86390292 0xeec004443f8716)) (q (w 0x1fec22889148bb3 0xd8407c82d10fb2 0x332414082870b7e 0x2c7431e83bb0752) (w 0x7341908319087e 0xe2c4c1820b03ee 0xa040078bd6887f 0xeec0a481190c7a))) (q (q (w 0xec41af835d0772 0x26144c1817b087e 0x10fe11480510716 0x18f22f8c1f712e9) (w 0xeec0a48bd90502 0x17c41af835d0772 0x8a41c581f7087e 0x1fc48a422980a2)) (q (w 0x56c30f87ce887f 0x1f6c589415b8c76 0x1e5c40a885d1146 0x22d22f8c4d10c86) (w 0x199c321881512d6 0x16a432bc1af0d02 0x56c30480f90062 0x33843ec85f10c76))))) (q (q (q (q (w 0x2a5234ac037062a 0x56c2f887d905e2 0x5840988695005e 0x39c19483af1306) (w 0x195a2f8c0370016 0xc540ad8b0d01f2 0xf341b38b388caf 0x1df43c186c51376)) (q (w 0x105c29885290f26 0x1ad437584b50aba 0x1a0433e83d90dba 0x20521ecc1af0cbe) (w 0x10ec32183d90216 0x1f6432b84d11592 0x260c0b085f11866 0x39c19483af062a))) (q (q (w 0x217a1ecc0370016 0xca41ec89070c86 0x190446043d981ce 0xf6418e84178c86) (w 0x88c0e6818907b3 0x17c602881b90452 0x195e43c846d117d 0x15e6327857902d1)) (q (w 0x157426b84d3079a 0x1b7435a86eb07ae 0x19fc340867d0e4e 0x1a56321810b14ba) (w 0xb8440b84410bfd 0x1a5440a444185b2 0xfe44d446958c86 0x1a5429887968d43)))) (q (q (q (w 0x105c30886150c86 0x17c434ac1610a2e 0x18f22f8c229039a 0x157423684d112ce) (w 0x18c4018815a8d4b 0x56e30485a30b52 0x56c31c846d12cd 0x33843ec8251117a)) (q (w 0xc541d783530496 0xfe413a415b806e 0x1a94234846509a6 0x21ac314855d08da) (w 0xfe44b342759162 0x18f42ad84b508da 0x2b7c12f87ea8ab7 0xfdc64a88cb0b4e))) (q (q (w 0x18c456484b508da 0x15b413a855b09a2 0x2b8c0ad86130c22 0x1b74333810b1306) (w 0x19f437586810dfa 0x2c440816114ba 0x61c0adc92b10c6 0x206c2a781890a2e)) (q (w 0x88c02881cd0be2 0x297212fc1b90452 0x21c6bb427591b2 0x6bc0d88193020a) (w 0x1ad435b867d0cf6 0xf2c00c84d709a6 0x1f0c4048531165a 0x203c3e088050f06)))))) (q (q (q (q (q (w 0x153c0c4818704ea 0x9d440d419382c2 0x73412f83650326 0x6e4676822902c2) (w 0x11fc26886ee8327 0x97e3108ae30c76 0x2342adc9bf0fb1 0x15ec0b445a380f2)) (q (w 0x1574234846509a6 0x1c9c35a86eb079a 0x15e20b4c67f0cfa 0x135c269863b0c2a) (w 0xf5c1e6855d09a2 0x1c9c36e86b50dd6 0x15e633f86810cfa 0x26fc3ec808d10f1))) (q (q (w 0xba42a783c500f2 0x42c12f86430af2 0x14c430b457b882e 0x14411481cd0af6) (w 0xc54556457b964a 0xe4430c8b250be3 0x1440e6857b06ca 0x1dea2bdc1930452)) (q (w 0x170c31e46178aa2 0x369c0ff8c388d6f 0x185a2bdc57b0452 0x7fc64646d38a62) (w 0x1f236ac7bd0aae 0xbb203ecbb70b46 0xd4c352846d04a2 0x1a0433e86670dd6)))) (q (q (q (w 0x1a2417489150d3e 0x1fa445882a10b46 0xdac1b383c50216 0x42c30c83151376) (w 0x97c43140bd817a 0x42c2a78881017a 0x23459c8914817b 0xa841e2425f8fb2)) (q (w 0x26ec1b58367046a 0x1fa44588619062a 0xc7443142a18216 0x197c00c8cd485db) (w 0x2d6423f848d0466 0x231432388cf15c6 0x97c3f4886b0532 0xec41a4863b09a2))) (q (q (w 0x1b2c150832d05da 0x153c44084690d8a 0x21ac05e852b0a5e 0x42c3cf87e91162) (w 0x1fac18a807c817b 0xd941c883990c32 0x7340d68223017a 0x8a40c9857b1036)) (q (w 0x1f62bd86d500a2 0x18641af814915a9 0xafa0c9c38b0642 0x1b9a111c24b00aa) (w 0x15e212fc79b19c6 0x1acc0d782a18a62 0x30a41af80f90232 0x5840dc818904be))))) (q (q (q (q (w 0x190c1c58985039a 0x64c46041b98c82 0x6e632186410372 0x24aa12fc3050bb5) (w 0xd7c08c82ed8312 0x22a40dc838b130a 0x64c43143058372 0x8a403e81b9060a)) (q (w 0x168c5ee405180a2 0x14602888c680fb 0x35920c9c0ad05ad 0xb7c21f41b98cce) (w 0x146028807a8453 0xba20dcc1b90d01 0x259c2d3430580f2 0x15ee26c855c887f))) (q (q (w 0xb242ae84d90ea9 0x323c2988c8c8593 0x312a164c2c90b47 0x324c43b46478612) (w 0x13445688c030b66 0xfe4686465f8aba 0x16ac2df858d0692 0x13441288ad10c76)) (q (w 0x1bac2ae865f1806 0xba4340867d0dfa 0xed422885f3072e 0xecc2df8c8888a3) (w 0x300c26882fd15a2 0xa8c174458d8aba 0x1bd434388150547 0x190c22887d90b1a)))) (q (q (q (w 0x7342a785a3191a 0x173c1008217041a 0xa8a228c201042e 0xa8e32185f3039a) (w 0x206c3ab8c811101 0xb2437a86870546 0x11442e781cd0a9e 0xa8e1008217041a)) (q (w 0xd82228c349001d 0x11bc3a9458d8502 0xc842a7864110fa 0x85c2d1c54f191a) (w 0x1b222e7c0510546 0x1a7e495865f8c82 0x2a044a1828108a2 0xed40a4811915a2))) (q (q (w 0x260c2e7835f06ba 0x1441518383130a 0xecc14c8c9c88a3 0x5843ec83b11302) (w 0x6cc0d780791746 0xd7416486f50d0e 0x153c1af80f9076a 0x11442d1835f0232)) (q (w 0x80410b820d039a 0x1441518383130a 0x146028820119da 0x157423d84d91191) (w 0x146028807a8547 0x169a228c89d1141 0x190c3a745a38b76 0x2054321881a8b9f)))))))) (q (q (q (q (q (q (q (w 0x2edc03e883a8d4b 0x2c9403ec3150be2 0x189625486248be3 0x1d5c46884d910a1) (w 0x1b5645788d08d93 0x4044dd435586aa 0x10a428346d986da 0x1c2e31d86390946)) (q (w 0x1c9614a82f105a5 0x22023a9c1011371 0x1d7a3c0c8cb08da 0x1d8a3c4c9a31666) (w 0x1d6a3cdc9a31396 0x1f8e2578d130202 0x3fc3fdc08d0365 0x9240078d04901f))) (q (q (w 0x1f2e16f87ca9093 0x3452428c3330cf1 0xdbc39c48639156 0x8b41ae48678eaa) (w 0x22a6004800f10eb 0x22be1198a1d0d3d 0x22e2464c08d17c9 0x12d425983f90c0a)) (q (w 0x142302c4d90c56 0x2d8c44948b98ca2 0x22e645c854d119b 0x220a185c30b0bf9) (w 0xacc18548f38a9a 0x1944437846d111a 0x21241d8430b8486 0x153460f49258262)))) (q (q (q (w 0x1f4c3108d9492d7 0x18ec236888d0b7e 0x15411349758c7a 0x94415f81b10c86) (w 0x2224347866d0d0e 0xb8416d865d0dea 0x2cbc2ae836705b2 0x22144ba84d1165a)) (q (w 0x23444985310fa2 0x89c1c88922844f 0x21bc40587ad0f1e 0x89e1d1854d107a) (w 0x1e4c3be86c51671 0x138623284e08cbb 0x1a3e297852b0d95 0x335434784e10ab9))) (q (q (w 0x6cc0d88469020e 0x1ad435e867d0de2 0x1eb43c7808d0796 0x21bc40588910e3a) (w 0x22143e88883107a 0x1a3a270c7d910a6 0x42c114471d88d2 0x1e4e40687470efb)) (q (w 0x1d0a442c645104d 0x1d5a3bec8090efa 0x222608586450452 0x2224448c6451035) (w 0x35c43c9877d17aa 0x15e435a85d68efb 0x14c40d986430cfa 0x20dc3c2810b011a))))) (q (q (q (q (w 0x1e4e40088230f4a 0x2312444c6451101 0x25d632289238c96 0x15443d147938f26) (w 0x181e06d86069337 0x239436e862d174e 0x2edc34082db05ba 0x13641b782e911c6)) (q (w 0x42c4118835011a 0x207432588449347 0x26a6321882e903b 0x1bc44fe871d0ab9) (w 0x26a441b471d8cd6 0x23444448b99172 0x2b143f549a991d6 0x25d445c49b18b7e))) (q (q (w 0x272e143830e9173 0x268435a83a71ae9 0x192c3a74a37879a 0x2b1632588c29497) (w 0xd82569c5510f55 0xaf41e7824b06ca 0x1a0c33e86990d6a 0x2c4e2d9863c95ab)) (q (w 0xb7c475c1e111d5 0x97455f4b1d80fe 0xf8c1ee85a0965b 0x2cbe31087ea8b43) (w 0x21e2599c0730191 0x153c59bc8810c86 0x2e361908d9496c7 0x3225deccc914b5)))) (q (q (q (w 0x230a5ebc06b012a 0x2f76328888b010a 0x5740aa84a70f9d 0x1c415280c6894f) (w 0x290464c800919be 0x12aa152c3b9006e 0x17623e7c189030e 0x5a2ecc9830772)) (q (w 0x42c40d4be588de 0x30a62278c029847 0xb6448a80011845 0x194461485bf0bfe) (w 0x7843ec808d035a 0x4a2ecc5d90003 0x2f941dc83bb0002 0x3a616cc1d1306))) (q (q (w 0x30b41dc83bb0002 0x2d8c4c18c1d0bb2 0xba41b788d88003 0x7840d68db50e72) (w 0x176660e808d181e 0x65b187d90002 0x30b60858d2f0e95 0x1f641dd8b3f0012)) (q (w 0x8a43a54c3383c2 0xeec59f80130216 0x30de3ec81e117ca 0xeec59f8c2d001d) (w 0xe6460e8c33186e 0xd041b287d903c2 0x2d8c3ec80010bb2 0x24ac32186f28003)))))) (q (q (q (q (q (w 0x5ec1dd89248bb3 0x16fc45b49259306 0x92c128828f0b76 0x22dc4f582be916f) (w 0x1ad41e682d905c2 0x1a0c33e86670d32 0x78408582e90d02 0x11063288440916f)) (q (w 0x19f40d88055155d 0x42408280558d6a 0x7844d08915079a 0x1f04402844113d7) (w 0x249411e8041116e 0x63404683a30772 0xeec3e9444182f6 0x2232402c3b90f83))) (q (q (w 0x194416c82e11896 0x40c0838054916f 0x22dc4d08915079a 0x214c3e8880b100a) (w 0x2341d181e10882 0x2cfa02ac18d0fb2 0x2340f083bb1b56 0xd941a083990f82)) (q (w 0x34202ac7d900aa 0x35040b44103806e 0x234459c86410c86 0xdbc1b388ad0fca) (w 0x1b7435a83d70796 0x11a448a86810cfa 0x2340f0810b05d2 0x1543ec86a5020f)))) (q (q (q (w 0x65b18001119a 0x1ccc3a8847d13d5 0x2c742368cc90e7e 0x2341d186510776) (w 0x23243148b8b031a 0x7843ec817b0716 0x2e2c66e4055983a 0x23aa0b4c38b0c52)) (q (w 0x312c3664441811a 0x1ac068447d8ca2 0x110416c847d0e67 0x5ec152898508da) (w 0x1041c586291716 0xe2c464805502d2 0x1560bd87d903c2 0xc3c26c884f0e95))) (q (q (w 0x7843288cb31992 0x23f43ab41698772 0x7840b488c8854b 0x5ec1dc87eb0fb2) (w 0x186c65e88fc82d3 0xeec66387eb02d2 0xaa20b4c3b9089e 0x110432882d905be)) (q (w 0x5a41c389850d92 0x30743ec81e10ca2 0x2d8c45c800100aa 0x33242fc88a682d3) (w 0x110416c82e10776 0xaa60f088c90ca2 0x239a0a8c15101a1 0x331c26c8cbd198a))))) (q (q (q (q (w 0xaa41b283bb1966 0x5ec1dc81e10fb2 0xb64399865e8553 0xc3c399892a861f) (w 0x2324190844105b2 0x1041c38a41130a 0x5ec3ec81e10552 0x7845c688c88553)) (q (w 0xc3c1c387c0861f 0x1540b482a91126 0x22e40bd80010772 0xf32000cb630fb2) (w 0x42c150405583c2 0x5a60f087390e5e 0x190c0b482df00a9 0x17ca02ac67d0d6a))) (q (q (w 0x2340f0805505d2 0x784611891480ab 0x5a416f875682d3 0x1563ec8055011a) (w 0x7840b088d90361 0x17ca150c08d02d3 0x784328861900fa 0xd941c883990542)) (q (w 0x30743ec844f00aa 0x1a5202ac00116c6 0x1f60f0865107b2 0x784328815b1035) (w 0x61c0c48517089e 0x45b1818900fa 0xd9c32e407d80aa 0xf2c298852d0a52)))) (q (q (q (w 0x1b7435a857907ae 0x2454340867d0c86 0x78408582e908d2 0x206a0adcb25011a) (w 0x56c0f08651017a 0x45b187d900fa 0x17c430c407d80aa 0x206a05ec1e10ca2)) (q (w 0xf2c35a867d05d2 0xe640b480bd03c2 0x23403e83650722 0x45b1844f0fb2) (w 0x1f4185822680fb 0x113c0f081ad00aa 0x15600087d916c6 0x206203ec1070fb1))) (q (q (w 0x784328807d049e 0x40d68b630fb2 0x6b402a84e100aa 0x45b1844f03c2) (w 0xd8401384a680ab 0x22ba03ec11914fe 0x2f64c285170312 0xf7c1f585430a45)) (q (w 0x232a083c3e107da 0xaac32884170bfa 0xc841e2846d0566 0x1f405e88c90632) (w 0x1f6445c81e10716 0x56e02a800116c6 0x1ad42eb807d0179 0x7840b081b10cfa))))))) (q (q (q (q (q (q (w 0x2f63ec808d1172 0x1bd43e586a30ead 0x2f720b4c1e10592 0x19440b480851b3a) (w 0x56c3ec808d03c2 0x2d8c227800100aa 0x1f2c1524085835a 0xd540f082c90dea)) (q (w 0xdf430c832106ae 0x1f640f08651010a 0x402a815b017a 0x65b181ad089e) (w 0x233202ac71d0d79 0x191441840018002 0x222441140859196 0x56e000854f017b))) (q (q (w 0x8ec01b8b33136d 0x10c311863a82d3 0x4da113c9b71592 0x10c0ae80c90052) (w 0x1cc0d5424f9592 0x5742268ac88543 0x3240688029055e 0xb6406842a5806e)) (q (w 0xdc1528365079e 0xa9603881e10472 0xaa60d6897518bd 0x2b241fa85bd0c79) (w 0xdc01481548617 0xf0407981690476 0xc3e2df863c82d3 0x1ad415482a502d1)))) (q (q (q (w 0x2340b081b10cfa 0x5e40ba850f0a32 0x56c0f0844f0efa 0x175c45c87d90002) (w 0x5840d8867d0d6a 0x1f640ad81e1011a 0xa964ba882a82d3 0x334021806111f1)) (q (w 0x3d4081823901a2 0x1c40d582b30556 0x14f41278ac08207 0x40e03881ad0206) (w 0xaac5608c5d0c79 0x2ec4ac81ab1592 0x40c003800d01e2 0x542081c071035a))) (q (q (w 0x54603881ab0556 0x14ec236825f0109 0x113c328810302a2 0x2dc434f4103854a) (w 0x2c1f08011002a 0x365c0d5415187c6 0x97e2368084849f 0x89c1e042a98616)) (q (w 0xd561278073044f 0xd5429e853b0551 0xe441cc8d0e8553 0xa940b481030552) (w 0x1f640f088b90efa 0x40ad8151089e 0x3d4024815e8207 0x260c564830b07e2))))) (q (q (q (q (w 0x260c564830f0093 0x3d46a641518716 0x260c564830b0092 0x1260a88a410716) (w 0x19442fe89cb0bed 0xe2c4c1822682a3 0x14ec07a81aa82d3 0xa960798154844f)) (q (w 0x2b52154c1311151 0x5d40d882390232 0xc2e0f0816102f2 0x12622780491805) (w 0x2c7464586450e75 0x31a187c38b0fb2 0x8e416c80371932 0x1c40bc81750616))) (q (q (w 0x11b42ed80848617 0x194418582270556 0x1f64046838b1306 0x1914495422780e2) (w 0x4400a830b8f8e 0x89c18743558016 0x9c152422786aa 0x46452083610012)) (q (w 0x1261aa8048804f 0x5d4152c23110e9 0x1cdc220417582f2 0x14f4127844b02a2) (w 0x9c0ba87d90092 0xe2c1aa8983044e 0x1cc29e824e8093 0x9c0ba804902d2)))) (q (q (q (w 0xe2c4c18355044e 0x445c810302b6 0x6b42a78792804f 0x46b881e10fb2) (w 0x187c1954049804e 0x13ec31e863b15de 0x260c32882430bb6 0x190441941038716)) (q (w 0x16cc5e28a5b0636 0xb6408185ff0b7e 0x20dc23684411062 0xe2c1aa87d90ca2) (w 0x17fc51289b082a3 0x19144658103119e 0x26a423682d90c92 0x153c05e835502a2))) (q (q (w 0xe2c0f087d90ca2 0x9c024838b00fa 0x2002013c0011172 0x26ea024c1e11346) (w 0x230c1b783cb074a 0x22440f0810b0c96 0x35c43ec854f0092 0x27ac02a83cc8093)) (q (w 0x20a40f0808d09b2 0x198202ac7c5103e 0x42408283610446 0x1a1c0d881b301f2) (w 0x1254315407d8cda 0x11942ff86c50b56 0x1f437a871f0aba 0x19441b283751672)))))) (q (q (q (q (q (w 0x784046846909b2 0x23944c3410385b2 0x20c408183cb0d72 0x136402a82d905c2) (w 0x207c4148823106a 0x1560f086510f8a 0x28da081c7d9158a 0x7843ec8889011a)) (q (w 0x119424a86e482a3 0x12c41fc87f682b7 0x1a3c2998493092a 0x1bd438f855d08ca) (w 0x1b0403e87030dc6 0xdd459c86890cca 0xb6c17084d906ca 0x784046846905ba))) (q (q (w 0x1c740ad855c80fb 0xf2c47386bd0de2 0x23423484d900fa 0x1f6c42e88a303c2) (w 0x544444864b0c8a 0x1242a780550206 0x1f640008d71004e 0x2b4a000c07b0a9a)) (q (w 0x1040aa40278a9e 0x42a88cec8093 0x1563288aaa8003 0x1f60f681f50e5d) (w 0x22fa081c6210c75 0x18ba0a8c8cb0c86 0x163a0adc36f09b2 0x174443d416987f2)))) (q (q (q (w 0xdbc43f417590f2 0x4c37342239012 0x1c52113c00f0012 0x3ac19c424f84fe) (w 0x183a075c60d0c1e 0x355a13fc60d1b06 0x336435642dd8c42 0xd561a9847f061f)) (q (w 0x18e21bac31506a5 0x182431c437d8c42 0xf660ea8786874b 0x1f22000c001118d) (w 0xc1c60143ed82ee 0x110610b8c02882f 0x20cc225c64b1181 0x19043f044659a22))) (q (q (w 0x230432188ce88fb 0xed4424449588fa 0x59c0d844a78762 0x1ed43cb808d03aa) (w 0x1e92270c82f10f2 0x1384325880105d2 0x30343258bd489f7 0xc04601450f817a)) (q (w 0x14a656288348a33 0x14ce0ea81df0e5d 0x343c310833b0c1d 0x331a29dc3030612) (w 0xc0c29d856f05ba 0x14ee1cb8acb0612 0xcec2bcc3490c1d 0x17462b78d0f0b1f))))) (q (q (q (q (w 0x163c2bf81311875 0x5622ebc6511586 0x13ea25cc4c10972 0x313c29982c911da) (w 0xd1c30884b91ae2 0x331c1de833b0692 0x17442a88ba30bae 0xf541558309061a)) (q (w 0x424a853b0fb2 0x3ac2c181308973 0x2c1c075ccc717c2 0x14ec25c8393071a) (w 0x12e624a80010ca2 0x13063218645105d 0x425c82170a1d 0x240078bd08973))) (q (q (w 0x260c20b8d0d0026 0x2b2c1de82ab072e 0x113227dc0010972 0x190c41b40c5818a) (w 0x1a1c270853b8c96 0x3e4270c4b30dc6 0x145428680c502aa 0x134423f8ac90aa2)) (q (w 0x18ec30883e31ae2 0xd1c2c783130d0a 0xf0c11f86210676 0x260c24a87d909f6) (w 0xe5c56582ab0bba 0x57a062c4b90002 0x12b631384ad094a 0xf541df839301d5)))) (q (q (q (w 0xefc68740eb877a 0x57c56d815489f7 0xfd420282368ba3 0x184428a844d00d2) (w 0x66c4b681a501be 0x169c2e880f501e2 0xef4328827f0ade 0x9ec05b84ad0482)) (q (w 0x13ec1838285050e 0x34d41df829b0bba 0xf4400080eb077a 0x1ef2034c00101d6) (w 0x11b45d840df966a 0x224440040eb975e 0x3405d80cc81eb 0x11fc3088339000e))) (q (q (w 0x136407a810b09c2 0x9fe3ec8529189e 0x169c006856f16e1 0x8c13484110176) (w 0xfc42e680cd01a2 0x194413f890d093e 0x27dc1e182b11ae2 0x138205dcc0307aa)) (q (w 0x313c07a84d90216 0xd24308847f0a52 0xc043ec83c30676 0x1a46018b530176) (w 0x12540008d710aa2 0x11042a684b9018a 0x3432034c0010972 0x4c004800f17ca)))))))))) (q (q (q (w 0x2b2c184830d0766 0x41da83971306 0x3160988d088177 0x19442fc83d50726) (w 0x30ec2c08130819b 0x19440668309198e 0xed41d980bb019b 0x85c4b540bb8002)) (q (w 0x405d865100a2 0x9fe03480bb892a 0x340214dcbd31a19 0xe4c410830d8c86) (w 0xce61d983d5076a 0x4c430985170761 0xecc20b8cc71092 0xe5c1da89830672))) (q (q (w 0x34345e980c4880b 0x101419c83b3082e 0x424a806904fe 0x1a400083390a32) (w 0x413f844104fe 0x2b2a062cbb300d3 0xed406688950612 0x2d4c5d240cd8766)) (q (w 0xed444a427f8002 0xecc066889b04fe 0x31403484950002 0x33402888f2819b) (w 0x1a63288069018a 0x31612480130551 0x143c066c2171549 0x9fe00080690706)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008928924963815577),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,14965915678),(30,55616823422433217888854151),(36,55616823422429918951276689),(40,71939351412820989820739671),(42,69823805015486530030190735),(49,133605092581515),(52,8265145761000695644313),(58,544755278406032920444406988938),(61,1835104),(62,702640713217089569),(66,16107651184),(69,14966145102),(77,1040453573605990535),(88,589326561720673477681269047430),(91,927837191354318991),(92,963870386419859607),(93,596754807009627412948875157601),(94,13825949774),(98,8412544060560386654376),(102,1085473625417654417),(111,1008893188419584033),(117,72543150073192521396920347),(122,12483739702),(129,1121529912375050421),(131,123158389817498),(152,1026919683100868776),(154,127008023109774),(168,1966192),(173,113643491624268673533354039),(180,13208332681419566997542),(181,67103278983292823385874518),(186,1080977168656080974),(191,113260436381843),(201,8781582520427289559175),(206,121508115734677),(220,1292624905967648790),(273,9150512902143969075257),(275,8412526040113757782044),(276,2398288416358994722833),(278,873790146729820294),(279,873792345753075846),(280,873796743799586950),(281,124804368777350),(282,14905419600110310195234),(283,873791246241448070),(284,873793445264703622),(285,873797843311214726),(292,107214464712872),(295,126455515504777),(297,10847144907794660253702),(303,131953878376527),(308,819750800968704134),(309,1035923583082487942),(310,1035927981128999046),(311,1035927981531652230),(314,26296534905579584641818650),(319,596754807009627412399119343713),(325,136905573990569),(329,14508844000472858901004305),(333,72543998713504000285933665),(334,95669055742090),(335,102266125508746),(336,66498483964537087903039633),(337,871584749912597875665628561425),(338,7158165463545855164550),(349,1292559484488859662),(352,55012581810496695578968118),(356,871584748658485019619367772192),(366,9187573055923462537397),(370,8781690624410935222407),(371,123616834470152191827386402),(372,10551929453568162258958),(374,842258352268427388),(386,10552181672741024563231),(389,102264380407942),(390,98967590600829),(391,1400667318371532822),(393,72542670448848202592682128),(395,11289920815357093109778),(403,837769598330101906),(404,1089971177462849682),(405,8929061902373466046630),(411,931043344219167655751412547668),(414,9187478466036227449016),(422,1445686270402904102),(426,63774047033422728269185046),(442,1396214294466838550),(446,1121529913448792245),(461,7084382990303170535576),(466,9187573050975391776947),(491,188022327369750),(492,7084252339176946802719),(493,194621209395299),(499,14794739153262386675778),(502,58035339130936131205513280),(509,12027736546106405347334),(519,1035945575865450695),(520,963883583378350214),(521,569519521424225367597751271618),(522,71939572769262770939617482),(534,1049431082355728518),(540,113263389532298),(543,616566079173674013383478607974),(546,74962293218733707289518280),(548,15906611372),(549,16241279035),(552,123157584699488),(553,12322780866295170981919),(557,113813011087502),(558,1013431976446140569),(562,1982650),(563,123314603015258981706301506),(574,115),(576,1522279351851835410),(583,1089988771796639890),(586,242),(595,68915893003518413156712602),(597,927821796849270862),(608,1523837),(611,999917878962053270),(626,8412728726839155589314),(628,8412692696941886718105),(632,999920077649854668),(635,9187505493132019597506),(636,8412728726838417309849),(642,1117015867454570701),(644,74961702850856956909060248),(660,16644522104),(665,702640713216827423),(669,1523819),(671,8412728729037172129949),(685,130853494702126),(695,1884387),(696,1982691),(697,16040878255),(698,16645005533),(699,102816283967627),(700,133605830860978),(701,12987052816778924843040),(704,16175186149),(708,999918428583772362),(710,1049439880529387670),(711,16309305525),(718,34457485285851971472023562),(720,130857454854339),(721,9187550532425552830630),(727,13282160193960348811304),(728,999914579554689163),(730,1085498367583789232),(738,1117024664621465800),(739,1117024664621465768),(740,1080992019110232232),(741,132507124498605),(743,9664700432),(746,26296202859679909463449626),(748,9799024774),(751,1121528814340202672),(764,132507124932784),(770,62480652985207991611096309552948830230),(771,4316911943906366947368),(779,122606015725596),(780,7084391996402779259034),(782,13724936101522781667380),(786,1103503417291497651),(787,136355885252788),(799,1121520015226888345),(803,1121528814339891369),(810,14351864145614343323654),(811,131955220627553),(812,14499438098204019736582),(813,14647012050793696149510),(816,14942159955973048975366),(817,15089733908562725388294),(819,3449143),(820,3481969),(821,3514655),(822,3547439),(823,1008893738108371040),(825,3514649),(826,3547417),(827,130845172359183),(828,282270278373146871828672757766),(829,3416349),(830,3383583),(835,3547423),(837,3187015),(838,869293696008290350),(839,123314123386407213708361757),(840,8191142586633432547467),(843,1445681871819456550),(844,3481903),(846,1544801200426909752),(848,108202661326189092844003375),(850,1490998),(851,3055923),(852,4464580488031405129753),(853,170978420654112),(855,3547447),(856,3350841),(857,711649014735487006),(859,1121515067961442473),(861,2398292928205429145614),(863,3547457),(865,2028448957264014187361744988487686),(866,14942313105852063088706),(867,1035908187906162790),(869,15052993570294320398402),(870,1080944184179867760),(872,2744607),(873,8227950487142316875806),(874,16644980856),(876,3210026233041166532633),(877,2810177),(878,3449175),(880,3514711),(882,307039356319737415769300418588),(883,702641815480746012),(884,1116972981198831736),(887,29319845722928921511723030),(888,3514721),(889,80273610948714),(893,3383655),(894,3449191),(895,3481959),(899,8191075032088662122631),(900,1949921),(901,75264635291046463315312792),(902,1085473625417785504),(903,14757953769650516557876),(905,7158178965549248299142),(908,36574286124867380446691360),(909,999912930287149198),(912,8781686124661679169730),(913,1085489569880162446),(914,8781492448434943303822),(915,3416445),(916,7896026202252887867535),(917,3383639),(922,11678343311),(923,8855301942176215605295),(937,279800745413397015364444094489),(942,684627416971264024),(950,810742502202212376),(953,1080947479962837016),(959,842270998531358858),(960,131955220775009),(964,1116992773347090489),(973,1116998270905163831),(976,116011027513491),(988,1099011912292032595),(991,7121276478999942758446),(993,819735405792378934),(996,864771402066083904),(999,927844337978490958),(1001,963869287847886934),(1002,1008886590141939808),(1004,1425454),(1006,4464634531228745654297),(1007,544988887400325145),(1009,6715326495140123959319),(1011,1950089428668399638),(1013,98967590600828),(1014,6715398548333900587023),(1015,1076465869292830766),(1016,67103315912804819283296390),(1017,1040453573605965959),(1018,1121523865061171383),(1020,828762948696940713),(1021,10551893420373096783894),(1022,7626978365444732549724533231452185),(1031,86441406191725022686732313),(1038,12886425664),(1040,869297544836096124),(1059,8855301948225745174700),(1060,1026919682631098536),(1064,289712426013869455805281026054),(1068,133605831188693),(1072,133605831123122),(1073,1089970077414260850),(1074,16175128798),(1075,9150404794861318774800),(1090,123157785583712),(1098,1008905284121591904),(1102,1008906933858443360),(1117,9150620988537844391975),(1123,1572928),(1124,3793266213132243371076600690114591),(1126,1753174),(1129,133605160050886),(1130,8264925050529462878257),(1131,11142049619144025038865),(1133,1445673074652561430),(1134,8781650092016033685643),(1135,9150593972441799458873),(1136,9150666047626010296409),(1137,19647110820264355939139598),(1138,3449209),(1139,4464634531777360625696),(1140,878304192523108507),(1142,2892063),(1143,1008927826727501980),(1144,1080950781651984414),(1146,14899765402),(1147,127008023109837),(1149,71939277553787102085595275),(1151,828762948495417479),(1152,11806425149669892284448),(1153,14206428078128464511811598),(1154,1008911880251637793),(1155,8965991420966902775942),(1156,968374535870169230),(1157,11437526296992653131814),(1158,136355885252793),(1159,10551974489564368805902),(1160,8302034753247350628505),(1161,15101296800),(1162,2398292919958622093326),(1163,86319984803898),(1164,1117026313418997970),(1165,9187491964736656015496),(1166,1013431975439237273),(1167,8191322730618527359118),(1168,963850593868234838),(1169,1015867),(1171,75263048690878600000471176),(1172,86322065752122),(1173,80273610948732),(1174,3383607),(1175,19647110851799450076315670),(1176,255035295166715121084143968278),(1177,1544765462205054998),(1178,2810143),(1179,26599578080260235488083990),(1180,15503966415),(1181,2547999),(1182,1292563332980850710),(1183,1040432131183337622),(1184,9150593984536427307062),(1185,9187573042176412975271),(1186,8191286701821508403339),(1187,8191286716664982528139),(1188,14315123807345938333762),(1189,8191075032088930623635),(1190,8191196629828960985235),(1191,15973753047),(1192,133606032556210),(1193,16309330098),(1194,999901932284985486),(1195,999917878961684627),(1197,8191142586083341156491),(1198,8191196638075298168971),(1199,122060220686486),(1200,932341340804694166),(1201,15503990991),(1202,118208238706835),(1203,1121524408642306150),(1204,8781690632659889938574),(1205,1004415976265752662),(1206,14832279698),(1207,1035945575462789254),(1208,26599578080260235488075790),(1209,120960373612683),(1210,59),(1211,130857387450534),(1212,16309330130),(1213,8781492448984833335435),(1214,968389382498336903),(1215,14508844000472858901004302),(1216,8781519474430888452238),(1217,16711983288),(1218,842274297670213779),(1220,1116994424628682904),(1221,6494024117452704669832),(1222,8191070527389791625366),(1223,8191322730068637335705),(1224,1116998273120780461),(1225,102266997932188),(1226,15906472108),(1227,8781650092012610896007),(1228,102266796662930),(1229,122607760752670),(1230,977380085656101010),(1231,1116998267818156087),(1232,2398292928205697581070),(1234,999920077649698975),(1235,13872496542762075086873),(1237,932333094467453063),(1238,1080987069696835662),(1239,11806461178466844147744),(1241,1080987066475610142),(1242,1116999922856960055),(1244,279794095952431733781381193750),(1245,2398328961401299927062),(1246,1094496770007195795),(1247,130853629173902),(1248,1071952929991499918),(1249,1103514963975757970),(1250,1013416029702013078),(1251,8302030247994227081244),(1252,102816283836459),(1254,8191327264457946112150),(1255,1013428127551529110),(1256,133605092835482),(1257,8412728729038313152706),(1258,8412710712439907877058),(1259,1080969473349509184),(1260,8412670174545636294850),(1261,968376735967305887),(1262,1094477525197996179),(1263,16175055055),(1264,8191322758109539254407),(1265,1013431976714297501),(1266,1085498367651119325),(1267,1026944424931295426),(1268,13872496542762007986201),(1270,75264635363109006095352008),(1271,1121515066820534441),(1272,1085489569880162502),(1273,113812541137055),(1274,69519986937908557633470598),(1275,106115020226720),(1276,8855306449626147848336),(1277,1085489569880154254),(1278,8296213655892576140887563882962958),(1279,8191075032088930558091),(1280,1094477526070509718),(1281,1094477526070542490),(1282,106115221528736),(1283,1013397337668722827),(1284,134703060713628),(1285,7822338328240803946633),(1286,977398780709625990),(1287,1094496769738989718),(1288,67103500276667713489895563),(1289,601707776203341080061535600794),(1290,1013412731167121555),(1291,12986944727638752886809),(1292,122059885224090),(1293,10551929440923711389721),(1294,1094498968359362743),(1295,1013431976714576017),(1296,69520872399639044158505094),(1297,16926990841650492131688462),(1299,131406740816032),(1300,5756068777307792465944),(1301,1040449725517127830),(1302,932341341543014542),(1303,1099011914909311159),(1304,87971601817742),(1305,26599578080273431238426646),(1306,1396214294534086678),(1308,16926990841650492131721238),(1309,26599578134303431016497166),(1310,869295894494970001),(1311,5903665248452677296264),(1313,8191286701271417012363),(1314,1071978770997584011),(1315,1013431976445812881),(1316,238048629948448),(1317,9664159760),(1318,8191331737267690741902),(1319,999917878962176135),(1320,136904298954967),(1321,6494015102006911402119),(1322,123709958094881),(1323,123709958094937),(1324,74962440756647601322213550),(1325,8486331036855090659496),(1326,10551929453568162258970),(1327,869295345343209638),(1328,1094498966614499475),(1329,9187550532427432263849),(1330,1121529913046130869),(1331,589329584920792354225089265858),(1332,1121530463808970968),(1333,5903647234054167822471),(1334,1080992019110232231),(1335,1117027411990945979),(1336,123709555220639),(1337,11437373169657520209951),(1338,3579082729848245256224),(1339,15101296856),(1340,1040450275608510671),(1341,136905372827879),(1342,8191327264458147258515),(1343,101167352135815),(1344,1121530462130938039),(1345,123709555335328),(1346,123709823385759),(1347,1013431975707648145),(1348,95669055742095),(1349,1094475876803010707),(1350,8965959893570152513674),(1351,136904298913997),(1352,8523395679382683443335),(1353,12618009843415447429145),(1354,71938244446040934288015515),(1355,188570606698528),(1356,710650429111635222223405711385),(1357,1013428124329910414),(1358,999917328870269063),(1359,10588822942266880737311),(1360,1085498367650832529),(1361,8412584586908913606795),(1363,1085473625417687185),(1364,7564079388915934544008),(1366,26296534905579585849786399),(1367,163425615864559321056148537350),(1368,1022624913892845366625987452950),(1369,113263389532331),(1370,16645005524),(1371,12618036865563303231567),(1372,15101264032),(1373,123709488177312),(1374,16175128777),(1375,1094477526137757862),(1376,1026942224498704541),(1377,71939646596776408078729384),(1379,9187505488733838868674),(1380,9187505488733100589209),(1381,1121502421899804825),(1382,66801121355898407332552840),(1383,9187568538578664751284),(1384,1121523865061171353),(1387,1121523865061089449),(1388,132506722295984),(1390,73450582312183234219262006),(1391,1085495067303846033),(1392,8117513261617339646090),(1393,1121529911972421813),(1394,87971601793166),(1395,73450729886136926427529384),(1396,6715326495144419672203),(1397,1080990369305968814),(1398,932332544577454225),(1399,9187564044322335940742),(1400,68916962982239678911193242),(1401,8781690632659353026761),(1402,9187577558973266985127),(1403,134156727894231),(1404,1094502817858248858),(1405,1121529913046376658),(1406,1121529913046393045),(1407,1094496768799236243),(1408,132507124957387),(1409,75264524628591471295561922),(1410,8966117537701803770003),(1412,7379494858986439647366),(1413,1040450275608486035),(1414,1121523315305160857),(1415,1892559),(1416,1949903),(1417,1121528813870317752),(1418,8191178615430451511443),(1419,16926990841650492131713038),(1420,1121523865061171369),(1421,1085498367650832557),(1423,75264561540083570320007348),(1424,116009685147786),(1425,927841585306451985),(1427,6715331001493094449206),(1428,1080963971429089297),(1429,819734304602578998),(1430,8966158054153451397289),(1431,9187582064218269352060),(1432,819734303528837174),(1435,1687630),(1437,999914579554689183),(1438,102816485294234),(1439,819754099772031030),(1440,133605831155925),(1441,8781442908838572466311),(1442,8892402596458196713614),(1443,130855776895118),(1444,16175055023),(1445,8191345260711358758966),(1446,1013412731167154318),(1447,1585388571379564576),(1448,869291496448458905),(1449,869287647553724561),(1450,869294794916208694),(1451,1049465169229701263),(1452,1121529913046163637),(1453,869295894964723857),(1454,869296444452053046),(1455,999912930018713742),(1456,5829873742162616893457),(1458,67103352950434546278785162),(1459,4827785482278861670450123736801302),(1460,132506990272685),(1461,105565130162332),(1462,105565130203292),(1463,873796744135131270),(1464,8966135548799832473746),(1465,1008885488952279119),(1466,133605831139506),(1467,133605831139509),(1468,8966135551548611543186),(1469,71939609536631984769859759),(1470,71938244391981243870298246),(1471,968376734960574611),(1472,7932816107608877383704),(1473,1040455773166624934),(1474,999887088877944971),(1475,69823878766432928203858114),(1476,6288294749438710112992674367979542),(1477,15369437304),(1479,116009148244110),(1480,599230082293228958457462407307),(1481,963870386017198219),(1482,1089992620221554834),(1483,4340948218881719101721666196332686),(1484,8486511180284925698087),(1485,1049465171377447046),(1486,1035947225669755014),(1487,837748703112060986),(1488,1008919579114479680),(1489,927828394320977935),(1490,1008919575893254240),(1491,12617969311018801094687),(1492,279805581116675472230868787222),(1493,106114214731921),(1494,8191196629828961018006),(1495,7600896314770914394139),(1497,15033909344),(1498,12987070831177165439005),(1499,26296202859679909463449614),(1500,927828392241012766),(1501,1080981572138311766),(1502,569521333742904006832356163752),(1503,8412584591307564245127),(1504,564559297937638673671957897362),(1505,6862981525172779073674),(1507,102816283967647),(1508,869291496448450713),(1509,87971601784979),(1510,55012618834602977764950150),(1511,71939498793112749145948328),(1515,7637672708777528352904),(1516,810742502202261534),(1517,711647913545687070),(1519,824256600088977543),(1521,1085464278964977830),(1523,1008919579114733632),(1524,7084391984856363483200),(1525,102816283992218),(1526,1071958978312134825),(1527,999886538719502471),(1528,968374537145409671),(1529,1117024657036926993),(1530,833262149740863630),(1531,8264857502583775559738),(1532,8855094756801476419601),(1533,9003105614084372316335),(1534,8191322730618527391891),(1535,68917073752784360724512928),(1536,788217355763310608),(1537,131955220938849),(1538,999914579822854282),(1539,8191142586083341156487),(1540,8191322738864864575623),(1541,9187505475537685807239),(1543,1116971880478941263),(1544,16175194339),(1545,7600878270131204579382),(1546,8191327246312849276982),(1547,55617118610871343442477204),(1548,1080987065535692879),(1549,1080987069696835680),(1551,963883579619418198),(1552,131956429406352),(1554,113256811995153),(1555,1121502421899878560),(1556,131951059804239),(1557,549710667370013839713662861458),(1559,8781442908838773792903),(1560,6494042137350181625991),(1562,1071953480082710663),(1565,1117026313418735794),(1566,616567288431679170616388649127),(1567,123709958062113),(1568,1013431425616298014),(1569,1013431976446140561),(1570,1121528814205984944),(1571,711647912471945246),(1572,927828394321387550),(1573,1121528814339752105),(1574,1085498367650685097),(1575,12483543070),(1576,9187550532427431927977),(1577,1013431976714576025),(1578,1121502422369714342),(1579,1117015867252736089),(1580,7896134288640320413774),(1581,1103483076057931942),(1584,1008889886528970839),(1585,1071953480082833547),(1587,869287097663725598),(1588,68917073752778312739192985),(1589,1071984816164249742),(1590,4827745858525349602308329156198534),(1591,1121502422503882858),(1592,837756402579759239),(1593,8560298174177856389209),(1594,71939461899624601726845095),(1595,15503966383),(1596,122059884806237),(1597,7121262966551994310710),(1598,15100805277),(1599,564568668182836499153134264473),(1601,716156463526002742),(1602,1013431976714297489),(1603,1008925627905581208),(1606,113259362353249),(1610,1035941172315086919),(1611,101167352160406),(1612,101167351849095),(1613,8191178615430451536019),(1615,7084252339176946802713),(1617,1949855),(1618,8191178615430451511449),(1619,1090001967278514374),(1620,9003105614086855344295),(1621,136904768422069),(1622,999912928475013255),(1623,39549157744366023161490262293113553030),(1624,71939498851661743459262606),(1626,130855776403595),(1627,15503990959),(1628,123709823729818),(1629,71939498851665591682850984),(1630,9150679559526753444023),(1631,74962366757984531475931303),(1632,68917073748281861346967709),(1633,73450729886136926427553966),(1635,124806650757288),(1636,8412557571359201657000),(1637,564559297457987292910505246854),(1638,8412526040113757872262),(1639,15235530927),(1640,15101190319),(1641,1094496769738989703),(1642,123615100178952994481725446),(1643,123709152641178),(1649,1094477526137757831),(1650,68915671629080378624761991),(1651,68916963067816319242567830),(1652,75263934283211826116313222),(1653,1040432681274720431),(1654,1294366),(1655,616567288468406001388272124073),(1656,1085498367583584425),(1657,1085498367583723689),(1658,7600770183740147687454),(1659,9187568546823726858409),(1660,1013416031379914905),(1661,1013416030842986649),(1662,1094498966815826101),(1663,122608969900166),(1664,98967590600810),(1665,824254950418882710),(1669,73449364818067722708861100),(1670,927840490828922958),(1671,102266662387880),(1673,963870386016215063),(1675,684626314707345437),(1676,7896044219949998620695),(1677,1008885483583037465),(1678,255032272593907155633241767950),(1679,1094500068206264470),(1680,11437373169657520111647),(1681,8191075032088930541703),(1682,1855545173246074912),(1683,1441187618577702937),(1684,1121523315305357481),(1685,23878056036510077672480790),(1686,123160268374094),(1688,1008928918520389655),(1689,16711983320),(1690,16644989123),(1691,1099011913835569335),(1692,1076485117055426698),(1693,123708548309145),(1694,8781442908838773768327),(1695,1013416029702013070),(1697,75264044999740253321838752),(1699,8301877102517555536017),(1700,932347937874485393),(1701,8191075032089131950227),(1703,8191142586633432547473),(1704,7895909093815544946774),(1705,10551893420373096783898),(1706,8191075032089131884683),(1707,1121530463808970936),(1708,1121530462734844057),(1709,7895909072372517560347),(1710,564568668182714883271296229521),(1711,1080981564823355471),(1712,8191318186330660544543),(1713,5903674262249740066958),(1715,1071953480082833423),(1716,792729753094307879),(1717,123709957603485),(1718,963883577538953233),(1719,1121529912375124149),(1720,14362820694),(1721,68917073752787109503582361),(1724,123709823795354),(1725,1121528814339956912),(1726,75264044999740252650471581),(1727,87421510402190),(1730,7896026205551489368087),(1731,123709823656095),(1732,9150679559526484951190),(1733,616567288431679170616388640935),(1734,1612380482799722566),(1735,12282405030),(1736,73146875104243433854066857),(1737,1013431976714248337),(1740,7895909072372920229905),(1741,616566985941803192001534238888),(1743,2031736),(1744,1441218405574565920),(1748,37783396393906147640672288),(1757,26296534901072136723750926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574599,get4 s2574599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa62998b610e61 0xef414dc29b0189 0x85c1ea82ab16a6 0x75469543398706) (w 0x101643c87b50f2e 0x192c411808d0f49 0x192c0da87a4882f 0xaf434d866b01d6)) (q (w 0x3e408a8405082e 0xf0c6c7824b192e 0xf5415582d90672 0x1a41c187d9042e) (w 0x9fc601827f0002 0xa6a05dc0bb01d7 0x85c5a983b3076a 0xb8c3a141b58706))) (q (q (w 0x6d4601427f90f6 0x403480eb0176 0x225408e858c8177 0x1442ff83b31106) (w 0xe0c32883d5076a 0x3ae1d9889480a3 0x209c02883030612 0x14644c80010c96)) (q (w 0x2e920dac0bb1765 0xa6e00083d5042e 0x85c5a9830101d5 0x226c0da829b16e6) (w 0xe0c05d887100a2 0x112a000c00100d2 0x11c43ab40518c92 0x2ee44088cb00d3)))) (q (q (q (w 0x1e42075c6510c8d 0x356c41241b583a2 0x62a780008537 0xce60f081db0ec5) (w 0x10160f081f30eb5 0x105e0ed81d50eb1 0x105c3ad81e70ef5 0x11063758b4e882f)) (q (w 0x354a225c46d10f1 0x138c43f429b8536 0x1136470846d0ece 0x345c3ac81f10e5d) (w 0x12b62a6886e893f 0x12e63bc880f0f79 0x13862ac854d18ad 0x12b42a6829b0f59))) (q (q (w 0x15346a888928537 0xa6e2a7829a89f7 0x13ec2ae86f50d0e 0x1e9440787608a1f) (w 0x1bd434384b90c8a 0x1d9c5d78a1a8a2b 0x1454013854f0a33 0x138428786f50d0e)) (q (w 0x14562ac82b50002 0x14c4369880f0eb1 0x156415a80010972 0x1636298879c8a67) (w 0x231429886450f09 0x14c444045cd8a76 0x17342ae45d18f1a 0x175e03f81b28b9b))))) (q (q (q (q (w 0x176e46585310f31 0x17762ae85d108da 0x224a2f8c54f1805 0x23422f9c77909b6) (w 0x190c3b8458d8b1a 0x1d9c07f84ac8bef 0x12b60d881af011a 0x126c00680e115c1)) (q (w 0x141c097870b07e6 0x2a0431c85b9097a 0xd241af8a5b14fe 0x17442ae44bd8676) (w 0x17f42ee461b98b2 0x136c6af45dd8ca2 0x23a408346238ee6 0x186c2fe8622820f))) (q (q (w 0xad400086510a9a 0x1d822eec5dd0ab2 0x1464407875902ce 0x1a1c14d8c4f095a) (w 0xad400085dd0dea 0xacc15583bf0ab2 0x44c184bd018a 0x1e120b3c559056a)) (q (w 0x184402888370a62 0x1574257812f01ca 0xad400084e10a1e 0xd7c53f85150ab2) (w 0x1461de833b0692 0x428a84e10b99 0x343c1df8559056a 0x153c0b380510537)))) (q (q (q (w 0x28bc32088aa80a3 0x59e3f58cc70b06 0x1441d983b5018a 0x12f6320886280a3) (w 0xed43f58cc7197a 0x1441bd83850536 0xefc0ed876c80a3 0x14420b83bd18ce)) (q (w 0x1462ac82b50002 0xa6e1838211184d 0xa6c32886470be1 0x1114291429b80a2) (w 0x1a0436e84b308fe 0x2e8c4b580f90366 0x17040ca821106c2 0x17fc1ea82810b6e))) (q (q (w 0xe0412086510612 0x13842ae852700a2 0x156415a80010536 0xc1c10883d48537) (w 0x143c14d85f08a1f 0xafa14dc0510702 0x34641b0824b074e 0x1a1c0d981b101f2)) (q (w 0x414d86f50cda 0x2e8c1db8559056a 0x153402883810a1e 0x1441c0850f1892) (w 0x2afc58f429b8a9e 0xe0411f827b050e 0x11b407585da857f 0x1742075c61b0aba)))))) (q (q (q (q (q (w 0x22021d3c4fb0a66 0x162a25cc8930972 0x15b432782b90bde 0x184c43b86150522) (w 0x92c12e8af50762 0x12cc55f832108fe 0x21bc43d887d01fe 0x362c1b042b98ece)) (q (w 0x6cc19080f919ee 0x190415c808d1192 0x58432383a70972 0x1cac37d8727095a) (w 0x1bac376866d0d0e 0x432880eb0dea 0x33b41c08241056a 0x8f411f829b0786))) (q (q (w 0x3ae2a6855900a2 0x31cc62c85bf0c45 0xad4000854d01d6 0x153c2ac80510702) (w 0x2afc07c860481d7 0x16ac14085b706c2 0x176c1c086511542 0xb2434088e50dba)) (q (w 0x11b427d858d074e 0xa6c1e1861b0aba 0x1534028823d047e 0xad400080eb09c2) (w 0x203c3ba40eb8ab2 0x21e44648321111e 0x12e41c086430c82 0x1a1c25681610a9a)))) (q (q (q (w 0xf0c67680eb0dea 0x14411e823f0536 0x3ae2ac82b50002 0xa6e2ac844d0ab9) (w 0x1d6a075c54f01d5 0x1cb215cc1df03e2 0xae615c873103b6 0xe0407584170a1e)) (q (w 0x156415a800100a2 0x11b40ba888080a3 0x154402840eb8bea 0x99c0974051918e) (w 0x5d652d835d06be 0x2312164cb8b0261 0x4a1d3c4c10a76 0xed40ba859b14ca))) (q (q (w 0x260c1908abf15ce 0x2a320bac653070a 0xd7c097800d01c2 0x542226c32119c6) (w 0xa450044ad88da 0x30ec1da8cc68973 0xc84270c3b30983 0x4e425783a702ea)) (q (w 0x125415a83c700a2 0x20b432588b489f7 0x4e415a844c8a2b 0xe9c27d8381095e) (w 0x18c456f44fb892a 0xcf457e841307ea 0xfcc27845198b06 0x88428c86270aea))))) (q (q (q (q (w 0x4c450283bf020e 0x35c457b84870b06 0x15bc2ac8a5b0636 0x23b414d410790ca) (w 0x14740b08527035e 0x14ce2cd86128a33 0x16441d2453b98aa 0x1fd42cb88d2874b)) (q (w 0xd842cf84ce8b1b 0xd6c25f85a48b3f 0xe9457b858d0c62 0xd721adc4870a76) (w 0x146429245338a66 0x84425185428a33 0x284a251c5591806 0x128c46984030b32))) (q (q (w 0x146421a806509e2 0xc6c0988b6f140a 0x3e41ad8d350a66 0x121c54889790b3e) (w 0xad432985ed1776 0x2462251c3c700a2 0x1294209453b9682 0x13c22c6c90d07e2)) (q (w 0x166648683f30952 0x76c27d81070945 0xad41e380510272 0x121c2c68af6820f) (w 0x144432856f1ae2 0x128e1c28d35078e 0x100c03285890a15 0x347c26784c90fe2)))) (q (q (q (w 0x15bc19183571522 0x25e42cc860d0c22 0xe142518bbb090e 0xf1c0288559020e) (w 0x307a083c4fb0272 0x6540d1851f090e 0xc241ea83c3154e 0x6561c0823d047e)) (q (w 0x14427d81071776 0x143c5d74357878e 0x6cc0d7808d1746 0x149c14d86f50d0e) (w 0x34d45b780650a3e 0x14cc07c835b0a32 0x194c2f68a910b3e 0x1442438381056a))) (q (q (w 0x41c0ca8357078e 0x76c09c83c700a2 0xc04065410789f6 0x88402c805d0096) (w 0x14740cb818b18e2 0x276202cc48713a2 0x2bf402c818b87be 0x4c45028323067a)) (q (w 0x2ddc243897916ea 0x234c22a851c80b3 0x6562438b4110b2 0x65448c838500b1) (w 0x121c32989390ade 0x8fc1e140598ab2 0x67c28e4197847a 0x65c0c5848713a2))))))) (q (q (q (q (q (q (w 0x15bc0ca8919067a 0x121c4bc86531272 0x41c6b880590702 0x13ec09c83c700a2) (w 0x41e04a846080b3 0x62e11f8cbf14bd 0x296a0cac37b1a15 0xc841c2817506b6)) (q (w 0xc841d984c10ca6 0x65e2cd856e82eb 0xd7c5008385197a 0x194c0ba819f8642) (w 0x2874243844c82eb 0xe0452f825d0ade 0xad402c832102ea 0x16609c83c700a2))) (q (q (w 0x2a8a0bac4bd0fd5 0xed45de4221877e 0x125214dc3851306 0x10a4567405980b2) (w 0xc6458f85c907e2 0x33ba191c38514b6 0x13321abc381047e 0x24665435b880e)) (q (w 0x17b2201c00f0492 0x164676444d856a 0x11561ab829a80b3 0x128e3b086450ef1) (w 0x283225ec47b0ead 0x1d3a25fc031097e 0x16cc3fa44c1819a 0x260c61e832a8993)))) (q (q (q (w 0x13362fb87788657 0x3c590405980b2 0x194c1da83b30a66 0x974190835f1716) (w 0xe0c24a84fb957e 0xf1c02883a700b2 0x5243fa818a8a17 0x330c1af828107aa)) (q (w 0xad41908abf15ce 0xe9c02c83830a16 0x270c312851e8a1f 0xeac0a4811d0c76) (w 0x30f41ea8c5506c2 0x2614191823f057e 0x14415a898308aa 0x1b541d38383078e))) (q (q (w 0xc8e28580590a1e 0x194c1d9859b1875 0x125422ac321157e 0xc8c31480590706) (w 0x142e1e38051074e 0x1386190818b09c1 0xad4190818b15cd 0xe0c28583230c52)) (q (w 0x16624a83a700b2 0xa92113c795044d 0x222a191c3df086e 0x2445c2438398c2) (w 0x143e09287068a17 0x141c1f789950c01 0x315466185bf1286 0x4541c2829b076a))))) (q (q (q (q (w 0x67c61d88610252 0x194c43283b31822 0xa34216419f8642 0x10b62a68cd28537) (w 0x2e0228cc2b50e6d 0x15fc57c4533822e 0x16362a28d308b13 0x16d21a5c34b0fc5)) (q (w 0x152c64245998bc2 0x16d60fb8d628b3f 0x35520c9c5eb0325 0x154428545b783f2) (w 0x17061f587208a17 0x366a2e6c5e916f5 0x15cc63a45d18b7e 0x17761058d5c8bb7))) (q (q (w 0x2bc2114c1dd0451 0xe1458f45ef91ea 0x17de4c18c3c8be3 0x247a302c9831b15) (w 0x7ec518461b8aaa 0x188e0308b9083f7 0x1641d3819f0929 0xad42ac83c700a2)) (q (w 0x189622d85ec833f 0xfa421182a500ce 0x13ec57a861f0a0e 0x2afc67186291286) (w 0x194c19083b50762 0x11542b78c3a87d3 0x6ec0db83b307d2 0xc84100835f1516)))) (q (q (q (w 0x47c11741b787a6 0x6dc24a43e9824a 0xad42ac83c700a2 0x67e02c83a7033e) (w 0x188c1f482310761 0x71c0e28b150052 0xe9c0cf818511ea 0x6de1e3805100b2)) (q (w 0x18a427d8cc307a9 0x14415a81b709c2 0x1460cf83a7078e 0xc840cac3b50329) (w 0x1461d38051036e 0x1254190819506bd 0x1641d380510252 0x166191852080a3))) (q (q (w 0x1ea094c4871539 0x33d43d9419f80a2 0xc8e2e78756836f 0x108e24a84e1074d) (w 0x1f5222ac3e10c19 0x75c39744e18b6e 0x173e514875a89f7 0x188e3de81cf0f3d)) (q (w 0x191e6c9853718d1 0x13ee2e781cf09f5 0x3c009822d18a9 0xafc12482c90012) (w 0xe144c186290766 0xf5c42942bf8556 0x222c26f877087af 0x17a44bb85cc8c93)))))) (q (q (q (q (q (w 0x6d43d7464f84c6 0x224a0dac2a90e8e 0x1e42154c8a109b2 0x11c43a7465d839e) (w 0x199619084948cbf 0x1472342c23f1b21 0x2fe42554689890e 0xe0417a85cc8d2b)) (q (w 0x1a6e15989928b9b 0x296a342c3810d09 0x78c398469f8ff2 0x13ee27d85cf0ef6) (w 0x1db411381cf17b1 0xf522e7c4fb0602 0x1445d946a385ea 0xa5442446b98fb2))) (q (q (w 0xce420287a68d7b 0x7c60f8873c8d83 0x68606781a10195 0x15cc5fd83491875) (w 0x2802364cd350642 0x2532369c32113ea 0x5e42f746d583fe 0x1bee4f98b7c8ddb)) (q (w 0xc842bbc2990aed 0x1c2e261845a8e07 0x7543c3817307d9 0x26821f6cbe90f4e) (w 0x349238ac3b10522 0x1c860d7871d8cfa 0x1c9e0c081770ef5 0x1cce0be816f0dcd)))) (q (q (q (w 0x1bba34bc6970799 0x1494290847f0a4e 0x7c60f887628ddf 0x1cde078820b02a9) (w 0x118a1ecc3d90f4d 0x7843bd44638bd6 0x1aca1ecc3d903da 0xfb40b9874b83c2)) (q (w 0x1d2c3e4417387b2 0x1d4605189088e97 0xb423b0c06711b9 0x258421c477384aa) (w 0x3a4309477592b6 0x7cc39640e981ce 0x109c4b7477d83ea 0x6040f687328f27))) (q (q (w 0x5dc0b943ed87da 0x7ac39e417387b2 0x291203ec07d0f0e 0xc422d41778bc6) (w 0x1e6621984f68e67 0xb5416b82830d79 0x1e7628d845a8d7b 0x1bea3d2c1831485)) (q (w 0x147237dc5eb015e 0xf7426247c1886a 0x15fc58047c787c2 0x6242904445888a) (w 0xf7c3cc4435886a 0x2d941198b8287bf 0x13c2203c4071616 0xd2c6c247998f82))))) (q (q (q (q (w 0x1f06288845a8697 0x1c1a3e5c1e90e59 0x7bc3974707824e 0x48458247d183ca) (w 0x1f2e3e587588fc3 0x26aa3f1cb930395 0xab403b47e58226 0x1fde0f780168fe3)) (q (w 0x1fe646987c7170d 0x2882400c5811605 0x60450348058532 0x5741a180f69017) (w 0x1f443e5481f82ae 0x208e3cd88028f97 0x1cbe0ee81d30e5d 0x2282412cbdb0f6d))) (q (q (w 0x346c3d74827991a 0x211215cc2b90ed6 0x1f52415c89903c2 0x1d0a416c6cd08da) (w 0x1d0e438883b03ea 0x1ed2418c1f50e9d 0x11b446548339056 0x1d8c0e787a6906b)) (q (w 0x7643ac484f8f0e 0x21140f9877090a7 0x21d60ec883890c7 0x21de69380fd11b5) (w 0x1d1a418c8311131 0x1df63be876b03de 0x183243ecd3313d9 0x35f22c9c6370b26)))) (q (q (q (w 0x27bc6134889842a 0x11b44504891872a 0x2eac1de87ea914f 0x214e0e988529153) (w 0x1a8a455c21116e5 0x218c44c46a38726 0x1e440e987ae90c7 0xb521ecc3d9107e)) (q (w 0xbfc2cc48ad85fe 0x1df40f8883e8b33 0x22be3c483ce83e3 0x1cb245bc307184d) (w 0x7940f4875d1016 0x1c9c50387d09173 0x6b445c87590dce 0x1d6c0f2877a8e4f))) (q (q (w 0x72404b87ca8fa3 0x2dfc2a38727024e 0x213c42987d08e4f 0x213e27785688fa3) (w 0x214e3a682510e71 0x33c245cca7d1855 0x9945a148c18bc2 0x233e483877e9193)) (q (w 0x23660b78555131d 0x168a46dc5b70eb9 0x31422d1c5e904b2 0x7e460148dd8bd2) (w 0x23a607e87fa91c3 0x2202475c299045d 0x81c2b448a7914e 0x1dec0f48730840f)))))))) (q (q (q (q (q (q (q (w 0x20340f087a28ef7 0x300c1028c1891e7 0x23e610289ad040a 0x8ba397c72f0ef5) (w 0x48e1b18bf10246 0x11523bdc5bf1631 0xd2c3d1445587c6 0x16041ef434b9a26)) (q (w 0x151427685e3082a 0xb241da8326882b 0xc6c16443278676 0x2426046897091fb) (w 0x12da1cdc39b0c01 0x279c2b14601926a 0x9b6015826c921b 0x247e5f18b5705a5))) (q (q (w 0x2452492c0810365 0x18ea49cc08105d6 0x81a4acc37f18b6 0x15c42d442078a96) (w 0x16a62a3884e8ae3 0x6ca427c5e51689 0x256e03f82bb8576 0x25ae002800d025d)) (q (w 0xfdc230c54f08c1 0x125c06986c292ef 0x25e62f085de8d87 0x712157ca7b055e) (w 0xd6a4c2c16f03f2 0x34c0d7435b8aa6 0x159a069c0fb027a 0x6740ab40fb93ce)))) (q (q (q (w 0x31fc2b3419d8aca 0x6ac0a980d0930f 0x12e215804a82a7 0xc5e30e86a7062d) (w 0xcde365841d066d 0x235a20ec2010389 0x7f45d6461d85c6 0x235e0c285208d4f)) (q (w 0x34dc2b983450d79 0x1cac2594345943a 0x264e15880d0931f 0x8c24cac0930e49) (w 0xec20c9c193014e 0xd7c4d0c31f01c2 0x394602431f863e 0x3a4d4c1871347))) (q (q (w 0x26ae14c89bf1382 0xf144d6c1a30a41 0x1ee630a87b89363 0x48609381210f91) (w 0x2dac5b6823d1799 0x264e1558992936f 0x32ba4e0cc350395 0x21224e1c00f0012)) (q (w 0x18ec1a0828b054e 0xe641c888489397 0x208e3c488228723 0x20ea43bc1d910ed) (w 0x3fc25942238446 0x76452449d989be 0xf2c0e9878c93d7 0x318c05949ed8776))))) (q (q (q (q (w 0x20f24c0c98104aa 0x27be1d983b91b32 0x17724facb511975 0x1b544904a058a96) (w 0x28140008bef0b6e 0x248236ac88710aa 0x152c50a8bef1016 0x35c2405c8830f5a)) (q (w 0x1dc0684a058766 0x14241448a07141b 0x309c0e787ad0a96 0xedc3c781e71106) (w 0xc1c1ea83930ed2 0x35c41da8a050fa6 0x25c0634a13839a 0x6040be80771242))) (q (q (w 0x1eb42a585091426 0x1da40f381cf1106 0xedc1c982890f1e 0x1f4c1838c2707aa) (w 0x7346b883b5140a 0x74c4058768818f 0x20f46b881e503da 0x233c447417d818e)) (q (w 0x25c42a88930c82 0x35c46a38b4d140e 0xa82144c17d0f1e 0x15146b042a18a82) (w 0x31c41e82890f5a 0x5f43c78d7102f6 0x24841dc89aa8513 0x19440e085b50226)))) (q (q (q (w 0x1b540b7816b013a 0x7cc0f087690f5a 0x5f43c782891106 0x221c0638d71107a) (w 0xedc6b840c7839a 0x7ac0bec78f02d7 0x220c3a281f5107a 0x271c2b341c1818e)) (q (w 0x15a40c681c1039a 0x20f2144c1c1039a 0x152c3d681dd02d6 0x70406387450512) (w 0x1f4c1c9803c82d7 0x1eb46b889ef076a 0x1e3c0f481d1107a 0x31c3a281cd02d6))) (q (q (w 0x5bc6918b4c807b 0x75c3d68d710a96 0x78c3c781cd0382 0x31c3a2803d0ed2) (w 0x71c0528d6c807b 0x24841848181111a 0x1eb43b4894d19f6 0x1e3c3e981d103c6)) (q (w 0x35c41db89ef076a 0x7040638745039a 0x7440be403d807a 0x1d1401e854b0f5a) (w 0x261a01ec1c1018e 0x1da43c787ad0a96 0x20f40f781e903ba 0x31c3a281c1007a)))))) (q (q (q (q (q (w 0xf64438855039a 0x342063c5450bb9 0xd04655416b8506 0xa7454487e282fb) (w 0xa261c7837c8383 0x21bec0010a0d 0x9b4168438f8a8a 0xac137426d85a6)) (q (w 0x19b43578b8884df 0x19062a580008b6b 0x261a336c4ff148d 0x15bc5ac46d5841e) (w 0xc7460885788e8b 0x153c2f384588af3 0x134c26b86ca88b3 0x1ad438b87fc89a7))) (q (q (w 0x119e235846689af 0xca624484870651 0x2522235c1fd18f9 0x294223cc47508f2) (w 0x137c4b8448993ce 0x2c842b78a1c8ed3 0x1e3e14c8abf04c6 0xc4611c82370621)) (q (w 0x147a19cc339107d 0xacc22447ad8aea 0xe1415f83d48fa7 0x1f8e3288cba857f) (w 0x32a3fec4290b91 0x18040d7480b9416 0x118c0b0847f07ee 0x1da231c5210a3a)))) (q (q (q (w 0x15e06780d100ae 0x340c387a11809 0x1e860c28d4e8a3b 0x20f61b681d9162d) (w 0x5540ac842b13a9 0x58438e81b090ab 0x2a4a38ac2e10e2a 0x3f44dc471d8e56)) (q (w 0x223610b80d0910f 0x1806085860105d1 0x223e29088ef0a49 0x24e214dc29b0195) (w 0x356409748ef83ba 0x144228492189da 0xbcc09844518fb2 0x42a6812e9273))) (q (q (w 0x2cea4d5c545130f 0x76419c49c78aa2 0xce6360876b0f5e 0x224c3bc8c951211) (w 0x113c45087bd0be6 0x2b1c564812e8d83 0x26962a889a49213 0x275646582e11099)) (q (w 0x114a490c9210c75 0x162229c7fb0da2 0x1dca02cc0050312 0xc84328817505ea) (w 0xed41d484510632 0xecc12a80c48633 0x240c0468d2c88a3 0x1444c3831f0522))))) (q (q (q (q (w 0x7340de87d919da 0xecc062827b07aa 0x92c53f83b508a2 0xc641af80f906ba) (w 0x9041238166818b 0x5d2062c0c5076a 0x15f42c18245145e 0x59e062838106f6)) (q (w 0x6f61c083d10fc5 0xdec44a80510f7d 0x59c0de83b50702 0x23b45da40c5818a) (w 0x6f606283a682cf 0x25fa180c30107a9 0xe2459643199746 0x9f41a08848863f))) (q (q (w 0xb761bf82dc86f7 0xdfe10e82fb07a9 0xf4626d81010969 0x114603389b1038d) (w 0x226c46a897f0f5d 0x82418c87aa8afb 0x9fe0e6887104fe 0x29b218cc20919d1)) (q (w 0x35bc1448c550852 0x67c3ec42898636 0x1b461d98ccc833f 0x19941ae825504c2) (w 0x260c0cf8773876a 0x67e1d38423070a 0x108c1c289830ee5 0x1c240cf4773874e)))) (q (q (q (w 0x1efe3328c548e13 0x17da3f1c665074d 0x3e413f85e70766 0x156438487e306be) (w 0x8741c287730fb2 0x1efc125819f057e 0x1dfa13fc3a70846 0x13b418c896b01c2)) (q (w 0x338c1da835f1286 0x8243df827f0642 0x108c1c282bf0c7e 0x9fe1d3819f0ee6) (w 0x9fc384c5e3166d 0x194c2af80c48ee7 0xafc1c289430ee6 0x1dce1d383b50f7e))) (q (q (w 0x33943b983570da1 0xe144c187bf076a 0x9fe211827f074e 0x23ea1abc7090ca5) (w 0xc450046d18ec2 0xac25c47098066 0x12e615389a08057 0x25aa3b0c4df11cd)) (q (w 0x331c4a8477380c6 0x280c153837b11ab 0x23b61a0827d0642 0x8bc11983e11439) (w 0x12e469c8a1c91f7 0x254600689a101ca 0xc841af88ed06c5 0x15cc2cd86d291db))))))) (q (q (q (q (q (q (w 0x25441b188ed01d2 0x194a369c321000e 0x65e1908363032e 0x1c244a8c79d1439) (w 0x99c2f6896b8056 0xc841b188ed0ca6 0x194c36983570e26 0x28741f0836311da)) (q (w 0x1f3a0cbc321032e 0x23b40cb82610bd6 0x65e329832106c6 0x27b43e7836519c5) (w 0x74c0d7867d0d6a 0x58441d878d0f56 0x90c19083bb0c32 0x15bc4b5436384fe))) (q (q (w 0x19402e870a8e27 0xe2c3898239025e 0x296c50e8cbd07c2 0xd8c2f585e70ade) (w 0x186411e80f90da6 0x9fc12183210776 0x90c1dd8619030a 0x9aa1b1c32104fe)) (q (w 0x363c22a8bfb1952 0x1142135c23f0692 0x280c47d8a0300be 0x1b4c13f83c502de) (w 0x65c092826b06c6 0x33a228c3210ca6 0x74c48a801700f2 0xb8411481470296)))) (q (q (q (w 0x1f6418882a50dce 0x28742f583e102f6 0x1b3435982330956 0x4bc07c827f0f92) (w 0xd5c0cb81890da6 0x1892188c65308a2 0x15bc50e84c30e06 0x194c1ab806500ba)) (q (w 0x1f62032c1970622 0x1d742f581d90e42 0x1f2436686b30956 0x584188811d00ca) (w 0x194c369835704fe 0x196228819701f2 0x57a08ec70b025d 0x28244b6853d1212))) (q (q (w 0x2afc02c824f0aea 0x212408e83871362 0x17b450e860f0b06 0x19c00882990ade) (w 0x19450188fb00be 0x65c1b186d304fe 0x194c135845106ae 0x1dcc50140598642)) (q (w 0x76433e81af02c2 0xe1c1e487670d6a 0xb8412e8abf06ca 0x20ec68687ab0956) (w 0x17a42f387d910f6 0xc8413f826b00b2 0x65c1b180f90da6 0x16622883570ca6))))) (q (q (q (q (w 0x1cac47387b913b1 0xf2443f86b509be 0x21bc170838903b2 0x20ec68687ab0ece) (w 0x1961b2827f10f6 0x179c2b789511519 0x1c2400287d900ca 0x21fa032cce30056)) (q (w 0x18541c481d90ec2 0x34343d5876710de 0xad42f58bfb0fde 0x4ac1b2834100ca) (w 0x1640058ce30232 0xc8413f836308a2 0x1660cb865306ae 0x7943da8ca50ee1))) (q (q (w 0x3132032c1cd03a6 0x9d208ec5e50b7e 0x10cc22d427586de 0xd361a689008623) (w 0x72a1abc66506b9 0x26740ae43638156 0xb842fd88be8793 0x194224869705b2)) (q (w 0x15444d540658a42 0x280c148806700ca 0x98c2ca81890fb2 0x15bc246823304d6) (w 0x338c1af824b0f2e 0xee44228a2f1a6e 0xecc1a483411b1e 0x28c2032c4950486)))) (q (q (q (w 0x4bc2a888d70346 0x9ae24a83c5090e 0x112644586490965 0x97455f838704d5) (w 0xeb447682a71a02 0x19c0068005092a 0x14842a8898688a3 0x11c49344559972)) (q (w 0x2b040d1826b0712 0x115450485750352 0x2294228856f0c1e 0x340424a88ed10be) (w 0x141538a8900ca 0xeb43bf8067001a 0xc7c2ba852288a3 0x114469b8a1d0ade))) (q (q (w 0xeb43bf8067092a 0xc7e03282a71a02 0x250c22a8561057d 0x297c1c0818b1132) (w 0x34033831f00a2 0x23b43bf8d01000a 0x19424a83ad054e 0x22c0cb418b8fb2)) (q (w 0x6bc0d880f9011a 0x74c1e586b50cfa 0x654422408b892a 0x1ed467183650116) (w 0x61c0c287970de6 0x5843ec817b0312 0x22e24a818b1406 0xd7c4d081890de5)))))) (q (q (q (q (q (w 0x62e1d6849519c6 0x2fd416782ab1a01 0x61c379802b04c2 0x12541d6818b0312) (w 0x11220c5c08b00ca 0x18543958d3708fe 0x19241e588e70d6a 0x2114461877103b2)) (q (w 0xe241c387b50246 0xfa41b2837b0702 0xa5414c878f1a02 0x62c4768a0301f2) (w 0x217c45284950116 0x12e414e406580ca 0x15bc11982631342 0x22e24a8b21143a))) (q (q (w 0x34dc22a850d0ca5 0x34663859b0692 0x19c24a82a7075a 0x48e12e808b0532) (w 0x183c67e85831091 0xa9c55f825d0246 0x48e24a8ce306be 0x228431e856108a9)) (q (w 0x3402883d514de 0x12546718abf0116 0x140c566418b8fb2 0x9ac22a81a31582) (w 0x3400883c514b2 0x2874127805f054e 0xa040c5824119fa 0x15bc307886115ce)))) (q (q (q (w 0xa6403381230d3e 0x338c1d68abf0116 0x194321849506be 0x48c0c48a028247) (w 0x338c55f835f0116 0x654426408b892a 0x286c33e86b50796 0x1e7c4498779039e)) (q (w 0x194321849519da 0x4940bd808b06ca 0x584176812b0232 0x190c24a8a031342) (w 0xe24364412380ca 0x1414e87eb1a7a 0xe1421141258056 0xa0c46a86bc8257))) (q (q (w 0xeb4091418b858a 0xa9c0c58124832b 0xac0ca83410efe 0x1943218495000a) (w 0xae091808b06b2 0x2122092c6d30ca5 0x263c35a418b91aa 0x19c13585b0832b)) (q (w 0x47c1f4855100be 0x121c097411f854e 0x19c29141b1891a 0x34dc1a285750efe) (w 0x19f40d980790362 0x33b40ec83cb0d6a 0x34d43bc884d023e 0x9041c483870702))))) (q (q (q (q (w 0xd041d682a70316 0x3e41ac81230056 0xd940328643092a 0x29dc360402b8116) (w 0x145c31a838b032e 0x183c6c48b750a26 0x74c3ec856f143a 0x33b4426826104ce)) (q (w 0x614095879f045a 0x21b40bd8189030e 0x280404580650c86 0xae24a802b11da) (w 0x764032ca970965 0x41c058408b81fe 0x41e525873a8163 0xc2a015c02b074d))) (q (q (w 0x74439e411f8a16 0x48e39787870f4e 0xad434682f50619 0x6142a88d4e8257) (w 0x78c676874f0317 0x34041c98771039e 0xed41d981cd0f2e 0x62c3ab4197876e)) (q (w 0x20843bc81e30c46 0xf540cb86430f3e 0xed41d981cd0256 0x142c3bf418b876e) (w 0x1d5c0d8c185032f 0x20843bc81e30c46 0x93e1db81cd0f3e 0x78c67681b10e9d)))) (q (q (q (w 0x34041c98771039e 0x73412786430f2e 0xe9c1db83b50766 0xec439a8d3e8363) (w 0x2264676824f830a 0xc1c3a781eb03a2 0x99e1d387971a02 0x744450824f0f79)) (q (w 0x1fac183875703d6 0xf5413386430f3e 0xed41db818b0362 0x62e1d381cd0766) (w 0x15140c287a1032d 0x7a445087bd0eae 0x65e0e681ed03a6 0x17c014817f046d))) (q (q (w 0x28c40e28a89015e 0x31c3ab41b18aa2 0x7640ee88a10ef2 0x1fac0d88ced03c2) (w 0x5ec1dc83bb0762 0x22cc42681970f3e 0x62c1d381cd10da 0x33b463e882a818f)) (q (w 0xeec1d88d010362 0xe9c0e6817b0772 0x62c063864310be 0x6c628586f2832f) (w 0x1514127cbcb17de 0x226467687710e9e 0x7b40e981e503d2 0x190c42281970f2e))))))))) (q (q (q (q (q (q (q (q (w 0x31e0c581cd018e 0x190c42681e11141 0x153c0bb418b9056 0x65e2a6868882ef) (w 0x33ca133c5550fc1 0x153c3d2426b8bc2 0xaae2f488c8853b 0xa82176c1f71a95)) (q (w 0x179c17242a18426 0xc362ab836285cb 0x1f4218fc9730f31 0x344d443458b9e) (w 0xd8e2c089e486b3 0x299a1bdc7c70825 0x154c20343818b42 0xe260e68726870f))) (q (q (w 0x270a1c5c5e5123d 0x151c5ff43ad8492 0x2c600280b087d3 0x118a203c5e31001) (w 0x34cc4e544138a9e 0x11562a687f888a3 0x2602231c545143d 0x13bc21644ab85ea)) (q (w 0x133c206856e8973 0x3e42a6848716ea 0x125452e81af119a 0x13d42164503818e) (w 0x14045da88988a1b 0xaac3a7453d89a2 0x54417082eb0fb2 0x104a2b0c2d91626)))) (q (q (q (w 0xb843ec859b815a 0xfe443c89f102a2 0x146c28984b707ee 0x22d4309847f0a2e) (w 0x42c29e85610ade 0xdbc461850d119a 0x1bac1e683cb06ca 0x1a0433e86dd0d6a)) (q (w 0x205443b87710a06 0x125442288c50f2e 0x5ec0b080c70056 0xe9c0c481870bb2) (w 0x27542cd87fe8a7b 0x12dc1fb8c9513e2 0x11fc28b851b0a26 0x31c24a856f0c26))) (q (q (w 0x176428186810dba 0x5841d38189030e 0x14f4321881b0216 0xb421f45618056) (w 0x17a43ab82d505d6 0x161416c82650556 0x27544b38ad884cb 0x161413287d905c2)) (q (w 0x61c2ec82d90ac2 0x190c42683a70312 0x153c3f942658a7a 0x233413283cc887f) (w 0x1ad442680c70a1a 0x190c40d85030cfa 0x61c2ec802b0a7a 0x12540b083a70312))))) (q (q (q (q (w 0x994693877884cb 0x140c33e86b5109a 0xac29e86431036 0xe9c0c481870bb2) (w 0x3684468426582c2 0x140c33e86b504ca 0x14f4321884d1036 0x17640b080c70056)) (q (w 0x9961d38189030e 0x137c2a2845d0ef1 0x234425784d10552 0x86c2ba85648a7b) (w 0x11b41fd45618a8a 0x36c1a985870b5e 0x1c1436b868b0902 0x124c36283e71292))) (q (q (w 0x36e20d855d0a5e 0x106e2b084a514dd 0xdcc3bc80db1142 0x1854315862d04f2) (w 0x12cc49b847f0c22 0x125430188d10a7a 0x23941328019018e 0xf5c33e86eb0cce)) (q (w 0x176428186810dba 0x42c0b08189030e 0xe9c0bd879f095e 0x287c05d40db9162) (w 0x258c31e84f70a6e 0x184c2b785911822 0x6240c385d90016 0x12542a286531166)))) (q (q (q (w 0x2e9a05dc3a704ca 0x2ec23f851314ae 0x176428186810dba 0x5841d38189030e) (w 0x302a05dc54501b6 0x176405d8279876a 0x22cc1d38189030e 0x1e0205dc26501b6)) (q (w 0x15bc6638b0f04d6 0x12541d3861315c6 0x54410b84bc8a5f 0x35bc3f5877b1122) (w 0x11fc5d384d10be6 0x2ec45083b50a5e 0x12bc132849501b6 0x176428186810dba))) (q (q (w 0x5841d38189030e 0x1ac426a83788177 0xf6c37b86f90d8a 0x34841a9858b065e) (w 0x21e42cd87d904a2 0x184c1fc851b0a26 0xfd42b788b50876 0x170c30f82710b76)) (q (w 0x18f431d8d010b56 0x12dc26884191ade 0x2c0638603174e 0xf5c37e8667078e) (w 0x58428186810dba 0x228c45284af0216 0x197a06dc4950c52 0x151427b8537143e)))))) (q (q (q (q (q (w 0x21e40a8846d1132 0x331c587826b1a52 0x11fc3098ae30ade 0x176400583b501b6) (w 0x22941d38189030e 0x99424a80bb0c86 0x22641c18bb481b7 0x99413c80da84e3)) (q (w 0x22940c481870bb2 0x36e1d380bb0c86 0x9e625986070c59 0xf6e1c9838d0011) (w 0x11fc4f486150c21 0x12bc24a84490ee2 0x158444c44199186 0x18b425ec4d109b2))) (q (q (w 0x2262297c8c30c2a 0x2e9c26884d91222 0x14f623f85170a26 0x125420c852f0c22) (w 0x230a20cc8c30216 0x106c44c44bd897a 0x14f430884bd176a 0x230c20c83730ee2)) (q (w 0x2ec321879701b6 0x19f447286dd0dd6 0x31c24a85030d02 0x61c2ec817b02c2) (w 0x2ee1d382650312 0x148c1f9854f1565 0xec42ba8a6f0a3e 0x239c6bc82a881b7)))) (q (q (q (w 0xdbc30a88d10aea 0x125430880db109a 0xac35283a7018e 0xcb430c40db91a2) (w 0x845578679031a 0x297417480d700a6 0xf2c4dd86b50cfa 0x42c1d1884d06de)) (q (w 0x151422e87e910d6 0xfcc4ec877887e7 0x2e9c25b84d10552 0x11721f9c10b095e) (w 0x368442644198a8a 0x137c3bc841b8832 0x117625784d10552 0x24943ab821914d5))) (q (q (w 0x176422384331102 0x13e44f384350a42 0x22cc085841b09fe 0x1e435f848d10da) (w 0xfcc371868705d2 0x234425780db08fe 0x125430183a70176 0x1514063802b0d4a)) (q (w 0xccc00d86788433 0xdcc3ee813f14e6 0x214200dc0530216 0x3484539862d003e) (w 0xa643ff401f80a6 0xe9c00c80890bb2 0x198c38883368837 0x58c295841b0cc2))))) (q (q (q (q (w 0x21341db83b10f3e 0x157421e801f06de 0x6c3bc82191142 0x2974174805308ba) (w 0x19d435786eb0e2e 0x1b8c39586bf0d0e 0x36c23f848d07e6 0x31c24a860311a2)) (q (w 0x2ec25783a70746 0x1fa4435802b0d4a 0x334465401b9162 0x1b2c23c84770eae) (w 0x58c2958cd50caa 0x1fa443583b70f3e 0x1e0200fc43d1162 0x19dc3ff85e50bd6))) (q (q (w 0xd9c33c8353056e 0x157400f884d079a 0x42c1d184950c06 0x2974174805310d6) (w 0xe9c01586a5018e 0x83c63e40db86ca 0x356420c86210c32 0xe9c06d88a10a02)) (q (w 0x6c01586a50176 0x17d206dc365092a 0x8742e98757017e 0x1dec44885ab02a2) (w 0x220205fc6430c7a 0x32e43ab8433124a 0x2fc27b8537143e 0x190c43688b30a8a)))) (q (q (q (w 0x1a3c20f813a817f 0x2fc4508a17031e 0x58c66a8661046a 0x245c1d9879f0fd6) (w 0xdb41b88369109a 0x19a437580db0ef2 0xe8c25986df0e56 0x22c43f4886b0216)) (q (w 0xba402986430036 0xec415380c714ba 0xe9c01586a50176 0x2fe357867506ca) (w 0x33541fa843b09a5 0x2b443cf87eb0b86 0x22cc43583b70766 0xa9c43688b10fd2))) (q (q (w 0x12bc2f984d10762 0x1d5c14681a081b7 0x188449286190fd6 0x17ac5fd863d1102) (w 0xd4c15b86770ffe 0xf341b382d90cf2 0xe8c30180db109a 0x1e4436886b0216)) (q (w 0xa9c52e82e900a6 0x4ee26883650762 0x18843f585c31219 0x22842a2863d0c76) (w 0x1abc05f84d10276 0x6c43688b3018e 0x1254242847f0c86 0x1a9405d83b1054e))))))) (q (q (q (q (q (q (w 0x2fe1b283a70056 0x279c64a84331971 0x1fac2e185bb07ea 0x22cc31e863b0c42) (w 0x104c3ff413b90da 0x2b0464a89d50866 0x170c2dd85bf07ea 0x186431e886d1166)) (q (w 0x40c1d882a70fd6 0x228406d884d079a 0x2e9c25b84d10276 0x42c1b280bf0dc6) (w 0x1e452e86430036 0x121423f80c705d2 0x2ec1d882a7092a 0x2fe1d3802b0d4a))) (q (q (w 0x10ec26a84dd0d95 0x170c10d83f50ef2 0x36c31e88911142 0x21b445888b309a2) (w 0xe8c48b879f19aa 0x1fac1ca87e910d6 0x21341d882a70766 0x11b423d808e81b7)) (q (w 0x22f40a888a104a2 0xa342dd85bf1236 0x228400f855c811f 0x1de4047863d0a02) (w 0x29cc33c8331027a 0x19d435786eb1a42 0x36c25986e30e56 0x58c1ca865b0ce2)))) (q (q (q (w 0xecc3cf80f70fd6 0x2fc1e5884d122e 0x21ac08583a30c06 0x14c321801b0fd2) (w 0x11fc0638a5d05d2 0xa9c24a8485091a 0xac35280bb0762 0x14c174401f874e)) (q (w 0x35c33e808f955e 0x42c1e589bb0d6a 0x213430c8877031a 0xd941c883950ef2) (w 0x31c0be863d0fd6 0x1fa4459886b0746 0xec415384d10036 0xe9c01586a50176))) (q (q (w 0x1dfc15585d8817f 0x26b44c540d7874e 0xe9c1d880d700ce 0x36c02285ee81b7) (w 0xe9c1d880d700ce 0x8741f7850681b7 0x34a41ea880b042e 0x1fac06d8619072a)) (q (w 0x17c153886d1166 0x1494290849d00b6 0xe9c1d880d700ce 0x22042f38b4681b7) (w 0xecc4268715011a 0x1f4c622815101b6 0x17c03387d90a42 0x12bc06380d70532))))) (q (q (q (q (w 0x1a9405d83b10036 0x233a06dc3a70056 0x3de003800d18ee 0x2ec24a886d01b6) (w 0x36e1d3802b0d4a 0x3de1d380f70929 0x168c2ec802d05a9 0xa642f488dd0bb6)) (q (w 0x9ac4654103874e 0x8a44ad884d05c6 0xa443f581030fb2 0xa64172823a8277) (w 0x8a447787ff1102 0xecc6ab884d02a2 0x3dc09d83410c42 0x31c24a80db0eae))) (q (q (w 0xa9c00d886d0216 0xac35280bb0762 0x23bc44040db874e 0x21343ab840b02a2) (w 0xbdc2d182f90bb2 0x3de1d3829905ea 0x23444085e70da1 0x31c3ec877f0576)) (q (w 0x2ec1d882910216 0xb641d3802b0d4a 0xffc2d140db81b6 0x36e63b80da8277) (w 0x641e680bf0329 0xb0c65885d9109a 0x42c0638299058a 0x184c246847f1166)))) (q (q (q (w 0x2d643f5828705b2 0x125400d80db0ade 0x1a9405d83b1054e 0x21320c6c3a70056) (w 0x256c34b8757060e 0xb640c687d904a2 0x22f4148810b018e 0x36c2b78b590fd6)) (q (w 0xec415384950036 0xe9c01586a50176 0x116c3c980ca831b 0x23403f88810eae) (w 0x1402d80671206 0x1f643bf8a8904a2 0xa9c08584af018e 0x22f41d383b10522))) (q (q (w 0xac35280bb01b6 0x1a1c00f418d831a 0x2b4635401f8d7e 0x2e9c64a80bf0bd6) (w 0x6400f86e3096e 0x1fac0c682990bb2 0x184c5ac847f091a 0x231408580db0ade)) (q (w 0xec415384950036 0xe9c01586a50176 0x168c5978450817f 0x2e9c1fb8c9509a2) (w 0x36e153810b096e 0x15bc66380f70205 0xe9c24a861315c6 0x7c37180da81ef)))))) (q (q (q (q (q (w 0x643bf80f708fe 0x42c24a8005000e 0xec4153801b118a 0xe9c01586a50176) (w 0x2a4a00fc0bf0a9e 0x1fec3bc86810dba 0x176414c87d90002 0xe9c24a847f091a)) (q (w 0x22042a288a10216 0x110429140db8a9e 0x1fec03385f30cfa 0x12bc3ec877f0002) (w 0x22042a288a10216 0x2fc00f80db0a9e 0x1a941d380bb0762 0x12b207bc0c70056))) (q (q (w 0x3dc2d18411157a 0x184c571856f198e 0x2284440801f01b6 0xa9c05f85450a9e) (w 0x12bc1d380c70762 0x6c01586a50176 0xb7c4ad401b892a 0x9442f388b4803f)) (q (w 0xa440338697168e 0x23443c83b10efe 0xe9c063891500f2 0xac352810b0176) (w 0x2fe15a801b0c86 0xdbc2f085df1185 0x1ad412883cb116a 0x1fec046867d1206)))) (q (q (q (w 0x1dfc148817710f2 0x2ec1d380c70762 0x190c01586a50216 0x54416c82b50036) (w 0x190c42280bf05c2 0x11fc66b40bf8036 0x1b745da84b31132 0x36e33e86eb0d02)) (q (w 0x136444c8cfb0c91 0x36c2688d291186 0x6cc4818251116a 0x25ba06dc10b095e) (w 0x179c065845b008a 0x36c0468879168e 0x16c033800f060e 0xecc148800500be))) (q (q (w 0xec43bf8797076a 0xe9c06380bf076e 0xac35280bb095e 0xad400d8643114a) (w 0x9ac1d984a6808b 0x21141288151116a 0xe9c00f89030c3a 0x1a0c34c88a50176)) (q (w 0x1143a7807f0366 0x1a94085801b0c86 0xe9c4e480c70056 0x7e01586a50176) (w 0x17fc5e785b30e89 0x17941b788c31896 0xbac35a81510796 0x6cc48a867d05b2))))) (q (q (q (q (w 0x1161d388a5092a 0x1ad433c867d14b9 0x230c1b783cb1376 0x1254301832d16b2) (w 0x190c42e810b0746 0x2fe2f58b1080b7 0x11404080db90f2 0xec415380c70216)) (q (w 0x1a9405d801f0fb2 0x6c32183a70056 0x11600d8643108a 0xd4c349836b04a5) (w 0x58c33c86611376 0x19f44968a5d00a6 0xb6448a83cd0d6a 0x12342ec80d70032))) (q (q (w 0xd241dc86110f2e 0xe8c0638603065a 0xa6442e87db0216 0xac35280bb0762) (w 0x211400f87d9074e 0x6c32180450e9e 0x226207bc4950b0a 0x30142a288c1095a)) (q (w 0x35c050848d10f2 0x212412c82f705aa 0x229424a85e901ee 0x2ec1d88299054e) (w 0x1f641d3802b0d4a 0x190c022874f003e 0xe40d040a18036 0x26411f82f70c32)))) (q (q (q (w 0x1254309848d0bb2 0xe61d383b10532 0x1e5c0b282751185 0x34041dc805b16b2) (w 0x12342ec80190072 0x1d3c050856f0c26 0x31c24a8845008a 0xa64153801b0c86)) (q (w 0xac35280bb0762 0xe600f87d9074e 0x309c1bf821704e1 0x31c24a8c3b18de) (w 0x1802022c12b0c86 0x34f202dc3f90102 0x112040c5eb015a 0x12dc3a7872b0dd6))) (q (q (w 0x20443c83f900b6 0x184c23f848d0bb2 0x31c24a856f116a 0x1e5c14c810b095e) (w 0x190c4528849076e 0xa9c1d9812b0036 0xac35280bb0762 0xe400f87d9074e)) (q (w 0x136469488c2808b 0x32dc44c8bb509a2 0x1e40d9867d0dd6 0x1142f4825905aa) (w 0xecc3cb88490256 0xec41538039076e 0x190c452801f0fb2 0x31c05d810b0036)))))))) (q (q (q (q (q (q (w 0x6e01586a5074e 0x2dd42b7854d18ed 0x19c3bf401f892a 0xe9c24a89d10762) (w 0x13b4537401f803e 0x19f43758bb51132 0x10b428184d1094a 0x5ec0c387970bb2)) (q (w 0x31c00f81610312 0x121c30886a5074e 0x1254015801b119a 0x1c6444c4039918a) (w 0x2b1c27288c30f36 0x12a422a84d109d2 0x99450c851f0a4e 0x153435280c70072))) (q (q (w 0x2dd42b783e312a6 0x233424386110c2a 0xe624a802b0036 0x13b443284ad1141) (w 0x22043bc89a711a2 0x1a0409a811b11ca 0x103428184d1099e 0x61c2ec8a9d085a)) (q (w 0x190c00f81610312 0x18442b786150072 0x23342a6848716ea 0x1a941d384950036) (w 0x18c3bf401b8056 0x6141d8849513b6 0x7e1d3801b19da 0x21242ec8025051d)))) (q (q (q (w 0x18d430981cb171e 0xb1416583490c62 0x23d45fd8573059a 0x12544a982a70aa2) (w 0x33b40c283b10532 0x19201cc3a70036 0x1de4080884d06da 0x70401c8ca2808b)) (q (w 0xec415385510056 0xe9c00d8ced030a 0x44c6034039803e 0x6142a882990bb2) (w 0x2a24526405b874e 0x2b2450c848d00b6 0xa9c2a888f50072 0x6c67681850762))) (q (q (w 0xe624a8953074e 0x7dc1008a0908a1 0x154402d8a89038e 0x6141d882a70072) (w 0xe61d3801b19da 0x2bfc3bf8a190ee9 0xe4006848d021a 0x33b40c28551092a)) (q (w 0x212201cc3a70036 0x12a42b783f50276 0x184450c8ae3180a 0x254c47a89a50c26) (w 0xe40e08299092a 0x7c15385510056 0x6c67681850762 0x15446674063874e))))) (q (q (q (q (w 0x328c676406599da 0x71c47086188103 0x2042f285eb00f6 0x1764054806516b2) (w 0x18c14c8495091a 0x154401580390382 0x61400f83b1054e 0x2861d3801b19da)) (q (w 0x2846058b5b1805 0x2042f582c50bca 0xa6424685d900f6 0xe42a881c100c6) (w 0xec4153802b003e 0xe9c00d8ced030a 0x1862040c49512a6 0x2d640408209169a))) (q (q (w 0x176405481c700ca 0x70414c8063091a 0xa9c2a884950072 0x6c67681850762) (w 0xe6015801f074e 0x1de402284df11a1 0xf2c36d8448808b 0x1dc442288c30202)) (q (w 0x1163cd80450c86 0x2bc014817f0bb1 0x61469f8209138a 0x15d43084063874e) (w 0x33b41d38495134a 0x112032c0390036 0x31c3bf806300b6 0x33b40c283b10d4a)))) (q (q (q (w 0x7c46683a70036 0x123423f80390056 0x71a031c49500ca 0xa6402f81c10406) (w 0xa9c2a8802b00c6 0x6c67681850762 0x1bba031c01f074e 0x2a2403381cb01f2)) (q (w 0xa9c2a880c70efe 0x6c67681850762 0xe46cf84d9074e 0x18c03d801f119a) (w 0xecc09589c080c7 0x2fec2ec80450152 0x2ad4031829900b6 0x19423f848d090a))) (q (q (w 0xa9c00f88cd0072 0x15440c288f50762 0xe9c352801b19da 0x6e063802b092a) (w 0xccc24c80d5062d 0xdcc4d3813d069e 0x1abc33a84df0202 0x7e39587170dc6)) (q (w 0xae2a881711319 0xe6451864b1051 0x22a022c4d90e31 0xb646b3405b89be) (w 0x1961da8c4e80c7 0x100c1ae406797b2 0xe143148b8b0592 0x113c57540818846)))))) (q (q (q (w 0xafc1d3408b84fe 0x191403440a18846 0x2e7c050821d04fe 0x214050821d04fe) (w 0xecc1da808080d3 0xd5c05dc25d010b 0x31e0348423070a 0xd7c2af81250631)) (q (w 0x19942fb828115ae 0xed41d9808519ca 0x2840348357018e 0x108c1c286291716) (w 0x17dc573888480d3 0x1444508243047a 0x108c1c280690fb2 0x296c47e8604818f))) (q (w 0x35621183850c52 0x1f5409288ab0785 0x96c2fb81bd07aa 0x31c06a823f04f6) (w 0x226c211838504fe 0x31e03487d900a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,178),(15,6957173539756478022558477596229657),(19,14965915678),(21,87421711753366),(28,1523813),(30,14362001441),(34,36574286124867380379582496),(36,55616823422429918951276689),(37,977373488317800582),(40,106115153797167),(42,69823805015486530030190735),(43,61661710828967140980301960),(44,1094496767792570446),(45,36573216146142265327476761),(49,1071952929722081295),(50,106114483208222),(51,869293695404589086),(52,131956496408759),(58,544755278406032920444406988938),(61,1835104),(62,864776900026572833),(64,869295345477451944),(66,106115422937256),(69,8855473105353624182958),(71,3189124992620875076991142087282901426303549446),(77,1040453573605990535),(80,12953510048),(88,71939277553793149131014283),(91,927837191354318991),(92,963870386419859607),(93,1040437629345521831),(94,13825949774),(95,1695919),(98,1008928925031030967),(99,72544035548447001950871690),(102,1085473625417654417),(105,708186330525489717430808944659),(109,11744919630),(111,1008893188419584033),(116,133605830647955),(117,111230030769504917283151920),(122,12483739702),(125,8412728729586927943840),(131,12483428368),(142,136905372328105),(143,6862909458781305970822),(144,7932964730244871307328),(145,864778000343892001),(148,1094496769671291015),(149,869293696008708268),(152,1026919683100868776),(168,1966192),(169,4462667431979057076604786407776396),(173,113643491624268673533354039),(179,10588994101594923728925),(180,13208332681419566997542),(181,6826056503580221866120),(185,58035339135439730027274273),(186,133052987965608),(187,132505043869835),(190,16712007861),(191,113260436381843),(197,123158187483167),(201,512565815771121345115649622159),(203,133605428486346),(206,4564091871487704361947860422541448),(207,15033966775),(216,5903674256201889136746),(218,1008893188419747873),(219,8486430102296889712670),(220,1292624905967648790),(222,123160269168823),(248,1008911879848984609),(253,106113543676046),(259,123709554942097),(272,1026926829188128907),(273,9150512907648506642489),(275,810742502202245148),(278,873790146729820294),(279,873792345753075846),(280,873796743799586950),(281,124804368777350),(283,873791246241448070),(284,873793445264703622),(285,873797843311214726),(292,107214464712872),(295,8191075032088863449194),(303,131953878376527),(307,1094493471136538771),(308,819750800968704134),(309,132506654875817),(310,71939572589096243238879400),(311,1035927981531652239),(316,511841506800300719987525046715560516452374),(319,12953509966),(324,75264598469620856327168181),(325,136905573990569),(329,14508844000472858901004305),(333,70426422931092962672738438),(334,113810125013131),(335,102266125508746),(336,8301958157414907936913),(337,871584749912597875665628561425),(338,7158165463545855164550),(340,1008923972597653593),(341,1040428282691068039),(343,136905372786861),(348,1008893188151312417),(352,55012581810496695578968118),(356,6789212565475876470904),(366,9187573055923462529205),(371,123616834470152191827386402),(372,10551929453568162258958),(374,999886538988003475),(384,869295894763405457),(386,10552181672741024563231),(389,102264380407942),(390,932332544376094855),(391,1400667318371532822),(392,113813212414094),(393,72542670448848202592682128),(396,616562149648228911029689663622),(399,122060556353675),(401,1179664),(403,58337460017978532542169208),(404,968389930576674995),(405,616567288431679147526644490420),(412,1008911880251703329),(414,9187478466036227449016),(418,54408192786752015330115617),(421,963870386419859479),(422,279794095989347741577211330592),(426,63774047033422728269185046),(427,102816686727334),(428,999912379524505747),(429,1040450275608486038),(433,132507124957405),(442,1396214294466838550),(445,69521425955105635693084872),(446,67708074123674889355853998),(447,1013416031379906705),(448,71939646596776410427867342),(449,1008923974476578905),(451,69823436044572409723961478),(452,557138004341023851702978617377),(453,72846377850447738093035690),(455,14966702233),(456,9187505471138766872729),(461,596758434119064598669413482648),(466,75264598465117808737321139),(467,186),(470,71939498793112199188775054),(484,3732409073848838952774638649884808),(488,12618009843414642122777),(491,188030850195478),(492,1008911880251736097),(493,8412584594056007590023),(495,9187505493132019622091),(499,14794739153262386675778),(500,8412728725738905682080),(502,58035339139943329654644769),(509,12027736546106405347334),(513,1026919682631073959),(514,711652310518341665),(515,9187564032779678744770),(519,1035945575865450695),(522,9187564042676491460815),(523,711654513232846881),(526,8191223650876633850006),(529,16644579511),(534,133605160050823),(538,999920077314154635),(540,113263389532298),(543,127007485706375),(546,9150670558927454298312),(549,113257281831009),(550,1080995317645164591),(553,23879015370789649801011222),(554,73450766964290252902662348),(556,127007486197958),(557,113813011087502),(560,130855776862350),(561,123709823656081),(562,1982650),(563,15053052125886106165314),(565,15100797085),(574,115),(576,1522279351851835410),(580,9187505493131885347010),(583,1089988771796639890),(586,242),(591,702645114417979425),(593,12483493912),(597,4827723575302706230532393747480710),(598,16106922063),(604,1094498418938814599),(607,119310837670039),(608,8892199939421424664592),(611,999917878962053270),(612,9187564043225643098295),(614,1245208),(617,123314123386405015691821122),(619,1020135438932980290948186767385),(624,554664238849610735929219137632),(626,8412728726839155589314),(628,8412692696941886718105),(632,999920077649854668),(635,9187505493132019597506),(636,8412728726838417309849),(637,711654513233231905),(642,1117015867454570701),(644,74961702850856956909060248),(645,87971601719435),(646,1121529912307687559),(647,8191178615430451437703),(650,15436562534),(652,1080969473349263407),(654,999912379524694163),(660,16644522104),(665,968361341193633816),(669,1117026313419038930),(671,8412728729037172129949),(685,130853494702126),(695,1884387),(696,1090001967211135142),(697,16040878255),(698,16645005533),(699,102816284008587),(700,1094507216642728117),(701,12987052816778924843040),(702,326708294157513406181957256344753058005006),(704,16175186149),(708,133606300901530),(710,122601989398551),(711,16309305525),(713,75264635376620353927921863),(716,1085494517279613073),(718,34457485285851971472023562),(719,123709823377553),(724,123709487841433),(728,999914579554689163),(730,1072112596985051201050039861270),(731,999886538987937931),(736,1071983169514365133),(738,1117024664621465800),(739,1117024664621465768),(740,1080992019110232232),(741,132507124498605),(742,8523269566496677159081),(744,75264524651099022461124785),(746,26296202859679909463449626),(747,10551749296938616537105),(748,9799024774),(750,68917073752772812697968785),(760,9187568547373482696884),(761,963853891463290969),(763,75264561576132708304060583),(764,132507124932784),(768,26297162157928485549760526),(779,122606015725596),(780,7084391996402779259034),(781,968361891486441614),(787,136355885252788),(799,1121520015226888345),(800,122607224742041),(803,68917073752772812899295377),(807,1040432681274704047),(811,131955220627553),(812,14499438098204019736582),(814,8264843959342521901081),(817,15089733908562725388294),(818,12550856883),(819,3449143),(820,3481969),(821,3514655),(822,1013431975439179921),(823,1008893738108371040),(825,3514649),(828,282270278373146871828672757766),(829,3416349),(830,3383583),(834,8929093428670369226921),(835,3547423),(840,8191142586633432547467),(842,8855364977177434046481),(844,3481903),(845,130304611655836),(846,1544801200426909752),(847,8486331036855090684078),(848,108202661326189092844003375),(849,869290946692645017),(850,1490998),(851,8302034735101583270038),(852,4464580488031405129753),(853,170978420654112),(855,3547447),(856,3350841),(859,1121515067961442473),(860,1008912431886819502),(861,2398292928205429145614),(863,3547457),(865,16617236399593237087901235419493253126),(867,1035908187906162790),(869,15052993570294320398402),(870,1080944184179867760),(873,1094506113641406611),(874,8412728729586524987545),(876,3210026233041166532633),(878,3449175),(880,3514711),(882,307039356319737415769300418588),(883,702641815480746012),(884,1116972981198831736),(886,8412715207792929251467),(887,549706433878633453079281008662),(888,3514721),(889,80273610948714),(893,7637740263871517638790),(894,3449191),(895,3481959),(899,8191322730618527293575),(901,7933050325029493072014),(902,1085473625417785504),(903,14757953769650516557876),(909,999912930287149198),(910,15237447501882203758617),(913,1085489569880162446),(914,8781492448434943303822),(916,7896026202252887867535),(917,3383639),(921,932356183674699911),(923,55616380669045303061651592),(929,8265069192107898028065),(933,58034269170230913495998497),(936,7932924206644854997131),(937,279800745413397015364444094489),(942,684627416971264024),(948,36573216092080926179401742),(950,810742502202212376),(958,1008889889078911009),(959,842270998531358858),(960,131955220775009),(964,1116992773347090489),(974,950373334117474446),(982,1117027412662173850),(991,1121502422638190758),(992,995411530018766990),(993,819735405792378934),(995,122060287959235),(996,864771402066083904),(997,702645114417717281),(1000,864778000343957537),(1001,1941725),(1002,1008886590141939808),(1004,1425454),(1007,544988887400325145),(1009,1499315),(1010,932333094467477639),(1011,1950089428668399638),(1013,98967590600828),(1014,6715398548333900587023),(1016,918831641232777354),(1018,1121523865061171383),(1019,44131105699797613446176793),(1021,10551893420373096783894),(1022,1080992019110371496),(1026,569514986882342018429739950214),(1031,86441406191725022686732313),(1038,12886425664),(1039,534854175943384603354314457224),(1040,869297544836096124),(1041,1116998272919207993),(1042,1080950781651836958),(1043,123159127916668),(1046,8855446041970726715471),(1048,1008885488482263073),(1049,1008911880251326497),(1050,131949717626959),(1054,2398324455051618361358),(1059,8855301948225745174700),(1060,1026919682631098536),(1063,1085463729074946190),(1065,8486322008206566809616),(1066,4624936620792319960538468557439124),(1068,133605831188693),(1073,1008911879848673313),(1074,16175128798),(1075,9150404794861318774800),(1082,878307482668359705),(1086,9187577558973267247304),(1090,123157785583712),(1091,279794095952431733781381242905),(1092,75264044999740252650741917),(1094,7121235930108675588232),(1095,8265141256302898675866),(1096,1121515067424448672),(1098,1008905284121591904),(1102,1008906933858443360),(1107,123159127752817),(1108,7121217917909726273660),(1110,8892402596457726746766),(1111,96723215973969593341706272),(1115,1121502421430042769),(1116,549710667370013839715072196760),(1117,9150620988537844391975),(1123,1572928),(1126,1753174),(1127,73449401720558119835222150),(1129,133605160050886),(1132,968376734893449369),(1133,549693438037000790127145959448),(1135,9150593972441799458873),(1137,19647110820264355939139598),(1138,3449209),(1140,86441110935733452277014553),(1141,7158178969948368552070),(1142,1094477526070411414),(1144,1080950781651984414),(1145,8264961087019841667105),(1146,14899765402),(1147,127008023109837),(1148,8855446074959766757535),(1149,73449143448125039587704966),(1150,73449032767664997121982584),(1151,828762948495417479),(1154,1008911880251637793),(1155,8965991420966902775942),(1157,11437526296992653131814),(1158,8412728729588001734850),(1159,10551974489564368805902),(1161,15101296800),(1162,2398292919958622093326),(1164,1117026313418997970),(1166,1013431975439237273),(1168,616567892340979451651708567686),(1169,1015867),(1170,10551893412126692392977),(1172,86322065752122),(1173,80273610948732),(1174,3383607),(1175,19647110851799450076315670),(1176,255035295166715121084143968278),(1177,1544765462205054998),(1178,2810143),(1179,26599578080260235488083990),(1180,72846193157825370428661928),(1181,2547999),(1182,1292563332980850710),(1183,1040432131183337622),(1184,9150593984536427307062),(1185,9187573042176412975271),(1186,8191286701821508403339),(1187,8191286716664982528139),(1189,8191075032088930623635),(1190,8191196629828960985235),(1191,15973753047),(1194,999901932284985486),(1195,999917878961684627),(1196,1121515066753458342),(1198,8191196638075298168971),(1199,122060220686486),(1200,932341340804694166),(1202,118208238706835),(1204,8781690632659889938574),(1206,14832279698),(1207,1035945575462789254),(1208,26599578080260235488075790),(1210,59),(1211,130855776403527),(1212,136905372786864),(1213,8781492448984833335435),(1214,968389382498336903),(1215,14508844000472858901004302),(1218,8191196629279070929041),(1220,1116994424628682904),(1224,1116998273120780461),(1225,95118494408840),(1226,8781492448434943303819),(1227,8781650092012610896007),(1228,102266796662930),(1229,122607760752670),(1231,1116998267818156087),(1233,8191282194922809221258),(1234,120960373448863),(1235,13872496542762075086873),(1239,11806461178466844147744),(1241,1080987066475610142),(1242,1116999922856960055),(1243,475423987815101092980480655494),(1244,279794095952431733781381193750),(1245,2398328961401299927062),(1246,1094496770007195795),(1247,130853629173902),(1250,1013416029702013078),(1251,115462278439071),(1254,8191327264457946112150),(1255,1013428127551529110),(1256,133605092835482),(1257,8412728729038313152706),(1258,1080969472007086127),(1259,1080969473349509184),(1260,12618117929806504124441),(1261,968376735967305887),(1262,1094477525197996179),(1263,16175055055),(1264,8191322758109539254407),(1265,1013431976714297501),(1267,1026944424931295426),(1268,13872496542762007986201),(1269,1950094376537677849),(1272,1085489569880162502),(1273,113812541137055),(1274,589328374592844527065915195545),(1275,106115020226720),(1276,8855306449626147848336),(1277,1085489569880154254),(1278,8296213655892576140887563882962958),(1279,8191075032088930558091),(1281,1094477526070542490),(1283,1013397337668722827),(1285,7822338328240803946633),(1286,505132735110898818910633672840),(1287,1094496769738989718),(1288,67103500276667713489895563),(1291,12986944727638752886809),(1292,122059885224090),(1293,10551929440923711389721),(1294,1094498968359362743),(1295,1013431976714576017),(1297,16926990841650492131688462),(1299,131406740816032),(1301,1040449725517127830),(1302,932341341543014542),(1304,87971601817742),(1305,26599578080273431238426646),(1306,1396214294534086678),(1308,16926990841650492131721238),(1309,26599578134303431016497166),(1310,869295894494970001),(1311,5903665248452677296264),(1319,999917878962176135),(1320,136904298954967),(1321,6494015102006911402119),(1322,123709958094881),(1325,8486331036855090659496),(1326,10551929453568162258970),(1328,1094498966614499475),(1329,9187550532427432263849),(1332,1121530463808970968),(1336,123709555220639),(1337,11437373169657520209951),(1338,3579082729848245256224),(1339,15101296856),(1340,1040450275608510671),(1345,123709555335328),(1346,123709823385759),(1347,1013431975707648145),(1348,95669055742095),(1351,136904298913997),(1353,12618009843415447429145),(1354,71938244446040934288015515),(1356,710650429111635222223405711385),(1357,1013428124329910414),(1359,10588822942266880737311),(1364,7564079388915934544008),(1366,26296534905579585849786399),(1368,1022624913892845366625987452950),(1370,16645005524),(1371,12618036865563303231567),(1372,15101264032),(1373,123709488177312),(1376,1026942224498704541),(1377,71939646596776408078729384),(1379,9187505488733838868674),(1380,9187505488733100589209),(1381,1121502421899804825),(1390,73450582312183234219262006),(1394,87971601793166),(1396,6715326495144419672203),(1398,932332544577454225),(1399,9187564044322335940742),(1401,8781690632659353026761),(1402,9187577558973266985127),(1403,134156727894231),(1405,1121529913046376658),(1412,7379494858986439647366),(1414,1121523315305160857),(1415,1892559),(1416,1949903),(1419,16926990841650492131713038),(1421,1085498367650832557),(1425,927841585306451985),(1427,6715331001493094449206),(1428,1080963971429089297),(1429,819734304602578998),(1432,819734303528837174),(1435,1687630),(1438,102816485294234),(1439,819754099772031030),(1443,130855776895118),(1444,16175055023),(1445,8191345260711358758966),(1450,869294794916208694),(1452,1121529913046163637),(1453,869295894964723857),(1454,869296444452053046),(1455,999912930018713742),(1459,4827785482278861670450123736801302),(1460,132506990272685),(1461,105565130162332),(1462,105565130203292),(1463,873796744135131270),(1464,8966135548799832473746),(1466,133605831139506),(1467,133605831139509),(1468,8966135551548611543186),(1471,968376734960574611),(1473,1040455773166624934),(1477,15369437304),(1481,963870386017198219),(1482,1089992620221554834),(1483,4340948218881719101721666196332686),(1484,8486511180284925698087),(1485,1049465171377447046),(1486,1035947225669755014),(1488,1008919579114479680),(1491,12617969311018801094687),(1492,279805581116675472230868787222),(1493,106114214731921),(1497,15033909344),(1498,12987070831177165439005),(1499,26296202859679909463449614),(1500,927828392241012766),(1503,8412584591307564245127),(1504,564559297937638673671957897362),(1505,6862981525172779073674),(1507,102816283967647),(1508,869291496448450713),(1509,87971601784979),(1511,71939498793112749145948328),(1515,7637672708777528352904),(1516,810742502202261534),(1519,824256600088977543),(1523,1008919579114733632),(1525,102816283992218),(1526,1071958978312134825),(1527,999886538719502471),(1529,1117024657036926993),(1531,8264857502583775559738),(1533,9003105614084372316335),(1534,8191322730618527391891),(1536,788217355763310608),(1538,999914579822854282),(1540,8191322738864864575623),(1543,1116971880478941263),(1545,7600878270131204579382),(1546,8191327246312849276982),(1547,55617118610871343442477204),(1549,1080987069696835680),(1552,131956429406352),(1554,113256811995153),(1555,1121502421899878560),(1556,131951059804239),(1557,549710667370013839713662861458),(1559,8781442908838773792903),(1560,6494042137350181625991),(1565,1117026313418735794),(1567,123709958062113),(1568,1013431425616298014),(1569,1013431976446140561),(1571,711647912471945246),(1575,12483543070),(1577,1013431976714576025),(1578,1121502422369714342),(1579,1117015867252736089),(1585,1071953480082833547),(1588,68917073752778312739192985),(1590,4827745858525349602308329156198534),(1591,1121502422503882858),(1595,15503966383),(1596,122059884806237),(1597,7121262966551994310710),(1598,15100805277),(1599,564568668182836499153134264473),(1601,716156463526002742),(1603,1008925627905581208),(1606,113259362353249),(1610,1035941172315086919),(1612,101167351849095),(1613,8191178615430451536019),(1615,7084252339176946802713),(1619,1090001967278514374),(1622,999912928475013255),(1626,130855776403595),(1629,71939498851665591682850984),(1632,68917073748281861346967709),(1635,124806650757288),(1636,8412557571359201657000),(1640,15101190319),(1651,68916963067816319242567830),(1653,1040432681274720431),(1654,1294366),(1660,1013416031379914905),(1661,1013416030842986649),(1663,122608969900166),(1664,98967590600810),(1665,824254950418882710),(1677,1008885483583037465),(1678,255032272593907155633241767950),(1679,1094500068206264470),(1680,11437373169657520111647),(1681,8191075032088930541703),(1682,1855545173246074912),(1684,1121523315305357481),(1689,16711983320),(1691,1099011913835569335),(1693,123708548309145),(1695,1013416029702013070),(1697,75264044999740253321838752),(1700,932347937874485393),(1703,8191142586633432547473),(1716,792729753094307879),(1717,123709957603485),(1720,14362820694),(1721,68917073752787109503582361),(1724,123709823795354),(1725,1121528814339956912),(1726,75264044999740252650471581),(1727,87421510402190),(1731,123709823656095),(1734,1612380482799722566),(1735,12282405030),(1737,1013431976714248337),(1743,2031736),(1748,37783396393906147640672288),(1757,26296534901072136723750926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c06ac89d18a9 0x1f6402888a10846 0x35421140c780d2 0x1a43ec80511142) (w 0x974042888481ab 0x14445080c701aa 0x18e2028c0690fb2 0x1a1419f89590ffa)) (q (w 0x6f463b83850656 0x1efc62a805100d2 0x2efc5e140c78846 0xe143148b8b1932) (w 0x31dc06382890f7e 0x108c0288069037a 0x31541b080e3105a 0x1a4211838504fe))) (q (q (w 0x108c1c28a60818f 0x31c130827f105a 0x1a40de8c770ade 0xd242fb40d780a2) (w 0x31dc1c28af501ae 0x31c2118069037a 0x30a413f405180a2 0x9fc22780691836)) (q (w 0x1a4062808a818f 0x22c12a80848117 0x22e211838506ae 0xa6c3fa804b0195) (w 0x9541a4808100da 0x144049800515ea 0xe1417d83d5042e 0xf0a025c0c70846)))) (q (q (q (w 0x12c6c782cf052e 0xbec04983d50422 0x31c0288423070a 0x1a404586b90116) (w 0x256425f85708097 0x17341778bc111fa 0xd8406a864f0bd2 0x2e2c13f844f18aa)) (q (w 0x4421183850c52 0x1460258051001a 0x12c02882630d71 0x2ec028406980d2) (w 0x329a025c0690096 0x178426482dd097e 0x113c1af869f0ba2 0x204211838504fe))) (q (q (w 0x14602583030612 0x18a4181830911f9 0x1a60258423070a 0x179419d85cb0101) (w 0x4ba036c04b05fa 0x34036835f0912 0x82425580b30022 0xbf41bf8d7b07aa)) (q (w 0x2e2c13f844f0bca 0x67c31f804b0c52 0x1b621183851932 0x14602582fd00a1) (w 0x144034866508c9 0x12c036884e80a3 0x1b4c2ff4069854e 0x5f42f883190786))))) (q (q (q (q (w 0x28410a804b0fea 0xd740178051033e 0x108c1c287e306be 0x2484006829e8117) (w 0x1794036834905a6 0x16fc57780850102 0x284104804b0116 0xd740178051033e)) (q (w 0x108c1c287e306be 0x8f40348a5a805f 0x1443f18979005e 0xbe21183850096) (w 0x1daa025c61f0b25 0x1fea028c4170cba 0xc943094069927a 0xcbc33c406d8916))) (q (q (w 0x189a040c35306a2 0x19446174085894a 0x44439b408b85ee 0x2ce49287468143) (w 0xbe449c40bb9a36 0x31e1b789ba818b 0x1f6206ac19305ad 0xdbc35540d78bd6)) (q (w 0x2e5429240f79216 0xef40da41038a42 0x4be21b86ec824b 0x1eca09ac30f06a5) (w 0x1d1a09dc8130216 0x1f43c8883f03d2 0x44c01181c880fb 0x16ac6c64163839a)))) (q (q (q (w 0x1e14322879e82cb 0x63619d801a82fb 0x12c45d38c130275 0x4ee25881b70966) (w 0xfa20c9c5450c8d 0x10544864195950e 0x20544d788c2833f 0xd0c0ab41a1908a)) (q (w 0x2eac12441b782ba 0xc1c5058056837b 0x70618a801a80af 0x72e3c581d31071) (w 0x1ce20fbc4df09ad 0x6a10ac80303ba 0x1d8a10cc495063a 0x8a63ac876b03da))) (q (q (w 0x278a11ac1e50f21 0x153409442498a7e 0x94e33689e68253 0x73403e8a311209) (w 0x85610a87a284ab 0x8642018c2f120d 0x1c9416a801b092a 0x44c0e1425992f6)) (q (w 0x348c518425b812e 0x125212ec1710aa2 0x111422f405980b2 0x996014899684c3) (w 0x264c1e042718bc6 0x9ee2f18b1084eb 0x125400d8321074d 0xa0651687d884ff)))))) (q (q (q (q (q (w 0xfe200803f085d 0xa2600280a71009 0x30fa148c1d30f29 0x1ec214bc4ef0a8e) (w 0x1b9a148c8410522 0x14ec527429b8a16 0x5b404881c2853f 0xaee08b841c856f)) (q (w 0xfc4273848306f5 0x7e415b42bf8a9a 0xef41df801283f3 0xfd402584c4856f) (w 0x2ff2025c54d158e 0x11bc44f42c38aaa 0x65610981948597 0xb361b98315162d))) (q (q (w 0x3ea169c28507a9 0x57a16ac545123a 0x82c0a941a7834e 0xfe426c84b482a7) (w 0xb762f288ac85af 0x1a8a172c54918a5 0x86c63442eb841a 0x193c18d80c485f3)) (q (w 0x23c0d740c599d6 0xc0e2f287d8811f 0x1012133c2670929 0x1d72187c76b0aa2) (w 0xc5e2db87070586 0x236a0fccb9303f1 0x2bb218cc50f1936 0x10141e3822902e2)))) (q (q (q (w 0x1d7218ec77d0ed6 0x7e412e831d1346 0x7340e2877d0632 0xc3c3b5840502e2) (w 0xc3c18b83c70452 0xf1c3be84050452 0x12520fcc76b039a 0xedc251422996ea)) (q (w 0x1d72187c1f90ec6 0x127c285870712ca 0x7342a6830f082e 0xa8c44f430f8ed6) (w 0x1fc2be42a38eaa 0x20345cc87470216 0x348413b82bc862f 0x1a643408667049a))) (q (q (w 0xa405a424d8d06 0xbc4e28d3f1726 0xaf607e84cc84ef 0x232c45e82e31a39) (w 0x184c24a431980fe 0xcae23f856d063b 0xcb62a384ed06f5 0x4aa198c1830d21)) (q (w 0x5d2199c2ef0766 0x4cc5b780e50c26 0x281c1838097198e 0x9dc47a81c5038e) (w 0xed4017854b030a 0x5d609c83330766 0x1eb213bc9dd0929 0x1252199caf70652))))) (q (q (q (q (w 0x1c00d8337920e 0xcfe434833b801a 0xd0e04c80930dd1 0x1d5443f85450595) (w 0x21fc5a48bf28597 0xcfc1a187550596 0x2b419d86e88597 0xb2e43482cb014e)) (q (w 0xa440e687a90325 0xcfe3e883d90246 0x73419f81cb0325 0xf643e881230522) (w 0xd4c12580548397 0x4c41be86af137e 0x15fc2dd85b90dc6 0x19442688381174e))) (q (q (w 0x231a148c10b062a 0xc541da818b1376 0x1a942a688cd0216 0x86400d81310642) (w 0x34cc31d8a6306ca 0x183423f84850522 0x154467685450ca2 0x153c352854d119a)) (q (w 0x6c1d383210432 0x221c1938ba08523 0x2b0c31984cd03b6 0x18a432887d90002) (w 0x1a94676807b062a 0xed446343278036 0x20f403c89be867f 0x33b418a84cd067e)))) (q (q (q (w 0xabc0a883270d4a 0x194453185830262 0x15142a782190522 0x6c19283210aa2) (w 0x6e4174433f874e 0x6e6085807900aa 0x62a1a1c651137d 0xb1c0dc81cd13ea)) (q (w 0xc9c19f834300aa 0x298c09882af02a2 0x233419283150ca2 0x154467685450a9a) (w 0xc8410c854f0d4a 0xa442c1801b074e 0x154318838080ab 0x1534328854f0522))) (q (q (w 0x1e40c582e880ab 0x33b42a28343076a 0x14b436141b98aa2 0x107c43987cd1102) (w 0x286c4748a1700a6 0x76c58b813d027e 0x413484cd0032 0x9f466381b90fb2)) (q (w 0xf5c25a83f70b4e 0x19cc33586e10de2 0x1a940858a730d5a 0x8643288ced00f6) (w 0x1544466801b062a 0x18e41b2854f0a8a 0x18241d383210a9a 0x66268801b00aa))))))) (q (q (q (q (q (q (w 0x1a0c16c866901d5 0x194414a81b905a2 0x5442a2807b0a9e 0x5442368b3681d7) (w 0x16cc134c07b0373 0x662a785450032 0x125c0c7c18f0b39 0x6bc5d3855d00a6)) (q (w 0x76c26d8b17027a 0x19cc33586e10de2 0x29cc00086ad099a 0x1ec352810b01d6) (w 0x16ac2ca8cc719da 0x29a431b828b06ca 0x15442a280190c76 0xe8c18a82190c06))) (q (q (w 0x15341d38321119a 0x6600d80550c12 0x1560e68c270315 0x151403d85bf0959) (w 0x22d2075c54f166e 0xfe464a827d8c86 0x4743ec428b966e 0x1a1c23681510ff6)) (q (w 0x208ec4b50dc6 0x76c02a84cd05ea 0x18f202ac07b0316 0x136c266839901d6) (w 0x1ec02a811d09a2 0x33b4352810b0a8a 0x153c1458b370aa2 0xe9c19088cd0032)))) (q (q (q (w 0x12b202ac54d0036 0x414a826d05e6 0x136c69984cd0262 0x1ec02a865109a2) (w 0x23342a78b370a8a 0xe9c10c854d0642 0x4c2075c0190036 0x160403c87d9137e)) (q (w 0x1a1c0a882e90ff6 0x3ac25a86e308da 0x42c2a2807b0ca2 0x2cdc2a88ced0d4a) (w 0x642a782190516 0x6c1d38321119a 0x4aa00cc0550a9a 0x13340008acb05de))) (q (q (w 0x640e6818b03b6 0x15442a28ced00f6 0x1d8a00cc3a70432 0xbec565405583f2) (w 0xbdc17883ac81d7 0x764396411d8ca2 0x7743ad412b8e62 0x29c2095c12b03de)) (q (w 0xecc1d341d989da 0x7e6243849483bb 0x1252136c31b0929 0x184424a42918c1a) (w 0xb462428494858f 0x1252177c603091d 0x122c24a42f3891a 0xc8630584948637))))) (q (q (q (q (w 0x1252193c61f0929 0x250c24a4325864a 0xd0e4e88494867f 0x12521a4ca1d0929) (w 0x216424a43579232 0xd86469849486bb 0x12521b4cb790929 0x2d6424a436b96ee)) (q (w 0xdee56e849486e3 0x12521becbfb0929 0x10b424a437f9876 0xe1657b84948703) (w 0x12521dccd370929 0x162424a43c196e2 0xf2e68f84948787 0x12521ebc9bd0929))) (q (q (w 0xe9424a43f38b1e 0x3a60748494874b 0x12520cbc1970929 0x233c24a440388aa) (w 0x102e5018494880b 0x1252208c5790929 0x23b424a441391f6 0x106e28684948833)) (q (w 0x40a20ecafb0929 0x1b424a41038c06 0x12e025849480db 0x125220fc4b90929) (w 0xa7c24a4423941e 0xafe15f8494853f 0x1252094c1290929 0xccc24a40c5818a)))) (q (q (q (w 0x6600c84948667 0x3022129c2531b25 0xe2a216c555030a 0x32ec2ff826b13b6) (w 0x179417e85f9005e 0x15bc199837e84d7 0xbc2aa83b318ee 0x17ac1448c6c8667)) (q (w 0x10b44f980af12c2 0x15546a78c208717 0x23e4135833303b2 0x766199826b03b2) (w 0x2bc2f589690715 0x614017855503b2 0x7660fc8c04815f 0x762135c0150675))) (q (q (w 0x10b42aa826b0df6 0x68c4db426b830a 0x2bc21681f9134a 0x1d442aa86910146) (w 0x61413582990762 0x2be38384e08147 0x9ae3cb81d50f69 0x2fbc5e5850b0f85)) (q (w 0x266c3af87390667 0x86c1a5438b8f46 0x2232216c0f9138a 0x201c4088ac900e6) (w 0x2232217cb550082 0x104217815f034a 0x1e8c0ea878316aa 0x10be0e6839716b6)))))) (q (q (q (q (q (w 0x70c064806b1905 0x11060e68a848387 0x7443af81930e71 0x204422087a3039e) (w 0x11063c181cd100e 0x2744fb89bf0759 0x19440008bab05f6 0x7543d188110666)) (q (w 0x79c3af81eb0e72 0x7343c18441101a 0x7ac0ea838a813b 0x1e0c0e6880d03ce) (w 0x201c40882528667 0x1106199854b0717 0x2720bac17501e9 0x350a222c3330a6e))) (q (q (w 0xccc2a588071022 0x15a223c1cd088a 0x111c4c4839f0a6a 0x73440383d513ee) (w 0x11142208333013a 0x27c0e68174873f 0x1fc421584eb0192 0x20444f3850b040e)) (q (w 0xccc04e81cd100e 0xe7c22284410ebe 0x204429b82f882eb 0x78c3af854b100e) (w 0x27419981750e72 0x20440c9409d8f06 0x73c3af81d10e72 0x1e0c0e68333100e)))) (q (q (q (w 0x34204ec09d0f46 0x152c129417598f6 0x1e8c0f2875f100e 0x20340f4873903a6) (w 0x1e0c04e880303da 0x69c2b5409d9022 0xef463d419389f2 0x55464188f31006)) (q (w 0x200a0d3c09d039a 0x66463d81c311e6 0x1ac0c981a701e6 0x204406480cf00e6) (w 0x1ce04e81cd100e 0x1f0a0c9c1a50139 0x13e20d3c091012e 0x2eac15b41c38542))) (q (q (w 0x3840e188f31006 0x201c4088c830f86 0x554014815f013a 0x4da070c073039a) (w 0x244030805d0686 0xa407081c3801a 0x38603981cd02aa 0x200c0e8c5dd11e5)) (q (w 0x274403881118f6 0x7340c980d083a7 0x3cc0e9419381c2 0x3c40d38193013a) (w 0x1ce04e807301c2 0x3860e6838d02e9 0x53c4c2834104e9 0x734403881103a2))))) (q (q (q (q (w 0x53e4018073013a 0x3441418341167d 0x382068cd7d1322 0x2740a78b5d00e2) (w 0x96c3e140e180e6 0x320c0ab80f10332 0x27403580e1039a 0x1c45ae880303a2)) (q (w 0x1cc04e88071022 0x2741c98b5480e3 0x320c06888f2829f 0x2740e688071022) (w 0x1cc038814f1006 0x73406480290386 0x1c406440d180e2 0x5ac1ce414f839a))) (q (q (w 0x53c0d388f31afa 0x1cc4038811078e 0x55c07881b700e2 0x27407081cd01a2) (w 0x1cc0ba880280e7 0x38403880d1036e 0x45c1e54071839a 0x20445aa880311e6)) (q (w 0x1ce42a8505013a 0x43407881590356 0x200c1ce88f3034e 0x201c408824316aa) (w 0x562068c09d039a 0x23cc0d3810d00e6 0x6ac1a083bd1006 0x20440688b3f01e6)))) (q (q (q (w 0x1ce04e81cd100e 0x2c9c4798b551005 0x10401b809d00e6 0x252a039c0710182) (w 0x200c47981a7164e 0x7344068073085e 0x1c40618037013a 0x27440388110bba)) (q (w 0x23cc59381c680e7 0x2740e68b551006 0x1cc0388041006e 0x320c0aa40718716) (w 0x1ce5e48a11050a 0x1cc3d181df1695 0x1ce404e81cd16aa 0xefc5ae407380e2))) (q (q (w 0x2d2a039c09d00e6 0x734039880303ea 0x14fa039c0710e72 0x8540fa880d1a76) (w 0x27440388111006 0x30603980710e72 0x1f0a061c54105f1 0x3463f28b27128a)) (q (w 0x77c3d182ed039a 0x201c03980c3101a 0x27403887391022 0x30c4068b230182) (w 0x201c04e80730182 0x1ce03887391022 0x320c0e681c50336 0x1b5440640c1813a)))))))) (q (q (q (q (q (q (q (w 0x1ce40fa8c148187 0x1cc0e2814500e2 0x38604e816d039a 0xf545aa83091651) (w 0x7140a180e11006 0x2740e680c102da 0x202403980710e72 0x1e8c0ef80c28183)) (q (w 0x2044403809d0182 0x2952060c0710e72 0x734403881118fe 0x3443d140c3813a) (w 0x304061880d03be 0x1c439c807301e2 0x2cfa038c09d039a 0x7341de83bf0d46))) (q (q (w 0x7844cd4073813a 0x40398803101a 0x1514038407380e2 0x734489407180e6) (w 0x30604e80738a72 0x7cc40183b701e9 0x1c43af80c1101a 0x11fc1484071813a)) (q (w 0x3060928904813b 0x2c008874b10ad 0xf6c01b815e8187 0xe341c9800e81a3) (w 0x16dc38387c881c3 0x8d2078c5550586 0x327c41f410d83e6 0x1eba086c055021a)))) (q (q (q (w 0x25943ea4125882e 0x53e2aa87070a16 0x55e3cb81eb0e9d 0x8a407480e30795) (w 0x7d43e440e386d2 0x1f620b5c0170faa 0x190c452416d8146 0x64e2a586a682eb)) (q (w 0x1faa0ccc5390ad5 0x15444aa417582ea 0x9141208174834f 0xbe427d4175848e) (w 0xc2a0d5c1750246 0x2945b7822f0762 0x70e07283e10052 0x2540e8c74b0fa9))) (q (q (w 0x25422d41d3920a 0x7a63e0856283cb 0x35aa0f5c54f04c9 0x7ac09b42078a9e) (w 0x35ca0f5c27f01ca 0xf8422d85110866 0xa4018854f0172 0x5d413f80e5026e)) (q (w 0x1ed42eb874e842b 0x190c18c8756846b 0xaa446842418d4a 0x148421980748487) (w 0xdfa03ac7c10a9e 0xedc18989991122 0x9160728143028a 0x304122879d00e9))))) (q (q (q (q (w 0x1405c8255036a 0x15bc2f185eb042a 0x39409b80290062 0x73413f81eb0bce) (w 0x57c068884680eb 0x62c67640c182ea 0x6c4cc83b701a3 0xa1c01f424581ca)) (q (w 0x9143f842478012 0x116c06480cf0866 0x9400281cd00ea 0x39409b80290062) (w 0x91a03ac27f042a 0x1fc415683f501e6 0x116c06480cf0866 0x141f084a1028a))) (q (q (w 0x5d401480250062 0x33c15680c081e7 0x190c0d040c18192 0x6c4cc83b7109a) (w 0x12cc37186bf079a 0x1fc416c84d11592 0x32406780c10866 0xf8407c80f308b6)) (q (w 0x1405c88cd08fe 0x4dc0148031004a 0x7ac2f185eb01ca 0x960ba807504fe) (w 0xfc2e3823d16d5 0xb4419083f50c76 0xfe0ba83e10036 0xfa060c2b10195)))) (q (q (q (w 0x179c2f1845b0866 0x85c0a481470416 0xa401880b9004a 0x9fc0f580e5026e) (w 0xfe3218756804b 0x32623d874f08f6 0x22d412882e30525 0x542079c8150e9e)) (q (w 0xfc07941458192 0x91618b815108f6 0x233407c89b30fb2 0x179c2f585e3042a) (w 0x9403a827f03d6 0x1d607988be804b 0x202012c1f90049 0x1fc044873f10a6))) (q (q (w 0x13c14487d90fda 0x2dbc00d404f8746 0x3ce2a981e88103 0x3ea0f5c557128d) (w 0xf8409982031a76 0x3ca07dc17501ca 0x12ec26185690376 0x212a079c0250aae)) (q (w 0x192c3b18803003e 0x14640d088af0c86 0x1b8c69f81cd0d7e 0x146c2cf82ef144e) (w 0x126c1ef84b30a22 0x1f642f181e909a2 0x44c656826508b6 0x233407d80ab0062)))))) (q (q (q (q (q (w 0x39423f80f901e6 0x9fc0ba80250aae 0x3941328132803f 0x9fc079c0250aae) (w 0xd820d0c5e301f7 0x6860d084bb0986 0x1f0c3638ba90fb1 0x4841c385330df6)) (q (w 0x3941f080f90d9a 0x12ec012812704fe 0x3ea090c1a1086e 0x1de207dc1210bce) (w 0x206c45e884d1262 0x9fc09080f28377 0xc544dc884481e7 0x5443528643099a))) (q (q (w 0x27540dd41218036 0x17ac3ec81e98242 0x68407d80f901e6 0x51403d40f384fe) (w 0x71c102827101f7 0x39409980ab0a36 0x3cc13f801f0aae 0x202055c1f9004a)) (q (w 0xf840558113086e 0x3941854081804a 0x1012055c0810e66 0x2d1c2f580ab0e66) (w 0x1bd2055c3e10102 0x136445d82a30b6a 0x148429386ef1282 0xd3441f40f3919a)))) (q (q (q (w 0x20345cc88df1136 0xc8428c863b01e6 0x7fc0a48147062a 0x3e40998b970402) (w 0x155c0e3801f01ca 0x17ac3ec85e3004a 0x9fc0408b470bce 0x20438580ab000a)) (q (w 0x7e01281c3074e 0x116a055c9990035 0x7c01281bf0102 0x204018830a8103) (w 0x39400f81850306 0x6fc0e1401f804a 0x6140554031804a 0x155c0728031038e))) (q (q (w 0x9fc00f81cd004a 0x10dc0bc8524803f 0x1409b801f0aa6 0x13bc6104025805e) (w 0x206183888c8063 0xef41df800f0062 0x440a684e900de 0xbc002812d026e)) (q (w 0xb4a018c175004a 0x14096814b041a 0x5d4110406f805e 0x382037c06f0157) (w 0x834037815f077e 0xc40178005025a 0x151c000406f82ea 0x3942b28c2081cb))))) (q (q (q (q (w 0x33e461040e5841a 0x9401880e505ea 0x4b40a180ab026e 0xbc03781a9000a) (w 0x50405581a50102 0xbc002812d00de 0xc60ba8194804b 0x834037c3930e19)) (q (w 0x1409680250156 0xefc5e74025805e 0xfd2040c1750bca 0x5d427440e582ea) (w 0x5060ba84e481e7 0x4a0a1c17509ed 0x5d4007401382ea 0x260ba8008801f))) (q (q (w 0x2b020a2c175158d 0x5d4564414982ea 0x4c60ba81308297 0x2efa0a6c1751781) (w 0x5d4664417982ea 0x6560ba8ce68307 0x21220d0c1750795 0x5d420141a982ea)) (q (w 0x70e0ba89e6837f 0xe42102c1751981 0x5d41d6420d82ea 0x8860ba86d4842b) (w 0xfa2123c1751111 0x5d41ed425b82ea 0x67e0ba819e84cb 0x27d2097c175025d)))) (q (q (q (w 0x5d4025427182ea 0x9260ba82488097 0x96213ac17505a9 0x5d4129425982ea) (w 0x4760ba811c84a7 0x312141c1751a85 0x5d417c40c582ea 0x3860ba80e0850b)) (q (w 0x274a071c17501c5 0x190c435417582ea 0x29e400f835a850f 0xb1a149c1450513) (w 0xef404042a18aea 0x2172040c2fd05d6 0x199400d4287850e 0xf3c03181b28553))) (q (q (w 0x13c2031c6bf0d0e 0x151c01842ad8a86 0x30c2158c3eb0063 0x49c18642b785e2) (w 0x1cf40eb87a685a7 0x1d92095c12b0ec6 0x30a16ac7a910ea 0xbdc3ec40c3802a)) (q (w 0xbae1db83a685c7 0xbbe33381c1069d 0x8c417cc189074d 0x68426780e7081a) (w 0x15344af801b03f2 0x8ac0b487d68613 0x85c0754169844a 0x13d42a6895681d7))))))) (q (q (q (q (q (q (w 0xbcc18e42258222 0x94e2a282528457 0x159a0cac1110329 0xc2e2b48547040a) (w 0x198a001c2870005 0xa1c3724313850e 0xcce14383e68633 0x19621a0c2870d95)) (q (w 0xa1c33c435b850e 0xe1e14389fc86d3 0x119a1c5c28709a5 0xa1c0474391850e) (w 0xa1e09389c4811f 0x1bd416386af1469 0x6b4028439d8c2a 0x6b62a6842280a3))) (q (q (w 0x492012c00d0049 0xbc4cc405180a2 0xe7e2aa8706824b 0x10b20b9c3ed02e5) (w 0x152c12443ad805e 0x3562f580d48493 0x67a0ecc54d03b1 0x8f402b419f8a9e)) (q (w 0xa7400f852480af 0x2c61ff80b0847b 0x10dc2a780a70e35 0xf2e4e781c2814f) (w 0xc5403f88530269 0x1a9400d86010216 0xf2c09188cd19da 0x11fc00f8539053a)))) (q (q (q (w 0xfdc2f385250a42 0x10dc2a7845b08be 0x4405387d904fe 0x179c1228cec879b) (w 0x91605387d904fe 0x1a94122810b19d9 0x9161e6827f196a 0x10dc12283431199)) (q (w 0x153c11e83cd04aa 0x10dc2a78723086e 0x9165ce845a847b 0x9563ec83170f5d) (w 0x116c43e84250c6d 0x1eea151c57b0546 0x18dc4a084d90216 0xfdc5cd84b1096e))) (q (q (w 0x13c1744317919a 0xc5c22d404f94ba 0xc8415186eb0e56 0x233412282550036) (w 0x178c053800503f2 0x179c290852708fe 0x7c14e827f168e 0x95621b854f0a4a)) (q (w 0x954151c2eb0369 0x149400f829d047a 0x13a12ac4370a9e 0xe9c35286870d5e) (w 0xd2c25b86e319da 0x6ac466810307ee 0x14dc1e5845b050a 0x7c14e82550a72))))) (q (q (q (q (w 0x149429085e708fe 0x10dc006854f168e 0x13e11e801104fe 0x9145418bd7111d) (w 0x144b7842707de 0x7945a385e70686 0x40e21b804f0a9e 0xd2c16c81210375)) (q (w 0x1ac108820b0196 0xd2c0f4406b839a 0x1ac2a1866d1886 0x5dc3ec8103039a) (w 0x1484122827f014e 0x109c1f7801f053a 0x179c1a1800512de 0x149416881e5168e))) (q (q (w 0x13e21b804f0a9e 0x2ecc47881df020d 0xedc0ae80e11636 0x73444781d30572) (w 0x2e745cd827f026e 0x3421384570b82 0x153c21b800512de 0x1ae0278095014a)) (q (w 0x32e0e6881f09f5 0x109c065819900d5 0x2544b78b9d07e2 0x140068137039a) (w 0x1ae02780a504fe 0x4dc0ae83bf01c1 0x3400281d304fe 0x29404a82b9036a)))) (q (q (q (w 0x2aa065c1cd009e 0x153c0974047808e 0xedc092837e8157 0x32c0a5856f13f2) (w 0x27c405583ef008e 0x153c0e982b9036a 0x10dc0068011000a 0x13c0528095014e)) (q (w 0x81a006c06b039a 0xa12023c00d039a 0x48c27d82e50a6e 0x442a7800d008e) (w 0x3602780a5012a 0x442a780b10385 0x153c29085e7014e 0x11e02780a5086e))) (q (q (w 0x11c0da8af30155 0x10dc2a7800d0bce 0xd0c02780a5012a 0x90403a400d886e) (w 0x11c08586a4808f 0x1ae21b8342808f 0xfdc03ac6010d49 0x1e402389f10157)) (q (w 0x2334006804f012a 0x153c292847f00d6 0x29c3ec827f086e 0x11c0558458808f) (w 0x2334006804f00f2 0x149423f806b04fe 0x29467684370a9e 0x7da006c2f9009e)))))) (q (q (q (q (q (w 0x3fc4688a991562 0x11e3bc846d1196 0x90c44986510002 0x11a027c8a103c2) (w 0x78444088930ca2 0x229a023c02f109a 0xa42035c54f0a8a 0x25623f86150ade)) (q (w 0x20dc0c182b316d1 0x232c1b2892306be 0x90c0238d0300d6 0xbc426804f1142) (w 0x1ef42a788810032 0x2962a685450aa2 0xc641c380870625 0x10f424984690682))) (q (q (w 0x41404a80a5008a 0xb5c55b80f90212 0x1fa4458867d0e56 0xbc42681e111a2) (w 0x228400c82431102 0x22f42a887bd0a8a 0x21e2a688930a9e 0x20dc087897b0549)) (q (w 0xd9449180a511fe 0xbfc2ff85ab0c5e 0x19444368717191a 0x2134027804711a2) (w 0x641218881005e 0x15443de85451142 0x15342a7806b1196 0x1f8c49f4087810e)))) (q (q (q (w 0x318c17f8c8c812b 0x25408781191256 0x1ac465808704c6 0xbc426804f008e) (w 0x22042a887bd0ca2 0x6412188a10a9e 0x1c7a023c5450a9a 0x2d9c0ad859500c6)) (q (w 0xaac2ff8cff0b56 0x194464682ff0b32 0x224c08582430a9e 0x15443de81e10a9a) (w 0x206c1b785451142 0x13e00c88d1008e 0x17f406688210d35 0x22843288081191a))) (q (q (w 0xc1416e406b85fa 0x1aa438f824b0d0e 0x32342ff85ab0c5e 0x1ac3bc81db06e6) (w 0x1944027884d05fa 0x153c2a887bd1126 0x6412188d11142 0x11c40d85450a9a)) (q (w 0xdcc1778680809f 0x40468779121e 0x1ae08588a10fb2 0x1de442683bf1151) (w 0x76c0f080df0eae 0x20645087bd03be 0x224c035804f1069 0x22842a788810f7a))))) (q (q (q (q (w 0x206c2a6801911a2 0x13e2a88545008e 0xbfc16e81650bfd 0x1fec17487d900f2) (w 0x11b434386ff1196 0x11bc37186df0eae 0x13c45e8c9505ae 0x11c40d810b0102)) (q (w 0x2204450801911a2 0x153c2a288930f7a 0x11e328854d0aa2 0x38a027c1f90a3d) (w 0xdc554406b80da 0x21e31882908103 0x27204ac20304e9 0x74047409d8c2a))) (q (q (w 0x1b8409f80d3096a 0x29cc35686730cd6 0x52c0af401d81fa 0x13bc096408f8732) (w 0x2962a6895f0f8e 0x29e1b980fd1471 0x105c055c3b7189d 0x18411940b183b6)) (q (w 0x9741db852501c6 0xbc2a6817103f6 0xa6a065c96503f2 0x2594065849f073e) (w 0xc3c05881e7039a 0x153405740b18ab2 0x2c45d940af8586 0x27fc3ea40cb876e)))) (q (q (q (w 0x15341d18b7f17ee 0x53c3a340cd873e 0x734065879103c6 0x38a058c0b1099a) (w 0xbc0e689650466 0x1762069c1cd073e 0x734069839f16fe 0x5f2069c1cd0a16)) (q (w 0x34c266810703c6 0xf8c1f083c081a7 0x37e0e682c3005e 0x37c2b484eb0491) (w 0x2c40e6854d01a6 0x61414385d881a7 0x37c030834281bf 0x2dfc2a68185038e))) (q (q (w 0x2c60e680b101a6 0x34e3d481d70e81 0x29206fc3b71765 0x32c018800b002a) (w 0x287a052c0b1005e 0x310c2a684eb1882 0x1e2c0e140cb8a9a 0x2c402880cb039e)) (q (w 0x310a065c0a5099a 0x287a081c54d09d6 0x14408180cb0a9a 0x96a052c0b1014a) (w 0x133406981cd0a82 0x2c405282b909f6 0x2c405282b90ace 0x16a4052c1cd0a9a))))))))) (q (q (q (q (q (q (q (q (w 0xefc0de40b1839a 0x9411b40cb877a 0x6940a940258236 0x5540cd815d12da) (w 0x1041c980a1004a 0x73405280cb060e 0xefc66380e2804b 0xedc012802f077a)) (q (w 0x2f640ea8894804b 0xe4c03280a1844e 0x19601280b1014a 0x32e03281cd0601) (w 0x32c0e68a3d17b1 0x9ac44c406580ca 0x34e0588bb28197 0x5f2081cbab0141))) (q (q (w 0x19401280d303aa 0x1941da810280cb 0x1960588025014a 0x5f45d981d5189d) (w 0x1941d980b1004a 0x305a012c0b10546 0x3740098bc90726 0x8cc11882288027)) (q (w 0xdfa009c05d0026 0x186a032c2330462 0x4c30d40b18252 0x153408b895f0576) (w 0x73405280250162 0x13d404282c68027 0x8e418d80e704ce 0x186c02e80b10026)))) (q (q (q (w 0x45c4af82bb039a 0x4e2a680a5004a 0x55427981631611 0x15344fb834702b2) (w 0x9408b81cd0c36 0x4c052838d047e 0x1534277819c8027 0x1f4093802a804b)) (q (w 0x94015c013012e 0x153409381c50046 0x13bc0154025839a 0x49c0e68025036e) (w 0x7d444b40238046 0x722012c8430e9a 0x49c0e6854d0046 0x159428981c48047))) (q (q (w 0xae093854d0996 0x15342b3800b02e9 0xac00981f1039a 0x73404b802d03e2) (w 0x1e1a011c0230026 0xae3e5873d03c6 0x7342a680230391 0xac40954023824e)) (q (w 0xe0400584ef0282 0xb601180130396 0xce4482808101e5 0x4c0e68197005a) (w 0x4a41c080230016 0x5242798338805b 0x72c1c0802d040a 0x8e011800b0026))))) (q (q (q (q (w 0xb63e880310255 0xae009802b0999 0x133429984ef098d 0x4441c874103de) (w 0x1f62018c0130a9a 0x7c262405d859e 0xb616a802c803f 0x7440218061147d)) (q (w 0xd0c50c81950292 0x15340bd81f9009e 0xf6419c8023039a 0xe9c00980c3120a) (w 0x4c01682970087 0x2a6c3b6402d8086 0x8ec11b823903de 0x28c0188017016a))) (q (q (w 0xe9c0168b7f0f92 0x5e0118013039a 0xa5c2cf85390711 0x8c00987c9002e) (w 0xe9c01681cd16fe 0x45c185802a802f 0x440c08a07038a 0xe9c016854d002e)) (q (w 0x1fdc2994017839a 0x7ac3e481931a92 0xe9c0168b7f002e 0xae0118013039a) (w 0x1f2401582970711 0x8c009801703d6 0x7341d3802d16fe 0x3340b981c4802f)))) (q (q (q (w 0x1534086807d022e 0xb40118013039a 0x3c2011c017074e 0x1540f880af03e6) (w 0xb400b802311b2 0x4e0e68013074e 0x55a00bc23b00c9 0x8e0e683b70a16)) (q (w 0x1bcc0e281130ee1 0x1544011818503ce 0x73419283b70f2e 0x3402011c3a70036) (w 0x1dc41df83bd1756 0x32c0ef81db0e9e 0x8e2ac80230f6a 0xae5e5825d023d))) (q (q (w 0xac192825d0361 0x218c41881ed0f2e 0x6c01188451066 0x93a011c1cd0ab2) (w 0x492015c2010aa2 0xe8c100801b1796 0x8043f28c24805b 0x3402018c02b0e9e)) (q (w 0xecc1da827105ea 0x10e10086510c82 0x253437981eb1849 0xb441780310086) (w 0xae015874f0402 0x3402016c9f71a01 0x1d3c10b83b500de 0x38c4ef887908de)))))) (q (q (q (q (q (w 0x15bc2a6802f06d6 0xcdc08d897c8063 0x6c22581f9001a 0x38c01888bf10be) (w 0x112a018c02f0ade 0x46c08886f3001a 0xc42a68865117e 0x10c515844a8087)) (q (w 0x153443288bf03f2 0xcd40c840318062 0x17541a9827306f2 0x199c33f867b0216) (w 0x22fa021ca5d0d02 0x15623984750982 0x14c4037c2eb0f2d 0x1ac41c54081918a))) (q (q (w 0x147c0b0804300aa 0x1e5c00d83150642 0x228c00083a7076e 0x4e41e380230ab2) (w 0xac3da802f102a 0x230c1cb863b0102 0x1344018888b09b2 0x1d3c23780da80ab)) (q (w 0x230c02a808581d6 0x156018888b09b2 0xbec5d589bf0059 0x21e4237874f042e) (w 0x19441c7802d8a9e 0x1e40b0847f0a3e 0x1cac1748a5d0966 0x157437a86eb0d0e)))) (q (q (q (w 0x222c085802300aa 0x1ed401788150062 0xb202ac0810056 0x2d7c43c402d8ca2) (w 0x22d204bc3f707f2 0x1e4016809718ee 0x1bd434384b505d2 0x8c2ae86eb0e56)) (q (w 0xbc40a810b0102 0xc4445802b0f6a 0x9441ba801a805b 0xb43ec87fb07f6) (w 0x1b3c36b848107ca 0x8406c835b0006 0x297425984b500a6 0x1a1c357872b05d2))) (q (q (w 0x1f6c2ae86f50dd6 0xc4445810b0046 0xac3da802f102a 0x10a001c08108fa) (w 0xc843588a1902c2 0x10ec00d838b062a 0xe9c1db87970a86 0x8c2ac88a30002)) (q (w 0x4e40178815078e 0x12a4040802b0f6a 0x136446183970c76 0xc26880311116) (w 0x1364461808500aa 0xe018888b0006 0x194c5a485eb0cad 0x15741ce80448043))))) (q (q (q (q (w 0x15ec32689a68057 0x1ab449686f10e2e 0x222c08088c5069e 0xc3b883730046) (w 0x6c18a802f102a 0x153400185590706 0x64461402d8042 0x194a010c021005a)) (q (w 0xca44f0402d8032 0x205407c81011116 0x2ed41db87968063 0x1ab43788023118a) (w 0x3419b803106a6 0x19441d3821910be 0x22d412880030ee2 0x179c40a80210fb2))) (q (q (w 0x6c18a802f005a 0x13441c08382805b 0xe9c0068337005a 0xc2ac885f0036) (w 0xf0c1e9863c805b 0x1bcc0c28061038e 0xca41c08c2b138e 0x6c01784d10706)) (q (w 0x217c19d82190032 0x31bc31e4031874e 0x28641e183b5028a 0xca400c885f0312) (w 0xe9c10c802f0036 0x23a40b388c48087 0x6140bd87b50f2e 0x2054011804303b2)))) (q (q (q (w 0x843ec8771005e 0xc41d3802d10f2 0x203a021c5590006 0x1163da879702ce) (w 0x1dc4011818502f6 0x15601087d90006 0x18ec37183650fcd 0x11fc1908c871526)) (q (w 0xc542ac8c050872 0xedc02240818202 0x2040308b93034e 0x40446280550dde) (w 0xe9c01880431116 0x8c2ac801b0032 0xc3b8802f102a 0xb443c80210fb2))) (q (q (w 0x12c1f881be8043 0x6141e0402d828a 0x6840fc856f01d2 0x3f444587b50612) (w 0xbc40a80f90202 0x1c3a018c0030ee2 0x3b4210843d0666 0x2ed44d3862f01de)) (q (w 0x1c5c09e813f0aba 0x1ab449686730de2 0x6c23e8315069e 0xc4021c4e306e6) (w 0x1dc401088c300de 0x228c01788150006 0x6462b40238046 0xa543ec40318a9a))))))) (q (q (q (q (q (q (w 0xd4c18a832a808b 0xc2025c2510d42 0x11fc1dc40318a8a 0x1c7c4ec89e90c2a) (w 0x1561bb89eb0dc6 0x35c2037c2a90a51 0x1f7a040c54d0552 0xe82042c3771b52)) (q (w 0xbc32880c517da 0x203a04bc66504da 0x194404b87d91532 0x6c332825f0062) (w 0xb5c30a869c812f 0x25c2b785150522 0x2f407f805b08fe 0xddc00d8665189e))) (q (q (w 0x231c2a8854f0062 0x16e017806f0102 0x15443d780551765 0x20fc44f854d1106) (w 0xce202ac02f00b6 0x15601780550aa2 0xac375847f0e39 0xc544dd402b8aba)) (q (w 0x24cc1e8405b8036 0x15407a406f862a 0xd2c3c4805a8103 0x153402a85510102) (w 0x192c3e2801c80b7 0xe40218023062a 0xdcc40e8c4f0036 0xc4040852900b6)))) (q (q (q (w 0x15342a8834b119a 0x47412c401d80aa 0x16e02a86a48073 0x2a4c4d38499031d) (w 0x19cc3708717027a 0xd3c02986ad125a 0x6c18a80a71446 0xc46cf83730056)) (q (w 0x15441a588cd08fa 0x741d180550a9a 0x762a88ced00b6 0xe2015c37305dd) (w 0x1e43ec8bb30432 0x1a0405d82e90ff6 0x21c442b86510056 0x227c2a887af0a9e))) (q (q (w 0x15441a5801d101a 0x762a68055119a 0x154430b80ab0671 0xae00e81e703b6) (w 0x154419c80df00a1 0x13342a2801d0056 0xb4420e401d8032 0x18c12583508057)) (q (w 0x8601088988063 0xc632886af0061 0x15601886e305ad 0x104c1a485170815) (w 0x61c20c405b8466 0x15dc5ef805b021e 0x16e00e80010cca 0x303c01cc6510071))))) (q (q (q (q (w 0x426c88690596 0x8642a688cd003a 0x1cf443389ba80c7 0x2cc4237801b062a) (w 0xb02040c3a700b6 0x25e40380390132 0x28e43482cb0071 0xe404c8093066d)) (q (w 0xf744da8b668073 0x25c051803907c6 0x432880630102 0xc9410c805b003a) (w 0x26ea031c3a70036 0x18c41d88090446 0x6c18a805b0a9e 0x25c5984063874e))) (q (q (w 0xc94031810b1012 0x7400082190036 0x153402d88cd0a9e 0xe46234063874e) (w 0x1ea401382190036 0x740008063004f 0x2ca031c3a70aa2 0x86400d86810072)) (q (w 0x203446f858d05de 0x20642b87af10e2 0x153c00e800100c6 0x18e1d3805b0aa2) (w 0x26454a833717d5 0xa544ca872505e2 0x25e00e80010ca2 0xdea031c01900c5)))) (q (q (q (w 0x2cfc17b808b12f6 0x2cc404b856f07e6 0x740008651100e 0x22e03183a700b6) (w 0x1d3439e886700a9 0x23340858c0f08de 0x26d402a40978a9a 0x28c01c883910b6)) (q (w 0x15bc1f9801b012e 0x74000808b0216 0x16c2a68063119a 0x2743164039874e) (w 0x15bc371871f0966 0x88c26c810b0062 0xe441d887f1012 0x23342a7801d0002))) (q (q (w 0xe9c02d854d00c6 0x154400e8001004e 0x740008081074e 0xe9c02d85510a9e) (w 0x62a880d10032 0xa00cca9f05d1 0x400e80470c86 0x2194000c54500f6)) (q (w 0x761168b828007 0x31da013c0010ca5 0x6fa018c7d90002 0xe629a853702ea) (w 0x1f62023c0730395 0xb9c1c840559ad2 0x18e0008b4880b7 0x418e831f0461)))))) (q (q (q (q (q (w 0x20604c87d880e7 0x27ec00085e304c1 0x2734072408b8002 0x16e4072409781e6) (w 0x2760008c428133 0xb2051c21b04e9 0x72016c1f9151e 0x76088811b0466)) (q (w 0x70a052c001187d 0x404e8a1f09fa 0x8e0118898814f 0xd4c1a8832f06d1) (w 0x14e02982510112 0x3cc00f8001012d 0x7e00080e507fa 0x1abc0d780530365))) (q (q (w 0x419840898d0e 0x2ae0808042812f 0x712057c0010a49 0x428f40b18002) (w 0x2ee00085088167 0x16c205ec0011431 0x461540c38002 0x32e0008bee818b)) (q (w 0xcf2066c0011809 0x463c40d18002 0x26e000809a81a7 0xc7a06cc00107ad) (w 0x421a40db8002 0x37e000895c81bb 0xd62071c0011171 0x417640e78002)))) (q (q (q (w 0x3ae000822081d3 0x1472076c001048d 0x402c40ef8002 0x3c6000829e80b3) (w 0x6aa079c0010505 0x415640f58002 0x6000804e81ff 0xd8a027c1610165)) (q (w 0x10540cf8a770b7a 0x2b43ec40b38bc6 0x40e12b87d8815b 0x2d2054c0a90fb1) (w 0xa643ec40b5856a 0x24e04987d8820b 0x1f62083c2c50fb1 0x5343ec41098ae6))) (q (q (w 0x4460bc87d8821f 0x1f6208bc37d0fb1 0xad405b41199802 0x47666887d8816f) (w 0x1f6208fc2b51511 0x18c3ec40df81be 0x48615a877e80c7 0x1f62091c2b50809)) (q (w 0x26dc3ec4125842a 0x4ae35187d8824f 0x1f62097c2b504dd 0xad407740bf817e) (w 0x35606a87d881df 0x1f6209ccc2f0fb1 0xadc3ec413d91d6 0x25e04b87d8827f))))) (q (q (q (q (w 0x2b9201ec0130079 0x4c0e680b10e52 0x5260538b2a8283 0x2e4a075c0eb0395) (w 0x13d4144414b83fe 0x3de12880f6829b 0x53e2f185c1080d 0xe9a0a9c337074d)) (q (w 0x6141d3415582f6 0x5661d783a682af 0xe9a0adc3ab074d 0xec41d3415f82de) (w 0x11602283a682c7 0xe9a082c105074d 0xc941d34165876a 0x5be1d483a682cf))) (q (q (w 0x24a20b8c3bb074d 0x9dc1d3417592ea 0x30e06183a682ef 0xe9a0bcc371074d) (w 0x3741d340d981b2 0x37e06f83a681bb 0xe9a0bdc619074d 0x48c1d341218242)) (q (w 0x5f64d283a68247 0xe9a073c0e7074d 0x10441d340ef81de 0x60e4ba82788303) (w 0xe9a0c2c9c7074d 0x10641d3405980b2 0x1b603683a6830f 0xe9a0c4c33b074d)))) (q (q (q (w 0x2f1c1d3418f967a 0x5ce0b983a68323 0xe9a09ec13d074d 0x7ac1d3416d82da) (w 0x6560d383a68327 0x222029c97500a5 0xa04092408992ea 0x1182092c55b01ae)) (q (w 0x54c11541978802 0xdbc426413d827a 0xb8c09c41998c86 0x66e0b7801a8273) (w 0x354056803308c1 0x66c0c4801b02a6 0x192019c00d01ae 0x7e4035836b01e2))) (q (q (w 0x15603c805480cb 0x194313835d01b5 0x1ae1b5838503f2 0xd840988427011d) (w 0x51407281710346 0x14096896d01fe 0x7640d08001017a 0x1541a9408f83f2)) (q (w 0x1abc343810b05d2 0xce019826880ab 0x1a1c35282e919d9 0x18c01940d58dc6) (w 0x8c405681248067 0x35c0bb818f02c6 0x5bc55a811681b7 0x45e0ad801a81e3)))))))) (q (q (q (q (q (q (w 0x392092c1730cdd 0xb446bc412d832e 0x2b409641718a6a 0x15bc4a7813d0b82) (w 0x5c406b800d01b6 0x15bc1ab40ad8066 0x35e019817103f2 0x1a9206dc1050279)) (q (w 0x92c1a5828b026a 0x43c007805d19f6 0x35c46680ad02ca 0x8c423f8315031e) (w 0x15bc06d816302ee 0x31c4eb412d8066 0x83c109834b166e 0x4b409386a518fa))) (q (q (w 0xc546cf80ad01ae 0x36c0b180270606 0x1d2096c0330ade 0x4b403c8ced0516) (w 0x2b406b88cd08fe 0xcc0b88ab50522 0xa2c3b440758ade 0x174266807919da)) (q (w 0x444098810319f6 0x63c6cf88cd02ca 0x31c463410382c6 0x40c67686a50216) (w 0x66c6cf8163062a 0x2b406b88cd00ea 0x267a03ac1170066 0x4e427d40ad8332)))) (q (q (q (w 0x36c0d480f10256 0x7340b282eb031a 0x4ac02b84fa818f 0x14dc06381630262) (w 0xbac0c681711226 0x15bc01981cd02ca 0x73463e8032818f 0x31e03a80c70396)) (q (w 0x144c2ba815b058d 0x14dc07a40d788c6 0xcc0e680d71226 0x35e063815500ea) (w 0x31c06b81550395 0x6841d6407580ea 0x34419640c781f2 0x18402e40d183f2))) (q (q (w 0x11fc19f80af019a 0x1b8c25a84b709a2 0x33b435280550516 0x5940988395062a) (w 0x3444668163031a 0xe54613811d018e 0x58c0c681650262 0x66c0bb8163021e)) (q (w 0x2be0198075031a 0x3e41a584ed0359 0x35e2768380818f 0x1722057c117015d) (w 0x4ec46640f1851a 0x38a07ac4d109da 0x8a406880f3028e 0x13b454781f90342))))) (q (q (q (q (w 0x6a403b8a5281c7 0x11408280db020e 0xec06040778212 0x1dc09383c516da) (w 0x2040a9403b82f6 0xee0bd803b0126 0x11410686b70351 0x92c1aa80cc808b)) (q (w 0xc54093805d000a 0xd9c02d400596da 0x2edc48a87490922 0x11c425a84b702d2) (w 0x1b8c380807913ae 0xa2c0858055000a 0xc5459b81510d4a 0x87c0228ced16da))) (q (q (w 0x14dc0e1817b0076 0x2bc53b8ab90a72 0x38c466817900c6 0x1d408e80270212) (w 0x3c401a403b8066 0xd4c1b2824b0c72 0x176418a832114e6 0x1e4676801b0d4a)) (q (w 0x3d437180d50d5e 0x2f406e80d908fe 0x70c20780c70172 0xec27e85010286) (w 0x47403180e3119a 0xcc03a80270212 0x4c409f83228077 0x18f41a985c30496)))) (q (q (q (w 0x11c434083650cce 0x1a940858a5d1472 0x70c0bc8b3702a2 0x35c4668159062a) (w 0x29dc289831d02a6 0x424031811d02c2 0x1d401d82f9004e 0x24da022cced0066)) (q (w 0x31c67688cd0516 0x11426884ed0a02 0xcc08e803b02c2 0x118c27d403b80ea) (w 0x13f428081c30fa2 0xec0e68c7d014a 0x46201dc03300ea 0x2b940bf80a90d2a))) (q (q (w 0x1d72022c157012e 0x4040ca80df0152 0x254019405581f2 0x2e4c06f405b8076) (w 0x5bc002405d82da 0x1a9414580a900aa 0x7f40c4801b02a6 0x17403180450412)) (q (w 0xec0b688cd00b6 0xec0ab80bf0066 0x62002c03104fe 0xa8406c403186de) (w 0x85c024403385e6 0x178c230403b8726 0x12c25b404580f2 0x1fec49a82d68093)))))) (q (q (q (q (q (w 0x1560b280a08097 0x2d202dc079087d 0x17657280b10052 0x2446bf814b15c9) (w 0x1261fc804880c7 0x1f40f880e902d5 0x2c45728029013e 0x26e203ac1cd0326)) (q (w 0x39c57440778382 0x20f2040c1a103b2 0x1a9459b808d0382 0x33b42668005118e) (w 0x1c091409184fe 0x7c40af80630282 0x2b92003c005021a 0x2f403080ff0346))) (q (q (w 0x7e41a1800103b2 0xc15f806382ae 0x6c145806e8127 0x1a94266836d0202) (w 0xc4638093119a 0x1be03d809104d2 0x5f2049c00304d1 0x63419483850aea)) (q (w 0x24c2b780978036 0x1b62049c06f0122 0x286266809f862a 0x27c00d40a58036) (w 0x1ddc07b876e813f 0x6c18a8005013e 0x24c0038003119a 0x244463826900de)))) (q (q (q (w 0x2064042881a813f 0x231c04f875f101a 0x24c003806f18ae 0xc543a940078122) (w 0x233400d8151099a 0x504463844d005a 0x9c0ab800501de 0xe6a037c0070122)) (q (w 0x294406883c30fa6 0x9c0c0800302ae 0x233436c84cc810b 0x6040bd8315010a) (w 0x3bc0a088c700de 0x11ac0138157000a 0x1e35280070122 0x231a000c0390001))) (q (q (w 0x55c4668141014a 0x1a94002809101de 0x68407c80768073 0xe426686a502a2) (w 0x140778141118e 0x1a9201cc09102ae 0x1ac466801b0142 0x1c01c80030ade)) (q (w 0x2440ab80ef0282 0x1e13f8005118e 0x64457282a7023d 0x2c3c003403982ae) (w 0x1c47b829280df 0x1403b8150810b 0xc9c04c4077899a 0x1a92048c63b0c7a))))) (q (q (q (q (w 0x113c02c809380ee 0x164042834b118e 0x2160018007089e 0x51420481290621) (w 0x1b411480c502a6 0x34227805903f2 0xd2c04988c680db 0x113c02c856f00da)) (q (w 0x53a049c085000e 0x24c2b7802b00da 0x1aa042c085000e 0x21403780938ade) (w 0x266003844f00b2 0x239436e84df0305 0x1a0412688bb05b6 0xba45db801911c6))) (q (q (w 0x1e44bb8a32813f 0x27c2f184df062a 0x1dc6cf84cd0036 0x1a942278059000a) (w 0x208c04c88cd0696 0x164042806f118e 0x1be6768007089e 0x11e03780470671)) (q (w 0x1a9426689b902a1 0x484186831501f2 0x1640ab800d0246 0x231c13d8005089e) (w 0x54a037c007008e 0x6c0ab800d05a6 0x6240ab814080ef 0x11c003844f00b2)))) (w 0x59c0a0400780de 0xe600281570072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040455223410704538),(1,1974503),(2,1589294),(3,13020692632),(4,98967590600839),(6,1695883),(7,98967590600843),(9,1761313),(11,1116999370014802054),(12,26296202859673312393682958),(13,178),(14,69823399115048315708956810),(15,7933054828629255012505),(16,136904231624810),(17,15033966698),(18,8486511185785705512993),(19,238),(21,16711958741),(22,1121523315909517506),(23,1581239),(24,299607786041963093164753674254),(25,16644456595),(28,7158156443703089233953),(29,7121204404911619604625),(30,704545),(31,9664552976),(33,299611716231468458128246513686),(34,132505044303887),(36,7261949482789720653150694150627350),(37,2454426607009606124568040807063574),(39,14765670427),(40,1008893188419813409),(41,6287829258592844106737360927113231),(42,67706967152371988178370593),(43,524948239032007570891998462097),(45,127007485648911),(46,62265583384414002365939759),(49,1008924528259743903),(50,9150602992286243930250),(51,869293695404589086),(52,195611150781995882031524077590),(53,1117016966831816886),(54,75263971167719715201335448),(56,12214255649),(57,8338919228696480071814),(58,8265073695708532654113),(59,118211393110175),(61,1835104),(62,1008911880117420065),(64,7933027793284508106904),(67,1121524415488270546),(68,1072090532207275337998464704534),(69,1117025214175764622),(71,2776747705945126509629984150266243387629977746),(72,9187518998982226886840),(73,1117019165855072438),(74,123708078547097),(75,1117016966831718559),(77,127007485730951),(78,123709555220625),(81,123708078825625),(83,1121520015294079121),(85,299611716231612585960907448345),(86,1116998268824789047),(88,87971601793174),(89,9187564042676491378882),(91,927828394321764399),(92,963870386419859607),(93,9150598488137598763160),(94,14094540954),(97,14094516363),(100,9664602209),(101,87421443252359),(105,14094123101),(112,869296444452053131),(113,41376886882631254195701509647691399322),(114,116561924391106),(117,8301908637060728823841),(118,1121520015294079133),(119,13825630255),(125,16107962512),(145,873782999367335983),(146,8265006123571911639073),(151,1035927981061693487),(152,98968060395688),(154,26297162157928486757777430),(164,616562148799678695181371695158),(166,1121523315238363289),(167,75264524637599770397499586),(168,1966192),(169,106664641511558),(170,1286299),(171,1302683),(173,1466523),(175,10671595675),(177,11946770586),(178,1581229),(179,1466515),(186,10537361542),(188,16711958709),(194,14094516383),(195,12282183830),(196,1589395),(197,123158187483167),(198,181),(200,11946770591),(201,113810192195723),(208,14429667478),(220,16107815009),(225,123709890822338),(238,1581237),(252,1761491),(273,9150512907648506642489),(274,136903627317395),(276,15168364722),(279,873792345753075846),(282,86444025922149901821804566),(297,123708078497937),(306,869296444452053127),(317,1974479),(318,15436062822),(319,183),(343,136905372786861),(350,83566574952471),(356,6789212565475876470904),(358,54103894787536067051593742),(373,1581213),(380,1269899),(384,869295894763405457),(388,15503909014),(390,932332544376094855),(400,16443400371),(401,1179664),(417,14430060698),(418,54408192786752015330115617),(422,279794095989347741577211330592),(432,14497276102),(466,9187555036027126481075),(484,3732409073848838952774638649884808),(525,136903627317383),(527,123709487784071),(553,23879015370789649801011222),(561,123709823656081),(574,115),(614,1245208),(637,711654513233231905),(645,87971601719435),(652,1080969473349263407),(695,1884387),(738,1117024664621465800),(748,9799024774),(761,963853891463290969),(819,3449143),(821,3514655),(830,3383583),(850,1490998),(852,4464580488031405129753),(861,2398292928205429145614),(878,3449175),(880,3514711),(888,3514721),(894,3449191),(929,8265069192107898028065),(960,131955220775009),(1010,932333094467477639),(1013,98967590600828),(1021,10551893420373096783894),(1042,1080950781651836958),(1043,123159127916668),(1115,1121502421430042769),(1117,9150620988537844391975),(1123,1572928),(1126,1753174),(1174,3383607),(1175,19647110851799450076315670),(1181,2547999),(1208,26599578080260235488075790),(1215,14508844000472858901004302),(1250,1013416029702013078),(1286,505132735110898818910633672840),(1291,12986944727638752886809),(1297,16926990841650492131688462),(1301,1040449725517127830),(1305,26599578080273431238426646),(1309,26599578134303431016497166),(1326,10551929453568162258970),(1338,3579082729848245256224),(1339,15101296856),(1351,136904298913997),(1366,26296534905579585849786399),(1373,123709488177312),(1394,87971601793166),(1414,1121523315305160857),(1415,1892559),(1419,16926990841650492131713038),(1435,1687630),(1493,106114214731921),(1499,26296202859679909463449614),(1500,927828392241012766),(1509,87971601784979),(1523,1008919579114733632),(1635,124806650757288),(1654,1294366),(1682,1855545173246074912),(1684,1121523315305357481),(1695,1013416029702013070),(1731,123709823656095),(1743,2031736),(1748,37783396393906147640672288),(1757,26296534901072136723750926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ea023c0490009 0x9c2f0815108da 0x13401a80728093 0xc841f785370b2e) (w 0x34a431d80910c7a 0x1c0538027074a 0x11fc04385a4806b 0x13444b88a3b07ee)) (q (w 0xe9405380b7006a 0x2c5c1a983650496 0x2e400d8189062a 0x199c024802d119a) (w 0x1404687fb0d02 0x3f40038027005e 0x19a01ac4cd166e 0x209410e88b703ba))) (q (q (w 0x1eac3db8bb90f5e 0x12600380270bc2 0x205c23681491019 0x178402480351012) (w 0xd60038027005e 0xbc040815b0451 0x22f2024c56f000e 0x2334023804d84fa)) (q (w 0x199c36e86fd0092 0x1415e87fb0d02 0xbc3528b37006a 0x133201acced000e) (w 0x2346cf801b059a 0xbc01a86a5000a 0xd66768b37000e 0x13c0d74049961e)))) (q (q (q (w 0x285c335847f0a4e 0x1b8c37a86ad0966 0x22f4128808906a6 0x8403d86430be6) (w 0x133467680fd000a 0x1b4466801b062a 0xd4024847d0ade 0x1fc01f4021800e)) (q (w 0x1ab433581b3046a 0x29c026825106a6 0x133407e83150042 0x1240028ced0036) (w 0x1c01786a5000e 0xfe01780928043 0x1e42d6808b02a1 0xdcc12880190d52))) (q (q (w 0x23346cf84cd009a 0xd40038005007e 0x6667680210092 0x1a92010c18d0011) (w 0x66003802f0032 0x8c32187811141 0x1c01385e70006 0xac03b8062804f)) (q (w 0x11fc06940358ade 0x1b8437884b3142e 0x40412883530d5a 0x133445085f3009a) (w 0xc543218035119a 0x9c00d802302ae 0x9e0038019000a 0x367c45880430f3d))))) (q (q (q (q (w 0xc2407c84cd00f6 0x8c321802705d6 0x2ac3cf4035800e 0x13344508d9f1162) (w 0xfe0118643119a 0xfc04b80350add 0x64175802f004e 0x2aec0994027800e)) (q (w 0x271469f81c30052 0x8240c481571b0e 0x1c00c802f004e 0x66003802f0d4a) (w 0x1c00c82eb00a1 0x29c07684fa804f 0xd600380270032 0x10ac00783451419))) (q (q (w 0xd405d80e500ae 0x13ec0b2809d0026 0x9c00c81cd05d6 0x118c29a818d000e) (w 0x9c00c82eb09f6 0xbc01c4013800e 0x4c00c81cd000e 0x13646d48a74800f)) (q (w 0x24b40298a5c8027 0x42c23e80050cfa 0x1fec49d80468033 0x42c04487010dc6) (w 0x22ea013c47d000a 0x684466403586de 0x6e201cc0f90216 0x36ea01fc007029a)))) (q (q (q (w 0x340a9805b05c2 0x1400d81510372 0xc03d803f119a 0x30c2218542807f) (w 0x106c0fc85d900e6 0x10e0c4802b000e 0x664bf80191a49 0xb8402188cd0216)) (q (w 0x15bc026815104a2 0x2cda023c03f000a 0xfdc218801f08a6 0x7e41b08343017a) (w 0xac002800709ea 0xb8400c40498ade 0x14026815104a2 0xe402488cd0033))) (q (q (w 0xe601f804702aa 0x5d40a9800d011d 0x106c11282290086 0x15bc0158179000e) (w 0x1340138b36808f 0xe402388cd029e 0x231c01f856f0056 0x88a01ccced0d4a)) (q (w 0x11b44978153001a 0xc2417080f90236 0xc54003800502a2 0xfe463801b00f6) (w 0xdbc18a82e1125d 0x11e6cf801b02a2 0x231c01f88cd0216 0xc01c86a5000a)))))) (q (q (q (q (q (w 0x1260568d9e807f 0x23403480351445 0x22041fb8044806b 0x12c0098a33176e) (w 0x12402384d9062a 0x367c00d807b009a 0x1a9400288c70216 0xfc2b7806b119a)) (q (w 0x62c13f8ced0072 0x14dc53b401399da 0x146449783650122 0x2334098810b055e) (w 0x14040168b0d04a6 0xb618a8007000a 0x420f82f90bb1 0x2332000c189000e))) (q (q (w 0xb40248001155a 0x6c18a818d0026 0x38a000c8c70d4a 0x106c00f85d905f2) (w 0xac0c48007151e 0x2cc00c401f8ade 0x23340858027166e 0x1344638013003e)) (q (w 0x2cda00cc6a50002 0xc401a80790116 0xd3446681510216 0x646cf804900d6) (w 0x42b7804d04a2 0xc5400286a5118e 0x1c0758ced0036 0xc32000c27f0026)))) (q (q (q (w 0x32403d40138226 0x32c28585d88033 0x1c0a8801903fe 0xe00181890002) (w 0x55c00680130245 0x492009c007000a 0x660e680750fca 0x140ab850b0245)) (q (w 0x400380cb03fe 0x20c16f86ba803f 0x2cdc352832304a2 0xc0028be7009a) (w 0x4e0008013003e 0xc5409a847f0309 0x3e4030805f02c6 0x2c402e8ae507f2))) (q (q (w 0x640af82510e86 0x1f40e6803d00e2 0xc00f8013004a 0xe0008007000a) (w 0x40018095000d 0x4540ab81868007 0x600380010006 0x2eac0b2818d198d)) (q (w 0x6a001c0070002 0x77445b81650592 0x410b8629072e 0x6343f54013800e) (w 0x63400740198c86 0x3c0108016801f 0x1c0008bab02ca 0xec17583c88037))))) (q (q (q (q (w 0x59400780e10082 0xbc09b8017031a 0x3e0038001042e 0x1407780130035) (w 0x5e0b380328027 0xa3c0ae84290b89 0x1c002812f0052 0xc1c0678001005e)) (q (w 0x85c01b82650012 0x3a004c0070002 0x63402a400f802e 0x5e00380011756) (w 0x8c0098643104d 0x54c0c840138002 0x2c40898bcb045e 0x1c000820102ae))) (q (q (w 0xbac00180428037 0x7451540038002 0x7e400180650ade 0x34000802f000e) (w 0x6401140038026 0x410b88b702ca 0x26c0074019800e 0x3e00180190026)) (q (w 0x1c7c31783650601 0x16b404484d90012 0x367c0c685d90216 0x1340a881890d4a) (w 0xbc23e800519da 0x340038001042e 0xc00c88cd0026 0x2001c07b001e)))) (q (w 0x3ec001801705d6 0xc13d80128007 0x8040c9801a8007 0x400380130006) (w 0xc05180068007 0xe00580018002 0x2002c0110001 0x1400185d9002a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574599 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4034,(R u1 Z15 1),(R u1 Z15 1)⟩,Z809,Z1779,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z309,(R Z4113 u126 126),Z309,Z309⟩,(R u82 Z1000 82),(R Z2089 u45 45),Z3463⟩,⟨Z522,Z1222,Z2268,Z3792⟩,⟨Z658,Z1425,(R u98 (R u82 Z2586 82) 98),Z3943⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,Z825,(R u34 Z1815 34),Z2995⟩,⟨⟨Z336,(R Z4140 u126 126),Z336,Z336⟩,Z1076,(R u98 Z2152 98),Z3557⟩,⟨Z551,Z1274,(R (R u109 Z2326 109) u125 125),Z3866⟩,⟨(R u94 Z711 94),Z1446,(R Z2641 u123 123),Z3962⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u82 Z909 82),(R u40 (R u34 Z1918 34) 40),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z380,(R Z4159 u117 117),Z380,Z380⟩,Z1156,Z2209,Z3620⟩,⟨Z593,(R u94 (R u82 Z1325 82) 94),Z2370,Z3905⟩,⟨(R Z771 u95 95),(R (R u94 Z1548 94) u126 126),Z2692,Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4096,(R u65 Z233 65),(R u65 Z233 65)⟩,Z960,(R Z2009 u104 104),Z3325⟩,⟨(R u65 Z443 65),Z1191,Z2235,Z3722⟩,⟨Z618,(R (R Z1392 u95 95) u123 123),Z2474,Z3924⟩,⟨Z787,(R u98 (R u65 Z1694 65) 98),(R u127 Z2837 127),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z813,Z1790,Z2947⟩,⟨⟨Z317,Z4118,Z317,Z317⟩,(R u82 Z1010 82),(R u109 Z2103 109),Z3488⟩,⟨Z530,Z1226,Z2273,Z3823⟩,⟨(R u109 Z664 109),Z1429,(R (R Z2615 u55 55) u59 59),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z3071⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3572⟩,⟨Z557,Z1285,Z2341,Z3875⟩,⟨(R u94 Z716 94),(R u94 Z1478 94),(R Z2646 u123 123),Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4076,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z401 u104 104),Z4163,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1167,(R Z2219 u123 123),Z3639⟩,⟨Z598,(R u94 (R u82 Z1332 82) 94),(R u127 Z2416 127),Z3910⟩,⟨(R Z775 u95 95),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2696,Z3988⟩⟩,⟨⟨⟨Z244,Z4100,Z244,Z244⟩,Z964,(R u40 Z2016 40),Z3335⟩,⟨(R u65 Z450 65),Z1200,Z2253,Z3756⟩,⟨(R Z643 u45 45),Z1397,(R (R Z2486 u104 104) u128 128),Z3929⟩,⟨Z791,(R u98 Z1730 98),(R u127 Z2850 127),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4043,(R u65 Z30 65),(R u65 Z30 65)⟩,Z817,Z1794,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z328,Z4122,Z328,Z328⟩,Z1023,(R u34 Z2119 34),Z3496⟩,⟨Z542,Z1230,(R u109 Z2307 109),Z3848⟩,⟨(R Z694 u30 30),Z1436,Z2621,Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z864 65) 82),Z1852,Z3111⟩,⟨⟨Z347,(R Z4151 u126 126),Z347,Z347⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2191 u47 47) u59 59),Z3587⟩,⟨Z561,(R u18 Z1296 18),Z2345,Z3897⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2673,Z3974⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4080,(R u1 Z195 1),(R u1 Z195 1)⟩,Z935,(R u40 Z1965 40),(R u127 Z3260 127)⟩,⟨⟨(R Z405 u104 104),(R Z4167 u126 126),(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1177 u95 95),Z2223,Z3684⟩,⟨Z605,(R (R Z1366 u31 31) u59 59),(R u127 (R u109 Z2424 109) 127),Z3914⟩,⟨Z779,(R u94 Z1643 94),Z2755,Z3995⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,Z970,(R u40 Z2021 40),Z3385⟩,⟨Z486,Z1211,Z2257,Z3762⟩,⟨(R u109 Z648 109),Z1402,(R Z2537 u117 117),(R Z3935 u117 117)⟩,⟨Z795,(R u98 Z1736 98),(R u40 Z2875 40),Z4021⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z821,(R u34 Z1801 34),Z2978⟩,⟨⟨Z332,(R Z4136 u117 117),Z332,Z332⟩,Z1063,(R u34 Z2137 34),Z3540⟩,⟨Z546,Z1262,(R u109 Z2317 109),Z3860⟩,⟨Z702,Z1440,Z2632,Z3957⟩⟩,⟨⟨⟨Z173,Z4066,Z173,Z173⟩,(R u82 Z902 82),(R Z1901 u117 117),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z351,Z4155,Z351,Z351⟩,(R (R Z1151 u31 31) u55 55),Z2197,Z3616⟩,⟨Z565,(R u82 Z1316 82),(R u109 Z2359 109),Z3901⟩,⟨Z754,(R u94 Z1532 94),Z2681,Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4090,(R u65 Z225 65),(R u65 Z225 65)⟩,Z950,(R Z2005 u104 104),Z3319⟩,⟨(R u1 Z424 1),Z1182,Z2229,Z3706⟩,⟨Z614,Z1375,Z2435,Z3918⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2776,Z4006⟩⟩,⟨⟨⟨Z300,(R Z4109 u117 117),Z300,Z300⟩,(R u18 Z985 18),(R u40 Z2029 40),Z3449⟩,⟨Z512,Z1215,Z2262,Z3774⟩,⟨(R u109 Z653 109),Z1420,(R u34 (R u18 Z2560 18) 34),(R Z3939 u126 126)⟩,⟨Z805,Z1763,(R Z2907 u128 128),(R Z4029 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4035,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z810,Z1780,Z2912⟩,⟨⟨Z310,Z4115,Z310,Z310⟩,(R u82 Z1007 82),Z2093,Z3464⟩,⟨Z524,Z1223,Z2269,Z3794⟩,⟨(R u109 Z659 109),Z1426,(R u98 (R u82 Z2587 82) 98),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,Z827,(R u98 Z1827 98),Z3007⟩,⟨⟨Z340,(R Z4143 u117 117),Z340,Z340⟩,(R u18 Z1089 18),(R u98 Z2154 98),Z3559⟩,⟨Z554,Z1277,(R (R u109 Z2327 109) u125 125),Z3868⟩,⟨(R u94 Z713 94),Z1447,(R Z2642 u123 123),Z3964⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,(R u82 Z910 82),(R u98 Z1936 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z385,(R Z4160 u117 117),Z385,Z385⟩,Z1158,Z2211,Z3632⟩,⟨Z594,(R u82 Z1328 82),(R Z2381 u126 126),Z3906⟩,⟨Z772,(R (R u94 Z1551 94) u126 126),Z2693,Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,Z961,Z2010,Z3327⟩,⟨(R u65 Z446 65),Z1192,Z2242,Z3724⟩,⟨Z619,(R (R Z1393 u95 95) u123 123),(R (R Z2482 u104 104) u128 128),Z3925⟩,⟨Z788,(R u98 (R u65 Z1695 65) 98),(R u127 Z2840 127),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,Z814,Z1791,Z2948⟩,⟨⟨Z318,(R Z4119 u117 117),Z318,Z318⟩,(R u82 Z1011 82),Z2106,Z3489⟩,⟨Z531,Z1227,Z2275,Z3829⟩,⟨Z665,Z1430,(R (R Z2616 u55 55) u59 59),Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z344,Z4148,Z344,Z344⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2161 98),Z3575⟩,⟨Z558,Z1286,Z2342,Z3881⟩,⟨Z719,(R u94 Z1479 94),Z2647,Z3969⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u98 Z1950 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z402 u104 104),(R Z4164 u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1168,(R Z2220 u123 123),Z3641⟩,⟨Z599,Z1341,(R u127 Z2418 127),Z3911⟩,⟨(R Z776 u95 95),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2697,Z3992⟩⟩,⟨⟨⟨Z275,(R Z4101 u126 126),Z275,Z275⟩,Z966,(R u40 Z2017 40),Z3337⟩,⟨(R u65 Z452 65),Z1202,Z2254,Z3758⟩,⟨Z645,Z1399,(R (R Z2487 u104 104) u128 128),Z3931⟩,⟨Z792,(R u98 Z1731 98),(R u127 Z2852 127),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,Z818,Z1795,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z329,(R Z4123 u126 126),Z329,Z329⟩,Z1048,(R u34 Z2122 34),Z3505⟩,⟨Z543,Z1231,(R u109 Z2309 109),Z3849⟩,⟨(R Z695 u30 30),Z1437,Z2623,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z866 65) 82),(R u109 Z1880 109),Z3112⟩,⟨⟨Z348,(R Z4152 u126 126),Z348,Z348⟩,(R u94 (R u82 Z1120 82) 94),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z562,(R u18 Z1297 18),(R Z2354 u45 45),Z3898⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 Z1527 94),Z2678,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4081,(R u1 Z205 1),(R u1 Z205 1)⟩,Z940,(R (R Z1984 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z411 1),(R Z1179 u95 95),Z2224,Z3691⟩,⟨Z606,(R (R Z1367 u31 31) u59 59),(R u127 Z2425 127),Z3915⟩,⟨Z780,(R u94 Z1644 94),Z2757,Z3996⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u18 Z972 18),(R u40 Z2025 40),Z3437⟩,⟨Z497,Z1212,Z2258,Z3763⟩,⟨Z650,Z1404,(R Z2539 u117 117),Z3936⟩,⟨Z796,(R u98 Z1739 98),(R u40 Z2878 40),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4049 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z822,(R u34 Z1802 34),Z2989⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,(R Z1071 u117 117),(R u98 Z2145 98),Z3542⟩,⟨Z547,Z1265,(R u109 Z2320 109),Z3861⟩,⟨(R u94 Z703 94),Z1441,Z2633,Z3958⟩⟩,⟨⟨⟨Z174,Z4067,Z174,Z174⟩,(R u82 Z903 82),Z1905,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z352,Z4156,Z352,Z352⟩,(R (R Z1153 u31 31) u55 55),Z2200,Z3617⟩,⟨Z587,(R u94 (R u82 Z1319 82) 94),(R u109 Z2362 109),Z3902⟩,⟨Z755,(R u94 Z1534 94),Z2682,Z3979⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,Z951,(R Z2006 u104 104),Z3321⟩,⟨(R u1 Z426 1),Z1184,Z2230,Z3716⟩,⟨Z615,Z1381,(R u40 Z2446 40),Z3919⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2795,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z302,Z4110,Z302,Z302⟩,(R u82 Z997 82),(R u40 Z2031 40),Z3452⟩,⟨Z513,Z1216,Z2265,Z3784⟩,⟨(R u109 Z654 109),Z1421,(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨Z806,Z1769,(R Z2908 u104 104),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,Z811,Z1782,(R u61 Z2918 61)⟩,⟨⟨Z314,Z4116,Z314,Z314⟩,(R u82 Z1008 82),(R u109 Z2096 109),Z3465⟩,⟨Z525,Z1224,Z2270,Z3799⟩,⟨(R u109 Z660 109),Z1427,Z2594,Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R Z3016 u126 126)⟩,⟨⟨Z341,(R Z4144 u117 117),Z341,Z341⟩,(R u82 Z1103 82),(R u98 Z2157 98),Z3560⟩,⟨Z555,Z1280,(R (R u109 Z2328 109) u125 125),Z3873⟩,⟨(R u94 Z714 94),(R u61 Z1466 61),(R Z2644 u123 123),Z3965⟩⟩,⟨⟨⟨Z186,(R Z4074 u117 117),Z186,Z186⟩,(R u82 Z912 82),(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z391,(R (R Z4161 u117 117) u126 126),Z391,Z391⟩,Z1159,(R Z2217 u123 123),Z3635⟩,⟨Z595,(R u82 Z1329 82),(R u127 (R u109 Z2411 109) 127),Z3907⟩,⟨(R Z773 u95 95),(R (R u94 Z1552 94) u126 126),Z2694,Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4098,(R u65 Z238 65),(R u65 Z238 65)⟩,Z962,(R u40 Z2013 40),Z3328⟩,⟨(R u65 Z447 65),Z1196,Z2250,Z3745⟩,⟨Z620,Z1394,(R Z2484 u128 128),Z3927⟩,⟨Z789,(R u34 Z1720 34),(R u127 Z2841 127),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,Z1792,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z320,Z4120,Z320,Z320⟩,(R u82 Z1012 82),(R u109 Z2109 109),Z3493⟩,⟨Z539,Z1228,(R u109 Z2303 109),Z3830⟩,⟨Z671,Z1432,(R (R Z2619 u55 55) u59 59),Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z345,Z4149,Z345,Z345⟩,(R u82 Z1114 82),(R u98 Z2163 98),Z3578⟩,⟨Z559,Z1288,Z2343,Z3895⟩,⟨Z724,(R u94 Z1481 94),Z2652,Z3970⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4078 u126 126),(R Z193 u66 66),(R Z193 u66 66)⟩,Z922,(R Z1955 u104 104),(R u61 Z3183 61)⟩,⟨⟨(R Z403 u104 104),Z4165,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1171,(R Z2221 u123 123),Z3642⟩,⟨Z600,(R (R Z1363 u31 31) u59 59),(R u127 (R u109 Z2420 109) 127),Z3912⟩,⟨Z777,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2699,Z3993⟩⟩,⟨⟨⟨Z276,(R Z4102 u126 126),Z276,Z276⟩,Z967,(R u40 Z2019 40),Z3339⟩,⟨Z471,Z1205,Z2255,Z3759⟩,⟨Z646,Z1400,Z2488,Z3933⟩,⟨Z793,(R u98 Z1732 98),(R Z2855 u117 117),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4045 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z819,Z1796,Z2965⟩,⟨⟨Z330,Z4134,Z330,Z330⟩,Z1051,(R u34 Z2134 34),Z3517⟩,⟨Z544,Z1235,(R u109 Z2313 109),Z3854⟩,⟨(R u94 Z700 94),Z1438,Z2624,Z3954⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u18 (R Z900 u2 2) 18),(R u109 Z1887 109),Z3113⟩,⟨⟨Z349,(R Z4153 u117 117),Z349,Z349⟩,Z1129,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z563,(R u18 Z1302 18),(R u109 Z2356 109),Z3899⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 Z1528 94),Z2679,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4082,(R u1 Z211 1),(R u1 Z211 1)⟩,Z948,Z1996,Z3317⟩,⟨(R u1 Z414 1),(R Z1180 u95 95),Z2227,Z3697⟩,⟨Z612,Z1369,(R u127 Z2427 127),Z3916⟩,⟨Z781,(R (R Z1657 u95 95) u128 128),Z2767,Z4000⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4107,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z974 18),(R u40 Z2026 40),Z3439⟩,⟨Z498,Z1213,Z2259,Z3764⟩,⟨(R u109 Z651 109),Z1407,(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨Z797,(R u98 (R Z1745 u66 66) 98),(R (R Z2881 u55 55) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,Z823,(R u40 (R u34 Z1811 34) 40),Z2990⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,(R Z1072 u117 117),(R u98 Z2148 98),Z3543⟩,⟨Z548,Z1268,(R (R u109 Z2323 109) u125 125),Z3863⟩,⟨Z704,Z1442,Z2636,Z3959⟩⟩,⟨⟨⟨Z175,Z4068,Z175,Z175⟩,(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z353,(R Z4157 u126 126),Z353,Z353⟩,(R (R Z1154 u31 31) u55 55),Z2203,Z3618⟩,⟨Z588,(R u82 Z1322 82),(R u109 Z2364 109),Z3903⟩,⟨Z757,(R u94 Z1538 94),Z2690,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4093 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z952,(R Z2007 u104 104),Z3323⟩,⟨(R u65 Z437 65),Z1187,Z2232,Z3719⟩,⟨Z616,(R (R Z1389 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3921⟩,⟨Z785,(R u98 (R u65 Z1689 65) 98),(R (R Z2801 u117 117) u126 126),(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z305,Z4111,Z305,Z305⟩,(R u82 Z998 82),(R u40 Z2034 40),Z3460⟩,⟨Z518,Z1217,Z2266,Z3787⟩,⟨Z656,Z1423,(R u98 (R u82 Z2577 82) 98),Z3941⟩,⟨Z807,Z1777,(R (R Z2909 u104 104) u128 128),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,Z1789,(R u61 Z2919 61)⟩,⟨⟨Z315,Z4117,Z315,Z315⟩,(R u82 Z1009 82),(R u109 Z2102 109),Z3467⟩,⟨Z529,Z1225,Z2271,Z3816⟩,⟨(R u109 Z663 109),Z1428,Z2604,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R Z3017 u126 126)⟩,⟨⟨Z342,Z4146,Z342,Z342⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2158 98),Z3561⟩,⟨Z556,Z1282,Z2329,Z3874⟩,⟨Z715,(R u61 Z1467 61),(R Z2645 u123 123),Z3966⟩⟩,⟨⟨⟨Z187,Z4075,Z187,Z187⟩,(R u82 Z914 82),(R u98 Z1938 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z400,Z4162,Z400,Z400⟩,Z1161,Z2218,Z3637⟩,⟨Z597,(R u94 (R u82 Z1331 82) 94),(R u127 Z2414 127),Z3909⟩,⟨(R Z774 u95 95),Z1606,Z2695,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,Z963,(R u40 Z2014 40),Z3333⟩,⟨(R u65 Z449 65),Z1197,Z2252,Z3747⟩,⟨Z621,Z1395,(R (R Z2485 u104 104) u128 128),Z3928⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R u127 Z2849 127),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,Z1793,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z323,Z4121,Z323,Z323⟩,Z1021,Z2114,Z3495⟩,⟨Z541,Z1229,(R u109 Z2306 109),Z3847⟩,⟨Z678,Z1433,(R (R Z2620 u55 55) u59 59),Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z862 65) 82),(R Z1850 u104 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z346,Z4150,Z346,Z346⟩,(R u82 Z1115 82),Z2170,Z3579⟩,⟨Z560,(R u18 Z1290 18),Z2344,Z3896⟩,⟨(R (R Z747 u31 31) u47 47),Z1490,Z2670,Z3972⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,Z934,Z1958,(R (R Z3203 u30 30) u64 64)⟩,⟨⟨(R Z404 u104 104),(R Z4166 u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1176 u95 95),(R Z2222 u123 123),Z3644⟩,⟨Z601,(R (R Z1364 u31 31) u59 59),(R u127 (R u109 Z2422 109) 127),(R Z3913 u117 117)⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),Z2753,Z3994⟩⟩,⟨⟨⟨Z282,Z4103,Z282,Z282⟩,Z969,(R u40 Z2020 40),Z3341⟩,⟨Z472,Z1210,Z2256,Z3760⟩,⟨Z647,Z1401,Z2513,Z3934⟩,⟨Z794,(R u98 Z1735 98),Z2872,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4046,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z820,(R u40 (R u34 Z1800 34) 40),Z2966⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,Z1052,(R u34 Z2135 34),Z3536⟩,⟨Z545,Z1260,(R u109 Z2315 109),Z3858⟩,⟨Z701,Z1439,Z2626,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z172,(R Z4064 u126 126),Z172,Z172⟩,(R u82 Z901 82),(R u109 Z1893 109),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z350,Z4154,Z350,Z350⟩,Z1135,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z564,(R u18 Z1303 18),(R u109 Z2357 109),Z3900⟩,⟨Z751,(R u94 Z1529 94),Z2680,Z3977⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4086,(R u65 Z221 65),(R u65 Z221 65)⟩,Z949,Z2003,Z3318⟩,⟨(R u1 Z423 1),(R Z1181 u95 95),Z2228,Z3703⟩,⟨Z613,Z1370,(R u127 Z2428 127),(R Z3917 u126 126)⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2768,Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),(R u40 Z2028 40),Z3445⟩,⟨(R Z510 u66 66),Z1214,Z2261,Z3773⟩,⟨Z652,Z1413,(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨Z804,Z1746,(R (R Z2906 u104 104) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,Z824,(R u40 (R u34 Z1812 34) 40),Z2994⟩,⟨⟨Z335,Z4139,Z335,Z335⟩,(R Z1074 u117 117),(R u98 Z2151 98),Z3546⟩,⟨Z550,Z1273,(R (R u109 Z2325 109) u125 125),Z3864⟩,⟨(R u94 Z707 94),Z1444,Z2639,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z176,Z4070,Z176,Z176⟩,(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R Z3123 u128 128)⟩,⟨⟨(R u40 Z363 40),(R Z4158 u117 117),(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1155 u31 31) u55 55),Z2205,Z3619⟩,⟨Z590,(R u82 Z1323 82),Z2368,Z3904⟩,⟨Z761,(R u94 Z1540 94),Z2691,Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4094 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z953,(R Z2008 u104 104),Z3324⟩,⟨(R u65 Z440 65),Z1190,Z2233,Z3721⟩,⟨Z617,(R (R Z1390 u95 95) u123 123),Z2468,Z3923⟩,⟨Z786,(R u98 (R u65 Z1692 65) 98),(R (R Z2804 u117 117) u126 126),Z4010⟩⟩,⟨⟨⟨Z308,Z4112,Z308,Z308⟩,(R u82 Z999 82),Z2064,Z3462⟩,⟨Z519,Z1218,Z2267,Z3789⟩,⟨(R u109 Z657 109),Z1424,(R u98 (R u82 Z2583 82) 98),Z3942⟩,⟨Z808,Z1778,(R (R Z2910 u104 104) u128 128),(R Z4033 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
