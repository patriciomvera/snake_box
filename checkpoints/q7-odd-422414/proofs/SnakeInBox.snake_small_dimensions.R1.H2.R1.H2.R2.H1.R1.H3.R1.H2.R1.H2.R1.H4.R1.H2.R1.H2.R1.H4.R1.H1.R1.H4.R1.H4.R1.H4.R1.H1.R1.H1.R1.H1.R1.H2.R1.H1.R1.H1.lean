import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2574681 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102265050841116) (lf 155655) (lf 155655)) (lf 106113677893785) (lf 1745091) (lf 7181262891)) (node (node (lf 918828891648401546) (lf 11677769774) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 62128917192721) (lf 13872496542763149099064)) (node (node (lf 30238650327059) (lf 14362165334) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849705) (lf 53332287234073) (lf 3162407)) (node (lf 51131384569883) (lf 66524279136281) (lf 123710025212113) (lf 3285391))) (node (node (node (lf 2617434119) (lf 95668115193886) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 1035945575462789314) (lf 1657386792527921200)) (node (node (lf 96217938911371) (lf 133053121708086) (lf 96217938911371) (lf 96217938911371)) (lf 1417261) (lf 133605092925651) (lf 876635)) (node (node (lf 100615985488007) (lf 15033253984) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827363070096) (lf 123709622395033) (lf 3473719)) (node (lf 1288047087694594062) (lf 106115288604825) (lf 958565) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 11677319203) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1368103) (lf 14564270217) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 14564368533) (lf 3187075)) (node (node (lf 101715631349911) (lf 133056342933606) (lf 101715631349911) (lf 101715631349911)) (lf 4094074931) (lf 53332555816989) (lf 3342661)) (node (lf 999886538786652302) (lf 12550815898) (lf 131407143526567) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 868387) (lf 2885902347) (lf 2885902347)) (lf 6715398561535624495238) (lf 15906480269) (lf 136905641320629)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 118211661586583) (lf 3522833)) (node (lf 32437673631771) (lf 1396146124410372118) (lf 1008927826794610844) (lf 3539291)) (node (lf 53328528777233) (lf 106115288670369) (lf 132506789404873) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 1745101) (lf 139104396091597)) (node (node (lf 2080514063) (lf 136351119769646) (lf 2080514063) (lf 2080514063)) (lf 1400875) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 87421443301523) (lf 138552827412566) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 136903762043093) (lf 3359023)) (node (lf 86322065875085) (lf 106115288719541) (lf 1013431976714764496) (lf 3482023))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 5436416071) (lf 132507191877809)) (node (node (lf 783713206178758790) (lf 13087752250) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094042157) (lf 1744981) (lf 8389566525)) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 102816619602099) (lf 9150562459341049888920) (lf 3350935)) (node (lf 88521357615247) (lf 7084382990303170461848) (lf 2007269) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 12483584058) (lf 110512261111943) (lf 110512261111943)) (lf 88859811084653856798556166) (lf 6107537483) (lf 133605898215603)) (node (node (lf 3422724115) (lf 12885729344) (lf 3422724115) (lf 3422724115)) (lf 97318524510351) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 101715631349897) (lf 16241279082) (lf 101715631349897) (lf 101715631349897)) (lf 12416622771) (lf 53332555767837) (lf 3457359)) (node (lf 35736342749213) (lf 35738222026781) (lf 1071984270166999206) (lf 9664544784))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 183623811121166) (lf 139104933028021)) (node (node (lf 86321931657363) (lf 1597546) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 972895731106496662) (lf 3244315)) (node (lf 50029859659787) (lf 828762948696850582) (lf 14967038111) (lf 3440993)) (node (lf 53330676293657) (lf 106115221553312) (lf 128108608430249) (lf 15369175064)))) (node (node (node (node (lf 1597579) (lf 15369207836) (lf 1597579) (lf 1597579)) (lf 123708011454609) (lf 1630279) (lf 1080994217999302828)) (node (node (lf 2080497671) (lf 117659958689846) (lf 2080497671) (lf 2080497671)) (lf 58827026554891) (lf 1080987069898653896) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 15435874394) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 123709622509721) (lf 3522863)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 1013430876934635680) (lf 3342709))) (node (node (node (lf 11208351879) (lf 10604027934) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 14027399367) (lf 1085498367919587536)) (node (node (lf 97316511015053) (lf 15369453626) (lf 97316511015053) (lf 97316511015053)) (lf 11879686285) (lf 7852466261) (lf 16980541676)) (node (node (lf 7896026205551489900678) (lf 16108003440) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 102816619585683) (lf 6241869851) (lf 3506497)) (node (lf 87421577519247) (lf 9150449853405433495704) (lf 1612345848116297766) (lf 95667175669776))) (node (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 7181262859) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 131954281152576) (lf 3422773267) (lf 3422773267)) (lf 96218744414351) (lf 1540279456911376406) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 136355548954736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443187381) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 53328528793625) (lf 68723839311917) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (lf 7046832169) (lf 7583965261) (lf 9298276040562678857908)) (node (node (lf 954862087250813074) (lf 16643981379) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 66526426882133) (lf 3490079)) (node (lf 87421711769739) (lf 100617260679318) (lf 53332287299617) (lf 3539297)) (node (lf 106113677910173) (lf 811075) (lf 136904835670185) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 8265006124671624741008) (lf 98531217821732469624815622) (lf 16040911023)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 102815948431499) (lf 50033618231379) (lf 1024059)) (node (node (lf 118209782161559) (lf 16643981402) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497320616) (lf 136904298930389) (lf 3309875)) (node (lf 990879889489035404) (lf 136901614297241) (lf 1089996469384528034) (lf 3449251))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 14564335817) (lf 1085497268139327664)) (node (node (lf 114909770817673) (lf 133053390143546) (lf 114909770817673) (lf 114909770817673)) (lf 1433647) (lf 14832804051) (lf 139104597410012)) (node (node (lf 84628054252200188107210772) (lf 16912449637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 6863008549520194945170) (lf 12765561280206010400794) (lf 3195205)) (node (lf 720663361889681550) (lf 4094124059) (lf 128108608643271) (lf 9664225296))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 100617059360903) (lf 14832771277) (lf 66528306159669)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 1071953480082866342) (lf 122610110881991) (lf 3178761)) (node (lf 7969822190145161560200) (lf 11437233557518980268054) (lf 123709890863261) (lf 3539287)) (node (lf 18143888220177) (lf 35738222010417) (lf 66528037642313) (lf 95667712540696))) (node (node (node (lf 95117487743115) (lf 13087653934) (lf 95117487743115) (lf 95117487743115)) (lf 15637749927) (lf 6510223377) (lf 1693419988130267192)) (node (node (lf 17044108140551) (lf 14362034262) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526737) (lf 66526426882073) (lf 3227941)) (node (lf 102815008776339) (lf 35737953558569) (lf 1585320401323032608) (lf 3457383)) (node (lf 106113677910161) (lf 696393) (lf 9150666052578913616040) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938201) (lf 1679561) (lf 1941613)) (node (node (lf 918828892453707914) (lf 11677810734) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637881001) (lf 132506252353741) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783057) (lf 66526963769369) (lf 3211559)) (node (lf 51131384569877) (lf 66524816023605) (lf 123710025212065) (lf 3375473))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 963880284776317062) (lf 1657386792527724592)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 3288703019) (lf 133605092909203) (lf 876603)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (lf 1466419) (lf 136903761928345) (lf 3506487)) (node (lf 1288047087694561294) (lf 136902151184553) (lf 1876195) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (lf 56628540153895) (lf 15638012041) (lf 134706483716307)) (node (node (lf 7674638256168252850312) (lf 117660629778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 16443482325) (lf 3195139)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 7852171315) (lf 51133398229021) (lf 3211591)) (node (lf 1318945) (lf 12550750362) (lf 127008828350631) (lf 9664503824))) (node (node (node (lf 5033385995) (lf 1335402) (lf 5033385995) (lf 5033385995)) (lf 8486322024707362447522) (lf 5436399631) (lf 139104664576213)) (node (node (lf 14161240211) (lf 1876163) (lf 14161240211) (lf 14161240211)) (lf 35737416622125) (lf 122609976533143) (lf 3211543)) (node (lf 50029859676187) (lf 101717107957927) (lf 1135028616360984732) (lf 3244381)) (node (lf 53330676293661) (lf 12953518256) (lf 132506789404841) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 10469720092) (lf 1597575) (lf 1597575)) (lf 106113677861009) (lf 1876173) (lf 139104396091565)) (node (node (lf 3154255887) (lf 105565330604086) (lf 3154255887) (lf 3154255887)) (lf 32438747504683) (lf 123709085524113) (lf 136905574121688)) (node (node (lf 100615582834835) (lf 15033172058) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 119311441764505) (lf 3440943)) (node (lf 121506572230805) (lf 101717107974297) (lf 1013431976714764448) (lf 3506545))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 5973286983) (lf 132507057856721)) (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 5973385299) (lf 8389369917)) (node (node (lf 7895918115861830975622) (lf 868453) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 133602945179827) (lf 9150593986187708924056) (lf 3375425)) (node (lf 122606352326811) (lf 9150449853405433594024) (lf 1892455) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 12885426211) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 7181279307) (lf 134156727894226)) (node (node (lf 1812127763) (lf 15369502784) (lf 1812127763) (lf 1812127763)) (lf 131403519221931) (lf 1761367) (lf 3326211)) (node (node (lf 119309428072601) (lf 16643981418) (lf 119309428072601) (lf 119309428072601)) (lf 12148170901) (lf 68725987057741) (lf 3490127)) (node (lf 53328528793629) (lf 35738221977629) (lf 1044962122311188646) (lf 131951059927056))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 3288670247) (lf 183623408467982) (lf 9298276040563618513076)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688721) (lf 999917878962077846) (lf 3359007)) (node (lf 50031738740763) (lf 101167352135846) (lf 123160269340830) (lf 3473761)) (node (lf 53330676293649) (lf 581699) (lf 136905372803273) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 10469851164) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 5839069255) (lf 1135037413527748780)) (node (node (lf 3154239495) (lf 12214550582) (lf 3154239495) (lf 3154239495)) (lf 90068884532266470469812234) (lf 1008921229187940496) (lf 1024115)) (node (node (lf 118208171548823) (lf 868442) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 136903762043081) (lf 3244337)) (node (lf 990879889489084564) (lf 136902151184567) (lf 1859683) (lf 3252619))) (node (node (node (lf 13355835527) (lf 15369224222) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 14564270279) (lf 1085498367919587504)) (node (node (lf 114909770817679) (lf 126456320278586) (lf 114909770817679) (lf 114909770817679)) (lf 15906250925) (lf 7852499029) (lf 16980541660)) (node (node (lf 7896026205551422750854) (lf 16242221170) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133603213631667) (lf 6107586635) (lf 3522881)) (node (lf 122606218076311) (lf 9150449853405299277976) (lf 1612345848116068390) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 14362632278) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 1679437) (lf 133605831098546)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 131403384971431) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 138554572243056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443154581) (lf 139103322218709) (lf 3424599)) (node (lf 35736342749201) (lf 68723839311901) (lf 66528037642343) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 100067235512366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 6510223433) (lf 2039929)) (node (node (lf 954862087519248530) (lf 16644595832) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446929) (lf 66526963769431) (lf 3522847)) (node (lf 102815008792731) (lf 1515577) (lf 1585320401323098192) (lf 3260771)) (node (lf 88521357598865) (lf 1630403) (lf 9150666052579048063176) (lf 136349643374616)))) (node (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 319523) (lf 127008023060679) (lf 131957436235950)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 102816082649227) (lf 63228026216531) (lf 942187)) (node (node (lf 100615985488019) (lf 16912449626) (lf 100615985488019) (lf 100615985488019)) (lf 8855234388183685070992) (lf 123709622493337) (lf 3326259)) (node (lf 1302559) (lf 106115288703129) (lf 827491) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 133051511095326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876141) (lf 15638077641) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 136351925076026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189316623) (lf 16443416787) (lf 1958111)) (node (node (lf 84628054252200188107210760) (lf 16913309820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8929043885775664726162) (lf 1810525) (lf 3227973)) (node (lf 999887088878043286) (lf 3959775259) (lf 131407277777063) (lf 13087408144))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 1071953480082866318) (lf 122610110881943) (lf 3260681)) (node (lf 1269787) (lf 1396146674501828646) (lf 139103322218653) (lf 3211609)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 66528037642281) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 117659421818926) (lf 95118293049483) (lf 95118293049483)) (lf 12416589993) (lf 7583965201) (lf 1693419988130136120)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 66526963769429) (lf 3260709)) (node (lf 102815008776331) (lf 35737953558553) (lf 1585320401054597152) (lf 3211625)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 7315742819) (lf 10940022812))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 106113677893777) (lf 1745097) (lf 68727060930667)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 15637749897) (lf 123709085556881) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 133055269191766) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 103972048106303450790821912) (lf 3309863)) (node (lf 88521223397525) (lf 66524816023593) (lf 123709890961569) (lf 3441009))) (node (node (node (lf 4765048839) (lf 102265185058846) (lf 4765048839) (lf 4765048839)) (lf 1400995) (lf 1035937878814244998) (lf 1657386792259289136)) (node (node (lf 711647915559436422) (lf 138550679928886) (lf 711647915559436422) (lf 711647915559436422)) (lf 4094009387) (lf 963886882651390098) (lf 745531)) (node (node (lf 118209782210711) (lf 133055940280416) (lf 118209782210711) (lf 118209782210711)) (lf 63225878470707) (lf 9150593986187843240136) (lf 3522871)) (node (lf 1288046537603203086) (lf 136902151184537) (lf 1908965) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 8560262142083443769480) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 12885639232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 14832803989) (lf 3227907)) (node (node (lf 101715631349909) (lf 138553901154406) (lf 101715631349909) (lf 101715631349909)) (lf 4094107701) (lf 68725718605853) (lf 3342663)) (node (lf 18144022470681) (lf 102816283967642) (lf 131407143297191) (lf 15369109520))) (node (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (lf 8486285992611741450374) (lf 183623811153990) (lf 139104664576181)) (node (node (lf 14161436819) (lf 15436636262) (lf 14161436819) (lf 14161436819)) (lf 35737416622121) (lf 999917878962176198) (lf 3424537)) (node (lf 50031738724379) (lf 101717107957911) (lf 15101321431) (lf 3318163)) (node (lf 35736342700049) (lf 12953518240) (lf 136904835915977) (lf 10201284632)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (lf 123705863905425) (lf 1876181) (lf 132507057627309)) (node (node (lf 2080497675) (lf 12214362166) (lf 2080497675) (lf 2080497675)) (lf 58827026571307) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 118207768879251) (lf 827482) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833297) (lf 123709622509769) (lf 3457327)) (node (lf 121506572230797) (lf 136901614297269) (lf 1013431976714698912) (lf 3539313))) (node (node (node (lf 13355786375) (lf 10603937822) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 7047159881) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 12482986042) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11611234445) (lf 7852433491) (lf 139104664527069)) (node (node (lf 7896026205551489900690) (lf 1876074) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 102816485367955) (lf 6241869907) (lf 3440961)) (node (lf 122606352326807) (lf 9150449853405433594008) (lf 57731273252903) (lf 9663963152))) (node (node (node (lf 110511187435657) (lf 12886237248) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 7181393995) (lf 134156727894194)) (node (node (lf 3422740499) (lf 126456722931776) (lf 3422740499) (lf 3422740499)) (lf 97318524477583) (lf 1540279456911474758) (lf 3350935)) (node (node (lf 119309428007049) (lf 16912449642) (lf 119309428007049) (lf 119309428007049)) (lf 16443154611) (lf 53332555702301) (lf 3539279)) (node (lf 18144022437905) (lf 68723839311925) (lf 1071984270166769830) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 999917328870719638) (lf 3440927)) (node (lf 85232590957988797898440714) (lf 101167352135830) (lf 1843297) (lf 3490145)) (node (lf 88521357631641) (lf 614467) (lf 136905372803241) (lf 10201415704)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 6912925767) (lf 16175194343)) (node (node (lf 3154370575) (lf 123157516910646) (lf 3154370575) (lf 3154370575)) (lf 102816082665643) (lf 1080978823225868432) (lf 1024107)) (node (node (lf 100615582834823) (lf 16107044954) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 119311441666201) (lf 3162419)) (node (lf 990879889489084556) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3375481))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1482921) (lf 15638012103) (lf 1085498367919390896)) (node (node (lf 114909770817677) (lf 12483117114) (lf 114909770817677) (lf 114909770817677)) (lf 15906218125) (lf 7852433429) (lf 16980476124)) (node (node (lf 1253401) (lf 16643981413) (lf 1253401) (lf 1253401)) (lf 133602945163411) (lf 6107586587) (lf 3547567)) (node (lf 122606218076303) (lf 1531963) (lf 1612345298024710182) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 737315) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 6241755211) (lf 2007157)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 131403384971407) (lf 122610110882003) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 138554706460786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 123709890928797) (lf 3473751)) (node (lf 53328528793617) (lf 95509714816837451367415836) (lf 66527500755017) (lf 86871619387416))) (node (node (node (lf 9887797121271134789642) (lf 105564793733166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416524455) (lf 7583965257) (lf 66527500640313)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 53332287348761) (lf 3178789)) (node (lf 102814874558611) (lf 35737953558581) (lf 12986944727638820388896) (lf 3359079)) (node (lf 106113677910169) (lf 1728707) (lf 8855486620552901755048) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 352291) (lf 118210990497927) (lf 1974385)) (node (node (lf 96216999387271) (lf 12214681654) (lf 96216999387271) (lf 96216999387271)) (lf 783720904639398026) (lf 50033618214931) (lf 942171)) (node (node (lf 118208171532435) (lf 15369764960) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320592) (lf 136903762026649) (lf 3359031)) (node (lf 10551681742394114621454) (lf 136902151184565) (lf 860261) (lf 3506553))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 1876149) (lf 14027399305) (lf 7852679251)) (node (node (lf 7674566190327676371080) (lf 138550948364346) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11142049619144025096206) (lf 14832836821) (lf 1949918)) (node (node (lf 84122774184073) (lf 15435907174) (lf 84122774184073) (lf 84122774184073)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3260741)) (node (lf 999887088878043278) (lf 102816351084699) (lf 128108608413863) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 15906611405) (lf 139104933028083)) (node (node (lf 12013723795) (lf 737347) (lf 12013723795) (lf 12013723795)) (lf 1071953480082833550) (lf 122609976631495) (lf 3293453)) (node (lf 17044376608787) (lf 1396146674501828630) (lf 139103053717661) (lf 3277145)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 108807456308923179341512744) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 11677679662) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 53331750395921) (lf 13872496542763149099064)) (node (node (lf 47830836387863) (lf 15369683030) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 53332287332377) (lf 3309861)) (node (lf 711654513434574986) (lf 66524816023607) (lf 12986944727638820388896) (lf 3342697)) (node (lf 123708011454623) (lf 1646787) (lf 7315742763) (lf 95667980976156))))) (node (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 1876169) (lf 110016824868412175078228012)) (node (node (lf 25840603766799) (lf 133052584837166) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 132505178579089) (lf 136905641107641)) (node (node (lf 84023517546404981246148614) (lf 136353804124246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030849681) (lf 123709622509781) (lf 3309867)) (node (lf 121506840682651) (lf 66524816023577) (lf 123709890896033) (lf 3457393))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 1646665) (lf 132507192107185)) (node (node (lf 783705509597364358) (lf 105565599039546) (lf 783705509597364358) (lf 783705509597364358)) (lf 3020251149) (lf 1089987672217763986) (lf 2072701)) (node (node (lf 118209782145159) (lf 136354475212896) (lf 118209782145159) (lf 118209782145159)) (lf 92487031319405306755432466) (lf 8265118743802991411352) (lf 3277117)) (node (lf 88521357615255) (lf 136901614182553) (lf 1941733) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 1663051) (lf 134706483585203)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 16443416725) (lf 3285391)) (node (node (lf 119309428007061) (lf 16107044970) (lf 119309428007061) (lf 119309428007061)) (lf 7852236853) (lf 68725987057749) (lf 3359055)) (node (lf 18144022470673) (lf 102816283967642) (lf 1071984270166999238) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 183623811153934) (lf 139104933028053)) (node (node (lf 29139004497941) (lf 868419) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622097) (lf 999917878962176150) (lf 3522841)) (node (lf 50029859659795) (lf 101717107859607) (lf 15101321375) (lf 3375457)) (node (lf 53328528744465) (lf 12953452704) (lf 136904835915945) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 123708011454617) (lf 1026937276964864194) (lf 139104127393965)) (node (node (lf 3154239499) (lf 13087719478) (lf 3154239499) (lf 3154239499)) (lf 58827831894059) (lf 132506252353681) (lf 136905573990584)) (node (node (lf 87421443301511) (lf 1876058) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 136904298930391) (lf 3506479)) (node (lf 720662262378037388) (lf 106115288719529) (lf 1013431976446263456) (lf 3309941))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 5973286921) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 123157785346106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218155) (lf 6241853525) (lf 139104597410012)) (node (node (lf 7896026202252887867526) (lf 16107044965) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133603213615283) (lf 6241869899) (lf 3473729)) (node (lf 122606352326799) (lf 9150418326558640242840) (lf 1612345848116297798) (lf 10939924496))) (node (node (node (lf 110512261177481) (lf 1597603) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196615) (lf 6107521035) (lf 134156727763122)) (node (node (lf 5570224147) (lf 12885770304) (lf 5570224147) (lf 5570224147)) (lf 131403519221903) (lf 1540279456911474710) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 133057014022256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622741) (lf 68725987057693) (lf 3342675)) (node (lf 35736342749209) (lf 35738221912093) (lf 1071983720075411622) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 2751782921) (lf 6510223437) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 16241942642) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 1777753) (lf 3473695)) (node (lf 87421711769747) (lf 101167352037526) (lf 53332555800657) (lf 3514795)) (node (lf 88521357631633) (lf 680003) (lf 132506789159081) (lf 131951596797976)))) (node (node (node (node (lf 873787397950750854) (lf 133051376877596) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671624773776) (lf 5839052807) (lf 16175194287)) (node (node (lf 87420906365067) (lf 12214640694) (lf 87420906365067) (lf 87420906365067)) (lf 96218878664843) (lf 1728595) (lf 1024091)) (node (node (lf 118207768879239) (lf 16241279066) (lf 118207768879239) (lf 118207768879239)) (lf 7084346957107568115856) (lf 136903762043033) (lf 3277107)) (node (lf 990878240020267148) (lf 136901614297257) (lf 1035953273856082082) (lf 3424633))) (node (node (node (lf 13355901063) (lf 10604068894) (lf 13355901063) (lf 13355901063)) (lf 1876137) (lf 13490512009) (lf 1085498367650955440)) (node (node (lf 97317584773257) (lf 131953878499386) (lf 97317584773257) (lf 97317584773257)) (lf 1062946280693907596) (lf 14564368595) (lf 139104597410012)) (node (node (lf 84626873552489231146975240) (lf 16644874360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133603213598867) (lf 6107521051) (lf 3178821)) (node (lf 122606218043535) (lf 4094124075) (lf 131407277777123) (lf 105562780467216))) (node (node (node (lf 900812294652559497) (lf 1335386) (lf 900812294652559497) (lf 900812294652559497)) (lf 127004935774343) (lf 5167996941) (lf 66528306159701)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 792729753094504590) (lf 119311441748119) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 139103322218701) (lf 3490135)) (node (lf 53330676293663) (lf 1581121) (lf 66527500754985) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 11677491246) (lf 86321394720907) (lf 86321394720907)) (lf 11342766217) (lf 7584096337) (lf 1693419988130267224)) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 66526426882121) (lf 3195173)) (node (lf 102814874558603) (lf 31339772813337) (lf 1585320401323098144) (lf 3424615)) (node (lf 123705863954585) (lf 1859779) (lf 9150634525732254580904) (lf 86871887822876)))) (node (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 127008023044231) (lf 1657386792527921232)) (node (node (lf 96217938927759) (lf 131953610063926) (lf 96217938927759) (lf 96217938927759)) (lf 837765199679471754) (lf 102158438020455122562727954) (lf 942139)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 8855301943827497287824) (lf 136904298930377) (lf 3424567)) (node (lf 1288047087694594070) (lf 136901614280857) (lf 893029) (lf 3539321))) (node (node (node (lf 9740205152083120300038) (lf 138549069316126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1026919682631073954) (lf 15638143177) (lf 7852679219)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 16443449557) (lf 3162371)) (node (node (lf 101715094462613) (lf 131956831289446) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 68725987057755) (lf 3293509)) (node (lf 999887088878010510) (lf 12550815914) (lf 131407143526599) (lf 9664413712))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 14832738445) (lf 136905641320661)) (node (node (lf 14161207443) (lf 1597530) (lf 14161207443) (lf 14161207443)) (lf 1071952929991475342) (lf 122609976631447) (lf 3457297)) (node (lf 17044376608779) (lf 1396146674501730326) (lf 139103053652125) (lf 3359067)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 136905372803303) (lf 105563317338136))) (node (node (node (lf 112710479126669) (lf 123156980039726) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 53331750363153) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 66526963769417) (lf 3326245)) (node (lf 1286173) (lf 31339772715033) (lf 123710025212121) (lf 3178861)) (node (lf 88521223381137) (lf 1679555) (lf 7181459531) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d22cfc59f0c0d 0x1eda303c2eb05e6 0x181e30387b105d2 0xb0243ac439081d) (w 0x1e943ba4959810e 0x256e3d286ea8eeb 0x257e0cf895d8e56 0x249a4b0c7990e15)) (q (w 0x1faa4b1c91f0ba6 0x259e2e989658a06 0x1fba4b4c7a50e55 0x25ae4a889230a06) (w 0x247a399c6d50e65 0x1cc24b2c94312ca 0x25b637883df0da6 0x1e5a4b7c15b0781))) (q (q (w 0x25ce39689718f32 0x1e643c249758cf2 0x10e429547858f2e 0x25e628a840e92ef) (w 0x1e524bdc7a50e11 0x1e643b4497d92b6 0x25fe2bd87978f2e 0x75c2bd49818cf6)) (q (w 0x19de2e986769307 0x68c4c2c95b0ecd 0x26263d28794930f 0x1eaa4c5c7750f29) (w 0x1de24c6c8390902 0x9d41b647798da2 0x25a4384498f86e2 0x26264c4871c92d3)))) (q (q (q (w 0x19ea4c8c2790bf1 0x1b5437949938f2e 0x265e14483c2932b 0x1c240d082c102b6) (w 0x1e0a375c6d70dd6 0xba41ef470992f6 0x24542a088149333 0x1c343c486ee9337)) (q (w 0xf6c1e4880a933b 0x268608b84ea933f 0x268e35086a31159 0xb024d2c16b0341) (w 0x269e4108825051e 0x26a60eb81d30f81 0x1f8c2a081ed1011 0x15e4279850311f2))) (q (q (w 0x18924d5c1c30af6 0x1e0c1ef857b0cea 0x5a33ac72b0ece 0x1c524d6c227066e) (w 0x4940e047158f42 0x26c61be835a935f 0x13aa4d9c3510ce1 0x9924dac4310872)) (q (w 0x13aa4dbc0390836 0x6824dcc6bd0b8a 0x26f616289bb933a 0x1b44377896f0341) (w 0x3ec0d149bf8e1a 0xd2419c49c183a2 0x271615786b09387 0x193a4e3c5170d21))))) (q (q (q (q (w 0x25740d149c98cba 0xe6c11f49cb87ba 0x273e290858e939b 0x5a4e8c113037d) (w 0x1db24e9c8db10a6 0x275e39889d58ede 0x1e243a449d98af2 0x277618883e893b7)) (q (w 0x1d2a4efc4890b1d 0x1c7a3a5c70f0ede 0x26142bc46cf8d9e 0x1d7a4f1c19d13c3) (w 0x22f23afc7670f4a 0x5a45ec8ad0d2e 0x5dc42bc8df10ae 0xf724f2c8ad02ea))) (q (q (w 0x23dc00b49e793b2 0x213400b48f790e2 0x238400b484d9182 0x212400b485990b2) (w 0x1b343a048499152 0x103a454c6ff07f6 0xf9a4f4c5570aa6 0x27324f5c6b50566)) (q (w 0x142c4bc49cd8742 0x1c36368870c92f3 0x1ac24f6c72f0586 0x27c62d389ef8b52) (w 0x1c7242dc85b002d 0x25cc33d49f38f4a 0x27de4f9872a93eb 0xd7c4fcc6d30e45)))) (q (q (q (w 0x16a435749fb8de2 0x1e643a949fd8b4e 0x13444ffc6ed0ea7 0x280e3d287509403) (w 0x1b3c3764a058f2a 0x1bc44fc8360940f 0x282e06d81329413 0x211e4478847002d)) (q (w 0xf9a36ac6d50e21 0x280c3b3471185ee 0x1b4e36986f0941b 0x249a378c279047d) (w 0x283e44a88c706fa 0x1c5a508ca010339 0x1b1e37d83270d8e 0x214e47e8853047d))) (q (q (w 0xefa47ec73707f5 0x2732509c225044e 0x8fa4e6ca1313e2 0x2734438c93b10e2) (w 0x1bfa49dc39b0742 0xb7a366c22b0d9a 0xd8c00b86ff80da 0xa541e183bf01c2)) (q (w 0x1d463a884d09427 0x28560bc81090375 0x1af250bc65d0d1d 0xaac1df4a198aca) (w 0x19843784a1b87c6 0x88c34786910b52 0x28762d4864c8de3 0x1c41df4a1f8b46)))))) (q (q (q (q (q (w 0x25ec3b34a218782 0x28962bc82c31447 0xdc2513c9d707b9 0x215a514c223044e) (w 0x13b2515c17b02f2 0xf8a516c3f307ea 0x19743264a2f860a 0x1d1e3d287469463)) (q (w 0x28d62348a338ece 0x177c4a94a378af2 0x19743454a39928a 0x28f630486349477) (w 0x28fe12885e30b99 0xf9a38fc9610e3d 0x83c1f249618616 0x68a521c3911483))) (q (q (w 0x1a944894a459402 0x17324d1c9a3116a 0x173a523c25b0c32 0x68a524c3f307ee) (w 0x1bfc1e1496d92da 0x5a37fc6bb0536 0x5a421c84310f2 0x3ca43cca2d1452)) (q (w 0x62e06b84c50316 0x242a514c34b01e5 0x192a525c80d02c6 0x68a526c5a30b52) (w 0x992527c2c3133a 0x10ec2fb42658446 0xefa528c6350c66 0x16a43464a538652)))) (q (q (q (w 0xcc41b64a558b4a 0x10fc31b4a578216 0x1b443c34a598872 0x21ec279888894b7) (w 0x24a42a2890a94bb 0x8d41d64545901a 0x8e41d743ad8762 0xb9c1ef43b18466)) (q (w 0x1c26384862094bf 0x298608981ed0375 0x298e11982390755 0x299644982471221) (w 0x299e1448323077d 0x184a2bec7970af9 0xd241e046138b4e 0x29ae38f82c494d3))) (q (q (w 0x1bd4536c7a10d7d 0xa44537c22b0006 0x26c3df428d851a 0x140c33d42919456) (w 0x29ce26080f294e3 0x29d6160896907b9 0x1afe36086bf0005 0x1b0636b871d06b9)) (q (w 0x1b5e1bd837d0fe5 0xf8a131c22304c5 0x91c162471d8622 0x29e61c0867a94ef) (w 0x15f4538c38114e1 0x91c2da457d8a06 0x18d421d849294f7 0xdf41ef4a7d8c66))))) (q (q (q (q (w 0x1e1c368872e94ff 0x1e1e32a86b28da3 0x19b2384c7090581 0x27dc1ae4a81897e) (w 0x2a1629d87869507 0xf8a543c27305b5 0x18bc3084a89871e 0x2a2e30186b48c5f)) (q (w 0xd6a546c5e10c61 0x130c35a4a8f848e 0x2a4e07f87e69523 0x234254ac2e10c45) (w 0xb9c3e54a978c6e 0xae41748a99910a 0x2a663038a989537 0x188a54ec38111a9))) (q (q (w 0x1e643bb46058c0a 0xd401c84ec8eef 0x2a8625e840e953f 0x18c431a827f0bed) (w 0x2a9625f840e9547 0x2a9e283850d081d 0xeca554c51f081d 0x13e433d4aab8466)) (q (w 0xc7c119831c955b 0xc7e1a483a8863b 0x1a2c34782830be9 0x2ac613f8690955f) (w 0xdc41b6827504c9 0x1f843eb80169567 0x8e418d83e68faf 0x29b439b4ab5846a)))) (q (q (q (w 0x165a39bc3fb0006 0x8b400b4a6d8c32 0xb3e16783e6845b 0xf9c1f2827b075d) (w 0x2ae6244840e956f 0x193255dc0970379 0xccc1b84abd8b26 0x2b061c783e4957f)) (q (w 0x162a454c8a90455 0x6f2561c58d0872 0x165a562c09703f6 0x13c20745978b46) (w 0x289c2bb404f846e 0x2b1e240857a944f 0xf02564c76f0f15 0x25e44d04acb8666))) (q (q (w 0x2b36261864a9343 0x2b3e2b381f71429 0x1a2a568c4f50aed 0x1a3a2f8c5f10a26) (w 0xf7a569c68b0506 0x2b561ae89f793ee 0x2b5e43980870f65 0x18fc363c6c70455)) (q (w 0x1a8448a463f8686 0x116422f80be95b3 0x67c4ff84ce95b7 0x2b7e07e819e95bb) (w 0x68a570c3330ca5 0xf6a571c35d140e 0x191c3364ae587a6 0x27d41ed4ae7869a))))))) (q (q (q (q (q (q (w 0x162c103849493eb 0x2ba620484050b12 0x152575c3110c65 0x2bb6140802d086e) (w 0x1aec577c5df0c6d 0x1344506857a95e3 0x2bd60b5819e95e7 0x1cda57bc20107c9)) (q (w 0x103a24cc49d0932 0x18da57cc5210a36 0x19fc1708afb8ba2 0x2aa257ec38707be) (w 0x120c55c4aa98a32 0x2ae61a683be8907 0x68457fc9850af5 0x2c0e04484791603))) (q (q (w 0x19fa582c161033d 0x25fe2e9850312fe 0x2c1e3d381c70fa5 0x6fa543ca8705bd) (w 0x2b243b64b0983e6 0x2b26199864c8edb 0x15e2585c4770c45 0x7cc0dc4b0d88ee)) (q (w 0x28cc2324b0f812e 0x27e43ab4b118af6 0x2c4e26889f986ba 0xd7258ac32306b9) (w 0x27fc0d14b17940e 0x11dc30f4b19899e 0x414500819e9637 0x2c760cd856a9403)))) (q (q (q (w 0xfa258fc4730af5 0xccc1df4b21861e 0x1d463d287509647 0x1e96129839506dd) (w 0x15e23a0c74107f5 0x1dbc3ab4b2588da 0x1dbe106858e8eaf 0x187a593c42509c9)) (q (w 0x1ccc57247858f0a 0x1cd43924b298ee2 0x139401b84e68e4b 0x6fc01381509657) (w 0x2cac5934b2d821e 0x2cbe27784e4964f 0x9924c2c9850341 0x2cc61b5836d006a))) (q (q (w 0x67a599c4150999 0x116c2c44b35820a 0x174c2d74b3788ba 0x2ce63a984ce8b5f) (w 0x1a4259dc38f06d5 0x2cf62f385c904ea 0x2cfe330832b0c99 0x173a39dc73b07f5)) (q (w 0x1a2a4c8c5c71322 0x19743584b418bbe 0x2d1632e86ae9687 0x15ca5a3c2790be9) (w 0x14aa506c4d1141a 0x2d2627284ed0232 0x19c239fc73f07f5 0x2d2e3258653069a))))) (q (q (q (q (w 0x2d363588645077d 0x1cd407a86f30345 0x119c51985788de7 0x2d3e23c81d50112) (w 0x6825a8c52f08cd 0x1d263a487890dde 0x15ea5a9c08908d2 0x4141ae4a35946a)) (q (w 0x132607784c896ab 0x163a594cb290aed 0xf025abc58d097a 0xa0c1f14b5982e6) (w 0x2d7629d857296b7 0x1aec0dd806d037d 0x2d8604481a096bf 0xf7a5b1c41108d1))) (q (q (w 0xd41b54b6586f6 0xe4c3474b6786da 0x28a606c8a2896d3 0xcf22cbc2290b2d) (w 0x88c130433d844e 0x12961fa84a484c3 0x19ba336c5a90cd9 0x8a42cc466f8b52)) (q (w 0x10861f984208b33 0xcea211c3f30845 0xfd4253433b844e 0xa76112829c894f) (w 0x1092133c22304cd 0x16a4335442587e6 0xce611383388cd7 0x19c24d9c5a91365)))) (q (q (q (w 0x89414f46718b52 0x18462d38610853f 0x17d22f9c5a50be5 0x16942fc45f58b4a) (w 0x17de2d285f68bf3 0x2a624e1c2271385 0x16a45404a9987ae 0x29b61148a6c9503)) (q (w 0x26da573c5a915cd 0x16742ee49b78446 0x196e2d0865a8bbb 0xa4a20cc3eb0831) (w 0x87c1934293843a 0x127e1f7849e864f 0x922125c21b0495 0x8842ca42498436))) (q (q (w 0x18be2d3862e8b2b 0x1e92562c5671589 0x155457447a5822a 0x18fe2d0863e95d3) (w 0x1262146c21d0519 0x8bc509449987de 0x1b2636480029427 0xa365c6cb0005)) (q (w 0x1b1400146c38d86 0x1b1637a822a8007 0x8aa37ac6f70455 0x1bec11546f78df2) (w 0x8ae37e822a8df3 0xfea37dc73907f5 0x1e6437243fb8e7a 0x1b7e3c486de8dcb)))))) (q (q (q (q (q (w 0x1b9a370c7350dc1 0x1e8438046e78e6a 0x1b0e3d186c28dfb 0x1bea37ac7a30de9) (w 0x1e4c00146fb8f46 0x1bde3c986f68007 0x1dca380c7930e75 0x1e0436d47358f02)) (q (w 0x1be63c086f88db7 0x1b721fdc78107f5 0x1d9436446dd8eca 0x1ce63b2873e8d93) (w 0x1b2a38dc7290e35 0x88c00b46cb8e52 0x8c611880168447 0x5a114c229002d))) (q (q (w 0x89c00b4225844a 0x8be1178016844f 0x5a394c81f002d 0x21a400b473b90be) (w 0x1cfe43380168e7b 0x5a3b2c7fb002d 0x218c00b477390da 0x5e3d780168f03)) (q (w 0x8fa004c009047d 0x4c11f400f801e 0x8fe427823e8027 0xfc62cd83f10b29) (w 0x165a2cac8e310b5 0x168c2cc459b87ee 0x1e262d18a6c8b33 0x8a23c9c4bb15cd)))) (q (q (q (w 0x238c11f422987ee 0x18be22d862e847f 0x1cea394c8290e51 0x23bc39e473b91ca) (w 0x1cfe476873e8e7b 0x1dca3b2c8070ec9 0x23a43c0477391e6 0x5e3dd80168f03)) (q (w 0x2c0a31fc21f0c7d 0x13c439c479983aa 0x1a8443e44f789ee 0x2411347a19106) (w 0xf241ed47a3801e 0x1eee22e86348f5f 0xa723fdc02f025d 0x37c559481f80e2))) (q (q (w 0x1c40be484f800e 0x217e0be83c090b7 0x1c62431c0e30781 0x1c941ae47198d92) (w 0x21a60b18b3490cf 0x2b32436c6091545 0x12ec32948e38972 0x1d2423548ef8c9a)) (q (w 0x2a8e2df86bc94db 0x18c431b82b30c25 0xf461e886cc8c27 0x188a566c65f1681) (w 0x37c2524ae794b6 0x2d0607284a49607 0x156424282070b19 0x2db6037829c96d7))))) (q (q (q (q (w 0x17441ef89730cfd 0x25ce31a863105c2 0x188a5b7c6150d79 0x9541d94b7188f6) (w 0x119a5b9cabf06da 0x22423d87498e92 0x2af61918abc96eb 0xdb25bbc1cd16e9)) (q (w 0x2ce25bcc3350236 0x2b7259cc6ed09f2 0x128c2764b7b81fa 0x2a563018a9496fb) (w 0x2ce24ffc9ff0339 0x3fc2674b3981fa 0x2e06018822296ff 0x13e407e81cd1631))) (q (q (w 0x2e163c3867a9707 0x1dec2ee4b878f2a 0x26c0df477b8dea 0x10540448a109713) (w 0x55412a80529423 0xf7c36886249717 0x2e361c7831a8da3 0xf02427c0e5109d)) (q (w 0xcc2764b8f8646 0x2e4e29d86b49723 0x2e562b4811309cd 0x2e5e2ae855f081d) (w 0x12842644b998d6a 0x37c25344c98cc6 0x171a5cdc4eb09ca 0x2e7620d86150bc2)))) (q (q (q (w 0xf9a5cfc34d0781 0x106c2e34ba1862a 0x18d421d86329747 0x2e9e08984ea974b) (w 0x192a5d4c3150c6d 0x19325d5c6630942 0x743654bad8cca 0x76234846500be)) (q (w 0x133426880cf093d 0x127c00e874e80bf 0x7626684d1019e 0x1542067c20507cd) (w 0xfa224fc7010ec6 0x106c2724551862a 0xf6c4eb85768e03 0x173c21a85c88ec7))) (q (q (w 0x264e4c98572975f 0x13aa5d8c08d0e6d 0x27840cf4bb3883e 0x2ede3928b14976b) (w 0x2ee6332832f0c99 0xdb25ddc1770785 0x120c2c64bbd81c2 0x2f0613586cc977f)) (q (w 0x1342431c0e510c5 0xaac40f4bc3882a 0x2e6a5e3c3c1178b 0xdaa5e4c4050862) (w 0x3540794bcb8666 0x2eca06ac15702b2 0x107427541238246 0x2f3e1c983e2979b)))))))) (q (q (q (q (q (q (q (w 0x17242e3803904c1 0xdbc1a4833c97a3 0x48412f8bd386e2 0x2f5e2f5840e97ab) (w 0x103a5d8c46f1761 0x2e8a5ecc5130a12 0x49c5d94ba38bca 0x148c28e840e97b7)) (q (w 0x2f7e1d283e897bb 0x21d625e845910e9 0xd413a836704c1 0x1aca5f0c4eb0b96) (w 0x38419d4be38cd2 0x2f9e1df8be58786 0x13a25f4c33106e1 0x1a3c1b784bb0b7a))) (q (q (w 0x2fae1cc81190d22 0xc5a5f6c3290781 0x13642e343178556 0x2fc6236863497df) (w 0x15ea5f9c61b0d79 0xccc4b74bf593ae 0x2fe607d819e97ef 0x2fee330832f0c9d)) (q (w 0x19325fec60b0d61 0x2cc25a0c64b1682 0xd241df4bff8666 0x300e13f85f49803) (w 0x188a5bfc4f516fd 0x1e5c2bb4c058eda 0x30262028560980f 0x175e2eb82430b61)))) (q (q (q (w 0xf92605c1050345 0xe4c1f24c0d840a 0x133c29a819e981f 0x304623685728a6b) (w 0x304e251811f09cd 0x149260ac4a309cd 0xf9a60bc4030812 0x178c5754c1983e2)) (q (w 0x306e19b83c695d7 0x187e30f876d0af5 0x129a60ec4f30af5 0x182435a4c1f896e) (w 0x179c1d386909843 0x309613982609847 0x19e2613c4090c21 0x25f45384c29868e))) (q (q (w 0x30b63b686249857 0x133a617c481158e 0x25e45d34c318936 0x30ce4d683c0974f) (w 0x126e07e849b1631 0x1a3a58cc11b0375 0x147c4f44c358cd2 0x2b8a61bc58f0b1a)) (q (w 0x19943594c3981f6 0x30f61d186909877 0x19ba61fc2b30d61 0x2b1a620c68d097e) (w 0x1892602c481180a 0x37c1114c438ba2 0x9742cb4c45806a 0x1a8444e459785ba))))) (q (q (q (q (w 0x312634b8892988f 0x2ca2625c51109d5 0xe1c4514b298a9e 0x31363b88578870f) (w 0x13aa51bc411146d 0x892627c74716c6 0x11e42bc4c5180e2 0x25a64b482c098a7)) (q (w 0x1b2262ac4fb1151 0x14e262bc16702d2 0x103a3afc5790ebe 0x28f262cc5590aaa) (w 0xb941154a3d890e 0x3c4234c5b85c6 0x1eca62ec8990026 0xb346124c5f88f2))) (q (q (w 0x2462e4c258062 0x318604e82dc98bb 0xb6a631c30705b5 0x3f45224c6585f6) (w 0x319e12885c8948b 0xefa25bc4b71605 0x28cc2334c69865e 0x226644c8c5c98d7)) (q (w 0x317618783a107d1 0xf9a636c39b07c9 0xcdc1e04c6f8612 0x19fc4c585b298e3) (w 0x65406b81989317 0x31d615986b498e7 0xefa63bc25105b1 0x68263cc3c301c2)))) (q (q (q (w 0x3d44334c7b82c6 0x31f60f087f690cf 0x1b5463fc2410585 0x320e30186229903) (w 0x32162728c4509d5 0x321e06e802f044d 0x322611982fb14a1 0xa24645c6d50581)) (q (w 0x307e60f84ea991b 0xce2647c0dd044d 0xce6329864b069a 0x13b427384330849) (w 0x324e4b886789923 0xb7a537c2a514dd 0x98264ac2250446 0x325e2e385cf04f2))) (q (q (w 0x32661e481df07b9 0xdb264dc11d0375 0x99411a8275067a 0x11742b04c9d97a6) (w 0x328635986b1193f 0xafa651ca55126d 0xba45b24ca58daa 0x329e18583e296cb)) (q (w 0x32a621f843509d5 0x327664e803117a5 0x32ae01880330b9d 0x32b6090811b13a5) (w 0x4be002800d025d 0xf8c35882b30c21 0x32c6123891e995f 0x215a57dc46d15f5)))))) (q (q (q (q (q (w 0x1ad2659c109021e 0x1c0c1254cb58c1e 0x19745644cb78d86 0x32ee2f586309973) (w 0x1eaa384c2e90e11 0x235a65ec08b012a 0x242a65fc8c50d2e 0x11a2660c9290d2e)) (q (w 0x11ec3124cc3882a 0x254c34b8914998b 0x187e23b861e998f 0x2252664c6971189) (w 0x11ec3e04cb19962 0x11dc635857a9997 0x333e174896c999b 0x1f6c668c4151489))) (q (q (w 0x31244524cd39136 0x209c0ea87b699ab 0x2a3c3d04cd7918e 0x33660828ae2951f) (w 0x336e41f86971059 0x209a66ec47708cd 0x2439e4cdf812a 0x2e4a670c933001e)) (q (w 0xbdc0044b938c06 0xbdc3d14ce385fa 0x244244ce585fa 0x6fa424c8b1001e) (w 0xb62673c10f0146 0x3c00482250446 0x1b45c04ce9847e 0x1d9a5c0c2db05b2)))) (q (q (q (w 0x4c4244c4f989e 0x16a42068b409093 0x2e0663c8b8099d7 0xf0a674c01319d1) (w 0x33b614a8b819702 0x129a677c4151069 0x3c3944cf18972 0x20cc00988330012)) (q (w 0x3c009884c99e7 0xdc267ac8cb0012 0x322267bc259022a 0x23bc4d94c898c2e) (w 0x28c42649b38c9a 0x33ee30b82d899f3 0x89267cc0a119f1 0x185c16e82970146))) (q (q (w 0x6fa14bc2fb19f6 0x301c33d4cfb8296 0x5e40bd884c99fb 0xd241b183aa99ff) (w 0x197419d4d0184ea 0x9ec13a82d89a07 0x2e260f98b889a0b 0x1292519ca330af5)) (q (w 0x34263278d078972 0x19b2685c5690d66 0x185c3084a919522 0x1acc358829d08ba) (w 0x3841b84d0d938a 0x344605381c09a1f 0x3222689c9d518a5 0xa541e14c898c16))))) (q (q (q (q (w 0x19ae548866a9a2b 0x2a4629f85411035 0x22bc0bd817910b1 0x159c0fb81be9a2f) (w 0xc467d8c849a33 0xef411283710072 0x15a4516807102f2 0x11dc2bd4c858222)) (q (w 0x346e3c4864c99f7 0x347640c85030fa5 0x347e48c85030fc9 0x17da690c47b12fd) (w 0x120c31b4d239952 0x349e30a8a589a4b 0x119a690c1e71a41 0x5e464d4d29889a))) (q (q (w 0x28400b4c9b8ad2 0x307a695c0a3013e 0x70260fca9f0072 0x9641b84d2d8146) (w 0xe741d1800884b3 0x25c04d88789a5f 0x3442698c1250ad2 0x153c48d4d11991e)) (q (w 0x1ad2699ca911016 0x1bc1e14d35855e 0x166a69bc17b037a 0x321c1e04d398c2a) (w 0x10543a84c87837a 0x34ee20a8af28ea3 0x53a643cd37190d 0x114539c15714e6)))) (q (q (q (w 0x112424c4d3d821e 0x1174308444f889e 0xd4424cc6b30d62 0x5e408481b89a7f) (w 0x100c20285629a83 0x151669985448ac7 0x193a6a1c3a307d1 0xf926a2cc7101c6)) (q (w 0x2cac0944d479a7e 0x93c6304d4989ce 0x353622688369a97 0x122c2074d4f88ce) (w 0x18ac2484485890a 0xb72315c45b0876 0x15826a8c02f006a 0x130c5cb845913d2))) (q (q (w 0x1a3c21f8b469aa7 0x1c41e04b478d1a 0xb626aac34d1572 0x355e35d82af0566) (w 0x20cc41489e919b5 0x18862e986209ab3 0x188a6adc04d02a1 0x1a744164a8b9516)) (q (w 0x6c0204d5d9076 0x2bc2bd8469085e 0x1594625401b88f2 0x10be30a8a8c8083) (w 0x1ad2546c4590ac1 0x18ca625c6b11aa6 0x20da6a9c5df0c2a 0x20b26afc82d0d42))))))) (q (q (q (q (q (q (w 0x17da6b0c8250d4a 0x17de31a86390c2a 0x16226b1c69b1075 0x1aec6924d658906) (w 0x27a43594d659aca 0x35a6226882c9acf 0x17e26b5c48d081d 0x1a263448283087e)) (q (w 0x20fa6b6c53f1059 0x1d2c1614d6f8d2e 0x35ce4d9836c9ae3 0x17e26bac6991049) (w 0x1a4441e4d778806 0x20a6bcc4ef09e6 0x30c05f820500d6 0xdaa6bdc403086e))) (q (q (w 0x297443f4d7d8726 0x22ec27c87dc94bb 0x228c27c87da9aff 0x1f5c27c87729b03) (w 0x36161c986909b07 0x361e27984f90fcd 0x361c3f984f5124d 0x23ec28187e29b0f)) (q (w 0x362e1c783e89b13 0x343e08d8d0f1631 0xd3432380e50679 0x361c6c489069b1b) (w 0x3626226894c9b0f 0x2fa6c7c87913a5 0xbdc1f14d918886 0x365603782d89b27)))) (q (q (q (w 0x10242a986110d71 0x365e21e80528d73 0x55a6ccc42509d1 0xb726cdc045022e) (w 0x11840404d959b2a 0x64c0cc86b500d2 0x100c57c89de9b3b 0x32f44d388369b3f)) (q (w 0xc2c67949a79042 0x9e416e4da18622 0x5e46c74da384fe 0x369609289af02f6) (w 0x1e025fcc1c517f1 0x24b4697800f0026 0x323a697c3a3073a 0x323e1e083c30536))) (q (q (w 0x20ba6d3c6190d79 0x26a64d487ab03d6 0x68a6d4caa70b1d 0x2540d04dab812a) (w 0x36be3b889951b5b 0x1662580c4771601 0xfdc3c4459987ee 0x18be159862e8f13)) (q (w 0x12da622c3f51889 0x38c67844b789ae 0x32b60928cac99e3 0x335a4d7c569135d) (w 0x80463649a99352 0x36c61058c5c99af 0x28fa575c61515d5 0x4c3d14a3f8c2a))))) (q (q (q (q (w 0x31de30c8c768f47 0x32225c4c10f1711 0x49c12c4c898476 0x132628584c884b3) (w 0x2682285c4391791 0x29345a549a18016 0x2f260038bd49697 0x351a5d3c569174d)) (q (w 0x29545a34bd58472 0x34f611a8d3c968f 0x165a5f5c50917d5 0x1c09845978f12) (w 0x8fc3d1412d825a 0x13262ae84c88263 0x34f23d1c3371a89 0x15a46d24d3d800e))) (q (q (w 0x165e00585969a8b 0x11a26a3c2af0c21 0x369620a84790116 0x21226d9c3b107c5) (w 0x19c432648499162 0xbc5c8467191de 0x2e461c483e29163 0x1ea26dac4790fa1)) (q (w 0x169c3194db788f2 0x10544a24db98b4a 0x36f6017836e9b77 0x36fe08d833506e1) (w 0x3706007823f0445 0x17e26e1c1dd1005 0x1eaa6e2c5c9175e 0x11dc23d882f0422)))) (q (q (q (w 0x46c5de8b189b8f 0x2ef64718b409633 0x32526e4c1f107c9 0x338c0078c958026) (w 0x338e17b82fd047e 0x2400780130ee5 0x15a45164937926e 0x32b600589d3195a)) (q (w 0x139a6e5c6551301 0x36c0be4dcd8976 0x374622180549b9f 0xf026e9c4610105) (w 0x207c1e04dd581b6 0x375e11c8a53103f 0x1c06d826506d1 0x376e1888a889bb3))) (q (q (w 0x2a326eec11906d9 0x26ca546c6350cc6 0x182c35a49b38666 0x19c412a859a9bbf) (w 0x378e1998bcb1bc3 0x3796305866b17f9 0x2f2a6f3c2af077d 0x338a6f4cbff04e6)) (q (w 0x4c11442c98592 0x37ae2d18009001e 0x88a6f6c3290261 0xb1c1f14def8026) (w 0x1be439342c794a6 0x37c617e83e28e4f 0x1b2a6f9c5d30cf1 0x375a6fac15f02ba)))))) (q (q (q (q (q (w 0xc3c6f64df79bda 0xaac1f34df98612 0x2f2c01a836c9bf7 0x8e469f4dfd8666) (w 0x380633586b09bff 0x380e3c98cf10d65 0x13b451684331541 0x13e46184e0589ce)) (q (w 0xd446a386b09863 0xa0c2fc83af0806 0x3804613866c9c0f 0x107c2e64c278932) (w 0x5f2704c59b0f12 0x443944e0b830e 0x275467d4e0d8016 0x36f60188dbc9c1f))) (q (q (w 0x384621d84390d21 0x384e19983290cdd 0x380270ac0db06d9 0x38666138e178566) (w 0xdb270dc2eb0f55 0x96c1b54e1d823e 0x31066208d849c3f 0x16d2710c12706dd)) (q (w 0x105400e4e23882a 0xe8410783e8803b 0xabc30c829c9c4b 0x38a61d4868e9c4f) (w 0x1fa400780130fad 0x1e023f4c7e90012 0x24b4009800f0012 0xe54126836e9c57)))) (q (q (q (w 0x38be14a8c789c5b 0x38c600980090449 0xe4c1c78deb0ce1 0x18dc30484929c67) (w 0x18b43464e358c66 0x113463585749c6f 0x38dc35845758116 0x38de0b0880a98d7)) (q (w 0x38aa71cc1a1134a 0xf8a71dc8490d46 0x177c5e84c6b98d6 0x38fe34d8e2a9c7b) (w 0x19a4720c01319c2 0x1c7463585a90cba 0x212238ec3e30616 0x19743464c6b8d3e))) (q (q (w 0x1ed42a085749c87 0x22d440088af115a 0x3916226890a8aeb 0x904123836b1125) (w 0x1a8c34d88b89c8f 0x252434f88b49c93 0x1a743f84e499c92 0x1a744854e4b8fca)) (q (w 0x5ac71b4e4d924a 0x393e34286b09c6f 0x394631885810d79 0x1aec1f086290b1d) (w 0xf9c2c386388c53 0x1a1c35a8e510c52 0x18a638e8e4f0d62 0x120c6b283e10b21))))) (q (q (q (q (w 0x2aa434586670d5a 0x182c11f85a70c12 0x1c741ce83a30c52 0x1a142f58d669acb) (w 0x169c305823f1aca 0x1c741d1839d0c52 0x4c45188e408c53 0xe8c3058deb0b4e)) (q (w 0x34ba6b2c71d073a 0x89c5188ce10d36 0xe741d1823f1bd6 0x27bc0044d2f8e3a) (w 0x1c741d1839d1a5e 0x27bc0074d2f9aca 0xe741d18d651a5e 0x27bc0094d2f8e3a))) (q (q (w 0xe8c1ce8d651a5e 0x1a145fe49ef8e3a 0x27bc185871d0c66 0x185c3d04d2f9aca) (w 0x2242697cd2f1acf 0x126a727c7e31872 0x126e44a87db09ea 0x2282728ccd91126)) (q (w 0xc8c7278e5119b2 0xf0465e8d5f0a16 0x8140c381f10926 0xe941c983730ac2) (w 0x199c6978b430c52 0x18cc35d89610386 0x1ac4342863908b2 0x35944f7830b0e3a)))) (q (q (q (w 0xa3c04582c48a17 0x22e64a488b90f9a 0x22e434f869b1169 0x91c1af87210e1a) (w 0x22cc34f89409173 0x7c42b048b39172 0xc2c1f3863908b2 0x224c24d88909173)) (q (w 0x3ec3f1449b9142 0x126c45987e3820a 0x124c65e84311736 0x126e0e184591686) (w 0x357c24d82050ac1 0x185422c83e71172 0x199c31986390d76 0xdcc35886850d0e))) (q (q (w 0x18a438e83a50726 0x34bc6b289ef0616 0x1164249449b8a16 0x359424d86b48a17) (w 0x21642a088568937 0x4c00486298eca 0x2442c48b3801e 0x1e9a45cc00f0026)) (q (w 0x2024f7c1e103ba 0x1a60cc819300d2 0x2060b2816b0fed 0x22420b2c1631001) (w 0x64e3f187db01fa 0x1f8e12380fb0fd5 0x1f025cdcd291139 0x2692697c1cd03a2))))))))) (q (q (q (q (q (q (q (q (w 0x5a6b2c2c1133a 0x247445c4e4f801e 0x288e51182c09173 0x293a670c01319c1) (w 0x1d2c2334e51848e 0x21c6b2474b8582 0x228c12389429acb 0x15b423c85749ca7)) (q (w 0x15d640087b503c2 0x39565868095130d 0x29ba72bc10506bd 0x17616182bf00ba) (w 0x2af2537c1f907cd 0x19e44d885b10caa 0x16c64b886cf0eee 0x2af61bd81cf07b5))) (q (q (w 0x396608681170449 0x88a61ec5e71879 0xdb401a8d551baa 0x396e1a6835106d6) (w 0x242a72ec095149d 0x7246674e5f8d4a 0xb9c043896c999f 0x1c6e38d87909cc3)) (q (w 0x398e2d485a50d15 0x119c20a844d1279 0x181c4684e6588d2 0x9f418c46079536) (w 0xf9a18cc0c1017a 0x39a61088e678606 0xfdc1fa84011695 0x39b614c8b229cd7)))) (q (q (q (w 0x2d92737c3330c9d 0x139a541c37b1506 0x1e2414e4e7181ba 0x318e04f8c629ce7) (w 0x2aaa4e7c1f7139d 0x9a44544aab8472 0x39de12d8d569ceb 0x30615a82b30181)) (q (w 0x68273cc24f05b9 0x6e273dc16b010e 0xf4273ec0a3021e 0x321c0dd43d1879a) (w 0x1d0273fc173190f 0x2c7a2a3c54b0a8e 0x10c42114b1f89fe 0x3a0e34b88f89d03))) (q (q (w 0x2ebc2e78cab0845 0x15e40ad89848847 0x5c60b88aba930b 0x2aee0b981f1190d) (w 0x33125d7c48f0c69 0x23bc2524cab85e6 0x9cc1334e858ca6 0x3a2604282dc9d0f)) (q (w 0x2c32745c6170d79 0x1afa746c95b0ece 0x2b342074e8f8206 0x2bc4243848d17ba) (w 0x2bc64ec83de959b 0x182c35a8ba5172d 0x188c5c985789d23 0x1cbc3988a5b13aa))))) (q (q (q (q (w 0x110c21e86369d27 0x3a5e27d87409d2b 0x349274cc95b0341 0x13040cc4e9b8bd6) (w 0x163428d84849d3b 0x19743594e9f8b16 0x2e94356868a9d43 0x2902751c5eb14b2)) (q (w 0x26545b04ea58736 0x103a753c5790ee2 0x3aa631a8a5908ba 0x3a3a755c3570345) (w 0x13fc2b94e8f8202 0x163c2ac8aa89d5b 0x182420745598b1a 0x3ac633186b29d5f))) (q (q (w 0x3aa2759c1931055 0x26741604ea9897a 0x3ade29f88f89d6b 0x1d6e37d875b0a09) (w 0x18d431b860d17ad 0x2f5e2438d6a8c1b 0x31fc1b74d6b8c1a 0xc4c186885298ff)) (q (w 0x344e68987309d73 0x2c0a75dc3510d61 0x1994327836d0972 0x2e946254b038656) (w 0x390c21f8c029d7b 0x10fc5cb4c03942e 0x3afe50b8e431d42 0x10ba760c32b1759)))) (q (q (q (w 0x12c432d4ec3891a 0x18da258c6790cfe 0x2e62762c5e1091a 0x2544d24b999d86) (w 0x3b1e2f7840e9d87 0xdba764caa90b15 0x3b2e0d1824101ea 0x2cc274fc20d1d3d)) (q (w 0x3b361c985df060a 0x235c173808b0581 0x252c34a89569d9f 0x3b4e34a89129da3) (w 0xdf41ed4ed58d2e 0x245a76bc8d7114a 0x3b6e34b8ed98d26 0x3b6c48d869d12a9))) (q (q (w 0xc9a76dc33312ab 0xac0aa47198e32 0x3b7e265856a9dbb 0xb0253fc2e714fd) (w 0x3b863b886d5132e 0xaf24c3c9870af5 0xf0c1b782890482 0x6840d1815b01ea)) (q (w 0x2eea15ec6d5132a 0x10442e64bbb8536 0x3b965038e569dc7 0xdc2773c4791301) (w 0x4c004800f0446 0x65a774cded047e 0x7cc2b54eeb855a 0xc374816c9ddb)))))) (q (q (q (q (q (w 0x68c4ce82c48007 0x1ba66d7857682db 0x6824cec2af0785 0xfbc269495d92ba) (w 0xb743d043ef87d6 0xb8404282410576 0x87c06887189b5f 0x1c6675a8c0a81a3)) (q (w 0xbbe1bc82ef07bd 0x3bbe0828b171669 0xf52775ceeb0785 0x14b456e43d58e4e) (w 0x55432f8a288e4f 0x105453d4add8d1e 0x3bc617f8e7894f7 0x2532779c2ff1a95))) (q (q (w 0x3bd676a891b0d42 0x2c8a77bc0610589 0xc346b54ef980e2 0x5dc08a88589df7) (w 0x3bf652b83c106da 0x15da77fc1630f51 0x13cc3e74f0189e6 0x3072629cc530aee)) (q (w 0x1f2a60ec8191b6e 0xf0a6dbc47908ee 0x3c161f18f038556 0x25426aacd55001d) (w 0x15e42bb848109e6 0x3c2634a87c89e0f 0xf0223ec47d0e6d 0x1a5c3f24f0b830e)))) (q (q (q (w 0x12f421f85269e1b 0xb6a293c68f0d1a 0x3642787c29505f2 0x3fc5414d919c22) (w 0x3c4604a82c49c23 0x1f52786cf0d0fe9 0x26aa789c7db19b2 0xe1c3ed4f1593ae)) (q (w 0x2a743ef43878dae 0x215400146d78dae 0x64c07f87d4953b 0x3f46d54f178996) (w 0x8fc0078e309e33 0x2f8c750833a9c63 0x252278dc175030e 0x1a3a78ec9c50cba))) (q (q (w 0xa7278fc669073e 0x1ad419d82af001a 0x3740aa4f219d42 0x285c333833b1452) (w 0x3c7c02583a715a6 0x1a743508f1c9e47 0x3c9632e8b409e3b 0x3c8e78f8f230261)) (q (w 0x3c9e7508c9f1685 0x552791ce631e45 0x5f2794c04b074e 0x2522795c013001e) (w 0x552796c69d0d42 0x1a7440b4f2f81e6 0x2e5c610840e902f 0x1a3c34886670bd6))))) (q (q (q (q (w 0x41c36186e29843 0x19ec54285769e63 0x1cb4398897113aa 0xc341898130950b) (w 0xaf41b98a5e9e67 0x3ba279ac2e70e66 0x1ac279bc3950716 0x3cdc1b64f399cb6)) (q (w 0x3cee35089209e6f 0x2496199869d1249 0xabc1ca838b1171 0x3c2c1df8efd0d6a) (w 0x13fc23e4925924a 0x15dc2bc816909f6 0x4044ad89d50342 0x398439587310206))) (q (q (w 0xf0223ec08714fe 0xabc5f24efd9e42 0xa7463c4be58472 0x1264334833b001a) (w 0x207c1df4f2197ca 0x33864998ce0903f 0x14742f3859b1681 0x4c41d38ad31c86)) (q (w 0x3cf62d3865d065e 0x345ee8f1f0675 0x3c8414e86090022 0x3c864ce85a70786) (w 0x3cfe469869d1189 0x132c4ce8f3d1e41 0x245c34d89129e43 0x3d0e5a18f419e5a)))) (q (q (q (w 0x23147a2c6a1119d 0x288e51185789e8f 0x3d0a652cca50ee1 0x22c53a4f219e42) (w 0x1a743e64f4985ce 0x3bd479083c08f9b 0x242a790cedf0356 0x3af43064f4b9e76)) (q (w 0xf0c5fe82ab0cce 0x307275ec6bb133a 0x29fa60ecc530a82 0x1efc279847917ea) (w 0x22725fac9191126 0x1a844a587c914fe 0x2fd460e87710e66 0xdf43d94bf58f42))) (q (q (w 0x2fd47a34c1d8f9e 0x15ac0f681f31e96 0x2fd679084cb0386 0x2662573cae70ddd) (w 0x314e17484771d26 0x1e02585c2e91615 0xdaa790c73d0d36 0x240078f4d8446)) (q (w 0x3d4623b88d09e9f 0x36dc3038ca50af5 0x1a4427785231c6a 0x1e8435d827304f2) (w 0x15e2291c2410732 0x3af46db8607194a 0x199c29d856107fe 0x37b44ce89c50d6a))))))) (q (q (q (q (q (q (w 0x1e841e182890a46 0x3934120839914aa 0x7cc1b6836f0666 0x3b7c0f681ab035a) (w 0x2fd477a81c30732 0x101452c8f2e8a47 0x9cc13c8c271c6a 0x38044ce813104ee)) (q (w 0xccc52b86bb13e2 0x32961b7836d0652 0x4c4199899d1c01 0x27f271ac9f10782) (w 0x3af6205840d0ac2 0x38d276fc69d11a5 0x3294797c3950716 0x7b40d581ad03e6))) (q (q (w 0x2fd477a84cb0ad6 0x8cc71a45238a46 0x15e42978e4697eb 0x276c3b382c508ce) (w 0x684377895b0e1a 0x11343af4ca59abe 0x2514488893d0a7e 0x18342368cc1194a)) (q (w 0x173c14482ab0bea 0x19bc3238643077e 0xb427484970976 0x110c029800b0056) (w 0x8cc11c86bb02aa 0x1a3c4e38cbd0476 0x278a25dc56b0a2e 0x1ca400b853f08f2)))) (q (q (q (w 0x45c47b89e510b2 0x6142b584bb01ea 0x85c65e817702ea 0x6ac0ad83b50386) (w 0x2dc6b585f4830b 0x2b7432f8011009a 0xefc63c833b02fa 0x8ec11982390d76)) (q (w 0x12ee34781ff0356 0x2a42748d910849 0xab40be800710c6 0x6ac25d80710556) (w 0x12ee4e3851703fe 0x1d7e585876d1619 0x251c04a844d14d9 0x2c6a47bc9151072))) (q (q (w 0x180c47b8b0d0eda 0x2dc27482b70822 0x5f456e864700f2 0x70c1df8c790676) (w 0x7fc0d5815b0472 0x271c2e885170d1e 0x18941748cde816f 0x1dac3a38a5b08d2)) (q (w 0x23dc23b8b0d0ece 0x5f443184e90822 0x12ec2ef80b700e2 0x7fc0d5815b0386) (w 0x1e844e385d10a2e 0x11dc6168b0c816f 0x23441e989ca8977 0x254c41c8815012a))))) (q (q (q (q (w 0x17d46c882e10976 0x197c64b8efb0ba2 0x1e8435d833b0c8a 0x1a3c11d82330472) (w 0x1e40368a210677 0x434271817d0022 0x70c05b80f5022e 0x271c28b81ff0356)) (q (w 0x6ac2b585451e96 0x1e63d0818503fe 0x18944a9853f1229 0x25ec4ea87830af2) (w 0x36dc30382c10e1e 0x14fc3df40b78f42 0x14fc46241858fa2 0x15e40c282e71d9e))) (q (q (w 0x1d1c36a87670582 0x2d8c274465f8e9a 0x19bc323865f1cb2 0x11b4249840907fe) (w 0x1aec05b85eb0c6a 0x145c3d08289197a 0x1a3c66085d10ad6 0x197e2b58517138e)) (q (w 0x197a337ce831211 0xf041558299055e 0x8e40e181ed0786 0xb9c4f3465f80f2) (w 0x20242a283d308f2 0x23ec46189090f7a 0x197c431c2170ad2 0x197e3d085230386)))) (q (q (q (w 0x331c47bc2e90975 0x278e2638a28928b 0x15e40aa86f30ee1 0x1bce0e1846d0172) (w 0x200c4688e8d18f5 0x251441388c519be 0x383404a86f2928b 0x45c08684e30676)) (q (w 0x2d4059815501ea 0x251418686350172 0x7cc3d081c30d76 0x1a3c4f189c70ba2) (w 0x151466081ff0a2e 0x2e60f981ff0ad6 0x2e219dceb90c69 0x1e432f83c1133a))) (q (q (w 0xf7c0d0882680f3 0x15e43b88733132a 0x1e8465e8db70c0e 0x1d04254860c8173) (w 0x11cc23783d10016 0x1f0c3e8801708da 0xb8417287b90f5a 0xf7c52f83db0af2)) (q (w 0x8ec35d872b0ece 0x11e44ec8a5e8cbf 0x256c0d087ab0de7 0x11e44f0465f8cbe) (w 0x197c41387b70342 0x56c0bb81750172 0x288a05cc7a1197a 0x197e3d08db70c0e)))))) (q (q (q (q (q (w 0x142e5d2850b0c69 0xaac15681970cbe 0x2e44ce83c30512 0x2e63d08cbd0d76) (w 0xfea32fcd6d107d 0x297c3ae84551192 0x276c395850508ce 0x256c1f5842b095e)) (q (w 0x6845a987990dde 0x56c77543fb88f2 0x14ec0c2865f07f6 0x1e8465e86730172) (w 0x70c09a81ed1982 0x1e40a283730a46 0x1ef42a286f28173 0x85c2b488fb1186))) (q (q (w 0x1e8429181c30172 0xcea05cc07906e6 0x56c2368903133a 0x27540d08579161a) (w 0x2b94395873112b6 0x20ac404854f012a 0x8e435d88c31212 0xfee04a8cda8677)) (q (w 0x1bce40a83d312a5 0x2fc3d6c06d02f9 0xabc15a8c790f73 0xb8423686f30c6a) (w 0xf6c4cc83df0af2 0x1f0e35d872b0ece 0x1f0c4ad81a119b5 0x1f0e1fd8cbf02b6)))) (q (q (q (w 0x15e437982e117e1 0x1d9c1ed899907be 0x2452379c6bb0e56 0x26624ecc81502c6) (w 0x1ca4ebcb0d13ae 0xfd407282270532 0x111c20884e90076 0x2d4059846708d2)) (q (w 0x354c31a826308da 0x267411986bb061a 0x20e44ec81a080e7 0x256c3a389d700e6) (w 0xf044ce83fb0de6 0x70c3d0833b0f86 0x1cc58688d0816b 0x1bbc4ad89db0ece))) (q (q (w 0x231466f880318f6 0x1f0c1e080b5104e 0x1e840e1833b0a8a 0x2544ae8ae480e7) (w 0x20bc463880d1496 0x7fc0f980731252 0x52c0a081490172 0x148c0e1807906e6)) (q (w 0x11e478440738f42 0x1d9c2bc8db500f3 0x1e42bc40b592b6 0x1a5c54e40b98ece) (w 0x11a41f680630046 0x2e43a3807908ce 0x331c2f688710196 0x68c0d085d111ee))))) (q (q (q (q (w 0x2bc2011c7a1016a 0x2e63d08db70c0e 0x6840ad8b9f0045 0x336c0bf83b5016a) (w 0x1d72011c7a1197a 0x1414134801b0db6 0x4c436f89db0ece 0x1bbc4ad84af0856)) (q (w 0x6843cc8b53077e 0xf0c23c81c302b6 0x6e17381351572 0x38c40d0815b173d) (w 0x2dc38785ed0da6 0xb9c00d82890582 0x19cc01181850cbe 0x145c3478e63197a))) (q (q (w 0x70c0f689c70ba2 0xefa00dccbf0f42 0x2d609880239c62 0x398c00d839f074e) (w 0x1cc291856b0a2e 0x3aac161401b83da 0x1ccc36a899514be 0x6c66040b785ce)) (q (w 0x3961e989e68037 0x148c0e1801b10c5 0x38c6cc401b8f42 0x5260be8007021a) (w 0x2e7c19dc1310781 0x17ac2ef8d550292 0x1a3c2e889450bda 0x52628b8e63138e)))) (q (q (q (w 0xe9c19dcf2b0675 0x145c7318149073e 0x7cc660856b0a8a 0x70c039801b03fe) (w 0xdf423e401b8f42 0x1dc405b8f0880e7 0x1e662480790af2 0x246c45280730fa1)) (q (w 0x23d449c886f12ae 0x1ce65e8cdb00f2 0x3d240d080651539 0x404081895b08ce) (w 0x3984395874d0d56 0x23741be8a7f016e 0x11e429f89191126 0x5263a68b5080f3))) (q (q (w 0x1e448d88a5016e 0x1cc0c2865f08f2 0x33042b48cbd197e 0x19bc2b4821702fe) (w 0x11bc39b40738386 0x15e40ae815f0206 0x256c4ea81a10346 0x1cac39884fb09fe)) (q (w 0x202c1be8b2915ca 0x2464486885511ba 0x1e662480950d2e 0xfee1e5846f18a9) (w 0x15e42bb82e305ca 0x1d9c1ef8ed7163e 0xdf463d895b0e56 0x255c48d88a51036)))))))) (q (q (q (q (q (q (q (w 0x1e447a893910de 0x151465f8cdb012a 0x1cc0ff81f31982 0x148c1da81c30036) (w 0x3b842bc401b8f42 0x6ac40488f90a82 0x22c173856b03da 0x70c46187bd08f2)) (q (w 0x3132039c7a10a46 0x1f2203cc479016e 0x11f63df84478d42 0x9b41ea407980f2) (w 0xb0c136c345054a 0x1b5452f83dd0582 0xb9c2bc87710e66 0x225c42287b308f2))) (q (q (w 0x1b6e03c87a08a0b 0xdd4152c2a507a9 0x297c17783dd0582 0x15e43b887330daa) (w 0x20c43d5847905ce 0xed428286db103a 0xbbe3d08cbd0d4e 0x119c36dc44d119d)) (q (w 0x11e42bc87670e8e 0x32f417788c50f6e 0x3bf41e142ef8f42 0x3c6c6f3881e8de7) (w 0xbbc29d86b50de6 0x15a478f821702fe 0x6c0e180730a2e 0xed403c850480e7)))) (q (q (q (w 0x119a177c17f0d4e 0x26543a381a10a6e 0x11e42bc87710ece 0x1e8417788c50f6e) (w 0x1eac6898a7e85df 0xbbc4138823107a 0x127a177c7a1197a 0x10ac2978505921a)) (q (w 0x15ec1f68455095e 0x1d343b8846708d2 0x11f43538479016e 0x12be3a68b9a816f) (w 0xb041c283830549 0x1ccc36a8a5f07ba 0x11e417384af054b 0x21143d988931146))) (q (q (w 0x2de35380b7112e 0x5244ca85310341 0x23143db84790707 0x1ccc0a440b7816e) (w 0x20b43d58a7f08f2 0x2dc4138823107a 0x85c65e817f05de 0x2de3d083b50386)) (q (w 0x241c23c8f1514fd 0x15a446188910f7a 0x148c0e18073016e 0x2482039c01b0f42) (w 0x1cc7a540b79c8a 0xe16375872a80e7 0x40c1ab86d500b9 0x15e472a87710202))))) (q (q (q (q (w 0x180c573405d88ee 0x14ec0c086b50342 0xdd41bc83dd00ba 0x11dc04a8c531d26) (w 0x2f946f3405d85d2 0x43406b8f288303 0xefc1e0817d1c62 0x145c78f8f231442)) (q (w 0x14ec0c086b481af 0x271c50b85d111ee 0x43628b8c5306e6 0x60648a86a1128d) (w 0xd5e31a84870ac1 0x2ff4305830d0cce 0x3d1a1bac6bb1bbe 0x35c1ba8181021a))) (q (q (w 0x70c2b580d79d7a 0x4367a581f303fe 0x3a5a1bac38507bd 0x15e42bb8df508de) (w 0x256c4ea81a1163e 0x1d021c2c72b0e62 0x2062257c54d0a92 0x23c449a886b00ba)) (q (w 0x19d202ecc5306fa 0x1ffc4518c7b12b6 0x11dc174805d1126 0xfec2bb405d812a) (w 0xb941ed8b1f0af2 0xdd4395876705c6 0x6842a0837d12b6 0x2454432892f12a2)))) (q (q (q (w 0x205444f88eb13b2 0x130c1ab43fb812a 0x1aec5fe860b1bbe 0x1bae350881286af) (w 0xc341ab46f39016 0x2464350894a86af 0xf0c63c817c8ebb 0xf2c1ed47c3853a)) (q (w 0x31ea40ac3850d8a 0x1674486867912fa 0x1afc40a48198b42 0x237435088e6902b) (w 0xb1438f89b090c7 0x21ae10e821b10cb 0x1acc23984ff1b95 0x2054365853b095e))) (q (q (w 0x16440c886b10c6 0x2b8c08081030f86 0xb8c172881f0646 0x1bcc3ae837d06ea) (w 0x1f0e1ab87a1012a 0x1f0c40acc471125 0x357c3d0805d07f6 0x13ec47e405d9e8e)) (q (w 0x3a3c2bc857708de 0x1fe440581690a62 0xfee58f8805101e 0x237436584af0709) (w 0x206463d815f10aa 0x2c7c065810307f6 0x256c4ea81a10346 0xdf41ed872b0e62)))))) (q (q (q (q (q (w 0x43402e8f4a870b 0x6c03981ff03e6 0x99200dc1c30f42 0x145c5f580ef1dba) (w 0x271c08c836f04f2 0x14ec2bc40738732 0xfee0f6856a821b 0xfec4048eb701c9)) (q (w 0x24243de847905ce 0x3960e188fb1186 0x85c34780731c25 0x3942b48ddd0a2e) (w 0x1e8400d83990a46 0x15041208a2481cb 0x20240d688f906de 0x22c17383fb042e))) (q (q (w 0x23ec46187bd08f2 0x17d23e1c3990386 0xfcc4db85bd1842 0x9e403984a709d2) (w 0x271c10b833306de 0x15a46ee85170232 0x148c3d080e50f86 0x6c1cc8a5514ae)) (q (w 0x13a2072ceed00e7 0x2fac2fac5bd094e 0x278c0aa804304ca 0xccc347836f04f2) (w 0x377428b8119138e 0x295c03981ff01ca 0xdba039c01b0732 0x26ac79787711902)))) (q (q (q (w 0xfec10b81ab035a 0x22c1738e831212 0x23ec00d87bd08f2 0x1e8403989071186) (w 0x1b2c25740e58a46 0x39677680e487f7 0xdd41b98edb1bb9 0xb12257c569197a)) (q (w 0x2afc4df82890482 0x1f423e1c3331646 0x12bc17387bf0d2e 0x12be2b48cdb0f42) (w 0x10ac22a853d0eb5 0x11a423385790af6 0x11e479a874d0ee2 0x249c3e7883d1232))) (q (q (w 0x11f222ac8f1126a 0xaf43b8857908f2 0x1f0a15ec37506e6 0x1f343df453d8232) (w 0x32f429e82bd05ce 0x109215ec7a10ad2 0x101407780391716 0x1e4c540866d09d2)) (q (w 0x4646ee836f0652 0x3ba43058a9881df 0xdcc1ca838b06ea 0x14ec35a86b301de) (w 0x32f408c853d057a 0x3be3d089f10ad2 0x15e2152c2e70549 0xa940a4c7710292))))) (q (q (q (q (w 0x20c441687ab08f2 0x32f41da80ef103a 0x1e84353817f0ad2 0x3bc492890a81df) (w 0x70c09a84af08aa 0x32f410b80730036 0x148c3d080e50ad2 0x6845fb88d280e7)) (q (w 0x3be3b889950d3a 0x3b7a152cde71e6d 0x14ec35a82a50666 0x332446b80ef0af2) (w 0x1edc41388c508f2 0x32f403988cb118e 0x4642b487a10386 0x2552039c01b01ca))) (q (q (w 0x15a466d80950a7a 0xaf629e8f40854b 0x60222ac7a1012a 0x3cdc1b98c5306ae) (w 0x3af408c83331bba 0x148e6f68f36895f 0x20b4257869d1075 0x70c1528455105e)) (q (w 0x6c07285690f42 0x6e7a3807303fe 0x22f435286991235 0x3961db82c080e7) (w 0x268a152c6a50f7d 0x35c4661401b8036 0x2b3449e43b7848e 0x115647489471292)))) (q (q (q (w 0x1d8a257ce5f115d 0x18fa29ec4f306fa 0x1a94462475b81a6 0x1d1c6d24763914e) (w 0x1cac1dd8e988f87 0x3921ddc3dd14ea 0x682072c6ef0e1a 0x39604a80e50772)) (q (w 0x39607280950775 0x22d21dcc2730c65 0x8a21ddc8ad0d42 0xccc6fe8e851442) (w 0x23e408288928f9b 0xefc6f38e308fa3 0x1fe45f281308ff3 0xfcc2e3480593e2))) (q (q (w 0x310c348480f87ee 0x1ad22b7c4ef0ade 0x15ba402cea1100a 0x14c439348198f1a) (w 0x20ee197881e8e4f 0x224650b851d1e4d 0x1d9c4ca8a030a69 0x1c9c2bb45358ee2)) (q (w 0x30a41ea45358a6a 0x37f41148e848e4f 0xa641e148bd8666 0x14003817c9187) (w 0x23e434e890491d7 0x23d6099815291e3 0xf6435586a919f9 0x20165f188048d53))))))) (q (q (q (q (q (q (w 0x23f600480131c9d 0x22da482c34d0261 0x38f439d49098d32 0x240098deb001e) (w 0x2f746ad473b8d76 0x3a4639855f172e 0x3c82074c07d0476 0xfd400880150672)) (q (w 0x32d219cc3f70016 0x4c47a749258abe 0x24d634c87b4925f 0xdba4a2c2271e99) (w 0x2a141ef427784ee 0x241648286b29293 0x3d024dbc6a51231 0xdd41b989e7942e))) (q (q (w 0x75c48d8517012a 0x11dc1c188f69447 0xf521c1c09503ae 0x1c3c15086d318f6) (w 0x17b433082c310e2 0x24e44a98955048e 0x22941bc8a3910de 0x1a3c2e8838313ce)) (q (w 0xdd41b98345138e 0x25428b83b503ae 0x10641238106868b 0x1b2c36187450dc6) (w 0x289c235842b07d6 0x59c29885370042 0x1d1c0d082c302d2 0x1cac10e895b12f6)))) (q (q (q (w 0xd141ee8a751396 0x75c09a8ed51446 0x41e3d080950996 0x119c12384290831) (w 0xa2403182c508d6 0xf441e18a9d0e8a 0x24341da84cb07a6 0x8760ad88dd10aa)) (q (w 0x38c44e280e91a05 0x276478f8c231492 0x1aec3038953127e 0x3c7c39d40e99cc6) (w 0x18dc4ce85ed1472 0x3a473186bb0c6a 0x3cc2074c15b05c2 0x840748247111a))) (q (q (w 0xa2416282410436 0x132c09a83c30782 0x860ad80f50a2e 0x3a651c85ed1009) (w 0x11b44028d8908cd 0x3a44e38637074e 0x2ff444c40e98d76 0x40c10e434595a6)) (q (w 0x8760d181a10202 0x2e5a1bcc51713cd 0x1aec06b88051d46 0xe9c46f85171cc6) (w 0x1efc769891b06f2 0xb840eb819b122a 0x2c7408382e705d2 0x299c16240d78f42))))) (q (q (q (q (w 0x1bbc367870d06b6 0x1a5c4a643838dda 0x115403c43d18d42 0xe0c12380e90a76) (w 0x25428b8e6303ae 0x1e637789db0f42 0x3a6450865d0689 0xde478e83a71c61)) (q (w 0x1e40d0815b0786 0xf641e88f1f01d2 0x25428b8e6303ae 0x1a5c3d082e905c2) (w 0x8203cc69d0d42 0x5a40b38531164a 0x25ec4ea81a30342 0xf6c395873112b6))) (q (q (w 0x1e41e8837906e6 0x35c34b86a1128e 0x75c00d810705d2 0x863d08095163a) (w 0xccc26385f504c9 0x55c0a982790056 0xdb452b89c70d1e 0x8408c839906de)) (q (w 0x1d7458e801b0a2e 0x1aec74883568043 0x35e0eb837480f3 0x872074c37d012a) (w 0x1d9c36a89950e8e 0x1ce423785790ee2 0x1aa462d84ff09f6 0x2540eb83cd0d56)))) (q (q (q (w 0xb9446e8855121a 0x3abc5cc410781d2 0xa10ec6bb1d8a 0x1c840d0870d1dee) (w 0x4041da89b10706 0xd161be8ae30206 0x244410e84c91e81 0xf541a08345048e)) (q (w 0x41c48d805d02fe 0x2541da81d70336 0x237442a890d121e 0xb9c3df82e311be) (w 0xb8417282e9122a 0x19cc3d0889301d2 0x19fa074cb1d0042 0x1d0c2e886fb09f6))) (q (q (w 0x106423789110b9a 0x119c12082470822 0x18403182c508d6 0x2c7c06581030006) (w 0x25c44ea81a10346 0x1cc44ad897b0e8e 0xf6c0bf872b0e5a 0x224c1be80e9070a)) (q (w 0x1aec486885511ba 0x2541da84cb03ae 0xe3d08b1d0042 0x75c1ba837d188d) (w 0x19e2030c7a1012a 0x26544b8814915f6 0x172065c6bb0dda 0xd1c1ea87c902fe)))))) (q (q (q (q (q (w 0x87202ec3b50b42 0x36e4264893d1492 0x1bcc7a082ef0d76 0xc8c4328241048e) (w 0x14c41e183c10512 0x32c63d81a102b6 0x75c0cd83d100ba 0x251c17380950ce6)) (q (w 0xb941ec86970d42 0x18417082e905c6 0x843d08b1d0006 0x18610f886a80bb) (w 0x1e84010809500ba 0x106202ec003188e 0x1c1c3a2829314ee 0x59c0b48c570d96))) (q (q (w 0x35c171806107d6 0x2c7c29b810308d6 0x1d1c4ea81a10346 0x1cac398895b12f6) (w 0x75c1be83db0d42 0x1746238095076a 0x2c7401084cb0006 0x75c15e40038f42)) (q (w 0x2c7400187a1012a 0xe2c1958ddc8007 0xe00189a28043 0xd8202ec6bb1479) (w 0xc7a5406194d6 0x32e35d84228007 0x245206bc1e31291 0x180c79e860b1616)))) (q (q (q (w 0x3a632e8b431a16 0x3045ee862b0d15 0x2d0c6858f3d0c1e 0x3066a089f10cba) (w 0x1efc46f80851e82 0x118c2b941078116 0x1d5c4ea853b09a2 0xd740358723032a)) (q (w 0x6e419180f51966 0x202c0b983c10786 0x13cc1be894903c6 0x20b447c81071232) (w 0x214001801b0f42 0x5263008466820f 0x1e0c23b87090e8e 0xcdc5fe80e9122a))) (q (q (w 0x1a2c3fc81310ba2 0x11745ee8f1f15a6 0x19745a18ea10c06 0x237c4f889131e82) (w 0x59e587829c81d3 0xd7432a80f5138a 0x1c2c4b886cf0cf6 0xf0c19182890582)) (q (w 0x202c3df81730782 0xdf44a481e303d6 0x23e4074891909e6 0x1e844498107105a) (w 0x7ac3d440e98006 0x30405c810783c6 0x224479383730802 0x3cf45fe899d02e6))))) (q (q (q (q (w 0x197400d8d411a16 0x2e6750853b1686 0x6d41e0899d1e79 0x1cf205ccb430172) (w 0x2e479640c18d3a 0x35a0b4c0e90ad6 0x252c40984f306fa 0x5cc35080d79202)) (q (w 0x2f44ea8c10843b 0xd7409e853b0e46 0x1ac0c781950f92 0x35c04584f306fa) (w 0x1a84480894b0f02 0x2140dc80f5021e 0x27140b387c881af 0xd7432a81eb01ea))) (q (q (w 0x13cc1be867b1292 0x1b3c35089011296 0x35c160870b12e2 0xf0c63883230512) (w 0x3a42b5821d0782 0x3cb40b4801b0f42 0x268c0748c4701d2 0x97c11740d79dea)) (q (w 0x288440f859b02f2 0x39ac55f8d730782 0x2e47a040e98666 0x166c12f82288173) (w 0x28840bc8e85027b 0x59e1998abf0782 0x15ac088c1111e82 0x357a06bc0d71346)))) (q (q (q (w 0x11cc75641698ad2 0xc0b480d68373 0x1d1c501801c81af 0x268c05c8ef4803b) (w 0x17fc23240b98ad6 0x1de431b85b508da 0x262c39085d113b6 0x1aec12384151362)) (q (w 0x219c3b8421d86fa 0x12f4262857302a2 0x198c23686b30a76 0x3b142f1840f0c6e) (w 0x12c10e8911043f 0x207c191832f0262 0x1e41be84f300ba 0x244c46f89190f7e))) (q (q (w 0x8767a089f10d76 0x1334236853308c9 0x17444ed87570c6e 0x26c44c587210e46) (w 0xdf435d8247082a 0xa4c10f893c8527 0xc8c1978e2b0096 0xdf4279805d103e)) (q (w 0x23a44a587c900f2 0x27c435d821d0d42 0x1a8448040799e82 0x205403c821d91f2) (w 0xba41708ef50302 0x268c00d87a105ce 0x268a00dc0d70172 0xc00d8d5f0222)))))))))) (q (q (q (q (q (w 0x1d92001c00302d2 0x6e00780090026 0x31406180671ba5 0x179c34640798c6a) (w 0x4c39f40b9874e 0x22a206bc00f0012 0x446486885511ba 0x3d2a0b4c3b51345)) (q (w 0x9dc0ab40038006 0xc7a3421f872a 0x18d418687b68007 0x9de35d846d08f2) (w 0xa4e1df832306c1 0x9da15ec1cb1005 0x9de23b88d10c16 0x38c2177c1771099))) (q (q (w 0xc4409843458556 0x6821a3c9f1184e 0x2dd21bac1cb02c2 0x3a121bcc44d02c6) (w 0x1f221c2c1310026 0xf3645a88371cf6 0x20dc409809506e9 0x72c71c4375916a)) (q (w 0x22b4416880b012a 0x15044f08c7a87a3 0x9fc13985c887a7 0xfae4db88ba87b3) (w 0x10660e581d50f51 0xeda211c2390931 0x1f2448083b78116 0xedc47c4429927a)))) (q (q (q (w 0x10a435089110f7e 0x2d821dbc569102a 0xe0e12381d50706 0x227449e88370f92) (w 0x224c1c187be8853 0x10a4350882d1222 0xe0e6db83b7197a 0x984221803502a1)) (q (w 0x2f446e286890bf2 0x56c0c586450706 0xacc1e183bf0d62 0x25844f583090556) (w 0xe841cd893b05c2 0xf941f38373074a 0xe0e35387a10d76 0xc441858131103d))) (q (q (w 0x10a6185883b076f 0x24ec305850b1bbd 0x1a9c35d842907c6 0x14bc489442993e2) (w 0xb0466e8b0d0c02 0x1e2c36a874713aa 0x2442215c78d0f06 0x174c22ac93d0d42)) (q (w 0x6043ae842b0c4a 0x1d1c0a482c08857 0x5263b887670daa 0x7d465e81c30855) (w 0x300c1708db70f42 0xe0c105842907c6 0x131e0018f411346 0x126418d864507b1))))) (q (w 0x37121ecc6bb103e 0x1ac432288eb04c2 0x8cc50d8f050566 0xf8c263889107b2) (w 0x10a40fa82010d76 0x3d044d183830416 0x3d98006 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008928924963815577),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,8412526040113757782044),(14,68623707732133950399835851584589807650),(16,1094492919233421465),(17,8412557569709867106472),(32,1013428126947156118),(39,7822338328240803946633),(46,9335137991416534663313),(47,846853145309220565352855535686),(48,16624574905800796888285198),(52,66498447125093785481150608),(57,2064570),(60,4888650036809389061763909698068616),(64,711654509138894875),(90,1026923531458674856),(91,15033172043),(92,1121530463137374361),(96,1089951383434608731),(101,8523413698179507732623),(103,106114684526737),(104,282270278373146871828672757766),(106,534854176828936409132123234440),(107,8855464075063215849584),(114,2398342468351690014751),(116,623996742166607659128142946454),(119,7160166015588159230856585191612430),(131,702640713217089569),(134,1585388571379499040),(136,27203930336646697224339496),(145,8523395679932774604935),(150,963870386419859607),(151,963870386017198219),(152,1026919683100868776),(158,1022417731935420554),(164,13023883245182758805518),(178,6862891406993494630427),(179,8966081492959718793366),(180,59),(182,14206428078128464511811598),(184,8191075032089131884683),(192,1966192),(194,1134986277444886544),(197,121508115734677),(201,963870386016215063),(220,1585333595798208585),(270,1753174),(271,7969817691493806317718),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,14905419600110310195234),(278,873791246241448070),(279,873793445264703622),(280,873797843311214726),(287,107214464712872),(292,10847144907794660253702),(293,10847144912192706764806),(300,968374537145409671),(304,819750800968704134),(305,1035927981531660455),(306,1035923583082487942),(307,1035927981128999046),(310,2515266397298923036788905084207132),(315,76472786203268412481347648),(326,2170465435547780508135207559380998),(328,6899798441129872670736),(329,11437823592292419944470),(331,72844938756707060769087634),(334,95669055742090),(335,102266259726474),(338,9664159760),(350,7084252339176946802719),(355,58337570707452373950128295),(356,71939498851661743459262635),(359,1076466425558990991),(375,58035339130936131205513280),(395,7084346957107501006992),(396,4868293345967603203088656224075916),(398,1080969475564880016),(399,7084382990303103352984),(403,11289920815357093109778),(412,13087752374),(413,68915671611059932532818076),(414,1089973376486105234),(418,1026919682966642856),(419,626472622208311951479354564780),(427,76473450430197746992644241),(442,86445059002895916090531887),(444,34156102417190208386867217),(449,42041764544411246928473960293921398881),(450,73450656274817509529845928),(451,1116992773347090489),(470,1116998273120780440),(472,1116994424628682904),(475,72846193216376563832332462),(476,8892402629997260775591),(477,1523770),(486,708157923351669301417706119200),(488,86445059002895915486494767),(489,29319808793381737081315342),(490,2515266397298923014271456770277404),(492,626465367952377457605872918625),(501,16644522104),(503,188022327369750),(504,194621209395299),(509,16617317571321613030285861654378921990),(524,702640713216827423),(528,126458200129735),(529,139104597442741),(530,126457260597382),(532,42041764588986458846064783617147740304),(533,5030631862441284904176708720263182),(535,1085497268072218825),(547,9664421904),(551,247615514129579596624601300998),(554,1884262),(574,1179664),(577,8892357587952331268290),(578,8412728724089973784721),(588,139104597442732),(589,139104932995265),(591,2515266406971510306941989988876316),(594,117661972979858),(595,133055135768722),(599,15033909344),(600,931043344219167655751412285492),(603,14564352151),(605,4169432588352093552672),(635,122408203798455938494070850),(642,307037240588872625725987373084),(657,68915671624570731414888598),(659,75264635291046463315312792),(666,29319808829440770737168406),(670,299610809352780439751368302624),(674,138553498763357),(675,123315045737123898500644930),(680,1085473625417711761),(684,616563056637872157411526312093),(689,138553297805468),(695,911199131335221672207444549680),(698,56220806644802932565295151),(702,299616551934913576221182001177),(714,125903880405126),(715,1022413884181561479),(716,1982691),(717,1884387),(719,13429788191944845393964),(727,13208413754460270772294),(728,8539496118570289373311757392994342),(747,13208413748962376736809),(750,13282160193960348811304),(760,1121530462063894697),(761,1117024664621465800),(763,74962293209714411527602344),(764,1117024664621220008),(770,13577366650333239574576),(771,8855301942176215605295),(774,5050916750347700426100897631043757),(776,131957301805228),(777,9298244511517264969932),(783,4169450606599229603872),(784,13577348635934797389872),(788,8264843986837359870045),(791,15906513073),(799,4316799350066922192914),(813,13724936101522781667380),(815,1134993974026280990),(821,1117027414004564148),(822,1117027414004367540),(823,16913186902),(824,9298276039463032750258),(826,1020099166546597742856454406176),(827,13872496542763753201752),(836,131957033476281),(860,9335151511562608091308),(863,14351864145614343323654),(864,1860017436120989718),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,34155991687204313848217632),(873,3514655),(874,3547439),(875,1116998270905163831),(877,105559223787584),(878,3318029),(879,3481873),(880,3547409),(882,3449113),(883,3547417),(884,29319845722906927923716122),(885,10469728284),(888,9187573042176412975271),(889,1277980),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(894,3186983),(895,1004405532986228875),(896,8523395679932775022793),(902,3481903),(904,106114617548960),(906,3186995),(908,215418191336774992334095114254),(909,3055923),(910,1139547611097211064),(911,2548015),(914,3547447),(915,4192708897484432990538671336357066817151451164),(916,711649014735487006),(921,3547457),(922,3285347),(923,2028448957264014187361744988487686),(924,14942313105852063088706),(928,15052993570294320398402),(931,3383631),(932,2951812335760220307470),(933,2951812344557387202574),(936,1860043276859138070),(937,3449175),(939,3514711),(941,4316911943906366947368),(942,2031736),(943,34156139337732941200875552),(945,12886425664),(946,702641815480746012),(950,3023201),(951,8302034751047790174353),(953,1116972981198831736),(954,3383655),(955,3449191),(956,3481959),(957,2271889873848535090615370251567138),(960,80273610948714),(962,1697919189174255696),(963,16980344949),(964,16040878255),(969,136355885244595),(971,3088737),(972,436897544447148049),(976,1425454),(977,134156727574675),(978,100616656593031),(982,711654513434574991),(983,11806208973589243494429),(988,4219177000211701859104858863403144),(989,8892402621749313249456),(993,15237474528977861599249),(998,8966081492959786098834),(1000,963870381855465495),(1003,684627416971264024),(1009,69518842685763405895426071),(1012,810742502202212376),(1020,8744783614469786189992),(1021,7896026202252887867535),(1031,130857454854339),(1034,1490998),(1035,133051376689180),(1036,1069655456363750347394532450352),(1039,102816284000428),(1053,1094477525936357548),(1057,783706608773414958),(1059,819735405792378934),(1060,837768498281513018),(1062,864771402066083904),(1063,1035943925054292115),(1065,963869287847886934),(1067,80273610948698),(1068,1008886590141939808),(1069,770202408169201810),(1071,6899884011172933025930),(1073,67),(1076,86441553801710807428620317),(1078,5132063720829920483788770644697288),(1080,1135006073687965820),(1082,1026942225639678146),(1084,67103315912804819283296390),(1112,999917328870269063),(1113,68917036670121387039621213),(1116,1008905284121591904),(1118,73450139590326567721648266),(1121,102815948292235),(1137,133605831188693),(1141,86871888846983),(1143,133605831123122),(1144,16242098262),(1146,35893496777464856511355678580425244806),(1150,8412526040113757683728),(1154,9335079442970366541992),(1156,131953878605936),(1170,139101979648157),(1175,564559297605610791693488291986),(1178,102264246083600),(1179,1116991675178483832),(1181,7121285487298574753916),(1186,7158165463545855164550),(1194,2064626),(1196,11142049619144025038865),(1197,3383583),(1198,1445673074652561422),(1199,1445673074652561430),(1200,132504104575136),(1201,9150621011627119288416),(1202,9150621011629736509529),(1203,69518842983037269615321177),(1204,1445681871819456526),(1205,9150666047626010296409),(1206,19647110820264355939139598),(1207,12550815771),(1208,3449209),(1209,4888650045273050160963861810184224),(1210,1445722008624889912),(1211,9150593986187708997784),(1212,8412692696941886718105),(1213,3383599),(1214,3088671),(1215,299615645461932312132019552281),(1216,36574286124865180886564896),(1217,12986944725439260139551),(1218,46849454592792328503812110),(1219,29319698112917294823948302),(1220,3088695),(1222,8855148803293056737310),(1223,100617260703894),(1224,614090803816416130059610947782),(1225,36574286124867380446887992),(1226,3547423),(1227,12550619179),(1228,11806425149669892284448),(1229,1080949679992873053),(1230,130304678666394),(1231,96719821358681035907727392),(1232,68916963040788673358667911),(1233,186),(1234,10551947470165694996494),(1235,91280762353413128888647710),(1236,1008911880251637793),(1237,106393368057717874364260432),(1238,8965991420966902775942),(1239,968374535870169230),(1240,11437526296992653131814),(1241,76171477315281164759933111),(1242,999917328803635350),(1244,8523395679932774670486),(1245,1364608281359892494),(1246,14206428078128464511844366),(1247,11179569179656989171726),(1248,10551974489564368805902),(1249,837771247731761298),(1250,139104596893867),(1252,1139547611231568050),(1254,9334921798841869369497),(1255,8302034746649273950361),(1256,8191322730618527359118),(1257,963850593868234838),(1258,3514721),(1259,34155733486830477442932768),(1260,1080949679992332315),(1261,3481935),(1262,1085473625417785504),(1263,8892344075504450085024),(1265,134702188167317),(1266,707150362641645626),(1268,9335079445721964413122),(1269,1139531664957218976),(1270,1445681871819423758),(1271,684626314707345437),(1272,2072805),(1273,3383607),(1274,36574286084320138514333728),(1275,1400655221998616608),(1276,1544765462205054998),(1277,1292563883072208918),(1278,16980418780),(1279,12654610566797003505678),(1280,26599578080272879938953242),(1281,3383639),(1282,3088727),(1283,2547999),(1284,1292563332980850710),(1285,7896026205551691227270),(1286,29319845722928921377816598),(1287,9150593972441799458873),(1288,255042247670697459528776204305),(1289,589318098502007870482451636358),(1290,8191196629828960985235),(1291,1139547611231617208),(1292,15973753047),(1293,869297544769192109),(1294,133606032556210),(1295,16309330098),(1296,12550815883),(1300,116560246309013),(1301,842260551895662682),(1302,122060220686486),(1303,132504104665263),(1304,1139547611231699122),(1305,1508759207389298720),(1306,3579064711052024610830),(1307,7342241041083160330254),(1309,1139547611231748312),(1311,1085494517078286505),(1312,123708011643033),(1313,123708011634841),(1314,26599578080260235488075790),(1315,1044962120432017583),(1316,130857387450534),(1317,1008892084880662555),(1318,16309330130),(1319,14508844000472858901004302),(1320,614091106047893552814687125672),(1321,102816619602090),(1322,16711983288),(1324,1085498366644265136),(1325,3481969),(1326,9150593984535890436142),(1327,11806208971939372072977),(1328,8191322730068637335705),(1329,1116998273120780461),(1330,1035927975893524519),(1332,102816753819802),(1335,106114684543121),(1336,13872496542762679066649),(1337,455616342022563348727372857480),(1340,13872496542762075086873),(1341,13208332681419566800943),(1342,72846562344933164576014480),(1343,96718529974000387191210001),(1344,1117027414004408500),(1345,279794095952431733781381193750),(1347,1071952929991499918),(1348,106115154444457),(1349,13577943169909817737264),(1350,42041805158762564794876512124622209180),(1351,11437765008663691845682),(1352,1134992874514653275),(1353,8264825944947636494359),(1354,1657454966879428688),(1355,71939646493174924548374592),(1356,1080959577744744497),(1357,1080943079768596527),(1358,222849156487340519047714390022),(1359,999917328870465671),(1360,8412710712439907877058),(1361,127008828539079),(1362,9039931536143424225474),(1363,8412728726839155589314),(1364,9187505493132019597506),(1365,1116998273120706712),(1366,13872496542762007986201),(1367,75264635363109006095352008),(1368,1121515066820534441),(1369,8486326530506415587462),(1370,8855306449626147848336),(1371,9150454355355659141272),(1372,134702725243050),(1373,8191228173170173534365),(1374,11806208974138932191257),(1375,1094477526070509718),(1376,106115154387104),(1377,1013431976714641568),(1378,1013397337668722827),(1379,12987016787981636993041),(1380,1099011914909311159),(1381,133603213631642),(1383,1013412731167121555),(1384,12986944727638752886809),(1385,136905573990569),(1386,19647110851799450076315670),(1387,6715398548333900587023),(1388,16107044971),(1389,8154384215269987958920),(1391,10551929440923711389721),(1392,1094498968359362743),(1393,16926990841650492131688462),(1395,1292595222710714416),(1396,8855450587357031080093),(1397,1085497268072095913),(1398,109413823348873),(1399,9187564047074940551344),(1401,29319698144468883111936022),(1402,10551947470165694996502),(1403,106115221397657),(1404,8412728726838417309849),(1406,62480206769723252257225476491819876377),(1407,1292586425275514912),(1408,34155733468797935313698830),(1409,76473524203658295884832949),(1410,10551803340134145040406),(1411,5756068777307792465944),(1412,8191070525190499868814),(1413,13577312604388260847663),(1414,1585329197751697440),(1416,3579064711052293357600),(1417,26599578080273431238426646),(1418,1396214294534086678),(1419,1292563883072307222),(1420,8191183131674529751187),(1421,1657386792527921249),(1423,1585333595798052896),(1424,869295894494970001),(1425,133603213631658),(1427,69521425955105635693035714),(1429,999917878962176135),(1430,67103352702715123545047175),(1431,999917328870719577),(1432,8486331036855090659496),(1433,1540287703315832914),(1434,10551929453568162258970),(1435,1067476821644869837),(1436,10588976081698453446681),(1437,869295345343209638),(1438,9187550532427432263849),(1439,1121529913046130869),(1440,1099011914909532372),(1441,139104933011692),(1442,1139547611231781084),(1443,9187577558973266985127),(1444,5030592245946530158944270576828599),(1445,9298276039463033012434),(1446,9335147005764091469994),(1447,436899746356125713),(1449,2951794321361710825489),(1450,11437373169657520209951),(1451,1013431976244936864),(1452,102816283877533),(1453,128106058088617),(1454,1585388571379564624),(1455,1076448282543308939),(1456,1288047087694594065),(1458,96718234826095207838384153),(1459,101167352135815),(1460,1121530462130938039),(1461,1013431975707648145),(1462,95669055742095),(1463,16175128798),(1464,1657386792527462417),(1465,41210997066852412905024768521708699798),(1467,4169297444074959347729),(1468,1094475876803010707),(1469,26599578134303431016529945),(1470,8966117537150907105427),(1471,12618009843415447429145),(1472,8781523980229606236330),(1473,36573216146123571549315086),(1474,13873091075089707499576),(1475,15201256648396795215928),(1476,999886538719502471),(1478,594269556353898501132059508880),(1479,12550619187),(1480,106115154485424),(1481,16979435613),(1482,972895731106177177),(1483,9335079443521531822237),(1484,626470506366937860168909824145),(1485,12323244746403310125070),(1486,1085494518957662409),(1488,132504104468625),(1489,9187550532427432255689),(1490,1085498367919333552),(1491,68916704736828746720600217),(1492,8892402627796627103889),(1493,1139544311555875029),(1494,1139544311555596466),(1495,8892402629996791070865),(1496,136129065361747252246513225269901724344326),(1497,8523395679932774531207),(1498,29319845686869884500394006),(1499,1950157048700657686),(1500,1139544311555645621),(1501,102816082534539),(1502,1099011914909589718),(1503,596756016009306079611418329248),(1504,123616354638624696635285538),(1505,1540287703315832854),(1506,97318457401499),(1507,842270998732849323),(1508,8929264565456209174663),(1509,1094477526137757862),(1510,8191327264457543041159),(1511,136902151168176),(1512,71939646596776408078729384),(1513,8929061901822569136274),(1514,1139542660073562272),(1515,8892357580805304238225),(1516,9187505488733838868674),(1517,8523395679932774801543),(1518,9187505488733100589209),(1519,1121502421899804825),(1520,4706091024657837519533771406647470),(1521,139104932823221),(1523,1089973926376145066),(1524,842273746773524627),(1526,102816619602074),(1527,71939646596776410830545111),(1529,131956832190638),(1530,76473708517959602951004314),(1531,133603213631515),(1532,10551785325185745502233),(1533,1121529911972421813),(1534,139104597450925),(1535,73450729886136926427529384),(1536,102816753819818),(1537,76473745663680668939780273),(1538,34156139337730741036646417),(1539,1697910392007360544),(1540,1008927826257715356),(1541,10551929453568162258958),(1542,106115221397649),(1543,136902151168160),(1545,8966117537701804040339),(1546,8966117537701803770003),(1547,1117015867454570701),(1548,106114684543133),(1549,1094477525197996179),(1550,9150404794861318774800),(1551,73148203409419531283742855),(1554,100067437764751),(1555,9335169527061635563692),(1557,10588976097642378879001),(1559,34155991763778151360233489),(1560,103367622207080622914215958),(1561,8965991420965225054342),(1562,1139547609419415733),(1563,626472923923402159352547131552),(1564,16926990841650492131713038),(1565,139104530170037),(1566,1121523315305357481),(1567,139104596926637),(1568,623997044361371742119478616244),(1570,116009685147786),(1573,9335115476167445512386),(1575,106695894908255478787735566),(1576,873792346357121158),(1580,8412728729037172129949),(1582,869287647553724561),(1583,819734303528853558),(1584,8781442908838572466311),(1585,8892402596457995296913),(1586,8892402596458196713614),(1587,8781695141208057569449),(1588,133603213615274),(1589,837768498281513075),(1590,106115020095641),(1591,106114483224721),(1592,133603213394067),(1593,990879889489027212),(1594,139102986313901),(1595,1040428282691272873),(1596,12550750355),(1597,10551947455322220896270),(1598,5829873742162616893457),(1599,91280688606964826207805454),(1601,1657454962584191024),(1602,532370741000900062143799582873),(1603,8191228169869826711706),(1604,9335169526511208620205),(1605,1950085030084952078),(1606,1950152650117210126),(1607,7158178969947227742342),(1608,8486502191235264069766),(1609,1896081971361939512),(1610,39549157744366023161490262293113553030),(1611,71939609680754869359984774),(1612,11806208973588706598929),(1613,968376734960574611),(1614,599232499111764944048062873743),(1615,1067476271821914268),(1616,1139544861177446556),(1617,15369437304),(1619,132504104665261),(1620,1049460773398061206),(1621,1657386792259166225),(1622,7195054434899507363926),(1623,9335151511561198641336),(1624,8486511180284925698087),(1625,716156463526002778),(1626,139102986543277),(1627,2068969203979630533421375311396870),(1628,9335174031210079281335),(1629,9187564047075276095689),(1630,86871082655759),(1631,16913006656),(1632,16913268832),(1633,1504258906229702670),(1634,1657386792259026961),(1635,16913399920),(1637,1008885488952279121),(1638,4169401058205691543566),(1639,279794095989311702333623812110),(1640,31133086873864435977625614),(1641,4665404864956612240083669139841038),(1642,16912924726),(1643,106115020071065),(1644,26296202859679909463449614),(1645,16912728094),(1647,864777994169081871),(1648,1089970077414260850),(1649,71939498851661743459262606),(1650,564559297937638673671957897362),(1651,8191142586633432539271),(1652,71939498793112749145948328),(1653,133606032556246),(1654,8781523980229606236333),(1655,1035914781552861214),(1656,133055739748507),(1657,810742502202261534),(1658,864790096045736000),(1659,824256600088977543),(1660,7084337941660231131200),(1661,1585329197751664672),(1662,36574286124867380446691360),(1663,7084391984856363483200),(1664,1116998273120755879),(1666,1071958427885191337),(1667,121510397894802),(1668,9003105604190109843602),(1670,1139544862183743626),(1671,8191178618729053544595),(1672,4503175306851764172512269949812870),(1674,102816082665626),(1675,8264857502583775559738),(1676,1013397337601654926),(1677,9003105614084372316335),(1678,9150287705671201398812),(1679,1116976276981891161),(1680,36574175471427282584936465),(1681,74961998034795331998515350),(1682,596759038582136557562832109744),(1683,1085494518353567920),(1684,1504261105521393678),(1685,788217355763310608),(1686,8191142586083341156487),(1687,1008885483583037465),(1688,7932924197847889485967),(1689,138548934877277),(1690,139102986281131),(1691,999901932352168075),(1692,16175194339),(1693,31133418919791602235080726),(1694,55616823422433217888854151),(1695,1139542659536691372),(1697,1121502421899878560),(1698,64986662710816038026526806),(1699,131957301805227),(1700,549710667370013839713662861458),(1701,8781442908838773792903),(1702,86867526115358),(1703,12323136660012253036558),(1704,1071953480082710663),(1705,1121528814205984944),(1707,1067475718978773158),(1708,1013431425616298014),(1710,16241639454),(1711,1294366),(1712,12483543070),(1713,133051511037982),(1714,225322920576877649162462814225),(1715,16175194158),(1716,86868599857182),(1719,138549069045790),(1722,102265185607710),(1723,1117024664621260968),(1724,70124486651089690659840030),(1725,4219238909606520932819894937985166),(1726,1121502422369714342),(1727,9150422813659485626426),(1728,9150404799260976144438),(1729,74959009283906837427200087),(1730,1121523865061171383),(1731,1117015867252736089),(1733,869295345208991904),(1734,134704335896755),(1735,67102135172563114608607318),(1737,106115221545133),(1738,1071953480082833547),(1739,941344690761965702),(1741,65289927187896921448718471),(1742,76472675432724834878128272),(1743,596756016009306069164849627289),(1744,8892199937224012447774),(1745,1071984816164249742),(1746,12322888965331752443921),(1747,15503966383),(1748,564568668182809485254904529056),(1749,1288055334098952214),(1750,1288055334098952218),(1751,130845172359183),(1752,106114214731921),(1753,9150454355355390812312),(1754,1134986279256858705),(1755,131951059804241),(1756,132507124932784),(1757,1135033558256771143),(1758,101167351849095),(1759,1094475325906346131),(1760,68915413320611904489668742),(1761,7084252339176946802713),(1762,74962256325246109491724454),(1763,7121168378860896133150),(1764,106115221414045),(1765,74051171000359422397972512),(1766,9039904513996642492566),(1767,711654513434615946),(1768,1049431082355728518),(1769,1067447680156934282),(1770,102816283811987),(1771,842273747780386990),(1772,569508035411287266775788642451),(1773,132504104657065),(1775,139104395952301),(1776,623996742166589643080634540199),(1777,623996742166607659678502912169),(1778,9335169527061702672557),(1779,130304678707373),(1780,73450729886136926427553966),(1781,124806650757288),(1782,8412557571359201657000),(1783,564559297457987292910505246854),(1784,106115221545129),(1785,13872496542763753201720),(1787,68915671624575679620022440),(1788,68915893003520062491336849),(1789,106114483314848),(1790,1094477526137757831),(1791,139104328556725),(1792,1139547061408858292),(1793,9335169527059689398427),(1794,68916963067816319242567830),(1795,626472622134705121918591525016),(1796,8560311685525890449543),(1797,8154186046991450128522),(1799,1932106369059192864),(1800,279800745413397015364444094489),(1802,828762948696760467),(1803,9335169527057609007277),(1804,9335169527061635563697),(1805,5829819707764255350814),(1806,968375087236792467),(1807,1040432681274720431),(1808,968375087236694151),(1809,1612345298024849446),(1810,1013416030842986649),(1811,1076490618572988554),(1812,616567892008974100318041473176),(1813,98967590600810),(1814,824254950418882710),(1815,102816082665619),(1816,1026919682631098536),(1817,623995229164649726271867469996),(1818,76473708517959602950963354),(1819,85765866643483),(1820,10552240204141474078734),(1821,102266662387880),(1823,98967590600819),(1824,1089996466230231208),(1825,1139547611231748280),(1828,1982650),(1829,16241590296),(1830,16242180192),(1832,255032272593907155633241767950),(1833,9150620988537844391975),(1834,34155733486820580227538966),(1835,11437373169657520111647),(1837,1103488573884522677),(1838,1771099121151472033814),(1839,15033172027),(1840,19647110815760756311769105),(1841,16711983320),(1842,12323460919185893883918),(1843,106114617442449),(1844,123708011569297),(1845,138555110088899),(1846,1094477526070567051),(1847,1099011913835569335),(1848,8191327264458147258515),(1849,1076485117055426698),(1850,3427974836415235819003942357270562),(1851,8744797145060078903469),(1852,8781442908838773768327),(1854,6457081089160232771719),(1855,8191228169869826711709),(1856,117661771554950),(1858,1094498968627724434),(1859,1035927981732978822),(1860,1071953480082833423),(1861,16175055023),(1863,117570471175457090184601610),(1865,97025631585535377879203872),(1866,1085498365570318473),(1869,5050916750347700484649892280025264),(1870,8117544790660069171340),(1871,68917073752787108832157841),(1872,139104933011676),(1874,123708011618457),(1875,29319845686869884500394001),(1876,596759038434531075377449156784),(1880,139104530170069),(1881,7896026205551489368087),(1882,1292559484488859662),(1885,139104060121269),(1886,139103590678684),(1887,76473745663674069454094493),(1888,1139544311555612853),(1889,10551947470166701637663),(1890,8892402627246401388689),(1891,72846377841457033391915177),(1892,616563056637872164009267445920),(1893,86444985328445285539766286),(1894,616566985941803192001534238888),(1896,16913465464),(1900,16241369178),(1905,1071984270166507591),(1906,10588822942266880737311),(1907,36574286124865179275755537),(1908,68915671624575129729958038),(1911,26296202859679909463449626),(1912,8781438401939000901767),(1913,1071952929924194439),(1914,252),(1916,1094477526070419595),(1919,5756032719373581115408),(1920,12987052816778924843040),(1921,102816216883354),(1922,869297544769151130),(1923,871584749912597875665628561425),(1925,995398333932773533),(1926,16912678936),(1927,8781492448434943303822),(1928,1360112928808026143),(1929,3691789782859409328379071029248014),(1931,6715326495140123959319),(1932,10551929449170115747865),(1935,1139547609419391129),(1938,9335174031210079502548),(1941,68915413320611903885770907),(1942,1982555),(1945,8892357563211104788625),(1948,9335115457474271305909),(1949,15033172059),(1951,16241918016),(1952,242),(1953,16980582636),(1954,12885647424),(1955,1572928),(1957,1835104),(1960,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574681,get4 s2574681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac0c082eb08f9 0x20e2215cdb7197a 0x190c27444c79c36 0x17e42348bd10822) (w 0x15843b384030e8e 0x1ac429d86630af2 0x28da264c6bb0d6a 0x192435984e90a76)) (q (w 0x23ac1308dc50c8a 0x1aec26487f9133a 0x131a264c56b13e2 0x1b544ca82c30342) (w 0x24ec264842a8a17 0xe841cd814b0282 0x10a46db83d9074a 0x80410581f5197a))) (q (q (w 0x3d043d083830386 0xe0e00189a30d4e 0xe121ecc1311d09 0x13540a943858ad2) (w 0x31ec1e8442989be 0x212434c88708857 0x169424986128993 0xe12205c4070816)) (q (w 0xe0c77a43859bd6 0x14c635188ae8707 0x242a1c1c3831e95 0x4c497453386f2) (w 0x2c0c3594573847e 0x8e418d45b58cca 0x43435a45ed846a 0x17d61058550821b)))) (q (q (q (w 0x1eaa205c6bb0815 0xdba20cc41918fa 0x7d41f2460184e6 0xca440f46138722) (w 0xf8c4f8830b076e 0x18ae1c883e2876f 0xc446f68dd70ae5 0xedc205862b0616)) (q (w 0xc1c183910bea 0x4642b5440b9346 0x17d61c883e503ea 0x68429d8b0d1071) (w 0x1b4c4ea815b0d6a 0x37b43878f050566 0xdbc12082730586 0x7d465e85f506da))) (q (q (w 0xf9417081c30416 0xe443d083e313e2 0x102c4d180030706 0x37dc45c440b9dea) (w 0x22bc315830b0622 0x248448e80030d46 0x18ae1f180028beb 0x31741848c6d1171)) (q (w 0x71c29946a98416 0x20bc31586a90f82 0x248c57b8613101a 0xe4420589210bea) (w 0x1ed2001c0030706 0x10ac40042a5854a 0x2a2c4cd43839c72 0x296c3b385790a76))))) (q (q (q (q (w 0x22ba205c6ef12b6 0x7d41f3442b8d32 0x17d60e3880c8a67 0x1ca2309c6991001) (w 0x3d412088431cba 0xdb41b58b671442 0xf361e689128c57 0x8e4354c6650931)) (q (w 0xf04510817c8d57 0x1b8e0a1836e8d87 0x1f7a37dc5270d65 0x2412383c1d703a2) (w 0x1f52384c9f11bbe 0x1f5239dc1d703d2 0x1cf63f287dd1d86 0x1cfe3f286a50fb9))) (q (q (w 0x1d0e32e85271d41 0x1d1635d8bef1679 0x14d607e84f50a69 0xc241878389126d) (w 0x1e2e10283e707ca 0xf660098deb07b1 0x4c007800910ad 0x1e9c18487e8900b)) (q (w 0xdb2421c1d503a2 0x37e41e08a211b9e 0x21961f183e50426 0x219e0e881cb0fa5) (w 0x219c3ea81dd0fed 0xf8c18a821290cf 0x27c42b9486b87ca 0x35e49880d690df)))) (q (q (q (w 0x223678c847715fd 0x253a351c6a3116d 0x1a7e44688b70d3e 0x37e41b68dd50c55) (w 0x24fa315c3e305c2 0x2544468a45082a 0x22662b6856a9123 0x228604a8b010301)) (q (w 0xd5e4b083570425 0x25423b83d31a3d 0x2284454cd1d12d6 0x38d419d815b06ae) (w 0x15b475e82b90006 0xdd21abc38f0712 0x1dc44ca83d1089a 0x60423b8ccd0af6))) (q (q (w 0x15ec23b899a86eb 0xf464ad87670aee 0x22ca450c0950706 0x1d9c2bb853b1bbe) (w 0x228404a838312b6 0x1fb2450c56d1d7a 0x1a84459c94b0a06 0xd5c45088b99a3e)) (q (w 0xe242b682b90006 0x1a8442b4357871e 0x266c2bb48a18f02 0x256c205876708ee) (w 0xb8445480950706 0xc43583e310ca 0xd5c2b68ebd0572 0x1ac42848c9e86af)))))) (q (q (q (q (q (w 0x15cc3348b690d66 0xf8c1098309061e 0xd5c1c98ebd07ca 0x15b415c80031132) (w 0xae400188671abe 0x36dc4c043578ada 0x27ac1028db68707 0x1fe46f687090817)) (q (w 0x15dc2bd853b0d6a 0x2540d0895b0ece 0x142671a815b13e2 0x1fe41b2879309d1) (w 0x14ec20886b50d66 0x27c423b8b0d08d2 0x377c0c389608e13 0x1d9c384896b016a))) (q (q (w 0x684377895b13b6 0x56c28484ef012a 0xae400189f11c6a 0xe3c1c983890ada) (w 0x15ec29d840a8a13 0x814637440b8aee 0x1ed476187be8e13 0x176c10d8cb69153)) (q (w 0x189617586250586 0x23de45b8ec31229 0x22ea312c97f0c49 0x23dc312891902d6) (w 0x3e403183ed1152 0x68c0d0846701ee 0x26543a38a5b0e7a 0x1dc43b3876b0daa)))) (q (q (q (w 0xc384840b1b6e 0xfb604a856d0572 0x3b0c205c90f1009 0x11dc2bd8771132a) (w 0xfb61f6884901ae 0x1c24305830b14f9 0x38ec312c6bb124a 0x22ea1f6c56d07da)) (q (w 0x1cf476188058a06 0x1134459473d9a3e 0x1c243128db708ce 0x140c49b48498ada) (w 0x1bbc4ed88490fd2 0xfb468f80950e7a 0xe4c1c788990a12 0xc1aa83730712))) (q (q (w 0xfb61ab856d0572 0x3c14284c1870d69 0xf944f885730566 0x3b2c161473d87c6) (w 0x432424c6d5132a 0x1894086c2b31b6e 0x140c3d348998ada 0x15dc2bc84790f9e)) (q (w 0x19941db8e489153 0x21bc454853b0d66 0xae4001831b0936 0x8143b888990ada) (w 0x25aa1dbc3e307ca 0x14ec34886b51906 0x36dc2bd857909de 0x1e341db831104fe))))) (q (q (q (q (w 0xb8465e88490ee2 0xfb41f283e3040a 0xd5c2b682b90006 0xe241c78842876f) (w 0xedc0e183e507ce 0xede2b682b90006 0x32f441c8d4d1999 0x1c243128503105a)) (q (w 0xe4c1c78cf3107a 0xc3ea83570712 0xfb61db856d0572 0x22643b886d5134d) (w 0x81441985730e7a 0x1cf61f182e107ca 0x20d428185d3185d 0x138c34885cd107a))) (q (q (w 0x21be1b786bb09b6 0x1cf4139827f0ad6 0xc3ea8da11072 0x1eac1f182e10ada) (w 0x8aa39ec3e5040a 0x9bc22b80750dba 0x2b42338065054e 0x1d1c16182c1015e)) (q (w 0x1dc43b386d50dc2 0x126c41e85030af6 0x11e439e833f0bda 0x8141708cbd0f56) (w 0x5fc1f683e507c6 0xae400187d506ae 0xedc418881d0ada 0xe3c1848cf280cb)))) (q (q (q (w 0xf941f387ab0712 0x1f5403281c303ce 0x15b415c8003076e 0x119c36d88c480cb) (w 0x3cfa03ac7670e8e 0x1d42bc853b1d42 0x1c1c67a83b304ee 0x2b62b682b90006)) (q (w 0x234c07a8abf114d 0x265434e81a3134a 0x11dc54b426f8ee2 0x2312153c6bb08da) (w 0x140c153857b04de 0x9ec13a828311aa 0xc38387df072e 0x229a137c56d0572))) (q (q (w 0x3bc4ca8357934a 0x140c2bb88c50ee2 0xe3435988d50a76 0x1f7c13780ad06a2) (w 0x194413870719be 0x2b62b682b90006 0x1acc46a865d1e7d 0x15e42bd853b0a06)) (q (w 0x337c3ef827700ea 0xc03288270e0e 0x231203ac56d0572 0x6840ad8bed06ae) (w 0x199472d8e4881df 0x23042bb853b0d66 0x140c61a88d484df 0x256c3b3826f09de))))))) (q (q (q (q (q (q (w 0x1c1c66f87df01de 0xae40018065104e 0x229a077c0ad0ada 0x9044d282c5132e) (w 0x3d40ad836f118a 0x1b544ca81a30342 0x12a4350849e84df 0x1742f788cf081e)) (q (w 0x23443db8313054e 0x11bc23b847908e6 0x232c353857b0aee 0x1c1c46088c9117e) (w 0xd5e2b68003104e 0x140c46a8a171e7d 0x9bc3b8835709de 0x2b403a80ef19ea))) (q (q (w 0x1c1c66f87df02fe 0xae40018065104e 0xf4c46240758ada 0xc3838277015b) (w 0x1e2137c56d0572 0x1edc18982a7050a 0x11b423b847911a2 0x3bc67a80ad0d76)) (q (w 0x1d4401821504de 0x1944138cdf0e0e 0x1962b682b90006 0x1ac43358b231345) (w 0xb8416082890566 0x38aa03ac7710daa 0x1d403cc40b0d42 0x36dc6e586b080eb)))) (q (q (q (w 0x1c2431282b30f9e 0x1d404580790ada 0xf9c1b983931b0e 0xae400181f11b92) (w 0xf9a03cc5690ada 0x6ac0b380ad9c32 0x15a44d18e350366 0x379454686b481df)) (q (w 0x1aec3058bfd0616 0x1e41c980ef02cf 0xc2453740ef8ada 0x6b41708c7e842b) (w 0x1b5407783e507c6 0xe1472040ef8ee2 0x854045847c84df 0x1e475e826f01de))) (q (q (w 0x22641f340798ada 0x15ea077c21503e2 0x361c0b3826f9b6e 0x4345e741678ada) (w 0x3bc0b383930e3a 0x3cb2077c569042a 0x15dc29d89fd070a 0x1fa4205885309ea)) (q (w 0xae4001807901de 0x392203cc5690ada 0xf940d6836d0652 0x15a403c83890b6a) (w 0x27c46f6802280f3 0xf8c0d6860081df 0x2c82086c38f07ca 0x43403c416783f2))))) (q (q (q (q (w 0x1d404582a480f3 0x27aa03ac3890726 0x6b618d8db716ba 0x79c13bc7c511f9) (w 0x1d40d686250fd2 0xc1c98d870712 0x70c1f3856d0572 0x1d41848e3a80eb)) (q (w 0x70c1f383890ad2 0x5cc71a407580f2 0x1d61c9838900ea 0x27bc3e981e70f51) (w 0x1fa40ee801a835b 0x1d475e81ad042a 0x15b415c80030712 0x1e40e183e500f2))) (q (q (w 0x37240b381ac80eb 0xc03c8075071e 0x1947a3856d0572 0x15a45bc87cc80cb) (w 0x33cc38487aa80eb 0x14fc384887080f3 0x15ec2bb8479030a 0x1fd4281895682cf)) (q (w 0x1e2c28187e8830b 0x6b61c983890e12 0x1efa0eec8050fb9 0x20fa153c40b0e12) (w 0x1f721abc7f51e32 0xd5c34c88251e32 0x36d21abc771132a 0xe162bd85770a7e)))) (q (q (q (w 0xc2c766834d0ae5 0xede5b48d8514aa 0x197c4a988491031 0xedc6db85790a7e) (w 0xb8465e838509de 0x115e424882c87db 0x245224fc4790f7d 0x15e42b784ef076e)) (q (w 0x115c24f878d0af6 0x212222bccbd05c2 0xedc68f456f812a 0xede24f857b09de) (w 0xedc13784571a3d 0x9be2b682b90006 0x15ec31584771261 0x18aa1dbc3e3062a))) (q (q (w 0xedc2778d1f1cc6 0x15b415c800304de 0x612137c3e300e6 0xfb40c2c8a90a7e) (w 0x15b415c8003070a 0x21945868930876f 0xedc10283151522 0x15b415c800304de)) (q (w 0x9be1f183e500e6 0x35a1dbc49f0af5 0x2ac15340d7862a 0x35e18480d6854f) (w 0x15dc1db82a71a65 0x15b415c80031a3e 0xede13783930712 0x2a420c2c1850709)))))) (q (q (q (q (q (w 0x1ee20b3c57702ce 0xad44758c791ba2 0x18d419d899d055e 0x35c2368ba91b72) (w 0x2a44586857912d6 0xedc0c28167035a 0x15b415c80030d76 0x9bc1c9838900e6)) (q (w 0x18ac2b7883281af 0x59e1f182e10572 0x36820d6cc8d14a5 0x89a137c2e11092) (w 0x5dc41482411c42 0x3c1442482c30662 0x6b4137831b1436 0x59c65e82130ad6))) (q (q (w 0xf9436a82b90006 0x59e2b683e305c2 0x6b60ad81a11059 0xf041998ed91235) (w 0x1dc44ca81ad04df 0x3ba21c2c07301ae 0x26cc07a869d1266 0xede6798deb0346)) (q (w 0xfb61e083331e59 0xfb40ad81a11add 0x35c3b88995070a 0xeda1c2ccbd00e6) (w 0x1c2403c82a7012a 0x59c1c98389132a 0x2ac03980d70ee2 0x36b466d4079870a)))) (q (q (q (w 0x1dc44ca826f02b6 0x205a0b3c07301ae 0x31ec0ad83c10666 0x59c6b780950342) (w 0x35c3b8899500f2 0x6b44cb407980e6 0x1dc436a89950582 0xae40018d1f0af6)) (q (w 0x21bc41c40d78ada 0x1dc442487d50f56 0x36dc06b81850ad6 0x15b415c8003197a) (w 0x9cc13f8bcb1882 0xf8c170830f0622 0x1cc03c8235071e 0x79c18487aa80f3))) (q (q (w 0xe3c42187d519e6 0x70c1f283e70712 0x15b415c800300f2 0x15e423b896a80f3) (w 0x1f5206bc56d0aee 0x1e9a0b3c1d503ce 0x6160b387ab03a2 0x1ca0d6c38f13b9)) (q (w 0x1d603c895500ea 0x9be205869710e1 0x258419981ab0781 0x1d41c4826f00e6) (w 0x1efa03ac07912aa 0xbac161426f8116 0xa9e48a87bf04de 0x6ac0fc8f050635))))) (q (q (q (q (w 0xe4c03983e5179e 0x1d603a80790572 0xccc1e081b301d1 0xae403a895500e6) (w 0x1d603c810d00f2 0x92a03cc1730785 0x1d465f40e984d6 0x3d472a406580ca)) (q (w 0xdb412f812a80eb 0x36da086cb3106d6 0x24221c2c3090616 0x24d430982050aa2) (w 0x15ec2a7847908ee 0x24d41c280ce876f 0xe2423c86130992 0x33e2a7857b076e))) (q (q (w 0x33c1abc13506ad 0xe246378cf2819f 0x59c0e887ab07ca 0x33e09a80cf0386) (w 0x33e06783570aed 0x33e06781d11ae9 0x29144a98b6f1b75 0x59e0e88095111a)) (q (w 0x2452067c0cf107e 0x36dc4c34357911a 0x4c451843b7997a 0x744446894e87db) (w 0x2cfc009445789ea 0x2ffc50d810d0b82 0xe4c52a83331796 0x36c565410d8d7a)))) (q (q (q (w 0xccc6fe836d0256 0xf5c03280ce893f 0x1d0c34f40cf89ea 0x4d42b680cf0e3a) (w 0xe4c27a84cb03a2 0x223435189468993 0x19427a81d116de 0x329c71d453f87ae)) (q (w 0x14fc598832b1122 0x153e27a81d10572 0x1ad4556853b180d 0x38ec5fe860b0caa) (w 0x22422a8c4f507d6 0x14fc2a884f503a2 0x7442a783730712 0x3792067c0cf0992))) (q (q (w 0x33c72444c98472 0x2ffc69c89b2819f 0x331a29fcb6f0d7a 0x14fc27a81d1111a) (w 0x153e15c83d700ca 0x153a2a8c02f157d 0x4d426580cf021a 0x43615c83d700ca)) (q (w 0x334222bc69308ad 0x2dbc3498941012a 0xf5c032816708ae 0x43608684f503a2) (w 0x15dc739853b1a69 0x256c24b876715c2 0x56c0388adf16f6 0xccc35e8b230782)))))))) (q (q (q (q (q (q (q (w 0x38c20b3c4f503a2 0x13246f683bf1bae 0xd5a22bc9f10936 0x115c27a81d10a6a) (w 0xae4067810d02ce 0xeda067c3d700ca 0xe3c1f1830f0622 0x74427a80fd019e)) (q (w 0x4362e08652819f 0x171427641679afa 0x4341b5435786de 0x12dc2dd8d84821b) (w 0x153e1c9836d1afa 0x38ca2b7cca90b95 0x65a2b9c3890262 0x1104275407b80f6))) (q (q (w 0x2cea2dac05515da 0x38ca300c2351bc2 0x153c0b346138712 0x1af419983931662) (w 0x240c6c38cfa82cf 0x8a44ad81270ece 0xf040ad80db033e 0x14fc3388deb1cda)) (q (w 0x375c2b680f502ce 0x17042cd41678666 0x2afc1c989b30a7f 0x59c2a7c33306da) (w 0x49c11441678d7a 0x12dc5704625823e 0x378c1b6859b1b0a 0xe3c59d825504f2)))) (q (q (q (w 0x1cc1998dd702ce 0x4d41eb80650572 0x33320b3c0cf03a2 0x3b0c48c462b812a) (w 0x11dc2bd8771132a 0x97c6c7465f83a2 0x197c4a8466b97a6 0x11dc4c3465f9176)) (q (w 0x1a664818693812a 0x2f3a194c3291bad 0x37e41f1469f9bf2 0xdac50d8dc08d47) (w 0x1a242e546a38d46 0xa646c7841f1766 0xf041e1833106c6 0x295434f8d7c8d13))) (q (q (w 0x59c4aa469f8726 0x18e44da8c4a82cf 0x2aca36dc60b0616 0x1b6c36ec1310012) (w 0x348c5168d391d82 0x1b6e35e86150936 0x1ad4370c18711d5 0x89414e89610c16)) (q (w 0xf041fa884f00e2 0x268c1998ae1077e 0xae435e86151a72 0x37ba39ec3d700ca) (w 0x1e2e007823f0012 0x1ee60b3873d1c91 0x1ee422bcddb08ad 0x1cf60b382b90e7a))))) (q (q (q (q (w 0x16dc1b784b70c95 0x19747218a170b76 0xf461e88daa896f 0x1ee607a83b7181a) (w 0x240447c844d0c55 0x100c65747cd9206 0xd5c5d58d8d0a56 0x17142e087cd09d6)) (q (w 0x12dc3dc836d06de 0xf5c03286bd0ada 0x37ac38483d08b8b 0x17445f043d1876e) (w 0x195426b84e10d02 0xae41e886b30ca6 0x14ec376897106e6 0x36ac4ad87670aee))) (q (q (w 0x3d41b2869901ea 0xe3c1c483d700ca 0x3a416043d18b8a 0x1b2436a8705058a) (w 0x18ac2bd84510ee2 0x3e4147809508ee 0x1a64455890101ee 0x74442888d91206)) (q (w 0x16fc5d5852a81d3 0x3de27384ed0866 0x1ec3b8815b0a15 0x36dc1098cbd0af6) (w 0x2141ba407b8ada 0xad403d8709017e 0x1ee4f586b507c2 0x1d1c1538d290799)))) (q (q (q (w 0x36dc65e86d5132a 0x15dc38487710ece 0x3c03d853b0ac2 0x14ac4bb85a90806) (w 0x88c4dc85b50c9a 0xdc4120825f0b82 0x12840788a2d071e 0xe4c07b84a30712)) (q (w 0x15b41eb80650d7a 0x103c20d856e80f7 0x8ec35986b108ba 0xd8c3248d8d0932) (w 0x28b407b84a100f6 0xe4c32f83d101d2 0x15b41aa85ab0b8a 0x1cf406781d1026a))) (q (q (w 0x59c1eb80650d7a 0x3a661f849880f7 0x1cf407cc2b90c35 0x1ec1eb80650d7a) (w 0x13b4219852a80f7 0x19745a3437589ce 0x1af425b83ea87a3 0xfaa228c3d700ca)) (q (w 0xfae28184510726 0xf5c03280f90d79 0x59c03d83eb08a3 0x338203dce490e7a) (w 0x373433643eb98d6 0x14ec37444d79502 0x19435e8e270d6a 0xf04038815b07ae)))))) (q (q (q (q (q (w 0x1dca285cb230666 0x140c6c38c1317b6 0x389c2858b4309de 0x4d42b682b90c36) (w 0xf5c03286bd03a2 0x2c8c19983c100e2 0xf9c37082248a17 0x1cf4285456f8d6a)) (q (w 0x1a8a285c16700f6 0x49c08f83b7061e 0xede15c832901ea 0xdb41ab8331094d) (w 0x3a433387cd076e 0x1af44f88393179e 0x1aca1abc3d700ca 0x23c41dbc4d71c0a))) (q (q (w 0xefc1e183651c06 0x38041f1860f055e 0x27c41ab8e19184e 0xae41eb80650652) (w 0x129e28483c286af 0x37b410982ab0566 0x36142dd8d7d0d3e 0x27c45e78c0f187a)) (q (w 0xd9470184e68a13 0xf8c15783bf0786 0x38646138e011b0e 0xca41ab84ef0a12) (w 0x1942b682b90d7a 0x37b21abc45107ae 0xf8c1b6836f04e6 0xe3c36e450993e2)))) (q (q (q (w 0x74409a83568b6b 0x59c03d873d019e 0x33e6b0807b8a16 0x31420b3c4771071) (w 0xf041df836d01b6 0xd5e41483331bfa 0x3572285c07b19b5 0x1ec067835786ae)) (q (w 0xf9c0e189808b77 0x2c8c68682ab0caa 0x11dc35e883d1cda 0x20dc6b18b6f1072) (w 0xabc071856e8b8b 0x2c8c57083c10556 0x358c2b7c3331cda 0x140c41b85c50b36))) (q (q (w 0xe4c1c7883d19e6 0x142c2dd83730712 0x19403d8829019e 0xacc18d407b87ae) (w 0x20040b188ac819f 0x16ee65e82c08a17 0x300c1e886e317bd 0x2d022e2c391142e)) (q (w 0x17142db851d0a2e 0xe447218a170cba 0x16de2798a328a3b 0x17165828af51015) (w 0xe4438e851d0d79 0x18ae03d8f0c8a3b 0xca4086800f1889 0xdb465186bd1436))))) (q (q (q (q (w 0x4365e582550666 0x268c315839112aa 0x197e15c83d700ca 0xfa40a18d850c01) (w 0x2ffc6f4836d04f2 0x197c15c83331796 0x25544d1862b0722 0xca42e086708cbf)) (q (w 0x19b61998bcb0d7a 0x19cc315839112aa 0x1944d182b90cbe 0x39b46f5468187ae) (w 0x18046eb82230ce2 0x1a661998bcb1cd6 0xae4199860117fd 0xe44340865f0ce6))) (q (q (w 0x18ae4aa89a30c56 0x6a32fc9bb0581 0x1f0c3b3401b9022 0x2eb450d8e308d03) (w 0x2f2c5918de90b82 0xf8c4f886bd0666 0x33c15584a68d3f 0xf8c34f84570636)) (q (w 0x392a22bc3e50426 0x115c1398bcb00f6 0xf5c032856d0572 0x115e4d1862b07c6) (w 0x1ad41e1853b1309 0x33c6db8cbd0556 0x19415c8b6f0636 0xf940e183e307ae)))) (q (q (q (w 0x216a253c9a30c56 0x37b41df83c11bb2 0x129c5f989f1194e 0x2bdc1eb80650572) (w 0x129e4d1862b08ae 0x14240a18d851c31 0x9fc119823507ca 0xc4422b82731796)) (q (w 0x18ac4d183e3094e 0x56c04a865e88af 0x37e41df83c10512 0xf9417081c308ae) (w 0x18ac4d189f107c6 0x129e175865e88af 0xf0414487ef02b6 0xccc591856f1a72))) (q (q (w 0x1a7e04387e10d7a 0x1a7c34dc69b0fe1 0x1fb41eb806503aa 0x268c1c783890fd2) (w 0x1ec22b83910c56 0x14ec03a8abe8d3f 0x166c3f786b50b82 0x2c8c2b78d39055e)) (q (w 0x219c34d87e10d7a 0x1fb434f87a70e12 0xe241c8838f0fd2 0xf5c032862b08ae) (w 0xd5a03ac9a300f6 0x268c03d87d50722 0x19242e5407580ea 0x29e03680a680f7))))))) (q (q (q (q (q (q (w 0x99600382651a1d 0xe4c735822f0ae5 0x6fa1abc595071e 0x115e0928265193a) (w 0x181a2b9c2b51ba5 0xd5478b45958572 0x18ae0bb88c28c0f 0x351234dc0111959)) (q (w 0x159c4e7469f8996 0x1b2630b8c628d47 0x1d1236ec6151d89 0x7bc0b846e18bce) (w 0x1b8e06e8dd482e3 0x2902374c3fd1b3d 0x8e45fa47058742 0x1cf66dc8a508e3b))) (q (q (w 0x35ea3a2c5530d65 0x101474d47738862 0x1f0e46e8a9c8f73 0x14123e6c5a70ff1) (w 0x74c730450591ba 0xde60e383788fd3 0x115a306c23b0c19 0x15a44e844578ad2)) (q (w 0x5434d47f183ea 0x1ba620386e88d37 0x1ee23a2c6630e89 0xe2416347b987fa) (w 0x1fd66dc8ea8858f 0x119a1e9c1cb07a5 0x69c2a747f988f2 0x201619986bd0782)))) (q (q (q (w 0x19403a807312aa 0x46c112481787ae 0x37f434c411b8242 0x37a41f4469996f2) (w 0x255434c8673021a 0x1d41eb80650572 0x2c8a086c81700e6 0x255419986131bf6)) (q (w 0x4360398817021a 0x4940d48c1f0d3d 0x2db4344861a8d33 0x49426583c30d7a) (w 0x15043d44689935e 0xabc718469f8f7e 0x20662f68e18902f 0x3a1240ec5ed1721))) (q (q (w 0x69c0bc83710a7e 0x268c41fc3330782 0x1d41eb80650d7a 0x104422248439e82) (w 0x2146155829c9093 0x268c59183e71a6e 0x19403a8f411086 0x362a421c2b907ae)) (q (w 0xe241f24853861e 0x1a246788e048713 0x166435983e308ba 0x49426b88191c02) (w 0x186a26bc9f1103a 0x1c40bc887904be 0xccc55f8b230782 0x7e409286bd09ae))))) (q (q (q (q (w 0x340708d1089af 0x210c26b8e488d13 0xf5c0328075021a 0x1a9468f48198572) (w 0x90435282a690b7 0x1b54650879306e2 0x36dc2ba857b0ee2 0x49422880f70942)) (q (w 0x7d40fc81f10386 0xae42b6807509ae 0xf5c03288190d7a 0x772153c10d1086) (w 0xae426b82a710b6 0x210c08683d700ca 0x14220eec07503ea 0x1322153c9f10b6a))) (q (q (w 0x2dbc15382330db6 0x268c153c9f10652 0x210c03a812503ba 0xae41eb8065021a) (w 0xcc434c8f0483bb 0x4941b7836d0a12 0xcf4003868888a3 0xdb4265869b08a2)) (q (w 0x126c40e81250726 0x12dc1e8433d83f2 0x126c1b7833d0d7a 0x19415c81dd0726) (w 0x210c092810d07ae 0x34c45c641dd80ea 0x326c1f283e70566 0x2c6219ec3891c02)))) (q (q (q (w 0x6fc22b8c9d071e 0x103400943d1824a 0x854429839106ea 0x19ac0538b1901c6) (w 0x132c19e83d11792 0x6ec0df806d0712 0x36f443c40a7824a 0x6ec0df806d1632)) (q (w 0x33c1f3433d824a 0xc41b886470d62 0x1b469888791162 0xe3c09281bb037e) (w 0x3dc13241bf867a 0x29c35e81bf0946 0xcf41c8838f024a 0xe3c5b78456814f))) (q (q (w 0x27c436d41bf867a 0x49405382a7037e 0xcf41c9833d071e 0x1d4086884303ba) (w 0xf5c15c856d00ca 0x1d62e8863880cb 0x29e03281fd1c99 0x29c35e883f095d)) (q (w 0x3574053c06503fa 0x1e7c65e8c8a821b 0xdcc69c8aad098e 0xa7432a8a1b0ade) (w 0xf0414480711a1a 0x20a415c83331646 0x84441e882b1ac2 0x194417820f0faa)))))) (q (q (q (q (q (w 0x3bd4053810d0d7a 0xabc1a38a88821b 0x27c41e183c1102e 0x25452241259c02) (w 0x19ec4be8ade837f 0xdcc1c88d870fce 0x56c14e86551436 0x2c8c1e080711a1a)) (q (w 0x14c447d89270666 0x4340e182b91242 0x19477a8f410d7a 0x15bc29f8370821b) (w 0xa740be801501b6 0xccc59183c100e2 0x1af415c89a301b7 0x99620a894283bb))) (q (q (w 0x3d04086820903b9 0x3932053cef5014e 0x201424f410d80ca 0xdb450d86f10286) (w 0x10ac1c983331796 0x194053810d1252 0x50c28e87428287 0x4360538393021a)) (q (w 0xf0a0a1c1fd1ab9 0xcc4144812b11d6 0x1c346be836f0582 0x68c52786ef0482) (w 0xf8c1708e4b01fa 0x70c65e88f10726 0x7f452182110412 0x3924053810d0286)))) (q (q (q (w 0x50e1c9849e8257 0x268a0eec3f50c95 0x29c521812b0286 0x14a2053c10d03fa) (w 0x22aa086c58f16ae 0x5dc113412b9afe 0x50e1e183bf18f2 0xae62aa8e9d0b15)) (q (w 0x1f5219ec1cd0f51 0x2be42c74347960e 0xd1c0e2833c86df 0x162c28d8bbe867b) (w 0x25541c480ac8727 0x38fc67040ad814e 0x2b41c481ad12c2 0x2b60538c0f014e))) (q (q (w 0x184a1e8c0a71581 0x10361998b230556 0x1ca215c47b1985 0x29c1f383e5081a) (w 0xfbc46c440d815a 0x240427c87ec87df 0x115e1bc88ac88a3 0x2c8c1f382ab01dd)) (q (w 0xf444d1849f8712 0x29e20680ad014e 0x3712056c16313fd 0x1faa1e8c25b0c32) (w 0x1e52206c8ff09f2 0x14a25bc6770ea2 0x17d441745099d2a 0x1e8220cc4190f82))))) (q (q (q (q (w 0x365c0ac451b814e 0xb1c5e5451d8b1e 0x1e843c489b30ce2 0x29c03986bd0666) (w 0x71440642c792aa 0x166c19486708a63 0x2d2229fc9550666 0x19c2200c3f30802)) (q (w 0xccc5e582d314a6 0x166c4aa89b30d7a 0xd5a29fc0730a7e 0x47c3388deb1cda) (w 0x1804194866d024e 0x1af419986190a9e 0xb1c29f895500e6 0xd5e043865e858f))) (q (q (w 0xeda29fc701081d 0x205c1df83651c06 0x386411983e30c1e 0xca40928c271c02) (w 0xca4077412593e2 0x20fa1dbcddb0992 0x8942b78121054e 0x1c414e83f5109e)) (q (w 0x127c2cd83c10ca6 0xedc35e83331646 0xa9e1638bf31bb6 0x3ba1dbc20902f9) (w 0x2eb416982951676 0x1af41998b230b36 0x3be16382a71e82 0x1eaa153c065095d)))) (q (q (q (w 0xcf41a387f703b2 0x3be07789a283b3 0xfa2056c0ad1861 0x112c58842d385fa) (w 0x172c36687410822 0x176c2ec86590cae 0x187c4c083630ba2 0x221c1b983bf08ee)) (q (w 0x22144418a5d10fe 0x2224440884110ee 0x180c1f182a1055e 0x380470c8c27014e) (w 0xb1c1948599024a 0x190c27642a181de 0x23842b785bf0c4a 0x146c26b87a100ca))) (q (q (w 0xf04038829d1a1a 0x1af415083331646 0xa860e182c701de 0xa84153c2a70f41) (w 0x38641c7849e8543 0xca61c483e707ca 0xa8616382a1054e 0x21f407e80890159)) (q (w 0x1ff43ec88210f62 0x29c43d8889110e 0xb1c35e80db024a 0x83c10481fd0386) (w 0x1ed2053c2a10422 0x22d4412880108ae 0x35a43a540ad916e 0x32f441c8dc7098e))))))))) (q (q (q (q (q (q (q (q (w 0x1efa06dc1fd0422 0x1a8448a8e37094e 0x8240e1828f01b6 0x36e0fe8211197a) (w 0x176c12586fd0efd 0x188c16180250b3e 0x2d4c1458449198a 0x35945bb8a5b0e1a)) (q (w 0x5ac37782eb08f6 0x252c41b87ed0f92 0x36c48983cd128e 0x29c3d08cbd015a) (w 0x7f4104820f0422 0x16ac35383550386 0x9615082c701de 0xb1c01283291345))) (q (q (w 0xf9c31786b4804b 0x92053c55b0b1a 0x3bc5b780ef1b4e 0x2b61988e1c804b) (w 0x100206dc2951c61 0x3652077c3fd07ea 0xcd470e40fd849a 0x193c25f8374824b)) (q (w 0x128c6098335023e 0x1c1c39d882682d7 0x79e0f387b68497 0xa2e67c81eb1a55) (w 0xa3e45381e90fb9 0x2852150ce0f0e61 0x4646c742a783e6 0xcc604f8b08858f)))) (q (q (q (w 0x72c401817505dd 0x1d92177ccff104e 0x1f7a19ec17902e6 0xaf441341e783ce) (w 0xd1e1998f40857b 0x12843274363878e 0xb1e16387d686eb 0x8b411881350765)) (q (w 0x132c07782c7128a 0x78c0eb87f681df 0x75c39442bd857a 0xaf41778175058f) (w 0xb1e163884c8713 0x103a1e6c21702a1 0xc0407e43e990da 0xc0412682d881fb))) (q (q (w 0x89c1e044018c2e 0x1286236863888af 0x10ce219843702a9 0x13e2f7804f0889) (w 0x1a2253c0ef13a5 0x38c32940698432 0x12f459344bf81c2 0x7ac0f487a689af)) (q (w 0x5ec0f1833c89db 0x5dc1c442ef85de 0x7843db433d857a 0x29a083c1071006) (w 0x9ec06d40a78412 0xdd206dc2dd05be 0x128c32941e18cc6 0x139219ac33506eb))))) (q (q (q (q (w 0x18c21c4c3f507e6 0x2df228dc5a50b4e 0x153e2cc82290c4a 0x3aca2aac2f30da1) (w 0xc2c718456f8c0e 0x50450b85628aeb 0x44c19845638406 0x47608e8c148227)) (q (w 0x2dc22ccc2b10105 0xc7c326459f85e6 0x194218fc68f15a6 0x103a2dac4b90986) (w 0x2b122ecc93111da 0xd3c07945db82f6 0x222a2fac15102ae 0xe043f646018dae))) (q (q (w 0x2334728888a8c0f 0x1ea2309c82719be 0x20ba30fc1d30392 0x6160c287e71a5e) (w 0x189649081d7119d 0x1f9a328c1d71189 0x7ac3e44657839e 0x1946328882c8cb3)) (q (w 0x202a335c625106d 0x209a336c82d0392 0x19c640187df038a 0x1fb233bc1cf0fa5) (w 0xf9a344c8cf03d2 0x3ec4af46998422 0x1964490469b957a 0x1f9c0f287c08cb3)))) (q (q (q (w 0x194448544ed89da 0x1bc623c8ea68db7 0x1bf6189830d0815 0x14fa380c4590f75) (w 0x122c2c7453f949a 0x1d2e7318aae8e87 0x192a091c5690245 0x350a3a8c68b0b72)) (q (w 0x13923bfc3a31562 0x72433b47938ea2 0xb4e1d082d28cef 0x1a8e3518431174d) (w 0x26823b7c48b0edd 0x1a2449047b1883a 0x202c0f1890a8d13 0x72441747bb918a))) (q (q (w 0xaf615e88c7101a 0xdc43228e770d61 0x38b412d83d11bd6 0x159400180210232) (w 0xf464fd819e8043 0x169452684dd0b8d 0x215a2d2c6bb0b46 0x1e4425847d380ee)) (q (w 0x1f762018c088fb3 0x1efa3fec1271799 0x78c405480583be 0x90401d4819918a) (w 0xd9418f481d813a 0x166c61b85630c9a 0x27a42f2843b1952 0x19743458e63142e)))))) (q (q (q (q (q (w 0x13b40f388c68ac7 0x13b63a884e883cf 0x1d462fb8b5b0c71 0x18e2410c1c7002d) (w 0x8443a1483f8616 0x2bac356864e8e87 0xd4094826101ba 0x178420d84e90b9a)) (q (w 0x159400185690d76 0x210607d83d081bb 0x210e0e18e670309 0x24b2286c50d13d1) (w 0xe1c1ef484d8d42 0x20fe305883e909f 0x1e9a429c9f1172d 0x76c0ef87d70bb6))) (q (q (w 0x1f540ed87f68bb7 0x1b42338c6710cee 0x72446b467788f6 0x58c5fc47d79036) (w 0x1f1c12387b29037 0xcbc14a813090b7 0x21b67388d4890cb 0x3a2a437cbbb1865)) (q (w 0x21941e048718aca 0x97463048658786 0x21e62b48b6e90ef 0x21ee12f8127157d) (w 0x2b2c03881750449 0x15a4530487f9646 0x15946d3488182e6 0x221e0ba8228910b)))) (q (q (q (w 0x186420f825d0b9d 0x5d411283be9113 0x2eec4378175935a 0xf0c0bb89ac90df) (w 0x5dc443488d877e 0x5dc0ba48878782 0x18ae315800e82eb 0x36aa0bac1751865)) (q (w 0x20e43f7889181f6 0x8041d747ef913e 0x229e2b48aba9133 0xf9a455c29b0449) (w 0xb845c048b3830e 0x16c61be85b0916b 0x30e226bc4b909ad 0x130c73748bb812a))) (q (q (w 0x2b4c71448bf8972 0x230e25c84c317f6 0x1f62468c0890f69 0xf2c4b882430d9a) (w 0x1a6c37683d1079e 0x7241be8bf901f6 0x2c3407a8c4e8487 0x1bc23ecc4771caa)) (q (w 0x234e5a781d50a6e 0x243a46cc56516dd 0x1a8449e484d909a 0x1cb453f844691e3) (w 0x1e040bd83c091ef 0x3d4275841d0d42 0x1b3c4d8835f0646 0x474478824711ee))))) (q (q (q (q (w 0x27b453f411d9e8a 0x1efc12388fb85ce 0x474462826f1222 0x1a8c0fd86d70eba) (w 0x14344f485570aca 0x4760e18ef5109a 0x20dc3f681631081 0x23c412386a11026)) (q (w 0xb844df82c29083 0x193435686391abe 0x16c44d885d10646 0x23c447b82470d9e) (w 0x1e84420876f197a 0x277c0e1859b10e2 0x36aa420c37d0aca 0x23ec3df48f793f6))) (q (q (w 0x23dc07d87e50ede 0x20b44888095048e 0x21c43d0837d1082 0x1d742b289df0386) (w 0x120c3d0811d1e8e 0x15944f489df0aa6 0x21c446c884d0a1a 0x47640a8ef51346)) (q (w 0x5ec420cb8f1505 0x1fb43c089470bb6 0x210246cc813119e 0x24543f28a2b0bb6) (w 0x2364350880b118a 0x369c3d086a30246 0x159420d84eb01ea 0x204c66789468bb7)))) (q (q (q (w 0x202c66789149083 0xdf404a88410d42 0x1e842ed8f471abe 0x106c27580f51b4e) (w 0x14fc251875d0aca 0x155c42689e90a1a 0x268c2b2811d0aa6 0x1f222edc8151dea)) (q (w 0x11b423d858f03f6 0x122c0fd858e9083 0x21040ed855491b3 0x251c3f687c90ba6) (w 0x19da2aac813127a 0x174c0ef867785e6 0x202c48889150f7e 0x1d747a385550d42))) (q (q (w 0x159435186d711b2 0x213428689e90aae 0x19dc3e445559dea 0x174c12187ed0ede) (w 0x24f44a381c902c6 0x21844958813106e 0x159431d837d0d42 0x25b2420c75d1e8a)) (q (w 0x188246cc08905e6 0x1dd452d85af0bf6 0x25b4395872f08c6 0x174c1be884f0da2) (w 0x16be436865288c7 0x68c31f8c930dd9 0x1cb22fdc0fb1872 0x39c1ed81370dca))))))) (q (q (q (q (q (q (w 0x1b64362803f0796 0xbc42fd80910d7e 0x57c46c846305da 0x1f9407d824302ba) (w 0x7241be8855121a 0x1efa01fc9190ba6 0x174c01f876f0cee 0x244448a837d0392)) (q (w 0x244c48c88c5105a 0x18ec2aa88411016 0x218c2b286a702d2 0x27a4213850d023a) (w 0x205477a85db109a 0x24408086ca807f 0x31ec0cf8741011a 0x256c0b184fb09fe))) (q (q (w 0x218449588371242 0xb841ef86a10e56 0x116422e870112e6 0x2ec2048c37d08a6) (w 0x6e42bc81030202 0x256c4ea819f18f6 0x39e0b1872b0e62 0x11b417a809507a5)) (q (w 0x178c37b86370e26 0xf2c5fe8e2b04d2 0x39c1ef83db079e 0x58c37887c91e66) (w 0x218449588371242 0x130c0f0832f0d42 0x187404885610952 0x14ec43188790c2a)))) (q (q (q (w 0x3d143ae86eb06fa 0x3bd443c82bd109a 0x1efa048c03f1346 0x15e419f84790dfa) (w 0x1e3c4b889d50962 0xf7c39c872d0e62 0xb842e884ff09f6 0x1174380863112e6)) (q (w 0x237429d845308b2 0x36544d640e7921a 0xc20f86fd023b 0x347c27384e90f7e) (w 0x15dc12080f508f2 0x27544d8835d0af2 0x1854395873113e6 0xc8c48c837d1216))) (q (q (w 0x17742584137865e 0x26043b484ff12e2 0x1e44236865b0af2 0x178c36686370efa) (w 0xf2c5fe840b04d2 0xf7c1ed82e1079e 0x78425e832f026e 0x158425484b90986)) (q (w 0x2314485837d01ce 0x243442a880b1232 0x185443c82bd0122 0x1a9c31d853b0c3a) (w 0x16ac01f89a31dea 0x251c4eb89208123 0x1e82073c37d0d42 0x15a429d80e71b4e))))) (q (q (q (q (w 0x204c0f18920826f 0x21f209bc1370d42 0x242c0f189d71b4e 0xdf409b880b122a) (w 0x3d1c2b4853b0eba 0x1b1209bc091007e 0xf6c17682f10796 0x2343998e8f07be)) (q (w 0x2c345da83d30ee2 0x20dc4a3816308ee 0x1a84430892b1026 0x3d143ae837d1e76) (w 0x6820aec863057a 0xc9c0ad89b11b5e 0x1c5411280c718e2 0x2e0436288770536))) (q (q (w 0xbb417883cb0f7e 0xf7c1ed82e105e6 0x186439989950e4a 0x275c586887d0ee2) (w 0x20b448a890b06fa 0x21544058919118a 0x57415e863b121a 0x5a429d8091026e)) (q (w 0x24640a803f1346 0x1cda063c0750b61 0x24c04780cd09f6 0x26c41af85d50aee) (w 0x27cc2d889d50586 0x1cac396873112f6 0x23e1be824707be 0x26c04b8c1b0f01)))) (q (q (q (w 0x2b6c0628b6d0352 0x17dc3e482850466 0x23c17082e70c72 0x117422c84530a76) (w 0x24ac43087a108be 0x1a8449e88cf1296 0x204c0f188ce8127 0x24c09bc6a1019b)) (q (w 0x306c22b40939e76 0xa445b6809b012e 0x1efc142823315b6 0xb8417386390bee) (w 0x244448581e3011e 0x21544058919118a 0x114c4d18093121a 0xfa430b87a110c6))) (q (q (w 0x116422e884d0fba 0x3bd42cd8bab0ac2 0x24e048803f0a76 0x31ec17080c70dd9) (w 0x24f404a8247011e 0x21844958813106e 0x218c3ae8f3b0d42 0xb141e5828c8137)) (q (w 0x16c4396870b07b6 0x40c08086390ba2 0x23c47b82e105ca 0x242c1be8095048e) (w 0x244c48c882d1222 0x26c48688551016 0x205404982bd1e8e 0xfa430b87a110c6)))))) (q (q (q (q (q (w 0x114c29d884d0fba 0x2eac2b0845d08b2 0xfc77a80910b36 0x1fb408987c8811f) (w 0x12ec3d0897f05e6 0x174c1be80e708ee 0x252c467893d128e 0x5742b48f3b0d42)) (q (w 0x13fc27d81108127 0x25c41ed867f0796 0x1da417682f10e66 0xdf458684bb0ee2) (w 0x244448a890b0ba6 0x24c4058919118a 0x1a840668f3a8127 0x158422980930f76))) (q (q (w 0x23c77a859b1756 0x205429d803f0122 0x23e07d88f6807f 0x2463fb81df0f55) (w 0x258c39682470b61 0xdf44eb8999123e 0x26e45a83de8127 0x25ec16180951abd)) (q (w 0x31e1be83df0e56 0x1d741be89d70301 0x156c29d8b6f1e96 0x369c3d08ef5007e) (w 0x2a3c3e340cd902a 0x1dc4399872514fe 0xf040f783231152 0x14ec0b98881190e)))) (q (q (q (w 0x5d2073c37d0f42 0x1343d880c500ee 0x1f244da87ed03fe 0xb8417380f501f6) (w 0x24f412380c711ee 0xdf474587a1106e 0x1ec43e980c48223 0x1f940ff804d0946)) (q (w 0x3ec3df89b51c0a 0x23dc17082e701ea 0x24444168247018e 0x3d2c07381110d42) (w 0x2e5c2ad855f06fa 0x3a2c3d08ef513e2 0x268c066803f0eba 0x24f44bf87ec81cf))) (q (q (w 0x24444bf87e48223 0x60423b81110d42 0x44e36b875d1e96 0x1d7429d80930301) (w 0x44c3d8886f0f42 0x2e5c2ad855f01ce 0x3bd401f89a313e2 0x357a049c815019a)) (q (w 0x70c73f8f4b03ae 0xfc2ad80931346 0x2d32049cf471dea 0x1aac00482951aae) (w 0x222470485e10bd2 0x3364f8886f04ba 0xb8417386dd08f9 0x39c063875c81cf))))) (q (q (q (q (w 0x1aec2f085cd0482 0x1fba063c41b0ad2 0x275c3b880e7932a 0x15a40638f4b01ae) (w 0x1e840018815070e 0x14dc3e140c7819a 0x1d1c0d0846700c6 0x15e43b88767132a)) (q (w 0xc8c57181011e96 0x1ab41b9864d1abe 0x2e94042828708da 0x39e412780490c6e) (w 0x322400485ef0602 0x15a435d81690a76 0x6600c859b1772 0x60435084770221))) (q (q (w 0x16c440e87c88093 0x2c342e988d30ed2 0x357c3508947127a 0xdf40248117008e) (w 0x1c9c1ed4063883a 0xbb4178873312e2 0x2c3425d87710ed2 0x215448889150ba6)) (q (w 0x1d741be8063121a 0x5fc35380191e96 0x2e5c0b480c710de 0x156c049856913e2) (w 0x14ec4d1803f1dea 0x91c0474063902a 0x20dc49e87ed011f 0x20b404787e48227)))) (q (q (q (w 0x205408986a11222 0x18c3d08003070e 0x15a42ad853b018e 0x268c04989f1172e) (w 0x22031cef5007e 0x166c7878bb91de2 0x1aec43780cd013a 0x195c41740c793e2)) (q (w 0x26a406380030e76 0x2e5c2b4855b00c6 0xfc4d1809313e2 0x25ec2dd403f9dea) (w 0xfe01f8f4680c7 0x36dc0248d1f1301 0xf8c1b98f4b0eba 0x7e432383bf0596))) (q (q (w 0x2ee42958ab7164e 0x12632a86bd0f12 0x24e0fa82cf0fe1 0x24c55b81c30091) (w 0x12635e87891772 0xf0414d88eb0449 0x24e2518647077e 0x31e1f1814b07cd)) (q (w 0x194c295833719ca 0x32840248093164e 0x3a2c3c484d71772 0x27c44f486bd1b4e) (w 0x12677a89a3007e 0x57624c80e91b65 0x57e3f686a10fc9 0x1d740af857d1029)))))))) (q (q (q (q (q (q (w 0x7e46db81c302eb 0x57432a8665156e 0x6e65b7853b1e96 0x107c458807b077d) (w 0xe8411782ab0bf2 0xf9469b8c25139a 0x7d43f88a1507ce 0x27c44f48b6f0372)) (q (w 0x1ee77a89a3007e 0x1d44188830b0169 0x2ee42b0845908ba 0x1af42cd84d70c36) (w 0x6e677a89f113d2 0x5d43b8847701cd 0x2adc0e18f4b01ae 0x39e0ae86550cca))) (q (q (w 0x251c04a847707a5 0x7be3508813106e 0x1f640a482e1018d 0x20b423b8b0d012a) (w 0x7bc7a58913122a 0x31bc4e640c79e96 0x31c0e1841907ca 0x6e45b7807b01ce)) (q (w 0x14ec4f480490f42 0x3bd44d1803f13e2 0x1a8c55a8ab68093 0xf0203dc40303fa) (w 0x574094864711d6 0x10ec32185ca818f 0xf9c2c7826101d2 0x31c10787b10e0a)))) (q (q (q (w 0x14fc27584a300f6 0x101420d8da716de 0x27c42018aa70e86 0x7f43518ab680f7) (w 0x181c08940c78806 0x39e3ae86a1113a 0x91c07d838111ed 0x224c48c89110fca)) (q (w 0x70c1078d5f01ce 0x2a9c43889df0f42 0x166c5dc80c70806 0x16ba073c9f100f6) (w 0x2192049c15d0126 0x83c38287111e56 0x31c073861b0126 0x2a9c03d859b1772))) (q (q (w 0x27c402484030fba 0x3bd401f89a30d7a 0x2b8c3f1835a8093 0x128c32386c280f7) (w 0x10fc54f85ca8127 0x191c07b886d0252 0x61c63883c10c8a 0x1af40ae8665156e)) (q (w 0x31e5b7841b0ab6 0xf9c4e682ab1119 0x31c1008af70f62 0x27c45cb88a70abe) (w 0x1ec62f8468818f 0x1dc43b387250e8e 0x32f46af8f4b1152 0xdcc275841100f7))))) (q (q (q (q (w 0x189c00283e30252 0x16bc32386b11a1a 0x166c5dc8ab70386 0x3a2c3d086bd0646) (w 0xb142d6889a81cf 0x26544b8867f1382 0x1da43ae815f0daa 0x3d2c03d88a90ee2)) (q (w 0xdcc03dccbd1abe 0x20fc098831107c6 0x39c2778875087e 0x27c45cb8e8b0f42) (w 0xa2463882050386 0x61c1e083230786 0x31c2cd8bb9156e 0x268c024855b114e))) (q (q (w 0x39e29d8ef5007e 0x3de3ae83831e95 0xf8c436837309de 0x57416586550c8e) (w 0xf0c1e080e70c36 0x2adc0e18187040a 0x2ee4453855b0d7a 0xfc02480c70b36)) (q (w 0x50a063c9a31dea 0x1ec41f389cd0556 0x2e5c063820115ee 0xfc4f880490abe) (w 0x20da024cef51346 0x11a423280951ad2 0x1d9c2bc8f4a818f 0xb743d080c70e8e)))) (q (q (q (w 0x173423680b30822 0x4c42f182751752 0x1c042b081e1065e 0x14ec0e1821307c2) (w 0x2ce43583b113e2 0xf9c55b83051075 0x1aec43583b10166 0x59a059c5690aca)) (q (w 0x2140ad84690342 0x26b406d84110782 0x381c14d82750b9a 0xf8c5c08877075e) (w 0x2adc0e189f10606 0x1fbc23b8174818f 0x26543a380c70f42 0x84c06b87710ece))) (q (q (w 0x2adc7a586550386 0x14ec05986ab02ba 0x1aec77a89a3007e 0x2ce02485690aca) (w 0x3d2c0ba84770301 0x116432a81c307d2 0x2ee42b08ca1156e 0x14ec059859b1756)) (q (w 0x3bd44d1803f13e2 0x1242b287dd0d76 0x31e67689cc8167 0xcea06bca2f060a) (w 0xf8a073c2f705fa 0x35c35580e7018e 0xfc4f880b30006 0x159435d8ef51346)))))) (q (q (q (w 0x2052059c0490ad2 0x33442185650032 0x1242b4856510de 0x27c40598b9702fe) (w 0x6677a89a3007e 0x37440b83111a4d 0xcbc32286490d62 0x27c40c38f0b0786)) (q (w 0x258441d40c7973a 0xc442ba40cd956e 0x3d2c45c807a81af 0xa2406b83e306e6) (w 0x31c1e18323065e 0x70c0c382051e16 0x14ec00c87a1019a 0x2e5c02485690aca))) (w 0x268c01f89f10166 0x199dea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,614091710621416262328502370456),(13,810742502202245148),(14,68623707732133950399835851584589807650),(16,5132063721434457185073231388139673),(17,8412557569709867106472),(18,136354341593271),(31,74962366929140559843426486),(32,1013428126947156118),(36,74962366933647459414982838),(39,40047374898444427758836872034806734993),(46,9335137991416534663313),(47,846853145309220565352855535686),(48,16624574905800796888285198),(49,15237722252793272983594),(50,106115153797167),(52,37222846517228018622968136861435986064),(57,2064570),(58,1085497266528452713),(60,102815747006621),(64,711654509138894875),(71,31131906138136776894832665),(72,5829873768003287654430),(73,74055672537405790704877724),(77,6490960391267036498490452380942368),(83,1139534415682609309),(86,968376736571383955),(89,74962366929140559843344540),(90,1026923531458674856),(91,15033172043),(92,1121530463137374361),(96,1089951383434608731),(101,8523413698179507732623),(103,8855504605810728960144),(104,282270278373146871828672757766),(106,534854176828936409132123234440),(107,8892357570357997478059),(109,589328374371474593181169139854),(114,2398342468351690014751),(116,139104597442737),(119,5030592245946530068857430998073478),(123,614090803299515421246248910880),(124,131957436235823),(126,8892402600856377434251),(131,864776900026572833),(134,614086269754220192650973413528),(136,4665330579186002438049520207462432),(141,7158160953350030549130),(142,4929214851785857893864218459160710),(145,1040450275608092807),(146,1094492919300546707),(149,9150548933144977547322),(150,963870386419859607),(151,963870386017198219),(152,1026919683100868776),(155,864776896872407073),(158,1022417731935420554),(174,76473708774696118665003160),(175,1245208),(178,6862891406993494630427),(180,59),(181,614091709994231467421266542739),(182,14206428078128464511811598),(184,999886538987937931),(186,614073271218673751274382032928),(192,1966192),(194,1008893188151312417),(197,121508115734677),(201,963870386016215063),(214,1085473625350676640),(223,26599578080268481892442137),(236,711654513233231905),(238,134156727894211),(240,1139544310817661106),(243,1008911879848984609),(266,106114483216529),(270,1753174),(271,7969817691493806317718),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,14905419600110310195234),(278,873791246241448070),(279,873793445264703622),(280,873797843311214726),(287,107214464712872),(292,10847144907794660253702),(293,864778000075071521),(300,968374537145409671),(304,819750800968704134),(305,1035927981531660455),(306,1117019159478853703),(307,1035927981128999046),(310,2515266397298923036788905084207132),(311,79170877382671),(315,810742502202146832),(325,58034896418080613427060769),(327,7084387477404552478753),(328,6899798441129872670736),(329,11437823592292419944470),(331,72844938756707060769087634),(334,95669055742090),(335,102266259726474),(336,1445717609303179296),(338,12483428368),(339,8191196629278802469009),(348,8302034749395301539980),(350,1008911880251736097),(355,58034269170230913495998497),(356,71939498851661743459262635),(361,869290946692645017),(375,58035339139943329654644769),(395,7084346957107501006992),(396,4868293345967603203088656224075916),(398,1080969475564880016),(399,616567893005251421378190950552),(403,11289920815357093109778),(404,76473708756655881229623456),(408,8191142586083274047633),(410,1094498968694874259),(412,13087752374),(413,68915671611059932532818076),(414,58035339135439730027274273),(418,1026919682966642856),(419,12550856883),(427,14508844018487257410519057),(433,102816619511962),(439,564568668182777957857818312857),(442,1094498968694833299),(444,4169446095848346984465),(450,869292046472192081),(451,1116992773347090489),(452,122060287959235),(457,596756016009306079610210091161),(470,1116998273120780440),(472,1116994424628682904),(475,68009198521701754792460426),(476,8892402629997260775591),(477,1523770),(486,37222765357868766613652257921465188488),(488,16926990787607296603275286),(490,2515266397298923014271456770277404),(492,8966144558197707735208),(500,42041866001038708603197611320584765634),(501,1089973376486047912),(502,626472924476817994559859818664),(503,188030850195478),(504,194621209395299),(509,16617317571321613030285861654378921990),(512,1085468127255675049),(517,98967590600794),(518,8486466127797655748697),(524,1008893188419747873),(528,126458200129735),(529,139104597442741),(530,126457260597382),(532,67405547493827958780666004),(533,12322934004626560786446),(535,1085497268072218825),(537,7416487435122425118868),(547,9664421904),(551,247615514129579596624601300998),(552,963853891262038105),(554,1884262),(555,7158178958401818673286),(574,1179664),(577,8892357587952331268290),(578,8412728724089973784721),(588,139104597442732),(589,139104932995265),(591,76473524077542662844252320),(592,1085497268139065425),(594,117661972979858),(595,5030592245945681478077302210347094),(599,15033909344),(603,36574286196931021798826006),(605,4169432588352093552672),(607,133605830647955),(611,8855148803289835233310),(612,1139547061408899245),(619,69521425977623634031214786),(630,616567893005273939377871536278),(635,122408203798455938494070850),(642,37480131907821365445066780),(644,72846562074686396581355654),(645,837755296490446875),(646,76472970819354333613318338),(653,132507124932816),(654,37389040611228483354066910387989774470),(657,68915671624570731414888598),(659,75264635291046463315312792),(664,8264843959342521901081),(665,106114684543129),(666,3579078225696647274521),(670,299610809352780439751368302624),(671,4929197529088858709148429392117954),(674,138553498763357),(675,123315045737123898500644930),(679,68614731585881716523352198),(680,8965959893569615552647),(684,616563056637872157411526312093),(689,42041886288396143107916380645363302592),(695,7896026205551489114135),(697,130302598029450),(714,1080969473349263407),(715,1022413884181561479),(716,918831641232777354),(717,1884387),(719,1657386792527601681),(722,1094501718413795543),(730,1094498969097773234),(731,12359863518272464486432),(733,11142545068429752524842),(738,10552240204141474078742),(747,13208413748962376736809),(748,1080980472493310064),(758,1080963428250927248),(760,1121530462063894697),(761,1117024664621465800),(762,534854175943384603354314457224),(763,74962293209714411527602344),(764,1117024664621220008),(768,9150449851754151936057),(770,13577366650333239574576),(774,616566986126356214876518875309),(776,131957301805228),(777,4665429632826924035383116312084502),(783,702640711069343775),(786,1008911876761067551),(788,8264843986837359870045),(789,8412557569709195894923),(791,15906513073),(808,864777996384026657),(812,1008885488482263073),(813,13724936101522781667380),(815,14508844018487257410519054),(821,1008911880251326497),(822,711654509071835169),(823,16913186902),(824,864778000343957537),(826,1020099166546597742856454406176),(832,13023865240132715405329),(836,1008911879848673313),(841,34155733468806181718056982),(844,123708011577489),(845,19647258425742143007178777),(847,702640713217318928),(852,1139544312495120556),(853,139104530333877),(860,9335151511562608091308),(864,1860017436120989718),(865,842270997457633426),(867,2312442300355490579888528234397714),(868,1085463728873529489),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(873,3514655),(874,3547439),(877,1008911880251195425),(879,3481873),(880,9187519004481060266153),(881,12550594707),(883,3547417),(884,8892344075503443116185),(888,3579082699059637731345),(889,1277980),(890,14499591230488700059682),(892,14794739135668052885538),(893,76473745668175471400386712),(895,1004405532986228875),(896,1085498366912733360),(899,864774697848676383),(900,106114483200145),(902,3481903),(904,106114617548960),(908,215418191336774992334095114254),(909,3055923),(910,9335169496821240537242),(911,2548015),(914,3547447),(916,711649014735487006),(921,3547457),(922,3285347),(926,74962293218737005958398120),(927,12483493912),(928,15052993570294320398402),(930,139104530211029),(931,3383631),(932,2951812335760220307470),(933,9187577558973267247304),(937,3449175),(939,3514711),(941,4316911943906366947368),(942,2031736),(943,34156139337732941200875552),(945,12886425664),(946,702641815480746012),(950,3023201),(951,8302034751047320412305),(953,497712046973484638866670493838),(954,3383655),(955,3449191),(956,3481959),(957,2271889873848535090615370251567138),(959,1121515067424448672),(960,80273610948714),(962,1697919189174255696),(963,16980344949),(964,16040878255),(965,1026919682631073959),(969,616567893005273942676473569490),(971,3088737),(972,436897544447148049),(976,1425454),(977,134156727574675),(978,100616656593031),(982,711654513434574991),(983,11806208973589243494429),(984,68916963040788673559994503),(988,75264524673636264870224048),(998,1067455928105058472),(1000,963870381855465495),(1003,9298023790048297885727),(1006,123160135016604),(1012,2398328957001978265617),(1016,968380033428299918),(1018,72846562277375322143342768),(1020,1504255606821888014),(1021,7896026202252887867535),(1022,8191327264457543311495),(1026,648567828726947869),(1031,130857454854339),(1034,1490998),(1035,1067478468093370536),(1036,864776896872398881),(1037,10551947467966604615705),(1039,102816284000428),(1040,44131105699797611298676765),(1059,819735405792378934),(1060,8560262142083443261511),(1062,229),(1063,96723215973969593341706272),(1064,97318457401482),(1065,1139532215182966941),(1067,80273610948698),(1068,1008886590141939808),(1069,8486322008206566809616),(1071,6899884011172933025930),(1073,67),(1074,8966144543353965183130),(1075,711654513232846881),(1076,86441553801710807428620317),(1079,8965991420966634496134),(1080,132506252402863),(1085,8966158069546815512711),(1087,8965991420967171367046),(1090,127008694263983),(1091,1022419931696963718),(1092,1040455773166362759),(1096,10551785333982039891993),(1100,614076596982460083579682824349),(1104,9799024774),(1109,7158178969948368552070),(1113,995401632333406363),(1117,16926990841658738536079385),(1118,73450139590326567721648266),(1119,1094496219781619895),(1121,5050921696969480116896857270435992),(1128,837748699420680207),(1132,34154552733062029826506769),(1137,133605831188693),(1141,86871888846983),(1143,133605831123122),(1144,15435874395),(1146,35893496777464856511355678580425244806),(1147,16926990828142991851642902),(1154,9335079442970366541992),(1170,139101979648157),(1181,7121285487298574753916),(1196,11142049619144025038865),(1197,3383583),(1198,1445673074652561422),(1199,1445673074652561430),(1200,132504104575136),(1202,9150621011629736509529),(1203,69518842983037269615321177),(1204,1445681871819456526),(1205,9150666047626010296409),(1206,19647110820264355939139598),(1207,12550815771),(1208,3449209),(1210,1445722008624889912),(1212,8412692696941886718105),(1213,3383599),(1216,36574286124865180886564896),(1217,12986944725439260139551),(1220,3088695),(1222,8855148803293056737310),(1223,100617260703894),(1224,614090803816416130059610947782),(1225,36574286124867380446887992),(1226,3547423),(1228,11806425149669892284448),(1230,130304678666394),(1231,96719821358681035907727392),(1233,186),(1236,1008911880251637793),(1237,106393368057717874364260432),(1238,8965991420966902775942),(1240,11437526296992653131814),(1246,14206428078128464511844366),(1247,11179569179656989171726),(1248,10551974489564368805902),(1249,837771247731761298),(1250,139104596893867),(1252,1139547611231568050),(1254,9334921798841869369497),(1258,3514721),(1260,1080949679992332315),(1261,3481935),(1265,134702188167317),(1266,707150362641645626),(1268,9335079445721964413122),(1269,1139531664957218976),(1272,2072805),(1273,3383607),(1274,36574286084320138514333728),(1275,1400655221998616608),(1276,1544765462205054998),(1278,16980418780),(1280,26599578080272879938953242),(1281,3383639),(1282,3088727),(1283,2547999),(1284,1292563332980850710),(1285,7896026205551691227270),(1286,29319845722928921377816598),(1287,9150593972441799458873),(1288,255042247670697459528776204305),(1289,589318098502007870482451636358),(1290,8191196629828960985235),(1291,1139547611231617208),(1292,15973753047),(1294,133606032556210),(1295,16309330098),(1296,12550815883),(1300,116560246309013),(1301,842260551895662682),(1304,1139547611231699122),(1306,3579064711052024610830),(1309,1139547611231748312),(1311,1085494517078286505),(1312,123708011643033),(1314,26599578080260235488075790),(1315,1044962120432017583),(1316,130857387450534),(1317,1008892084880662555),(1319,14508844000472858901004302),(1324,1085498366644265136),(1325,3481969),(1327,11806208971939372072977),(1329,1116998273120780461),(1330,1035927975893524519),(1332,102816753819802),(1335,106114684543121),(1336,13872496542762679066649),(1337,455616342022563348727372857480),(1340,13872496542762075086873),(1341,13208332681419566800943),(1342,72846562344933164576014480),(1343,96718529974000387191210001),(1345,279794095952431733781381193750),(1347,1071952929991499918),(1353,8264825944947636494359),(1354,1657454966879428688),(1356,1080959577744744497),(1357,1080943079768596527),(1360,8412710712439907877058),(1361,127008828539079),(1362,9039931536143424225474),(1363,8412728726839155589314),(1364,9187505493132019597506),(1365,1116998273120706712),(1366,13872496542762007986201),(1370,8855306449626147848336),(1371,9150454355355659141272),(1372,134702725243050),(1375,1094477526070509718),(1377,1013431976714641568),(1379,12987016787981636993041),(1380,1099011914909311159),(1381,133603213631642),(1383,1013412731167121555),(1384,12986944727638752886809),(1385,136905573990569),(1386,19647110851799450076315670),(1387,6715398548333900587023),(1388,16107044971),(1392,1094498968359362743),(1393,16926990841650492131688462),(1395,1292595222710714416),(1396,8855450587357031080093),(1399,9187564047074940551344),(1401,29319698144468883111936022),(1402,10551947470165694996502),(1403,106115221397657),(1404,8412728726838417309849),(1406,62480206769723252257225476491819876377),(1407,1292586425275514912),(1413,13577312604388260847663),(1417,26599578080273431238426646),(1418,1396214294534086678),(1419,1292563883072307222),(1421,1657386792527921249),(1423,1585333595798052896),(1425,133603213631658),(1427,69521425955105635693035714),(1429,999917878962176135),(1430,67103352702715123545047175),(1431,999917328870719577),(1433,1540287703315832914),(1434,10551929453568162258970),(1435,1067476821644869837),(1436,10588976081698453446681),(1440,1099011914909532372),(1441,139104933011692),(1442,1139547611231781084),(1445,9298276039463033012434),(1449,2951794321361710825489),(1450,11437373169657520209951),(1452,102816283877533),(1455,1076448282543308939),(1456,1288047087694594065),(1458,96718234826095207838384153),(1461,1013431975707648145),(1462,95669055742095),(1463,16175128798),(1465,41210997066852412905024768521708699798),(1467,4169297444074959347729),(1469,26599578134303431016529945),(1471,12618009843415447429145),(1472,8781523980229606236330),(1473,36573216146123571549315086),(1474,13873091075089707499576),(1475,15201256648396795215928),(1476,999886538719502471),(1481,16979435613),(1482,972895731106177177),(1483,9335079443521531822237),(1484,626470506366937860168909824145),(1485,12323244746403310125070),(1486,1085494518957662409),(1488,132504104468625),(1489,9187550532427432255689),(1490,1085498367919333552),(1493,1139544311555875029),(1494,1139544311555596466),(1495,8892402629996791070865),(1499,1950157048700657686),(1500,1139544311555645621),(1501,102816082534539),(1502,1099011914909589718),(1504,123616354638624696635285538),(1505,1540287703315832854),(1506,97318457401499),(1507,842270998732849323),(1509,1094477526137757862),(1512,71939646596776408078729384),(1514,1139542660073562272),(1515,8892357580805304238225),(1516,9187505488733838868674),(1518,9187505488733100589209),(1521,139104932823221),(1523,1089973926376145066),(1524,842273746773524627),(1531,133603213631515),(1532,10551785325185745502233),(1534,139104597450925),(1536,102816753819818),(1538,34156139337730741036646417),(1541,10551929453568162258958),(1547,1117015867454570701),(1548,106114684543133),(1549,1094477525197996179),(1550,9150404794861318774800),(1555,9335169527061635563692),(1557,10588976097642378879001),(1561,8965991420965225054342),(1564,16926990841650492131713038),(1565,139104530170037),(1570,116009685147786),(1573,9335115476167445512386),(1576,873792346357121158),(1580,8412728729037172129949),(1586,8892402596458196713614),(1587,8781695141208057569449),(1588,133603213615274),(1590,106115020095641),(1591,106114483224721),(1592,133603213394067),(1593,990879889489027212),(1594,139102986313901),(1595,1040428282691272873),(1596,12550750355),(1597,10551947455322220896270),(1602,532370741000900062143799582873),(1604,9335169526511208620205),(1607,7158178969947227742342),(1608,8486502191235264069766),(1610,39549157744366023161490262293113553030),(1611,71939609680754869359984774),(1612,11806208973588706598929),(1616,1139544861177446556),(1619,132504104665261),(1620,1049460773398061206),(1621,1657386792259166225),(1624,8486511180284925698087),(1625,716156463526002778),(1626,139102986543277),(1628,9335174031210079281335),(1629,9187564047075276095689),(1630,86871082655759),(1631,16913006656),(1632,16913268832),(1633,1504258906229702670),(1634,1657386792259026961),(1635,16913399920),(1637,1008885488952279121),(1641,4665404864956612240083669139841038),(1642,16912924726),(1643,106115020071065),(1644,26296202859679909463449614),(1645,16912728094),(1647,864777994169081871),(1648,1089970077414260850),(1649,71939498851661743459262606),(1650,564559297937638673671957897362),(1651,8191142586633432539271),(1652,71939498793112749145948328),(1653,133606032556246),(1654,8781523980229606236333),(1655,1035914781552861214),(1657,810742502202261534),(1659,824256600088977543),(1661,1585329197751664672),(1662,36574286124867380446691360),(1664,1116998273120755879),(1666,1071958427885191337),(1667,121510397894802),(1668,9003105604190109843602),(1670,1139544862183743626),(1674,102816082665626),(1675,8264857502583775559738),(1676,1013397337601654926),(1677,9003105614084372316335),(1679,1116976276981891161),(1680,36574175471427282584936465),(1682,596759038582136557562832109744),(1685,788217355763310608),(1686,8191142586083341156487),(1691,999901932352168075),(1692,16175194339),(1693,31133418919791602235080726),(1694,55616823422433217888854151),(1695,1139542659536691372),(1699,131957301805227),(1701,8781442908838773792903),(1703,12323136660012253036558),(1704,1071953480082710663),(1705,1121528814205984944),(1708,1013431425616298014),(1711,1294366),(1712,12483543070),(1715,16175194158),(1723,1117024664621260968),(1724,70124486651089690659840030),(1728,9150404799260976144438),(1729,74959009283906837427200087),(1731,1117015867252736089),(1737,106115221545133),(1741,65289927187896921448718471),(1742,76472675432724834878128272),(1745,1071984816164249742),(1746,12322888965331752443921),(1747,15503966383),(1748,564568668182809485254904529056),(1749,1288055334098952214),(1752,106114214731921),(1753,9150454355355390812312),(1755,131951059804241),(1757,1135033558256771143),(1759,1094475325906346131),(1761,7084252339176946802713),(1762,74962256325246109491724454),(1764,106115221414045),(1767,711654513434615946),(1775,139104395952301),(1779,130304678707373),(1781,124806650757288),(1782,8412557571359201657000),(1784,106115221545129),(1785,13872496542763753201720),(1790,1094477526137757831),(1791,139104328556725),(1792,1139547061408858292),(1796,8560311685525890449543),(1797,8154186046991450128522),(1800,279800745413397015364444094489),(1802,828762948696760467),(1803,9335169527057609007277),(1807,1040432681274720431),(1809,1612345298024849446),(1810,1013416030842986649),(1811,1076490618572988554),(1813,98967590600810),(1814,824254950418882710),(1815,102816082665619),(1816,1026919682631098536),(1819,85765866643483),(1820,10552240204141474078734),(1825,1139547611231748280),(1833,9150620988537844391975),(1835,11437373169657520111647),(1838,1771099121151472033814),(1839,15033172027),(1841,16711983320),(1842,12323460919185893883918),(1844,123708011569297),(1845,138555110088899),(1847,1099011913835569335),(1849,1076485117055426698),(1850,3427974836415235819003942357270562),(1852,8781442908838773768327),(1854,6457081089160232771719),(1855,8191228169869826711709),(1856,117661771554950),(1858,1094498968627724434),(1859,1035927981732978822),(1860,1071953480082833423),(1861,16175055023),(1865,97025631585535377879203872),(1871,68917073752787108832157841),(1872,139104933011676),(1874,123708011618457),(1880,139104530170069),(1882,1292559484488859662),(1885,139104060121269),(1886,139103590678684),(1887,76473745663674069454094493),(1891,72846377841457033391915177),(1892,616563056637872164009267445920),(1896,16913465464),(1905,1071984270166507591),(1906,10588822942266880737311),(1907,36574286124865179275755537),(1911,26296202859679909463449626),(1913,1071952929924194439),(1914,252),(1916,1094477526070419595),(1919,5756032719373581115408),(1920,12987052816778924843040),(1921,102816216883354),(1923,871584749912597875665628561425),(1925,995398333932773533),(1926,16912678936),(1927,8781492448434943303822),(1928,1360112928808026143),(1929,3691789782859409328379071029248014),(1932,10551929449170115747865),(1935,1139547609419391129),(1938,9335174031210079502548),(1948,9335115457474271305909),(1952,242),(1953,16980582636),(1954,12885647424),(1955,1572928),(1957,1835104),(1960,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8147a58db702e9 0x57455b86550386 0x159429d80190d56 0x3bd401f80b30092) (w 0xc38889cc8033 0x2cc00c820115ee 0x159477a803f1346 0xc2419d40198092)) (q (w 0x124405f403f861e 0x1ee28785628093 0x248c3e08379105d 0x2ce485880d1242) (w 0x31e65084bd1185 0x6403d865d1346 0x135c65040cd9dea 0x1f7477a80190cba))) (q (q (w 0x39e6f583ec81bb 0x3743c984b91941 0x197403d80cd0a2e 0x31a03dcef50032) (w 0x2e02063c5650cba 0xcec14a8b430566 0x145c78f800315a6 0x15942b48ebd018e)) (q (w 0x19744d1807b0d76 0x32a203dcef50032 0x7f44f488eb0252 0x23ac09440c78aca) (w 0x12e43c984ed0ad2 0x31c3ee8ca10e96 0x3a41e18c7907ce 0x2b4c1ce83a5102e)))) (q (q (q (w 0x11745ec8a170d16 0x1ec24d86b113e2 0x3bd400c865d1346 0x89c0bb818e80f7) (w 0x32a43d8813f0282 0x1aec5c08002818f 0x28c418f8337018e 0x3a46a3859b056a)) (q (w 0x17942f58ebf0932 0x19744f88bd90d16 0x27c45cb855f0ab6 0x3a445983c2818f) (w 0x17ac063839d102e 0x2f6475f85f10d16 0x157c5a189f1172e 0x268c00c865d00f6))) (q (q (w 0x1ff462840199dea 0x27a42868acb1646 0x1ee19a8ac90b52 0x2f2c08c8aab0931) (w 0x14fc2e084eb0c86 0x34e44f4850d0836 0x155c03d85a30b36 0x6435e88bf1dea)) (q (w 0x3214555407b9346 0x3bc14e817d1bfa 0xcd45658b2300e2 0x31e35e8e8b1a72) (w 0x129c066cef91595 0x1ec265887b01bb 0x372074c0191346 0x132c074861b04b2))))) (q (q (q (q (w 0x1ec06386bd0666 0x3242063c0191346 0x42c19a854f0b7e 0x1c006816b0946) (w 0x6435e807b018e 0x387c75d833a80f7 0x49411740c785f6 0x3ce419d8a210766)) (q (w 0x21ec2f180c70006 0xccc38083e90c62 0x15a42b286bb117e 0x2dca063c45d08b2) (w 0x47c0be40dd8666 0x3ce40668c3301ba 0x11742b4887b0042 0x8645f85650ac2))) (q (q (w 0xcd456580cd02f9 0x158406380210b36 0x15942b48ebd0fba 0x268c45f8ef500f6) (w 0xc3d840218032 0x37f4207829d1556 0x2c8c4f880cd04b2 0x842af855b10fe)) (q (w 0x3bd44d18333117e 0x9400c40218032 0x14ac274407b8042 0xe442cd85c3018f) (w 0x2b408f833517d2 0x32843ee86c30126 0x127a049c8bf0666 0x24c7858329035a)))) (q (q (q (w 0x8403d85650ad2 0x644d183331dea 0x21ec06682288043 0x197473784a31972) (w 0x2d0a03dccb90b36 0x1ec4d1409388ba 0x6677a80190042 0x237c010c6a111d1)) (q (w 0x24200cc01900f7 0x47c11240918c3e 0x1e82056c37104b2 0xfdc0ee40dd81b6) (w 0x1974304840f01d3 0x1342077c9fd168a 0x15bc41141138eae 0x15c01d41198326))) (q (q (w 0xfdc2d1848280af 0x198413d83d8823f 0x17ac159868b0d22 0x2aa473187b91976) (w 0x168c69c811f13d2 0x3a42a985571682 0x17ac4f4411f8cba 0x47c2878e630d16)) (q (w 0x226a08fc65d01d2 0x49647f883519b2 0x33a209fc03104cd 0x24020a0c3a3073a) (w 0x23e20a1c44d1cca 0x5920a4c9111986 0x1efa0b2c19f15ea 0x2240d141679dfe)))))) (q (q (q (q (q (w 0x5d604381a282d7 0x6420c7c295056d 0x14043a0407780ee 0xd441d4419189fa) (w 0x5844ae8c98835b 0x7763fa858e8373 0xf7a0f7c09508d1 0x185c63242439d26)) (q (w 0xa3675a81a284b3 0x185457742c5810e 0x54c087851c859f 0x162c0c5815085db) (w 0xa86150899885eb 0xb0c1ef826d07b9 0x1bbc4ad870d0e56 0xba404a81a10cbe))) (q (q (w 0xc0e23b8a3484db 0xc7e32d871b064d 0xca61068af90b21 0x36a19ac2eb12b1) (w 0x2b84737878906a2 0x26604c8f0e867f 0x173a1c1c529166d 0x2a1c00743918c32)) (q (w 0x15aa1d1c29b1a2a 0x25406e43d382f2 0x3bba06ec6bb010a 0x2c4a0b0c32502c2) (w 0x2243e543258822 0x3c0048c9487db 0x10ee6008be6884f 0x114e2ef8615101d)))) (q (q (q (w 0x163222cc3870c01 0x162a22fc1fb090a 0x542231c55b040e 0x5400b449f81e6) (w 0x59445644a78022 0xbec67641658b8a 0x73c34d44a98c2e 0x53462c85908963)) (q (w 0x53603e80c5009a 0x37140658da30b91 0x338c16e40cb8d76 0x385445e44d78d76) (w 0x50c23344eb8666 0x13b6520856a8287 0x13f604e80430185 0xf0a27fc349103d))) (q (q (w 0x31641c94501868a 0xe8457b43938dd2 0x62401781508a3b 0x14a602180c50186) (w 0x18da29bc72b1331 0x3ca29fc5e30c2a 0x10e424f44c5898a 0x16e43454439880a)) (q (w 0xa5417b8b80893f 0x1a2c0d686908a9f 0x15561078002835b 0x1c3431185fd0669) (w 0x158e17586ef14b6 0xba44cc809512d1 0x15d607184a48adf 0xcbc1e0865311de))))) (q (q (q (q (w 0xb6c09f82d88afb 0xb665ee8a16827f 0x15e22c8c5670005 0x14843b745af8902) (w 0x10ea290ce9f13d2 0x10ee15582b31686 0x12042d78b930c45 0x8e433484988903)) (q (w 0x16c655c86b08b5f 0x27a42a985e11a49 0x1716138877a8b73 0x341a1c9c2030725) (w 0x1756359864f0f46 0x177619785db8cca 0x17863d1832f1a11 0x17ae32984bf0949))) (q (q (w 0x12e42ba45f18782 0x17ee11c881e8aeb 0x1f440d24601865e 0x267c4624607905a) (w 0x1cac3ca8afc8c3b 0x17c34b865a8c3f 0x1d3c26684ad0c7a 0x11c43a0405f8f22)) (q (w 0x9ec1a2447188ea 0x15ea23ac3e707ca 0x2a1c13344ad89ea 0x4644b6426785be) (w 0xfb441c44cd88b2 0x12621f6c1fd0422 0x7243d74621938a 0x18f66ff8c268c47)))) (q (q (q (w 0xf6a31fc49716f5 0x166c570465792be 0xa6c5e5825b188a 0x19a633688c48cbf) (w 0x202c336c6a51001 0x22b4334861c8cef 0x1a2e752833a8c3b 0x1cf234dc707118d)) (q (w 0xafa351c2330c16 0x68c26342bf85d2 0x1afe36a89950582 0x1b163d383810f9d) (w 0x1d4c33d8641099d 0x3bbc5fc86ed12e2 0x20a320c4f901f6 0xba407246d180ce))) (q (q (w 0x1246574849081cb 0x7c46e48a6908e9 0x16320f8c1730786 0x26c236ac55b0406) (w 0xc8c36bc37d13ee 0x38607087ac8db3 0x30e236ec93b15ed 0x2a82372c37b039e)) (q (w 0x11060a781530882 0xdcc1bd83691125 0xb044bd872b07be 0x6c4144803105ce) (w 0xf041df8a2b0522 0x9bc16041b1810a 0x2dfa137c72b12f6 0x156c48542919406))))))) (q (q (q (q (q (q (w 0x5d21b4c6690ca2 0xbec098417583a6 0x10540e881be8dd7 0x1a6e0e7869a837f) (w 0x1bde12587e7105e 0x31645b582071d91 0x1c062ab8cb48dfb 0xaf44d4817700ed)) (q (w 0x332c49140778386 0x1d22383cdb70e0b 0x11a2226c921089a 0x2243d9470b88f6) (w 0x9d45348e308e27 0x1c6e07f84d08e2b 0xdc55f472789ea 0xc42a840378072))) (q (q (w 0x15466f58a1c8063 0x89411483f515c1 0x1cde59186e30e5f 0x2f9a39cc9751331) (w 0x3b1c692473b8472 0x351c39d86108e7b 0x1d0e29d8f008e83 0xf6a3a5c34706d5)) (q (w 0x1d2a0c1c1390306 0x2d82129c253072e 0x1aca3a5c2f315ce 0x8a443d8ef50bc2) (w 0xd4456487a30b36 0xdb23a7cf41019a 0x207c3a7865f8cbe 0x1d3e11c8f411646)))) (q (q (q (w 0x1d464808451099d 0xc40e7863f067d 0x1cdc4808451106e 0x2b44a587ed0236) (w 0xe5c1ca88cf157e 0x197c715838f049a 0x1d3c474892d052a 0x2b2c0ad8b23019a)) (q (w 0x2d0c77a40ad9e82 0x248219fcf410766 0xcfc0328475076e 0x1b8c08d8737022a) (w 0x33456588e9125a 0x26f2032cf411646 0xa2423a80950386 0x3c4404a89be8237))) (q (q (w 0x3bd42458c4a867f 0x1fb440987c9029a 0x18940e781c903a6 0x23a4496833f0386) (w 0x56c496811b119e 0x33442882891596 0xabc0328abf0482 0x1e8440f82331646)) (q (w 0x5367a0874f015a 0x32142b480250765 0x2d0c12f859b1d0a 0x20dc0bc8ef50e5e) (w 0x1d3c0328abf029a 0x8cc3d080cd1596 0x2c8c056881f055e 0x1cdc1b640659e82))))) (q (q (q (q (w 0x3d0406680651bfa 0x2b6066873680cb 0x5367a08dfd06da 0x20b446286690cad) (w 0xdb65918f4084bf 0x1adc3168d770c21 0x166c2f08597148e 0x19945d6838d053a)) (q (w 0x140a682350472 0xde7a08031006e 0xb2c13d855101b5 0xb2c2cb8e848597) (w 0x140a68367053a 0xdc7a08031000e 0xc61b681271dea 0x2aac23a8e0b0d69))) (q (q (w 0x534018823b055e 0x48408a8007000a 0xdb40938ef5006e 0x4562d388168063) (w 0xdc01882531686 0x49c1b68f411dea 0xde04487ce8063 0xc67a080311595)) (q (w 0x2b2090c5511c61 0xeca018cf410062 0x1e82056cbb91462 0xa244168241067e) (w 0x3d040188abf1646 0x2eb2093c0650d42 0xa5412d81210b36 0x3d040188abf04ea)))) (q (q (q (w 0x1ad2129cef5029a 0xa74157812706d2 0x2c8c1298acb00e2 0x3d0403286a11dea) (w 0xa743d082390236 0x243c591807104a6 0x90403286a1105a 0xc4565815b157e)) (q (w 0x9405640659e82 0x3a145188c850ad2 0x5ec0bc8b23027a 0x2b2c13a8ef500ca) (w 0x3d040a68031157e 0x71c3db40259346 0xc60488803104e 0x19aa032c1371031))) (q (q (w 0x1945ac86510d42 0x1e02056c9a30ada 0x1f3440f8c731de6 0x1c0403f86bb1442) (w 0x1f2424283290a42 0x74c33286630fda 0x1ad441b86b3039e 0x70c7a08b590ab6)) (q (w 0x46e474892d1346 0x1fb43e485670a41 0x7240ed81df106e 0x23a4467811b1026) (w 0x46e0568f4b125a 0x77c0af85210f7d 0x19a4405856703b6 0x49e462890f11be)))))) (q (q (q (q (q (w 0x121440f82ff09f9 0xabc40b815f0f7e 0x74c332866313ca 0x1acc1e083bf039e) (w 0x2d642ad86b5105a 0x237c48788c5024e 0x2b47a5811b0d42 0x268c1da81c31e82)) (q (w 0x11d41828bd4815b 0x27c41e0807110a2 0x70c05683bf07ce 0x3f2056cef51346) (w 0x197432540fd8c2e 0x49e30b86008237 0x2ef209ac1350d35 0x186463341378032))) (q (q (w 0x5362d18cea827b 0x2c9a129c4530951 0x27c462543298712 0xd9e0ea86f0867f) (w 0x117a1b4c23f084d 0x15946d443898ace 0xe3e30a85b8871b 0x17120dcc1c90371)) (q (w 0x7fc29443958b3a 0xede11c84fe872f 0x14d2213c43d0871 0x1014027443983a2) (w 0xe8e0bd83a2809f 0x1242228c5b50be1 0x11ec3a5445f880a 0xbb62b382ec8923)))) (q (q (q (w 0x9b20c1c1db0305 0x74c46c40e581ca 0x13e246804e84db 0x117a1d1c0a10745) (w 0x74c24844098812 0xbb60fb82ec88bf 0x1236267875b0cf5 0xe6e1d0839b0011)) (q (w 0x125c55686550c9d 0x132c7a087510fda 0x43c69644919296 0x14a620185f289ff) (w 0x14d65188e730d79 0x4822a8c7891d09 0x193c01d866504fa 0x2dfc39384970822))) (q (q (w 0x3a8442787b68b6b 0x14ec23c8305060e 0x33ec2bb857b0302 0x1d6450187330ece) (w 0xb7414a82e10b6a 0x8a427a825d05be 0x6cc7428f4b0b36 0x942b381b5102a)) (q (w 0x57c0bd8ef5015a 0x132c1e081790aa2 0x32418f45b59e82 0x4e41ae8343096a) (w 0x13e407f838114f2 0x1e543ac87250dce 0x9fc09040c99406 0x9742e6866505ba))))) (q (q (q (q (w 0x1e0449e864f0146 0xf6209ccef51e82 0x193c2cb827f0cca 0x9742e785cd0146) (w 0x1a8448789111456 0x104424b84150272 0x13e406484d1099e 0x18ec14a85350eba)) (q (w 0xed477a86a7015a 0x132c0bc855102f6 0x9440a80ff1e82 0xc7e35087808273) (w 0x57c2da8139077d 0x7ec06241398782 0x1f2401e8f4b0906 0x29fc09d8ad10302))) (q (q (w 0x1b9c4ea866316ca 0x1e7c3ce864f0e66 0x124424b852d1e8e 0xe04064875107c6) (w 0x2d0c3ae83b109f2 0x214414e82ad055e 0x1a8449688e9077e 0x1a9c0568f410c76)) (q (w 0x1e841da84cb1dea 0x9440a80ff0272 0x2fa0fdc17b02be 0x1efc01e890b0906) (w 0x4ec0c18ad10302 0x1b9c4ea8b6514fe 0x19ec3cf879d0e66 0x6c432786550cc6)))) (q (q (q (w 0xf8c2678f47092e 0xec427c83810192 0xab41578b430eba 0x3d0431d8851053a) (w 0x1e841da86a7015a 0x9440a80ff0272 0x202c487817b02be 0x7ec46f8ef516b2)) (q (w 0x28aa09cc3c1077e 0x1aca09dc179063e 0x19540c1c64f0aea 0x1a84409854119fa) (w 0xdf477a80ad1e82 0x6c63ae8025102a 0x60e77a81831e81 0x15242a6847f1ce9))) (q (q (w 0x260471883cf0796 0x195433289f519fa 0x243440587bf0306 0x6c4487885511ba) (w 0x3d2c7a384f306fa 0x28c6738d1903ea 0x2b419883c10276 0x205409c8b590996)) (q (w 0xa6c29a875d004a 0x7ee7a08ef5052a 0x424659810f063d 0x7ee09c829b03f6) (w 0xa5409082cb1a79 0x19940c142cb8146 0x3bd45ac81ab0596 0x9741df80a30b2e)))))))) (q (q (q (q (q (q (q (w 0x3d040038e850b36 0xefc0fd81390782 0x179c2cd41838996 0x60c09d83c083f7) (w 0x29fa0c1c3bf0536 0x6c43df82e704de 0x2d6426580ad09e6 0x2e243d08025102a)) (q (w 0x16441e0817b0276 0x6c63ae81390306 0x1ad457c818b05d9 0x298c0d88f4b0e02) (w 0x207c119802507ae 0x5ec09d8b890016 0x4e40c185910782 0x6c677a8f411686))) (q (q (w 0xabc0d885331e8d 0x4e47a08a1f103e 0x2f1a09cc2890306 0x60c2fd81390306) (w 0x108a09cc9a3077e 0x11d440f8665060a 0xefc4f883e70556 0x60e77a8f411346)) (q (w 0x3d2c0d8c4f319f9 0x14ec2c1826f8eba 0xec4107826e8597 0xdcc1658da7103e) (w 0x60c056802507c6 0x14ec2cd865d0caa 0x3bd47a084cb0baa 0x214473982c88307)))) (q (q (q (w 0x39a41e9426f8556 0x1734019822d014a 0x9d414186bd09ae 0xabc08a8e27103e) (w 0x9bc1f181830d6a 0x27c409c83f70b36 0x19941df83c100e2 0x3bd47a084cb0baa)) (q (w 0x175433183c10bd6 0x268c7a08ef50996 0x103c04986b28307 0xf02049c65d0bca) (w 0x197426586b30aea 0x1d747a08ef51346 0xb244e4875c8593 0x18ca164cef51e82))) (q (q (w 0x377c6f585e30602 0x26546d542cb8c12 0x10b41a0839485db 0x1cac33c867b07b6) (w 0x86c17182e912e2 0x25b466c86ed12b6 0x41404a8dab11ee 0x11dc3c3898085c7)) (q (w 0x16c00f80d0863f 0x2cd472b8b550796 0x265439283db1816 0x9ac1ea401f8e66) (w 0x16e1ef83410552 0x2cd44ad872b07b6 0x3460828eef07a2 0x1a9c05682a992de))))) (q (q (q (q (w 0xdf44d183b51dea 0x357c16481831e8e 0x218401288150272 0x14e2198c6a11256) (w 0xc9c2a18449093a 0x8ac246871709ee 0xf2c1e7826b0df2 0x1e7c39583db07be)) (q (w 0xf444ad87590ec2 0x58c434801f1dde 0x218449588e70662 0x2b47a0863b0d42) (w 0x3d1c1be89a3076a 0x357c08282c90306 0x8ae01288150272 0x134c20a82e30491))) (q (q (w 0x196c193800101a6 0x1e4438b870309e2 0x1b3437c86f5091a 0x256c39583df04d6) (w 0xf4459a83cb079e 0x2154082825f1dde 0x1e7c3ac817f121a 0x34e1be88dd003e)) (q (w 0x34c0ad83c11345 0x1a9c0568f410c76 0x20544d183b51dea 0xb240c18f47004a) (w 0xaa411581391abe 0xed477a86a7015a 0x60c7a3837d1346 0x205409c8d5f0592)))) (q (q (q (w 0x8ac4868855004a 0x3d2c44287a081a7 0x12cc1ca85771332 0x166c32d85ab07f2) (w 0x1954366864d0f22 0x1e5433f867b04e2 0x3bd4353863b0ece 0xf7c7a080d3043a)) (q (w 0x128c3614139815a 0x16ac2cd86531346 0x1c0c1ad82bb0492 0x87431d86f50d8e) (w 0x102a0c1cf4101a6 0x2b644d183f50952 0xfc43298bad0d42 0x18ec2d585d70b36))) (q (q (w 0x8ae1348f411dea 0x268c1fa8ced06d1 0x287c77a8653175a 0x30ec090425f9e82) (w 0x268c00c83bf19da 0x3d04069821d1dea 0x115430c825f07ee 0xc9c38b87350456)) (q (w 0xbc417289b10f42 0x2140c1826904d6 0x67c0d081010206 0x4e44ad89f30eea) (w 0xf7c1e583cf05c2 0x3d04056863b07b6 0xfea09cc19b02fe 0x15dc58f854111ba)))))) (q (q (q (q (q (w 0x1e8468d8a191e96 0x1954074808d012a 0x68433d81010206 0x256c4b889d5033e) (w 0x4e4395872d0e62 0x3d04069821d015a 0x24ac350890c811b 0x940b48815011a)) (q (w 0x26640008248811b 0x1bd41ca86c70e06 0x10b413883cb079e 0xd741ed83df0b3a) (w 0x25c4367872b0cf2 0x67c1e886ed12b6 0x11a41708e888003 0x1bbc4ad89db0cea))) (q (q (w 0x85c0ab410188ee 0xb7c1a282ff04fa 0x68404280dd05ba 0x103c16581810202) (w 0x104420d85c31e96 0x57c35d85650006 0x3d407d84e709d2 0x166c2d580190002)) (q (w 0x194c32a866507ee 0x784056863b0c9e 0x34c10e8a1f1dea 0x66c0bf83d71e82) (w 0x268c1da8025102a 0x1b0a000c08d09de 0x2364d1819b02fe 0x48414d824f0445)))) (q (q (q (w 0x185c64482db05ba 0x4251808c8203 0x67a080d3043a 0x443086a110a9) (w 0x941be88148003 0x3d2c1c4847c811b 0x190c597867a8207 0x1cb44b886b30caa)) (q (w 0x16fc3d080191332 0x2dbc0c086bd1b4e 0x4867a085690b36 0x8740468ef5015a) (w 0x2c6c081413981a6 0x6417986b50c06 0x1e6c3998a5b07be 0x3d042e986790f3e))) (q (q (w 0x1ad4305881e8207 0x3a2c00c81839dea 0x78405681030302 0x2347a08a1f1dea) (w 0x357c069821d0ad2 0xf1a111c4551346 0x172a115c2250276 0xafc0e0824109c2)) (q (w 0x5ec1e3828900de 0x19ec27781230456 0x1cac396897b12e2 0x1e8439c89990ba2) (w 0x88c5b78da70302 0x194c32a83f50946 0x357c2b481390c9a 0x87405680011346))))) (q (q (q (q (w 0x60468f4101a6 0x48e4d18b590de5 0x268c7a088870ca5 0x88e00c86b28273) (w 0xb9c1ab422b8c86 0x3c40ff87c90493 0x2eb400c8195032e 0xf14144806b0456)) (q (w 0x4e4251878102ee 0x784056886f0f42 0x268c7a080d3043a 0x6020bbc8e91dea) (w 0x1e8414e8ddf01ca 0x8ae49588610d4e 0x1f2430b83011a95 0x97e23b84790302))) (q (q (w 0x1f24134c52f06cd 0x1a84042809d0e92 0xc04121818084d7 0x116c1cb427185c2) (w 0x9c45a9840f0f92 0x9ac01d8411083a 0x140c0af8117008a 0x23a412f898109de)) (q (w 0x1f2212fc24f0d42 0x6046a3845f16d6 0x97c7a588710aca 0x180c32a86650012) (w 0xa541e086b50d66 0x287c0f080ad0456 0x2347a080d3043a 0x5dc0028ef51346)))) (q (q (q (w 0x48c6af86f30d42 0x644d183bf0002 0x5de7a080d3043a 0x1b3c395805b06b9) (w 0x67c1e886ed12b6 0xd1202dc0fb0962 0x2ec0cc82ff01da 0x25e40a840bb83fe)) (q (w 0xf0405d818900fe 0x1e840ff8043077e 0x2d8404280950f7e 0x1fe08b88df0342) (w 0x40433c85d30301 0x2eb4444865508aa 0x87477a85970c9a 0x268c3398f4101a6))) (q (q (w 0x112c28240bb800e 0x1e643fc8b1f09f6 0x1043df8f4b06ce 0x2ec0428033013a) (w 0x25c408b88df1226 0x1d9c37789db0dda 0x256c39583df05c2 0x16c0af801900fe)) (q (w 0x20541da8855121a 0x1bcc77a81770d4e 0x268c00081231abe 0x34c10e8f41143e) (w 0x10604680ad004a 0x1e8407281830301 0x34c10e80190082 0x5dc42a890d1e82))))))) (q (q (q (q (q (q (w 0x40918d5f1346 0x1060568ef50d4e 0x6540ff82490f7d 0xa2442b806b0032) (w 0x4e43d083c50946 0x57c020886f13ca 0x215448688df00b6 0x357c1da86f302ee)) (q (w 0x409189a3102a 0x3bd435380ad011a 0x3d0401280d3043a 0x3d2c6158bf88003) (w 0x389c49d8a1902be 0x641f186b5055e 0x166c32a866504de 0x202c25184bf0c9e))) (q (q (w 0x28ac4f288571abe 0x34c10e8a1f0d4e 0xed401288151e82 0x268c1df83c100e2) (w 0x1060008f471dea 0x3d2c3df8d1f1dcd 0x199423a81fd03f2 0x15a435e8d0d0caa)) (q (w 0x3d2a02dc6731e82 0x3434053865514e2 0x1e1c538406b8d76 0x1ac50c8f4b0032) (w 0x3ec0cf86ed12e2 0xe0402d8d5f11d6 0x16e0388f4102be 0x1ae66b820108e9)))) (q (q (q (w 0x2db423a89611569 0x1fc40fa8b890146 0x1ac361807f8ad2 0x2b4020800700b6) (w 0x3d04069821d143e 0xf041df8025102a 0x268c77a80011e8e 0x1ac03f88ea8083)) (q (w 0x1ad4157893a80b7 0x1994137801907c6 0x1e0425184bf0c9e 0x87450f86a700b6) (w 0xf040388f4101a6 0x16e77a89a3077e 0x29c47138a191e95 0x1bb400c89710d6a))) (q (q (w 0x193c2cd819f0caa 0x357c25184bf01f6 0x874056813b0f02 0x9440a8f4101a6) (w 0x268c1df83c100e2 0x1a8402d815f1dea 0x1ae0008f470082 0x1f247a585030f31)) (q (w 0x357c47582050412 0x60423c811080e3 0x7e47458f4b0f92 0x4f4038856903fa) (w 0xbf41f182831c12 0xabc08a881f049e 0x57c1c083c1015a 0x205402086a100b6))))) (q (q (q (q (w 0x268c1df847500d6 0x87450f80011e8e 0x19947a0802501a6 0x3d0400c86b30d6a) (w 0x6069821d1dea 0x143c750855f1941 0x166c0498a3b17b2 0x1d74518865d07ee)) (q (w 0x287c77a81e10002 0x25bc7a080d3043a 0x3a2c30840019346 0x6435740419b26) (w 0x16e2d485a71266 0x268a035c1430291 0x967a080250666 0x202a038c9f10169))) (q (q (w 0x244203fc7bf038e 0x23e43df89150856 0x2b614788ae811b 0x1f9a05dc6a51049) (w 0x552072c8670a62 0xb4019803901b6 0x2e02016c11709d2 0xa6c35d86ff1d0e)) (q (w 0x54c105805281db 0x2adc125410182aa 0x2eac77a41118386 0x9fc524811c8247) (w 0x172209cc251027a 0x182409885e30772 0xc7a0a1c6bb1bbe 0x60440a83810a06)))) (q (q (q (w 0x640a4c15f0eba 0x50c20741778666 0x48c00c8177173a 0x15a419981110b4a) (w 0xfcc06341119dea 0x159408883fd07ea 0xcdc19981290246 0x1a0c27440c78ad2)) (q (w 0xfcc40780e90223 0x192a0a1c6bb07ea 0x191c34741118222 0x153c1d4811109aa) (w 0x4c435d85c7192e 0x4a40a185a50dc2 0x4462b483370666 0x151425d82e91e8d))) (q (q (w 0x5de43387a10302 0xf8c1f2803f0425 0x16f434286ff02ee 0x6b201fc5d10bbe) (w 0x46c01f8bd10a9e 0x44426c84dd0c96 0x4c40a189ad0c56 0x1aec09480c70dc2)) (q (w 0xccc2d285650ad2 0x14c1e6403f866e 0x44608d8ef4818f 0x18ac04c8a29018d) (w 0xfd426f89ad0a9e 0x2e8c28b81310222 0x48c2b486bb0dc2 0x159401f80030b4a)))))) (q (q (q (q (q (w 0x1ad41598cec818f 0x85c68084291696 0x1bfc04c854f1452 0x15a435d80110c56) (w 0x159400181230032 0x377c4c841118262 0x26b41fe83f31cd6 0x6435d81310222)) (q (w 0x4e4063803f0b4a 0x159435d803f0006 0x4f413f8c76807f 0x94c04c80b2818f) (w 0x31c09881110c56 0x169435d80030536 0x159401f88590ad2 0xdec04d4099866e))) (q (q (w 0x26e470854f118e 0x25420880b708d5 0x1cac04d87a1192e 0x67c377895b13b6) (w 0x18ac14c8a4b01ca 0x21642d286bb0262 0x2643f380fb066e 0xfc4178333112a)) (q (w 0x1da04dc5650ad2 0x1e846d581c3156e 0x1de00c85650ad2 0x1b4c03b829b018d) (w 0x249c1c0835d0e46 0x3c407d809b0dc2 0x225442c80990fce 0x15942b4803f105e)))) (q (q (q (w 0xcdc19983230246 0x6143848134807f 0x3ec40d8dab101a 0x231a03bc82f0fce) (w 0xdcc1bd82e107c6 0x1b3c38683590586 0x3ec03b86ed0dde 0x242c44a87e7012a)) (q (w 0x28246d54077905e 0x90407d81d10646 0xccc40a86bb0b9e 0x95c098807702be) (w 0x107c2e782410b4a 0x222400187a10d76 0x15941918333007e 0xfe2b48d5f0ad2))) (q (q (w 0x3bd403bcde70d69 0x171c2e782790f16 0x1aec01f865309ba 0xfe4d185a50032) (w 0x2664f1837501e5 0x26e71c850b0341 0x2de25183370ca5 0x396003800d0149)) (q (w 0x36607880d906e9 0x3c611d84750785 0xf8c18483850e09 0x1ad454a83e281e7) (w 0x3bd400c8ea08223 0x1f7c66f8c38826b 0x88c77a41399116 0x4f43238000827b))))) (q (q (q (q (w 0x103c0278068827b 0x3482027c2330c12 0x1f5441c87ab0702 0x20bc41a8823107a) (w 0x259c3c28df280d3 0x2dda0a1c98112ca 0x24643f987cf04d2 0x26020a1c0690286)) (q (w 0x36dc0a1895112d6 0x20bc226890a8287 0x2f5c218849282ef 0xfcc31986370c12) (w 0x62622d86b48307 0x6561f98431081e 0xc0a2802d0239 0x3bd402d85650d76))) (q (q (w 0xb632989a30c76 0x1421284030c21 0x248c6658176823b 0x32f41e1815b0286) (w 0x70c0ca802d017e 0xfc09180190aca 0x192c32a8ae1026a 0x36c3d083f306e6)) (q (w 0x18ec77a805b0d76 0xeb2016c5691346 0xa74016800307ce 0xcc20780db08c2) (w 0x60c08e89ad083a 0x48c2b286bb07e6 0x4d431d805b007e 0x180c4d18ae10ca6)))) (q (q (q (w 0x2b8c44a402d9dea 0x8140348cbd0286 0x70c07a815b1b9e 0x2fc14e83c2817f) (w 0xfc4d185650ad2 0x2adc3d0860306e6 0x205205fc135075a 0x2f5c65e8d5f15c6)) (q (w 0x2adc0e180bf0c6e 0x45c6a883ad0f42 0x48c2b486bb0016 0x194c191863b00b6) (w 0x4d44d18ae10caa 0x3d43258ef506e6 0x2b8a05fc02d09d2 0x211c4e680dd058e))) (q (q (w 0x2fc09488590e52 0x3bd402d85650ad2 0x194c19180b70c76 0x3d41b989a315c2) (w 0x4a205fc02d09d2 0x2fc00286ff0006 0xa0435a802d09d2 0x15a413d82750506)) (q (w 0x2dc77a80190aca 0x268c09e8ae10466 0x268c05b88a0805b 0x37600880ec817f) (w 0x15940018117017e 0x268c09e8ae1007e 0x13c294861081db 0x8cc14e83c31b9e))))))))) (q (q (q (q (q (q (q (q (w 0xf8c16e82870d6a 0x16c00c85650d76 0xfc09a863b1dea 0x48c06c84e3005a) (w 0xbc01a800b000a 0x2b8407681290052 0x15a44d180b7027a 0x70c0a48f4a809f)) (q (w 0x118418e8319022f 0x18bc222840f07d2 0x16c09185650d76 0x1ad401f81350c76) (w 0x32c20a1c0191dea 0x1a465e8a4f0292 0x2adc188830f0386 0x3bd400c85650286))) (q (q (w 0x3d401f81350466 0xa4017800b09c6 0x2dc57080ed0252 0x13c13f82e11346) (w 0xa62b4813d0f42 0x3674034c1490165 0xc0417f81850432 0xbc027802909ae)) (q (w 0x3b406c8129006a 0x48c00c85650ad2 0x2dc31d8ef500b6 0x268c09e8ae10466) (w 0x65c0344029826a 0xb7c17f83bd030a 0x118401c80331cf2 0x8cc08e8611135a)))) (q (q (q (w 0xd635a86bb07e6 0xc0420785ef0305 0xf8a027c3f30c12 0x13c01a406999ca) (w 0x15942b486bb0d6a 0x18ec77a805b0032 0x4d44d18ae10ca6 0x4f401484e9007e)) (q (w 0x209a01ac12301b2 0x22ec6af40b38272 0x11640af824b102a 0xc4408b40d99e96) (w 0x1e8406c8ab707c6 0x642b28569006a 0x2b8432983231dea 0x4f401681351346))) (q (q (w 0xdf46db8242806b 0x3d2c3ae88150302 0xb8417f80ed9e8e 0xcc6cd82dd0386) (w 0x13c08e89ad0072 0x2b8411980190d6a 0xc03486bb007e 0x13a41f98565006a)) (q (w 0x4f4329802d0052 0x16c4d180b7026a 0xa6091863b1dea 0xb60be88eb01b9) (w 0x85c0a7837301ed 0xec4bc809d0c12 0x2fc0058045049e 0x18ec02d8565057a))))) (q (q (q (q (w 0x195426c84db09de 0x6477a86b5026a 0xa6c091864b0132 0x1354570802d0786) (w 0x15a401f80b70052 0x24ec6f840359346 0xb8407640398466 0x51c0cb404f9352)) (q (w 0x13c5c08287077a 0x27430484610be6 0x114127803b12f2 0xd45dd80bf0016) (w 0x15942b485150072 0x18ec02d86a7007e 0x194c26c84db026a 0x1ad401484d515c2))) (q (q (w 0x1aec4d180191dea 0x18441808a58806b 0x1aec01a852b0806 0x8cc09a81230aca) (w 0x6477a86b50052 0x1aec52c8610806b 0x6477a86b50466 0xd4001852b0806)) (q (w 0xa42b281350246 0x1a61198610809f 0x13c034831101b1 0xc3d0852b0806) (w 0x2b8419186b5006a 0x15a401484d50ca6 0x3bd409180190aca 0xefa014c1351346)))) (q (q (q (w 0x31d40984035868a 0xf8c06c4035806a 0xc8c19983af0f42 0xd600180350002) (w 0xccc35a82b3027d 0xd405a8077052a 0x16c4d181350052 0x1aec31d803f1dea)) (q (w 0xa600c85650ad2 0x352a01ac475077d 0x18c201fc2ff0d76 0x13e35d863504fe) (w 0x207a02dc37d063d 0x191440f40698646 0x191435940998d66 0x6477a80b58002))) (q (q (w 0x6405a40b78052 0xcbc00040298052 0x2dc61d8073016b 0xc0437540738032) (w 0x2fe3598ef4816f 0x3bd43ca878714f1 0x3d040008333102a 0x191c05f40d99346)) (q (w 0x1f1a05fcf410002 0x6046d382f30206 0x1ad41ef86091532 0x195433d879f0e66) (w 0x3d1c09080bf0c96 0x3ec6af838903fa 0x70c06c89f306ba 0x13bc19780290646)))))) (q (q (q (q (q (w 0x14440af83810a0e 0x3d040008333102a 0x1434287875d1346 0x37603d8aa71dea) (w 0x2a9c06e81890b19 0xcbc014807b0a1a 0x268c7a080011dea 0x3b600c8f4081bb)) (q (w 0x40e77a80f78d6a 0x13942188745081d 0x2fc19780290b12 0x3b42c4810308b6) (w 0x3bd4014807b01ba 0x3d044d18001065e 0x23c453240dd909a 0x1aca08bc2470207))) (q (q (w 0x56c647411d8c8e 0x357c6d5819f0f42 0x1e54538815f172a 0x1ec39189f30da6) (w 0x19545958333102a 0x1d7420d859b0c96 0x3d427284351476 0xcbc77a802909ce)) (q (w 0x3d2c7a089a30002 0x189c30d412181ba 0x3d1c35e804107c6 0xccc40a837306fa) (w 0x1064d18f410002 0x72c3d0886f0de5 0x34dc2b88d5f03de 0x276c3ca81c30cf6)))) (q (q (q (w 0xd7439089f30242 0x1d7432a86b50082 0x10d42cd8a3b0c96 0xccc40a83230836) (w 0x2cac11380dd1e96 0x139c07a833700f6 0xa405f84e50822 0x268c000832f1dea)) (q (w 0x2a8c2cd41219e82 0x1394090840f1756 0x3bd4014807b017e 0x3d044d18001065e) (w 0xa419440bf909a 0x268c000832f1dea 0xe8408841219e82 0x2c2c5388f4702be))) (q (q (w 0x1c844f98a5b0f2a 0x268c0008333102a 0x19547a08ea10eba 0x3bd435a86030d66) (w 0x1064176412388ee 0x36c45ca878d1abe 0x3d1c0af8af70222 0xd741b9837d0702)) (q (w 0x369c3d084770246 0x60409880f50242 0x191c304860f09ce 0x3a8435986b50eba) (w 0xa419180bf0806 0xccc40a832f1dea 0x21344d18f410002 0x357a05fc0dd1e96))))) (q (q (q (q (w 0x70c03281d71cfe 0x1967a3807b1346 0x2fe7a08019017d 0xcbc77a80290d79) (w 0x4864d18f410002 0x3bd402d8ea10eb9 0x268c0008333102a 0x2fc2778f410032)) (q (w 0x52202dc0dd1e96 0x44432e83e70296 0x16c7a386b319ca 0x3bd467d876b14b6) (w 0xccc197833700f6 0x13bc42689a30002 0x11dc7a08019017e 0x3747a586170302))) (q (q (w 0x19467283e68247 0xcdc03d81230386 0x41978ef50052 0x3d2c4268f411346) (w 0xe8455b412381ba 0x1acc098865d07ca 0x3bd40e1806513d6 0x3d040008333065e)) (q (w 0x4c2094c84d1346 0x27ac1f283e704f6 0x52430a8102826b 0x1e8412380bf0296) (w 0x4a419988150246 0xcbc01480dd1e96 0x4840008ea11346 0x40e7a08ef50032)))) (q (q (q (w 0x11dc67d876d0221 0x40c1f186270302 0x2fc277884d026a 0xa406e8f4b0252) (w 0x1ad44d18001065e 0x3d0400c8ef50242 0xccc08b88148207 0x45e4d18f410002)) (q (w 0x60402d81031e8d 0x1e84094811716de 0x3bd401480190246 0x3d044d18001065e) (w 0x40e09080dd1e96 0xa47a3806500b5 0x268c000832f1dea 0x16e06e8f4b1e82))) (q (q (w 0x1dac0a58a5b0221 0x3a8409a857b0292 0x16c00c84770252 0x3bd401483330302) (w 0x3d044d18001065e 0x13bc06e8f4b109a 0x27cc06c405b817e 0x25e4020815f06b6)) (q (w 0x126c35a875d0c12 0xccc40a832300f6 0x40c05f84ef109a 0xa402d80190c2a) (w 0x268c000832f1dea 0x27cc5c340419e82 0x3ba088c9b106fa 0x3d1c088875d0a26))))))) (q (q (q (q (q (q (w 0x34e45d580190082 0x205477a832300b6 0x268c7a080010666 0x1af408180bf09de) (w 0x41978ef50052 0x44a00ccf411346 0x352014c7230822 0x3fc3f5404180a2)) (q (w 0x16e59984cf1136 0x203446381df0f81 0x28c01d40bf820e 0x1d5c5e140ef821e) (w 0x7a472f80ac8207 0x151a056c7630e7e 0x41e2bb857b08e6 0x446066829d1645))) (q (q (w 0xf0a089cdfd10fd 0x122c37e412185aa 0x97416f41238ab2 0x121424784088253) (w 0x4d65b5838d154e 0x156c2318ac31549 0x20a441087648273 0x4f60058011002a)) (q (w 0xe8457c804113d1 0x154c2ad8235046e 0xde444e41438aae 0x51644f87ff0f66) (w 0x20b20a3c2b31e85 0x27aa0a4c89302c2 0x1041ec414b841e 0x174401e88488083)))) (q (q (q (w 0x276c65580af0e16 0xbcc23d8a5b0dbe 0x6845fb87d0807b 0x3d0401e86ef0346) (w 0x22417981b9115a 0x13240a3860c815f 0x56c10f8acb0a46 0x68c0d080f50fa2)) (q (w 0x154c2ad86bb0136 0x20b42bf85830b02 0x237c48785650ace 0x28a407586c282c3) (w 0x3d020bbc0d502b2 0x1ab4305840b0bc2 0x5dc02884430c62 0x6e41ef88ad06e6))) (q (q (w 0x245404486bb05c2 0x202c4628669015e 0x2d047a04183905a 0xe3c31a859b0d5a) (w 0x5844ad872b0306 0x1aec04480af122a 0x160c2c085530aca 0x2314405882d0afe)) (q (w 0x27a42b3855b0cd2 0x1b42057c8df121e 0x2ebc06180c50c16 0xf240bb88ac8307) (w 0x6161ef83dd06e6 0x256c395818305c2 0x155c2a986bb02c2 0x202c2bf85830b02))))) (q (q (q (q (w 0x159c2ad8669118a 0x27a405787bf009a 0x202a0b0c8df121e 0x61633488c5030a) (w 0x87c29183990e39 0x3d43e8815b02ae 0x243c04d81a30342 0x3541b9861c8137)) (q (w 0x20c11782391c5e 0x31443e806709fa 0x61417082e90186 0x245404d895b0e56) (w 0x155c2a9856502c2 0x20b42bf85830b02 0x159c2ad8669118a 0x27a405787bf009a))) (q (q (w 0x3d0204dc8df121e 0xc1c17f840b0d56 0x2f4061887d0562 0x13404d8085012a) (w 0x237c4f480af0f7e 0x160c2c0882d121e 0xd3c0a8409b8ace 0x156c33b40af82ae)) (q (w 0x6167a2809a82c3 0x4a0cac55b0de5 0x2bc2fa82b104f6 0x3d405e80c302ae) (w 0x72463d819f010a 0x3d040a6819502c6 0x16042a9855b0aca 0x256c04d857f0b06)))) (q (q (q (w 0x159c6af4185830a 0x298a0c2c185032b 0x2d0c0cbc0d51646 0x20c2b98239055a) (w 0x66606180c500ce 0x8e40a382ab032d 0xcec13d8040832f 0x6b637186c28083)) (q (w 0x65c02080af065e 0x154c2ad8f410332 0x15fc2c185810aae 0x159c6ac85651066) (w 0x220a0ccc5671ac2 0x6041dd899919da 0x1bcc0e486230d42 0x2c404181831e8e))) (q (q (w 0x155c2ad86bb00ce 0x1402033c5830b02 0x58c040880114d2 0xefa058c27b02b6) (w 0x2a20c1c3c301c2 0x6c003800d05f2 0x19da00dc0af0bea 0x19b20c1c3450306)) (q (w 0xe2c1a48a0b0782 0x9ec00d802f0306 0x60e3278f408037 0x3d1c0dcc1c907bd) (w 0x19c06282e10036 0x16042a9855b0aca 0x26c2b3857f0b06 0xff40cc81850e56)))))) (q (q (q (q (q (w 0x4ca0e5c373080e 0x3400785f50716 0x9ec1588599000a 0x159c0e580bd0186) (w 0x155c2a9855b0aca 0x101c2bf85830b02 0x3ac2528182801f 0x56406a83531452)) (q (w 0x154c2ad8565001e 0x312007c57f0b06 0x4404180a9059a 0x8f409989e906d6) (w 0x28a4075802f0472 0x159c0ac815701aa 0x155c2a9855b0aca 0x20e2bf85830b02))) (q (q (w 0x27a400d81b91181 0x160c2a9855b0aca 0x1cac04d85670afe 0x20c1b98199030a) (w 0x232a00dc2e1001e 0xb8400d88110372 0x6640c2872b0ab6 0x6e007808306e6)) (q (w 0x6c062802100cd 0x160c2c0808306e6 0x6640c2872b0136 0x1a74499401b801e) (w 0x166400889e9029a 0x3c00d80bd0186 0x16042ab855b0aca 0xc82007c09b0b06)))) (q (q (q (w 0x6e11b823b0a36 0x5dc45b803d0f69 0x6e41ee83730792 0x31ec377895b0e56) (w 0xf40448446807b 0xb842bf85830aa6 0x156c018802113d2 0x3c00d85670136)) (q (w 0x26c7a286bb0b02 0xf240bb83ba807b 0x1cac0dc83dd06e6 0x2342033cc7b12b6) (w 0xf741b983c902ee 0x67c4ad872b0372 0xbec1b480af01ea 0x19c65e87a10602))) (q (q (w 0x154c0b1803d1e8a 0xc404d857f0b06 0x6c170855b0ace 0xf635d8581001e) (w 0xf7c1b981770cd9 0x10407a80ae80cf 0x3d040b0816b032e 0x15fc2c1855312b6)) (q (w 0x27a42b285670062 0x1aec2c0801b100e 0x1062ad800f0f52 0x200c020872b00cd) (w 0x15fc2c18553007a 0x156c2b380310136 0xeaa01ec00f05c2 0xd241b28cf30876))))) (q (q (q (q (w 0x31e2020c1ad04f6 0x10405785f5068a 0xf46b0817704f6 0x156c2b386bb0036) (w 0x15fc2c185810aa6 0x62c1e0401b801e 0xf60a880af1452 0x1e844f9872b14bd)) (q (w 0x4cc4118d5106ba 0x1b8c0d6832306ca 0x209c35d803d01ea 0x1eac018817706e6) (w 0x160c2a985651ac2 0x156c2b3800f0afe 0xa0c19d40418036 0x18d431b860b076e))) (q (q (w 0xf7c52f8a9b0f8a 0x1e841b980310d76 0x3d0456587fe80cf 0x684404810502b6) (w 0x1cac4ad8c7b0346 0x1e8465e8f4500ce 0x159c01885810aca 0x373c38a40678ab6)) (q (w 0xa6c0bb89f1007a 0x19c16e82db052a 0x6c02089a302ee 0x15fc2c185530d76) (w 0x156c2b3800f0136 0x5dc1b283c68037 0x294036806f1346 0x3942fa802f0266)))) (q (q (q (w 0x156c2b2800f0036 0x159c2bf85830aa6 0x58c0408800801f 0x230446589e88037) (w 0x204440389e8805f 0x844f4403d8ab6 0x862c086bb0a36 0x10604d86a50775)) (q (w 0x356401781c90079 0x1be2ad8031009a 0x8ec0a6869d19c1 0x23d2040c565047a) (w 0x1cbc792857d0756 0xf0c1e08a290182 0xfdc008801502fa 0x12c021808113d2))) (q (q (w 0x160c2a9855b0aca 0x26c00780410afe 0x276c21540438ace 0x8437788e50bb2) (w 0xa145b08089101e 0x5446d8053002e 0x159435d800b0022 0xf40b185570aa6)) (q (w 0x20200bc5671ab2 0x10c00b89e9046e 0x159c007806f0136 0x8c4117833a802f) (w 0x38040c58c328043 0x19c08a84410d22 0x1b8c7178c79062e 0x15fc2c185570676)))))))) (q (q (q (q (w 0x8402684430136 0xff42038051008e 0x156c0078041002e 0x15d40c140438ace) (w 0x1b8c0a983c106a2 0x8402180eb065a 0x15fc2c1855b0aca 0x101c1fe85670082)) (q (w 0x3c00b804700a2 0xd2409984408043 0x8e43618a291bda 0x11041b681328087) (w 0x10c19d8299098a 0x160c1fe8047001a 0x1442b285530aae 0x10400b84070ab6))) (q (q (w 0x19a025c567001e 0xe645098b231c2e 0x1341fe809b0d76 0x156c028833b008e) (w 0x159c0208017080e 0x28ec1d54053801e 0xa6402580530e76 0x8400680430676)) (q (w 0x155c2a9855b0aca 0x159c020857f0b06 0x110c028840707fa 0x6540078017008e) (w 0x41408b8a4e801f 0x32f42e6881505c2 0x1c443d0826107ce 0x8742c185670d76)))) (q (q (q (w 0x5e0558565004a 0x5c34583d907d5 0x3a942ad85650ace 0x5e0238437001e) (w 0x4c1cd81330be9 0x11ec0c04013804a 0x1044009896116a6 0x159c00b83e5088a)) (q (w 0x16042a9855b0aca 0x3c0a18ea50afe 0x60200bc9e90b06 0xb843778a5b198a) (w 0x4c4b083e716c2 0x5c2e8844307ca 0x154c2ad85650ace 0x3c0a18ea50afe))) (q (q (w 0xd200bc9e90b06 0x1a9466c87b50646 0x1e843df87b3197a 0xdcc009871118de) (w 0x4e012821d07ca 0x173447b82470f8d 0x13b43d0826106e6 0x1ecc13b81050e22)) (q (w 0x110c0268047086e 0x159c35d80170026 0x3a942bf85530ab6 0x50c2b28025043a) (w 0x4e4f48583001e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,123160269013145),(4,1026919682631073927),(7,9335065933823570608281),(9,42041460313228020508638860557873831962),(12,215),(13,6862900449929091866651),(14,68623707732133950399835851584589807650),(15,589388002770738417019819339684221330645021),(17,8412557569709867106472),(18,183),(20,1400728891425480726),(22,4665506386621402947154023678173330),(23,9335065932722649694272),(24,864778000343892001),(27,1116971880478400527),(28,7121285481800815288444),(30,1139534415615557660),(31,1004398935513636999),(36,4868332963676597042799325387784328),(39,1085497267535347881),(43,4056972195766900522854823616430215),(45,103371643899063401802555474),(46,9335137991416534663313),(47,123323051700608133906350132),(48,16624574905800796888285198),(49,15237722252793272983594),(50,122058676379681),(52,102816015548467),(53,1504328733740892174),(56,1139513522142937256),(57,16309280983),(58,1085497266528452713),(59,1139531664554606765),(60,102815747006621),(61,195),(63,702640712747065375),(64,1031448024692621403),(70,100954161410922488376541198),(71,31131906138136776894832665),(72,711654512695713825),(73,626472924476840515309997293762),(76,76473524230683192385192108),(83,1139534415682609309),(86,1008911882130751521),(88,564556577264149638555650744347),(89,3894673301833598573055361465835552),(90,16308986037),(91,8892357563211104788655),(92,1121530463137374361),(93,102265185329182),(95,1008911880117420065),(99,1040455770481967273),(100,6957173539756478022558477596229657),(101,614090803558139192279955792038),(102,133603213631627),(103,8855504605810728960144),(104,1382782329712339964563768907027334258929926170),(105,1458263),(107,8892357570357997478059),(108,1855604000876593177),(109,589328374371474593181169139854),(110,1843415),(112,806231205188165775),(114,86871284777103),(115,76473745663674068514472104),(116,16376553667),(118,1810647),(119,59848285179034902077702279),(120,7121285484549862850714),(121,8855446067812337295441),(123,16980476119),(124,131957436235823),(126,1085468127255666827),(128,4381495708741934918596408827347078),(129,1932100870897066006),(131,1010265462141132823407404531744),(134,614086269754220192650973413528),(136,1094477526070575276),(137,8965991420967238688925),(139,15435423783),(140,963870386419859479),(141,1139547611231699154),(142,1139544311153189043),(143,9335174031211086225629),(144,1076463127024058511),(145,616563056637872149712663191697),(146,4665484102188652763256395961466894),(147,1094507216642728117),(148,8781690606818346254471),(149,9150548933144977547322),(150,963870386419859607),(151,963870386017198219),(152,1026919683100868776),(154,564568668182809477555370041489),(155,134156727894237),(156,42041805121619527322596703317399937169),(157,842260551895695494),(158,878288799226003489),(159,71939572589096243238879400),(160,616566079062971041391935086764),(161,626465670110090427011580559513),(162,72542264494361293573505055),(163,139104932470957),(164,3691789771676956317024731282014237),(165,9335065932172423962777),(166,16309330134),(174,76473708774696118665003160),(175,1245208),(178,10552375365456609140758),(179,702640708787593232),(180,59),(181,1288047087694561297),(182,14206428078128464511811598),(184,999886538987937931),(186,10551830369978246414353),(192,1966192),(193,16376283314),(196,139102986576077),(197,121508115734677),(199,8707705472689995358348),(200,123314123386405014953541657),(201,963870386016215063),(202,15101321246),(214,842270997457633431),(216,36574286124867380379582496),(223,31133418919791600020480025),(236,711654513233231905),(238,4888650041949021116283637539930272),(243,1008911879848984609),(247,1504246260704862239),(248,1026926830463213725),(253,136904835883177),(266,106114483216529),(270,1753174),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(278,873791246241448070),(279,873793445264703622),(287,107214464712872),(300,1085463729074946190),(305,1035927981531660455),(306,1117019159478853703),(307,71939572589095693147291782),(310,4169256925422543880209),(325,58034896418080613427060769),(326,14508844018487257410486286),(328,15237447501882203758617),(329,11437823592292419944470),(331,72844938756707060769087634),(334,95669055742090),(335,102266259726474),(336,34155733468816078933450784),(338,12483428368),(339,8191196629278802469009),(348,8302034749395301539980),(350,1008911880251736097),(354,14508844018487257410486289),(359,1121528813870252208),(361,869290946692645017),(364,626472924476817982466171535513),(375,58035339139943329654644769),(378,4564091871487704361947860422541448),(385,4169401058205423108110),(396,4868293345967603203088656224075916),(402,60147306544628731920924694),(410,11142342353119804121105),(412,13087752374),(414,58035339135439730027274273),(415,1139540462124204226),(418,1026919682966642856),(419,12550856883),(433,102816619511962),(439,564568668182777957857818312857),(449,5030624433294504206967720870740120),(451,1116992773347090489),(456,1040455772025512102),(457,72846193360510994301034649),(465,71939498824640145560690827),(472,1116994424628682904),(475,102816753819822),(488,16926990787607296603275286),(492,8966144558197707735208),(502,8855450571410420662287),(503,188030850195478),(512,1085468127255675049),(518,8486466127797655748697),(528,126458200129735),(531,517519691585273118271856623762),(535,1085497268072218825),(537,7416487435122425118868),(540,436899197472727065),(541,76473745411448850015985837),(551,247615514129579596624601300998),(552,8966135554849025515698),(553,136905372786883),(554,1884262),(555,7158178958401818673286),(556,1116998272919207993),(568,15053052125886106181698),(570,1026926829993549984),(574,1179664),(576,911230263720727431077590990865),(577,8892357587952331268290),(578,8412728724089973784721),(588,139104597442732),(589,139104932995265),(591,9187577554025263595719),(592,1085497268139065425),(594,117661972979858),(595,107212048482320),(598,12986944724889504055321),(599,15033909344),(603,36574286196931021798826006),(607,133605830647955),(611,8855148803289835233310),(614,337595668729131504088866364965738403586062),(619,68916999835184433292689550),(629,73450139590326567721721994),(639,8191142586083341181063),(644,72846562074686396581355654),(654,106114214764697),(656,76472970819354881825120401),(659,75264635291046463315312792),(667,15200626059232449781792),(670,299610809352780439751368302624),(671,1085494517749383337),(674,138553498763357),(679,8781523983528879317165),(682,1004408831453962393),(689,86744597003439445391958033),(695,34154552733070276901994527),(698,121510397894811),(702,1094498968627798197),(712,122607224742041),(714,1080969473349263407),(717,1884387),(719,1657386792527601681),(727,139104932987061),(728,1139540460647653546),(731,12359863518272464486432),(733,11142545068429752524842),(746,9335151513211137122482),(749,9335146993666779160754),(750,1139544310750339253),(752,9003105604190109917365),(758,1080963428250927248),(762,534854175943384603354314457224),(763,74962293209714411527602344),(764,1117024664621220008),(770,13577366650333239574576),(771,86446092128651533319618574),(776,131957301805228),(777,4665429632826924035383116312084502),(783,8356949515742184425547805761994777),(784,139104597442731),(788,8264843986837359870045),(798,9335169527061635604652),(800,20106906128769766346185588702034739225),(812,1008885488482263073),(820,864778000343449633),(821,1008911880251326497),(823,16913186902),(824,864778000343957537),(832,13023865240132715405329),(836,1008911879848673313),(841,34155733468806181718056982),(844,123708011577489),(847,702640713217318928),(849,76473708761184222754242733),(852,1139544312495120556),(860,9335151511562608091308),(863,8782877617357913024864466516492302),(864,1860017436120989718),(866,9150269686871960772624),(868,1085463728873529489),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(873,3514655),(874,9335065933272942092441),(875,36572404367797585294180384),(876,54103894832584708849975328),(877,1008911880251195425),(878,7121285480150742540412),(882,2398324455051618361358),(884,8892344075503443116185),(889,1277980),(891,1008911880251703329),(893,76473745668175471400386712),(895,1004405532986228875),(896,139103322087597),(899,131956428898385),(902,3481903),(905,819734300642762767),(906,68915671633577930871070874),(908,215418191336774992334095114254),(909,12617969311017995788313),(910,9335169496821240537242),(911,2548015),(914,3547447),(915,12618009843414642122777),(921,3547457),(926,4888650042855826120924456008679593),(927,12483493912),(928,8929305125891811532982),(929,12987503189936136970272),(930,139104530211029),(931,3383631),(937,3449175),(939,3514711),(942,2031736),(943,34156139337732941200875552),(945,12886425664),(953,497712046973484638866670493838),(954,3383655),(955,3449191),(956,3481959),(959,1121515067424448672),(964,16040878255),(971,3088737),(976,1425454),(978,100616656593031),(1000,963870381855465495),(1003,9298023790048297885727),(1006,123160135016604),(1012,2398328957001978265617),(1020,1504255606821888014),(1021,7896026202252887867535),(1026,648567828726947869),(1031,130857454854339),(1034,1490998),(1039,102816284000428),(1062,229),(1064,97318457401482),(1065,1139532215182966941),(1068,1008886590141939808),(1069,8486322008206566809616),(1071,6899884011172933025930),(1073,67),(1074,8966144543353965183130),(1079,8965991420966634496134),(1087,8965991420967171367046),(1096,10551785333982039891993),(1100,614076596982460083579682824349),(1109,7158178969948368552070),(1117,16926990841658738536079385),(1137,133605831188693),(1141,86871888846983),(1154,9335079442970366541992),(1170,139101979648157),(1181,7121285487298574753916),(1197,3383583),(1200,132504104575136),(1206,19647110820264355939139598),(1208,3449209),(1213,3383599),(1216,36574286124865180886564896),(1217,12986944725439260139551),(1220,3088695),(1222,8855148803293056737310),(1223,100617260703894),(1225,36574286124867380446887992),(1226,3547423),(1228,11806425149669892284448),(1230,130304678666394),(1233,186),(1236,1008911880251637793),(1237,106393368057717874364260432),(1238,8965991420966902775942),(1240,11437526296992653131814),(1248,10551974489564368805902),(1249,837771247731761298),(1250,139104596893867),(1252,1139547611231568050),(1254,9334921798841869369497),(1258,3514721),(1260,1080949679992332315),(1261,3481935),(1265,134702188167317),(1268,9335079445721964413122),(1269,1139531664957218976),(1272,2072805),(1273,3383607),(1276,1544765462205054998),(1278,16980418780),(1280,26599578080272879938953242),(1281,3383639),(1282,3088727),(1283,2547999),(1286,29319845722928921377816598),(1287,9150593972441799458873),(1288,255042247670697459528776204305),(1290,8191196629828960985235),(1291,1139547611231617208),(1300,116560246309013),(1304,1139547611231699122),(1309,1139547611231748312),(1311,1085494517078286505),(1314,26599578080260235488075790),(1316,130857387450534),(1324,1085498366644265136),(1325,3481969),(1335,106114684543121),(1337,455616342022563348727372857480),(1340,13872496542762075086873),(1341,13208332681419566800943),(1342,72846562344933164576014480),(1345,279794095952431733781381193750),(1353,8264825944947636494359),(1364,9187505493132019597506),(1366,13872496542762007986201),(1371,9150454355355659141272),(1375,1094477526070509718),(1377,1013431976714641568),(1379,12987016787981636993041),(1381,133603213631642),(1383,1013412731167121555),(1385,136905573990569),(1386,19647110851799450076315670),(1387,6715398548333900587023),(1392,1094498968359362743),(1393,16926990841650492131688462),(1401,29319698144468883111936022),(1404,8412728726838417309849),(1407,1292586425275514912),(1418,1396214294534086678),(1419,1292563883072307222),(1430,67103352702715123545047175),(1434,10551929453568162258970),(1436,10588976081698453446681),(1440,1099011914909532372),(1441,139104933011692),(1450,11437373169657520209951),(1452,102816283877533),(1455,1076448282543308939),(1461,1013431975707648145),(1462,95669055742095),(1463,16175128798),(1469,26599578134303431016529945),(1472,8781523980229606236330),(1473,36573216146123571549315086),(1474,13873091075089707499576),(1475,15201256648396795215928),(1476,999886538719502471),(1484,626470506366937860168909824145),(1485,12323244746403310125070),(1488,132504104468625),(1490,1085498367919333552),(1499,1950157048700657686),(1500,1139544311555645621),(1504,123616354638624696635285538),(1506,97318457401499),(1518,9187505488733100589209),(1521,139104932823221),(1523,1089973926376145066),(1532,10551785325185745502233),(1534,139104597450925),(1538,34156139337730741036646417),(1541,10551929453568162258958),(1547,1117015867454570701),(1548,106114684543133),(1549,1094477525197996179),(1550,9150404794861318774800),(1555,9335169527061635563692),(1561,8965991420965225054342),(1564,16926990841650492131713038),(1565,139104530170037),(1588,133603213615274),(1590,106115020095641),(1591,106114483224721),(1592,133603213394067),(1596,12550750355),(1604,9335169526511208620205),(1611,71939609680754869359984774),(1619,132504104665261),(1624,8486511180284925698087),(1630,86871082655759),(1631,16913006656),(1632,16913268832),(1635,16913399920),(1641,4665404864956612240083669139841038),(1642,16912924726),(1644,26296202859679909463449614),(1645,16912728094),(1647,864777994169081871),(1651,8191142586633432539271),(1654,8781523980229606236333),(1655,1035914781552861214),(1657,810742502202261534),(1659,824256600088977543),(1666,1071958427885191337),(1667,121510397894802),(1674,102816082665626),(1675,8264857502583775559738),(1676,1013397337601654926),(1685,788217355763310608),(1691,999901932352168075),(1692,16175194339),(1693,31133418919791602235080726),(1695,1139542659536691372),(1701,8781442908838773792903),(1703,12323136660012253036558),(1704,1071953480082710663),(1705,1121528814205984944),(1711,1294366),(1715,16175194158),(1724,70124486651089690659840030),(1728,9150404799260976144438),(1729,74959009283906837427200087),(1731,1117015867252736089),(1737,106115221545133),(1746,12322888965331752443921),(1747,15503966383),(1749,1288055334098952214),(1752,106114214731921),(1753,9150454355355390812312),(1757,1135033558256771143),(1759,1094475325906346131),(1761,7084252339176946802713),(1775,139104395952301),(1781,124806650757288),(1785,13872496542763753201720),(1800,279800745413397015364444094489),(1809,1612345298024849446),(1810,1013416030842986649),(1814,824254950418882710),(1815,102816082665619),(1819,85765866643483),(1825,1139547611231748280),(1833,9150620988537844391975),(1835,11437373169657520111647),(1838,1771099121151472033814),(1844,123708011569297),(1845,138555110088899),(1847,1099011913835569335),(1854,6457081089160232771719),(1855,8191228169869826711709),(1856,117661771554950),(1858,1094498968627724434),(1861,16175055023),(1872,139104933011676),(1874,123708011618457),(1880,139104530170069),(1896,16913465464),(1905,1071984270166507591),(1906,10588822942266880737311),(1911,26296202859679909463449626),(1914,252),(1920,12987052816778924843040),(1921,102816216883354),(1923,871584749912597875665628561425),(1926,16912678936),(1929,3691789782859409328379071029248014),(1932,10551929449170115747865),(1938,9335174031210079502548),(1952,242),(1953,16980582636),(1955,1572928),(1957,1835104),(1960,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e71b801b1159 0x56c00b80f100e1 0x4c040890e8037 0x156c2b381430036) (w 0x1ec0078ea50b06 0x31bc6d8823e8027 0x1c44d1401b827a 0x3a94009801b0286)) (q (w 0x159c2ad8583001e 0x1f240e388128037 0x84350807e8043 0x156c009801b18de) (w 0x159c6af800f0b06 0xf9c0a38ab6801f 0x2ada009c0250472 0x94679801b8efe))) (q (q (w 0x3d042ea80ba8043 0x841f2834906a2 0x7145bd4021905a 0x1a9439f88010256) (w 0x3d0432785d5092e 0x4c010821d0162 0x159c2ad857f001e 0xd441a483e7047a)) (q (w 0x15942c183e5073a 0x125c59c8164806b 0x10610e864f0baa 0x22b41e0815b0c81) (w 0x71402089170292 0x202c44989190fca 0xe741a48351006a 0x46410e83e506e6)))) (q (q (q (w 0x3c0098021004a 0x15942ad85830afe 0x6c1ec40218ace 0x4c0108025029a) (w 0x15942c1857f001e 0x345400b40139e82 0x324268401782b6 0x4643ea882b09f2)) (q (w 0x2ab40af401b9046 0x20543ae801f0f3e 0x19c44318f470de6 0x3c9432a8333076a) (w 0x18ec2ad8b4108a2 0x4c2b38f41032a 0x7e2b28553001e 0x3bbc45d80170f41))) (q (q (w 0x440a815f0646 0x1c7406684ea802f 0x19c41d980170043 0x5c2f28a3a802f) (w 0x15fc2ad801f0b36 0x6541ec807b13d2 0x53400780130ace 0x116200bc5651e82)) (q (w 0x7e1b98a170042 0x15fc00f80170439 0x5341ec8013001e 0x27a200bcf410aca) (w 0x5c4d1401f8bca 0x8632e8ad2802f 0x95425280df157d 0xc8c00040359cde))))) (q (q (q (q (w 0x10e40a8eef0083 0x5c023c2330931 0xc8c26680b28097 0xc4c3d0881f197a) (w 0x12c39e82e10602 0x2d042cd803508b2 0x155c2a986bb01d2 0x3c2b380130ce2)) (q (w 0x6542b2814d0ab6 0x5c01089a30466 0x59a01ac57f1e82 0x1e8414d822d007e) (w 0xa247a3826d0ade 0x56c4ec8c710786 0x46422c807b0086 0xdc2021c671043a))) (q (q (w 0xccc08881ad049a 0xd4356804f0086 0x156c2b285671346 0x654009800f0b02) (w 0x3d0400b80210466 0x19942f0400f8afe 0x268c00785651e82 0x4e31d8f40801f)) (q (w 0x36ca00bc6090e79 0x1ad4012814b0566 0xc4429f4035801e 0x12e0128ab68087) (w 0x3c61d82091d42 0x13e01080e6809b 0x8e4fe89050045 0x2f8c4fe804f1e81)))) (q (q (q (w 0x1a1c359404f801e 0x24c2cd4051801e 0x197479280e91c86 0x3d0400789fd0aca) (w 0x13e02780510a32 0xbf426b827507c5 0x14604280950f42 0x1bfc19180e510bd)) (q (w 0xdcc13a8ae309ae 0xbf402681d907c6 0x27f43538e690072 0x3d0435986650046) (w 0x4142b3800f1346 0x1a6201cc565043a 0x45c72e4053861e 0x9cc1f285c90386))) (q (q (w 0x1aec170827b04fe 0x19e2b2821d020a 0x1340ec837315c5 0xc8c0338e2507c6) (w 0xe404c881f0f42 0x8c02989fd00a2 0x268c7a086b30cca 0x8740828567001e)) (q (w 0xc4439e40398aca 0xe46af404d8c12 0x82402540398ace 0x1994011804f0a3a) (w 0x3c4d18f410d66 0x223c02681448097 0x1aec01c88231126 0x9433186b513fa)))))) (q (q (q (q (q (w 0x1acc332802300a6 0x159c00789a31e82 0x6b44c740398096 0x1c7c1ae404b8666) (w 0x2541be81050582 0x1364a58837113a 0x1f44303837d162d 0x25435089191126)) (q (w 0x281c0d240519abe 0xdf40828b5500a7 0x252c41b889d012a 0x342028c21d00a2) (w 0x22743e4837d03a6 0x252c41b892b10c2 0x1a844ed808c80cf 0x205408281a50dde))) (q (q (w 0x2140338d5f043a 0x9cc01682df02fe 0x1e845c080c705fe 0x159c1da86bb00a2) (w 0xc8c63c8565043a 0xb61e1815b077e 0x1cf405b80510f41 0x19140ad802d0c12)) (q (w 0x1a9c1df83c30646 0x1ec7a386630d6a 0x27f435986650046 0x3d0401c86bb001e) (w 0x159c2b289a3009e 0x198c00b86b4805b 0x1acc332802300f6 0x3d0435d800f13fa)))) (q (q (q (w 0xef400040179346 0x1be01689a300cf 0x1fe14d803f044d 0x1a8422c856f1059) (w 0xc6402681c3041a 0x18440c0846105d2 0x159c3d08565043a 0x8c18980168103)) (q (w 0x268c7a086b30cca 0x1fc5b68081001e 0x3d1c33186b5090a 0x1acc332802300f6) (w 0x13c01c800f13fa 0x3d04638802d0512 0x268c03783c10646 0x1f44369817480ff))) (q (q (w 0xb04350870f105a 0x87423e82e7009a 0xc0400b404d997a 0x3d0435986650046) (w 0x357a00bc00f1346 0x1e0c3a3806b0112 0x32c23e859f08f6 0x89c12780170302)) (q (w 0x1fc02687a10536 0xf0463883230c8a 0x180c016828900de 0x8c03d8f470d6a) (w 0xe400786b30cca 0x15944d1804f1e82 0x9ec6a840178ace 0x444025811310fe))))) (q (q (q (q (w 0x1ec00b8333131e 0x3d0435986650046 0x268c00785670d76 0x5c1a38076802f) (w 0x33b2011c00f1346 0x1ad415986bb00f6 0xb600b800f1346 0x1e8401a80511e8d)) (q (w 0x15942b387411d42 0x1dc1918ddf0e02 0x3c35a899d02b6 0x8c01689a3002e) (w 0xf0c1978474801f 0x2d47a040178782 0x354c22d82ce8047 0xd62ae8eb0805b))) (q (q (w 0x203201cc0730d79 0x3bbc40a404b83b6 0x20ba026c21d1abe 0x132027c8951dde) (w 0xc8c4e183c302b6 0x1cc7a0404d86e6 0x285c554852680a3 0x20e2035c65d05b2)) (q (w 0x1f02037c7cb010e 0x1efc3d587a70872 0x38c56540778f7a 0x1fe1998ae11d0a) (w 0x1fcc48c84391079 0x2042040c907124e 0x20e46588330392 0x1f5a044c00f0a41)))) (q (q (q (w 0xaf440380890d2e 0xf5c04886710106 0x2361eb86690fee 0x10ca048c49f09c9) (w 0x4d2049c4051452 0x1f435c4099840e 0x2dac24281390572 0x26e2ad800f0b1a)) (q (w 0x3ec5fc8381162d 0x2a617582c4814b 0x1c6a055c1dd0b19 0x83c1b740af89f2) (w 0x3a8400f8a3a8163 0x1e0c3b38480803f 0x6a40518c328167 0x19e0338b80816b))) (q (q (w 0x2ee30884030705 0x1af44c0800f1129 0x126444f865508f6 0x70c1f18373004a) (w 0x105409240bd87ce 0x1ecc05e8a3f148a 0x50461c8d811146 0x8741918f1313e2)) (q (w 0xdcc1f381c30072 0x33ba05ec02507c6 0x1c8c3ab84d10b9a 0x20f441184f906ba) (w 0x352c0198f13017a 0x219419189ad0506 0x21416880670782 0xa6c1f381c306e6))))))) (q (q (q (q (q (q (w 0x153c0a0821d1702 0x9408c83e313e2 0x176c03840338072 0x27c438a8275077a) (w 0xb7405a803280cf 0x2e0401c829b00ce 0xce1f383e30a9e 0x105400dc01b1079)) (q (w 0x28443d94039843a 0x27401c8c391b02 0x26b408c8f13024a 0x56c0d4806d0646) (w 0x21416a8121077e 0x70c31d83b5043a 0x100c21040398c32 0x8b435a803b0c22))) (q (q (w 0x1c41de84bf08a2 0x3604522406d9772 0x27610e8f131872 0xdc1f68df30819) (w 0x1d5c3ca84d11b0e 0x1c4c5aa872313e6 0x4640e1821d013a 0x10843b9801b004a)) (q (w 0xc8c4d6803b0822 0xed4096806d0782 0xf9c0e183730c76 0x1954353893b004a) (w 0xa0413a84990cba 0x6e1f18bb900e2 0x2bca01bc06d0381 0x3d47a5898104ca)))) (q (q (q (w 0x29bc6c38707006e 0xb5c14d801b03fa 0x197413a82810072 0x24ec24c80710caa) (w 0xf8c1b986a7043a 0x185c35d83e70386 0x9430c87891772 0x3a842ba811a8037)) (q (w 0xe62ba811c806f 0xdc1d881f50099 0xa5471783c3077e 0xf8c01287890036) (w 0xca00dc3e70386 0x1a9c00d854f1276 0x25c433e401b87c6 0x28041e886ed0b5a))) (q (q (w 0x239432a8829033a 0xe442ea80850352 0xdcc03383bd05ba 0x23cc1f983e70386) (w 0x46c00580111b06 0x3fc00a83f707ea 0xf8c353893b0fc2 0x9400d888f043a)) (q (w 0x31a4098403382b6 0x283201bc3bf1a0a 0x2384314841508f2 0x20a40fe81f11a56) (w 0x21447283231872 0xcc16e83910782 0x360c07f803700ce 0x27c4353893b0fc2))))) (q (q (q (q (w 0xf9c0e183e306e6 0x5400883f30016 0x46c012821d111e 0xce00d83f707ea) (w 0x56c1918eef1051 0xec443283bf03ea 0x70c1b98233052a 0x12da01bc025111e)) (q (w 0x3a447288ed0caa 0x360c30c861701fe 0xdc49d80330fc2 0x54447811b11e6) (w 0xfdc00583f50022 0x8741f183e70036 0x6e4f886a7004a 0xbf417b86a900e1))) (q (q (w 0x6e7a0801b060a 0x20b448a80a90f7d 0xaac32e8db28067 0x1bca01bc025138a) (w 0x20546af875d014a 0x13632e803b82be 0x57408d801f0b35 0x944f88585009a)) (q (w 0x12941df832302b6 0x29c0be80110e8a 0xdc1e18c79001e 0x10ec55b404d9e82) (w 0x8e401283e507ce 0x3a840678db280cf 0x1b611980250d6a 0x3d040338211009a)))) (q (q (q (w 0x10f417a404d8036 0x4cc05889e915f2 0x31e40be88eb0022 0x5c4f584750ab6) (w 0x8e44f88025041e 0x216380800f1e82 0x13424d83b1194d 0x109a026c025010a)) (q (w 0x2164d689e9021e 0x21404ec00b0275 0x274058408582f2 0x11d403383bf010a) (w 0x7c44f58d37002e 0x3c380804d03fa 0x1367a0823913e2 0x15841ff8b2d1359))) (q (q (w 0x1ac43ee86630a4a 0xe94159818b077e 0xf9c69b801708ea 0x7d40f889eb07ca) (w 0xc7a0823913e2 0x20f2042c04d0036 0x13c0d888a31dde 0x1f3c0ea8926813b)) (q (w 0x26245aa40a5907a 0x75427987b30cf6 0x4140438052814f 0x29c44a87c116aa) (w 0x2634279899280a7 0x2740528053105e 0xefc35883230caa 0xe94159815b0a76)))))) (q (q (q (q (q (w 0x31bc4f5847506e6 0xf941f38961002e 0x3d0411c89f1043a 0x6c01287a1009a) (w 0x2b5c0d04017810a 0x1e7c777899500a7 0x260433d8ddf131a 0x13c04e84f30a76)) (q (w 0x13400d821d0082 0x5c10581c3010a 0x27601283a506e6 0x1f04417808719b1) (w 0x1ad429d81b1112a 0xf0c1e082af0646 0x13410e809d02b6 0x70c042801b0f42))) (q (q (w 0x941b980170416 0x2967778052813b 0x131c3d58c051071 0x13cc3b88995014a) (w 0xf0c0ad804f1e02 0x2714301853b0646 0x1ac43598bfd0baa 0x3d0410e809d0caa)) (q (w 0x6c01287a1009a 0x5c10581c3010a 0x2dbc4a8404f86e6 0x395c1448e53066a) (w 0xc8c367870d077e 0x68c57186ed0dde 0x20f43e78105010e 0xdcc1d2804f1146)))) (q (q (q (w 0x1e840268003043a 0x70c042801b004a 0x249a027c0170416 0x158a04ec7cf1e0e) (w 0x1f04490892301e6 0x256c3b3809d1e02 0x27459a8052813b 0x16ea029c7a1004a)) (q (w 0x2cc602897b0bfa 0x20bc41e883709e6 0x14ec02987ab1072 0xf0c35a8b4302b6) (w 0x329c17082ab0566 0x70c105804f07c6 0x8743d08085002e 0x5e0268f410036))) (q (q (w 0x6c40af83811029 0x13e32a875d1e96 0x1b43588b430a76 0xf8c65383090566) (w 0x13400d8025043a 0x3d0400b80670386 0x16fc2e0805680a7 0x69c35e87dd0452)) (q (w 0x8540d5817b0352 0xf0c0c38c790466 0x38402a804880af 0xad41f087dd11d6) (w 0x61c1098b430c1e 0xe408d859b00ae 0x8e41d7849b1d42 0x14c02683c30466))))) (q (q (q (q (w 0x5c01b83bf00ce 0x126200bc0251e82 0xde24d80170cba 0x2b5c66940399e82) (w 0x70c01c821d1b02 0xa4a024c0250036 0x5b437682890d9e 0x32f4026c2470346)) (q (w 0xe040348c3880a7 0x250c3e387eb010e 0xe400b804900a6 0x46400d87a10386) (w 0x7f46af802503fa 0xf941db8ab68093 0x6c012804900a7 0x34fc55b40498072))) (q (q (w 0x1241088ba107ca 0x12601c8017004a 0xd441a485d51e81 0xe401283e5156e) (w 0x13e027849880ab 0x70c02bc6810af5 0x1fac08c81f90f4e 0xe46c380550f42)) (q (w 0x6c012821d0092 0x4640fc87a708f2 0x15a033c055004a 0x3fc44d87b308f2) (w 0x361c3d081c300ce 0x6c10e80490072 0x154012811903f2 0x15c549889480af)))) (q (q (q (w 0x15e0248025043a 0xe041af81030e45 0x32c448f88950fce 0xe46c387a1124e) (w 0x6c012821d0092 0x1a4571406780ae 0x20d44a180950702 0x22446af40698f42)) (q (w 0x10542688759132a 0x1e840e1801700d2 0x12401c8d8700aa 0x1a602b801b043a) (w 0x276c1af8da50d89 0x13443ac87550e4a 0x1e84036c247082a 0x87402480391b0e))) (q (q (w 0x7e403380570036 0x1dc2042c05500d2 0x11e42bd881f176e 0x2144a187c70702) (w 0x70c00b806903f2 0x12401c8d8700aa 0x1a603380570036 0x19c02b81f900d9)) (q (w 0x1543d080690fd6 0x87402480391b0e 0x254026406d8036 0x1a43f5806d0faa) (w 0x6c02a87a10386 0x6fc411404d80ae 0x6c10e8d870f42 0x1f6c01c804900ce)))))))) (q (q (q (q (q (q (q (w 0x1a6012804d1136 0x1ecc20a847915e5 0x13444d806903f2 0x1540e1805700ce) (w 0xe410e80491b0e 0xd3424c4049804a 0x224a026c81f184e 0x15ec3b387471736)) (q (w 0x36040fe889508f2 0x21cc0458039043a 0x15e0e1801b004a 0x225c422844f1125) (w 0x227a033c4170826 0x225423d800f16de 0x276c03387f908ce 0x5ac5228b830dde))) (q (q (w 0x70c02b81191046 0x228c10e8d810092 0x21cc04587db0072 0x1ecc029801b004a) (w 0x14e01c801b004a 0x1c202bc5dd1e81 0xf8c23683b70086 0x227c3b383150af6)) (q (w 0x208c6d5869312b6 0x8440fc88950232 0x21cc02980550386 0x6c012821d1b02) (w 0x10e0248039002e 0x1c8c3ab8ee309a1 0x185440f832306ba 0xd7401485ca80a7)))) (q (q (q (w 0x126431e83230c8a 0xa0c0298373103e 0xc3c1f1837304ea 0xa402b80708053) (w 0x8440fc8d870232 0x5c01c80490086 0xa6012821d0036 0xf8c1b9827500a5)) (q (w 0x15c03883110bc6 0x10c00b801b043a 0x14e01c8d870092 0x87402980ff02bd) (w 0x3c5b740538086 0x20f2029c0530092 0x15e7898ae309f2 0x20c441c84711a9d))) (q (q (w 0xdcc1f182e1051a 0x12ac24e86cb00ae 0x172c20884d109a6 0x1d644f483ef0bd2) (w 0x90410d82450e9a 0x1afc019801100b2 0x874144829d00c2 0x4640e1804313e2)) (q (w 0x1e840fe8049197a 0x2ec35a8029004a 0x6c02684990cc6 0xe400b800f00a6) (w 0xf0c0ad803a8023 0xd3432280710022 0xe400b8499009a 0x6c10481fd00a6))))) (q (q (q (q (w 0x6c40f8323004a 0x1a7c2bb4011802e 0x1e5c53c4033958e 0x6040af86550066) (w 0x7c424c8f4b0eba 0x10c00b89f11abe 0x446c380290386 0x57a019c0530072)) (q (w 0x68c4ad808101b2 0x1dc02780870a76 0x64c0cd8d87043a 0x14c0e180170f42) (w 0xcc00d80250072 0x4602a80290022 0x9cc1318b6f0635 0x155410583e3004a))) (q (q (w 0x6c00b89cd07ca 0x155435e40298022 0x6c00b89cd07ca 0x23ac09940338022) (w 0x18444f18c1702aa 0x172c30d40398932 0x1b7401c86b10c8a 0xcc01481f50d4e)) (q (w 0x31e418d827d04fe 0x945f38037077e 0x82c1f1801b0bda 0x5c4e683e5041e) (w 0x276c0f740298022 0xe638381a10dde 0x20e44178d790605 0xa42088cbd0072)))) (q (q (q (w 0x83c0e187a1043a 0xc6c13f815b03ea 0xf8c00d83e50416 0x2f1400b8011139a) (w 0x5c4e683e30036 0xef42d840298022 0xc443138071103e 0x27341f180330052)) (q (w 0xa6008801b002e 0xce19a897b0165 0x1ecc0828cbd0519 0x20bc03180b28073) (w 0xf0c14487ab1072 0x9401980388077 0xce1e182890f42 0xcc44f806f0e31))) (q (q (w 0xf0c14487a1004a 0x1f0408282c48067 0x9401d8033112a 0xf0c14482e10f42) (w 0x4cc25e81008067 0x214400285610fba 0xcb41a586b10c12 0xc4406b8905069a)) (q (w 0xa41e183c10066 0x70c107820b03ea 0x1b744e683e307ca 0x27c400d80170022) (w 0x163538025043a 0x4672181fb0235 0x3d0200bc16307a1 0x22644b0401b8ca6)))))) (q (q (q (q (q (w 0x9411c8233194e 0x2e9419f40298936 0x164c00d40338c6a 0x203c472401b892e) (w 0xee4e48f408073 0x4021c9ad1e81 0x3d02006c00d000e 0x1a5c33440499836)) (q (w 0x20c46080890fae 0x13615e80310ce2 0x13602681c90119 0x20c414808919b5) (w 0x13415e80310ce2 0x13e0078ef4809b 0x14e32e81371d41 0xc1d440559dea))) (q (q (w 0xacc3078ced00d6 0x1aec6f586b30d62 0x1cc01b85a307ee 0x3fc1924037801e) (w 0xdcc13a815f0b9a 0x442f383a709de 0x205477a80370042 0x1aec02a86490c8a)) (q (w 0xccc10e83230046 0x4603980011346 0x10546dd86951279 0x442cd8054806f) (w 0x1eac0e787a68023 0x7940e987d480ab 0x1594337405580aa 0xcac7a04057801e)))) (q (q (q (w 0x1863308f4080b3 0x3d02031c6451e81 0x198c7a040678cba 0x1ae19b8f4080d3) (w 0x3d02036c7451e81 0x31c47a0406f91c6 0x1ce5188f4080e3 0x3d0203bce6b1e81)) (q (w 0x3a147a040819d42 0x2164378f408107 0x3d02045c8651e81 0xf647a0408d9866) (w 0x29608d8f40813b 0x3d02053ca3b1e81 0x15f47a040a9823e 0x2ce0938f408163))) (q (q (w 0x3d02010c0211e81 0x1fc7a04035806a 0x2d66df8f4080ff 0x3d0200fc01f1e81) (w 0x447a0405380a6 0x2ee60e87b68023 0x1c603888ab0785 0x305a05ec0ed0b15)) (q (w 0x1445240c18aae 0x3c6427a8afe8187 0x3c0c486d4818b 0x63c0c6808a818f) (w 0xce464b8561016e 0x185400583f307fe 0x128423240b78262 0x29ec2d985ff0ba2))))) (q (q (q (q (w 0xd6c39089db0ef2 0x247c20a80d30646 0xd5450789211962 0x1d603a85b2819b) (w 0xfdc05b8b590671 0x1a8c019856b0ac2 0x8cc11c830d00ba 0x1ad400786bb0476)) (q (w 0x17630586b100d2 0xd1400180790159 0x26a44928a7d05f6 0x3c4b0805d017e) (w 0x8cc11c83550d76 0x1760e1860b0476 0x1d8c25781eb0549 0x8e4185834500f2))) (q (q (w 0x332056c23b0466 0x182c47080330c2a 0x3a2c019c0650f42 0x17410e80ad1832) (w 0x70c4b080bf1352 0xa7c03d8e7e815b 0x1f603e82b702e2 0x15843ee84870bed)) (q (w 0x182c745807c816f 0x3224019407d861a 0x174056830d043a 0x2382019c1c312c2) (w 0x2e646af88c103ae 0xc3405b807d0066 0x17411d8233015a 0x182c35880690d6a)))) (q (q (q (w 0x163a019c1c312c2 0x1f62fb8639087e 0xf400581df094d 0x120c247802f805e) (w 0xbc207403d8912 0x76c0af402f8aae 0x1ba43798f47015b 0xf403e830d005e)) (q (w 0x1a44b080330ab6 0x8ec11986b50d62 0xbe02e81c30c16 0xbe017860b01ed) (w 0xbc019c60b1e85 0x8741be81b0805f 0xf600c8f4b1e8e 0x1ad42ad853b005e))) (q (q (w 0x1d7430586b10caa 0x1582014c0290066 0xff41ff85f70b0e 0x1f7419f85f68067) (w 0xcc65383af041e 0x8e435a86b10986 0xc2c24d860b0466 0xa6014835512c2)) (q (w 0x202019c03d0eb9 0xa47a3405d8152 0xb843bc807480d3 0x26c436b84150e42) (w 0x400c8323043a 0x1a422a81170eba 0x10bc64487a1005e 0x130c03d848313d2))))))) (q (q (q (q (q (q (w 0x3d0c11d86b50d62 0x14ec32a80330c16 0xa435a86b11e86 0x12014c60b005e) (w 0x7a4025402f8032 0xcc6e188c68067 0xa2c42c403382be 0xe2025c0a10146)) (q (w 0xe635d83fd0bf2 0x2c004825d052d 0x28c0944009800e 0x114c016840e8017) (w 0x281433f402d8a4a 0x1d6426809880d3 0x27a203ec84d081d 0x213457c4099909a))) (q (q (w 0x2a64268bdc8143 0x36a05bc84d0909 0x213404540cd909a 0x276426809c8117) (w 0x7c2067c84d0745 0x21341c940d1909a 0x226426808881ab 0x26a06bc84d0245)) (q (w 0x213400f409b909a 0x264268008803f 0x2d52016c84d0059 0x1442b540d9941e) (w 0x37e18082dc81b7 0x1252070c0ed0101 0x224063858d01aa 0x31e2ad800f1586)))) (q (q (q (w 0x37e30c825101bd 0x209a03ac56500e9 0x1543ef87b7039a 0x1b3c020835c80ab) (w 0x3960088d8681c7 0x86c1108e2310b9 0x2d612d80b481cf 0x64200ec8630039)) (q (w 0x218c08340e990c6 0x2f628880bc81d7 0x2b0a058c0510161 0xbbc19e40ed801e) (w 0x3160e880c481e3 0x892079c4f5037d 0x14405e40f780f6 0x40618387a0817b))) (q (q (w 0x3bd2081c0f700f1 0x41e4d18019000a 0x1644045803f1155 0x1ac0b9806500f2) (w 0x19640f188131346 0x41c467866b0d12 0xfe2b688e90002 0x19543928b150305)) (q (w 0x1962bb81b10ee2 0x392035c2950f41 0x15e02b807980a2 0x3c02b84f91da1) (w 0xc8c00d405780f2 0x6e1238a7b06c2 0x3c786801100ad 0x125c148400f80f2))))) (q (q (q (q (w 0x15e2bb80650ece 0x2e1a032c46d0c3d 0x15c29d83230d82 0x3bd440a800101fe) (w 0x14410e800f0eba 0x336a03cc025070e 0x255a045c827000a 0x246446a8697000a)) (q (w 0x30e061888a81cb 0x44619189f90e4d 0x1512089c0051e8d 0x15c0898cbf01a2) (w 0x22c06180ff0702 0x1e407284390d2e 0x3c012821d1346 0x41c462400f80a2))) (q (q (w 0x3e7a58079001e 0x7a402bc1071e8d 0x57c0278f4b001e 0x1e603386fa801f) (w 0xdaa007c011001d 0x3c12d838b00b2 0x100408580f680b3 0x3c71687a501fa)) (q (w 0x292414b809c8117 0x96c02c808b016a 0x268a02cc0510d76 0x130401640238046) (w 0x6dc0ab814f14b2 0x1b2412c8509035e 0x274004829505f6 0x268c02886bb0756)))) (q (q (q (w 0x26007800300b2 0x28fc29f80a31d01 0x8c00480df0602 0x36c007800300a2) (w 0x8bc0bc80488013 0xe404e82950016 0x1aec06785ab00a2 0x18c310800a805b)) (q (w 0x32c77a80010086 0x33c01682511492 0x14435d80090046 0x36c4d1800f0006) (w 0x166c05840098022 0xd8c0bc82288017 0x14403f834719ee 0xac5394023801e))) (q (q (w 0x6cc0d5826705be 0x4fc7818179036a 0x27414a80230756 0x2c067800f00a2) (w 0x1ec11640238d76 0x8c35d800b019e 0x3c00189a30012 0x54006402b81b6)) (q (w 0x24c210402d9346 0x93c02280cd01de 0x20c015810f0146 0x2c011859b005a) (w 0xc02886bb01b6 0x4400489a3001e 0x5600a80848023 0x40a011ce7d001d)))))) (q (q (q (q (q (w 0x5cc0678023002a 0x4400580db03da 0x3c00186bb0012 0xe9403b40099346) (w 0x3c35d8d930a9e 0x272002c051000a 0x36c0fa82d318da 0x1444d18009000a)) (q (w 0x302a001c00f0006 0x13c00140059dca 0x1f02004cb6f0007 0x152c2bc400b8d3e) (w 0x3a4075400f88de 0x5600186bc8023 0x26a011c0031b4d 0x3b4086402b840e))) (q (q (w 0x22403a8207016e 0x1a32016c0030ab6 0x1f201cc061073e 0xc04840438cce) (w 0xfe01f8920808b 0x702024c0031d15 0xc0dd404f8006 0x16600181bc80a3)) (q (w 0x339a030c0031429 0xc5c440638006 0x1de00182a680eb 0x13fa03fc00301a9) (w 0xc06b40838006 0x22e00180aa810b 0x1e82001c0031cfd 0x1e243d04091813e)))) (q (q (q (w 0x18e03187a08127 0x1e82011c0230f41 0x20c3d040498092 0x1c603887a08107) (w 0x142025c04b0f41 0x10c347409b8212 0x1fec02c40438bca 0x27e00c81c300a2)) (q (w 0x26e05f816f0135 0x105405784f900d1 0x28e29d808080d3 0x202a055c1f700c5) (w 0x7cc09740b1900a 0x2a40218690816b 0x12c04d81e68087 0x1d7a025c0910386))) (q (q (w 0x2047a1853b0c06 0x1f240ef88128123 0x123c080808a8137 0x1a84058408b9ace) (w 0xc603f80308163 0x1ca03fcd070101 0x3c00840738646 0x460518576801f)) (q (w 0x268a03fc07f0149 0x5cc4d140a382f6 0x30e1e189a2816f 0x268a035c06b1345) (w 0x2b3c4d1406180c2 0x3360b48d168197 0x268a067c4571345 0x2344d1407780ee))))) (q (q (q (q (w 0x2ce05989a2811b 0x268a064c1690191 0x344d140d18276 0xe00189a2801b) (w 0x268a06ac0f11345 0xbc4d1407180e2 0x13cc0828d3a805f 0x6422a8477043a)) (q (w 0x60440a8d5f0eba 0xfc35086da81af 0x3d2c08380d7007f 0xdf4777821c81af) (w 0x20546af80190646 0x36e3ae800100ae 0x3403f40df82b6 0x35c2cd800d8032))) (q (q (w 0x1fe01280491dea 0x1c2057c0c9015d 0x39c5e040718106 0x1dd41ef89b100be) (w 0x168439987251406 0x1dc43b383cf0796 0xc8c780853d007a 0x105402b837d0002)) (q (w 0x26aa01ec4f308aa 0x11e442a801d0ece 0xf434f85410a92 0x344379807500c6) (w 0x57c03880b70146 0x1d7420a84f3015e 0x6410e881508aa 0x1fc01786a70026)))) (q (q (q (w 0x33200ecef51e96 0x164031805f81aa 0xbc001804b0066 0x1fc00e8ef50386) (w 0x3477a401d804a 0x74025c59b005f 0x19543ca8df2803b 0xdf45aa849913e6)) (q (w 0x60440a821d0646 0x1d74000805708aa 0x1ac00e80dd1abe 0x37c06180491dea) (w 0x22c018805480c7 0xac02a40318386 0xc477a81c3018e 0x18c00e8107009a))) (q (q (w 0x54049802e8057 0x1a40af402b8056 0x20541be85d300e2 0x1d7402b84550302) (w 0x1240158019043a 0x1a4055815e8063 0x60440a837d0ba6 0x1d7402b845501a2)) (q (w 0x28c00c821d003a 0x76024802b0062 0x72015c0ad0de5 0x8c012859b005e) (w 0x8e06c8894803b 0x134a002c37d0009 0x25c067401b8036 0x4bc027402f80b2))))))))) (q (q (q (q (q (q (w 0xbc06781f3012e 0x13c05a80588063 0x105400d4049812e 0x225407987da8037) (w 0x2332027cae3024a 0x1f7c413888b011e 0x15401a802c80b3 0x3d44062402d809a)) (q (w 0x227a01ac8c70fbe 0x25b437682e901c6 0x18e00e80951b56 0x1d9c15186cd001d) (w 0x91c4ad861302da 0x27041bf837701f6 0x235c66f88cd00b2 0x2324463888b0fbe))) (q (q (w 0x3e37b88271096 0x741bd801b0fd5 0x6e3bb87530d9e 0x22543ed80f31135) (w 0x746d586ed0036 0x87400480348037 0xd600e88270032 0x91c22c807306c1)) (q (w 0x166c4668059001e 0x3ec37686cf006a 0x209c44587df1122 0x2a0a007c6f7003a) (w 0x266444f40358082 0x1e41b9800916aa 0x228a02cc21d003a 0x260c30a87db00ca)))) (q (q (q (w 0x361c011806316aa 0x1cac3b3805908b2 0x1bb44ad83230d9e 0x87400e8dab01a6) (w 0x3c37b80190232 0x3c3419186e48047 0x7404a8cd501a6 0x3c0118019043a)) (q (w 0x34c191804e8047 0x87400e80950036 0x1bdc01180190232 0x1b92007cd5f001e) (w 0x740af80950082 0x2ba00dc057102a 0x17441e800919de 0x87408c80351072))) (q (q (w 0x7400986a701ba 0x8e66d88230faa 0x154042802d19b5 0x209c01181c3009a) (w 0x3e012800f0036 0x12404f80070119 0x1e01981e7016e 0x1f9c44a80ff0069)) (q (w 0x1e402383a88037 0x8e00c80670b5e 0x296c44e86051149 0x12b4150876b06f6) (w 0x3c3423b82e909ea 0x1c0118cc71982 0x87400e8057001e 0xa8400d40238032))))) (q (q (q (q (w 0x8740038d870302 0x7401184590032 0x4200dc057001e 0x13bc02d8a030ece) (w 0x2941d484970042 0x442008c21d00f2 0xdec07f80d3006e 0x34e40088cd51e1a)) (q (w 0x1c10e80150166 0x6c00480570032 0x125c0524011801e 0x1c8c3ab84d31982) (w 0x3fc1bd841506be 0x1f9c44a8cb1123e 0x34e400c821d0022 0x15c00e80150012))) (q (q (w 0x105405740118036 0x8622a875d02be 0x3bd400986a70012 0x6410e8007102a) (w 0x1e007801b0022 0x202008c3231c21 0x6e00f851f0132 0x3bd400a801d01f2)) (q (w 0x17477a401f800e 0x57a003c007003e 0x205406981810022 0x15c00e8019043a) (w 0x3c001802a8023 0x44007c1c300ae 0x87401088148023 0x4c00486a70032)))) (q (q (q (w 0x3c77a80070022 0x1ea2003c107004a 0x1efc42d80bb002e 0x276429b8056801f) (w 0xc8c5aa8eef13e6 0x12e4022803b043a 0x1794429807d00de 0x2a402180a706e6)) (q (w 0x19c0408f4308ba 0x4677a801d000e 0x38401480b90139 0x1c2ef803900ce) (w 0x205402580111dea 0x1d0c5c340119abe 0x13cc39189f313aa 0xdf410e832316aa))) (q (q (w 0x1d7400c80011e96 0x3bd440a801100ae 0x4601f80251abe 0x4140b187e90f7d) (w 0x2054379821d06fa 0x15c06e875d01b6 0x6c0038089003a 0x80c06340138022)) (q (w 0x21c0024017800e 0x874082875d001e 0x37408b8815001a 0x5c009859b00ae) (w 0x44003801d0112 0x3bd2002cd5f1dea 0x440e1804d018e 0x160128005000e)))))) (q (q (q (q (w 0x747a580910301 0x3600480571dea 0x8741be84f30541 0x6440a875d0302) (w 0x3402b801d1e96 0x17c018400d8012 0x6400180bf00ea 0x1c00681c300c2)) (q (w 0x7b4001400d800a 0x28c068400f800e 0x7cc03a8077005e 0x2052008c005000e) (w 0x43ae81170db2 0x166c0298ef48027 0x16dc6d2401f801a 0x23343db88d508f2))) (q (q (w 0x2c01e4021918e 0x4c7a586f305ce 0x14007875d102a 0x7c00c821d0042) (w 0x2e00e800d0022 0x3600982e708f9 0x2c05f81c30005 0x3e2001c0050022)) (q (w 0x7400d801500ba 0x3e05e80068017 0x13bc05080c11709 0x25c406880270bea) (w 0x1cb468c805116be 0xdf456a899901ea 0x6043ae88150646 0x16540368f470002)))) (q (q (w 0x32c00e8009002a 0x7dc044800f002e 0x1400180070016 0x40068f468003) (w 0xc00e80890016 0x26a000cef5000e 0x2240008f470162 0x3bd40018007002e)) (w 0x3d8107004a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h94 h95 h109 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574681 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3945,(R u1 Z9 1),(R u1 Z9 1)⟩,Z815,(R u98 Z1732 98),(R u61 Z2720 61)⟩,⟨⟨(R Z296 u66 66),Z4026,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),Z2031,(R Z3097 u64 64)⟩,⟨⟨Z524,(R Z4119 u117 117),Z524,Z524⟩,Z1215,Z2241,Z3498⟩,⟨Z681,Z1404,Z2463,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R Z1793 u103 103),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z340,Z4047,Z340,Z340⟩,Z1076,Z2093,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z555,(R Z4136 u117 117),Z555,Z555⟩,Z1234,Z2267,Z3577⟩,⟨(R (R Z748 u31 31) u47 47),Z1437,(R u34 (R u18 Z2561 18) 34),Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3981,(R Z165 u2 2),(R Z165 u2 2)⟩,Z917,(R u98 Z1840 98),Z2922⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3318⟩,⟨⟨Z597,Z4155,Z597,Z597⟩,(R u18 Z1293 18),Z2333,Z3641⟩,⟨(R Z776 u95 95),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2633,Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4007 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z964,(R u98 Z1950 98),Z2995⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,Z2211,Z3399⟩,⟨Z621,(R (R Z1367 u31 31) u59 59),(R Z2377 u109 109),Z3741⟩,⟨Z792,Z1649,Z2679,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z819,(R u98 Z1739 98),Z2793⟩,⟨⟨(R u39 Z309 39),Z4032,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1023,Z2054,Z3117⟩,⟨⟨Z539,Z4123,Z539,Z539⟩,Z1222,Z2252,Z3536⟩,⟨Z702,Z1421,(R Z2482 u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2895⟩,⟨⟨(R Z352 u103 103),Z4052,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u18 Z1087 18),Z2117,(R u61 Z3184 61)⟩,⟨⟨Z559,Z4140,Z559,Z559⟩,Z1262,Z2273,Z3613⟩,⟨Z752,Z1441,(R u98 (R u82 Z2587 82) 98),Z3896⟩⟩,⟨⟨⟨Z177,Z3986,Z177,Z177⟩,Z940,(R u39 Z1854 39),Z2958⟩,⟨⟨(R u1 Z414 1),Z4071,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1158,Z2166,Z3325⟩,⟨⟨Z608,(R Z4159 u117 117),Z608,Z608⟩,(R u82 Z1316 82),Z2342,Z3684⟩,⟨Z780,Z1503,(R Z2642 u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3004⟩,⟨⟨Z486,(R Z4094 u117 117),Z486,Z486⟩,Z1191,(R Z2220 u123 123),Z3445⟩,⟨Z633,(R Z1388 u95 95),(R u127 Z2427 127),Z3760⟩,⟨Z796,(R (R Z1657 u95 95) u128 128),Z2683,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,Z823,Z1746,(R Z2802 u117 117)⟩,⟨⟨(R u39 Z318 39),Z4039,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1039,(R Z2058 u103 103),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z544,(R Z4127 u109 109),Z544,Z544⟩,Z1226,Z2256,Z3543⟩,⟨Z719,Z1426,(R Z2487 u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3973,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),(R u98 Z1826 98),(R Z2906 u128 128)⟩,⟨⟨Z382,Z4058,Z382,Z382⟩,(R u82 Z1114 82),(R u34 Z2131 34),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z563,Z4146,Z563,Z563⟩,Z1273,(R u61 Z2286 61),Z3618⟩,⟨Z761,Z1445,(R (R Z2616 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z950,(R u39 Z1868 39),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4075,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1167,(R (R Z2195 u47 47) u59 59),Z3335⟩,⟨⟨Z613,Z4163,Z613,Z613⟩,(R u82 Z1329 82),Z2354,Z3716⟩,⟨Z784,Z1515,Z2647,Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z983 18),(R u39 Z2014 39),Z3017⟩,⟨⟨(R Z509 u66 66),Z4099,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,Z2226,Z3465⟩,⟨Z646,(R (R Z1393 u95 95) u123 123),Z2453,Z3764⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),Z2693,Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z828,Z1770,(R u127 Z2850 127)⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1057,Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z548,(R Z4131 u109 109),Z548,Z548⟩,Z1230,Z2261,Z3560⟩,⟨(R Z723 u94 94),Z1430,(R Z2539 u117 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3977,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R u98 Z1836 98),(R Z2911 u128 128)⟩,⟨⟨Z397,Z4062,Z397,Z397⟩,Z1129,(R u98 Z2148 98),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,Z1282,(R Z2298 u47 47),Z3633⟩,⟨(R Z771 u95 95),(R u61 Z1457 61),Z2623,Z3904⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,Z960,(R u98 Z1942 98),Z2969⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1177 u95 95),Z2201,Z3351⟩,⟨Z617,(R Z1362 u31 31),Z2370,Z3724⟩,⟨Z788,Z1617,Z2664,Z3922⟩⟩,⟨⟨⟨Z276,Z4021,Z276,Z276⟩,(R u82 Z1000 82),(R u39 Z2020 39),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z517,(R Z4114 u109 109),Z517,Z517⟩,Z1211,Z2233,Z3491⟩,⟨Z656,Z1399,(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨Z811,(R u34 Z1720 34),Z2699,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z816,(R u98 Z1735 98),Z2753⟩,⟨⟨(R Z298 u66 66),(R Z4029 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1011 82),Z2051,Z3111⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,Z1216,Z2242,Z3500⟩,⟨Z690,Z1407,Z2465,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1794 u103 103),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,(R u18 Z1077 18),Z2106,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z556,Z4137,Z556,Z556⟩,Z1235,Z2269,Z3578⟩,⟨(R (R Z749 u31 31) u47 47),Z1438,(R u98 (R u82 Z2577 82) 98),Z3868⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,Z926,(R u98 Z1841 98),Z2946⟩,⟨⟨Z404,Z4068,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3319⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R u18 Z1297 18),Z2338,Z3644⟩,⟨Z777,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2636,Z3910⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4008 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z965,(R u39 Z1965 39),Z2997⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1184,Z2214,Z3424⟩,⟨Z622,Z1369,(R Z2380 u109 109),Z3745⟩,⟨Z793,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2680,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3951 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,Z820,(R u98 Z1740 98),Z2794⟩,⟨⟨(R u39 Z310 39),Z4035,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1025,Z2055,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z541,(R Z4124 u109 109),Z541,Z541⟩,Z1223,Z2253,Z3539⟩,⟨Z704,Z1423,(R Z2484 u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2897⟩,⟨⟨Z353,Z4054,Z353,Z353⟩,(R u82 Z1103 82),(R u34 Z2119 34),(R u61 Z3187 61)⟩,⟨⟨Z560,(R Z4143 u117 117),Z560,Z560⟩,Z1265,Z2275,Z3614⟩,⟨Z754,Z1442,Z2594,Z3897⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z941,(R u39 Z1855 39),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1159,Z2170,Z3327⟩,⟨⟨Z610,(R Z4160 u117 117),Z610,Z610⟩,(R u82 Z1322 82),Z2343,Z3686⟩,⟨Z781,Z1512,(R Z2644 u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z971 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3013⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1192,(R Z2221 u123 123),Z3460⟩,⟨Z634,(R (R Z1389 u95 95) u123 123),(R (R Z2430 u103 103) u109 109),Z3761⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),Z2690,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3956 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,(R u39 Z1751 39),(R Z2804 u117 117)⟩,⟨⟨(R u39 Z319 39),(R Z4040 u109 109),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1048,(R Z2059 u103 103),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z545,(R (R Z4128 u109 109) u117 117),Z545,Z545⟩,Z1227,Z2257,Z3547⟩,⟨(R Z720 u94 94),Z1427,Z2488,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),(R u98 Z1827 98),(R Z2907 u128 128)⟩,⟨⟨Z388,Z4059,Z388,Z388⟩,(R u82 Z1115 82),(R u34 Z2134 34),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z564,Z4148,Z564,Z564⟩,Z1274,(R u61 Z2293 61),Z3619⟩,⟨Z763,Z1446,(R (R Z2619 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3996,(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,Z1905,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1168,(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨⟨Z614,Z4164,Z614,Z614⟩,(R u82 Z1334 82),Z2367,Z3719⟩,⟨Z785,Z1516,Z2652,Z3918⟩⟩,⟨⟨⟨Z244,Z4017,Z244,Z244⟩,(R u82 Z997 82),(R u39 Z2016 39),Z3071⟩,⟨⟨(R Z510 u66 66),Z4100,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1202,Z2229,Z3467⟩,⟨Z647,Z1394,(R (R Z2456 u47 47) u64 64),Z3771⟩,⟨Z808,(R u98 (R u65 Z1689 65) 98),Z2694,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z833 1) 18),Z1780,(R (R Z2855 u103 103) u117 117)⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,Z1063,Z2076,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z550,(R Z4132 u109 109),Z550,Z550⟩,Z1231,Z2262,Z3561⟩,⟨Z724,Z1432,(R u34 (R u18 Z2551 18) 34),Z3862⟩⟩,⟨⟨⟨Z139,Z3978,Z139,Z139⟩,(R u82 Z912 82),(R u98 Z1837 98),Z2912⟩,⟨⟨Z400,Z4063,Z400,Z400⟩,Z1135,(R u98 Z2151 98),(R u127 Z3260 127)⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,Z1285,Z2329,Z3635⟩,⟨(R Z773 u95 95),(R u61 Z1467 61),Z2627,Z3905⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u98 Z1943 98),Z2990⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1179 u95 95),Z2203,Z3355⟩,⟨Z618,(R (R Z1363 u31 31) u59 59),Z2371,Z3726⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2665,Z3923⟩⟩,⟨⟨⟨Z281,Z4023,Z281,Z281⟩,(R u82 Z1007 82),(R u39 Z2021 39),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z518,Z4115,Z518,Z518⟩,Z1212,Z2235,Z3493⟩,⟨Z658,Z1400,(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),(R u61 Z2705 61),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,Z817,(R u98 Z1736 98),Z2755⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,(R u82 Z1012 82),Z2052,Z3112⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,Z1217,Z2247,Z3505⟩,⟨Z698,Z1412,Z2474,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3965,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1795 u103 103),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4049,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1081 18),(R Z2112 u109 109),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,Z1248,Z2270,Z3579⟩,⟨(R (R Z750 u31 31) u47 47),Z1439,(R u98 (R u82 Z2583 82) 98),Z3881⟩⟩,⟨⟨⟨Z175,Z3983,Z175,Z175⟩,Z934,Z1850,Z2947⟩,⟨⟨Z405,(R Z4069 u109 109),Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3321⟩,⟨⟨Z603,Z4157,Z603,Z603⟩,(R u18 Z1299 18),Z2339,Z3651⟩,⟨Z778,(R (R Z1498 u94 94) u125 125),Z2639,Z3911⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4009,(R u1 Z213 1),(R u1 Z213 1)⟩,Z966,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2998⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1187,(R Z2217 u123 123),Z3434⟩,⟨Z628,Z1370,(R u127 Z2414 127),Z3756⟩,⟨Z794,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2681,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3952,(R u65 Z28 65),(R u65 Z28 65)⟩,Z821,(R u98 Z1742 98),Z2795⟩,⟨⟨(R u39 Z315 39),Z4036,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1027,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z542,(R Z4125 u109 109),Z542,Z542⟩,Z1224,Z2254,Z3540⟩,⟨Z706,Z1424,(R Z2485 u128 128),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),(R u34 Z1813 34),Z2898⟩,⟨⟨Z377,(R Z4055 u109 109),Z377,Z377⟩,(R u82 Z1108 82),(R u34 Z2125 34),Z3220⟩,⟨⟨Z561,(R Z4144 u117 117),Z561,Z561⟩,Z1267,(R u61 Z2282 61),Z3616⟩,⟨Z757,Z1443,Z2604,Z3898⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z948,(R u39 Z1866 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4073,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1161,(R (R Z2191 u47 47) u59 59),Z3328⟩,⟨⟨Z611,(R Z4161 u117 117),Z611,Z611⟩,(R u82 Z1323 82),Z2344,Z3688⟩,⟨Z782,Z1513,(R Z2645 u123 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),Z2011,Z3015⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,Z1197,(R Z2222 u123 123),Z3463⟩,⟨Z643,(R (R Z1390 u95 95) u123 123),Z2435,Z3762⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),Z2691,(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,(R u39 Z1763 39),(R u127 Z2837 127)⟩,⟨⟨(R u39 Z320 39),Z4041,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1051,(R Z2060 u103 103),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z546,(R Z4129 u109 109),Z546,Z546⟩,Z1228,Z2258,Z3553⟩,⟨(R Z721 u94 94),Z1428,Z2513,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3975,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z907 82),(R u98 Z1828 98),(R Z2909 u128 128)⟩,⟨⟨Z394,(R Z4060 u117 117),Z394,Z394⟩,(R u82 Z1121 82),(R u34 Z2137 34),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,Z1277,(R u61 Z2295 61),Z3620⟩,⟨Z765,Z1447,(R (R Z2620 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3997 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u34 Z1910 34),Z2965⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1171,Z2197,Z3339⟩,⟨⟨Z615,Z4166,Z615,Z615⟩,Z1341,Z2368,Z3721⟩,⟨Z786,Z1525,Z2655,Z3919⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4019,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z998 82),(R u39 Z2017 39),Z3091⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1205,Z2230,Z3488⟩,⟨Z650,Z1395,(R Z2457 u47 47),Z3784⟩,⟨Z809,(R u98 (R u65 Z1694 65) 98),Z2696,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z836 1) 18),Z1781,Z2859⟩,⟨⟨Z332,(R Z4045 u117 117),Z332,Z332⟩,(R Z1072 u117 117),Z2077,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,Z1232,Z2265,Z3572⟩,⟨(R Z746 u47 47),Z1433,(R u34 (R u18 Z2557 18) 34),Z3863⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,(R u82 Z914 82),(R u98 Z1838 98),(R u61 Z2918 61)⟩,⟨⟨Z401,Z4064,Z401,Z401⟩,(R Z1150 u31 31),(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z593,(R Z4153 u117 117),Z593,Z593⟩,Z1286,Z2330,Z3637⟩,⟨(R Z774 u95 95),Z1490,Z2630,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1948 98),Z2992⟩,⟨⟨(R u65 Z446 65),(R Z4083 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1180 u95 95),Z2207,Z3378⟩,⟨Z619,(R (R Z1364 u31 31) u59 59),Z2374,Z3729⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),Z2670,Z3924⟩⟩,⟨⟨⟨Z287,(R Z4024 u109 109),Z287,Z287⟩,(R u82 Z1008 82),Z2026,(R Z3095 u59 59)⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1213,Z2236,Z3495⟩,⟨(R Z666 u109 109),Z1401,(R Z2461 u64 64),Z3800⟩,⟨Z813,(R u98 Z1730 98),(R u61 Z2709 61),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z818,(R u98 Z1737 98),Z2778⟩,⟨⟨Z308,Z4031,Z308,Z308⟩,Z1021,Z2053,Z3113⟩,⟨⟨Z536,Z4122,Z536,Z536⟩,Z1218,Z2250,Z3524⟩,⟨Z701,Z1413,Z2476,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),Z1799,Z2889⟩,⟨⟨(R Z349 u103 103),Z4050,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1082 18),(R Z2115 u109 109),Z3177⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,Z1260,Z2271,Z3602⟩,⟨Z751,Z1440,(R u98 (R u82 Z2586 82) 98),Z3895⟩⟩,⟨⟨⟨Z176,Z3984,Z176,Z176⟩,Z935,Z1852,Z2948⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,Z1156,(R u98 Z2163 98),Z3324⟩,⟨⟨Z607,(R Z4158 u117 117),Z607,Z607⟩,(R u18 Z1306 18),Z2341,Z3680⟩,⟨Z779,(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3003⟩,⟨⟨Z471,(R Z4093 u117 117),Z471,Z471⟩,Z1190,(R Z2219 u123 123),Z3439⟩,⟨Z631,Z1375,(R u127 Z2418 127),Z3758⟩,⟨Z795,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2682,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,Z822,(R u98 (R Z1745 u66 66) 98),Z2799⟩,⟨⟨(R u39 Z316 39),Z4037,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1038,Z2057,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z543,(R Z4126 u109 109),Z543,Z543⟩,Z1225,Z2255,Z3542⟩,⟨(R Z718 u94 94),Z1425,(R Z2486 u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),(R u34 Z1814 34),Z2901⟩,⟨⟨Z378,Z4056,Z378,Z378⟩,(R u82 Z1109 82),(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z562,Z4145,Z562,Z562⟩,Z1268,(R u61 Z2284 61),Z3617⟩,⟨Z759,Z1444,(R (R Z2615 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,Z949,(R u39 Z1867 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4074 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1165,(R (R Z2193 u47 47) u59 59),Z3333⟩,⟨⟨Z612,Z4162,Z612,Z612⟩,(R u82 Z1328 82),Z2345,Z3706⟩,⟨Z783,Z1514,(R Z2646 u123 123),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z973 18),(R u39 Z2013 39),Z3016⟩,⟨⟨Z498,Z4098,Z498,Z498⟩,Z1199,Z2223,Z3464⟩,⟨Z645,(R (R Z1392 u95 95) u123 123),Z2446,Z3763⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),Z2692,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3958,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z827,(R u39 Z1764 39),(R u127 Z2841 127)⟩,⟨⟨Z328,Z4042,Z328,Z328⟩,Z1052,Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z547,(R Z4130 u109 109),Z547,Z547⟩,Z1229,Z2259,Z3559⟩,⟨(R Z722 u94 94),Z1429,(R Z2537 u117 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z909 82),(R u98 Z1829 98),(R Z2910 u128 128)⟩,⟨⟨Z396,Z4061,Z396,Z396⟩,(R Z1126 u94 94),(R u98 Z2145 98),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z586,Z4150,Z586,Z586⟩,Z1280,(R u61 Z2296 61),Z3632⟩,⟨Z768,(R u61 Z1456 61),Z2621,Z3903⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3998 u109 109),(R Z193 u66 66),(R Z193 u66 66)⟩,Z953,(R u34 Z1912 34),Z2968⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1176 u95 95),Z2200,Z3341⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1349,Z2369,Z3722⟩,⟨Z787,Z1606,Z2656,Z3921⟩⟩,⟨⟨⟨Z275,Z4020,Z275,Z275⟩,(R u82 Z999 82),(R u39 Z2019 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z513,Z4102,Z513,Z513⟩,Z1210,Z2231,Z3489⟩,⟨Z652,Z1397,(R (R Z2458 u47 47) u64 64),Z3787⟩,⟨Z810,(R u98 (R u65 Z1695 65) 98),Z2697,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),Z1792,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,(R Z1075 u117 117),Z2089,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z554,Z4135,Z554,Z554⟩,Z1233,Z2266,Z3575⟩,⟨(R (R Z747 u31 31) u47 47),Z1436,(R u34 (R u18 Z2560 18) 34),Z3864⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3980,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R u61 Z2919 61)⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3317⟩,⟨⟨Z594,Z4154,Z594,Z594⟩,Z1288,Z2332,Z3639⟩,⟨(R Z775 u95 95),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2632,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R u98 Z1949 98),Z2994⟩,⟨⟨(R u65 Z447 65),(R Z4084 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1181 u95 95),Z2209,Z3395⟩,⟨Z620,(R (R Z1366 u31 31) u59 59),Z2375,Z3733⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),Z2678,Z3925⟩⟩,⟨⟨⟨Z288,Z4025,Z288,Z288⟩,(R u82 Z1009 82),Z2029,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1214,Z2240,Z3496⟩,⟨Z671,Z1402,Z2462,Z3810⟩,⟨Z814,(R u98 Z1731 98),(R u61 Z2717 61),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
