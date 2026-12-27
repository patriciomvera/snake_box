import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1490998) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 14027432139) (lf 132506789224625)) (node (lf 3154239495) (lf 15906250925) (lf 6241820755) (lf 3260675)) (node (lf 118208171548823) (lf 16443154611) (lf 53332555767837) (lf 3342661)) (node (lf 51131384569883) (lf 851282596235411612) (lf 127558852821158) (lf 3473779))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 1504253957554880526) (lf 134156727894194)) (node (lf 6493974569610265067656) (lf 792729753094504590) (lf 48934106488855) (lf 3473695)) (node (lf 84122774184073) (lf 101717107957927) (lf 15101304989) (lf 3539287)) (node (lf 18144022454295) (lf 56630687899719) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 123709085524113) (lf 1117027414004367540)) (node (lf 10403111059) (lf 1466419) (lf 66526963769431) (lf 3309867)) (node (lf 50031738724379) (lf 101717107875993) (lf 53332555800609) (lf 3539297)) (node (lf 53328528793629) (lf 7047094345) (lf 130307900334251) (lf 85772107743256))) (node (node (lf 86321394720907) (lf 129205167022219) (lf 12470512451469814947858) (lf 16443613405)) (node (lf 17044108140551) (lf 133602945163411) (lf 12765570287955624935450) (lf 3211577)) (node (lf 102815008776339) (lf 12685107371) (lf 194621209362531) (lf 3391851)) (node (lf 88521223381137) (lf 7181262859) (lf 16175177901) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 10847144907794660253702) (lf 14832771277) (lf 132506722107568)) (node (lf 87420906365063) (lf 1433647) (lf 7852499029) (lf 3350935)) (node (lf 118208171532435) (lf 12685058197) (lf 123709890977997) (lf 3408207)) (node (lf 86322065875085) (lf 1499311) (lf 1908841) (lf 3277173))) (node (node (node (lf 13356032135) (lf 2031736) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 6510223433) (lf 66528306159701)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 12617996333166656798742) (lf 3244321)) (node (lf 6789122479188201341064) (lf 12282388647) (lf 6510338139) (lf 3473755)) (node (lf 10551960966121102983190) (lf 56630687883271) (lf 132506789159081) (lf 3506559))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 1008921229187940496) (lf 70926621024345)) (node (lf 14161240211) (lf 63225475784723) (lf 66526426882073) (lf 3506479)) (node (lf 50029859659787) (lf 136901614182553) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 18143888220177) (lf 15638012103) (lf 129207784521898) (lf 117657945423896))) (node (node (lf 112710479126669) (lf 1417261) (lf 118211795902611) (lf 16376496316)) (node (lf 30238650327059) (lf 1089971177462849682) (lf 121510733373595) (lf 3506491)) (node (lf 120409073901723) (lf 1548349) (lf 16242229475) (lf 3178861)) (node (lf 725166411895472272) (lf 129206375243915) (lf 70926084186217) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 123157785346106) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 14832738445) (lf 1666395641519816786)) (node (lf 1187857) (lf 1360113478899417102) (lf 14295916693) (lf 3547567)) (node (lf 118209782145159) (lf 31339772796967) (lf 121510733455517) (lf 3539279)) (node (lf 121508719730837) (lf 178126521466952) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 110511187370119) (lf 126458467762266) (lf 110511187370119) (lf 110511187370119)) (lf 15637749927) (lf 7583965201) (lf 16712114419)) (node (lf 3422740499) (lf 132503030849709) (lf 118211594469526) (lf 3227941)) (node (lf 828750302635262088) (lf 828762948696850582) (lf 6376087639) (lf 3244381)) (node (lf 10805829787) (lf 127008023044231) (lf 1117024664621220008) (lf 86871082516496))) (node (node (lf 11476787339) (lf 10994520702001000833034) (lf 63227757764691) (lf 13872528070710125068344)) (node (lf 117108257235091) (lf 63225878437907) (lf 53332287234073) (lf 3277107)) (node (lf 87421711769747) (lf 33539064487979) (lf 15101296848) (lf 3424615)) (node (lf 10625473221738958618640) (lf 15638012041) (lf 1639370194860736556) (lf 131951596797976))) (node (node (lf 25840603766799) (lf 4094042157) (lf 133605092909203) (lf 134156258083004)) (node (lf 47830836371463) (lf 4094074931) (lf 120960977617050) (lf 3309885)) (node (lf 8043492070650799079562) (lf 1423171020843745308) (lf 57731273252903) (lf 3285391)) (node (lf 160532187676712) (lf 128656552321162) (lf 13577380161132188991568) (lf 123155906297886)))) (node (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 5033746447) (lf 134706483716307)) (node (lf 82209907429036952849072136) (lf 11879702695) (lf 1098999269653364884) (lf 3522841)) (node (lf 31338296188951) (lf 1396146674501828630) (lf 15101305045) (lf 3408215)) (node (lf 8117414157133615939724) (lf 14228750536) (lf 13282196226605859799080) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 136354072559706) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 132506252353741) (lf 16443662517)) (node (lf 5570453523) (lf 132503030833297) (lf 53332287348821) (lf 3162407)) (node (lf 32437673631771) (lf 66524279136281) (lf 6376054815) (lf 3440993)) (node (lf 720663361889681550) (lf 5436416071) (lf 1630362445917470794) (lf 123154966773776))) (node (node (lf 13624500363) (lf 102815948431499) (lf 50033618214931) (lf 136905574121656)) (node (lf 954862087250813074) (lf 102816485367955) (lf 51133398278171) (lf 3424567)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 15101198496) (lf 3178857)) (node (lf 123705863954589) (lf 7181279307) (lf 132507057873069) (lf 102265050841116))) (node (node (lf 2080497675) (lf 12684992683) (lf 1089988771796639890) (lf 8657969249)) (node (lf 87421443301523) (lf 7852236853) (lf 1810525) (lf 3195205)) (node (lf 8043618172539877081226) (lf 12685107373) (lf 1612345848116068390) (lf 3506545)) (node (lf 12081004712) (lf 7315497035) (lf 13577380161131920359472) (lf 133051511095326))))) (node (node (node (node (node (lf 141838208024582) (lf 119858981978166) (lf 141838208024582) (lf 141838208024582)) (lf 30239724199943) (lf 14832738507) (lf 132506990739664)) (node (lf 3154370575) (lf 15906349229) (lf 7852433491) (lf 3285391)) (node (lf 100615582834823) (lf 12685090997) (lf 12839352759550854397980) (lf 3342663)) (node (lf 51131384602653) (lf 1532087) (lf 1044962122311188646) (lf 3506547))) (node (node (node (lf 13355835527) (lf 1917034) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 1712209) (lf 134156727763122)) (node (lf 7674566190327676371080) (lf 1450033) (lf 47834326425623) (lf 3490079)) (node (lf 101715094462613) (lf 101717107957911) (lf 14832803997) (lf 3359067)) (node (lf 18144022454287) (lf 6912925767) (lf 136904835915945) (lf 3408255))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 132505178546321) (lf 2039929)) (node (lf 12013723795) (lf 32439284441139) (lf 53332287348761) (lf 3408175)) (node (lf 32437673615379) (lf 136901614297257) (lf 53332555735073) (lf 3162467)) (node (lf 18144022437905) (lf 5436416009) (lf 129758144512202) (lf 86871619387416))) (node (node (lf 95117487743115) (lf 837765199746654346) (lf 12470512453668838203410) (lf 16443482301)) (node (lf 30238650343447) (lf 133603213598867) (lf 12765570287405265141786) (lf 3391803)) (node (lf 120407194820755) (lf 12550824107) (lf 194621209395299) (lf 3441003)) (node (lf 123705863938201) (lf 12175328519691929477130) (lf 132507057627309) (lf 128653330300956)))) (node (node (node (node (lf 9799024774) (lf 1523770) (lf 9799024774) (lf 9799024774)) (lf 10847144912192706764806) (lf 15906513101) (lf 1085497268139327664)) (node (lf 783713206245908618) (lf 26941189316623) (lf 6241820693) (lf 3449251)) (node (lf 118209782145171) (lf 16443220149) (lf 15101305051) (lf 3440975)) (node (lf 103914386186389) (lf 1499295) (lf 66528037642343) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 7583965257) (lf 66528306159669)) (node (lf 1204243) (lf 62125695688721) (lf 12617996332616565440534) (lf 3277089)) (node (lf 720660063086346376) (lf 12282388631) (lf 6510338135) (lf 3490139)) (node (lf 10551960966121102983182) (lf 12027736550504451858438) (lf 136904835670185) (lf 3539327))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 1080978823225868432) (lf 66527500640313)) (node (lf 14161436819) (lf 32439284424723) (lf 66526963769429) (lf 3522863)) (node (lf 50031738740763) (lf 833265998702641304) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 53328528777241) (lf 13490512009) (lf 1941613) (lf 119856968712216))) (node (node (lf 918828892453707914) (lf 3288703019) (lf 133605361361107) (lf 16376365244)) (node (lf 47830836371475) (lf 1089973376486105234) (lf 120410684874907) (lf 3522875)) (node (lf 120409073868947) (lf 33539064504349) (lf 16242262243) (lf 3244397)) (node (lf 1008894837821505688) (lf 129207314768011) (lf 62129722695729) (lf 1294366)))) (node (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 8707854109071898132620) (lf 1666395641519816754)) (node (lf 26940249612303) (lf 1360113478899384334) (lf 16443482325) (lf 3383707)) (node (lf 6715326495144419672198) (lf 31339772796951) (lf 14832853197) (lf 3277139)) (node (lf 6936696433977169445004) (lf 1679561) (lf 66528037642313) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 62128917192781) (lf 136905641320661)) (node (lf 5570224147) (lf 97318524493969) (lf 14430126230) (lf 3260709)) (node (lf 1269787) (lf 1515577) (lf 778331) (lf 3293533)) (node (lf 10805829783) (lf 117661167575174) (lf 1925227) (lf 102264245534736))) (node (node (lf 13624270987) (lf 10994736874783114616842) (lf 63228026200147) (lf 13872528070709319761976)) (node (lf 99516339658901) (lf 11289920813158069854226) (lf 66526963769369) (lf 3309875)) (node (lf 87421711769739) (lf 33539064422427) (lf 123709823778976) (lf 3457383)) (node (lf 10625756950164750401552) (lf 1044949476249747592) (lf 1639371844329504812) (lf 133051108442136))) (node (node (lf 2080514063) (lf 7315267629) (lf 133605361344659) (lf 25636634718)) (node (lf 47832447049751) (lf 7852171315) (lf 120960977551514) (lf 3350935)) (node (lf 8043618172539944263826) (lf 103916399665309) (lf 56631493189671) (lf 3375473)) (node (lf 1417385) (lf 1679437) (lf 13577380161132188991536) (lf 126454441230366)))) (node (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 1035927981128999046) (lf 1504253957957566534) (lf 134706483585203)) (node (lf 97316511015053) (lf 97318524477583) (lf 1761367) (lf 3359007)) (node (lf 48932092911641) (lf 1396146674501730326) (lf 123709890928797) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1630279) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 123709085556881) (lf 16712114389)) (node (lf 10403094675) (lf 132503030800529) (lf 66526426882133) (lf 3211559)) (node (lf 50029859676187) (lf 11511025036863824265240) (lf 778271) (lf 3473761)) (node (lf 1318945) (lf 5973286983) (lf 1630362445917470762) (lf 126453501706256))) (node (node (lf 7453250302387237781643) (lf 129205167038635) (lf 63227757748243) (lf 16712106168)) (node (lf 954862087519248530) (lf 133603213615283) (lf 51133398212635) (lf 3473719)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 1859683) (lf 3211625)) (node (lf 88521357598865) (lf 58829979623499) (lf 15906726093) (lf 1277980))) (node (node (lf 3154239499) (lf 15906218155) (lf 1089990970819895442) (lf 3162371)) (node (lf 100615582834835) (lf 12416622771) (lf 53332555817045) (lf 3227973)) (node (lf 1286173) (lf 12685107357) (lf 1612345298024710182) (lf 3539313)) (node (lf 1368103) (lf 6241787981) (lf 132507057856721) (lf 1425454))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 15906480331) (lf 132506990739632)) (node (lf 87420906365067) (lf 15906218125) (lf 6241853525) (lf 3293443)) (node (lf 118207768879239) (lf 12416622741) (lf 12839366271999003951132) (lf 3342667)) (node (lf 103914654638235) (lf 1532079) (lf 127558852591782) (lf 3539315))) (node (node (node (lf 11208417415) (lf 1966192) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 6510223437) (lf 133605831098546)) (node (lf 7674638256168252850316) (lf 26941189365777) (lf 12617996333166656897094) (lf 3522847)) (node (lf 101715631349911) (lf 12416639143) (lf 14832738461) (lf 3391835)) (node (lf 18144022421519) (lf 5839052807) (lf 136905372803273) (lf 3441023))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 58827026571307) (lf 132506252353681) (lf 70926621122649)) (node (lf 14161207443) (lf 63225610018867) (lf 66526426882121) (lf 3440943)) (node (lf 50029859659795) (lf 136901614297241) (lf 53332287299617) (lf 3228003)) (node (lf 53328528793625) (lf 7047159881) (lf 129758144512170) (lf 102264782405656))) (node (node (lf 95118293049483) (lf 1053944579064430763) (lf 120410953392339) (lf 15906611389)) (node (lf 47830836387863) (lf 837769598330101906) (lf 121510733439179) (lf 3440955)) (node (lf 102815008776331) (lf 12550824091) (lf 133606435250403) (lf 3457387)) (node (lf 123705863938193) (lf 129207314784459) (lf 1080994218401956012) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 14027432077) (lf 1990771)) (node (lf 783713206245908614) (lf 25841409253391) (lf 14832804051) (lf 3482023)) (node (lf 118208171532423) (lf 16443154581) (lf 123709890977949) (lf 3457359)) (node (lf 121506572230797) (lf 1433759) (lf 62129454243881) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 136353804124246) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 7584096337) (lf 1675403390463148084)) (node (lf 1812111379) (lf 11216124826914660876304) (lf 118211661586583) (lf 3178789)) (node (lf 828750302635278484) (lf 100617327796375) (lf 794719) (lf 3539291)) (node (lf 10551960966121102950414) (lf 127008023060679) (lf 1080992019110232232) (lf 83572547584016))) (node (node (lf 13624254603) (lf 58827026554891) (lf 1728595) (lf 13872528070710125199448)) (node (lf 7748434236364146507923) (lf 63225878470707) (lf 53332287332377) (lf 3244337)) (node (lf 50031738707987) (lf 1116994424628740264) (lf 106390194929471083827036192) (lf 3359079)) (node (lf 53328528777233) (lf 15638077641) (lf 62129722712141) (lf 123155503644696))) (node (node (lf 918828892453732493) (lf 4094009387) (lf 133605361377491) (lf 15839494332)) (node (lf 47832446984211) (lf 1482805) (lf 120960977617098) (lf 3178813)) (node (lf 120409073868939) (lf 33539064438813) (lf 1892455) (lf 3309933)) (node (lf 368681) (lf 128657491853515) (lf 62129722499121) (lf 117658348077086)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 5436432399) (lf 1666395641519685682)) (node (lf 44533509398543) (lf 1360112928808026126) (lf 14832803989) (lf 3522833)) (node (lf 7896026205551422750854) (lf 30239992635415) (lf 121510733389981) (lf 3342675)) (node (lf 8117288054694580748428) (lf 1745097) (lf 13282160193960348811304) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 62128917192777) (lf 136905641320629)) (node (lf 3422773267) (lf 132503030849705) (lf 14430027926) (lf 3309861)) (node (lf 17044376608787) (lf 66524279136309) (lf 6376087583) (lf 3318163)) (node (lf 10671579287) (lf 126457260597382) (lf 59930565173323) (lf 1179664))) (node (node (lf 11476885643) (lf 10994736881380184383498) (lf 63227623530515) (lf 136905641238713)) (node (lf 117108525703317) (lf 11289920815357093109778) (lf 1794139) (lf 3359031)) (node (lf 120407194837147) (lf 32439015923739) (lf 15101296800) (lf 3506535)) (node (lf 88521357631641) (lf 1663051) (lf 16175177963) (lf 136349643374616))) (node (node (lf 3154255887) (lf 7315365933) (lf 1089990970954121427) (lf 8658034801)) (node (lf 47832446984199) (lf 4094107701) (lf 990912328639266970) (lf 3547567)) (node (lf 8043618172539944263818) (lf 12685107381) (lf 1612345848116297798) (lf 3457393)) (node (lf 1482921) (lf 5436448843) (lf 13577312604388730732592) (lf 128653464518686)))) (node (node (node (node (lf 13355786375) (lf 1785946) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1504253957957566478) (lf 133605898215603)) (node (lf 114908697043081) (lf 11879702671) (lf 48934106587207) (lf 3408159)) (node (lf 84628054252200188107210772) (lf 1396146124410372118) (lf 15101305037) (lf 3473751)) (node (lf 8117414157133615890572) (lf 5839069255) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 1812062219) (lf 128657893703776) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 132505178579089) (lf 16712114357)) (node (lf 12013707411) (lf 797232803100295312) (lf 48934106603545) (lf 3309863)) (node (lf 32437539397651) (lf 101717107974297) (lf 1843297) (lf 3490145)) (node (lf 18144022470681) (lf 7047028807) (lf 1630362445917274154) (lf 128652524994576))) (node (node (lf 15944059559947) (lf 102816082649227) (lf 63228026183699) (lf 16712007864)) (node (lf 1237015) (lf 133602810945683) (lf 12765570287955625001034) (lf 3506487)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 63229100089443) (lf 3309929)) (node (lf 123705863954585) (lf 7181393995) (lf 15906726061) (lf 119857237147676))) (node (node (lf 25840603750407) (lf 12685025453) (lf 1744981) (lf 3187075)) (node (lf 118207768879251) (lf 12685058227) (lf 53332555817037) (lf 3260741)) (node (lf 33537319477275) (lf 12685058205) (lf 128108608643271) (lf 3391859)) (node (lf 30239724216359) (lf 7315529805) (lf 132507057856689) (lf 136351119769646))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 13758980237) (lf 132506990543024)) (node (lf 96216999387275) (lf 8707709976289488486540) (lf 7852466261) (lf 3326211)) (node (lf 118209782161559) (lf 16443187381) (lf 123709890978005) (lf 3359055)) (node (lf 121506840682651) (lf 1532063) (lf 127008761233574) (lf 3178869))) (node (node (node (lf 13355901063) (lf 1982578) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 7583965261) (lf 2007157)) (node (lf 7674638256168252850312) (lf 62125695688749) (lf 12617996333166656897046) (lf 3178785)) (node (lf 101715631349909) (lf 12416639127) (lf 8265136760400524181660) (lf 3440987)) (node (lf 17044242358287) (lf 6912794631) (lf 136905372803241) (lf 3473791))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 58827831877675) (lf 1080987069898653896) (lf 66528305946681)) (node (lf 12013756563) (lf 63225878454323) (lf 48934106505241) (lf 3457327)) (node (lf 32437673615371) (lf 136901614280857) (lf 106390194929471084095537232) (lf 3260771)) (node (lf 53328528793617) (lf 14027399367) (lf 129758144315562) (lf 1245208))) (node (node (lf 95118293082253) (lf 1053944579064422538) (lf 133605092925651) (lf 16376496348)) (node (lf 47832447000599) (lf 1089973376620331187) (lf 121510733439131) (lf 3473723)) (node (lf 120407194820747) (lf 846779546229620890) (lf 15705358563) (lf 3506539)) (node (lf 123705863905425) (lf 120410282221707) (lf 1974385) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 15906611405) (lf 63228563054643)) (node (lf 783713206178758790) (lf 1360113478899417126) (lf 16443416787) (lf 3514795)) (node (lf 118209782210711) (lf 1499191) (lf 14832853205) (lf 3490127)) (node (lf 121506572181645) (lf 102266796621982) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 123159932829786) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 6510223377) (lf 1675405039931916340)) (node (lf 1812127763) (lf 97318524526737) (lf 14430126278) (lf 3195173)) (node (lf 828750302635278472) (lf 12282290327) (lf 6510338079) (lf 3178845)) (node (lf 10551960965571011592206) (lf 118210990497927) (lf 1117020816129196200) (lf 85771570872336))) (node (node (lf 10403045515) (lf 58827831861259) (lf 50033618231379) (lf 13872528070710125199416)) (node (lf 86321931657363) (lf 63225610002451) (lf 66526963769417) (lf 3162419)) (node (lf 50031738707979) (lf 1531963) (lf 123709890896033) (lf 3408231)) (node (lf 53328528744465) (lf 14027399305) (lf 62129722712109) (lf 128653061865496))) (node (node (lf 1171471) (lf 7315234859) (lf 120410953375891) (lf 134156258083004)) (node (lf 30238650327047) (lf 3825639475) (lf 990912328639266970) (lf 3244349)) (node (lf 6862900449933387776138) (lf 1423171021246464044) (lf 57731273482279) (lf 3342701)) (node (lf 434217) (lf 119860459298954) (lf 70926084153425) (lf 119857371365406)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 819750800968704134) (lf 5436399631) (lf 1666395090623021106)) (node (lf 82209907429036952849072140) (lf 11879702699) (lf 16443416725) (lf 3277079)) (node (lf 1253401) (lf 1396146674501828646) (lf 14832853149) (lf 3359063)) (node (lf 8117414157133615939732) (lf 1745101) (lf 13282196222757367775272) (lf 3539321))) (node (node (node (lf 900812294115631238) (lf 133055537627226) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 62128917192721) (lf 16443662549)) (node (lf 5570256915) (lf 132503030849681) (lf 118211594469526) (lf 3326245)) (node (lf 17044376608779) (lf 66524279136297) (lf 778327) (lf 3375457)) (node (lf 10671579279) (lf 1646665) (lf 59930564976683) (lf 119856431841296))) (node (node (lf 13624369291) (lf 129204361732267) (lf 63228026216531) (lf 16712106216)) (node (lf 810733705035423890) (lf 133602945179827) (lf 51133398278219) (lf 3408183)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 123709823778976) (lf 3539303)) (node (lf 88521357631633) (lf 6107537483) (lf 132507057873101) (lf 86871887822876))) (node (node (lf 25840603750411) (lf 11879686315) (lf 981902380739747986) (lf 8658034785)) (node (lf 84023517546404981246148614) (lf 7852204085) (lf 120410617757850) (lf 3178821)) (node (lf 8043618171440365453450) (lf 103916399599773) (lf 1612345848116297766) (lf 3482023)) (node (lf 1482925) (lf 6241755211) (lf 13577380161132188794928) (lf 131951999451166)))) (node (node (node (node (lf 10134610055) (lf 1835104) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 1504253957957533710) (lf 134156727894226)) (node (lf 114910844559497) (lf 11745452199) (lf 48934106587159) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 12416639155) (lf 123709890863261) (lf 3490135)) (node (lf 1302559) (lf 6912811079) (lf 132506789404841) (lf 3359103))) (node (node (node (lf 2885804043) (lf 131956428636256) (lf 2885804043) (lf 2885804043)) (lf 8560118009301034123400) (lf 132506252353737) (lf 16443416757)) (node (lf 14161191059) (lf 1080961229026328744) (lf 53332287348809) (lf 3244331)) (node (lf 32437539397643) (lf 136901614297269) (lf 53332555800657) (lf 3514795)) (node (lf 18144022470673) (lf 5973352521) (lf 1630361895557480490) (lf 131951059927056))) (node (node (lf 42333143965709) (lf 129204361715851) (lf 12470404365078758055954) (lf 136905574121656)) (node (lf 17044108140563) (lf 133603213631667) (lf 12765570287955625000986) (lf 3522871)) (node (lf 120409073885339) (lf 12685107379) (lf 194620672491619) (lf 3342697)) (node (lf 123705863954577) (lf 6107521035) (lf 16175177933) (lf 123155772080156))) (node (node (lf 2080497671) (lf 11879686285) (lf 5973385299) (lf 3195139)) (node (lf 87421443301511) (lf 12148170901) (lf 53332555816989) (lf 3293509)) (node (lf 51129505521691) (lf 12684992669) (lf 127558852821190) (lf 3424627)) (node (lf 56628003282983) (lf 7315628109) (lf 132507057660081) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fea426c46d095d 0x106a427c7b50556 0x12ba428c42d0a5a 0x1e843a648538736) (w 0x1a6e3d0869a8e9b 0x212c41f84d30fa1 0x212e0a581a88fa3 0x15fa42ac7950f25)) (q (w 0x1e5439c48578aca 0x19442a687398f26 0x21662c5864c8f27 0x216e0d6869b0e6d) (w 0x1a4e349879f0ce5 0x1e7a42ec7a10f21 0x19cc39b879f8f42 0x1d4a430c54d10bf))) (q (q (w 0x21962bd88638d1a 0x19cc3cfc79f0f21 0x1b5642e86d490cf 0x1a9242ec2310b61) (w 0x1e3c3b548698d22 0x21ae1c885d10df6 0x170a436c205051d 0x1ea4339486f8c32)) (q (w 0x19cc34887aa90e3 0x1ddc35046a58d4a 0x41425a48738d8e 0x21de0a581aa90eb) (w 0x2a43cc24b0521 0x1e64367487b85c6 0xb4e0f882d30d5a 0xed2367c3c70969)))) (q (q (q (w 0x38c0d6487d878e 0xbec172487f838a 0x9e413d86689103 0x2216285881e9107) (w 0x17543014887903a 0x222e2ea85c69113 0x170a446c6310c45 0xdec405488f8baa)) (q (w 0x224e2d286569123 0x1cf244ac1010255 0x1ddc38648978e7e 0x226621f85588e1b) (w 0x1b24387c73f0e1d 0x1b6634586d88d93 0x56444dc15d0015 0x1cdc3d08722913b))) (q (q (w 0x1ba634786e88e47 0x1caa371c79d0dc5 0x1a2438046e98dd2 0x19ca44fc6b70722) (w 0x14641cc47a58f4a 0x1a3436348a18a3a 0x5d400481729147 0x5d60b3800a82e7)) (q (w 0x1b5418d48a582c6 0x229e34786dc8dab 0x1c6a454c6a30636 0x22ae34f871b8f2a) (w 0x1e8438b48ad8952 0x22be36c869e8e2f 0x1dee2fc86910ef5 0x229e35188a70639))))) (q (q (q (q (w 0x19cc36387770f4d 0x1b2a458c2930d8f 0x1c6c38548b38d22 0x22de20f84a9116b) (w 0x1cda45cc5130731 0x1a3c35147178e2e 0xb5434186d08d1f 0x1bdc1c846838d66)) (q (w 0x7c434486b68d47 0x1ade318865a8d13 0x12ca368c3871015 0x18c431048bb88de) (w 0x22fe2b285c4917b 0x1cdc383c7a10e0d 0x23063ce87248f43 0x22841cc84390aa1))) (q (q (w 0x196c32e863b0b4a 0x23163a885789187 0x20a2463c6310cad 0x1c3435048c98cea) (w 0x2312466c41f1197 0x177c303468b8d16 0x207c33b8828918b 0x2346431871c919f)) (q (w 0x1c2a469c8ad0359 0x115c41848d58f2a 0x115c4134831908a 0x162c2bc48d7903a) (w 0x22de45b881a91b3 0x6b246dc55d0fe9 0x12ca439c29310e6 0x8c430448dd88d2)))) (q (q (q (w 0xf342d748df8456 0x1ea2470c6070c0a 0x1a940d647a98e7e 0x2396346877491c7) (w 0x239e13c82830b8d 0x13da474c24b06b5 0x1e543bf48eb889a 0x282372c6e511db)) (q (w 0x1812025c04b00a2 0x8cc15e48ef8b96 0x23ce232839891e3 0x1b5e3be879d0dad) (w 0x2a47ac23b07a5 0x19ea47bc10d0212 0xc35688f98f32 0x91412688fb83e2))) (q (q (w 0x23f62698650848b 0xa5247fc79d0ef9 0x1e743a749018496 0x19ec001474f8efa) (w 0x1e74361467b8cfa 0x206412587fc8cfb 0x1ff60b484f08d87 0x170a348c6910dd5)) (q (w 0xce447e46eb8ab6 0x240e102857a91fb 0x1722346c68d0db5 0x1722482c05500ae) (w 0x1712483c05100a6 0x189c33349098baa 0x243616688109217 0x22e2487c5d50ccd)))))) (q (q (q (q (q (w 0x244627688b98a1e 0x242a33ec67d0ef9 0x19aa3bec6110b96 0x13c2485c4f90c4e) (w 0x1ddc3b2416b82d6 0x199a48ac6e71227 0x1d4a48bc66d0616 0xb341ac468d8d1a)) (q (w 0x246612585bc8ea7 0x24562de891506b5 0x11e23b0c79d0ec1 0x172c336491b891e) (w 0x1dfc3ca8762923b 0x247e30885b90eff 0x180a490c69106ad 0x7ec2c149238b3a))) (q (q (w 0x2496249866c8b07 0x13b427980c902e9 0x24a62c48656924f 0x206a495c3391051) (w 0xe2c3f5492d8a6e 0x24c623684f6925f 0xe623cac7950ea1 0x14cc40e49338a12)) (q (w 0x24de296881e926b 0x13c249cc8bb0015 0x14ec3f5493b8806 0x24fe1e68550927b) (w 0x16ba496c4b51259 0x16be3018607046e 0x155a4a0c4b31035 0xf1c1cc494383b2)))) (q (q (q (w 0x154425a8401128b 0x12cc23284e5128f 0x14dc40f881d1036 0x208a4a4c52d0a66) (w 0x6c4279494b8b92 0x253e2e38822929b 0x24ca4a8c48d0731 0xebc2a889338a0e)) (q (w 0x14dc3f5881b114a 0x254e40e892d0a76 0x221a4aac38b1001 0x20744a984f30a7a) (w 0x15524a9c5331292 0x207427989578362 0x24f649e89490a66 0x10241cc85071269))) (q (q (w 0x24b44a983c7127a 0x15744114507926e 0x221249ec821125b 0xd2a442c9370a7a) (w 0x1df42dc49498466 0x254e0d985548efb 0x221449b853b0fd6 0x1a3418d45078a0e)) (q (w 0x195a442c5790d1b 0x256e2c489598c4e 0x16b24aec2fb0695 0x257e32b865b0476) (w 0x16f2283c5071269 0x1dec36549359226 0xc47c86f68d97 0xb2c47d46f78722))))) (q (q (q (q (w 0x12342aa42c38586 0x10fc1cc477b8966 0x1564204855491f3 0x227e44f81f092c3) (w 0x15324b1c3690cd9 0x1cfc3bc4965886e 0x259e23684b28ef3 0x25a628983e509e5)) (q (w 0x13c44b5c4930c3d 0x142c335496d88d6 0x16ae2d5865692df 0x25c632b823b0cb5) (w 0x13da341c68303e1 0x3940d4493b9276 0xb7c31249738a72 0x1e763ce869c92eb))) (q (q (w 0x1e7e339879f0ca1 0x1e8a4bbc85f0a91 0x19cc26e89799182 0xf5c1ef86f692f7) (w 0xf341e3858492fb 0x26062b2861e92ff 0x13c4276805707e1 0xc6445781ac9307)) (q (w 0xc0c14181f8930b 0x261e32d89710cce 0x15442aa81e50895 0x185a4c4c397072a) (w 0x19321aac5bf06aa 0xe24c5c5890c4e 0x18224c6c01d0796 0x1c5c2a6498f8b36)))) (q (q (q (w 0x1e7439247178952 0x52c270884b0e4b 0x116422786f68f3b 0x1e9e3d386729323) (w 0x162430449938eee 0x23e621c88f8932b 0x265e1ee813b09c1 0x13743b287770e51)) (q (w 0x6a23b2c3dd0b7e 0x11941f747778272 0x6fc3e049998732 0x6401c499b8f5a) (w 0x1e0a00cc0a9014a 0x267639586110e7e 0x1cf24cfc5db0b85 0x10b42a5473d8ef2))) (q (q (w 0x268645783188ef3 0x17c24d1c5d903f1 0x13fc4bb49a5885a 0x22b645681a8934f) (w 0x26a6107859f0b01 0x8624d5c4290a99 0x1ea438f49ad8456 0x26be25487a98ce6)) (q (w 0x19ca4d8c6a51095 0x1c041c847a38f46 0x26ce2fd86568e03 0x26ba38fc73f0e3d) (w 0x79c2ac49af81e6 0x26de34887aa936b 0x12ba4dcc67306ba 0x1bd436f49bb876a))))))) (q (q (q (q (q (q (w 0x19cc18c87ab0dbf 0x26fe0738339137b 0x270625780270965 0xc724e1c3450cb5) (w 0x27044dd49c58dbe 0x271e1a1865c9377 0x26e24e4c86710b1 0x264c3ba49cb8296)) (q (w 0x264e1d184a48eeb 0x15424e6c0f30351 0xe644e7c40f0816 0xe8c3d484a493a3) (w 0x27562c5857493a7 0x19724ebc3d50b91 0x27662d18581045a 0xe424edc31f0c41))) (q (q (w 0x84400546fb8df6 0x10b442f85468423 0x160401483b293bb 0x21742c349df8afe) (w 0x166c32b485d8afe 0x278e318866693c3 0x28a1aec14b06b9 0x142427649e5805e)) (q (w 0x156c2ba49e787ca 0x27ae0a584e093d3 0x194a37fc6ff0721 0x9cc435486790ce) (w 0x1ce639c864c93db 0x15d42bd82230b31 0x27be13b82628447 0x27c622c844f12f9)))) (q (q (q (w 0x13da395c73f0e55 0x26dc339473f82da 0x27ce2c48574936f 0xd624fac0f30631) (w 0x143c33349b7936e 0x170c02c83ee93ef 0x23543a849f98b8a 0x235628c86668ea3)) (q (w 0x25e426f49fb8c6e 0x228433349798ce6 0x27fe1d1841a93fb 0x98a500c3a310a1) (w 0x166c3014a0384f2 0x281e03981aa940b 0x6aa504c39b083d 0x2162466c073119a))) (q (q (w 0x14bc43f48598cea 0x282e07e88dc90ff 0x212a47ec67711f9 0x19e44b2484b8a6a) (w 0x262628d898892cb 0x233238bc52b0e2d 0x141c45b48cd8a76 0x1a163428002916f)) (q (w 0xa343c6870005 0x1a04001467f8cfe 0x1a0635681f08007 0x7c2356c6af03e1) (w 0x1acc0f846af8d62 0x7c635a81f08d63 0xe42359c6f90721 0x1eac33943918dfa))))) (q (q (q (q (w 0x1a5637a86948ce7 0x1d0a34cc6f50d31 0x1e6435c46b58f32 0x19fe3cd867e8d73) (w 0x1aca356c79b0d59 0x1e3c3a246b38f36 0x1abe3c786ae8deb 0x1d1a37cc78f0df5)) (q (w 0x1dc400146fb8ee2 0x1ac63b886b08007 0x1cca1c8c7710721 0x1cd434246fd8e6a) (w 0x1bfe39a86fe8d0b 0x2732343c6f30d0d 0x14d43ce46f38a72 0x1cd629c89ae8e67))) (q (q (w 0x1d0e26284bb0dfd 0x1e8a3a2c4030aa1 0xf744ff47479182 0x1e3e46087088ee3) (w 0x138a3ccc3231101 0xf744bd479b87ba 0x11dc06586208f3b 0x25ee20786068f57)) (q (w 0x1b4a399c3dd0e65 0x4ec37946d38d0a 0x27362ef85ae935f 0x18924b5c48d12d5) (w 0x6aa4ffc621091e 0x283e2108a0d9196 0x284633582830bc9 0x3ac34348d591aa)))) (q (q (q (w 0x2782509c1ad01e2 0xe7437b4a158c66 0x156c2dc4a17874a 0x286e343874a9433) (w 0x6a250ec1e50aad 0x1a1c38a4a1f8d4a 0x288e0fd85849443 0x1072512c0dd0371)) (q (w 0x28360398431141a 0x16e2513c13b12e5 0x41c2594a298ec2 0x4cc22684f09457) (w 0x28be2358982945b 0x1c2a518c1bf1199 0x28d63088a3391da 0x1d5251bc45d12f9))) (q (q (w 0x15d426e8a398e56 0x108251dc3dd0746 0x123c3354a3d8e1a 0x290606e84b4947f) (w 0x25f2521c0e7094d 0x1842522c3a5073a 0x1842523c55b0c4e 0x1bfc3b64a4991fe)) (q (w 0x293650d855e9497 0x13ca527c44b0aa1 0x3040054a5182d2 0x295625989c114a7) (w 0x2a52bc6a5140d 0xc0c0fc4a59820a 0x2846508866694b7 0x18ec3334a5d8c76)))))) (q (q (q (q (q (w 0x11341ea84ec94bf 0x298e22684b294c3 0x15d2532c6270cb5 0xc2c3364a678746) (w 0xc2e185864094d3 0x1372535c8ed0e4d 0x2ec06c499d933a 0x180a536c19d0332)) (q (w 0xc2c3364a6f8b12 0x1134257430b8cce 0x170a538c4dd0736 0x108c3014a738806) (w 0x28662e58a1894eb 0x12ca53bc2290b29 0x14941cc4a798202 0x29f63368a7b8a46))) (q (q (w 0x7e23b7c6890edd 0x31423d4a7f8572 0xeb4540c4b5095e 0x2a162ce857e9507) (w 0x1fc3434a87875a 0x2a0e1ca8a829513 0x137a545c55b0c25 0x6cc2594a8d889a)) (q (w 0x2a461d6857e951f 0x12d2549c1070969 0xf1c3014a95875a 0xf343024a978792) (w 0x40425a4a998c0e 0x12a400684209537 0x15942e14a9d874a 0x194c17b862c953f)))) (q (q (q (w 0x18dc233861e9543 0x2a86550864c9547 0x1882552c3ad0b09 0x2aa616b8aa78c72) (w 0x2aae2ea85df1305 0x2ab61fd83f70835 0x106c020800d0d0d 0xfac2794aaf883e)) (q (w 0x1812559c15d1563 0x29dc3284ab584fa 0xdf40fc4a778c9a 0x1be43988502956f) (w 0x175c1f285c29573 0x106c02083e29577 0x101c0514abd883e 0x2b060f080a2957f))) (q (q (w 0x27b2561c46f0015 0x162c2f885f907fe 0x2b1e1cd84b4958b 0x2b261ff83f70b71) (w 0x1612565c3ad095d 0xeb42ce84b3065e 0x2b3e3238614959b 0x8fa568c15d1261)) (q (w 0xf242c0423f8066 0x21bc4874ad38b0e 0x100c4fc486f8baa 0x12d256ac565153e) (w 0x2a5c2574ad78762 0xb6c3104ad98baa 0x18643344adb8c72 0x41407e800a95bb))))) (q (q (q (q (w 0x2b7656e89f895bf 0x2b8627980c908f1 0xe5c28483e513ce 0x2b8e2e5860a93cf) (w 0x2b961ca83c71501 0x298a571c58915c5 0x113430a4ae781ba 0x2bae1ea84f295d3)) (q (w 0x13ca576c5df0615 0x11e400480c907e2 0x16742b44aef9306 0x2bc62ea888913f2) (w 0x2bce28a85110731 0x1afe35786bf04a5 0x12d257ac10d15ad 0x217c2a54af7821a))) (q (q (w 0x2be6014821690bf 0x1df257dc5df0ccd 0x13c4279844d07aa 0x160457c857e8efb) (w 0x2bf6199865a95f3 0x276432e832515f1 0xf941cc4aff8b02 0x175c21e86029603)) (q (w 0x116c07584aa9607 0x2c1e2d28398960b 0x2b5a548c5a11521 0x25444dd4b098222) (w 0x2c3611981f89617 0x296a570cae109d9 0x2c3e32d897111ce 0x2c462ee88e70cd9)))) (q (q (q (w 0x13c2589c34903f1 0x166c57f4b1582b2 0x18f419f865895ff 0x1af634286bc962f) (w 0x19aa4cfc3e5133d 0x1c1258cc63d06ea 0x2af403c807f0d0e 0x2af61d18b05083e)) (q (w 0x2c163d288ed0c21 0x196a58dc5890afd 0xdfc3364b1d867e 0x195a590c5dd163f) (w 0x168c4e34b238c76 0x2c9e119865c964b 0x2ca62ea85a70c0a 0xaf2595c033025d))) (q (q (w 0x10043a24b2d84ee 0x2cbe47c88888e8b 0x2cc61be837f03f1 0x264a51bc453146d) (w 0x1ea63d48b3388ae 0x278a58ec6351639 0xae43054b359172 0x2ce6141866a966f)) (q (w 0x31c18f836505c9 0x6a259dc62305f6 0x10142764b3d81c6 0x10241cc4b3f881e) (w 0x18d416d86229683 0x2d1603380a09687 0x278c334837b0a4d 0x17843344b478c62)))))))) (q (q (q (q (q (q (q (w 0xe642ef89e29693 0x2d3623588b91697 0x98a3d5c7ab0c3d 0x18ec4af4b4f84f6) (w 0x123c1cc4b51872a 0x2d5631d839896a7 0xe62521c4c31485 0x297c1cc4a5d94ba)) (q (w 0x2bcc2794a5f9172 0xe642ed830a96af 0x34606880cc96b3 0x15da5adc3950a4d) (w 0x6b2100c5910402 0x1cac2704b5d81e6 0x18cc30f4b5f90e2 0x2d8e23884b296c3))) (q (q (w 0x212a5b2c2330c11 0xbf41724b6781e6 0x2dae313862296d3 0x195a5b6c40312a1) (w 0xb0430b4b6f8b42 0x2dce37f878a96e3 0x153258ac4731629 0x189c30a47398e72)) (q (w 0x2bb61cb8aec96eb 0x168c5bbc3490cb9 0x2dee115821696f3 0x129a39ec73d0bf1) (w 0x5440dc4b7d88ae 0x2e0622b84a496ff 0x2d62374c6e906b5 0x18f432d4b599142)))) (q (q (q (w 0x2e1607189849707 0x180c5c3c6610cad 0x292438c4b898b4a 0x2e2e348835a9493) (w 0x297a5c6c6df0635 0x10e421f863b1366 0x50426f4b8f91f2 0x21762b2885c9723)) (q (w 0x2e4e01280c50015 0x28263838a090969 0x13825cac5650b91 0x51c3434b9787ba) (w 0x5243424b998286 0x146c1cc4b9b828a 0xff42e9451f8a3e 0x231621e88c4973b))) (q (q (w 0xa6e010829b16f5 0x2dee27980c909d9 0x1602469c0e511a5 0xf742df4b9f841a) (w 0x171420283ee9743 0x2dce5b98aa09747 0x28c05282351319 0x66405d819c931b)) (q (w 0x8f41e88018974b 0xa043364ba78152 0xf642de4ba984fa 0x2eb613e86069757) (w 0x2ebe09d85350355 0x18425d8c8b909e1 0xc041744bb38e9e 0x184436b831a976b))))) (q (q (q (q (w 0x195c32e86270666 0x7cc15888e08daf 0x1b2e3658292976f 0x2a5dcc4010891) (w 0x12345a04bbb8186 0xb925dec4f709e6 0x189430f8bbf8602 0x2f0e23686249783)) (q (w 0x11b430f83010c49 0x2f141728624978b 0x8c410b4bc588da 0x4b25e3c57f0b0e) (w 0x1bc5124bc9819e 0x2f2e1d68bc6944b 0x2d3e2e48b4f0b85 0xe625e6c39b0af5))) (q (q (w 0x7ec4bf4bcf875a 0x81c0ff88fa97a3 0x19a4207852683ff 0x15743084bd38cd6) (w 0x2f5e166861497ab 0x18525ecc5890aed 0x22cc1474bdb91fe 0x2f7e166831697bb)) (q (w 0x157a5f0c3c90969 0xc0c1a54be3840a 0x161a5f2c65b12e2 0x13ca010c0210046) (w 0x2fa60aa8be78a2e 0x2ec25f5c48d08f1 0x2ec25f6c39908d6 0x28fe1ca850f147e)))) (q (q (q (w 0x195a4cac4231329 0x15743094bef93e6 0x2fce2d2860297e3 0x7e42ee83790cd1) (w 0x196c4b8888105f6 0x18c4310861f0196 0x171420285c897eb 0x1d404187b0880b)) (q (w 0x2fe621885f897ef 0x129a5fdc08311c5 0x71c3da4bfd81e6 0x13ca0e3c81f0fd6) (w 0x1712284c3e50a12 0x2a40e34bff8bb2 0x10b420e4c018376 0x269633c89a49807))) (q (q (w 0x1faa490c9210ce5 0x1a143604c058106 0x1cda128c251180f 0x123423d4a099412) (w 0xf7440e4c0989ce 0x5840b2800a9817 0xbec190834c82c3 0x2b4c1d94165845a)) (q (w 0x30362b285868643 0x303e41083a31035 0x11da608c5650b01 0x24943204c13891a) (w 0xc6018812a924b 0x264a59ccb390ccd 0x17845db49938982 0x305e2ee85c4982b)))))) (q (q (q (q (q (w 0xe5c2244c1984ae 0x1f9c26987c09837 0x20e426987ca983b 0x308647c8608983f) (w 0x1812611c7070839 0xf7420d4c258baa 0x30a64b8834a984f 0x13741cd8a3d0e51)) (q (w 0x30ae3188668947b 0x1792616c55d1009 0xcc05345e5881e 0x19a42f2866a985f) (w 0x12cc4e081128bcb 0x10ec22083989863 0xf342fd84469867 0x9ec0fc4c358816))) (q (q (w 0x2d062498b4084f7 0x306a61bc5d90b8d 0x25ac2a84c1b872a 0x30ee2c585f29873) (w 0x16042bf83c711bd 0xd40954c3d8b52 0x129445a841a987f 0x1754534890e9883)) (q (w 0x19a45a0866c94d3 0x310e2cd86049683 0x185a622c5e11759 0x8cc3054c4791da) (w 0x312e47c85509893 0x195a626c63b12e1 0x17543344c4f8c7a 0x314e31e866698a3)))) (q (q (q (w 0x31563d188c1172d 0x13c262bc4430731 0x1d442ba4c5982be 0x2ece5d985748ea3) (w 0x11ec54080070769 0x31761be866a98b7 0x276e2b289db17e9 0x160262fc24b0b75)) (q (w 0x1b241494c618b46 0x188416b8bf498c7 0x319627c866c85af 0x12d2633c05702f1) (w 0xdfc338432f865e 0x21943d34c6994f6 0x5045af48658aba 0x31ae22b8b9096bf))) (q (q (w 0x1f32636c3cd0b61 0x21023e6c4c10992 0x1f363e687d50986 0x1f2641584d30f91) (w 0xc0430d80cb05d5 0x1f561d185788c37 0x1d3e2ba874f0c2d 0x20ae1ca83970895)) (q (w 0x1f263e687c91059 0x1f3625783c91375 0x1fb2416c3b50969 0xcac5df47ed820e) (w 0x119c259861f0186 0x6f459e4bbf93fe 0x12bc1e4865c967b 0xe0c1c587e898df))))) (q (q (q (q (w 0x31ce31c8c5c98e3 0x1aa63ac5db0cd9 0x14342aa406b809a 0x100420585c698ef) (w 0x31ee069813098f3 0xe6263ec0830359 0x324604463f8c7e 0x27de31b89f69813)) (q (w 0x2ff24f5c53513d5 0x14c45be4bfd8a72 0x95e12b8c3696fb 0x1dc24cbc533132d) (w 0x14ec50347718a66 0x21de29a8876940f 0x289a599c5331665 0x14e45ae4a27837a))) (q (q (w 0x1de633c877896bb 0x30023d4c5330f51 0x19d44e44c01833e 0x1d9629987649393) (w 0x277254ec5371539 0x14ec50649dd8cf2 0x234e29c88d2941b 0x1ce261bc5371881)) (q (w 0x14e450947398cee 0x284e29b8a3a8a73 0x23251dc53b1579 0x290a045c08b000a) (w 0x14c45c0408d8a56 0x290e2968c028a57 0x27723bcc52d0ef1 0x14cc3ce49dd8a5a)))) (q (q (q (w 0x2af61c98af08f3b 0x2b12578c5370d25 0x1c0b74ac58cea 0x30cc2a94b81800a) (w 0x310606484b29807 0x15da63fc2b71841 0x10bc3da4c818aba 0x321620083ee9907)) (q (w 0x16c2643c1cb0fb5 0x107a644c58115a6 0x1b8419d4c8b885a 0xf743fa433b8d5a) (w 0x170c02c82628dc3 0x1644f74c8d8b8a 0x26424f7c8bf153e 0x10c43da4c8f8742))) (q (q (w 0x13e463588869923 0x324e1c0866a98d7 0x12ca190c3210b0d 0xf4401c4c95891e) (w 0x1fb63f687c2992f 0x2d2264cc4570c21 0x16b264dc5e1124a 0x162c32745ad879a)) (q (w 0x327e0708686993b 0x28aa650c15f09e5 0xfac39f4a2b889a 0x328e49286688e7f) (w 0x1972652c4c916f9 0x115c5094ca7879a 0x32ae10783209953 0x1082656c2cd0631))))))) (q (q (q (q (q (q (w 0x196a657c8710e1e 0x1a9443b4cb18696 0x4e43ee46a580e6 0x32d60d588771967) (w 0x184a654c55d1951 0xb342ae8c5f0efe 0x32de2cd8af88eff 0x19f6309867d051d)) (q (w 0xd6412581390fc5 0x32d434e86e306ae 0x32ee31886589973 0x20ba48ac24b1229) (w 0x52c6594cbd87ba 0x32fe45085549967 0x217a442c2051109 0x134c4bb4cc18cee))) (q (q (w 0x24dc40887c50cee 0x7340e587ac926f 0x1eb633b88608397 0x330e0a0814b0fad) (w 0x1e6a613c533184d 0x8144394cc58a66 0xa44364841c998f 0x2f765ee86729993)) (q (w 0x2132665c3c91099 0x15f43e64ccd878e 0x332c1cc896b109a 0x333e23684f11276) (w 0x33463bc808310b5 0x1082507c53b141d 0xc6a669c3a30106 0x4e459e4cd581e6)))) (q (q (q (w 0x305e12d8c1699af 0x7c266cc2cb0639 0x44a66dc22105ee 0x240028347067e) (w 0x337e31e88ce99bb 0x2f5a439c08310e5 0x213c4124bd788ae 0x338e11982be99c3)) (q (w 0x2940518235057d 0x339e16f862299cb 0x1562674c3a3083d 0x1ba42704ceb83ba) (w 0x33b627c81988dd3 0x33be0a580710355 0x277a4d5c4cf1355 0x1a22678c57f078e))) (q (q (w 0x15da344c337066a 0x11cc0b54cf3840a 0x33d60ad800a88e7 0x2b4c2c380210765) (w 0x33de48985ba8043 0x196267cc1470cf5 0x10b44304cfb8b36 0x31861068c6099fb)) (q (w 0x19ca67fc5890b01 0x16244774b8b9716 0x155428d8c3291df 0x27fc23b451b8ab2) (w 0x1cac4cb4d018c4a 0x30cc2ac4d0390e2 0x341e077867a9a0b 0x3092684c2410541))))) (q (q (q (q (w 0x1c944cb4d0b8b3e 0x343e54c88b89a1b 0x18ba688c4ff1721 0x1ae43404d138906) (w 0xbf4180866a8d73 0x2ba63138ae89a2b 0x146468bc5a51841 0x189c4874d199142)) (q (w 0x3476318866a9a37 0x327268fc36d0d01 0x13fc42f4c9d8cea 0x348e2ad8c5e9a43) (w 0x15dc2bd83bd0b31 0xcdc0fe83168b33 0x33e60a18cf89a4b 0x151a683c0e91a0d))) (q (q (w 0x92c4904d27899e 0x184c68986169243 0x34a62b28bf49a27 0x248a695c5cf18bd) (w 0x18ac3094d2d92fe 0x34be3a481f10abe 0x1a12698c8b90cd5 0x2692699c07d00ee)) (q (w 0x34d63a685cb0ee6 0x19aa69bc0cb05c9 0xf042cb4d398c6e 0x9c413a85f70be6) (w 0x17ce2ea86068b2f 0x155269dc5210cd9 0xa042e34d3d8a16 0x178c5834d3f84ee)))) (q (q (q (w 0x315a2f1c6070c12 0x178e2f18c57887a 0x2926a0c24b06ad 0xc0c3344d4380ce) (w 0x157430b4d45860e 0x352655d8a5e9a8f 0x248a6a5c5651551 0x1dbc2e94d4d8886)) (q (w 0x167422186088edf 0x29f66a68a7c9a9f 0x35361a285a10cb9 0x28723afc75f0b31) (w 0x20c43b4a1d8a1a 0x24661ee89189aa3 0x15626a9c1e70aa9 0xcf463d4d5591f2))) (q (q (w 0xb5636982d49aaf 0xb52369c85b0a99 0x216e03f82d5816a 0x268607989a10de5) (w 0x2fd26acc3a31205 0x9f4621461d8c3a 0x30144714d5b8506 0x1efa6aec7eb0ff6)) (q (w 0x16123dfc42f085a 0x24ac3e34d5f8b46 0x2ffe12d8bfe9257 0x196a6b0c0e518f9) (w 0x1eaa6b1c63d068e 0x127c26f4d658c62 0x1dd42fc4d678e56 0x22c610288b08eeb)))))) (q (q (q (q (q (w 0x25dc4388d67143d 0x35a62d486089acf 0x20926b5c3eb0b8d 0x1d43da4d6d885a) (w 0x342a6b8c2931adf 0x125c06d4d738576 0x1cf43bc4d758176 0x19ec3b4473d885a)) (q (w 0x35e6478865c9aef 0x19ea686cd0d175d 0x105427084dd016e 0x359a6bdc08100f6) (w 0x318c6744d678296 0x8ac3024c63840a 0x35f654c8bb88457 0x2eba6bfc59b0cb9))) (q (q (w 0xd1c0fc4d818d1e 0x350e15c8d429b07 0x23046c2c3f509c1 0x361e27e87a310be) (w 0x5c26c4c0670331 0x6520b8c005000e 0xdfc6c44d8b80d2 0x104c5d28c669b13)) (q (w 0x363e06981289b1b 0x2caa361c6c31091 0xdfc6154b2b8682 0x3ac50f4d918bba) (w 0x364e03e8d331736 0x36560ad81570015 0x6626cbc0610145 0xb344db4d8d9b1a)))) (q (q (q (w 0x349e2148d269b33 0x366e1a386350cb5 0x16f23eac2050fa9 0x168c32c491d923a) (w 0x3540964d9d8692 0x12fc21488609b3f 0xb3422b86169b43 0x369627d87009b47)) (q (w 0x18126d3c14f0d09 0x5346d34a199432 0xe6c58d89a49b4f 0x224644887da9637) (w 0x13d26d4c37903f1 0x114437b44f5889a 0x202c12589ca9b57 0x12a216fc2c105be))) (q (q (w 0x2a824e5c4a7191e 0x1e2c3808c8f8b1e 0x25dc6c9868709f6 0x1dc4e581a501d6) (w 0x1a4c3c884c100fa 0x36126c9c7a50e36 0x13f44bb85470346 0x1e8c39b88c11b26)) (q (w 0x1f6a6c2c4c10d26 0x92c1ae4d938382 0x36b627f87da86bb 0x8dc6d7c27703f1) (w 0x36ce1028c809b63 0x28326dacb331085 0x1ef26dbc3dd0276 0x33be40a87f519de))))) (q (q (q (q (w 0x1dda6dcc0830fd1 0xd42234dbb8382 0x36f605280a10802 0x317a677ccef1065) (w 0x7143e34dbf8aba 0x1f146a887c2838b 0x134c40c47cb8f96 0x1f040e787ae9b83)) (q (w 0x1ea441041cb8396 0x37043e247c1904e 0x152c21687d08f8b 0x3623e8c53d0a92) (w 0x37060c98199092a 0x32326e1c48916e5 0x36ec60e4dc58baa 0x10b43694c1d8f8a))) (q (q (w 0x1cdc2178c228da7 0x98613085c89847 0x19026e3c58b10cd 0x10b43fb4641992a) (w 0x10cc21a8dc2992b 0x1eb44bb89c90f22 0x1cda6e1c58b0d26 0x2bc6216854d15e2)) (q (w 0x37263ec813b101d 0x162c21b82ab0bf1 0xa60148218886f 0x1f723bac58b0ee9) (w 0x1df23eec7771096 0x24dc40c4dcb8aba 0x2941e78038926f 0x8f464b4dcd8142)))) (q (q (q (w 0xc361868d74992f 0x33a2670c28919c1 0x14a46884ce98a6e 0x14be2978dba8a53) (w 0x21ca669c53719a5 0x14b44d548738a76 0x30ee33a8c3a9357 0x10da688c6771a4d)) (q (w 0x146446a44378cea 0x326e0fb8c9a91ab 0x146a68bc3951a2d 0x14dc6b04d2783c2) (w 0x35860df8db68a6f 0x33423c9c6770f25 0x7b42cb4cd18a5a 0x165e29d8bfa83db))) (q (q (w 0x32ba5fdc50718d5 0x14ec52b4c6b8a66 0x295e2998d7a8a77 0x26aa298c5311395) (w 0x14b468849ab8cee 0x272e2998b968a5b 0x1cf246ac63711a9 0xae42f1473d8cf2)) (q (w 0x14ce29986a48bc7 0x107216fc53505bd 0x5043f14535885e 0x2e5e03a88788d4b) (w 0x1eba657c5890c15 0x13e46a94d118386 0x266e4cd87c29aeb 0x34464cd81bd1a21))))))))) (q (q (q (q (q (q (q (q (w 0x203640684c11021 0x13b26bdc39b1481 0x1dec6194db788da 0x2b2e56583988ef7) (w 0xb4c35d80010415 0xbc410f80018d5a 0xd741ad829504e2 0x1b8c451824b10f2)) (q (w 0xb4e0a5869d0d42 0x19b2356c24b1371 0x7243d84dbb9142 0x1ec6688899b0fae) (w 0x272a41cc4ff1071 0x50427f87790e46 0x330c65987ee8e47 0xb4e1698d509337))) (q (q (w 0x22ea688c3691229 0x10b4674410b8216 0x37460e287ea9b9f 0x1ed26e9c22f0431) (w 0x301414a4dd5839e 0x376626987c69baf 0x1fac0e08d950fb5 0x172c337416182c2)) (q (w 0x134c60286d29bb7 0xe2c06e87c70fd6 0x130457846d38ff6 0x1b4e36981071036) (w 0x1a1c578c4351b49 0x134c06f854d0a92 0x30143878c8a9b4b 0x206c25a839b10e2)))) (q (q (q (w 0x1b4c1c58cfd0982 0x290460746d38ff6 0x6bc216841f0736 0xe2c3f5814b180a) (w 0x2074438868f0e1e 0x1f1a520c7fb1016 0xa8c3ba4c8b9baa 0x13cc0298dbd085a)) (q (w 0x7043ed851700c2 0xe2c6e881c70fd6 0x29040dd853d1042 0x1532369c3830da6) (w 0x3dc2608d6715e2 0x369434380030d2e 0x1a3c43b807d00ee 0x1a4c4388d870e6e))) (q (q (w 0x22ea07bc14b1362 0x134c40d87c7020e 0x3dc40e8cfd0982 0x1fec187838b0fd6) (w 0x3de00580ab1016 0x29ec6c48ab7032d 0x64a34bc033006a 0xd040fc806706fe)) (q (w 0x33c34b8129067a 0x1fac07d81c10fb6 0x6ec1c58dd1038e 0xe0c29e800b01ee) (w 0x78409440f78da6 0x33c34b46d3819e 0x17c42da8ac49483 0x162c27184df0a7e))))) (q (q (q (q (w 0x252a578c4cf0996 0x207423688270aba 0x11342ba855b15e2 0x41c25a84b30736) (w 0x1304269881b0f8e 0x1dcc395879519fa 0x162c34988710f4a 0x4cc02b80551042)) (q (w 0x250626089409297 0x2c06080c919fa 0x29ec337494b9296 0x28c672827d006a) (w 0x30ec21185cb014a 0x19be34987730eea 0x19bc15482a70675 0x219c4e482f70c4e))) (q (q (w 0x1ed408b858b061e 0x1fec3498773086e 0x28ac26f466f9042 0x19bc26085411036) (w 0x1f6c0dd88710e56 0x1f6c0ae881d0382 0xe2c6e887eb0382 0x252c0998049009e)) (q (w 0x1b4c6e983308cdf 0x31c1c58dd102e6 0x364c3f546d38182 0x58e0b181590eeb) (w 0xccc21b86d30f69 0x58c34988670ee6 0x2c06080c91282 0x20842c5894b0cde)))) (q (q (q (w 0x20941c180f70ff6 0x41c60e87c281ef 0x212c60f416381ba 0x37408387c30f8a) (w 0x1f4c2ae8354886f 0xfac226846d0f9e 0x287c27984f107aa 0x58c3e187c50a2e)) (q (w 0x21c434780dd020e 0x19be3d188ff0ec2 0x1b4e06e8a1f0fd9 0x64a3e1c4670c45) (w 0x36b440e47c583c2 0x1fb628b84f08fa7 0x252e411879b1039 0x3ac3438da10e01))) (q (q (w 0xd405149c9801a 0x3de1c480f69457 0x12ca0cdc2ff0335 0x374438872b151a) (w 0x3dc41442ff943e 0x11ec1ca882c81ef 0x3ac1d086f6905b 0xe865be852b01e2)) (q (w 0x208a546c4571a8d 0x2bc6410882710ca 0x1fca60ecd8510ed 0x26c43f54c1f9aa2) (w 0x35443f54d479016 0x21c4347838b1016 0x43c21b4d678ff6 0x359e1c18d66886f)))))) (q (q (q (q (q (w 0x129c1d483b91321 0x364e5be88450952 0x21da416c82d0965 0x1a3c1d088171392) (w 0x13f427d88710e3e 0x3746a343a192ee 0x359a4e4c82d102f 0x2a744c84d478712)) (q (w 0x12a425383b909ae 0xb7c3f54a9d9036 0x30743fa4d679046 0x1e1c64786a2983b) (w 0x31c407880eb0cf6 0xda426d891c98e3 0x13e412589211372 0x1a3c6388c1d123b))) (q (q (w 0x21543d1876110e2 0x25dc27e84fb0f4a 0x309a60ec38b0982 0x2472638c79d0a7e) (w 0x27341cc491d8582 0xcc448e8cee939b 0x26b40fc82330576 0x2f8430186090bc2)) (q (w 0x108c4058aa9139a 0x3dc4bb87ad102e 0x1d84438868f0ace 0x31c248ec7fb0f46) (w 0x12d41cd88710e1e 0x243c4c58888935b 0x1eb442a84f90846 0x1fe24c5c7a512ee)))) (q (q (q (w 0x2aa660f8b331aa2 0x371448482791935 0x170c57683ee983f 0x100c1f74c718baa) (w 0x31c62e18c71191f 0x2eda6d0c3890ff5 0x351c40e45d98bb2 0x3696083882c9a8f)) (q (w 0x36b648482791b89 0x208a6dec39b1535 0x23b43b08dcb9b96 0x1e943d1898b09f2) (w 0x262e410882712ee 0x862687c6651a1d 0x262c6a3421991be 0x172c54b498b81ee))) (q (q (w 0x157425a8c5f076a 0x209c411800b0cde 0x1e8c3b088211016 0x1fec07b8569183e) (w 0x130440d838b0216 0x351c1c1898b09a6 0x250428b81628217 0x130440d84d309e2)) (q (w 0x20846e5882682c7 0x42e1c4810a8cdf 0x1c7c4c5cc0f0949 0x11b440d84c110e2) (w 0x351c08584f1089a 0x12cc08781629b97 0x1a3c260881b08da 0x372c27c887112ee))))) (q (q (q (q (w 0x42e6a3810b0706 0x134c4a084371035 0x43c41641638982 0x20744d387da9a8f) (w 0x372e369882c934f 0x1e6e22b879b1b69 0x1e6c42283a10ff1 0x4cc40d881d1b26)) (q (w 0x1c7c08581790076 0x21841fd88710e56 0xe861c1838b12ee 0x20741c1838b1391) (w 0x351c40d43a18742 0x4cc6e5479b8982 0x1e6c260881b09a6 0x1fea1d0c10b0742))) (q (q (w 0x5444d3479b871a 0xe8406080c91282 0x2aa440547f98216 0x21c438f868f1036) (w 0x30406489410ff6 0xe0c3fc810b0742 0x3242598389103a 0xe8608583a10182)) (q (w 0xe842ea890518e1 0xe8607b85690216 0x15c276844d1315 0x13e440d87f98016) (w 0x42c4bb88710e3e 0x86419848458742 0x13e457689828433 0x42c42280c912ee)))) (q (q (q (w 0x3572422c3a101ee 0x36fc413498b81ba 0x269e41188211016 0x172c3d187610ff6) (w 0xe244c184650616 0xc0c1c049c995da 0x25dc27c89c89553 0x3dc1d088450706)) (q (w 0xc2c2e589a6908b 0x12cc3b084e708ca 0xe243fd86d30f46 0x1304269881b0716) (w 0xe0c0858133108a 0x5641c044e78742 0x13a40058a690cda 0x307c48285c3176e))) (q (q (w 0xe0c1d084e70baa 0xe8608580f70ad2 0x307440986ad1085 0x340401d82c1153a) (w 0x361c2b3860d0016 0x1e9c386871b0266 0x1e9440e897710c2 0x139e40d84c10ff6)) (q (w 0x13a606380c90c49 0x42c1c4856709ce 0x2472273c3830742 0xe0c40e8aa30716) (w 0x1ab62b384e70742 0x1f2c1e58ac119dd 0x13c43e89cd135a 0xe2c0b981790092))))))) (q (q (q (q (q (q (w 0x10dc2268467096a 0x3dc339886902c6 0xe8440e84e70216 0x1ab426983830ff6) (w 0x159c1d0810b09d2 0x13e43fc41638712 0x13043d289770e36 0x10de08581631036)) (q (w 0x12cc0838dd912ed 0x2c02b84ed09f2 0x58c274843708da 0x58e08583a10ace) (w 0x2c02b80551115 0x58e0b180f70216 0x1e7c21183330431 0x3044a080f710c2))) (q (q (w 0x31c06486230c4e 0xe241d0810b02c6 0x13043e0881c8217 0x36946e841639036) (w 0x4aa1d0c38b0433 0xe8406781070d2e 0x37440e3877502c6 0x42c0dd853d0716)) (q (w 0x41c62082188743 0xe841c58dd102c6 0x359c68041638216 0x27c210cc81d0ace) (w 0x15d42528cd30b1e 0x8642d98563181e 0x3ac07886850e92 0x1fac6c2814b035e)))) (q (q (q (w 0x1c6c306880b103a 0x19cc43487a50f2a 0x130401d87a70e1a 0x33b210cc8211036) (w 0x11345c584df06d2 0x359c41186250496 0x52c3d188c10ace 0xf5443743a18fd6)) (q (w 0x113426f84e309f2 0x1fac0a583a10966 0x1e8c460880b103a 0x2f8444443a180c2) (w 0x41c1d04437939a 0x6ec07b800b0432 0x1dd429e81c71ba2 0x206a10cc10b0716))) (q (q (w 0x33422684711326 0x86417080fb019e 0x20841c187a50e36 0xe2c3fd8dd10eea) (w 0x252a10cc1630216 0x159c6b38625089a 0x15407b888b103a 0x2304099800b18ce)) (q (w 0x58608581610f46 0xe861998b6b0ca1 0xe841988dd30251 0x30405d80c91282) (w 0x1a4c3c88161018e 0x8641c58dd10ff6 0x2ee08581bb02c6 0x19ba060c3e716ad))))) (q (q (q (q (w 0x1d842b48517183e 0x1dd43d287a311da 0x42c05d83830716 0x13044e940c781ee) (w 0x1fb4226846d1036 0xe2c06388210eea 0x1dd444e810b0176 0x2ee08580bb0716)) (q (w 0x31e3ed81cd0f69 0x36aa05dc3890175 0xb1c0ff40f788b6 0x4a659c8c928217) (w 0x4aa0b0c6370f85 0x5b427941638922 0xf241da416d87ce 0x8663728752839b))) (q (q (w 0x237c14c801b042d 0x1674304858507a6 0xa661c287fa8037 0x15621d0c1250d6d) (w 0xe5c51744e78376 0x19be0848b628b1f 0x12c234bc1b317c1 0x59c55846ad875e)) (q (w 0x1b965e7884c8da7 0x196c4b8895d0c41 0x1f0e0ee85548f83 0x1f2e50a84671375) (w 0x1fe63188be51a39 0x12ba409c51f0aa9 0xc1406d4843878e 0x27e206dc12b025e)))) (q (q (q (w 0x24ac40048458baa 0x21f620183ec90df 0x30144108cc71001 0x12d2445c5070fd6) (w 0x1eba011c023003e 0x309c411489d80e6 0x1fbc3ce87f4923b 0x141c0a584de92bb)) (q (w 0x269e42587251327 0x219a4d6c0dd089a 0x20a43e3881f09a6 0x217a4e4c50710de) (w 0x1ef43e7842f039e 0xbfa0e7c507107a 0x330c37442ff8296 0x1faa3e7c50707ba))) (q (q (w 0x6f63ed87c7037a 0x1f3a4e9c50712ed 0x308c2a547cf8496 0x28be283842f00ea) (w 0x272a54ec63513c1 0x1b1c14a4ab18e4a 0x25ea363c507040a 0x315441e497b8812)) (q (w 0x103c2d74ac18a0e 0x34fc4bd4b6b8812 0x169c4e34bb78806 0x25764c9895c938f) (w 0x2a60ec4410ab1 0x22c02d4c23810a 0x10242088ba68117 0x195c2be861e98ab)))))) (q (q (q (q (q (w 0x1b8637084dc98cf 0x2792633cc67095d 0x1d1c5c849e58046 0x324e43c882298e3) (w 0x2002663c9dd1049 0xeb44504ced8712 0x33be2ac81b3096a 0x141c3ce8b910fc5)) (q (w 0x12cc0878bc08fc7 0x23043f14d478cde 0x20743f1c5070f46 0x159c6a38d67889a) (w 0x36146b38aca9b0b 0x359c2574d85869e 0x2a6a6c3c559078e 0x36126c9cceb078e))) (q (q (w 0x148428c851d09f2 0x1614197801a9b0b 0x1f726d2c59d075a 0x11343fa84b301ba) (w 0x230466187e31396 0x141c438868f0f46 0x1ec26d5c81d0fbb 0x1ec66d581bb183a)) (q (w 0x1fbc3db8cb3140d 0x141c43887dd0d1e 0x26d622089b4983b 0x26d460e81bb1b0d) (w 0x228427c8d850f62 0x15cc14a47b18a42 0x92c1ee84210b7e 0x208c459870d1226)))) (q (q (q (w 0x2e4403a872d0e52 0x1fec41087db0f6a 0x11346a345738a0e 0x33bc0ef85670ae6) (w 0x13e41c688f91132 0xd3c29088a10a32 0x23264648824983b 0x26b65f089ad0f99)) (q (w 0x1fec6a88ab11045 0x21d61d7887499df 0x187c02d84710016 0x7a43308297053a) (w 0x31fc3018c2100da 0x159c4d68cef182a 0x6ec0b987eb1986 0x23e444c8c1d1b4a))) (q (q (w 0x22843d8881d1192 0x13e428e85190a42 0x1a4a036c87d069e 0x233c4e4429d8a0e) (w 0x1ec46b38a788f63 0x102420786030b12 0x20023d8c4f9119e 0x3076283886f137a)) (q (w 0x12cc53c82c101ba 0x1ec4293848d02c2 0x20723d8c8cf0716 0x110c0e7824b0eca) (w 0x2a1c6d28a9b0ab6 0x2b2c2268a7b075a 0xe343fd88cf09f2 0x1b43d885230a4a))))) (q (q (q (q (w 0x1ec63ce8822839f 0x33be46784f9103a 0x33ba6a8c4f90f61 0x73c2b38d47089a) (w 0x1f7a0e7c06d069e 0x5041cd87e510a2 0x1c3c22689cb095e 0x1e8c43887e31182)) (q (w 0x2074411850707ba 0x73c03684f9119e 0x11344678d50839f 0x207429285231596) (w 0x33ba0e7c1cf00da 0x159c6a3844d00da 0x1fc20e7c34f039e 0x230441e87df132e))) (q (q (w 0x141c3ee87a30eea 0x1b440e84f9119e 0x1dd440f47dd839e 0x32f44f587f08eeb) (w 0x369453d47e3907a 0x2f040618624997b 0xe246ae4cef8966 0x11342598cef01ba)) (q (w 0x108c65e856712ba 0x1e8c46087e310be 0x1b4467834f09f2 0x351e28387dd039e) (w 0x1134259810719dd 0x32f42b3895d1aa3 0x1f8c6e88a7b0886 0x1f74467834f09f2)))) (q (q (q (w 0x1d1c0e7806d038e 0x141c03688cf1a8e 0x159c6774cbd903a 0x11342598acb020e) (w 0x225c3f187d112ba 0xd3c3d188711182 0x264c3704cef8a0e 0x13e467746e18a0e)) (q (w 0x1b82677c5230a4a 0x13e4565844d0e8e 0x141c2918525119e 0x25746a88dd08dc3) (w 0xd3c3d188c10fc6 0x33bc37085670a0e 0x73c03688cf09f2 0x1b640e8cbd0fba))) (q (q (w 0x4aa0e7c2b71a9d 0x2f2a370c0cf01fa 0x2a8c1c683990716 0x2b542b28af5081e) (w 0x226434b8b2e8e8f 0x113442988d88d2f 0x20944008b91040a 0x141c41088290fb6)) (q (w 0x1e943ca87a31182 0x1a5c1c585070fbb 0x14641c683990ff6 0x1b43a384f90a3a) (w 0x1a5c45047e3903e 0x1f8c46788c90a32 0x3744d3469780da 0x2b2c1d6844d096a)))))))) (q (q (q (q (q (q (q (w 0x205c25947e38fd6 0x1e8c46084df089a 0x13e42838cc3069e 0x16744d648178d2e) (w 0x1fac28c8b2f1142 0x1a5c40b88cf1192 0xe6234bc06d09f2 0x15942078aa30fc6)) (q (w 0x2a623f1c4f915aa 0x148440f48178baa 0x149a34bc69712bb 0x2b542b2840f1546) (w 0x1a5e34b881c9797 0x2e443bc89cd0fc9 0x1e8c43888c1112e 0x113424685270812))) (q (q (w 0x14f446784f91376 0xe4c5ad49cd8a0e 0x2d6c4e6881c96b7 0x1a5c29e806d1796) (w 0x1f1c0808436939b 0x20a421684d3104a 0x13e44bb885f0846 0x1d1c291853d119e)) (q (w 0x273434b806d0a0e 0x3744e28802886f 0x12d40fd832f0e82 0xeb456987790582) (w 0x198453d88350c42 0x2b542b287e30baa 0x26b43f547e389f2 0x141c17f48039112)))) (q (q (q (w 0x217c2118803192a 0x29ec40e82ff8a0e 0x1f8c29e88cf09f2 0x1b434b89cd086e) (w 0x2dac2468526886f 0x2d6a34bc8a11376 0x175456a86971132 0xf341e388568d2f)) (q (w 0x1f8e5e585591142 0x22842838c710fbd 0x200e27c89bb089a 0xe3408787dd0ff5) (w 0x141c0dd85590d9e 0x1f7466189788fbb 0x15641e384af089a 0x1a5c3f1880316b6))) (q (q (w 0x10dc0dd806d09f2 0x1a5a3eec95d0a0e 0x200e46788c90a42 0x6ec40187dd1039) (w 0x17e23eec06d086e 0x162c26589a513da 0x1f84296842d13ba 0x1cac5c887e70fca)) (q (w 0x1a4c43887370ee6 0x149c1f9881d0a0e 0x2d6c4dd844d091a 0x16cc27c86970fc6) (w 0x1b421b81bb1006 0x322a296c7dd0a7a 0x8cc11a82bb0262 0xdf40c8837f03f2))))) (q (q (q (q (w 0xe6456c881715ba 0x148c29281bb0baa 0x7e401a8c7a8323 0x374442b823102ca) (w 0x17743308621038e 0x15943a383ad0b0e 0x59629e81bb15aa 0x8144e48dbd0af1)) (q (w 0x20a441288010b16 0x14f41c687fb1042 0x200c1c587a50f2a 0x64453d81650376) (w 0x1b421b87dd0a5a 0xf5c43546978a0e 0x26942fc89eb04e6 0x162c3b9872b0996))) (q (q (w 0x1a4c438842d13ba 0x141c3f58829104a 0x16cc27c86971042 0x5941db81bb1006) (w 0x1f74296819114f6 0x59640e806d086e 0xe8431083230f81 0xf345f085670ab2)) (q (w 0x195c35b88a10b42 0x4041a543238c62 0x15f45e984b50606 0xe2c44088bd02c2) (w 0x18c44b886570d6e 0x220431044378cde 0x19bc21b85670716 0x2a21bc6b70c62)))) (q (q (q (w 0x2c241c48c550116 0x22e20881eb0696 0x1f5c3fa87230fed 0x12d406e881d134e) (w 0xd1444088bd0afa 0xe0413e88830116 0x12342938bd30606 0x166c633844d08e2)) (q (w 0x1adc40f887d12e2 0x5cc27c86310cae 0xd3c0b28323086e 0x1fbc3e787f48117) (w 0x9f400c8bf71972 0xe241c081eb0ff6 0x10242088369068a 0x2f4c160888105f6))) (q (q (w 0x2a8c31084710a4e 0x13e404585671376 0x10dc31889710d6e 0xd3c0b2832316b6) (w 0xd3c21b87750a0e 0x1e6200cc1650646 0x159c3e6862108e2 0x6453d85a117c2)) (q (w 0x18c432b86b7069e 0x18c44ed401982ca 0x20744d387ea8117 0x156406e81bb0366) (w 0x13e445083cd17c2 0xe0221bc6310cae 0x2f4c5b6830311ce 0x18c41a7843716b6)))))) (q (q (q (q (q (w 0x10de246844d0d6e 0x217c296c6791049 0x1a4e283881f0f7e 0x1a4c34bcc8b103d) (w 0xc140a9819300c2 0x6cc1a5800b06fa 0x11c454d810f021a 0x20bc4d387f08d27)) (q (w 0x207429682fe8e47 0x7e217fc0dd0e46 0x207c6e883471b22 0xf245f0869305fe) (w 0x10dc2908a7b0b4a 0x6404587cd089a 0x195c4b886b709f2 0x2f1a00cc1650c62))) (q (q (w 0xeb456984b5004a 0x2b641cc41658aca 0x19a217fc5d515ba 0x156c30c85771a6a) (w 0x1a4e5a085ae886f 0x1c8e5ad8bcb16d5 0x208c3ed8d030fd5 0x2dac58547478a0e)) (q (w 0x6600c880a8f33 0x10823dfc48d1375 0x208c3da83dd00ea 0xe1440547cf8a0e) (w 0x208436388008faf 0xf7451747dd980a 0x1f8e1c280188fc3 0x1f8641187e10f69)))) (q (q (q (w 0x1f962838ab10355 0x12cc25a844d1479 0x214c21047ef8a0e 0x1e9c3ce870d089a) (w 0xe1c00c480387ba 0x1ec622687b0906b 0x64a106c20d1abd 0x8b42c2486b99ea)) (q (w 0x25762ad8b4e90fb 0x32c24bbc3830031 0x12342498b4312e2 0x1ece03987b2934f) (w 0x33443bc80dd1411 0x36924d6c507085a 0x272628c88a111f2 0x31f23d2c5070f49))) (q (q (w 0x2072454c5071152 0x1f3a4e6c3870e8e 0x1b74386872b14e2 0x1fbc06e831b0db6) (w 0x1ed41ee820500ea 0x24ac28388231042 0x208a3f7cd9303be 0x20c4edc7db1a1a)) (q (w 0x20743f789ed8fd6 0x228444c81bb0ff6 0x13e400c83851392 0x23244e647ef9002) (w 0x1fbe00c87ef09f2 0x272622081df0ab1 0xe1c27c88cf0e8d 0x1d1e40e87ef0032))))) (q (q (q (q (w 0xe623f7c3870ee9 0x2a8c28e838502ca 0x273600c85651796 0xde459785a903f1) (w 0x14743cc82ff06ea 0x1d436547998a32 0x20943da8ce10862 0x1fac07188a89413)) (q (w 0x26d44e4892b0f8e 0x2284102858b1412 0x23244108829104a 0x643cc83850ff6) (w 0x28be4008747139a 0x30cc40082051411 0x20a4412858b0ab2 0x1fec51781bb1042))) (q (q (w 0x27343cc88c90a32 0x1e6600c8747070a 0x158c2e886f50ed5 0x1d344728577134a) (w 0x1cf439b873b054e 0x814412858b0ef2 0x149c3fd83f30e46 0x183427c87bf070a)) (q (w 0x20a44108b5b0b66 0x6440087ef103e 0x17463cc8747139a 0xe1c25983851315) (w 0x13e4411879d089a 0x30144d646f58a0e 0xbfc1c388250fd6 0xdec291852509f2)))) (q (q (q (w 0xe143fd8521103e 0x207446780190dea 0x2b2a17fc5d10a42 0x200a0b2c1650f62) (w 0x10dc25746f58a0e 0x2846008907078e 0x10b42c586cb0546 0x1bd44118191104a)) (q (w 0x1840b28821040a 0x1b843fd800b180a 0x374443a8035070a 0x6ec1c381c70fd6) (w 0x200440f8a7b05fe 0x149427c881d1052 0x233c00c837b0a46 0x25e20b2c5d10a42))) (q (q (w 0x175434941918a0e 0x1ee46b087f085ff 0x20bc3ef883d107e 0x72c3f0881c886f) (w 0x312465d41cb8a5a 0x10da2e8c1f90b4e 0x338c11c80a90396 0x7ac3fd85a31976)) (q (w 0xde41ba81f88397 0x159c1af88bc83d7 0x20d42e881eb0396 0xdd41bc84090822) (w 0x269c5e985270cca 0xc8c318801909f2 0x2f4a0e5c7e302ca 0x643df84119b52))))))) (q (q (q (q (q (q (w 0x10de5ad81650c62 0x10dc633848d0821 0x72c35b8971068e 0x59431880190646) (w 0x17040b883668397 0x2f940d98c2b0226 0x11c430e85590742 0x195c3e683cd17c2)) (q (w 0x273431880191142 0x44e0b281cb17ea 0x7e20b8c5a70c05 0x2f4c1ba837912e2) (w 0x640898b5b0f7e 0x5940e589cd0c62 0x48c092886a8227 0x1f041718be110ea))) (q (q (w 0x17942b38285117a 0x195c2d085a50d6e 0x222a091c63106f6 0x2e9c06e81c719c2) (w 0xe1c0c3818d17c2 0xd1c67187fb06ce 0x17040fc838505b6 0x16ac0918bf50bba)) (q (w 0x16842908c350d6e 0x29ec31886570b4a 0x148c2908b4706f6 0x640b281130a4a) (w 0x1efc62d401992ee 0x6a2089c0191376 0x141c0d641238a0e 0x61e28384a482cb)))) (q (q (q (w 0x15220c6c5070a99 0x141c0d541a98a0e 0x6b628381ae8357 0x137a0d7c50709c1) (w 0x141c26e41cb8a0e 0xb6e283854a850b 0x12a2191c5070a8d 0x141c25544118a0e)) (q (w 0x129628384a6886f 0x1072253c50709c5 0x141c20f441d8a0e 0x106e283841a883f) (w 0x238a210c5070841 0x141c4c244a98a0e 0x137628389648957 0x26f226fc5070eed))) (q (q (w 0x141c4df44e18a0e 0x151e283879e89c7 0x1e8a2a4c5070ce5 0x141c438454b8a0e) (w 0x16ae28387a68a9b 0x2aba2e0c5071339 0x141c4dc45d18a0e 0x19ce2838a1e8ccb)) (q (w 0x2182349c5071559 0x141c5af46f58a0e 0x1cee28388648e47 0x1ce239ec5071609) (w 0x141c3c947398a0e 0x1dde283885e8e8f 0x33223c9c5071679 0x141c65a47998a0e))))) (q (q (q (q (w 0x1e8e28389b68f3f 0x335a374c5070dd1 0x141c3d647a78a0e 0x1ec62838cc08f5b) (w 0x34823e0c5071241 0x141c5ee47e18a0e 0x1fbe28388b08fc7 0x3572401c50718c5)) (q (w 0x141c5c548358a0e 0x1f4628387d0907f 0x366242fc5071709 0x141c6e148618a0e) (w 0x21ae2838dc690cb 0x219a29ac5070a69 0x141c63e48678a0e 0x2ee28380ba90e3))) (q (q (w 0x252a458c50715e1 0x141c67e48e38a0e 0x22b628388ac920f 0x1532283c5071361) (w 0x1cac2a649219b02 0x25960418da09297 0x44a456c0e51159 0x26cc33349779266)) (q (w 0x27143ab49798c76 0x262e38f8410930b 0x1f6a18fc31f1101 0x224c5a5499d83b2) (w 0x18d458649a78c62 0x169414086570cba 0x10824d6cd1717e6 0x1f1a4d8c3a30ea2)))) (q (q (q (w 0x26de0728801068a 0x1c3420e49b981e6 0x26bc44e49bd8d42 0x10dc390886902ca) (w 0x7a40938499089a 0x1e442d41278376 0x594425812313ea 0x10dc39088690dbe)) (q (w 0xbb41828499089a 0x200409381e30696 0x1fac0dd83a30666 0x59442587b2824f) (w 0x131c007897c8f67 0x15e4674841b08b2 0x1e5438684370822 0x1ecc34f86a10e36))) (q (q (w 0x49c1a283830f8e 0x25c423e87eb1372 0x18cc32b85890cb6 0x49e2aa81bb0746) (w 0x200407388850f35 0x49c0ee87c70716 0x108c32d83330b12 0x20841d18657088a)) (q (w 0x18cc2a8881b142a 0x312c2aa83950f96 0x2cec2784127904e 0x196c093881d08d6) (w 0x49e4138c4b0c66 0x27a22bcc9490c15 0x106c385896b0f2a 0x22ac21b47b387aa)))))) (q (q (q (q (q (w 0x23e44d688a08f97 0x209c093885b8a32 0x10e42fd89f8824f 0x1a7446081ca913b) (w 0x252603981649157 0x1c024d6cd7b083d 0xd2a266c4cd09a2 0x92c3cc44d1860e)) (q (w 0x16945a949b987ba 0x107a4dfc65d0cb6 0xe0c30d49cd8106 0xb6a30dc65b0662) (w 0x111a4f4c42509fa 0x232c20f4a1f8802 0x28f609c81aa945f 0x632538c0df0d0d))) (q (q (w 0x1cdc0c64a9b885a 0x2ab6438842d0d36 0x2abe24080b70ded 0x1bda558c221051d) (w 0x662056c48b015a 0x1694304448b8506 0x167c1a0823e9597 0x18ec4f0420f841e)) (q (w 0xd063d082da847f 0x2b765028281131d 0xc8c578c29d0e6d 0x29ec62b8a2a960b) (w 0x13045824a2b8a46 0x20c0d646778cee 0x2c26347854c960b 0x54c0ca4b0b835a)))) (q (q (q (w 0x92c3324b0d80c2 0x6343d0841e9677 0x1b6466a47a1885a 0x2df440e4b3d8d3e) (w 0x2d4e0e187c6968f 0x129a5afc8c1094d 0x20a25b5c61714d6 0x156c3b240bb8176)) (q (w 0x33a445a8b328ecb 0x2cce22b8190916b 0x2e162ea88171b75 0x297a3d9c7b30ad1) (w 0x1e4a5c5c443087a 0x4e44d047258e4a 0x4ec4484b91859a 0x108c20d48918296))) (q (q (w 0x2f2e181866a974f 0x28c25e9c63d0cb6 0x8645eb4a318862 0x284e2ae8a128433) (w 0x1e6a5eecd770ba5 0xa4c3fd4c359ade 0x1c4443481aa9893 0x318e6b787fa98ab)) (q (w 0xe8c633c9df1041 0xe9c0ff825098e3 0x10c13780b505e6 0x185c2ba857706aa) (w 0x129c5d085b90c22 0x23043b088ff0f2a 0xf742ae87090e16 0x9464fc882283ff))))) (q (q (q (q (w 0x28be0398a2f1291 0x221a63ec52d103d 0x322e296881b08ae 0x32564b88a5b0cb5) (w 0x7e2658cc4514b5 0x32d63368917188a 0x115c413898111a9 0x19aa65ccc7d089a)) (q (w 0x197a65dcb1114b6 0x32f666f8347868e 0x19661c488f10cb1 0x33060e381ab0fd5) (w 0x17a62ba85e90b71 0x5040a5899d0fd5 0x20cc6a086a4933b 0x33261b3838e8d4b))) (q (q (w 0x1adc5a18ce71851 0x113464588270c62 0x25cc34e88c10396 0x207446484f91036) (w 0xb445b549738f8e 0x91c5ee445d88ba 0x53422e4b43849e 0x18c43308aee88bb)) (q (w 0x7e41a1888096d7 0x22f430f82fb0196 0xb3433e4343919e 0x23a4405467d840a) (w 0x21a43488cc114a2 0x189c2ae86110f0a 0x208c226813306d2 0x13b45de8b410cce)))) (q (q (q (w 0x11242058bb91576 0x31f460d8b4b104e 0x92c4114449919e 0x31f41b48dad06b6) (w 0x310a440c80b0512 0x15ac2b485c7052e 0xad462981f891d3 0x2d2e63e88cf0562)) (q (w 0x20025eec91703f1 0x2452073c7c701ce 0xd6a48ac80b133a 0x2bb260dc27504de) (w 0xe343f54c298a3a 0x30de6078c3698a7 0x61a645c1df1805 0x7942aa4a499492))) (q (q (w 0x72a668c5211983 0x230451387c71aea 0x2df4390871910d2 0x22b238cc13b08ae) (w 0x16843e381bd181e 0x126c0cf88c9136a 0x2842390cc7d19a2 0x27f44af89cf0116)) (q (w 0x231c31887211142 0x4ec38c88270d6e 0x31f44648cd10fb6 0x12944f8841c8e33) (w 0xe941ce871b0e1a 0x594517869f0d42 0x14843ed472180e6 0x1c840dd81bf0aaa)))))))))) (q (q (q (q (q (w 0x31f438c87b50862 0x2c444114719904a 0x78c3ed8d610e43 0x7e42a885550802) (w 0x35345bc88a10732 0x10c403988b51042 0x209c6b1882518fa 0xd1432d863b0d6e)) (q (w 0x3cc40080e50f8e 0x2282456c8c90e32 0x257e6a988b5936a 0x1f1c4568cd78f6a) (w 0x1c6663e871901ca 0x22c2ad85751041 0x107c35b8d650bde 0x1274411882700fe))) (q (q (w 0x264c3998bfb13e2 0x23043ca870d13d6 0x1a7434f86a11016 0x6f40728a2712e6) (w 0x14641db89b50f8e 0x232429684f91142 0x126c26a819f104a 0x33443ed813b0e32)) (q (w 0x25c465d45ef98fa 0x208c1ea88ad8cb6 0x129c1ea8cba92e7 0x32e432d897111c6) (w 0x2d44464863b09aa 0x1f1c513869d1182 0x15446a9843b1866 0x33443ed813b0bde)))) (q (q (q (w 0x7e22f7cc7d1192 0x2de45888a279ac6 0x28344118c0f07aa 0x4ec6b08a3103d2) (w 0x67c41288c902f6 0x6ec2f787b50936 0x72a65ccc7d0aaa 0x1be40a287310a0a)) (q (w 0x1c3420e83d712fa 0x1a8424e83a51182 0x12f40b28a2f0d3a 0x78c3e380e5098e) (w 0x15540dd8cb90fb6 0x10c438c8c7d0a5a 0x17bc3da8073104a 0x2ebc24e88aa898f))) (q (q (w 0x1f6c0df813b1462 0x1cc26384f90a42 0x31f438c85ef0f6a 0x3684400449d904a) (w 0x6ac3c98083098f 0x72c282c72d10d2 0x272c12845ef8276 0x374091869d1182)) (q (w 0x1f1c2f7844d0966 0x195c3da8661136a 0xf2409d81bb1462 0x1f6c2b485590736) (w 0x645728a831502 0x228428c851d0a42 0x13544128c7d09f2 0x946464849d1036))))) (q (q (q (q (w 0x309c20d863b12e5 0x1a843da870d1866 0x3741cd81231462 0x206c41284b3095e) (w 0x154421188c9093a 0x31f412885550376 0x22b446445ef8276 0x30cc5bc81e88e33)) (q (w 0x1c6431e863b03f2 0x15542a888c91622 0xe8425a471998fa 0x7a4518839b1502) (w 0x67c4128c330f6a 0x232424e881b09aa 0x31f412885550aa2 0x1c621d0c13b02f6))) (q (q (w 0x135447184a707aa 0x2d440f387c70a0a 0x17bc22683a11056 0x23240cf817b0276) (w 0x9442aa81bb0aa2 0x8ec2d643a198fa 0x2a0435b88c70116 0x23341ee839b1046)) (q (w 0x206c26a8825141a 0x154421188c9093a 0x7943da89890376 0x9442aa83a10fb6) (w 0x2744336450598fa 0x14144488d1d15ca 0x15441d087db1312 0x135424e881b04a2)))) (q (q (q (w 0x2522128cc7d1192 0x1ed406e8073137a 0x108c2328c33128e 0x13c42aa81bb0aa2) (w 0x26da1d0c4f307aa 0x1c44434894916ba 0x1ed46538073083a 0x108c4648c330732)) (q (w 0x10041ea85550376 0x14b412888870aa2 0x261c51f449d98fa 0xe8440d849d0c76) (w 0x221c2798c7d1192 0xe86128881d0a5a 0x110421d871914b9 0x31f42a888c919a2))) (q (q (w 0xf344e78a5c8877 0x11e446389e31a52 0x10dc607843b1056 0x232422684eb0192) (w 0x141640d8c7d0aa2 0x20ac4b781e717c9 0x1414276849d0c76 0x154440e819f1192)) (w 0x48c34f871b1036 0x94444385550376 0xe840998c7d0a5a 0xa0b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,133605495619799),(13,8892371089404626256054),(16,1040455773099180175),(17,14429577351),(20,1035937327380496551),(24,7416311777694326096007),(37,6494024117452704669832),(53,918845935957803149),(54,74962366987690655144927291),(69,1121529913650503865),(70,12618009843415447429145),(86,28110329535413350150782982),(93,9150620989088540393569),(96,8080597252170094690443),(99,85771571437601),(104,64383048328715367900954771),(109,64078972100324597892792456),(115,100065759387671),(123,34759827421229969580310534),(133,2332732137901572505995236178280458),(137,1035949424961577160),(145,1288047087694594070),(147,136905372737650),(148,1098999267841179804),(176,133605092925618),(177,7859263322892843270280),(178,1288047087694561294),(181,990912328639144083),(182,990912328303599755),(184,1121528814205796521),(185,981886983952629915),(186,986375739971616902),(195,1540279456911474758),(198,12987084341976047943712),(200,576511335945879578),(205,66497856869826268782346380),(212,12987084341976316444704),(213,1288047087694594062),(214,1288046537603203086),(215,1558296054712582170),(222,86871888822305),(226,83569393541151),(227,123155906691105),(229,1558296054712647706),(230,128108541304966),(231,1085494517279613073),(245,12685107368),(246,911232676960712175905661231149),(248,222104838832168),(255,101251780625804488224759890),(256,13208413748962376736809),(262,1121523314097250473),(263,72846303851798961763590289),(264,1040424433863508106),(268,287236849089221411937397956634),(273,891425031574052344718489616454),(277,1085497268139008167),(287,136905372786901),(290,32340684347767820887670790),(296,131950053122079),(299,1085496716369977517),(304,1058470170803527819),(317,130304208887976),(322,1558296054712647754),(332,1531950),(333,100067437764751),(334,3383424),(353,17833685210871661313736710),(361,18943669410329915171187442776304508942),(362,34456525915544701768908806),(363,9187577560622870315189),(365,12987084341976316379168),(367,601694174053453080856019460127),(383,9150670557278186832060),(389,1117025764334338260),(390,134700644655253),(399,102266997989522),(400,1040455773099180166),(401,12987084341976316444752),(407,118210789040295),(413,2103172047373022330904),(416,12359895043470191624224),(417,604188189753744392773382275201),(419,1121530463204581529),(426,7505387856700126030729720984199195),(430,94904624852840169098043423),(456,220457719136328),(464,131951731154975),(514,129207784546474),(520,1540279456911376406),(525,183623811153990),(526,183623811153934),(527,183623811121166),(528,183623408467982),(539,1540278906820018198),(541,72544072563542783595520129),(548,307652482543082742329659862627937365123086),(558,4243192539749424783379),(569,1094495670428459155),(581,71636972158769917806723212),(590,8855392030110675296287),(594,1540279456911474710),(595,1558295504352788506),(596,576478346570022926),(597,16926990841650492131688462),(611,442414),(614,1837521980254421017),(616,1103483625746530456),(622,12987016787981636993041),(623,10551803340134145040406),(624,576491542320398358),(625,4722911466257004249113),(627,15101198369),(628,133605830647955),(634,990912328102002771),(642,8855401025765057486870),(643,4722776342873476685846),(644,1058469622188712090),(653,123705796829329),(655,123709890822301),(660,12765583798204147130397),(661,12618090910408166268998),(662,16107184225),(663,10551974491763392094230),(664,6936839127603273488371326264623110),(665,4722776342873476685841),(666,1504255606821888014),(667,10551929449170115747865),(668,123623216985036756824997898),(669,576478346570055697),(675,576527280542253112),(676,3539072),(677,3408000),(678,3506304),(697,4746653352266591340086406861701179),(700,596758434119136656263451410584),(705,1044962122311188519),(711,1094503367077224661),(715,576486592974413846),(716,891425031574052344718489354278),(725,3473536),(727,9150670557827942711496),(736,35063091961364546388115530),(744,15090940898555117887506),(748,9150670557278186627245),(753,1121528812594897041),(754,1099010266178748588),(756,7343118680582060154419973536170054),(761,132506923434160),(781,9187428909396083916950),(782,9187573052623585460403),(799,134703866249397),(800,9150688575523980214422),(812,75264635327054367130222736),(818,576493191252230170),(823,133605092483219),(825,576478346570055702),(827,544988887400505424),(829,213856219643910),(830,2353044271366085089298874074783786),(831,216055242899462),(832,213308745809960),(833,34456525915544702910005266),(834,222652312666118),(835,224851335921670),(836,1842038771873669164),(837,1896072624640409638),(838,1616823056242884630),(839,3514655),(840,3547451),(841,183624683593798),(842,3547409),(843,123155504037921),(844,3547417),(845,3383583),(849,213310893555784),(850,52176945458194211648724393209652174875),(854,968389382095683719),(855,218256548134952),(856,220455571390504),(857,216059672625224),(858,3187043),(859,16712097976),(860,162181455118376),(862,162179173138438),(863,32038452888361113923944458),(865,9150639005139001606187),(867,4722830383870988599310),(868,2744623),(869,316946806048744545341571121166),(871,118211527385238),(872,1302586),(873,1058466873409265803),(874,1697887849535553558),(875,616564261504849560192244039702),(876,3449143),(879,3547447),(880,7932820613957418115208),(881,3416379),(882,8966158071747718054092),(884,27808651491857247890653210),(885,129758144315491),(889,10551929453568162258970),(890,576514084523606048),(891,3099395317538511470598),(892,218258695880776),(893,3285347),(894,3318109),(895,222656742391880),(896,224306009833544),(899,3383631),(902,3481935),(903,3514703),(907,316941969755201819257287737366),(909,3449175),(911,3514711),(912,120959836463210),(913,4722780864068108902429),(914,12802288102178310799385),(917,3514715),(921,32342160285460896812359702),(922,4722762847470307696671),(924,36574286156395326617550880),(925,4722884455657577693222),(926,576524531696156754),(927,1058466323049701515),(929,1824024375511933004),(930,15101173963),(931,36574286124865180886564896),(934,3383655),(935,34760454700612563551961138),(936,1508763056686776390),(937,11585073225236054728730),(943,1010267275345448851108805279782),(944,3416427),(946,8375303745207907532842),(951,4132561606655254822952),(952,12322906983029065572432),(954,123155906789409),(955,576514084792041504),(956,1585329197751697440),(957,8302003221998886633617),(958,916185044975410292786373419106),(959,287236849716500806075570118703),(967,2842959),(970,3449191),(972,2951812344557387202574),(973,1302574),(974,576519582350270546),(975,86446239585456102966550542),(976,38689795628726339013705742),(977,576493741612089370),(978,3440768),(979,10551803352778528759833),(980,4722884453457749278807),(981,9003105606939157643476),(982,544988887132012576),(984,544988887400448032),(985,4665516300418730521124240043409478),(991,1035949424760234184),(992,4722848401019082522671),(993,123709823377561),(994,56825306493165181198278796),(996,1117015867252736089),(997,1292580927314640918),(998,128108541436114),(999,12323478962721729855535),(1000,871584749912845593437014818848),(1001,119857237205085),(1002,13208337187767973240879),(1003,1433658),(1006,8486322015908584087594),(1008,4722803382066648186909),(1009,576487143736950822),(1010,32342160285446053338234894),(1014,120410617389210),(1015,4722830383871055749134),(1020,1121529912643469464),(1022,990912328639144095),(1025,31133049948863736691679246),(1030,8265105217604838694970),(1033,123708481208477),(1035,132506923376816),(1045,131955691233424),(1046,73148498570861897797746822),(1048,8929260079443331440723),(1050,783713205171257366),(1052,9150566911255912357917),(1055,576493741612023834),(1057,118211594559689),(1058,1085496717980942540),(1061,10551947470165694996502),(1062,133605361377478),(1063,95667176218673),(1064,1504264404458881094),(1065,14430126151),(1066,3449209),(1067,1094503917638443206),(1068,13872496542763753201752),(1069,1121529914053107933),(1070,74962367014719950362837190),(1071,16926990841650492131713038),(1072,4722884429816101527578),(1073,3481959),(1074,316949224269467305101740408864),(1075,576527279736946744),(1076,3547423),(1077,4722911480553876947000),(1078,11142297321521979711530),(1079,136351656902713),(1080,1288055334098952214),(1081,1771099121151472033814),(1082,118210990121095),(1083,10551947470165694996494),(1084,11142315338119512449038),(1085,1094477525801844870),(1086,1044962120432033961),(1087,10551974489564368805902),(1088,777494657245019666799711871002),(1089,16375980203),(1090,31435871654542306642878486),(1091,14831845466),(1092,132506923630800),(1093,69519949954279140380377110),(1094,136905506832562),(1095,132506923581642),(1096,103909955985435),(1097,136905574195401),(1098,7932820615056929751176),(1099,3514721),(1100,132506252288160),(1101,986374640459989126),(1102,72846451650959024357851345),(1103,3099395317540793450536),(1104,15101305032),(1105,3481903),(1106,120407194820742),(1107,1292563332980850710),(1108,16926990828142991851642902),(1111,2547999),(1112,8929278100440655380518),(1113,3547439),(1114,123709890437265),(1115,7895602824300059607054),(1116,14832853192),(1117,120410952876179),(1118,136905506963634),(1119,1094504467595583658),(1120,3416411),(1121,136905372737720),(1122,132504909906065),(1123,16712098024),(1124,16644964481),(1125,2744607),(1126,2951794321361710825489),(1127,16644833409),(1128,2941271),(1129,26599578080260235488075790),(1130,8966198612391372693708),(1131,133055537406035),(1132,13208413754460270542886),(1133,8633787858466026315806),(1134,118211795402899),(1135,132505111175335),(1136,9150670557827942449320),(1137,1558374128561045530),(1138,3481969),(1139,129206173802669),(1140,75264561580639609352175791),(1141,120410080493651),(1142,3449203),(1143,132502963200105),(1144,833263249520951440),(1145,986406530055766216),(1146,7674750867052342616200),(1147,118208171532426),(1148,132506252378321),(1149,1918659564040838266886),(1150,13872496542762679066649),(1151,3416435),(1152,11142315338119445266446),(1153,13208332681418425950255),(1154,129207784136843),(1155,576522881220673568),(1156,132506923581610),(1157,12617424989),(1158,8264979077780931534899),(1159,134156593750236),(1160,120410617757896),(1161,3481963),(1162,4564002723179489224994332432891951),(1163,15839494325),(1164,13355929156955450859567),(1165,1103514963975757970),(1166,1504330924509757510),(1167,35063092006408789468790858),(1168,4722776328030002585614),(1169,1085497268072218825),(1170,9150688575525389566132),(1171,990912328102043782),(1172,16712106089),(1173,136349642858551),(1174,128650578813027),(1175,1499166),(1176,1094495120404332698),(1177,123709890977992),(1178,1914089222441615402),(1179,74961665795205130460020768),(1180,986406525961584774),(1181,120410617782426),(1182,128658296430691),(1183,128108205932745),(1184,945838393240854617),(1185,1013430876397363357),(1186,116562259968199),(1187,8302025743299048464534),(1188,1288047087694561297),(1189,2842752),(1190,990912328102060191),(1191,129755929460842),(1192,121510196510920),(1193,123709823377559),(1194,1302582),(1195,123709823377563),(1196,16712007797),(1197,16711065705),(1198,8670879544034477555811),(1199,15100747921),(1200,15101173920),(1201,15839494205),(1202,12281176079),(1203,133605361377430),(1204,129207314784410),(1205,133605831188693),(1206,1094498968963555482),(1207,134155519877308),(1208,16712106153),(1210,1094498968359362743),(1211,1035951624186159304),(1212,1121528813132095697),(1213,132505983885488),(1214,3357685765020355543046),(1215,127007620407462),(1216,1099011915513651410),(1217,1053963273782313164),(1218,1616822506151526422),(1219,136905574023357),(1220,131956496572573),(1221,1932092624492609558),(1222,62871485144761566481203340),(1223,1121528813870252208),(1224,27506272503542194532073478),(1225,12765561280206010277919),(1226,132502963167313),(1227,12765628834750780399645),(1228,7933050323380293140618),(1229,981871590654828571),(1230,1013398432951787547),(1231,129207784661197),(1232,26296202859679909463449626),(1233,1085497818096238760),(1234,1657386792527921249),(1235,1121529914053066964),(1236,1085494518957400233),(1237,1585333595798052896),(1238,1504320478410629134),(1239,86441553801710807428620317),(1240,3837386691975114735630),(1241,1121530463809020113),(1242,123708548259985),(1244,32342123342433154566053902),(1245,126458267320520),(1247,1121528812528042168),(1248,14430126215),(1249,136905573720217),(1250,1950088878576943126),(1251,136905372393641),(1252,123708548309137),(1253,1558304301117038618),(1254,1504246260704862239),(1255,15906644173),(1257,576514084792107040),(1258,13208413754460270772294),(1259,129207784259659),(1260,136904701657257),(1261,70727916245987999745302542),(1262,62128917282904),(1263,1044962122311319752),(1264,136905574195431),(1265,136905507045596),(1266,64987437370481044064665735),(1267,8929282601297611768013),(1268,12987084341976249245728),(1269,12765561280205473407007),(1270,70727990321195224450588704),(1271,73450951463264431780536494),(1272,3357699280217485934598),(1273,1612416766616289350),(1274,11437373169657520209951),(1275,133606502260949),(1276,1062978719844090060),(1277,133606502310101),(1278,134156258123976),(1279,133605831123122),(1280,12322934004627232448586),(1281,851282595832750218),(1282,1121528814205984976),(1283,1288047087694594065),(1284,8855085744102650011686),(1285,118211795427475),(1287,2730433392477196206094),(1288,1099010266179010764),(1289,284758551638698843234070356050),(1290,1121529914053157077),(1291,3210111812980367835146),(1292,109416679050727388246532170),(1293,195164521971718),(1294,1013430326641533073),(1295,1080987069898645704),(1296,186368428949510),(1297,127558852591655),(1298,720663361888641039),(1299,136900741759129),(1300,1878060425422848074),(1301,596753897990752253614205550732),(1302,120960976576539),(1303,2951794321361710792721),(1305,3039567),(1306,1508769654561849426),(1307,4243161010154053894150),(1308,2941275),(1309,56831271429371022594851252093598662687),(1310,10551803340134145040398),(1312,48362825755862776908226697),(1313,1504264404458881038),(1314,3357699280767241740306),(1315,1666466567536140370),(1316,35063091961362347096424518),(1317,200666509836360),(1318,3911169165215450349574),(1319,8855450586256714039440),(1320,990912328102273183),(1321,85222285721734),(1322,118211594117258),(1323,117580801518802893183246351),(1324,968358042658816138),(1325,103916265373864),(1326,9187559541275551695048),(1327,1121526064285843656),(1328,120960976576587),(1329,14429634643),(1330,16711614581),(1331,1612345848116297815),(1332,132506923532469),(1333,3039579),(1334,544757697290793403921059741836),(1335,132506990542953),(1336,15089576277628300640262),(1337,1062978719844114637),(1338,132506990739537),(1339,7627077366491404415415201427030088),(1340,118211594150041),(1341,14832697501),(1342,8892393620046274076817),(1343,1085466478122434705),(1344,1089990971021230278),(1345,1089998118048161993),(1346,1085494518957547718),(1347,1085494518957662409),(1348,1841989291232845834),(1349,1666456664482406450),(1350,111829881547431942942285874),(1351,118211594166431),(1352,1121523315976626377),(1353,118210789040281),(1354,127008023060630),(1355,132506990485703),(1356,132506990485680),(1357,12987084350772745011232),(1358,1121529914053157045),(1359,1094504467595583690),(1360,931043344366741608341088960596),(1361,133605831139541),(1362,1044962121573015718),(1363,133605830860978),(1364,851282596570955932),(1365,1085497817089925330),(1366,316946805790526156555893858326),(1367,28110587807869520008265734),(1368,11142090152090762821673),(1369,1058466873409249419),(1370,1085497268139172013),(1371,103915392925853),(1372,3431499767861029175324),(1373,1085496717980950733),(1374,8929309628392866971849),(1375,62871706699349633019265160),(1376,70730425165314363635752986),(1377,986406530055225478),(1378,7464226349789387355817909219360840),(1379,14429634631),(1380,1630361895557636173),(1381,1121528812326690992),(1382,8892371093253520957623),(1383,111830102944381927290249266),(1384,8966104026352293486731),(1385,127008761258150),(1386,8966180598543021744346),(1387,127008022642823),(1388,1085496717242679497),(1389,133605830910133),(1390,1121528813870252205),(1391,118207768879242),(1392,8929215044004330766538),(1393,1085481871217631337),(1394,1089990971021205705),(1395,14429085719),(1396,1666466566462398514),(1397,120960977158219),(1398,1117025764669882573),(1399,73148646153823890047664332),(1400,2891904),(1401,121510733349021),(1402,127008022716551),(1403,118210788843655),(1404,8560329705972183711912),(1405,134156593627341),(1406,16712106041),(1407,1121528813870399662),(1408,1058466323184050376),(1409,1085496718383489169),(1410,1288055334031802390),(1411,1121528814004502732),(1412,2351232),(1413,576477796478664718),(1414,66496823753066854013345931),(1415,1121530463406080189),(1416,129207381868717),(1417,1121498024121827481),(1418,1094495670428213395),(1419,136904768413877),(1420,136903963140277),(1421,111229698818183583327068231),(1422,136905506611381),(1423,129757137445021),(1424,129207381631133),(1425,16712007893),(1426,136904701305001),(1427,136904768364713),(1428,136905372819625),(1429,6752269527285920612497),(1430,797232803033186448),(1431,1085496718383653076),(1432,12684951709),(1433,4722884447410435317786),(1434,1121529913717514440),(1435,8892393620597372199057),(1436,16376365229),(1437,4722848400468722704410),(1438,10588822942266880737311),(1439,130306826453197),(1440,129756399468732),(1441,277331515976455218006417620998),(1442,53199119357155448965939336),(1443,12618554794363924963350),(1444,134156593365165),(1445,8707872130065598111873),(1446,9187573055922657452232),(1447,8670987639222433071242),(1448,136905305669845),(1449,83565098557457),(1450,136905641001160),(1451,986399382491603098),(1452,9150675060877478756552),(1453,1008927827197239452),(1454,10551929453568162258958),(1455,1878051077896093722),(1456,1121529913046376658),(1457,133605092409491),(1458,1085495067505270953),(1459,86441553801713007995387935),(1460,851282596369686674),(1461,616568195015381426598733054156),(1462,121510196502728),(1463,136905574113481),(1464,1666430276136091730),(1465,7626502960197297506168624367894600),(1466,1666466560019677234),(1467,136904768299161),(1468,136904701190297),(1469,120960977551507),(1470,12618090910408166268950),(1471,5903674262249538740366),(1472,837756402579759239),(1473,16711614645),(1474,1085496717913587888),(1475,136905104359645),(1476,1121528813199163593),(1477,9187564045974623625361),(1478,1950089428668301334),(1479,1121528813467689169),(1480,284752505349182113926925770781),(1481,116009685147786),(1482,1094503917571096746),(1483,11142315338119512449041),(1484,1842004685268148230),(1485,1824007878944710662),(1486,1639371844329545772),(1487,1044962122311000233),(1488,1630361895557619754),(1489,8670987648019666911370),(1490,8117414157133615882380),(1491,183632468197446),(1492,14765400237),(1493,1630362445917298730),(1494,1085497266528559277),(1495,10551947455322220896270),(1496,120410617741466),(1497,35063091988392191936053318),(1498,1103514961828012178),(1499,1085496717645291693),(1500,1008921229120831632),(1501,98416425255046),(1502,986403230916870298),(1503,1094498968695120058),(1504,8966135548799832473746),(1505,1094498968963571890),(1506,73450582456316567458594962),(1507,8523413684433464967302),(1508,6789122481387425939603),(1509,134155184054453),(1510,1612398074918617126),(1511,1040449725651321031),(1512,127007620407335),(1513,16711909557),(1514,13651113095330943262802),(1515,111829918476942290041921591),(1516,1612416766616289318),(1517,1878064824006098994),(1518,129757137436840),(1519,11437499272096421175334),(1520,128107534688406),(1521,13060772240176380764199),(1523,120410080518298),(1524,120410080534685),(1525,1089992620221554834),(1526,1094495119666118810),(1527,13208990287230585815110),(1528,13651113095330943262770),(1529,1121528814205796553),(1530,1121529913650462902),(1531,86871082655759),(1532,13577380161131920097297),(1533,104580237375512742778593309),(1534,12617969311018801094687),(1535,1085496717980688557),(1536,67707520536664406315245599),(1537,1013430876665806993),(1538,10603585551),(1539,164378196393990),(1540,133055739748507),(1541,14630608971),(1542,1094503917571063974),(1543,15436791879),(1544,1094503917638443174),(1545,995415378779332754),(1546,1117025214175502509),(1547,129207784399021),(1548,129207784300717),(1549,1414190210337841178),(1550,9150404799263593086998),(1551,74962330125735402235445422),(1552,1085495068646342832),(1553,716152614832693382),(1554,132506923630768),(1555,1504261105521393734),(1556,1117025764669923533),(1557,136905507045564),(1558,8486321992267675230262),(1559,62870636635070971071570062),(1560,7933045807683017572498),(1561,123709286916241),(1562,10671489039),(1563,69521130230669326701690954),(1564,1094498969366208720),(1565,13577348635934797389872),(1566,1085494518957547689),(1567,7416311777694326096017),(1568,118207903088787),(1569,1121528814205984944),(1570,132505111339181),(1571,1896078671618916402),(1572,1360182748199043086),(1573,132506252443860),(1574,16711852201),(1575,16712007861),(1576,134156593750204),(1577,1433630),(1578,1508723469435748366),(1579,132505379938449),(1580,990912328639144093),(1581,73148498570861901959028936),(1582,134155184021661),(1583,13355929156955920621615),(1584,1121523315976298665),(1585,11678121999),(1586,15839232093),(1587,1044959372726829158),(1588,1099008064873668765),(1589,576510785049116686),(1590,1117024664621293736),(1591,1121514518809747640),(1592,8560307181378184339527),(1593,133605428207773),(1594,129207381893308),(1595,123709756276893),(1596,129206643695786),(1597,6789217058629136621704),(1598,16107962497),(1599,8892375602350840471697),(1600,13208386729564038815782),(1601,9664471121),(1602,119860794843274),(1603,85768416796697),(1604,9150666051479267508390),(1605,1013430876665798801),(1606,8707921672960638042284),(1607,121510666264714),(1608,9664602193),(1609,11142887295272188502030),(1610,136905573769388),(1611,128103306305670),(1612,13651113095330339184727),(1613,1117025764669620397),(1614,13872496542763753201720),(1615,15089576277628300705802),(1616,990912328102273181),(1617,1117025764334076084),(1618,103367622207080622914215958),(1619,136903225057464),(1620,34760565385583354886971479),(1621,8523413693229625057414),(1622,11437499272096421175318),(1623,1085497266528452713),(1624,1085481872090669224),(1625,981870484633411611),(1626,1085497267334021288),(1627,75264524642109965081100456),(1630,9187523506978356928641),(1631,15101132960),(1632,123709823361169),(1633,711654509138894875),(1634,1558304301049856026),(1635,131947905646680),(1636,56826228938466804081344666),(1637,1094502817254269129),(1638,1094495120404390089),(1639,1094502817254269082),(1640,15100780689),(1641,12322888959833321889823),(1642,11437373169657520111647),(1643,15100747792),(1644,11437247068317056942099),(1645,1819518574713471015),(1646,9187311814154826997899),(1647,134705208270977),(1648,131951059410991),(1649,1080965627274182828),(1650,594274089419844137426158207116),(1652,1504258906229702670),(1653,123709018071193),(1654,1433654),(1656,1044962122311319761),(1657,13208337187768711438383),(1659,1914089222441812010),(1660,1751932692720738310),(1661,1121530463808970936),(1663,127008760971369),(1664,8966135553199758000274),(1666,123709286514833),(1667,1751930493697449994),(1668,792729752825872427),(1669,1085496718316142761),(1671,1085489020929548464),(1672,57125729955436995786694682),(1673,112443752355270242096021554),(1674,14765433011),(1675,1121528813467541680),(1676,1121528813467705520),(1677,132506923532405),(1678,136905506914492),(1679,14314948153214964662301),(1681,13356465085861937504303),(1682,11437526291494759424041),(1683,123705595469969),(1684,1121529913650503862),(1685,109411956121223638827786285),(1686,1085497268072161446),(1687,8195009592078595304595239553302568),(1688,134155117068476),(1689,1823983689688825871),(1691,950361788171845811),(1692,133605428469948),(1693,129757473112221),(1694,15101288608),(1695,129206173704365),(1696,11585037196439035723823),(1697,72845455256526777952116878),(1698,15839207605),(1700,75264524664632913973436616),(1701,1094503917570941109),(1702,1121523314298642585),(1705,123709823328401),(1706,132506252378272),(1707,6752323570481717518472),(1708,13208332681419566800943),(1709,1121528813870096557),(1713,16711590041),(1714,9187573047676253159636),(1716,1085481872895901865),(1717,1062978719373934731),(1718,16106922065),(1719,9664061455),(1720,1360166255524700198),(1721,1085496718316085393),(1724,9187523481139364069520),(1725,14428987415),(1726,72846488503905427805044880),(1727,136905372786872),(1729,1121498023584923801),(1732,8117346603139205382289),(1733,66498483964537087903039633),(1734,321263112565330333312722423503567937839244),(1735,55617266144289887205113992),(1736,1121529913650028701),(1738,102814874558598),(1739,62870046285209169762017416),(1741,136905506594969),(1742,1121530463137374361),(1743,7859141725703172726934),(1744,1499182),(1745,111829881506892948957519927),(1747,1824007880823758854),(1750,8892389113697934983342),(1751,98967926169768),(1752,128105185681579),(1753,108203104088588605979025455),(1755,1094495670428688586),(1756,837756396002205711),(1758,118208171548743),(1760,465519862336850895076083253388),(1762,8892389113697733558444),(1764,8043618171433854951451),(1766,435805674616520401644369838214),(1767,12322934004627232448526),(1768,86871619936289),(1770,79171347030041),(1771,1360173952038944806),(1773,134155184078957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c1ea89650839 0x14b412888870aa2 0x2ce40fc45ad98fa 0x20ac23c8631163a) (w 0x10dc607843b164a 0x16b42768b7b089a 0x1a8438d870d0a0a 0x67c46481230d3e)) (q (w 0x15540dd8551103a 0x31f42968251110e 0x10ee40d83a10266 0x20ac35b849d15c1) (w 0x1f1c4008d53068a 0x206c21d80e501e6 0x221c2a8881d1192 0x10ee63e852d04a2))) (q (q (w 0x41c088889b03d1 0x19ac1668b748223 0x155465081851016 0x1276276844d18fa) (w 0x1854282c2cd1015 0x2c313839902da 0x494082865b194e 0x444400849d03d2)) (q (w 0x1a741cd88ff096a 0x30cc3da8a07119a 0x36dc2268465104e 0x67c46484ed16f6) (w 0x6ec2a88423103a 0x14b412888870aaa 0x10ec1d0813318fa 0x15c2758a548223)))) (q (q (q (w 0x20741d0843b0222 0xb3418e411184a2 0x4444ab87ea824b 0x314a0b6cc7d0a16) (w 0x303c45b42518222 0xe2c2c284bd01ce 0x11e405586870e02 0x7743e384231036)) (q (w 0x231c1e383b71056 0x1544200844b079a 0x77c3fd8d6f1192 0x2ae63e850b0aaa) (w 0x17405589530969 0x25c0fd802d00be 0x22cc34a8d710132 0x213c6b7841d0e22))) (q (q (w 0x5b427882510ff6 0xf54200844b078e 0x6ec2a88423104a 0x7743e381d90fb6) (w 0x142c2aa81df0f6a 0x253408887eb18fa 0x1fac63e850b0aaa 0x1c3448e402d8222)) (q (w 0xd6413c86e70b8e 0x245c33683690702 0x20744058141059a 0x209c0ec87db0846) (w 0xe644e78a810736 0x77c415802d15ca 0x154408887eb0aaa 0x30d420f405d98fa))))) (q (q (q (q (w 0x9046b7829080bf 0xe342e387fb109e 0x1fe41c3805c812f 0x1fac63e855503ba) (w 0x17640088c90222 0x208c1ee855d0bd1 0x22cc3b08795012e 0x17c38887090e16)) (q (w 0xf2421886570cc2 0x2a0441087b50736 0x6454189c9104e 0x209463e88a10a32) (w 0xb440e81110fd6 0xe2c02e40999192 0x17608887eb0132 0x115c3b8855d1469))) (q (q (w 0x25c364805e8133 0x7fa04bc7b50862 0x208c3b8809912b6 0x23244108c0f012e) (w 0x1ed421881110fd6 0x206c4138457104a 0x25e016881d00ba 0x2f5a055c111125d)) (q (w 0xe1c4058bfb14d6 0x16843ed86570c4e 0x232429688a10a42 0x207408887eb18fa) (w 0x50410c416d805a 0x19b4405862706d2 0x7643ed83870cce 0x20040b68c7d0aaa)))) (q (q (q (w 0x207408887eb104e 0x25c055816d805a 0xd2a04bc05d1036 0x195c31e887d0716) (w 0x7742d083c7194e 0x23242a885550896 0x31f44e781110fd6 0x22843308b6e8157)) (q (w 0x2ae63e88c90156 0x35c4308856f0be9 0x23fc3b987fb109e 0x1c24383838d1166) (w 0x10c4313805f0e22 0x7fe2e584570f6a 0xe343b9884f0be9 0x195c2c4805f0e0e))) (q (q (w 0x2ac4108c0f03fe 0x232441380970b96 0xb440e81110fd6 0x1ed4218805d1036) (w 0x156c3a84097904a 0x20846078d6500be 0xb408887eb16a2 0x162441287b50862)) (q (w 0x27f202fc8c9118e 0x16844508a5d139e 0x231c318805f0116 0x31f446480970d6e) (w 0x272465f405d80ba 0x1fac02e808b83be 0xa1202ecc7d0222 0xe8c22b841b0f1e)))))) (q (q (q (q (q (w 0x8145c68710812f 0x200419987fb0836 0x31bc1c6839b01ba 0x206c54084b30716) (w 0x2324306847b012e 0x22c3da8431103a 0xf5441281110fd6 0x31f428c88a109f2)) (q (w 0x1740168c8f0012 0x209c00c805e83bf 0x22c016856d03be 0x17e63e81110fd6) (w 0x2a0c055816d1035 0x20842d088c70716 0xb446488a100be 0x31f408887eb0116))) (q (q (w 0xe2c116821680bf 0xf1c2c2838d194e 0x7fc4fc40ab879a 0x2b9432b881b181e) (w 0x2084413881d104a 0xfbc00280ab0ad2 0xf34463802d07da 0x20ac02e84010732)) (q (w 0x154408887eb0116 0xb64648c7d00be 0x15e202ec0e5145d 0x22844a9405f8cc2) (w 0x1552088c1b31132 0x1a320b6c52103b2 0x1574637857b0666 0x2bfc41089bb040a)))) (q (q (q (w 0x1fec30688230ad6 0x12cc06e84af0736 0x35fc31e834a8367 0x2b6459489bb13c2) (w 0x200408888cf0366 0x206c53c84b3021e 0x115c226802d071a 0x7fe3e6865683bf)) (q (w 0x226465f425193c2 0xd2c4ce86d08697 0x17a1d0c02d119e 0x230c47c8c4b0caa) (w 0x281202fc63b0c7a 0x94433189bb1682 0x6ce56c81b28877 0x43c400838d0876))) (q (q (w 0x6cc400443b8966 0x356c62b88f08367 0x26ec5028d7f1886 0x18ec1c6866d0366) (w 0x10ec259810f04a2 0x171c00483ee821f 0x220c1c3831f176e 0xbec0fc85d5121e)) (q (w 0x169c2cd86230ace 0x1adc46386310c3e 0x39c44241b3904e 0xe2c2c4880110de) (w 0x233c1a581dd165e 0x6bc3c787ce863f 0xb4467834b133a 0x127641183dd0ff6))))) (q (q (q (q (w 0xc6436d870d0f9d 0x25d4400886f01ce 0x1894160849d1016 0xe343fd831f0ace) (w 0x13e41a581dd0116 0x228449188210746 0x312c00c881b11f2 0x1354467802d13f6)) (q (w 0x13540ef81b3104e 0x35a18fc02d089a 0x126431180bd1a2a 0x1b4205ec5190c6e) (w 0x13e41c6808b093a 0x7742ea80bd1896 0x233c413816d0696 0x13540ef81b3063e))) (q (q (w 0x6a06bc02d089a 0xe6c1d188210716 0x2f447c839901ae 0xd2c0ee882702da) (w 0x13540ef81b3119e 0xb418f85df089a 0x6c547881a8037 0x77c0d988cf0696)) (q (w 0x6e226802d09aa 0xd2c28581b109e1 0x154205ec8cf103a 0x17a06bcc4b12f2) (w 0x22842d286570716 0x17e1a581dd01ae 0xb4226801b017a 0x9f42f18d7c83bf)))) (q (q (q (w 0x19b431d8381188a 0x5545558667122e 0xc7e27684f10ffa 0x127666f8d450cbd) (w 0x12f601685a5164d 0x92c410855d0cf9 0x209c2b5882315fe 0x28cc20e44eb8ff6)) (q (w 0x156c1ea852d8c26 0x189c27589090b8e 0x9dc3fd86691ade 0x12f40fc82b104fa) (w 0x108c22182a3059a 0xe2c5f98a991002 0x127446388271016 0x207418f88b90b4a))) (q (q (w 0x113400d80bd03be 0x16945c38387005a 0x77c40e831f1172 0xb4226801b017a) (w 0x233c2d28b868037 0x19a431384ea83bf 0x12f40fc827d0562 0xe2c54c88010546)) (q (w 0x169446381df093a 0x233c016831f1172 0x98a0efc1691016 0x170c2e38d3f11d2) (w 0x59c0ef85d5102e 0x169446384f702d2 0x233c016831f1172 0x35bc2ad852c82d3))))))) (q (q (q (q (q (q (w 0x1fec4848627059a 0xac413b86691016 0x12f40fc827d070e 0xe2c21184431002) (w 0x17544448817093a 0x22e42d288c7104e 0xf54467802d063e 0x35bc3cc41df82d2)) (q (w 0x2a6421184430546 0x22e4405824b17e6 0xf5401688cf063e 0x1e6c0ef882302d2) (w 0x22e42d28b87070e 0x5a6467802d063e 0x2084313855d123d 0xe5423c8a870cae))) (q (q (w 0x15ac41388230b96 0x241ea88cf118e 0x77e2ea85df07e2 0x177c0ef8b230731) (w 0x2aa432f431f919e 0x22e431d8a510cd6 0x12f65f488cf0732 0x1fea296c657119d)) (q (w 0xe3441088010efe 0x294454389c71016 0x18f43308b6b03f2 0x12f41ca852d0c4e) (w 0x231c413856b063e 0x177c2f085cb119e 0x1d3a18fc5d51046 0x206c40583a3059a)))) (q (q (q (w 0x209c58c855d1002 0x7e4410838b08ca 0x166c1cc88b9169a 0xc7c2c485a50b4e) (w 0x17842ef85d51046 0x5a4467801b005a 0x2d4022810a863f 0x22041ab85770b7e)) (q (w 0x1e0434888631226 0x1fec308824b0f0a 0xe342ae82691016 0x208c0fc836906f2) (w 0x245c33688270c4e 0x15a44108afb1576 0x166c52f88b9169a 0x233c2c485a50b4e))) (q (q (w 0x42e55a866c816b 0x198c32b44bd8a26 0xac469f84ea8a5b 0xe2c54c88010546) (w 0x139429686690c4e 0x231c25e8a5f0216 0x2a62085c80b119e 0x42c0fc88b9164e)) (q (w 0x1072272c8cf093a 0x108c62b8b4b18c6 0xf5438686030c0a 0xe0430a8be90f02) (w 0x199c33686270c76 0x271c40082cd09ca 0x1274405810b03f2 0xc7c05a88c7104e))))) (q (q (q (q (w 0x233c016801b02d2 0x2a5c5a040b5870e 0x2a04331810b8c06 0x231c24684750cae) (w 0x315c6bc4169919e 0x199c336863b04fa 0x5a430186051696 0x5a605a88cf005a)) (q (w 0x18ec18fcc5b08e9 0x2d44f184e58cce 0xb40b4859b0b4a 0x32c461544eb919e) (w 0xe64204831f0d6e 0x169c2cd84eb091a 0x233c01681690b4a 0xd0c35b4169816a))) (q (q (w 0xe9c6d34343919e 0x1cac3c58575094e 0x1d8c3b3862f0f2a 0x209c2ae85b9123e) (w 0xbb458c880b0686 0x159c23e863b091a 0x166c1cc81f91042 0xb42c485a50b4e)) (q (w 0x208c1ee88cf0c86 0x15744ac891e85db 0x231c41384eb87ba 0xeb423a452d919e) (w 0x208411f857f0732 0xbb4463856b0a5a 0x17842ef85d51046 0x6c01681690b96)))) (q (q (q (w 0x5a605a881d119e 0x11d62b5838d15fd 0x183423a456f8baa 0x233c05a81690366) (w 0x140554475805a 0x171c3368b41191e 0x7e413b827d08ea 0x15bc5028c430466)) (q (w 0x27842cd863d0cba 0x233c0b481b30c1a 0x32d2055c02d016a 0x2114200840302e2) (w 0x2eca23ac8cf0b86 0x7e41d1827d195e 0x199c48b881b0c4e 0x157400d810f0cda))) (q (q (w 0x18342b484751046 0x5a40d980ab1042 0x15be01680b5119e 0x199c40d86270131) (w 0x15bc2118099821e 0x11d44118821103a 0x6cc30680ab0ad2 0xb405a88cf02d2)) (q (w 0x208404c881c821f 0x2ac2b484751046 0x233c0b481b30c1a 0x169c53a802d016a) (w 0x26601688cf021e 0x206c31389291425 0x26427c843b0b82 0x11d441183dd0aba)))))) (q (q (q (q (q (w 0x15a4410881d0036 0x5a40d9860d0156 0x26601680b5119e 0x15d41d182511035) (w 0x162431387630f2a 0x1574296891f0b72 0x172c2ea882307ba 0x6cc05588210132)) (q (w 0x233c05a881d02d2 0x180a04cc01b005a 0x23e450240ab91f2 0x15d451c84a6816b) (w 0xb402f8098821f 0x16a41c682bc80bf 0x19a43018a99188a 0xb42ae85b90b96))) (q (q (w 0x1ca448980990116 0x5a600d83dd050a 0x10dc18d839b0b05 0xe2c400886f01ce) (w 0x20842ce8a831036 0x1c9c36f871b02d2 0x15ac1ee82850e5a 0x22842a78abd1046)) (q (w 0xd2c0ee801b09f2 0x20743068099005a 0x126c4ef416980be 0x1fec1c389148367) (w 0xb404c834b071a 0x208c2e5836907ba 0x5a448786670cd6 0x129a0b4c81d005a)))) (q (q (q (w 0x18443c1872b0742 0x211441183dd0aba 0x30a400d856d0ad2 0x207401680990c1a) (w 0x9460b4862700be 0x1b421d0c05f0741 0x2d041b483a10432 0x20741c588010c4e)) (q (w 0x5a404c802d087e 0x8642fd81b28433 0x18342b582511042 0x8660168099087e) (w 0x206c1d0c1110965 0xb447c848f0432 0x228210cc1690132 0x10ee2a886611246))) (q (q (w 0x206c0738cad0da1 0x18443c286df0742 0x86424788450ab6 0x2004437843b11f2) (w 0x6c12888210716 0x1834614834b03ba 0x189c016809900be 0x1d6c111416982d2)) (q (w 0xf643c086b310c6 0x247c3088649078a 0x15741d18bb31492 0x16ec146879a8433) (w 0x218c4898ce90af6 0x20a2111c3a30e1a 0x88c38e81870c8a 0x179c1d1855d0432))))) (q (q (q (q (w 0x866016805f0036 0x17ec10c81b31041 0x206c411856b0b96 0x123c232890f0cce) (w 0x312c211843f08fa 0x135428580bd0aa2 0xb402f860d02d2 0xf7468840bd8132)) (q (w 0x20740b4c66b133a 0x153c47c8bed0c6e 0x2641a581b1087e 0xe343fd83871016) (w 0x177c2e580bd104e 0x1d943d541b3805a 0x13e42858519103a 0x26400d85510876))) (q (q (w 0x202c1c687fb0496 0xb405e8827070e 0x23e40d989fa8433 0x209c04c802d0432) (w 0x27bc5c241b3817a 0x8662ea85651b5a 0x1b425984671895 0x86441181b312ce)) (q (w 0xe1c1c681111016 0x2f4413802d0132 0x172c0b4405f80be 0x163c4fd8637103a) (w 0xb404c834b0a32 0x1b641180bd104e 0x13e428585731039 0xb43fd806d1896)))) (q (q (q (w 0x264045816d0036 0xe1c405838d00be 0x10dc1c580e680db 0xe8c2ba87550e3e) (w 0x211400c855b1036 0x2cbc285851d0b12 0x1b42ea89fb1896 0x2f4413805f1042)) (q (w 0xb41a581dd0036 0x153c55e401b8132 0x6202fc50b1142 0x584625806d8a16) (w 0x265c09d87248133 0x17c44387db1046 0x6c3f584f90a42 0xb4467834b0a7a))) (q (q (w 0x208c605841c817b 0x123c2ea870d1306 0x2524335866d0d42 0x7a43da837b00e6) (w 0x15446258423088a 0x30a4656880b017a 0xc641608099104e 0xb4467834b0376)) (q (w 0x20043e380e310de 0x154204cc01b0fd6 0xb405e87b5088a 0x1b42a840bd919e) (w 0x25243da80bd088a 0x38c04c86dd0d1e 0x6ec00d87eb0f8e 0x200401688cf0696)))))))) (q (q (q (q (q (q (q (w 0x6455e89da8133 0x142c450854f110e 0x14f400d87eb09f2 0xb4467834b0376) (w 0x243c24784ae817b 0x10741ee81119046 0x2334350839b0e1a 0x6ec40e813b175e)) (q (w 0x6c3f580730696 0xb42a884231896 0x232c5034169919e 0x2ec41ea8133083a) (w 0x10fc0b4846509da 0x2f42a88c4b0846 0x1fac3da87db00e6 0x79c0f181bb0036))) (q (q (w 0x5a6467802d0696 0x31fc3fd80830179 0x640f48a810792 0x142c28c85211142) (w 0x233c1a5801b0fd6 0x44205ec169005a 0x107420f83dd0736 0x1fac43b86a10e1a)) (q (w 0x202c2118c4b0376 0x15441a5801b0706 0x233c0b48099017a 0x6143364099805a) (w 0x207423287ed1556 0x7a43da80730132 0x2f42a88c4b088a 0xd2c00d87eb02d2)))) (q (q (q (w 0x107204cc02d119e 0xf5409980bd98aa 0x2332088c4ed1762 0x26440d813318e2) (w 0x11ac2b584450f6a 0x123c33385fb121e 0x6ec211843f0222 0x153c47c801b0fd6)) (q (w 0x5a601688cf0696 0x23fc3be855d18cd 0xf5420e87090ec2 0x208c2fd816909e6) (w 0x243c33388270ad6 0x1fac088848f08d6 0x108c04c81bb0036 0x23e41a5854f087e))) (q (q (w 0x1f6a0b4c8cf005a 0x3943e3818583c6 0x6ec4678165175e 0x156c64c88268367) (w 0x243c42289fb0c4e 0x10741ee88230baa 0x1a7435088ff0e1a 0x23e40b4881d0366)) (q (w 0x1fac21184390a9e 0xb4467834b0036 0x20820b4c0991036 0x2b542c4855b14ce) (w 0x175402f8b2f108a 0x1a7c3ca851d0a32 0x1544285881d0366 0xd2c04c881b02d2))))) (q (q (q (q (w 0x6c3f5802d119e 0x142c290881d13b6 0x1fac0b4855109f2 0x233c1a581bb0036) (w 0x1ccc3eb4169805a 0x142c0728823103a 0x15443e385f309f2 0x1ed422281e7056e)) (q (w 0x5a404180730ff6 0xd2c0dd80991036 0x6c01688cf0fd6 0x27844d788048133) (w 0x198432c87af09d6 0x345c63f85cb0bc2 0x146445085a517e6 0xa1439688690a42))) (q (q (w 0xb404c812708ae 0x153c0dd84f907ba 0x22842d28c7e82d3 0x1cc3fd81690f6e) (w 0x146404c802d0106 0x6ce2f08bf282d3 0x5a600d81690fd5 0x1c6c25381a7086d)) (q (w 0x1dc4384870b1182 0x277a0f4c3dd0746 0x115c0f487bb0b36 0x11143f580730f6e) (w 0x5a42a88423087e 0x126c00d85b30ad6 0xb404c81270c1a 0x1ef45aa890e82d3)))) (q (q (q (w 0x10fc22287eb00e6 0x1ef210cc5510872 0xadc68c422380be 0x20c03987fb0446) (w 0x88c02f87f48447 0x183400d81690432 0xd2c0168099024e 0x3254334405f805a)) (q (w 0x1eca093c5d504ae 0x309409388450b12 0x209a093c23f0c76 0x159c1ee861f012e) (w 0x20841d181271046 0x315c31d823f091a 0x207404c84230812 0x25e27c802d056e))) (q (q (w 0x123430f8ca9104d 0x198441185670732 0x17cc41085890b4a 0x263c304897b0c0e) (w 0x207404c84f9012e 0x43a04bc02d056e 0x52c41384570aba 0x18ec58c880b0686)) (q (w 0xe8c1cc81f907ba 0x17842ef88230ace 0x20842c485a50b4e 0x263c30486070be6) (w 0x6c3f58099005a 0x49e30f8826821f 0x159c0f4844d08ae 0x8fc48788211046)))))) (q (q (q (q (q (w 0x43c2118c570c76 0x1fec3da82b7012e 0x1fac40e808300e6 0x26400d802d00be) (w 0x2644bc8c5680bf 0x11341764097805a 0x1f342e585e10bbe 0x263c30486070be6)) (q (w 0x1efa087c099005a 0x110c62b8097047e 0x1fec3da82b7021e 0x207440d808300e6) (w 0x26400d802d0fd6 0x1984055405f80be 0x146445085a50cae 0x264016805f01ae))) (q (q (w 0x25e31d89b280bf 0x26fa055cb8f0aa1 0xe640fc848f1796 0x16942d385e11556) (w 0xadc46286090c0e 0x20c3fd80730f6a 0x6c04c805f0fd6 0x25c62b40d7805a)) (q (w 0x1cc3da80d71716 0x6c04c805f0fd6 0x315c5654097805a 0xadc04b850f1172) (w 0x20c03987fb0f6a 0x6c016805f0fd6 0x337c32b405f8132 0x143c5c48398812f)))) (q (q (q (w 0x35e04c802d0a26 0xad4158849d03f1 0x43e04c802d0bfe 0x37407986cf1035) (w 0x6c3f582051152 0x5a604c8ca70666 0x181202ec3a300b9 0x7a604c802d0b4a)) (q (w 0xc9c6048bb51991 0x198c25a84af018a 0x20845e88872818b 0x6c3f5816901e6) (w 0x161402e882082d3 0x20041a283250f8e 0x2cb4062881b02d2 0xa8c08782330ff6))) (q (q (w 0x329c32b866103d2 0x108c22183c70f6a 0xe642d288c701ae 0x145c28787eb0eea) (w 0x6c016850b0a26 0x2ea440b405d8132 0x269c58b8aef03f2 0x1741c983950b4a)) (q (w 0x3160168099138e 0x18ec2f084bd0731 0x271c58b865703f2 0x112206bc02d0132) (w 0x17ec41085691716 0x4445a680d70b36 0xb41c487fb018a 0x1fac02e805f0132))))) (q (q (q (q (w 0x246a087c4230036 0x2dec27689e10c62 0x107467483d51042 0x20045ae86a10e1a) (w 0x2640168423021e 0x6c3f5805d00be 0x177c5b5410f8936 0x8fc2cd8a051112)) (q (w 0x2984210411193c2 0x1a8438d870d086e 0x5a65ae80f30d3e 0x2ec41ea8133141d) (w 0x17546a4421989da 0x21a409981aa8447 0x15d41ea875709e6 0x88c411855d1362))) (q (q (w 0x8645a688270ad2 0x200406280d70b12 0x44441083a302d2 0x264016849b021e) (w 0x6c3f5805d00be 0x23142248cb4818b 0x19b448b81f904fa 0x2d341cc85690bbe)) (q (w 0x166c3e6882108ca 0x271c02e805f01ae 0x26401683890ff6 0x19b413e81e881af) (w 0x169458b81f90bc2 0x26401689c701ae 0x35e062881b00ba 0x13cc1cd83d50841)))) (q (q (q (w 0x6ac06e8133096a 0x1e04434870d02ca 0x223c411410f8f0a 0xe1457f88210aba) (w 0x18542ad82cd1016 0x44604c802d0c22 0x24b20b4c9870cd5 0x2bfc0fc88211652)) (q (w 0x264016838506f2 0x2b9c30a41e98ab6 0x5ac61842518956 0x7e43088349089a) (w 0xb34405837903d2 0x35c400833304a2 0x17c00d87eb021e 0x18c4413863d0c4e))) (q (q (w 0x174062881b02d2 0x2f54411416b8132 0x20842b48223089a 0x19746bf85a50f9a) (w 0x6c3f5810f005a 0x18c4413862700be 0x174062881b02d2 0x77c08841e98132)) (q (w 0x177c5558399089a 0x7a432a816b0cda 0x189c31d8631104e 0x35c400810f02d2) (w 0x26401680c51036 0x6c3f5805d00be 0x35e2f08b1e818b 0x2dda087cdd1103d))))))) (q (q (q (q (q (q (w 0x337c62e41118b4e 0x35c087811103f2 0x6c01680c50eea 0x174055805d0132) (w 0x200202ec099005a 0x1fac4e3805f16ba 0x2ae04c802d0036 0x222440e83dd1045)) (q (w 0x1c3467484210846 0x17c1d180ab0d42 0x26401685a700ba 0x2764594856a8157) (w 0x2082062c5a7118e 0x264062881b0156 0x232c21040ab805a 0x208c07183dd02ca))) (q (q (w 0x1f1c1cd881d1002 0x197431d83491502 0x17c0558b2912e2 0x6c3f589c700ba) (w 0x26401685a7118e 0xb4088810e8157 0xd2c05580990036 0x2ae01680ab0376)) (q (w 0x5a60dd834b0059 0x110c65e8a7f0c11 0x2640168a7b0b4a 0x43c3ba81c70156) (w 0x7e20b5c01b02d2 0x35c51341df81ae 0x5a43ba810f02d6 0x2ac04c801b005a)))) (q (q (q (w 0x1a742ae8a2882d3 0xf7443b88270b96 0x208c4058d1d0ce2 0x337c5348b1906fa) (w 0x166c06b882103f2 0x2ac02f8099005a 0x207400d87eb02d2 0x25c0ef416b80ba)) (q (w 0x2ac04c802d02d6 0x16fc5648b42812f 0x1d841d3845d0b72 0x1a743f28a0f0aba) (w 0xd0c3cf814b104e 0x208c2b3880b07ba 0x7dc66f8a691632 0x1fac0b4805f0bce))) (q (q (w 0x25c02e881d0036 0x264016859b1042 0x206c27289ba82d7 0x208c1ee855d1362) (w 0x278c413856908ea 0x20840b581f90bc2 0xb42c485a50b36 0x2074055805f0132)) (q (w 0x4ec3ed416b80ba 0x2a0440d41df903a 0xe6c25381e988ae 0x231c413881d141e) (w 0x1a74460809902d6 0x17404b81df0356 0x6c3f5816900be 0xf541ee8720812f))))) (q (q (q (q (w 0x26432b863b012e 0x25e0b5805d103a 0x202c19982cd10bd 0x2c6432f87c71002) (w 0x7e466f8cbd162e 0x5ac4638827012e 0x5a4055805f0132 0x26204bc01b0fd6)) (q (w 0xf54587416b8cae 0x23042ea81af0cd2 0x6ac3f2869d1046 0x5ac2d28a7b03be) (w 0x5a402f8099005a 0x17440e801b0fd6 0x208a0b5c09709f2 0xe640ef8bb70fca))) (q (q (w 0x5a402f802d14f6 0x17440e801b0fd6 0x7e404b863b09f2 0x2ac04c816b0c7a) (w 0xf540f485c083bf 0x11d454b8d3f0ab6 0x13e402e881d184a 0x25c330863b0c4e)) (q (w 0x209c055863d03f2 0x77c2d2816b0c62 0x2a020f4c02d0132 0x170422b881b0216) (w 0xe1457f88210aba 0x198c330863b0c4e 0xb40ef85a5104e 0x2640b586310ad6)))) (q (q (q (w 0x1f940a5880b07ba 0x13e40b481e91046 0x6c3f5805f012e 0x312a00dc05d103a) (w 0x2fca02ec6670c76 0x17e28c88a111f2 0xb400d85e10132 0x26400d85e100ba)) (q (w 0x313c0fc4097805a 0x1762a8805d0bf6 0x224c1cc405f80be 0x146428e805f0cc2) (w 0x8fc05a405d80ba 0x2ac04b805c80bf 0x6e01680990036 0x1c342a884230839))) (q (q (w 0x6ac3f286a109f2 0x115c21b402d87ba 0x25e2ea8b4080bb 0x2662e1840113f1) (w 0x24245db82790cd9 0x23b43d240ab8bc2 0x13e416d40b58c26 0x5a647285aa8217)) (q (w 0x5ae26480e50949 0x10820efc71f086d 0x7a638781ad0946 0x10da111cbdb0a95) (w 0x94625381ad0832 0x16aa12bc1bf0a75 0x226440942ed926a 0xc9e1ee8534864b)))))) (q (q (q (q (q (w 0x1a3c1a1c01b0a99 0x167c30443498246 0x1a421e80a88743 0xf260678194874f) (w 0x274a013c02707a5 0x15f432b43d38036 0x7d40fb82be8877 0x112604181aa857f)) (q (w 0x117632b84d10cb9 0xba223ac9130b55 0x18f42f240cb8196 0x1674610449b83ee) (w 0xc9224ec8a10a32 0x1c3c2a644a383c6 0x17540628ca28957 0x12f62b5856903ea))) (q (q (w 0xbb2015c02f0055 0x235c47142ed87ba 0x1396499855489a3 0x23ea275c9d51041) (w 0xd6c01f800d048e 0x153434786730356 0x1c021adc54b0dc6 0x1dc2296c4b9097e)) (q (w 0x109c38045358956 0x262c2a6442b8856 0x24ca2b7c3a30a9f 0x81c2bd4573887e) (w 0x6c2a545798ac6 0x11d623a85be8afb 0x15220e2c1c5103d 0x1784470457f938a)))) (q (q (q (w 0xb34332458383e6 0x19b413c85c48b53 0x16ee2008abe8b5b 0x111a2e0c1e1187d) (w 0x8dc44445e59312 0x78c2ab45e98be6 0x55c0c945ef8a42 0x17ee04184208beb)) (q (w 0x17fe07987cb16b9 0x330205ac55d0169 0xe8c02e462f8a3e 0x1ae203806a80bb) (w 0x20ca203cb471035 0x185422b883717e2 0x196c247847a8c8b 0x19561f485c68c93))) (q (q (w 0x71a32cc3cd143d 0x373232fc1bb0142 0x21da332c00500c6 0x10c420f467d9612) (w 0xcfc31a8cfa8d1b 0x1a5638d87a4867f 0x206c4138a8d1039 0x209a34ec8231042)) (q (w 0x6c4118821016a 0x1b262898aec816b 0x34c2368c4c110b1 0x6a236ec3950c76) (w 0x11945d846e38982 0x77469e46e7872a 0x18dc23586228e0f 0x1c2e3f687748e13))))) (q (q (q (q (w 0xfc6034806107e1 0x1f6c3f581bf0f69 0x187e318861e837f 0x2352388c1170389) (w 0xaec1074719872e 0x1c760eb8b0c841f 0x1992390c6791535 0xe543df466583e6)) (q (w 0x2ee00d80ba8e4b 0x1792393c6791559 0x6c60e45e5872a 0x7860f08a2a8e53) (w 0x22c233ac67510d5 0x19e43d0472d8036 0x19e633c89068e63 0x20d22f2c3970bc9))) (q (q (w 0x6c3ee47338036 0xb7e00d82de8e9f 0x10723a8c4010aa1 0xf545d3475595d6) (w 0x1d960a087de8ec7 0xab635786cd0559 0x20c21f6c40107d9 0x191611188ff0c8a)) (q (w 0x2643038db10c05 0x672366c4050bae 0x1260bc81730092 0x5ce2cf822b0b01) (w 0x3312115c3390a8d 0x37240d547678296 0xb8c312477d8f3e 0x13c0bc477f88e2)))) (q (q (q (w 0x5e617782d4809f 0xb560dd81990ee9 0x1122177c6cd1089 0x278a224c54d0d1e) (w 0x202a141cd1d0506 0x6c40e87b50a66 0x6c57845338fd6 0x33607e80cc8f03)) (q (w 0x61a024c049032d 0xd7c33547838746 0x12bc1e383990c6e 0x2fac27b47858aa2) (w 0x9ec2e4478f89e6 0x280c2e3427b8b86 0x1b6c38685fa8f27 0x1e7e22684a48db7))) (q (q (w 0x2b42063c0c7103d 0x239c61547a187d6 0x175c0b847af8bba 0xb5e31a82d682e3) (w 0xfac2598a5309e1 0x175e6db846d1382 0x1ece01781db0255 0x15da3dbc2d704f5)) (q (w 0x3b447d47bb930a 0x7e23dec33701ea 0x17d2157c2af0566 0xaac40142b3819e) (w 0xf7420e45f580ea 0x4bc182812a8f7f 0x4ec66187d8860b 0x248a3e5ccb3101e))))))))) (q (q (q (q (q (q (q (q (w 0x168445047cf8bc2 0x1f7631889708fb3 0x134600d894b09a1 0x20fa0f4c68f03d1) (w 0x1f740fc47df8496 0x1fe615a8d0a8fcb 0x16e229bc5370f8d 0x208c1ee85ab1226)) (q (w 0x2d7a3fec01b103a 0xf742be834303d2 0x1ec36348038106 0x3b466c48058492) (w 0xfd41fe85b89057 0x8a411085769063 0x16b62ee85ac8453 0x347435b87dd14b5))) (q (q (w 0x13a62b284e89067 0x34e241ac4670965 0x2aec36648378a46 0x1f1c643881e8d9b) (w 0x217e616880690b3 0x21b2435c4c10de9 0x108c44448738496 0x1c44269801b031a)) (q (w 0x32b43eb48778a7a 0x35b23ebc0e30dbe 0x634329858910ee 0x6c3eb87410f2e) (w 0x21bc400882909a6 0x1f5e3e3853d0e22 0x194c2c488891ad9 0x108c269801b0f2e)))) (q (q (q (w 0x1dc1e180ac8f2f 0x47c08e831b001e 0x1a6436f887f0246 0x6a41fd879710d2) (w 0x1c44269801b031a 0x1fec3c080e30a7a 0x200441487c70fae 0x147c4a140ad90de)) (q (w 0x47e3878420823b 0x9521e1c01b0955 0x21a451e46998d82 0x6c34a47118a92) (w 0x1e5e4da89328d2b 0x20ca388c01b0e21 0x29cc42247d78506 0x128418d48338baa))) (q (q (w 0x158c3a5868910ce 0x1b7c2d588630aee 0x128c5a948778a92 0x14840e3487d8f6a) (w 0x25c444487f837e 0x1ba61ee86e89103 0x221604480ff0371 0x18406c83090331)) (q (w 0x5a42fc40d98012 0xc26322854a82d3 0x209219ec33d1b1d 0x137640f87b509ba) (w 0x12d2322c48108c1 0x1dec2ac40298052 0x1dd40df81bb0ef7 0x13964da84e49133))))) (q (q (q (q (w 0x8f61e8823d0b61 0xf465b486630c45 0x226e0a980850371 0x206442486c30dd1) (w 0x2f1c2568bc08d87 0x169c5b2865c8dd3 0x210e42189ba9153 0x5d2425c0e31095)) (q (w 0x259c49d810d0212 0x2da40cd417588da 0x75c44d419b85ca 0x10ee21d84ae9137) (w 0x15ce2aa85730ab1 0x19b2455c5171941 0x1c02456c3790bc2 0x274c37a84fb0852))) (q (q (w 0x153444b89e9099a 0x19cc05984a69163 0x19ce2a6872b028a 0x22de1d184c10821) (w 0xf5427c83410839 0x13b21a0c4f709e2 0x1a6c1ea87370216 0xd0409981ab017a)) (q (w 0x42e687890e817b 0x106a04bc817012d 0x3ac128434189ae 0x128420f40eb88b2) (w 0x33c2128c679085a 0x133227bcadd0b36 0x25c2f944cd94e2 0x1a6e0a581ac812f)))) (q (q (q (w 0xd52461c1410fb5 0x115430b435587aa 0x1dac33d86f90592 0x17ac2e9876f0ed2) (w 0x1040088273044e 0x320414a87e3077a 0x16ac43185491166 0x11d41fc854b11fe)) (q (w 0x119c42142c98aba 0x309a1dec5511896 0xcac17244558956 0x345425987850186) (w 0x312c21c816108ce 0x231a036c06d0aa2 0x24ca0b0c7d70fb2 0x1552195c019199a))) (q (q (w 0x6c14e44398a42 0x1cc4d68948853b 0x152e460857c8957 0x348a37cc1411396) (w 0x303441347698b96 0x15144f8841a8ed7 0xe8c2b78437097e 0x1e162a6871f0e1e)) (q (w 0x72e2a0849f0395 0x25f404083a5083d 0x151425c8541050a 0x13f43514843897e) (w 0x2bc0e548c989f6 0xe8c3c18843086e 0x33a40408784815f 0x1cac0578545093e)))))) (q (q (q (q (q (w 0x2be2a6870f0e3e 0x27c20e5c3410645 0x295c21083dd0af2 0x10942a186a30d6a) (w 0x225c43181cb0852 0x115c1a185ab0e56 0x1c720e5c3a3089e 0x109419140d981b2)) (q (w 0x1a44c6434189fa 0x13f65fa88268843 0x88a2a1cbc3104d 0x153616685a9145a) (w 0x7f466a82250525 0x1a84451869f0db2 0x1a7e22b881a8af3 0x14c6362871b0a61))) (q (q (w 0x13c23c2c0e30f8d 0x189441348438a16 0x181c54c8b408c4b 0x233647c86069197) (w 0x1892467c2c306ad 0x183e226855b0c1e 0x23561b582c706b1 0xdba46bcad5104d)) (q (w 0x209a1b7c6af0dde 0x20c34d46ef911a 0x223600c89e28d37 0x16fe12783e10b7d) (w 0x17d22b7c01b0add 0x229c4a445f58862 0x23865b18826914f 0x6f40df81bb09c9)))) (q (q (q (w 0x6f44af81be89cb 0x2a740fc48e78eea 0x8ec09848e995ba 0x156211dc23d0b62) (w 0x6c2244445888a 0x5a600d81688893 0x241e13f827d14d9 0xf7e0a483df094d)) (q (w 0x2092075c14501d5 0x291420e44eb89d6 0x245604189cd1227 0x16a4166828d0afd) (w 0x22fc413428d8036 0xb5e2b282d68aff 0x134c115890b13a5 0x11b4413422b8036))) (q (q (w 0xbae30682ea88db 0x209a16ec2dd104d 0x18e441346358c6a 0x188631088268c73) (w 0x209a311c623104d 0x21ec41345658aca 0x15ae306856a90f7 0xba230cc619104d)) (q (w 0x183423d42e98c1a 0x63600d818c88f7 0x209a0d4c01b0351 0x18dc41346318c62) (w 0x194600d86508c6f 0x1932329c01b0ca5 0x6c327464d8036 0x119e23388268c9f))))) (q (q (q (q (w 0x11e2235c46b104d 0x11c441344798c1a 0x17de00d85f688e3 0xb6a2f8c01b0be1) (w 0x6c19142db8036 0xb9e30682e68647 0x209a319c633104d 0xb8441342e385c6)) (q (w 0x17e600d85f885c3 0x209a254c01b0951 0x18342b448bf9262 0x1c5e00d87168ad3) (w 0x1382485c96d104d 0x278c41344e18036 0x138e00d84e29237 0x1cd248ec9fb104d))) (q (q (w 0x1c6441347358036 0xc2e306830a8e33 0x209a48fc60d1501 0x2a8c4134929942a) (w 0x215e42b8826925b 0x29da2a3c01b0a8d 0x6c2a4492f8036 0x1e9600d87a48a93)) (q (w 0x1e722d5c01b0b55 0x6c550479d8036 0x24d64b588269263 0x209a4a1c9ff104d) (w 0x2a7c413494993ee 0x25363068a829297 0x2b82426c84d104d 0x183457249538c1a)))) (q (q (q (w 0x1eae3d5882692b3 0x1ea24adc60d13cd 0x18345ac47a98036 0x25ae3068aec92cb) (w 0x209a42ec85d104d 0x2f14413496d962a 0x1bd600d86f492e7 0x2dca4bacbed104d)) (q (w 0x183449249798036 0x1c8e00d8722924b 0x1cf239dc01b0e75 0x6c5fc473d8036) (w 0x261661c882692f7 0x1dda45ec8bd104d 0x183464d47778036 0x262e6158826930f))) (q (q (w 0x209a4cbcbbf104d 0x1834651499d954e 0x26b65e08826934f 0x1e8a4d7cb35104d) (w 0x333c41347a38036 0x26ce66688269363 0x209a4b3c967104d 0x6c63549b595b6)) (q (w 0x26f66658826936f 0x209a3e0c01b0f81 0x1adc41349bf9a3a 0x27166a588268d6f) (w 0x209a4e7cd01104d 0x6c3f049d19a52 0x7b600d81ec8fc3 0x209a4e9cb95104d))))))) (q (q (q (q (q (q (w 0x6c29d447388e6 0x1f8e00d87e28a77 0x165a3f7c01b0fdd 0x6c41f45978036) (w 0x1f4600d87d0907f 0x218216fc2df104d 0x6c43248618036 0x1906306864090cb)) (q (w 0x219a4c0c981104d 0x183439648678036 0x276e3068c1e8e5b 0x1b22283c01b0a0d) (w 0x183441646c98c1a 0x6600c8826905b 0x209a363c01b0d8d 0x36dc413458f8b1e))) (q (q (w 0x278e00d8a0893bf 0x209a4f3cd91104d 0x6c0c846e58dca 0x19be33788268323) (w 0x1b2a30ec61d104d 0x6c4f446cb8036 0x27be00d8b3293d3 0x209a18fc60d063d)) (q (w 0x187c41349f19aca 0x231e46388268c3f 0x16a242dc85b104d 0x6c1ad45a98036) (w 0x95e00d825686b7 0x24824fbcc11104d 0x6c23a49218036 0xbb600d82ec88eb)))) (q (q (q (w 0x14d225ec60d0979 0x6c37145358036 0x27ee00d8b0a8dc7 0x209a2a7c01b0a9d) (w 0x183434e433f867e 0x192630686488d3b 0x88a05ac60d0169 0x1c2441342238036)) (q (w 0x27f65b088268e13 0x209a3c7c60d0f1d 0x183426842838506 0x1ebe3d7882689a3) (w 0x209a3f2c7e5104d 0x31cc41345d78bae 0x280e00d8b3a93ff 0x209a33ec01b0cf9))) (q (q (w 0x1e8441347dd8fba 0x1dfe3bf88268f43 0x20123dbc7b7104d 0x20dc41348058036) (w 0x1f7e00d87de906f 0x209a274c4e9104d 0x6c56043d187a2 0x183400d83089413)) (q (w 0x22c600d88b08613 0x209a374c6e9104d 0x20d441347d78fae 0x32e30680ca906b) (w 0x2f20bac175104d 0x6c33940bd8036 0x19ce00d88768c1b 0xb22435c01b10d5))))) (q (q (q (q (w 0xef441342c98036 0x115600d8454877b 0x209a036c06d104d 0xcac413416182c2) (w 0x2be00d80ae8657 0xd020e5c01b0395 0x6c2a643418036 0x153644688268037)) (q (w 0x209a43bc8e9104d 0xb5c413488d9b36 0x209e4278c4885af 0x208a3cbc7971aa5) (w 0x20743f5880b06ba 0x20e641c884086bb 0x208440e855d1741 0x1ed421787769083))) (q (q (w 0x23a627c8962909f 0x19b433585df0c7d 0x16ac2ae8cf68c7f 0x350417c822292c7) (w 0x28362a48691058e 0x283e40082cd0169 0x20844118db31001 0x28566b684549427)) (q (w 0x280a50fc2cd09c1 0x189c2a34a29859a 0x1fc0d64a2b8c46 0x28be0a089ee945b) (w 0xe5c1f2851312a5 0x28ce34a8b7c9463 0x11b420085d71305 0x2fc06d4a3593be)))) (q (q (q (w 0xf1c1e788950962 0x4040b688a10a32 0x125624a812c8a33 0x2840518c5719c5) (w 0x28e64598548912b 0x247a51fc2c10c45 0x2baa522c81b0736 0x143400c4a498a1a)) (q (w 0xf4c260882894a3 0x343a529c53d018e 0xa0c4c58a5584fa 0x26f44d9860294af) (w 0x13046418738937b 0x1ce63018589103e 0x20a440f84c107a5 0x145c27c82b9018e))) (q (q (w 0x178440d8a990a16 0x178445c89bd1172 0x296e2118676937b 0x1f2440f87471051) (w 0x6d40d8812d10de 0x4cc18686f30fd6 0xd3459c862709e6 0x31c21181f303ee)) (q (w 0x2ee44ef881b01ae 0xc3c62288f918ae 0x26f4336827d1532 0x152443485e11292) (w 0x2d220d8c5e114ae 0x108c5f941b594aa 0x1d43f7430d8eee 0x1d1e15182b10ff6)))))) (q (q (q (q (q (w 0x6cc62b87b91196 0x198c287830d1076 0x13e428581b51172 0x110c59b41b58bc2) (w 0xc3406381b4861b 0x142c2f088b90b4a 0x1ddc40f41b58a2e 0x31c0da8a050846)) (q (w 0x13e445c85a5061a 0x6d628b850b0bc2 0x13d2287c13310c1 0xb3443086150266) (w 0x189c62284011016 0x169452f87a511da 0x22b42f0866d06d2 0x18140da8b390362))) (q (q (w 0x17840da866d04fa 0x1fac09c8860836b 0x208c3e087fb071a 0xdfc1b482cd0fb6) (w 0x202c0d881b5130e 0x6c40da898706f2 0x202c2878bb089eb 0x13d40858399091e)) (q (w 0xda41bc827d1532 0x6c40da86c9130e 0x20342a341b18bc2 0x6d627082cd1032) (w 0x261c185837f16b5 0x88a27ac3950bc2 0x6d4406849f059a 0xd2c40d88290a8e)))) (q (q (q (w 0x19dc40f41b58376 0x181c2118b3909f2 0x31a406388290572 0x6ec1a5881b0bc2) (w 0xd2c27a81b50c4e 0x261a0dac1bb0362 0xde44d3449f86fe 0x17840da84f583ee)) (q (w 0x20ec5118292836b 0xe643a38075078e 0x13042c487b90c06 0x22cc42a86510c9e) (w 0x1fec15185490f4a 0x18dc313881b0562 0x20a40da85e10cd2 0x143e2f0866d0a4a))) (q (q (w 0x143c302c5e11195 0xae4302450f818e 0x18dc6aa850f0c0b 0x6d40dd85e10cd2) (w 0x178448e88cc8a1f 0x30c24a88588c2b 0x199c24683d10c46 0x31c5d68c570c6e)) (q (w 0xdfc13e834d0c2a 0xc3c0da850f06f2 0x6ec2f081f303ee 0x4b42488a78836b) (w 0x216462b81010376 0x17840638775175a 0x7cc0fb834d06fe 0xd360dd830f0696))))) (q (q (q (q (w 0x261c1e8c0190cd9 0x6d41a684958bc2 0x171c2b341b58362 0x14c6968987139e) (w 0x6640dc8a7b00a2 0xe1c0a9806505ca 0x31a172c5e103ee 0xe3410b82e50c0a)) (q (w 0x6c424a81f30016 0x1be2172c30f0376 0x207441187db0fa6 0x25c133828700ce) (w 0x6c42f082b9071a 0x99e1c3880b0012 0xccc1338bc9018d 0x6ec0da881f1256))) (q (q (w 0x13e4217867684cf 0x1ed4063882901ae 0x207c0d884951036 0x2d141c381768a1f) (w 0xae44428089005e 0x99c17280050a1e 0x6d40dd892b0362 0x29401a8b4082ef)) (q (w 0xae404280630142 0x15bc41040638bc2 0x6642608a7b1a5a 0x31c414815300ca) (w 0x2c1c6821700c6 0x5dc06e80ff01f2 0x206c49585e103e6 0x6d440f81b1092a)))) (q (q (q (w 0x11d2031c30f0376 0x1ad451983dd0ac2 0x1a0441182410ade 0xcd42608097050e) (w 0x19c15c80f3066e 0x71c3f58829103a 0x206c2f082690eea 0x6d440f81b1092a)) (q (w 0x18e0dd834b00c6 0x207c5d687d314b5 0x6c42f0834b1052 0xd3440d837f0376) (w 0x2bc0e5406380c6 0x20743ed88210a52 0x153440d881f00cb 0x15f446085ab0e1a))) (q (q (w 0x36b43e086a4815f 0x2bc2b482cd10c2 0x1fec2a486911016 0xda40d885e1071a) (w 0x18c1bc837f1ab6 0x3e60dd834a815f 0xdfc07c80af0ee9 0x194089881a815f)) (q (w 0x202c3368b5b103e 0x1dd41c687fb070e 0x15f446085ab0e1a 0x2bc06382b91886) (w 0x1962f081b100c6 0x35a0bbc5a50619 0x5de2f0817714f6 0x6640998a030f35)))))))) (q (q (q (q (q (q (w 0xc244ac881a836b 0x262c62180970c16 0x1a7a0e5c6270b4a 0x1d1c4108223129a) (w 0x29ec33486270396 0x202c16687b5103a 0x1940bb81c7070e 0x1784057898b0362)) (q (w 0x9fc62141cb80c6 0x189c4118a0f036a 0xb340e586711642 0x17844c5830f1016) (w 0x1940bb81c7070e 0x3e40dd8063015e 0xdfc2f08d3a80c7 0x310c1588cb680cb))) (q (q (w 0x6cc53d40af83e6 0x1dc452240f981ae 0x20bc41e883b08aa 0x20cc2d587770e1a) (w 0xdfc2f0898b0ad2 0x32120bbc52309f2 0x34b469f8217000a 0x2bc53d82b10ad6)) (q (w 0x3e421181771886 0x18c0d881f3061e 0x1941bf85e11316 0x2a5c542406581ae) (w 0x5de032849e81f3 0x207c37180191035 0x13e4290829d0e6e 0xdfc2f081770cda)))) (q (q (q (w 0x19441481b100c6 0x5de679882080cb 0x6ce27087771219 0x6d666a8bdf0fd1) (w 0x1ddc43588390fcd 0x2ae05588448397 0x13e43fd838713d9 0x202c1bc866d070a)) (q (w 0x18c2f080ab103a 0x2ae0d8856900ca 0x24243348627141d 0x16a4430824106d2) (w 0x1784187881d0282 0x1f6c05585690362 0x2a2c05740ab80ca 0x178433489870c4e))) (q (q (w 0x85e461881c8283 0xb340a083690ea6 0x1a440558065061e 0x6c43d288ed0a92) (w 0x19b421f8b5a8283 0x28146ad856b1102 0x2be2f080af0b36 0x202a133c765105d)) (q (w 0x19405784f50282 0xc3c2f080ab0362 0x181c21187768157 0x2be2f0828309f2) (w 0x18c0d887d30eed 0x1784303842300ca 0x1ce43614141903e 0xae4031834f103a))))) (q (q (q (q (w 0x206c5db84f90562 0x2ac4c584090032 0x6c433484930a4e 0x17840a0827d0cda) (w 0x1940d8821700ca 0x64529881a8283 0x19b446582b904ff 0x202c40f87d306f2)) (q (w 0x2ac03281b10bc2 0x2bc40842878282 0xa1c4c5837904fa 0x2ac03185e10282) (w 0xa1e1bc880a8283 0x206c21180630395 0x9f403286070032 0x6c42f086671692))) (q (q (w 0x72e05581410c4e 0x72c41782671411 0x9f444185830afe 0x13e403281b1050e) (w 0x189c5a485e10cce 0x207a0e5c0ab0282 0x2d2413e81cb015e 0x2ac03181410c4e)) (q (w 0x50642d8282815f 0x2bc0a0849d0b05 0x1d1c3da41418156 0x5060a082b91042) (w 0x2bc0a087cf1141 0x2bc2f0891d11f2 0x9f446641418156 0x178448e81410cda)))) (q (q (q (w 0x193a057c0ab015e 0x1e9442a882914de 0x19a424988f90c4e 0x2bc1b4898b0cda) (w 0xdba0a0c0ab0bc2 0x2074414867d066e 0x33ac3da87eb00e2 0x50417a892b12be)) (q (w 0x23e44918c150ff6 0x18c0d882691142 0x19a424980ab1316 0x178405783690cda) (w 0x13e413f881e80c7 0x149c20486070572 0x6c403186690926 0xda44c580650cda))) (q (q (w 0x18e05585e1015e 0x31ea032c4330645 0x2ae01a81bb1a8a 0x188a057c79d1045) (w 0x2bc226845705ba 0x13e405585d50cc2 0x1b8440d8517103a 0x6ec0e38a7b006a)) (q (w 0x19c05440ab821e 0xaec6b440af8572 0xd405580af03f2 0x71c0878a7b18ae) (w 0x2ae3ba85230376 0x63c0308a590255 0x4146ca804e8283 0xdf406983050326)))))) (q (q (q (q (q (w 0x30040f082bb03f2 0xd405785170282 0x71c62b81bb021e 0x148c29280ab0732) (w 0x17f401341418eea 0xc1463d8d45022a 0x2ac15d81f91aae 0x6ec3ba8035015e)) (q (w 0x4ac00f800a804f 0x3004053818f00c2 0xd40dd8141004e 0xe640e38c57021e) (w 0x1dd429185250156 0x2b4c3f9401f8fd6 0x19d2013c1fb040a 0xa344fd40ab8982))) (q (q (w 0x207408d8a32822b 0x1b7c2a4411b995a 0xc3c073811b0283 0x1f1c40589551036) (w 0x46e290810f0a2e 0x148408d8387021d 0x185c4ae88228237 0x23dc259844d0f3a)) (q (w 0x23b440e84f9191e 0x12ba0d8c38d0f4a 0x18423d81cb931a 0xb340d88009010a) (w 0x202c1c589591002 0x207c1cc8dd5070e 0x14840dd810f0f8e 0x46c29285170a46)))) (q (q (q (w 0x7244e487b48237 0x6f43ed87c71142 0x221a08dc11b10b2 0x13e440587db145e) (w 0x33ac28c881b0a7a 0xe1c0dd811b018e 0x22d408d41b1837e 0xaa414941e18362)) (q (w 0x694683868103fa 0xdc4138829084cf 0x184a134c35305ea 0x1f04121855f19b6) (w 0x1d24378826906ae 0x50c10282030d0a 0x138418e81470346 0x1b7c45982cd022a))) (q (q (w 0x1e9447685490d22 0x2f7c5f1861284d3 0x99c3a482f505f2 0x16a412182490d0a) (w 0x3a40d08a0310c2 0x1b7c476826901de 0xb342a487a51166 0x9a6101831c84cf)) (q (w 0x20820f0c1e10ee9 0x209c34685710b0a 0x5a4459870f0b12 0x179c67085490686) (w 0x9fe3da84310ff6 0x259a143c8430e15 0x30e4b985430186 0xe6216ec627147d))))) (q (w 0x2aec2ea894901f2 0x156c5f742e58aca 0x26bc31888928613 0x122439e430d8baa) (w 0xe6c346434d88a2 0xdfe0a785a886df 0x173c2fd05cd 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,121510666362994),(13,66499000275189672045895722),(15,1085490670330953761),(16,1040455773099180175),(17,14429577351),(19,68311725110943160459386910),(20,8486470643495065673878),(21,59847953079089831810809991),(22,68006025366399825278615566),(24,7416311777694326096007),(36,4462669911486872350414054800654482),(37,6494024117452704669832),(39,8043618172539877081231),(46,12618090917005437362198),(47,1121528814205984993),(49,16174653495),(50,12987016787981905887309),(53,111611974221965),(54,132506252402802),(69,15100797073),(70,12618009843415447429145),(75,132506923270320),(76,1062978719844090065),(85,4464621029226963460152),(86,74962071605560355104497695),(87,72845455256526777952116872),(90,1053968764427460658),(93,1117019163707097185),(94,66196436693305051794628622),(96,8080597252170094690443),(97,8338914727845095194738),(98,136905372786857),(99,123155772473377),(101,950359589014364275),(102,64987511238522682488291475),(104,64383048328715367900954771),(107,132505916514461),(108,4462655047742924050855373231497355),(109,64078972100324597892792456),(115,100065759387671),(117,104584702257691367991140371),(123,34759827421229969580310534),(124,1085497268072366281),(133,9003096604687772131504),(135,123155906756641),(136,136905372278937),(137,1035949424961577160),(138,34758794277445106609111062),(141,121506236358689),(142,1013424278790725789),(143,235850210787342),(145,1288047087694594070),(146,11437499272096353927190),(147,134155586912370),(148,1098999267841179804),(160,311),(176,136904701649010),(177,7859263322892843270280),(178,1288047087694561294),(180,62129386946608),(181,12618117929806504124441),(182,15100797085),(184,9187564045424129581225),(185,1085497268072366249),(186,986406529652744306),(187,13208904641871515934767),(188,34456525938062699905761286),(194,123705863905308),(195,1540279456911474758),(198,1585320401054597152),(200,50583642456090),(205,544749839051600474697813344396),(212,1585320401323098144),(213,1288047087694594062),(214,1288046537603203086),(215,1558296054712582170),(216,995381289220464673),(217,4543720299672600211575358299045910),(218,767579045237236939775961128998),(222,86871888822305),(223,86871888756769),(226,123155503128607),(227,123155906691105),(229,532377693172809480414463901836),(230,128108541304966),(231,1085494517279613073),(239,1932092074401251350),(240,995382389537398817),(244,129660504260977257531785230),(245,12685107368),(246,111234457600773039487164461),(248,222104838832168),(255,1121530463070642386),(256,13208413748962376736809),(262,1121523314097250473),(263,8892371075658583056529),(264,1040424433863508106),(267,119857236893723),(268,544759813722724491271470309390),(273,63779392602162),(276,1612345298024603689),(277,6936520760599708434457),(285,74962256302711064495333524),(286,136355549880457),(287,136905372786901),(290,32340684347767820887670790),(296,100949475338879189205049358),(299,17044376600593),(304,1058470170803527819),(307,284760363367005101018954588188),(308,11437229051170372370439),(317,1058470170803470504),(319,7305694370793274613774),(321,136903963025522),(322,1558296054712647754),(323,986403777719517217),(326,34758794277445106273533967),(332,1531950),(333,100067437764751),(334,413),(342,4132304886632550826000),(343,98967926202513),(345,56826413324833400894414988),(351,131953543487662),(353,17833685210871661313736710),(356,284759156212289103443089768486),(361,18943669410329915171187442776304508942),(362,67707963312575267686416417),(363,1121525515335147634),(365,1585320401323032608),(366,115456573587507),(367,55314960695216860261900319),(368,100617327632498),(369,102816350888050),(370,1085496718316494962),(371,851282596369686643),(372,819754100241612915),(373,837768498751094899),(374,59380809293866),(375,1085496717980942516),(383,9150670557278186832060),(386,815239503753166984),(388,13208990287238907355206),(389,1117022464725647475),(390,1121528814138777714),(399,8486484175187554664563),(400,1040455773099180166),(401,1585320401323098192),(402,132506251952285),(403,12322906979730530115598),(405,1013431426623348850),(407,118210789040295),(413,2103172047373022330904),(414,55315034689386229911437448),(415,9187564043223428407410),(416,1585320401255989325),(417,428),(419,1121530463204581529),(420,17594266632214),(421,16175079584),(422,517967839459205205),(426,7505387883296789250697935456788507),(429,2170366398229017461856369264246802),(430,94909310897861870236352559),(439,1504311684532150286),(447,4243160996958571937803),(456,220457719136328),(464,1085494517749383337),(467,72845344589573134576918664),(478,8892366595152122929266),(481,335),(484,66496823744058005826723980),(488,1062969373256810610),(489,53332488683552),(495,1558295504352436235),(502,128657491894475),(504,1053953923772194957),(514,129207784546474),(515,12618554848791562485782),(520,1540279456911376406),(525,183623811153990),(526,183623811153934),(527,183623811121166),(528,515045021133498247701884706958),(533,224307956056145),(539,1540278906820018198),(540,15100805277),(541,9187577554025263587538),(546,132506251952273),(548,25840670990362),(554,58829979648070),(558,1121523862779265176),(563,118211795902578),(565,120410819158130),(566,120410953375858),(568,118211661160562),(569,990912327095312498),(570,58830449360938),(572,963886882650996851),(573,981901281160478835),(581,71636972158769917806723212),(589,1121528264315601077),(593,132506251927705),(594,1540279456911474710),(595,1558295504352788506),(596,17594266599438),(597,100955858443749600448995345),(606,1085492317383893107),(611,442414),(614,240187269024894923367306575878),(616,1053962167290355738),(622,12987588814957059964960),(623,10551803340134145040406),(624,30790016974870),(625,544983387359035417),(626,1013430323286081569),(627,15101198369),(628,1058472916428152946),(629,13208949747138566045766),(635,9187564043226314358957),(638,1121525514999611506),(642,102262299353139),(643,409860003831472150),(644,1058469622188712090),(653,123705796829329),(655,123709890822301),(660,12765583798204147130397),(661,12618090910408166268998),(662,1837521980254511180),(663,10551974491763392094230),(664,6145825153060858341837383464468486),(665,981886983952531488),(666,481941791085092944),(667,10552222205137134026783),(668,123623216985036756824997898),(669,17594266632209),(673,1017933926738837618),(675,66528238829624),(676,432),(677,347),(679,48384350666774),(690,129208120270962),(692,15436898419),(693,15705333875),(695,56630755123222),(697,132506252435616),(700,86743637538542289527496718),(702,416),(703,1062978720179241074),(711,1053963273782337650),(715,25840670990358),(716,891425031574052344718489354278),(724,517946396431958042),(725,424),(726,129207784669357),(727,9150670557827942711496),(733,7564079388915934544008),(735,1630361895557357579),(736,7416298266895443984529),(744,15090940898555117887506),(747,1058466873409724530),(748,9150670557278186627245),(753,1121528812594897041),(754,131955691233437),(756,132506923434153),(759,123709018054809),(760,1657386792527921232),(761,132506923434160),(762,4169428079252425007121),(763,1657386792527724592),(764,1657386792259289136),(765,1504242962169978911),(767,26297162157928485549760526),(774,409868250168680467),(775,97863179329587),(780,134705409843314),(781,9187428909396083916950),(782,9187537010630480781426),(783,136904365981810),(784,134155586650226),(785,134154512908402),(786,124258908258418),(791,123708481183889),(792,16712114290),(793,136905641074802),(794,136905640812658),(795,16443416690),(796,16443154546),(799,1085488469898657973),(800,9150688560678224183411),(802,12470512455318239862802),(804,9187460449436949430387),(806,1693419988130267224),(807,1693419988130267192),(809,1693419987324829752),(810,1062978718434410635),(812,1080992018707652811),(815,67706339863979995392180257),(818,53199119357152700186869899),(823,118208171499634),(825,20106885893416393068330141798646513702),(827,544988887400505424),(828,62128917250080),(829,213856219643910),(830,409860003831472142),(831,216055242899462),(832,213308745809960),(833,34456525915544702910005266),(834,222652312666118),(835,224851335921670),(836,1842038771873669164),(837,1896072624640409638),(839,3514655),(840,3547451),(841,183624683593798),(842,343),(843,123155504037921),(844,14905446625006609326090),(845,10551947470166701629462),(846,111834272426527470155358258),(849,213310893555784),(854,968389382095683719),(855,218256548134952),(856,220455571390504),(857,216059672625224),(858,3187043),(859,16711614578),(860,162181455118376),(862,162179173138438),(863,32038452888361113923944458),(867,463901001343385614),(868,1117025213437550707),(869,34155991687194967395319822),(870,1085496717980836020),(871,118211527385238),(872,113643491678320666228826199),(873,1058466873409265803),(874,1697887849535553558),(875,616564261504849560192244039702),(876,3449143),(877,1400660170740457503),(878,136903896244412),(879,3547447),(880,7932820613957418115208),(881,12987052816778924843040),(882,8523382168583935721586),(883,120410953392282),(884,38386042735230309766337391595998986354),(885,129758144315491),(887,136903291977842),(889,10551929453568162258970),(890,53332220182560),(891,3099395317538511470598),(893,3285347),(894,3318109),(895,222656742391880),(896,224306009833544),(899,123709756268697),(900,120410818887794),(902,3481935),(903,3514703),(904,265729972281516046),(907,29319698144468883111936022),(908,1080992568530608242),(909,3449175),(910,8117283551094550700171),(911,3514711),(912,1585329197751664672),(913,414381198463688733),(914,126458670014677),(915,34155733468806181718056982),(916,1116992773346967574),(917,3514715),(918,1053968764359983142),(920,4169401058205423108110),(921,95668115079190),(922,396364600662482975),(925,517972787932479526),(926,63779392733266),(927,1058466323049701515),(929,1824024375511933004),(930,15101173963),(934,3383655),(935,1035927980456927274),(936,123709823754443),(938,12323415953562860650510),(943,1010267275345448851108805279782),(944,3416427),(945,183632469254214),(947,12765628834200420835359),(948,13356510187279153061935),(949,1058472919313989746),(951,4132561606655254822952),(954,123155906789409),(955,53332488618016),(956,1585329197751697440),(957,1013428124396994705),(958,86446239720617418101612558),(959,1017931725836279922),(960,353),(961,1540287703315832914),(962,83566574952471),(967,8080637785666051260531),(969,71335294236808805858263178),(970,3449191),(971,123709756219537),(972,2951812344557387202574),(973,1302574),(974,58830046847058),(975,1540347076943732758),(976,8670956121169920614514),(977,32989308665882),(978,420),(979,10551803352778528759833),(980,517970588104065111),(981,9003029041347177382002),(982,544988887132012576),(983,1121525513388925042),(984,544988887400448032),(985,5866753748655930482823),(987,9187537018878160076914),(989,31435871780642546117820438),(990,299607785746815195682787483658),(991,1504261105521393678),(992,481918149437308975),(993,123709823377561),(994,56825306493165181198278796),(997,8043618172539943247899),(998,128108541436114),(1000,106394622792095407274688544),(1001,119857237205085),(1002,13208337187767973240879),(1003,16711909490),(1004,1121524415823880413),(1006,16711491698),(1007,481918149437284378),(1008,436899197002973213),(1009,26391433527334),(1010,136901278662770),(1014,120410617389210),(1015,463901001410535438),(1020,1085496718316134569),(1022,128657491066978),(1025,3948013107171844939802),(1026,463903200903553035),(1033,123708481208477),(1035,132506923376816),(1043,11142617126028152455182),(1045,11437373171306787553299),(1046,69521278376613707965841523),(1048,1630361895557537869),(1049,1085496717980967130),(1050,118211795402866),(1051,117110606110834),(1055,32989308600346),(1056,13356478657134496407594),(1057,123709756686490),(1058,1085496717980942540),(1061,86441553675610017862246425),(1062,120410953269362),(1063,79171347513376),(1064,1504264404458881094),(1065,14430126151),(1066,3449209),(1067,1058473471284658290),(1068,123155772538913),(1069,1121528813467705458),(1070,74962256311735308865028210),(1071,8634112154473641828406),(1072,517946946456313882),(1073,3481959),(1074,36574212409954727564607520),(1075,66527433523256),(1076,3547423),(1077,544988887064903712),(1078,11142297321521979711530),(1079,136351656902713),(1080,1288055334098952214),(1081,91277847448039477437923375),(1082,118210990121095),(1083,9187564043225106022514),(1084,11142315338119512449038),(1085,842271545871089778),(1086,8892344039765488967711),(1087,121506639249441),(1089,16375980203),(1091,14831845466),(1092,132506923630800),(1093,69519949954279140380377110),(1094,136901345615986),(1095,132506923581642),(1096,103909955985435),(1098,4300328926383309274431919636971656),(1099,3514721),(1100,968360791773462561),(1101,716158662482206859),(1102,72846451650959024357851345),(1103,3099395317540793450536),(1104,15101305032),(1105,3481903),(1106,120407194820742),(1107,16624574865262902214049809),(1108,136905372598441),(1109,120410080764061),(1111,2547999),(1112,1837521980388278297),(1113,3547439),(1115,12618117938603604238358),(1116,14832853192),(1117,120410952876179),(1118,136904365719666),(1119,986406529451376754),(1120,3416411),(1122,132504909906065),(1123,16712007794),(1124,1747449987975569480),(1127,6368825186185023938097789209231366),(1128,2941271),(1129,26599578080260235488075790),(1130,11585073224685896048666),(1131,8707921675711766282354),(1132,13208413754460270542886),(1133,8633787858466026315806),(1134,118211795402899),(1135,132505111175335),(1136,118207567519858),(1137,1558374128561045530),(1138,3481969),(1139,10604478497),(1140,15838453821),(1141,120410080493651),(1142,3449203),(1143,132502963200105),(1144,833263249520951440),(1145,986406530055766216),(1146,7674750867052342616200),(1147,118208171532426),(1149,1918659564040838266886),(1150,13872496542762679066649),(1151,3416435),(1152,11142315338119445266446),(1153,13208332681418425950255),(1154,129207784136843),(1155,544757696995631995089851752600),(1156,132506923581610),(1157,1017933926604423282),(1159,134156593750236),(1160,120410617757896),(1161,826971452515142071625730637838),(1162,826971452515142071624120131602),(1163,15839494325),(1164,13355929156955450859567),(1165,136905037152370),(1166,129757473316978),(1167,981902930495455347),(1168,409845160357371918),(1169,1085497268072218825),(1170,9150688572223633391731),(1171,990912328102043782),(1172,1121528813870293106),(1173,136349642858551),(1174,124259244089458),(1175,931039717331005828323848421448),(1176,113652751966364216383438932),(1177,123709890977992),(1178,124259646742642),(1179,74961665795205130460020768),(1180,986406525961584774),(1181,120410617782426),(1182,128658296430691),(1183,128108205932745),(1184,945838393240854617),(1185,124259109585010),(1186,116562259968199),(1187,8302025743299048464534),(1188,129757070663794),(1189,1062978720179503218),(1190,1040451375120064627),(1191,129755929460842),(1192,121510196510920),(1193,8117553798412569755763),(1194,1302582),(1195,123709823377563),(1196,981902930294153331),(1197,8670983144970533838963),(1198,8670879544034477555811),(1199,15100747921),(1200,15101173920),(1201,517973337956999210),(1202,9150643530181656510579),(1203,120410952876146),(1204,129207314784410),(1205,1117025213504659571),(1206,990912325082046578),(1207,134155519877308),(1208,16712106153),(1210,986400482003206258),(1211,1035951624186159304),(1212,930967483754975380807849967688),(1213,1657386792259026961),(1214,3357685765020355543046),(1215,127007620407462),(1216,1099007517198532722),(1217,1053963273782313164),(1218,1017937225139748978),(1219,1117025211356913779),(1220,131956496572573),(1221,136905036890226),(1222,62871485144761566481203340),(1223,1121528813870252208),(1224,27506272503542194532073478),(1225,12765561280206010277919),(1226,132502963167313),(1227,1017931727581429874),(1228,7933050323380293140618),(1229,981871590654828571),(1230,124256962101362),(1231,129207784661197),(1232,26296202859679909463449626),(1233,1085497818096238760),(1234,1657386792527921249),(1235,1117022462577901683),(1236,1085494518957400233),(1237,1585333595798052896),(1238,8338874179505261527154),(1240,1049459124130234482),(1241,986406529921523826),(1242,124257364779122),(1243,50032745693198),(1244,32342123342433154566053902),(1245,126458267320520),(1247,136903963148402),(1248,14430126215),(1249,136905573720217),(1250,1058472918307479666),(1251,136905372393641),(1253,1558304301117038618),(1254,1504246260704862239),(1256,1121525515335155826),(1257,1058472919582457970),(1258,13208413754460270772294),(1259,129207784259659),(1260,136904701657257),(1261,74962293205220706565341299),(1262,62128917282904),(1264,136905574195431),(1265,1080943082385825830),(1266,64987437370481044064665735),(1267,1121525511442636914),(1268,1585320401255899168),(1269,12765561280205473407007),(1271,517964540790104090),(1272,9187496482084272898162),(1273,1612416766616289350),(1274,11437373169657520209951),(1275,1058473471284396146),(1276,1062978719844090060),(1277,17044175241230),(1278,1121520566325100658),(1279,120958427046002),(1280,12322934004627232448586),(1281,481917599077490714),(1282,1121528814205984976),(1283,1288047087694594065),(1285,118211795427475),(1286,4243233067197262110767),(1287,8634112154473709068347),(1288,1099010266179010764),(1289,108207494967663784778072111),(1290,1080922740951310406),(1291,3210111812980367835146),(1292,109416679050727388246532170),(1293,195164521971718),(1294,1013430326641533073),(1295,517946396499173398),(1296,186368428949510),(1298,720663361888641039),(1299,136900741759129),(1300,4243233054552609906714),(1301,7748434218219788238904),(1302,1288046537603203079),(1303,4243165518152532975645),(1304,1058466323318284403),(1305,517963990832963606),(1306,990912328974868594),(1307,4243161010154053894150),(1308,303),(1309,56831271429371022594851252093598662687),(1310,10551803340134145040398),(1312,48362825755862776908226697),(1313,1504264404458881038),(1315,1666466567536140370),(1316,1013430323218956363),(1317,200666509836360),(1318,3911169165215450349574),(1319,8855450586256714039440),(1320,1013431426622922866),(1327,1121526064285843656),(1329,14429634643),(1330,16711614581),(1332,132506923532469),(1334,544757697290793403921059741836),(1340,118211594150041),(1341,14832697501),(1342,8892393620046274076817),(1347,1085494518957662409),(1348,1841989291232845834),(1352,1121523315976626377),(1353,118210789040281),(1354,127008023060630),(1356,132506990485680),(1362,1044962121573015718),(1364,851282596570955932),(1367,28110587807869520008265734),(1368,11142090152090762821673),(1369,1058466873409249419),(1371,103915392925853),(1372,3431499767861029175324),(1373,1085496717980950733),(1377,986406530055225478),(1378,7464226349789387355817909219360840),(1379,14429634631),(1380,1630361895557636173),(1382,8892371093253520957623),(1383,111830102944381927290249266),(1385,127008761258150),(1387,127008022642823),(1388,1085496717242679497),(1390,1121528813870252205),(1391,118207768879242),(1393,1085481871217631337),(1396,1666466566462398514),(1397,120960977158219),(1401,121510733349021),(1402,127008022716551),(1403,118210788843655),(1404,8560329705972183711912),(1406,16712106041),(1407,1121528813870399662),(1408,1058466323184050376),(1409,1085496718383489169),(1410,1288055334031802390),(1411,1121528814004502732),(1416,129207381868717),(1417,1121498024121827481),(1419,136904768413877),(1421,111229698818183583327068231),(1429,6752269527285920612497),(1431,1085496718383653076),(1432,12684951709),(1436,16376365229),(1438,10588822942266880737311),(1439,130306826453197),(1441,277331515976455218006417620998),(1442,53199119357155448965939336),(1447,8670987639222433071242),(1450,136905641001160),(1451,986399382491603098),(1454,10551929453568162258958),(1459,86441553801713007995387935),(1462,121510196502728),(1464,1666430276136091730),(1468,136904701190297),(1469,120960977551507),(1470,12618090910408166268950),(1471,5903674262249538740366),(1472,837756402579759239),(1473,16711614645),(1480,284752505349182113926925770781),(1481,116009685147786),(1483,11142315338119512449041),(1484,1842004685268148230),(1485,1824007878944710662),(1486,1639371844329545772),(1487,1044962122311000233),(1488,1630361895557619754),(1489,8670987648019666911370),(1490,8117414157133615882380),(1493,1630362445917298730),(1496,120410617741466),(1501,98416425255046),(1502,986403230916870298),(1507,8523413684433464967302),(1508,6789122481387425939603),(1510,1612398074918617126),(1511,1040449725651321031),(1513,16711909557),(1515,111829918476942290041921591),(1516,1612416766616289318),(1518,129757137436840),(1519,11437499272096421175334),(1520,128107534688406),(1523,120410080518298),(1524,120410080534685),(1531,86871082655759),(1534,12617969311018801094687),(1535,1085496717980688557),(1537,1013430876665806993),(1538,10603585551),(1539,164378196393990),(1541,14630608971),(1543,15436791879),(1545,995415378779332754),(1547,129207784399021),(1548,129207784300717),(1549,1414190210337841178),(1553,716152614832693382),(1554,132506923630768),(1559,62870636635070971071570062),(1563,69521130230669326701690954),(1565,13577348635934797389872),(1566,1085494518957547689),(1568,118207903088787),(1569,1121528814205984944),(1571,1896078671618916402),(1573,132506252443860),(1574,16711852201),(1576,134156593750204),(1579,132505379938449),(1580,990912328639144093),(1582,134155184021661),(1583,13355929156955920621615),(1584,1121523315976298665),(1586,15839232093),(1590,1117024664621293736),(1594,129207381893308),(1595,123709756276893),(1596,129206643695786),(1597,6789217058629136621704),(1600,13208386729564038815782),(1602,119860794843274),(1604,9150666051479267508390),(1605,1013430876665798801),(1606,8707921672960638042284),(1607,121510666264714),(1608,9664602193),(1609,11142887295272188502030),(1611,128103306305670),(1614,13872496542763753201720),(1615,15089576277628300705802),(1618,103367622207080622914215958),(1619,136903225057464),(1621,8523413693229625057414),(1622,11437499272096421175318),(1623,1085497266528452713),(1627,75264524642109965081100456),(1635,131947905646680),(1640,15100780689),(1641,12322888959833321889823),(1643,15100747792),(1646,9187311814154826997899),(1648,131951059410991),(1650,594274089419844137426158207116),(1652,1504258906229702670),(1654,1433654),(1656,1044962122311319761),(1660,1751932692720738310),(1661,1121530463808970936),(1663,127008760971369),(1666,123709286514833),(1667,1751930493697449994),(1668,792729752825872427),(1673,112443752355270242096021554),(1674,14765433011),(1677,132506923532405),(1679,14314948153214964662301),(1682,11437526291494759424041),(1683,123705595469969),(1685,109411956121223638827786285),(1687,8195009592078595304595239553302568),(1689,1823983689688825871),(1691,950361788171845811),(1694,15101288608),(1695,129206173704365),(1697,72845455256526777952116878),(1702,1121523314298642585),(1705,123709823328401),(1708,13208332681419566800943),(1713,16711590041),(1717,1062978719373934731),(1718,16106922065),(1719,9664061455),(1721,1085496718316085393),(1725,14428987415),(1727,136905372786872),(1729,1121498023584923801),(1732,8117346603139205382289),(1733,66498483964537087903039633),(1734,321263112565330333312722423503567937839244),(1739,62870046285209169762017416),(1742,1121530463137374361),(1743,7859141725703172726934),(1744,1499182),(1745,111829881506892948957519927),(1747,1824007880823758854),(1750,8892389113697934983342),(1751,98967926169768),(1753,108203104088588605979025455),(1756,837756396002205711),(1758,118208171548743),(1760,465519862336850895076083253388),(1762,8892389113697733558444),(1767,12322934004627232448526),(1771,1360173952038944806),(1773,134155184078957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7221fc8ed0f49 0xc1c0fc44958282 0xac424ecd7f13c2 0x31422e42b1856a) (w 0x13d622b8222893f 0x65212ac26f04a9 0xd0a026c04d00ae 0x21ac414405783be)) (q (w 0x1c425441df903e 0x6ec02687748a1f 0x146623d8018809b 0x1462291c5a70cb9) (w 0x107a292c3970a2a 0xdac68f4527885e 0x4fc09e87c10cf6 0x7f41018a29059a))) (q (q (w 0x2dc5108462827f 0xe8c2b7805708fe 0x12a41a4803d00fe 0x7f6236881a816f) (w 0x1f5a101c913083d 0x218c2d5446389f2 0x15362858c4a88ff 0x11ac4fe4571872a)) (q (w 0x24246d785f28b07 0x16962b289a9138a 0x9ea2d3c0190fad 0x26b418083631746) (w 0x215c11881270c4a 0x8542b28007000a 0x227442e41278ed6 0xe544a189850c3a)))) (q (q (q (w 0x11da180c8570aca 0x94093830115ae 0x49e3b58215000e 0x10141cc8019127d) (w 0x1dac1c2829f132e 0x49c2b28bc710ae 0x26b418084768be7 0x274c20283ef0012)) (q (w 0x2f1c3b58385053e 0xa7e2f981270aca 0x1dac2b283290c49 0x159419489428603) (w 0x11da2f9c29f0ed6 0x1dac18085f3065e 0x2d3a180c009053e 0x16c41c9838307de))) (q (q (w 0x84c42b82310aca 0x84e180876b053e 0x18941cc8b6d0ea1 0x15942d087b70652) (w 0x22742d242318462 0x1dac2b282310426 0x2a109c29f10ae 0xc04109894305c2)) (q (w 0x49e2b28127053e 0x1eac109c6610aa1 0x15fc1cc83c7075a 0x8c60938565080a) (w 0x34541af89890701 0x24242ee86370cd6 0x15fc1188943126a 0x18dc09442318aca))))) (q (q (q (q (w 0xf1c225839919a2 0x1eaa094c5511a2a 0x4a449a86610032 0x1754118856506c6) (w 0x84a094c1270bb6 0x4a43108943128a 0x49e09385650bb6 0x49c04c88d70aa1)) (q (w 0x168422e40998aca 0x1e40a481aa824f 0x84e06f8c9e8253 0x48c25481451511) (w 0x43c45881290426 0x21a43f5881f0f8e 0x189c57e42138a92 0x1892118c22309c2))) (q (q (w 0x24f423a429f85be 0x113414f42df8b66 0x1d3c0a5854b11c6 0x16cc2b384d50fd6) (w 0xe2c1ee824b05be 0x1c8c47487de853f 0xb8626a87db042e 0x265c180cc570c0d)) (q (w 0x1f542118cae8653 0xca6194881b0a6a 0x233c40d836907a1 0x20942f682a90a6a) (w 0x159c26a834f0652 0x2046b788050b66 0x1e542a486910d8e 0xbb413985cb0f4a)))) (q (q (q (w 0x200410287e30546 0x92c16f8821053e 0xf74170429f87ba 0xb842e582ec85c3) (w 0x134440d42e18496 0x26642ce858485db 0x27041d88ad71726 0xcbe28685528653)) (q (w 0x5be2798b7b02dd 0x3421afc4710015 0x134c1e940d188d2 0x1ed40e187ea86c7) (w 0x2a541cc41c38f8e 0x12cc56b835e87a3 0xf442ed894b07d2 0x19ea1afc565125a))) (q (q (w 0x2dfa040c08100f6 0xbe427a43d183ae 0x20cc534440585e2 0x134631c898088ef) (w 0x13d616086270c41 0x129c01e86930ded 0x12ec4be89b7050a 0x63229ac457098a)) (q (w 0x341c464418d8986 0xf4c34784290252 0x11522a5c3430dea 0x14fe29f88c90776) (w 0x48a177c47705dd 0x2a9218cc319115e 0xec43b5447797c2 0x2732012cad7004a)))))) (q (q (q (q (q (w 0x8e409643c38786 0x169606781e30dc2 0x1bd22d8c4490ff5 0x12a22a7c54f082e) (w 0x28e443c45ed81e6 0x17f63fd88470be7 0x1e0a302c0fd0965 0x1c3c10144d789ae)) (q (w 0x4241af460b8686 0xdc1e785588c2b 0x16c201bc6e10b4a 0x11c406645a58712) (w 0x151c16e84e08b63 0x18760cf87ca85bb 0x241a28cc5191825 0x67c43f462183ee))) (q (q (w 0x202c38887da8c6f 0x6fa330c7eb0ca3 0x2002331c1c710fa 0x13c2334c80b10c2) (w 0x2b1c20f467188da 0x19d648281b8883f 0x2d5a23fc47f1901 0x4cc224468d82ba)) (q (w 0x1744349852c8d3f 0x12a22e8c0ed0942 0x2c143fd454f8a9e 0x1b0e2858a688d4b) (w 0xd661ab804306b1 0x26b237cc2b71049 0x10b405e470b8aca 0x1c8e16489628e23)))) (q (q (q (w 0x130e1d184c311a5 0x68c5be854113dd 0x47c1a141a3834a 0x35aa39cc3a3023f) (w 0x42445d474784be 0xce407183188ea3 0x133c37b4753859a 0xb6c1fa804108a6)) (q (w 0x6ac4f585290352 0x13fc347872b112e 0xdf453d863e8353 0x10741fb877685b7) (w 0xfd61a1870f084a 0x1a121d0c2bb0741 0x52c40540df81be 0x19ec4644425903a))) (q (q (w 0x106c20e80110776 0x106e094814509b6 0x341c2a584cb0d45 0x13fe1a1868f0252) (w 0xc1231fc0e30b2d 0xe623b2c105005e 0x46418e476b81aa 0x188a08cc2cd17be)) (q (w 0x155a183c30705f6 0x159457c45578032 0x147c4ac8a508ee3 0x4546dc89fa8f57) (w 0x36c0b184b2822b 0xc6082803081b7 0x17ce41e85f31021 0x149a3dcc29d0ee5))))) (q (q (q (q (w 0xe6c40f87b51ade 0x1fec1a1870f096a 0x1f260868527871a 0x21d43e18af512ed) (w 0xd0c39588e28f97 0x225405085bb1a7e 0x58c0c481550732 0x1ecc09780db089a)) (q (w 0x6e4099800714f2 0x1f2c3e4802f10ea 0x6ec0868023071a 0x29c20680a08313) (w 0x202c5148822881b 0x4cc1c3838b1002 0x8c1c687fb0372 0x4722ddc1bb021a))) (q (q (w 0x55425a8c85075e 0x1f6a08ec10d000a 0x4743d9c7b50392 0x6e40c486970f8e) (w 0x15a400285bb169e 0x8c1c3838d15ea 0xfba08ec1bb021a 0x55425a8c850842)) (q (w 0x2d3c08e877b10b2 0x6e41c683870b76 0x140dd85690046 0x47657a8189021a) (w 0x12dc22684a71039 0x32141f78069131a 0x1cac099800507aa 0x62442c81550686)))) (q (q (q (w 0x43404481b90ef6 0x1f7c41144218376 0x98c53685c706d2 0x102c2068621057e) (w 0x6ec223839700d2 0x98e40588590ff6 0x98a2ddc4671381 0xe6403480a318ae)) (q (w 0x2bdc00e83af0b76 0x21640aa80190842 0xe1c0dc877b0266 0x140dd8089071a) (w 0x98e08e8189021a 0x1a5c08e832b0aa9 0xcae13181bb0312 0x98c34b811d0aad))) (q (q (w 0x259c0dd832b0312 0x7e208ec10d023a 0xebc47a4189867a 0x1a4033839903f2) (w 0xcae0dd89e484c7 0x6ec1958559038d 0x1564087432b823a 0x4740dd832b075f)) (q (w 0x4740dd83ae8657 0x147c0c78030875f 0x35413140318aa6 0xbc3b2812f0256) (w 0xebc0828031038e 0xc608e81bb0656 0x6ec01885590ee9 0x33440e14031823a))))))) (q (q (q (q (q (q (w 0x70e0de810f031f 0x6ec0e38813037d 0x98e01883cf023a 0xbc0878cd10379) (w 0x6f2131c11d04c6 0xcae08e818f831e 0x143428f85190d59 0x4ac00380d50aaa)) (q (w 0x98c0dd832b020a 0x6ec195810501b6 0x19b206dc263000e 0x8cc0fc827d0816) (w 0xe642068765025e 0x4ac06a802310ea 0x1dd40878263020a 0x36c0dd81c70062))) (q (q (w 0x27041cc8525023a 0x4ac06a800710ea 0x43c13181bb020a 0x8e08e80db0eea) (w 0xc6237815909dd 0x1dd42378159050d 0x2c0ae8be681b7 0x4163ba802301b6)) (q (w 0x20c16680270929 0x37408387991002 0x8cc3fd812f0496 0x28421182a3055e) (w 0xe640fc80350146 0x3546c488230ad6 0x14c1f3867101a6 0x184026815d07d6)))) (q (q (q (w 0x6ec06d800b0a2e 0x71c3ba810f0046 0x9e08283d51016 0x13628681bb0aa9) (w 0x9e01384e5004e 0x36e01188a51085 0x2ef2082c0231149 0x14c25a8559078e)) (q (w 0x1ed208ec1010372 0x4743e381c91a0a 0x1d4401187db0016 0x11940828c770376) (w 0x2a06dc1bb01b6 0x9c3a881058046 0x6e40298be8823b 0x24aa0acc1bb0202))) (q (q (w 0x287c111833314ca 0x111c05141c9859a 0x113464b85a11276 0xccc0e4865d1afe) (w 0x8144108a1f1256 0x2142a486df0232 0x1a5c44d80dd00c2 0x6ec1c687fb0f8e)) (q (w 0x145437285668393 0x19c406187a10a22 0x202c1c588010392 0x36c011811d02b2) (w 0x308c0dc411d804e 0x47442c80c70202 0x36c0dd87510046 0x8c01388a5004e))))) (q (q (q (q (w 0x1f6c5318528804f 0x207c40e83430e56 0x2164080880b004e 0x99413b866481b7) (w 0x214030810100b6 0x2a02dc1531136 0x47601188f711ba 0x192425785e51319)) (q (w 0x1ca419988211afe 0x4641668cad040a 0x188a08cc8010376 0x119c38e819b092e) (w 0x152436f81190032 0x37408087c71016 0x226c04280610ff6 0x474004838d02a6))) (q (q (w 0x46606d838b004e 0x28c05282350071 0x3660a980d88073 0x23dc06c811b0031) (w 0x208a08ec1bb0202 0x11343ce86170dd6 0xb343d288ed0966 0x13e46478019081e)) (q (w 0xf5408f4159903a 0x2854411411f80de 0x47c20985db0bbe 0x65405f84b70736) (w 0xe400581b702b2 0x8c0dd881d1016 0x47444d838b1002 0x1a41c980270232)))) (q (q (q (w 0x5441e4403981b6 0x226c01181bb0016 0x1f04411411f80d2 0x1e7440a4159859a) (w 0x11343c98159101e 0x1f141b482e7019a 0x103c0058151019e 0x47c27c8c8f0032)) (q (w 0x8c01c838d0ff6 0x47444d838b1002 0x36c03480270232 0x1e4c0ac87fa8073) (w 0x6ec5d2838d06d2 0xe2c40080230016 0x226c08240cd9136 0x102c40580cd0cde))) (q (q (w 0x1a401c84090802 0x36c0138119023a 0x1e942ad8c468073 0x65c1b48159169e) (w 0x113423880bf059a 0x5441c684b30ff6 0xfbc1c588010376 0x12ca066c89b004e)) (q (w 0x2a082c02708f6 0x202c44d8023019a 0x36c0138119023a 0x290437040398072) (w 0x6408d810502a2 0x9c0dd811d0072 0xe640f811901b6 0xe434b81010a4d)))))) (q (q (q (q (q (w 0xe40dd89608073 0x36e3d58554819b 0x40453c86cf12a1 0x4143d987c6820b) (w 0x15640dd855501b6 0xe401381bb019a 0x239c01cc0390116 0x4160dd851a819b)) (q (w 0x6ec06d40cd819a 0xe406681bf004e 0x1b840648a40819b 0x47622a88228233) (w 0x31ea08fc467095d 0x27e157809f19ba 0xf7410d857f1045 0x4cc02a84a70542))) (q (q (w 0x48422381950816 0x27c0508033006a 0x18408781bb010e 0x65202ac1c70eea) (w 0x2741cc84091882 0x3f40dd86e10b82 0x71c3ba810f019e 0x472043c039019a)) (q (w 0x88418e409d9296 0x115417a86df0d7e 0x16a450f826d0a92 0x200433482cd022a) (w 0x11ec25980dd020e 0xe43f58027084a 0xe64200840b013a 0x108c1cd83c7076a)))) (q (q (q (w 0x9c40e880b021e 0x334043800b0076 0x275a01dc0230072 0x129c3fd856504be) (w 0x27ec3958c0511c6 0x9c212881d0686 0x8c043800b0fd6 0x113425a80dd0072)) (q (w 0x13aa04ec03b095e 0x1542e488290ab6 0x1fec12f83d50832 0x1e5460288e3094e) (w 0xd0c3d289fb0e56 0x12bc06e844d013a 0x109440e8019096a 0x71c62b87eb004e))) (q (q (w 0x2a4c01180870016 0xe4066810f0076 0xee013803b123e 0x2cc401982bb0cbd) (w 0x6ec0248195009e 0x2c0308027021e 0xe40e387750046 0x3545058039003e)) (q (w 0x111c01c8775021e 0x33401d8395072e 0x15609985a88077 0x139a043c0390385) (w 0x18a444f409d8076 0xb3410086130c56 0xe6c1cf8a931002 0x15742e685cf13aa))))) (q (q (q (q (w 0x12c204fc7a50f2a 0x2c56f83b50232 0x170c4fc83e90726 0x71c3ba80230376) (w 0xf7404f85b8819b 0x269440f409f8aba 0x27c41180cd0b96 0x20a440e85690b16)) (q (w 0x23fc3b0829d0ee6 0x27440588210afa 0x20940138039010e 0xc2c1ca85ae813f) (w 0x15741ee85b90b96 0x7c4b588451046 0x15f43b0881d0ad2 0x9c04e809f1042))) (q (q (w 0x238204fc03b0072 0x36240fc40cd81fa 0x28c1828233009e 0xed41e5812f0152) (w 0x6401d81bb096a 0x3340058061004e 0x27c4738023010e 0x1fea08ac039038e)) (q (w 0xa8c157806f0fde 0x34c09080a90146 0xcc598411980c2 0x6540ce804f0146) (w 0x41c4008119023b 0x20840058061022a 0xec01181bb038e 0x9c00c803911ce)))) (q (q (q (w 0x154c043809f019a 0x9c0dd809f0032 0x287c40040878076 0x197406e81070666) (w 0x247c37081cd105a 0x640898725006a 0x43c0e387750046 0x197204fc1bb0ab2)) (q (w 0x287c19986490f9a 0x20b406e81071002 0x170418f40cd8046 0x3f40678a0b0966) (w 0x43c0e38775019a 0xe640648d8a819b 0x3f40678a0b0966 0x1564066880a8227))) (q (q (w 0xe401d80870376 0x9c04f87d7004e 0x21c01c803b1016 0x9e43ce894e810f) (w 0x3240c9830303f2 0x12cc0968033089a 0x33c07e81bb0dc2 0x103c2018027103a)) (q (w 0x13e4505839900d2 0x3f40dd85c10226 0xdc0e3409f819e 0xe401181bb013e) (w 0xe407e889901fa 0x644a68a7a806f 0x21c04e80270eea 0xabc3fd409f8072)))))))) (q (q (q (q (q (q (q (w 0x13c0698267014a 0x19a41b482d5033a 0xec0dd87eb084a 0x1840bd80271016) (w 0x1dd401180370016 0xe404e809f038e 0x2cc402440c99002 0x2cac259847b01aa)) (q (w 0x1dd401381bb020e 0xe401b809d038e 0x32441240cd813e 0x13c24540c9819a) (w 0x44e15c8d430c0e 0x124099836910c1 0xe840fc4049832a 0x324089804901a6))) (q (q (w 0x184405803b0376 0x1dd401180370016 0x27c01c809d038e 0x3344008087004e) (w 0xec0dd811c8093 0xdc0058061004e 0x2740e387750046 0x26e2064c09f0072)) (q (w 0x208c2fe85f3085a 0x2cc43fd89d30576 0xabc037805300a2 0x48405480a30546) (w 0x2074405803b0376 0x2c0308087004e 0x1240e38023006e 0x2743ba80c901a6)))) (q (q (q (w 0x8cc09740498072 0x12459880330152 0x2c030803b0376 0x1dd40e38023006e) (w 0x3632024c039013a 0xd40fc83990502 0x13c05180a50066 0x34c06a804905aa)) (q (w 0x2c030809f0192 0x6ec04e8775038e 0xec01c80270046 0x2740874027806e) (w 0x365a013c039004e 0x2c01a89b300a6 0x19c445f860515e6 0x8c0dd815f08da))) (q (q (w 0x9c0e38775021e 0x18400c8198806b 0xde01381bb02b6 0x21ec0ab80cf0b61) (w 0x43c01380230016 0xdec01b40398eea 0xe43ba81c7006a 0xdcc0c94035804e)) (q (w 0xba41b3403781a6 0x56c12c80398706 0x19c1bb82b30016 0x9c01181bb03ee) (w 0xd40e38775021e 0x9c01b80388077 0x41c59540398376 0xd41bd80388093))))) (q (q (q (q (w 0x43c3ba815b0012 0x22ac4a64039804e 0x20043f182051042 0x43c01381bb0092) (w 0xd601a81c70eea 0xe64204836105a9 0x8cc09880d5006a 0x12c3fd80a30546)) (q (w 0x90412e805900a2 0xdc0fc80330072 0x43c01381bb02b6 0xd601d81c70eea) (w 0xdc0fc80330255 0x2c0ab80fd019e 0x9c01181bb006a 0xec0e38775021e))) (q (q (w 0x7e416c80d0806b 0x33c2e080330732 0x2c370815701fa 0xec01a806100d2) (w 0x6ec0878775038e 0x63a011c0270046 0x8a019c023022e 0x139c0114035820a)) (q (w 0x3741c286a4806f 0xd0c09d868f1132 0xdc2208933103a 0xd43f587db004e) (w 0xcc3e38d530046 0x31dc06d40338046 0x8c01981bf0ab2 0x8e01383870376)))) (q (q (q (w 0x2572013c0810d01 0xe6c253857b07aa 0x4344e084b5089a 0x1e943ca83430e56) (w 0x2074102829f1046 0xe1c1c5856d1002 0x554099838d0ff6 0x2240eb810d0372)) (q (w 0x2b5c41040338016 0x202c0058033021a 0x323c6c54033870e 0x103c0ca403587de) (w 0x18245f0839900d2 0x208a01bcc570602 0xd45a7881d053e 0x12cc2b480bf1016))) (q (q (w 0x75c3a887fb11c2 0x107a01ac10902a2 0xd0c387881f1ada 0x4241e8806f0073) (w 0x11dc53d81948077 0xec01b829b0136 0x75c1c58469017e 0xd408483d102a2)) (q (w 0xd61c3838d0066 0xcc01a81090965 0x197411c845c8067 0x180422e4035992e) (w 0xd405080a30576 0x13e450f8936806b 0x40443780dd0046 0x2554019889b0716)))))) (q (q (q (q (q (w 0x124406c4037870e 0x146201dc1d70e3a 0xec246803708da 0xcc44d81010012) (w 0xfb45798670806f 0x241c5870b00b6 0x226c08081cb02a6 0x1260eb808500c2)) (q (w 0x8c27c81b31001 0x226c080886f01ba 0x12e1c3838b0066 0x125c48783ed00b5) (w 0x124025871d09e2 0x108c2218c571376 0xe1c0eb80370396 0x1840a98085071a))) (q (q (w 0xd4019889b0202 0x214002838b03ae 0xcc44d810100c2 0xafc13e8dc0800b) (w 0x146201ac0a519ca 0x2401d85e50a2e 0x29ec2f280d8806f 0xd401b84af078e)) (q (w 0x4040048153010a 0x1403081d71136 0x1e92002c38d0066 0x94a019c6730d16) (w 0x1a1434086c11a4a 0x235401f836d1a0e 0x3bc07485a910c2 0xb342978a3d0272)))) (q (q (q (w 0x141c4f484fe806b 0xc7201bc29d0e6e 0x1fc5cc403b8582 0x1bd44ca88668093) (w 0x18b417984e08097 0x1cea027c6ff0f16 0x2ac2008c00f0022 0x168445c4051844a)) (q (w 0x27ca029c7d7118e 0x8343fd40598ab6 0x10944f7881c80b7 0xc74160860e80c3) (w 0x1faa033c2051ab2 0xbba042c81f015a 0x24a42f140878aca 0x26e35e82088113))) (q (q (w 0x2761668457101d 0x19fc03c814713f5 0xc7419b82090d76 0x152436f82cd195a) (w 0x28638d8406813f 0x28ea051c0f30249 0x1de421683a30d26 0x1ed41b7827e8153)) (q (w 0x7ec1a1870f104a 0x22cc3fd8ce10526 0x3cc02e40ad8a92 0x33626088648193) (w 0x34631c837d18a1 0x2002069c2b70601 0x2cf45ae40d581e6 0x36e50d856281b3))))) (q (q (q (q (w 0x6ba07ec0f30b2d 0x1f4c082c777082a 0x1a3c0d5881f103a 0x1dd42be83431182) (w 0xaf2083c61d033e 0x314453e892503ea 0x4262ea8987012e 0x206a086c0d717b9)) (q (w 0x13e453d89ef129a 0x4362ea87f9021a 0x1ffc089c9ab09fd 0xd0c44b89e91032) (w 0x152c683853e822b 0x1a3c09488091092 0x13fc40041198686 0x27a408281191356))) (q (q (w 0xd0c34781ab112e 0x1094086881f0692 0x41c1c4857d1182 0x434411411d903a) (w 0x202c22b814b0ece 0x474011881b103a 0x4362be88c1020e 0x4763fd84250891)) (q (w 0x346c39e4121821a 0x208c343874b0abe 0x1d9c1ef80f109f2 0x115c075869b1326) (w 0x484011881b1016 0x1a3c2be88c10ada 0x4343fd83430e3e 0x454408410d903a)))) (q (q (q (w 0xf74306867a822b 0x1a3c09488070d46 0x26ac01b81218686 0x27a4082811909f6) (w 0x6ac03f8349112e 0x45440f83430d1e 0x23041c484250692 0x47408680870afa)) (q (w 0x1fec50c8b9e820b 0x200c1ee859f0576 0x27fc06b882303f2 0x8c40d801f010e) (w 0x67c2be87610cc6 0x41c082880b0296 0x1e12082c81d021a 0xe24400853312be))) (q (q (w 0x67c28384490ff6 0x41e405814b020a 0x4360dd84450cc5 0x2074082819f020e) (w 0x1f1c25187da820b 0x3cc1af881a820f 0xb6c320411581ba 0x1a0208cca7b0cd6)) (q (w 0x133c2a5411d9a0e 0x21a45824037806e 0x257c40f41258a92 0x200442580370f8e) (w 0x141c2d2853310d2 0x109440e819f0a92 0x13ec101412b9016 0x8c40d842d0346))))))) (q (q (q (q (q (q (w 0x10c41a68202825b 0x1aac3a481d30abe 0x1a6c07880030d0a 0x4b422b83df0106) (w 0x1cac2a4886901d6 0x1c3c38f80231036 0x28b404f412d8686 0x4b46d0880101e6)) (q (w 0x1c7c39580eb02d6 0x15241a1806110d2 0x10942b682ed0b66 0x8c40d84571016) (w 0x4ac473817b103a 0x4144148825033e 0xde01b85068257 0x1912096c4250b49))) (q (q (w 0x1a1c47189cb0e2a 0x45407480f31046 0x141c395807f00f2 0x4b440083430cfa) (w 0x202c212881d0256 0x1c642908c02822b 0x2b4c3b5823a825b 0x1042098c56513ee)) (q (w 0x182c0d28079142e 0x13041a0832309f6 0x3ac14e8737085a 0x21a41a1871f0e56) (w 0x546011881b0a92 0x7a4039812d0f69 0x26441188e307ba 0xd0c3958151103e)))) (q (q (q (w 0x4ac0cf88e70376 0x4144128425103a 0x454011881b1052 0x42c2478bb0820b) (w 0x1b2404b88170732 0x45660382528217 0xd0c434870f0955 0x24144d8412b8a92)) (q (w 0x150c1968bbb13ee 0x5462b2835f004a 0x1124328813317cd 0x2a620a9c19f180a) (w 0x175445c85c7052e 0x11942ea830a82af 0x55e082815709da 0x206c26080f30a9d))) (q (q (w 0x3684400815702b3 0x20a408281530ff6 0x114439e4153903e 0x1c042af83ab0c52) (w 0x545cc874b0e06 0x1cdc38789ab0bf6 0x165c1fa829d0686 0x55e0cf8c050892)) (q (w 0x56456f83291271 0x55c6d08801010a 0x54c1ea83e507d6 0x16cc082856d033e) (w 0xb9440f88291016 0xe6c1e14085820a 0x2b0a0a9cda11526 0x2acc56f84b315ae))))) (q (q (q (q (w 0x54c40080350fb6 0x1b6440d86910f8e 0x152426984f90d1e 0x1ec41a187a503be) (w 0x202c2d981050cf2 0x209440f8d6d1052 0x7ec6eb4035810a 0x55e0ef881a82a7)) (q (w 0x207c6b6810502a2 0x55a0adc035010a 0xd42b2815b0186 0x207c08280851ada) (w 0xfac5c9897e806b 0x13cc278894712ca 0x2e02042c5510dce 0x25d42258cab19a2))) (q (q (w 0x154467883cd18da 0x5442b2850b133e 0x11ac274870a82af 0x33c20adc5651216) (w 0x267c1cc8551079a 0x1f1a0b5c5650a16 0x1c0c1d580e50bde 0x108c1dc80151732)) (q (w 0x13cc1ea841d0bf6 0xd0c099850d0e1e 0x30142cb84490ca2 0xd4082856d033e) (w 0x335c3e340159016 0x4cc3a9853b0327 0xd42858829010a 0x6564058801020a)))) (q (q (q (w 0x12a40a1807f013d 0x65440d80f30692 0x15b400a8da11002 0x41a00ac8291016) (w 0x165c2d280e50272 0x54440d8da11016 0x67c082803502ae 0x56c0b54107802a)) (q (w 0x159408380c302a3 0x560828035002a 0x15c25284bb142d 0x51c0a184f1089a) (w 0x1c7c3478b050266 0x109c3aa40358686 0x1a3c58280350266 0x58a01ac3430e1e))) (q (q (w 0x267c0984107805e 0x7e2098c565042a 0x71c53480d71ae6 0x540cf88e70a2e) (w 0x41c0054157820a 0xf544a98b7b09da 0x301401a841d01ba 0x67c0e3810f0376)) (q (w 0x8c40d83430e1e 0xe9422d809e806b 0x2004079873517fa 0xd0c38f80351b42) (w 0x2acc0ab88251ada 0x202c082856d0a2e 0x206c40f84c111ce 0x540cf88290046)))))) (q (q (q (q (q (w 0x113434a8bfc806b 0x55c09888010e16 0x145c559896d0016 0x43c47381bb020a) (w 0x206c40f84c1033e 0xd441480150046 0x67c02688e6806b 0x5601a8105002a)) (q (w 0x82a01ac2db03f1 0x87c009804d8d7a 0x1b2447989828027 0x4aa083c56b150e) (w 0x2c6c349412b885e 0x4c480413187fe 0x165c0a3814310f2 0xc3c6d085a5180a))) (q (q (w 0x1524459856d033e 0x206c54388b88027 0x2ff20abc4f90dc6 0x260c40d844d0982) (w 0x4140ab86c9020e 0x20041a1871f0ad6 0x208c14e87370026 0x55e00a880b1052)) (q (w 0x28f426f80791a0d 0x4c40adcab90d46 0x209433c87790996 0x26ac009880102ae) (w 0x202c2b5810509aa 0x1cdc40f88231052 0x1c3c347829d0ee6 0x6220abc0150686)))) (q (q (q (w 0x84081801d168a 0xa8c0fd85870642 0x26a460288791202 0x208c405856b1b42) (w 0xa1a00ec5491166 0xe9404f8a290266 0x2ff439a844d08b6 0xd0c38f819f01e6)) (q (w 0x1ae204fc0231036 0xe9407b820b141a 0xa9c1ec83e1073a 0x290c48083c30552) (w 0x30144128d6d10f2 0x27c4008da1003a 0x43c3ba81c70982 0x55c0dd80231036))) (q (q (w 0xd0c2a4870f1166 0x202c4148823103e 0x54082856d033e 0x20c4298218803b) (w 0xe2456687fb1172 0x140437b409f88da 0x4d409b80f10852 0x165c43583d307ea)) (q (w 0x260a09ac0830b4a 0x7404f41379172 0x1224497409f820a 0x1e4467c8ab90eb2) (w 0x112421483d301e2 0x4d42a7829d07ea 0x27c40d81df0982 0x41426a856d0bce))))) (q (q (q (q (w 0x301440f88291016 0x2f204fcda1033e 0x27c6b681df03fa 0x301440f8105003a) (w 0x13204fcda1033e 0x10440a38143074a 0xbc4000404d960a 0x6843ef8a0304e2)) (q (w 0xa4414a821f009a 0x1524347871f1166 0x8c40d84c10686 0x15b40cf8c05013e) (w 0xc3c40f8829003a 0x208c4058da10496 0x231409b4001802a 0x1361c782b7039e))) (q (q (w 0x12625480490691 0x12407780e90d0d 0x132c564815a8093 0x13441286790ef2) (w 0x11b4095855b0f6a 0x208c40584d50186 0x1d841a1868f1002 0x1cdc4d5819f0afa)) (q (w 0x27e4008159053a 0x2ff4226804d038d 0x13041a1871f1002 0x404f80231036) (w 0x41400a801d033e 0x2ae2026c829103e 0x13e4240898307e6 0xe74026882513ba)))) (q (q (q (w 0x13045fe8735089a 0x27c011881b0382 0x7426a83430e3e 0x207c00a8829020a) (w 0x208a000c0011002 0x4e00a880b0026 0x4140cf8c7711cd 0x4c00ec1bb0002)) (q (w 0x27d45678bfc8027 0x41c4c1881b089a 0x1e14394404d8d92 0x142c166804c813f) (w 0x20a44058001020a 0x1b641a1871f1002 0x4c00a87a511da 0x142c2c78c4a809b))) (q (q (w 0x1f1c0f387b4820f 0x4d609c87a7140e 0x4082804d020d 0x27c400404d802a) (w 0x41e09a8184813f 0x414166809f1a7a 0x1a3c400880b0002 0x64a04fc0130686)) (q (w 0x4de09c87a704ae 0x206a096c1e50259 0x14ec5ae81330ce2 0x1f6c09687b500e6) (w 0x2004405850b026e 0x3cc4b3881a80e7 0x27c039412d81ba 0x4141a1868f009a))))))))) (q (q (q (q (q (q (q (q (w 0x740098001002a 0x6ec21c88e68003 0x16e403f8b428027 0x7633e8ba10c1a) (w 0x7200dc6270035 0x762dc89eb07fe 0xd52026cd090ff5 0x133c5624073889a)) (q (w 0x2b1204fc7730996 0x19e43bc89ab0996 0x15c46474105885a 0x97c2ea82ff0cda) (w 0x55e3c28cac826f 0x56641885cd0be1 0x19b437c84f9109d 0x58e2ea85e7012e))) (q (q (w 0x42c3ed82b5156d 0x20fc09984250272 0x1764120816306d2 0x202c2b489db1212) (w 0x317c6d041638002 0x5ac13a876e82d7 0x1f1c43783631592 0x15f43b088291016)) (q (w 0x20843d287950452 0xcea0b5c2f50002 0xd4c1368349023a 0x8a42dc8963008e) (w 0x47617a87a50f2a 0x1dbc41883ff0f61 0x5ac08b811d04ea 0x1d84414880b05ea)))) (q (q (q (w 0x1e943ca82290afa 0x10920b5c0011042 0x61616f813315d6 0xf4c3238389141d) (w 0x13cc21241899016 0xe2433441938266 0x6240cac4f90326 0x317c2dc87fb07aa)) (q (w 0x24f42be87611016 0x81c5cc41999046 0x1fec380847f0fbe 0x20c41df84cb0c96) (w 0x202c3bb83d30312 0x24f42be87611042 0x61460d41899046 0x2d20c2c80b04de))) (q (q (w 0x6143b7862b058e 0x6640c484f91592 0x24f4411822902d6 0x2084414880b02c6) (w 0x1a443d287950bce 0x42be87610a92 0x62615a81f882d7 0x4cc21286c30216)) (q (w 0x90409b8369107e 0x276c48485d9111e 0x42e40580010ad2 0xd240f880e101bd) (w 0x474023835304da 0x1e5411485b912c6 0x19b206fc2f50f4a 0xfe44f5811d910e))))) (q (q (q (q (w 0x172c13a876f07fe 0x1cac1b482f501be 0x8a42be87610686 0x64a06fc7a50f2a) (w 0xd6a09bc4250a16 0xd243d180b1058e 0x4dc03988428333 0x66409bc133084a)) (q (w 0x24f4411822901be 0x202c0b5881f0216 0x23b43ca85e71042 0x42be87610f4a) (w 0x58c085881e81bf 0x16444a086528217 0x1134059868503e2 0x185c06e800d0c56))) (q (q (w 0xd441a481ab016a 0x258c023835304da 0x1e44410880b0b72 0x23b41a1868f053a) (w 0x24f42be87610f4a 0x132c52541639046 0xf4c41883bf173a 0x9d4632816b8eee)) (q (w 0x179c1b481630b96 0x208c49e857d0ec2 0x20046838cac82c7 0xefc26586a30712) (w 0x1b643bb83d31062 0x202c62f87fb0f4a 0x15f43b085b9008e 0xf540ca882112c6)))) (q (q (q (w 0x202c62f85b90ff6 0x208c49e857d0ec2 0x4e428b87da808f 0x202c60d8185084a) (w 0x140c23e830a830b 0x13e4405814b0272 0x341688b428297 0xd2441f87a30356)) (q (w 0x174c3b686fd0296 0x172c0c2816b1592 0x20a44058163008e 0x1a441a1868f0bce) (w 0x37c2be87610a92 0x42c4118001127a 0x189c4b787fc808f 0x20844b18351016a))) (q (q (w 0x37e1b48823127a 0x135400e85b71081 0xda406f85cb023a 0xd0c39585e71016) (w 0x449e857d0ec2 0x11c40f810b1046 0x23b409b880a803b 0x37e2be87610f4a)) (q (w 0x37c33487df1b41 0x208c023881f003a 0x4405810b127a 0x2094082881e803b) (w 0x1dcc39b88211052 0x16cc000801d053a 0x1ed40f28650808f 0x209421884170ab2)))))) (q (q (q (q (q (w 0x37e2118047003a 0x257c1c487851001 0xa2c04a87fb0f6a 0xd0c34783490356) (w 0x1f6c50e8c908217 0x236408584250272 0x30ec2f8842301be 0x20a4412858b1016)) (q (w 0x1e5414e87731042 0x11c000801d0f4a 0x199c247830a81bf 0x4cc21288430a16) (w 0x27ac1db8a368217 0x19b427c88a10322 0x14f41a1872b023a 0x9042e241378b96))) (q (q (w 0x3409b8369107e 0x172c08583490356 0x202c2b4804701be 0x11e00083430d1e) (w 0x145c3f680730325 0x4cc21281390fb6 0x1d843d288ed1016 0x13fc26340738afa)) (q (w 0x1cdc0cf8c051356 0x1d844118159053a 0x24f414e87730afa 0x200206fc8210b16) (w 0x1fec1c484cb02b6 0x301433c87791356 0x1cdc06f880b033e 0x1dcc2be876102b2)))) (q (q (q (w 0x2084412858b053a 0x208c03981ab0692 0x37e1a1868f127a 0x317c4b182a30099) (w 0x1e14090404d9876 0x1fec4af84810712 0x14cc471839f1396 0x1d840ac872b180a)) (q (w 0xa743b9819f0afa 0x20842c58577002e 0x1a3c0d587a50f2a 0x208c03983490686) (w 0x193a00bc81d127a 0xda431381990452 0x1354285811d0cce 0x207c02685cb002e))) (q (q (w 0x1cc0d5806f01be 0x208c275857703f6 0x1e543b08047127a 0x162c3b987910d1e) (w 0xa741a187a50afa 0x20a4405801d104a 0x1ed200bc0011042 0x1de200eca070f2e)) (q (w 0x3412023c42d0836 0x69c05b404d83ca 0xf5440d80df8e72 0x1cc40d387168217) (w 0x25d208ec4c1085a 0x36b2090c969102e 0x1754487866d0c32 0x34e06987fa826f))))) (q (q (q (q (w 0x3744b380d51035 0x1de427c85d681ab 0x112401b84c68297 0x202c414881d084a) (w 0x14cc60280d2806f 0xdc40f891d0cfa 0x202c00b819f0baa 0x41441440d3903a)) (q (w 0x1cdc41285b31042 0x4069829d0ee6 0x6460140d3903e 0x1e1440d8107106a) (w 0x1fec1c4880101e6 0x19f40cf8533180a 0x202c40e850701ba 0x5c06983430d1e))) (q (q (w 0x3946a987c681a7 0x13e4343871508c2 0x272c03c80b30902 0x10940cf853311c6) (w 0x141c33e800d1046 0xd0c395880b103a 0x5c0698037103e 0x4dc06b8188806f)) (q (w 0x34409087ed0a2e 0x202c09981390fb6 0x1fec1c480d481a3 0x344069c3490892) (w 0x472068c037002e 0x52a06ac81b181e 0x1ec206ac0d50f02 0x27e14e8679013e)))) (q (q (q (w 0x12dc2ad839b09d5 0x48c1c480dd0186 0x3014434874d0ff6 0x52c38887410e6e) (w 0xdc06a819f08da 0x20a40008825002e 0x3446b6886b1036 0x13ca068c81f1052)) (q (w 0x1f6c28685d70216 0x135440581330272 0x4410801701a6 0x1e0a068c0d1006e) (w 0x19c4226881b0982 0x4e43ed85170fda 0x1c7c410880b0266 0xe2406140d38686))) (q (q (w 0x206c3798cec81ab 0x34c22487fb01aa 0x159c00b80371052 0x406883430d1e) (w 0x13c428687da81a7 0x169406ac1330272 0x416405846d0186 0x4e406f8a490fb5)) (q (w 0x1f1c00e84d50266 0x41440d80b701ca 0x1a3c26a88211016 0x159c069881f0686) (w 0x400b803701a2 0x1740788534802f 0x1a3c3d483a301d6 0xd0c395871f0e1e))))))) (q (q (q (q (q (q (w 0x15bc2628990803b 0x1ce40d2807f00f2 0xde011881b094e 0x113c1eb87431261) (w 0xa743c88191035e 0x1e243a483430e56 0x1d0c26b405d8df6 0x1d2402e8693006e)) (q (w 0xd0c395871f0e1e 0x176011881b0746 0x272c1ee8693006d 0xde011881b0746) (w 0x158a03fc19f0219 0x1cac387803700ba 0x1d8c27640378686 0x143421b844d065e))) (q (q (w 0x33a4211832e80bb 0x6ec1d1805d034a 0x1c7c38780231036 0x252462b405d8686) (w 0x7e205bc5d50bd2 0xbc057833d1656 0x33a405d84231ada 0x1c3c06e81a51002)) (q (w 0x6ec1a1856f0e6a 0x67c0e3810f1042 0x206c414881f0982 0x7e2057c023181e) (w 0x145c06b89ff016e 0x405788e6816f 0xda057c017033e 0x1e5441284eb0b16)))) (q (q (q (w 0x109400e87a500fe 0x2084414881b103a 0x5c0118c0f015e 0x174410401d8002) (w 0x5c4738001003a 0x315a00bc0af033e 0x7644486570c76 0x263c6bf82b111e1)) (q (w 0xde2cd8cf109ee 0x7e415b8b17196d 0x166c56e898f0742 0x17411f8c5680bb) (w 0x27e44ec89a280bb 0x1fe16b85650d9a 0xd1a057c8a910ed 0x186c25940bb8c6a))) (q (q (w 0x34e2ea891a81a3 0x2bc30c84230179 0x1fec0418aff13c2 0x57406040af8712) (w 0x371413b8096817b 0x12a204bcdad1212 0x3061a1870f04a2 0x35e236863103fd)) (q (w 0x166c00e856b00b9 0x7ec22686d680bb 0x2a542c284af01ba 0x2aa206fc5a1075a) (w 0x12642ee865b0316 0x18ec36e86e708ca 0x39645c839914be 0x10ea075c99f1522))))) (q (q (q (q (w 0x185c078c627089a 0x199a082c55b0c26 0x189c2268a11167e 0x26a083c6130c2e) (w 0x22e4575409b8442 0x42e1cd83ad0bf6 0x12cc25a8465179d 0x50c04d831c821b)) (q (w 0x196a04dc2cd195a 0x30f43b8411d8c66 0x145c0f041218b3a 0x8dc32c80a6826f) (w 0x16046448b57005e 0x8656983210042 0xe945fe83f7155d 0x1c7c39a89dd073a))) (q (q (w 0x28aa0a1c0450686 0x1594090414b889a 0x56622682dc8243 0x290c48a84b90285) (w 0xd0c4fd870f028a 0xa9c161414381e6 0x120c22f415b8552 0xdc40d486170c26)) (q (w 0x1bb43c387131a26 0x184c683800305f2 0x16a42ae826d049e 0x1e944768861059a) (w 0x3a41a1868f0de6 0x452001c34901de 0x16a4074803f04da 0x2f32006c00d10c2)))) (q (q (q (w 0x3cc092403f840a 0x49624083d2822b 0x200401181151035 0xb3c1628244822b) (w 0x1b64254831d00fa 0x5e418d415d8f4a 0xf4102807d063a 0x9ac342869882c7)) (q (w 0x69c36387ef0086 0x290a021c0e901de 0x11603c81ab008a 0x11c52183f507c5) (w 0x11414e8737034e 0x11e1a1868f0e1e 0x1b7c091816302c9 0x29346d1407990d2))) (q (q (w 0xb24481412381ea 0x16f43138dda82c7 0x13e426c84db0446 0x1b1a0b2c57d0ec2) (w 0x2561258873012a 0x1520b5c4c10cf1 0xfac3c740558482 0x3da004c00902ce)) (q (w 0x206c6e784bf0022 0x185c313844d03fe 0x236c2df8ac90c26 0x1fdc16686790ef2) (w 0x225c38787e90fe6 0x1d843d288ed0686 0x58c62f40118afa 0x4f4013890081ef)))))) (q (q (q (q (q (w 0x28a409f836b06da 0x152445982cd0f82 0x3d40338056804f 0x3564402882b01b6) (w 0x1b7c2d982050746 0x19e3d287950a92 0x4044c184f90fa1 0x36e236896702ea)) (q (w 0x248a0b1c4630eed 0x172c1ea89111366 0x156c2b38c5f08ea 0x1d8412580c308da) (w 0x34dc30f41678afa 0xa8c4774175917a 0x92c4398db312c6 0x6163cf82dc82f3))) (q (q (w 0xaf20c4c2b50ff5 0xa241c7418b8512 0x23e144808e8327 0x2be20cac28911e1) (w 0xa2457f41998512 0x6761448b4e8337 0x32da0cfc289178d 0xa2464641a18512)) (q (w 0x69614487328347 0x25a0d3c28913b5 0x31843fd40978512 0x6ce60c87fa8353) (w 0x1ba20dbcb9f0ff5 0xa2401441b98512 0x6fe14488268053 0x1fea056c2890159)))) (q (q (q (w 0xa243b841c18e8e 0x72614487928387 0x482084c2890211 0x8c40d41218512) (w 0x73622b82308397 0x5fe0c1817f0f45 0x60e2d08b550cb5 0x5f6501817d0f81)) (q (w 0x73e2ad8da30ac9 0x1d621880750f7d 0x2ae05581cb013d 0x1ef20e9c0170fd5) (w 0x280445b8dcf0082 0x26940e5833504e6 0x2ac3b9870f0e3e 0xd0c2c5809f02d2))) (q (q (w 0x207c4128d6d053a 0x10641485b31042 0x15a402081a70f35 0xa9c147404183a6) (w 0x152401988b30486 0x74a019c2050b16 0x35b404f40ab8f36 0x16cc410881f104a)) (q (w 0x20840198824813f 0x16cc04f81cb1016 0xce41480ab0082 0x1fbc6b7811f18ad) (w 0x162461288890546 0x240c2bb839b181e 0x208410287a50f2a 0x2ac04b855b0082))))) (q (q (q (q (w 0x13d418b40338066 0x1e4464e8bdf0083 0x156c2a486df053a 0x1e542c582050aee) (w 0x257c4f1409f8f4a 0x8142c5809f10de 0x47e1878821104a 0x24741028bd9165d)) (q (w 0x25c2ad85691042 0x1e54405811f0baa 0xce05580330f4a 0x20a208fc1d90649) (w 0x340d540338066 0x32b40248705008e 0x35b40b18679008a 0x209440f880b0b66))) (q (q (w 0x1c3c2a486df10d2 0x1f32023c0330686 0x5a632e865b15d2 0x5a440d8b670151) (w 0xccc6b68163059a 0x1fac40585b3008e 0x23fc412881f1042 0x21a414e87370afa)) (q (w 0xd0c38f870f0a92 0x22343f240478066 0x4dc27640a993ce 0x150422680a900c2) (w 0x28042b7805707aa 0x7143ba80f3181e 0x1c3c02380230396 0x208440f88250686)))) (q (q (q (w 0x62023c0330fd6 0x11a030c7d701ae 0x5a440d40478f36 0xc5c18e85d10666) (w 0xb3410286790ef2 0x208440f88251ada 0x1b7c14e87371016 0x23b41a1870f0a92)) (q (w 0x19c41040d78f4a 0x69e40d80679016 0x11c06b806180c2 0x19d40ce40d78066) (w 0xf540378c0501ba 0x8145008dcf063a 0x208440f8825059a 0x1c3c2a486df1016))) (q (q (w 0x6ec02385690686 0x72a0e2c0d70396 0x11c06b81c500ce 0x55c6b18b12808f) (w 0x1e6c0b487eb0666 0x19e16685690366 0x15c212844d01a9 0x152443480f30de6)) (q (w 0x1e6c3f540d59016 0x303c06ac0d501af 0x11c40580671036 0x1e9447685490dbe) (w 0x10c425541578066 0x75e3cd8012838b 0x7e20abc04702ae 0x11341ea83070f5e)))))))) (q (q (q (q (q (w 0x202c4cd8191035e 0x142c1a1872b103a 0x1f5c3ee84f90a42 0xcc0ab879b0d6e) (w 0x335c0734157808e 0xccc0b4881b0bea 0x20941028bdf063a 0x152436f830f1042)) (q (w 0x202c16687a511da 0x11e0198157008e 0x156c463858902ed 0x1e943ca804709fa) (w 0x11e019830f02ae 0x55e66881c50f69 0x30c426855b007d 0x30e18484fc807f))) (q (q (w 0x19720b4c24906fd 0x314208ec11d160e 0x6246d783690c7a 0x297c120881706ae) (w 0x1a4455d85d51212 0x202c16685690a92 0x11c17780470066 0x11c18681778ad2)) (q (w 0x109437941898066 0x6242d387eb1036 0x5dc3cd854910d2 0x178c0fc41898066) (w 0x30c44681110c66 0xe8c3d28795061e 0x72c41081c7021e 0x11c0bb879b0312)))) (q (q (q (w 0xc3c0c940c38066 0x11c2b480968223 0xfa0c8c0c302ef 0xfe18787a50f2a) (w 0x30c019819100c1 0x1b7c033880a80c3 0xcc3d288ed0a92 0x206c06a806080cf)) (q (w 0x19e0bb8067181e 0x62061c85b01a5 0x69c41083bd007e 0x18402380670312) (w 0x15cc2b482ee8033 0x11c03080190376 0xcc02380610186 0x6400a87ea8033))) (q (q (w 0x5ac41240338f36 0x1f0a01fc829103e 0x212023c95f0362 0x40401c406192ae) (w 0x13742698d6f0f8e 0xaa033c81f000a 0x2c0378d6f0762 0x1d4445c86d30072)) (q (w 0x35b43f0402b88ee 0x1bd201cc7db103a 0xac3e38d6d09a6 0x13845ef80dd03f6) (w 0xe42a486df059a 0x207c14e873700ce 0x1542e3402b8032 0x4342ed896907ca))))) (q (q (q (q (w 0xe4015886f0202 0x1cdc01f881b00ce 0xc3c414881f053a 0x6400a80330fd6) (w 0x5b43f5402b9016 0x15600c80150056 0x25941cb808b149d 0x142c03040859142)) (q (w 0xac3f58085129a 0x28ba030c019002a 0x34f42aa881d09f2 0x138c3e381dd010b) (w 0x1543ed80611036 0x6400a87eb1052 0xae015880b059a 0x11342528a251485))) (q (q (w 0x2fa428b84f107aa 0x5a4091405582aa 0x8c40e840701da 0x5fc66340618396) (w 0x72c40f84c10fb6 0x207c260806100aa 0xb3441281cb0b66 0x23b41a1871f0e1e)) (q (w 0x11a02ac1bb0f4a 0x138c3e3805502da 0x15b44058829059a 0x6400a80330fd6) (w 0x19a2015c02b0396 0x29ec45c8369042e 0x189c56c890f18a2 0x156c30b8613089a)))) (w 0x1e94476880b012e 0x11e40582cd061e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,2332742054721767959302379944534042),(2,1008924524702572689),(4,8670956120620299018355),(6,2332739565541955787718727924113423),(8,2776769487173890973525202358471035444179238942),(9,15100788769),(10,1117021915707818015),(11,16644522015),(12,129208052826167),(13,74054824005140013426073642),(14,1121528814138884241),(15,1085490670330953761),(16,22655951782511281176564196945700335026439319658641),(17,1761313),(18,1058472920454586482),(19,34760565182894980355915805),(20,8486470640196463542319),(21,9150666053675605975095),(22,68006025366399825278615566),(24,8117553798961654112403),(25,1117021912686845998),(26,1085477472903168157),(27,9187564043226314358928),(28,1080983767806124064),(29,1396214294466838550),(31,1117024664016314400),(32,93700089475438910080737318),(33,262474420308425731350280232983),(34,100955857984391784306040843),(35,72846451569872233449316399),(36,15089702394911145582602),(37,72844274430684240670031904),(38,123709286490257),(39,289712426678033318798936170518),(40,1360118426701742121),(41,136904701599858),(43,47834259308566),(44,1612416774937829446),(45,1121523314097201198),(46,1121528813869736051),(47,1121528814205984993),(48,503674731961658782924758598562487887847457),(49,16174653495),(50,12987016787981905887309),(51,7140002459412023686290973458292768),(53,111611974221965),(54,132506252402802),(57,6862706768207549816859),(58,12322934006825852723217),(60,8782565639842110285384908540207126),(63,9187564045425673191538),(64,213858165866511),(66,8301755472337435058205),(67,1085496718316486770),(68,9187564043222757023858),(70,12618009843415447429145),(71,711647365468045359),(74,747748126294438480562763456529),(75,1085496717980680239),(76,1058472921126355058),(77,421969244703354975981790823339307602886662),(78,65893319875754501448589363),(79,36574175471406391864254511),(80,15533140412437671641110),(81,93695994163116321102151711),(84,1121525510368862322),(85,16644522030),(86,131951059394574),(87,5050916748231748069725897052389407),(90,1053968764427460658),(91,8892389109847496466546),(93,1121523862712033394),(94,986401031759044747),(96,4169401057653117149198),(98,136905372786857),(99,123155772473377),(100,103367400792108542871396383),(101,950359589014364275),(102,36574212409954727564599328),(104,9187446923794593398934),(107,376862),(108,26296202859673312393682958),(109,58491062446399953120104902952447909920),(111,75264155635157148459876407),(114,75264303227131839200690362),(115,100065759387671),(117,75264303281181083049844922),(120,9187519005030278406227),(123,492788352587072324802083729717676285968422),(124,1085497268072366281),(126,391843407305375775),(130,111834825833358228938711090),(131,916148173254425419994167525426),(132,614091105937190547279783551023),(133,827013769789359056083864641567),(134,1040451924875903126),(135,123155906756641),(136,102265185034287),(137,7139707791294703826635941063417879),(138,819680972919529498),(140,614091105199181172742953287795),(141,121506236358689),(142,1121528812058116210),(143,132506251944093),(144,72846451641938078321229871),(146,436897548071493664),(147,9187518990734413070488),(148,1288079523354763275),(149,968327248346341393),(150,986350994248163351),(152,911224822743391341560359264333),(154,708169710488708174484584259613),(155,995415924776263713),(159,34760565182894980355907613),(160,311),(161,2292152473086532611699218925740046),(165,6567585888473581248568),(168,581901642232232713185347944562),(169,1360178907290394666),(171,827030392740739663027035701279),(172,36574212297353739012333590),(173,279792282563706816537764642822),(174,19109822793423367188100046196108943382),(176,136904701649010),(177,1121458985888251936),(178,465500215336639020521167863835),(179,40047739999150568994915751303181721647),(182,15100797085),(183,66499000662538279307149450),(184,9187564045424129581225),(185,1085497268072366249),(186,9187496464489939107954),(188,7261850426733050246319304941690927),(190,3947868971642803986461),(193,1121524415823708344),(194,846787561083497463969036558358),(195,1540279456911474758),(197,797231703320035375),(198,12986944724889504055321),(199,123705662570529),(201,102266796490799),(202,833263249386504239),(204,8560329705972183662639),(205,1121528813870399535),(206,8670987639222432776239),(207,8523413684433464639535),(208,75264524642109965081051183),(209,8707921672960638025775),(210,86864572973078),(212,1121523315976249390),(213,1288047087694594062),(214,1288046537603203086),(217,129207784284206),(218,767579045237236939775961128998),(219,1044962122310950958),(220,38386042735230309766233806054984925231),(222,86871888822305),(223,11142482000992471924750),(224,1062978719373680686),(225,71032952232041246001872943),(227,123155906691105),(228,71335294236808805857968175),(229,704545),(230,75259875432023017860251670),(231,916146661986501892092209881143),(233,16644522142),(235,15099871265),(239,1117015858729320480),(245,12685107368),(246,111234457600773039487164461),(248,222104838832168),(255,1121530463070642386),(256,13208413748962376736809),(263,8892371075658583056529),(264,1040424433863508106),(265,123155906756699),(267,119857236893723),(276,1612345298024603689),(277,6936520760599708434457),(286,136355549880457),(290,32340684347767820887670790),(298,10994750418568285085706),(304,1058470170803527819),(308,11437229051170372370439),(317,1058470170803470504),(321,136903963025522),(322,1558296054712647754),(326,34758794277445106273533967),(332,1531950),(334,413),(342,4132304886632550826000),(361,18943669410329915171187442776304508942),(362,67707963312575267686416417),(368,702620371849273391),(369,102816350888050),(370,1085496718316494962),(373,837768498751094899),(396,16926990841650492131721238),(400,1040455773099180166),(402,132506251952285),(403,12322906979730530115598),(414,55315034689386229911437448),(415,9187564043223428407410),(417,428),(421,16175079584),(428,1414163272303001611),(430,94909310897861870236352559),(431,1058472920454709362),(456,220457719136328),(464,1085494517749325969),(467,72845344589573134576918664),(481,43985163116575),(489,53332488683552),(504,1053953923772194957),(506,53331481591822),(514,517963990765641781),(515,12618554848791562485782),(520,1540279456911376406),(530,119859249930267),(533,224307956056145),(540,15100805277),(541,9187577554025263587538),(543,371),(548,25840670990362),(554,58829979648070),(558,1121523862779265176),(566,120410953375858),(569,990912327095312498),(570,58830449360938),(572,963886882650996851),(589,1121528264315601077),(590,1121528813869957288),(591,9187564043776405455000),(593,132506251927705),(594,1540279456911474710),(596,17594266599438),(606,1085492317383893107),(609,31133418915257762749554702),(614,240187269024894923367306575878),(616,1058472920119418994),(624,30790016974870),(625,544983387359035417),(642,102262299353139),(644,1058469622188712090),(647,211686776753012753),(653,123705796829329),(657,136905372401833),(661,12618090910408166268998),(662,1837521980254511180),(664,6145825153060858341837383464468486),(665,981886983952531488),(667,10552222205137134026783),(668,123623216985036756824997898),(673,1017933926738837618),(675,66528238829624),(676,432),(678,132506252435668),(690,129208120270962),(692,15436898419),(693,15705333875),(695,56630755123222),(700,86743637538542289527496718),(702,416),(705,1121520566727778418),(715,25840670990358),(716,891425031574052344718489354278),(723,136903829151858),(724,517946396431958042),(725,424),(726,129207784669357),(744,826973266125254944301039149079),(756,132506923434153),(758,391843406298734606),(760,1657386792527921232),(763,1657386792527724592),(764,1657386792259289136),(765,1504242962169978911),(767,26297162157928485549760526),(773,3357699280767576850446),(778,8671010164365583343730),(783,136904365981810),(785,134154512908402),(786,124258908258418),(791,123708481183889),(792,16712114290),(795,121505698816031),(796,16443154546),(799,247723820176367641),(806,1693419988130267224),(809,1693419987324829752),(810,1062978718434410635),(816,837756402578751502),(817,1085454381278830623),(827,544988887400505424),(828,62128917250080),(829,213856219643910),(830,409860003831472142),(832,213308745809960),(833,34456525915544702910005266),(834,222652312666118),(835,224851335921670),(836,1842038771873669164),(838,986399382491603083),(839,3514655),(840,3547451),(845,10551947470166701629462),(846,111834272426527470155358258),(847,85215305531423),(849,213310893555784),(855,218256548134952),(856,220455571390504),(857,216059672625224),(858,3187043),(859,16711614578),(867,463901001343385614),(868,1117025213437550707),(869,34155991687194967395319822),(872,113643491678320666228826199),(873,1058466873409265803),(874,1697887849535553558),(876,3449143),(877,1400660170740457503),(878,136903896244412),(879,3547447),(881,12987052816778924843040),(887,136903291977842),(889,10551929453568162258970),(890,53332220182560),(896,224306009833544),(899,123709756268697),(900,120410818887794),(902,3481935),(903,3514703),(908,1080992568530608242),(909,3449175),(911,3514711),(912,1585329197751664672),(913,34760565381062160053256230),(915,34155733468806181718056982),(917,3514715),(918,1053968764359983142),(925,517972787932479526),(926,63779392733266),(927,1058466323049701515),(930,15101173963),(935,1035927980456927274),(943,1010267275345448851108805279782),(944,3416427),(948,13356510187279153061935),(954,123155906789409),(956,1585329197751697440),(958,86446239720617418101612558),(959,1017931725836279922),(961,1540287703315832914),(962,83566574952471),(967,8080637785666051260531),(970,3449191),(971,123709756219537),(973,1302574),(978,420),(982,544988887132012576),(987,9187537018878160076914),(988,369),(989,31435871780642546117820438),(991,1504261105521393678),(992,481918149437308975),(1001,119857237205085),(1003,16711909490),(1004,1121524415823880413),(1006,16711491698),(1007,481918149437284378),(1009,26391433527334),(1010,136901278662770),(1014,120410617389210),(1015,463901001410535438),(1022,128657491066978),(1045,11437373171306787553299),(1051,117110606110834),(1064,1504264404458881094),(1066,3449209),(1068,123155772538913),(1069,1121528813467705458),(1071,8634112154473641828406),(1073,3481959),(1075,66527433523256),(1076,3547423),(1077,544988887064903712),(1078,11142297321521979711530),(1079,136351656902713),(1080,1288055334098952214),(1081,91277847448039477437923375),(1084,11142315338119512449038),(1085,842271545871089778),(1089,16375980203),(1091,14831845466),(1093,69519949954279140380377110),(1094,136901345615986),(1096,103909955985435),(1099,3514721),(1103,3099395317540793450536),(1104,15101305032),(1105,3481903),(1107,16624574865262902214049809),(1109,120410080764061),(1113,3547439),(1118,136904365719666),(1123,16712007794),(1128,2941271),(1132,13208413754460270542886),(1135,132505111175335),(1138,3481969),(1139,10604478497),(1141,120410080493651),(1142,3449203),(1149,1918659564040838266886),(1150,13872496542762679066649),(1151,3416435),(1152,11142315338119445266446),(1153,13208332681418425950255),(1156,132506923581610),(1157,1017933926604423282),(1163,15839494325),(1164,13355929156955450859567),(1168,409845160357371918),(1171,990912328102043782),(1175,931039717331005828323848421448),(1178,124259646742642),(1182,128658296430691),(1185,124259109585010),(1190,1040451375120064627),(1197,8670983144970533838963),(1199,15100747921),(1201,517973337956999210),(1203,120410952876146),(1204,129207314784410),(1207,134155519877308),(1208,16712106153),(1212,930967483754975380807849967688),(1213,1657386792259026961),(1215,127007620407462),(1221,136905036890226),(1230,124256962101362),(1231,129207784661197),(1232,26296202859679909463449626),(1234,1657386792527921249),(1235,1117022462577901683),(1237,1585333595798052896),(1242,124257364779122),(1247,136903963148402),(1249,136905573720217),(1251,136905372393641),(1256,1121525515335155826),(1258,13208413754460270772294),(1260,136904701657257),(1262,62128917282904),(1264,136905574195431),(1272,9187496482084272898162),(1274,11437373169657520209951),(1275,1058473471284396146),(1277,17044175241230),(1279,120958427046002),(1281,481917599077490714),(1282,1121528814205984976),(1287,8634112154473709068347),(1289,108207494967663784778072111),(1291,3210111812980367835146),(1299,136900741759129),(1300,4243233054552609906714),(1301,7748434218219788238904),(1304,1058466323318284403),(1305,517963990832963606),(1306,990912328974868594),(1310,10551803340134145040398),(1313,1504264404458881038),(1315,1666466567536140370),(1327,1121526064285843656),(1329,14429634643),(1330,16711614581),(1332,132506923532469),(1341,14832697501),(1347,1085494518957662409),(1352,1121523315976626377),(1367,28110587807869520008265734),(1369,1058466873409249419),(1372,3431499767861029175324),(1373,1085496717980950733),(1385,127008761258150),(1391,118207768879242),(1393,1085481871217631337),(1408,1058466323184050376),(1409,1085496718383489169),(1410,1288055334031802390),(1416,129207381868717),(1419,136904768413877),(1432,12684951709),(1436,16376365229),(1450,136905641001160),(1454,10551929453568162258958),(1464,1666430276136091730),(1468,136904701190297),(1473,16711614645),(1480,284752505349182113926925770781),(1483,11142315338119512449041),(1485,1824007878944710662),(1488,1630361895557619754),(1493,1630362445917298730),(1508,6789122481387425939603),(1513,16711909557),(1515,111829918476942290041921591),(1519,11437499272096421175334),(1524,120410080534685),(1531,86871082655759),(1534,12617969311018801094687),(1535,1085496717980688557),(1538,10603585551),(1541,14630608971),(1543,15436791879),(1545,995415378779332754),(1547,129207784399021),(1554,132506923630768),(1559,62870636635070971071570062),(1563,69521130230669326701690954),(1565,13577348635934797389872),(1569,1121528814205984944),(1574,16711852201),(1576,134156593750204),(1579,132505379938449),(1580,990912328639144093),(1582,134155184021661),(1583,13355929156955920621615),(1594,129207381893308),(1596,129206643695786),(1605,1013430876665798801),(1609,11142887295272188502030),(1618,103367622207080622914215958),(1619,136903225057464),(1622,11437499272096421175318),(1640,15100780689),(1641,12322888959833321889823),(1648,131951059410991),(1652,1504258906229702670),(1660,1751932692720738310),(1661,1121530463808970936),(1663,127008760971369),(1666,123709286514833),(1667,1751930493697449994),(1673,112443752355270242096021554),(1674,14765433011),(1682,11437526291494759424041),(1683,123705595469969),(1685,109411956121223638827786285),(1687,8195009592078595304595239553302568),(1689,1823983689688825871),(1694,15101288608),(1702,1121523314298642585),(1705,123709823328401),(1713,16711590041),(1718,16106922065),(1719,9664061455),(1725,14428987415),(1727,136905372786872),(1729,1121498023584923801),(1742,1121530463137374361),(1743,7859141725703172726934),(1744,1499182),(1745,111829881506892948957519927),(1747,1824007880823758854),(1758,118208171548743),(1771,1360173952038944806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18c2f48a6903f1 0x77c371842309f2 0xa7439b80471036 0x207c414802b0066) (w 0x128c04287da80ab 0x206c27187c703ba 0x20a40158033008e 0xb3400c80150fd6)) (q (w 0x9a2023c0551016 0x3494697405581ea 0x90c02a86851052 0x31441b4835706b2) (w 0x185c309845b0c4e 0x1e9436f869111da 0x72c2b685b30a92 0xcc04b855b059a))) (q (q (w 0x6401580471016 0xd7c30a81b88057 0xfa023c565004a 0x11c40d8565012e) (w 0xac00a87eb0066 0x67a042c30f0032 0x37407f84110736 0x2140a880988117)) (q (w 0x543f58033008e 0x11e015830f0032 0x10201fc03f1035 0x1062a485470dbe) (w 0x2160fd858913ed 0x1062b2804110ce 0x8f44fb822f0331 0x22c09740c38aca)))) (q (q (q (w 0x10438f833310de 0x20a440f84c10686 0x72c0dd80150fd6 0xcc2b280970186) (w 0xac1878019008e 0x5469e8098802b 0x11c0dd802b0032 0x1f6c28b8c5c802b)) (q (w 0x64075881b1722 0xae00a863d1016 0xc640718d630f8d 0xb3400a802b084a) (w 0xccc5c1402b9016 0x6a40d981f90056 0x1fb2015c019002a 0x2e444d087db0266))) (q (q (w 0x185c082844d1036 0xb3400c8015087e 0x19f2019c55b1016 0x20742128319001a) (w 0x202c16685b30066 0x10fc5328612801b 0x156c40582cd002a 0x1fac015800d0666)) (q (w 0x392006c30f0326 0xae00c801501be 0x2c0fc83b100b5 0x245c0b780311622) (w 0x176c28983e50382 0x5400c81930056 0x297a018c55b061e 0x123421d40338bba))))) (q (q (q (q (w 0x25341cc863b1672 0x11e62683988083 0x3aa02dc1830cb9 0x4f450b408b820a) (w 0x1744146807b1572 0x290c25f84b90262 0xf5433c877910a2 0x1cdc26a819d1ada)) (q (w 0xd0c387829d0ee6 0x1e94476808b1036 0x5440582cd104a 0x35b40c640c38032) (w 0xcc0fc8d630f8e 0x189c32b89710b42 0x24061855b0c26 0x23b4045881b1462))) (q (q (w 0xb3414e87a50e6e 0x5400c879b1016 0x19b436981c88013 0xce2ed851307ca) (w 0x54075855b0055 0x24006402b8032 0x16b45e981f88013 0x1cdc3bc84f913b2)) (q (w 0x5400c8825053a 0x16845aa88828117 0x9ec0cc85c50806 0x7dc0f985dd0b5a) (w 0x184c078881a8187 0x1e9447681cf0c2e 0x64405881d059a 0x11a069c55b002a)))) (q (q (q (w 0x34c0454047929a 0x35fa004c81f0012 0x18c612801d032a 0x343cd80090b36) (w 0x43a004c019002a 0x1e6c006c1b3144e 0x172c4d288248117 0x168414e8a5f0ee6)) (q (w 0x276404581990b12 0x6a4006408b933e 0x15142f8400d8f36 0x16cc405882500c2) (w 0xa743b980190ada 0x1e9447683430e3e 0x172c4ec81990b12 0x5400c830f0346))) (q (q (w 0xc3c045800d0186 0x360048019002a 0x358c42c811b18b9 0x189c4b840618c7a) (w 0x156c40582cd0c26 0x5400687a511da 0x189c28286128117 0x177452f85a10cae)) (q (w 0x28c4030808b03f2 0x1e94476855b0046 0x5400c8009001a 0x202c0e7881c80c3) (w 0x1cf2045c1cb0032 0x1e944768613013a 0x23b4030808a813b 0x207c004800d0f4a)))))) (q (q (q (q (q (w 0x16c019809c801b 0x1e6c01b81950ab6 0x7432b81c70c4e 0x342cd8063184a) (w 0x5400480230396 0x1f6432b40098032 0x27640fc863d17a6 0x16b43ec8198801b)) (q (w 0x3600681f30366 0x8b431d897f0731 0x168c32e89710aa2 0xc40aa8380803b) (w 0x744ad850918ea 0x2f4c187800d03f2 0x5400c80090a16 0x7ec0a081b4803b))) (q (q (w 0x206c4bf87070666 0x16842a8845d0cba 0x18ec1f283990056 0x740f98b391622) (w 0x6400a80090a16 0x358c093401d861e 0xae0fc8bd31142 0x206c018c6270139)) (q (w 0x342ad804712e2 0x5400e830f0012 0x5b429940338032 0x31d41c0862f003a) (w 0xcc1c981f50a3a 0x6400a80090056 0x27440d4037861e 0x199c313801d0ab6)))) (q (q (q (w 0xac019851d0bb6 0xc3c00c8015001a 0x8c01b402b8012 0xc459c402b8056) (w 0xac020881b0ab6 0x54004800d003a 0x195a019c30f0032 0xcc45085a10062)) (q (w 0x342ad80411036 0xc3c00c80150012 0x2c42006c02b003a 0xac006851d0e8a) (w 0x4cc47540098012 0x23b416685a90c2e 0x2de46c1400d8f4a 0x114024401d9afe))) (q (q (w 0xd0c387854910d2 0x644e880148057 0x1bca004c009061e 0x1fac411893d00e6) (w 0x56004854910d2 0x243f880110fe9 0x1cc001401183a6 0x208440f8823127a)) (q (w 0x202c00880038012 0x207409b81068023 0x202c2ae82cd1b46 0x440e588231042) (w 0x1e6c00487a511da 0x142c49e81068023 0x4400487a511da 0x227a008c80b059a))))) (q (q (q (q (w 0x2754100862b073e 0x113424181ff1052 0x185c31385cf0b9a 0x24f450787fd0d3a) (w 0xc3c41088251046 0x1e9447682cd0f2a 0x4640580110012 0x284c43985eb18bd)) (q (w 0x20844128823127a 0x1524459880b061e 0x15f43b087a50f2a 0x35a008c0110012) (w 0x6600880018002 0x1bcc0a3800f0135 0xc605180f316ba 0x16dc2da800d1039))) (q (q (w 0x2694428845507aa 0xa743b983c50776 0x3641283430e1e 0x34380802b01ad) (w 0x1c843bc84850262 0x1dcc39b881f1ada 0x20941a1870f053a 0x55c09a87da8057)) (q (w 0x2a44450855501ae 0xd0c387854910d2 0x35a015c8250056 0x64015881b0062) (w 0x202c008856d0ad6 0x208c2a486df10d2 0x16d442840198012 0x16241cd8107134a)))) (q (q (q (w 0x16042c3881d14f6 0x3cc0fd81cd15a6 0x15ac3f587750146 0x1b7c14e8773059a) (w 0x23b41a1870f0a92 0x72c41288230f4a 0x40eb879b103e 0x44004880b0032)) (q (w 0x145c00d866a8003 0x4e41ae83690fb6 0xb341258a290f82 0x1a4440588230fd6) (w 0x6600480010a92 0x60455c85cd1755 0x1de4006848502ca 0x1cdc40f8d6d0e42))) (q (q (w 0x20942be8761053a 0x1f041b48a290496 0x202c16680091046 0x5b43ed400d8002) (w 0x1b7c4148d25004e 0xae16688230a92 0x6e285801b12dd 0x85c03a8cd10f69)) (q (w 0xda4006801b103a 0x208c1258a290f82 0x41a1870f104a 0x3640582cd0012) (w 0x6e36e84790fd9 0x65c24880cf08f1 0x1a8a018c5170fda 0x19433d86290772))))))) (q (q (q (q (q (q (w 0x5345eb852b0cee 0xc440e814f02ca 0x1cdc26084e30f8e 0x23b41a1871f053a) (w 0xce09982cd0f4a 0x1bc43ae81ed06e1 0x65a01bcda7080a 0x145c3f6801b017e)) (q (w 0x4cc4148037103a 0x207a00dc7db06d2 0x6c32180330056 0x5f402a83690fb6) (w 0xb341258a290f82 0x202c41288230032 0xa743b980110ada 0x2400085490dbe))) (q (q (w 0x340e580230376 0x5d417e849a8003 0x4004830f117a 0x29ec2d088c6801b) (w 0x466ce8b31137e 0x36f440d40198c62 0x27c06688d910de 0x208440f8829040a)) (q (w 0x43d28795061e 0x5c05587eb1016 0x120c252401b904a 0x1e34501862d0626) (w 0xea447d8689007a 0x20ac19b8335054e 0x21cc36384c111b2 0x20a4102809f0da2)))) (q (q (q (w 0xa743c88821103e 0x1c7c2a486df1166 0x92c3d287950686 0x202c05581cb0002) (w 0x2094004801b1046 0x19c06d80388037 0xd0c44b81d30002 0x20a440f80090156)) (q (w 0x1584695402b807e 0x1a9c35486b50d5e 0xde1558b968067 0x24642de83d91571) (w 0x3b404040398496 0x17ac02786a310f2 0x164c24480390b9a 0x152445988670a8e))) (q (q (w 0x74201cc57d0ec2 0x14419c83350066 0x5ec4ee80370072 0x15f43b085491166) (w 0x13042b688230496 0x1932019c1cb103e 0x189c3f18c5f0bd6 0x189431183110ab6)) (q (w 0x1d8414e87911456 0xe6160824b0afa 0x24043f1807b02b5 0x113425280f5062a) (w 0xcc3ed817d0072 0x22cc0e5881f0982 0x92c1a1871f0a92 0x202c05588291046))))) (q (q (q (q (w 0xac000801b002e 0x58a00dc8250012 0x6c000881f1ada 0x1dd4008810e8057) (w 0x4318879b0056 0x2400d800d0ace 0xf74029881c8023 0x44411824b08ea)) (q (w 0x6c006855b0ace 0x4640580010012 0x2ac00681610acd 0x3600880010012) (w 0xb84443401b8222 0xdc3da804d1916 0x14f440588251046 0x438c801b001a))) (q (q (w 0x152445980110012 0x360ee834a8003 0x460808a870231 0xc437181651039) (w 0x208200dc1331036 0x75400d801102f2 0x5c3f580270fb6 0x22cc1a188970496)) (q (w 0x34942b587a50f2a 0x28a441485490dbe 0x416687c106d2 0x2441180ab1016) (w 0xee41ed87008023 0xa1431486770d0e 0x5940a6814f0a56 0xc440e845717ae)))) (q (q (q (w 0x5f426080550fb6 0x440dd80230396 0x1cac38f824b1052 0x23b42a486df0686) (w 0xda451481330f4a 0x2ac40582cd0f82 0x2082008c0091046 0x7ec102886719fe)) (q (w 0x21bc3e38bdf09a6 0x202c187856b0022 0x2ac2a486df1052 0x35bc19340118012) (w 0x59c002881d0f6a 0x5c3f5880b061e 0x2441183430e1e 0x207c00880010156))) (q (q (w 0x1ed40378c2e800b 0x21cc04a86c70546 0x160200dc4230496 0x167c46f86030ed2) (w 0x27fc0fc801b1042 0x21ac371842309f2 0x18c0ea80051036 0x5c3f588291016)) (q (w 0x15244598343112e 0x208c055857d0ec2 0x207c00880090002 0x59c170881c800b) (w 0x2ac4058001061e 0x207c00880091046 0xbc03589268037 0x1bc0ed80a7014a)))))) (q (q (q (q (q (w 0x25436382a30f6a 0x9e211824b10e6 0x165449781ef0c59 0x1acc4bc87890eb6) (w 0x140401389ab0722 0x1b8c1fd84f90fa6 0x6c40d84c110d6 0x18c2f380050fb6)) (q (w 0x5c3f588291016 0xa743c88343112e 0x208c05585491166 0x207c00880090002) (w 0x74404086a6800b 0x21cc363882b0126 0x72c1258821040a 0x156c2e581728037))) (q (q (w 0x27fc23a85bd03f2 0x1d845f4851707aa 0x5cc01a40278afa 0x2e842e5855b01f2) (w 0x6c013881d1232 0x92c3f5806302f6 0x1d842a486df1166 0xc4c0a5401b8afa)) (q (w 0x20a4410856f0f06 0x106448040278582 0x11d42528187062a 0x2674311855b089a) (w 0x315c1d081f90c72 0x9c170881d0e12 0x31c3ed817d0582 0x140e584c10036)))) (q (q (q (w 0x5c4148063022e 0xd0c38f880b0496 0x208c05585491166 0x207c00880090002) (w 0x39c0ac808c800b 0x6e269830f0396 0xb2c01e800f0d0d 0x1f7c43c828f0e02)) (q (w 0xfec1e084890f82 0x1eb41e983690546 0x219c00d822b0096 0x21bc3e384d311fa) (w 0xc3c40f8011000a 0x1c7c405824b1052 0x22cc14e87910686 0x441180ab0a92))) (q (q (w 0x4fc3ed40058012 0x152436f8bdf023e 0x460368000801f 0x206c07384c90309) (w 0x21bc3e3800f0022 0xd0c38f8005001a 0x208c41487eb0156 0x5c004830f1016)) (q (w 0xbec35b40058002 0x682006c8bd02ea 0xc06b400f818a 0xc3c2b3800d1016) (w 0x33ea001c0050012 0x7ec31e8bdf0666 0x15ac0d4858103f2 0x231a008c59b00c6))))) (q (q (q (q (w 0x2400180110b36 0x440585490dbe 0x81407b4003800a 0x208c410893d0496) (w 0x1e942be87610f2a 0xc40580090023 0x241878567001a 0x15ac4634017800a)) (q (w 0xc00b859b001e 0x140008009061e 0x3c0db849c8007 0x18c004830f0ad6) (w 0x5e00080050b36 0x5430b8a631035 0x23b4004893d0f36 0x32b406e82cd0f4a))) (q (q (w 0x4440585490dbe 0xd5a00ac80b0012 0x1ac4123896304ea 0xbdc68982290f12) (w 0x208c05a8821127a 0x23b43ca85490d22 0xb3400a801b8f4a 0x1432180091016)) (q (w 0x22f468a8174802b 0xc3c2b3801510b6 0xc00280010012 0x166c00e849e8007) (w 0x4031830f0006 0x443cd4003800a 0xb344fa87eb0012 0x72c2a486df1016)))) (q (q (q (w 0x202c166801b0006 0x3400480050c86 0x14004830f0ace 0x166c46380170007) (w 0x600080050006 0x1ada001cc130fad 0x44004005868a 0x206a006cda10013)) (q (w 0x3741cd8011896a 0x1fac0d283c30182 0x209440f8d6d180a 0xe2c0044015801a) (w 0x2b200ac015002f 0x334400dc00d17ee 0x28f43ed4015802a 0x5440587eb180a))) (q (q (w 0x5600683430d1e 0x76004838b03a5 0x56004838b0029 0x301440e82d31045) (w 0x9e000880b0fd6 0x1fac40f8d6d0785 0x72c41083a3001a 0x124c682402b802a)) (q (w 0x146c0de89c31aa6 0x740dd802b0067 0xae00080151002 0x207409983d50f1d) (w 0x301434d8b051486 0x202c01187eb103e 0xcc42ad8b70806b 0x176c32a40378642)))))))) (q (q (q (q (q (q (q (w 0xdc0fd8dd70482 0xe6405e881d08ae 0xd1401181bb1b3e 0x23b42d588a3001a) (w 0x20046a681cb0f4a 0x43c00e802b0002 0xde00d80150eea 0x2c01b80dd0069)) (q (w 0x1a3c2d5870d001a 0xd600a88250686 0x6ec01a80fb1791 0x440083450eea) (w 0xd600a810f003a 0xbc198833d05d5 0x6ec00382150206 0x161a003c0011002))) (q (q (w 0x208c2b5824b02a6 0x353400383b3006a 0xac01185ab1146 0xd1440587750036) (w 0x400a8801021e 0x43c002800d003a 0x5400e80011002 0x740dd801b0066)) (q (w 0x5c00080151002 0x148c01480d0800b 0x4943c14007868a 0x14e4214852d0e02) (w 0x51c003881b19d2 0x374434870d0e3e 0x16ac1a1844907ea 0x208400285970a92)))) (q (q (q (w 0x202c400881f180a 0x301433040078002 0x74c00680070946 0x14842a84007800a) (w 0x25c49e8610802b 0x140c2148aaf0912 0x1cbc37a83d30ad2 0x33e447f84cd12ce)) (q (w 0x3840a38139084a 0x84c2be83f501ba 0x202c00281a50892 0x1c3e38c05103e) (w 0x130c40d401b801a 0x30143e388210036 0x6e0068007103e 0x7600284650a99))) (q (q (w 0xf0c3be84230029 0xe6c1a1868f0106 0x342cb80dd096a 0x374259801d0036) (w 0x5600d800d0b2e 0x1c1a1868f0a6d 0x1fac00a881b001a 0xf0c250881a800f)) (q (w 0x10bc0d2812b0dea 0x207c002805d0f6a 0x560e98007001a 0x15b4002807f004d) (w 0x34400881f015e 0x74c0028001002a 0x17840fc4015800e 0x166c58b89c700be))))) (q (q (q (q (w 0x74c00380150012 0x15d2003c7eb000a 0x157462f82a315c6 0x202c00288231926) (w 0xe8c6748423012e 0xd0c38785691042 0x16ac431857d0ec2 0x20c0e585491166)) (q (w 0x1fac0068005000e 0x2402e81d28013 0x198c3f54009800a 0x164581400d800a) (w 0x5621e81710f6e 0x294346802f011d 0xf74151881d074e 0xf5400a88231926))) (q (q (w 0x218c6d0808319a6 0x15242d588b30e1a 0x202c0e588210746 0x47421e80690726) (w 0x239c192810f068a 0x2400088010376 0x74c003800d000a 0x22410781f8802b)) (q (w 0x543f5401b867e 0x239c192810f0036 0x6ec400800d0012 0x1400081d3000e) (w 0x32943e34001802e 0xc30f4005903a 0x1e1a780008007 0x2004c3750001)))) (q (q (q (w 0x21ec000400d84b6 0x5e0af8000802b 0x200dc3670001 0xe0c000401d86f6) (w 0xa614c8000804f 0x2015c3870001 0xd84000402f86ca 0xd617180008067)) (q (w 0x201bc3790001 0x1cfc000403998b2 0xfe4da8000807b 0x2020c4730001) (w 0x7ac000404584c2 0x12660b8000808f 0x2025c0070d05 0x1dfc000404d97fe))) (q (q (w 0x1460038254809f 0x10a000c8ab0001 0x1c03c4043800e 0x2cc42f8616800f) (w 0x155202ac0e90162 0x239c0dd8cd10c6e 0x17e3a7802880b3 0x303c3f585ff1001)) (q (w 0x282030c81b180a 0x20a440084c101e6 0x90402f40659036 0x10e02181aa80bf) (w 0x69460288211002 0xd0c34787eb0b66 0x10c25440678052 0x42034cc050087)))))) (q (q (q (q (q (w 0x1c8c0ae80dd01e6 0x284c396858d0736 0x200410280671046 0x16ac43187eb1042) (w 0x2082008c8250052 0xd0c34785b300d2 0x3240e540699002 0x207441083430e3e)) (q (w 0x8c3ba801d0062 0x1fac00981bb021e 0x46008806b9002 0x1dd4087801d0061) (w 0xc601181bb0026 0x24242ea8033134d 0x2d2036c0110ad2 0x3bc12282c50c56))) (q (q (w 0x1cec391815d00aa 0x208c50982050b22 0x1fac41088291002 0x1e9447685ab10c6) (w 0x1b6014806d00df 0x1d6202fc05f1211 0x57412685991a0e 0x240c0fc8723043a)) (q (w 0x208c49e820500c6 0x179c3f588211002 0x190c02f85ab10c6 0x442b4802900da) (w 0x1b6041802880bf 0x10e1a1868f0085 0x89c12686870ebd 0x1fbc363805501de)))) (q (q (q (w 0x15dc3d288ed0952 0x15742d58863040a 0xab202ac0830086 0x1fbc363822504d6) (w 0x20c2f386630122 0x81418d831d058a 0x1b640e5880101e6 0x4441080290f4a)) (q (w 0x1ba008c7eb00be 0xa403380090936 0x228c14840118022 0x1543f5405f8b56) (w 0x1bc2f380290c86 0xa403380111042 0x1a7c008c06b1002 0x6a02ac7eb0052))) (q (q (w 0x2de406581f9006e 0x302c2fd401b8966 0x12d4014839b0216 0x4cc06e83430e1e) (w 0x206c2a488690356 0x1b441184a901e6 0x19e40087eb00aa 0x422035c6c90219)) (q (w 0x248422487db1122 0x3cc40d806b103a 0x154014859701ba 0xa404180670fd6) (w 0xcc63c406b8fd6 0x18ec25e8ca70732 0x17432b818b032a 0x3c6218a050b36))))) (q (q (q (q (w 0xa403185d500d6 0x432007c05500ce 0xb14340403392d2 0x17615482a71a5e) (w 0x17dc30b84530855 0x17c1498051062a 0x1d24360855f00ba 0x4a45cd8d070d0e)) (q (w 0x23b40998033103a 0x21a406e80e901de 0x1e9422487731166 0xa414e85490952) (w 0x20943f585b30ada 0x1540338829001e 0xce2f6881a801f 0x1fac04187eb001e))) (q (q (w 0x340fc400f8052 0x1f1c6b18b790036 0x112431f80dd0266 0x19c01980290952) (w 0x20c00787eb00aa 0x3640087eb0052 0x2782007c5970051 0x6e22b819b148e)) (q (w 0x10b42cb8d7b0785 0x26004849a8067 0x1dd2006c0270019 0x340098031002e) (w 0x121c215860a8063 0x1a1c3a4855f0c22 0x23b402b83a50d0a 0x115c51981450292)))) (q (q (q (w 0xc440e89fb0f4a 0x72c0798029180a 0x200441285b3001a 0x19440f40518ada) (w 0x15143df40558046 0x20742038013103e 0x3cc0118c051046 0xd0c38f870f1002)) (q (w 0xa400681cb00a2 0x23b400d40138062 0x1200dc1cb0f4a 0x6c41480551a4e) (w 0x1e9409d871f0fb6 0x301440e89fb0686 0x72c07980290cc6 0x3440080130062))) (q (q (w 0xa408a800c800b 0x9c00280110266 0x21a002c02b0fd6 0x2c02006c00505ca) (w 0x27640e187b70b42 0x1fac071800e8023 0x4e08787c71002 0x63c4008785001d)) (q (w 0xac01387eb0026 0x1e0038548801f 0xa2009c3f50225 0x42003c005000e) (w 0x159401380290b06 0xf400a4011800a 0x15942368543004a 0xbc4a14015800a))))))) (q (q (q (q (q (q (w 0x4841cc401b9216 0x159400d80291576 0x17744c5401b800a 0x22343ee87e5008e) (w 0x2b7a017c00f000a 0x3c2368967007a 0xcc0144031800a 0x3cc26087268067)) (q (w 0x1fac01480331036 0x207c41288291002 0x10a017c027005e 0xce4008821180a) (w 0x27dc0fd86db0639 0xf540fc82c10b3e 0x12b402284d10c4a 0x3740cf800b0736))) (q (q (w 0xa41af8025009e 0x2e0028565009a 0xa400580fd1035 0xa2005c801005e) (w 0x2c012c5b30066 0x262005c0270fd6 0x2c01280050022 0x6fc042897a8023)) (q (w 0x1401487b519c2 0x228c0078797104a 0x301443886a111ca 0x206c014880101e6) (w 0x56005801b002a 0xcd415280b90095 0x36444588a70af2 0x1843da80f316ba)))) (q (q (q (w 0x301401887971036 0x20a4005800f000a 0x5441082050022 0x1a2008c0291002) (w 0x2c00280110132 0x2e01387eb0052 0x4600780050151 0x2acc01080410421)) (q (w 0x6ec00780170a2e 0x239c00881c70046 0x3400285650016 0x540a1881c802b) (w 0x35b4602882503f2 0x15940068049007e 0x2c0e580050052 0x35b461b400d903e))) (q (q (w 0x405b844d07aa 0x71c01185170072 0x20a40e5881f0982 0x2c00288e70022) (w 0x6e36a8652802b 0x12c43481450359 0x158c2bb87bb0eae 0xcd419b86890e96)) (q (w 0x25e42418bfc8043 0x1b1442a871b0da2 0x1b2c14984350866 0x6c0028021054e) (w 0x130401482050b16 0x23445fe402181e6 0x34cc2b184590aee 0x1434481f10e96))))) (q (q (q (q (w 0x81400d8335066e 0x21b200dc0f30052 0x17e413783fd0a62 0x6c15387b91876) (w 0x162c010807d00ee 0x6e01484c101e6 0x862ea801f0cd9 0x208400a801b1039)) (q (w 0x72c2d9881f001a 0x8441280111052 0x200400588e7003a 0x30140a1400d8fd6) (w 0x4640f81cb1ada 0x2c01380590019 0x14029400b8fd6 0x140968006801b))) (q (q (w 0x26fa003c00d1042 0x2002006c01d0a2e 0x3cc2704007800e 0x10ec377881b0582) (w 0x16841cc8935091a 0x103c02d88c70666 0x7e414180371316 0x3c00486311b3a)) (q (w 0x7e2004c00b000a 0x2ec31880631b3a 0x2400780050b36 0xd42d380028013) (w 0x242b38005117a 0x1fac400800b000e 0x301400981a48007 0x1e40e829d0e6e)))) (q (q (q (w 0x165a004cc570741 0x20040148005025a 0x207c00388288027 0x200400980030052) (w 0x27c2001c0270fd6 0x7441b80190ace 0x8c0078005001a 0x1e005800311ce)) (q (w 0x145c00083f105a9 0x5c0e3800b003a 0xea000c00311ce 0x159c4108625040a) (w 0x20740088824801b 0xc40080290002 0x20dc00481f88003 0x4031801f13fe))) (q (q (w 0x239c00e8801038e 0x113400680050006 0x20a440f84c117fa 0x1c6c36c80f3000e) (w 0x200400580290f4a 0x1fac00280030396 0x28d42a84001804e 0x10e2001c50b000a)) (q (w 0x143a002c00f03c6 0x206c40087b501e6 0x3c4af80290006 0x4ec01640038002) (w 0x1ed43ed881d00e2 0x257c00580291046 0xc0008005001e 0x1fac00080590fd6)))))) (w 0x2b004e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h39 h55 h59 h61 h95 h96 h97 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4035 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u98 Z1932 98),Z2904⟩,⟨(R u39 Z319 39),(R u82 Z1115 82),(R u34 Z2122 34),Z3323⟩,⟨Z545,(R u82 Z1323 82),Z2342,Z3641⟩,⟨Z681,(R Z1547 u96 96),(R (R Z2642 u119 119) u123 123),Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4073 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R (R u39 Z1984 39) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨Z400,(R Z1178 u119 119),Z2179,Z3464⟩,⟨Z593,Z1369,(R u126 Z2371 126),Z3724⟩,⟨Z725,Z1754,Z2681,Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z2055,(R Z3015 u114 114)⟩,⟨(R u65 Z443 65),Z1235,Z2229,Z3524⟩,⟨Z628,Z1428,Z2448,Z3764⟩,⟨Z781,(R u34 Z1811 34),Z2733,Z3918⟩⟩,⟨⟨Z275,Z1069,(R Z2088 u33 33),(R u126 Z3220 126)⟩,⟨Z517,Z1277,(R Z2300 u61 61),Z3582⟩,⟨Z656,(R u95 Z1475 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨Z814,(R u39 Z1868 39),(R u126 Z2794 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u17 17),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z331,Z1129,(R u34 Z2134 34),Z3328⟩,⟨Z551,(R u82 Z1331 82),Z2357,Z3682⟩,⟨Z702,(R u127 (R u95 Z1597 95) 127),Z2647,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4077 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u39 Z2016 39),Z2968⟩,⟨Z405,Z1189,(R Z2195 u59 59),Z3471⟩,⟨Z612,(R u95 Z1378 95),(R u63 Z2385 63),Z3738⟩,⟨(R Z747 u31 31),Z1766,Z2692,Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R Z2059 u103 103),Z3088⟩,⟨(R u65 Z450 65),Z1245,Z2233,Z3542⟩,⟨Z633,Z1440,Z2458,Z3773⟩,⟨Z788,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩,⟨⟨Z288,Z1076,Z2094,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z524,(R Z1285 u81 81),Z2311,Z3595⟩,⟨Z660,Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3810⟩,⟨(R Z824 u96 96),Z1888,Z2870,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,Z953,(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨Z353,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3339⟩,⟨Z558,Z1343,Z2362,Z3688⟩,⟨Z716,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656,Z3858⟩⟩,⟨⟨⟨Z176,Z4127,Z176,Z176⟩,(R u82 Z1000 82),(R u39 Z2021 39),(R u126 Z2992 126)⟩,⟨(R u1 Z420 1),Z1212,(R (R Z2218 u108 108) u111 111),Z3491⟩,⟨(R Z617 u108 108),(R Z1391 u123 123),(R u63 Z2394 63),Z3745⟩,⟨(R u95 Z753 95),Z1792,(R Z2699 u114 114),Z3897⟩⟩,⟨⟨(R u65 Z232 65),(R Z1044 u17 17),Z2067,(R Z3094 u59 59)⟩,⟨Z489,Z1254,Z2241,Z3559⟩,⟨Z645,Z1452,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3787⟩,⟨(R Z798 u32 32),(R u98 Z1841 98),(R (R Z2778 u50 50) u62 62),Z3936⟩⟩,⟨⟨Z308,(R u18 Z1087 18),Z2106,(R (R u126 Z3229 126) u128 128)⟩,⟨Z530,(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3603⟩,⟨Z666,(R (R Z1526 u32 32) u62 62),Z2604,Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1901 u97 97) u103 103),(R Z2880 u55 55),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u81 81),(R u39 Z1971 39),Z2946⟩,⟨Z378,(R u95 Z1160 95),(R Z2166 u108 108),Z3439⟩,⟨Z571,(R (R Z1364 u31 31) u59 59),(R u126 Z2367 126),Z3718⟩,⟨Z721,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2673 u50 50),Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4131,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z2051,(R u126 Z2998 126)⟩,⟨(R u1 Z426 1),Z1224,Z2224,Z3498⟩,⟨Z621,Z1404,(R u63 Z2401 63),Z3760⟩,⟨(R Z772 u111 111),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3909⟩⟩,⟨⟨(R u65 Z239 65),Z1057,Z2077,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1267,Z2283,Z3575⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3793⟩,⟨Z807,(R u39 Z1855 39),Z2783,Z3945⟩⟩,⟨⟨(R u39 Z315 39),(R u82 Z1107 82),(R Z2114 u97 97),(R u63 Z3272 63)⟩,⟨Z539,(R u18 Z1306 18),Z2329,Z3633⟩,⟨Z670,(R u126 Z1535 126),(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),(R Z2884 u55 55),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4040,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z934,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u39 Z320 39),(R u82 Z1120 82),(R u34 Z2125 34),Z3324⟩,⟨Z546,(R u82 Z1325 82),(R Z2354 u62 62),Z3651⟩,⟨Z687,(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4074 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),Z2011,(R (R Z2961 u123 123) u125 125)⟩,⟨Z401,Z1182,Z2185,Z3465⟩,⟨Z594,Z1370,(R u126 Z2374 126),Z3733⟩,⟨Z726,(R u39 Z1763 39),Z2682,Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,Z2056,Z3071⟩,⟨(R u65 Z446 65),Z1236,Z2230,Z3538⟩,⟨Z630,Z1429,Z2450,Z3765⟩,⟨Z782,(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨Z276,(R Z1070 u81 81),(R Z2089 u33 33),(R u126 Z3222 126)⟩,⟨Z518,Z1280,(R Z2302 u61 61),Z3591⟩,⟨Z657,(R u95 Z1484 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3805⟩,⟨Z816,(R Z1877 u33 33),Z2795,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4050 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z941 u17 17),(R u98 Z1943 98),(R Z2911 u128 128)⟩,⟨(R Z350 u103 103),Z1135,(R u34 Z2135 34),Z3333⟩,⟨Z554,(R u82 Z1332 82),(R u126 Z2358 126),Z3683⟩,⟨Z703,(R u127 (R u95 Z1598 95) 127),Z2652,Z3848⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R u82 Z997 82),(R u39 Z2017 39),Z2969⟩,⟨Z406,Z1192,(R Z2196 u59 59),Z3472⟩,⟨(R Z613 u108 108),(R u95 Z1379 95),(R u63 Z2388 63),Z3739⟩,⟨(R Z748 u31 31),(R Z1770 u33 33),Z2693,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R Z2060 u103 103),Z3091⟩,⟨(R u65 Z452 65),Z1247,Z2235,Z3543⟩,⟨Z634,(R Z1441 u96 96),Z2459,Z3774⟩,⟨Z790,(R u98 Z1829 98),Z2753,Z3930⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1077 18),Z2096,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z525,(R Z1286 u81 81),Z2320,Z3596⟩,⟨Z663,Z1506,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3813⟩,⟨(R Z826 u96 96),Z1898,Z2872,(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z961,Z1955,(R (R Z2934 u59 59) u61 61)⟩,⟨Z361,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3341⟩,⟨Z559,Z1344,(R u126 Z2363 126),Z3703⟩,⟨Z718,(R u98 Z1735 98),Z2664,Z3860⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R u82 Z1007 82),Z2025,Z2994⟩,⟨(R u1 Z421 1),Z1214,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3493⟩,⟨Z618,Z1394,(R u63 (R u39 Z2396 39) 63),Z3747⟩,⟨(R u95 Z756 95),(R (R Z1794 u97 97) u103 103),Z2700,Z3902⟩⟩,⟨⟨(R u65 Z233 65),(R Z1046 u17 17),Z2070,(R Z3096 u59 59)⟩,⟨Z497,(R Z1259 u17 17),Z2242,Z3560⟩,⟨Z646,Z1455,(R (R Z2483 u108 108) u111 111),Z3789⟩,⟨(R Z803 u32 32),(R Z1850 u108 108),(R (R Z2779 u50 50) u62 62),Z3937⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1089 18),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z531,(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z667,Z1532,Z2610,Z3826⟩,⟨(R u82 Z906 82),Z1905,(R Z2881 u55 55),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4068 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u81 81),(R (R u39 Z1979 39) u55 55),Z2948⟩,⟨Z382,Z1161,Z2170,Z3460⟩,⟨Z584,(R (R Z1366 u31 31) u59 59),Z2368,Z3719⟩,⟨Z722,Z1746,Z2678,Z3868⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,(R u82 Z1011 82),Z2052,(R u126 Z3003 126)⟩,⟨(R u65 Z437 65),Z1227,Z2226,Z3500⟩,⟨Z622,(R Z1415 u32 32),(R u63 (R u39 Z2402 39) 63),Z3761⟩,⟨Z777,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3912⟩⟩,⟨⟨Z244,Z1058,Z2080,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1268,Z2285,Z3577⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),Z2488,Z3794⟩,⟨Z808,Z1860,(R u126 Z2787 126),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1109 82),(R Z2115 u97 97),Z3317⟩,⟨Z541,(R u82 Z1316 82),Z2330,Z3635⟩,⟨Z671,(R u126 Z1536 126),(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨Z917,(R u34 Z1916 34),Z2897,(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z328,(R u82 Z1121 82),(R u34 Z2128 34),Z3325⟩,⟨Z547,(R u82 Z1328 82),(R Z2355 u62 62),Z3670⟩,⟨Z700,(R u127 (R u95 Z1594 95) 127),(R (R Z2645 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4075 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u39 Z2013 39),(R (R Z2964 u123 123) u125 125)⟩,⟨Z403,Z1185,(R Z2191 u59 59),Z3467⟩,⟨Z597,(R u95 Z1372 95),(R u126 Z2375 126),Z3735⟩,⟨Z729,(R u39 Z1764 39),Z2690,Z3883⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1027,Z2057,Z3083⟩,⟨(R u65 Z447 65),Z1239,Z2231,Z3539⟩,⟨Z631,Z1430,Z2453,Z3769⟩,⟨Z784,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨Z281,(R Z1071 u81 81),Z2091,(R u126 Z3223 126)⟩,⟨Z519,(R Z1282 u81 81),Z2307,Z3593⟩,⟨Z658,(R u95 Z1485 95),Z2525,Z3806⟩,⟨Z818,Z1886,(R Z2802 u114 114),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,(R u98 Z1944 98),Z2912⟩,⟨(R Z351 u103 103),Z1141,(R u98 Z2148 98),Z3335⟩,⟨Z556,(R u82 Z1334 82),Z2359,Z3684⟩,⟨Z706,(R u127 (R u95 Z1599 95) 127),Z2654,Z3849⟩⟩,⟨⟨⟨Z146,Z4122,Z146,Z146⟩,(R u82 Z998 82),(R u39 Z2019 39),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u1 Z411 1),(R Z1208 u32 32),Z2211,Z3488⟩,⟨(R Z614 u108 108),Z1381,(R u63 (R u39 Z2390 39) 63),Z3741⟩,⟨(R Z749 u31 31),Z1780,(R Z2696 u114 114),Z3895⟩⟩,⟨⟨(R u65 Z227 65),Z1039,Z2064,(R Z3092 u59 59)⟩,⟨Z455,Z1248,Z2236,Z3547⟩,⟨Z637,(R Z1442 u96 96),Z2460,Z3784⟩,⟨Z792,(R u98 Z1837 98),Z2756,Z3931⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1081 18),Z2102,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z528,Z1288,(R (R Z2323 u111 111) u125 125),Z3598⟩,⟨Z664,Z1508,Z2594,Z3816⟩,⟨(R u18 Z890 18),(R (R Z1899 u97 97) u103 103),Z2875,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z963,(R u39 Z1962 39),(R (R Z2935 u59 59) u61 61)⟩,⟨Z363,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3399⟩,⟨Z564,Z1355,Z2364,Z3706⟩,⟨Z719,(R u98 Z1736 98),(R Z2670 u50 50),Z3861⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R u82 Z1008 82),Z2028,Z2995⟩,⟨(R u1 Z423 1),Z1215,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨Z619,Z1398,(R u63 Z2398 63),Z3756⟩,⟨(R u95 Z762 95),(R (R Z1795 u97 97) u103 103),Z2706,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1048 u17 17),Z2074,Z3112⟩,⟨Z498,(R Z1260 u17 17),Z2276,Z3572⟩,⟨Z648,Z1464,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3791⟩,⟨Z804,Z1852,(R u126 Z2781 126),Z3938⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1094 18),(R Z2111 u97 97),(R u63 Z3269 63)⟩,⟨Z532,(R u18 Z1299 18),(R Z2327 u125 125),Z3620⟩,⟨Z668,(R u126 Z1533 126),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R Z2882 u55 55),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4069 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R (R u39 Z1982 39) u55 55),Z2958⟩,⟨Z392,(R u95 Z1163 95),Z2172,Z3462⟩,⟨Z588,(R (R Z1367 u31 31) u59 59),(R u126 Z2369 126),Z3721⟩,⟨Z723,(R u39 Z1751 39),Z2679,Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4136,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),Z2053,(R u126 Z3004 126)⟩,⟨(R u65 Z440 65),(R Z1229 u96 96),Z2227,Z3505⟩,⟨Z624,Z1423,Z2435,Z3762⟩,⟨Z778,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3913⟩⟩,⟨⟨Z249,Z1063,Z2083,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z512,Z1271,(R Z2297 u61 61),Z3578⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),Z2499,Z3799⟩,⟨Z810,(R u39 Z1866 39),(R u126 Z2788 126),Z3951⟩⟩,⟨⟨Z317,(R u82 Z1113 82),Z2117,Z3318⟩,⟨Z542,(R u82 Z1319 82),Z2331,Z3637⟩,⟨Z674,(R u126 Z1545 126),Z2623,Z3835⟩,⟨Z922,(R u34 Z1917 34),Z2898,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z329,Z1126,(R u34 Z2131 34),Z3327⟩,⟨Z548,(R u82 Z1329 82),Z2356,Z3680⟩,⟨Z701,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4076 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u39 Z2014 39),Z2965⟩,⟨Z404,Z1186,(R Z2193 u59 59),Z3469⟩,⟨Z603,(R u95 Z1373 95),Z2377,Z3737⟩,⟨Z735,(R u39 Z1765 39),Z2691,Z3884⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1032,(R Z2058 u103 103),Z3087⟩,⟨(R u65 Z449 65),Z1242,Z2232,Z3540⟩,⟨Z632,Z1436,Z2456,Z3771⟩,⟨Z786,(R u98 Z1826 98),(R (R Z2750 u119 119) u125 125),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨Z287,(R Z1075 u81 81),Z2093,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z522,(R Z1283 u81 81),Z2309,Z3594⟩,⟨Z659,(R Z1498 u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨Z821,Z1887,Z2859,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,(R u98 Z1948 98),Z2932⟩,⟨(R Z352 u103 103),(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3337⟩,⟨Z557,Z1341,(R u126 Z2361 126),Z3686⟩,⟨Z715,(R (R u95 Z1600 95) u96 96),Z2655,Z3854⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,(R u82 Z999 82),(R u39 Z2020 39),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u1 Z417 1),Z1211,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3489⟩,⟨(R Z616 u108 108),(R u95 Z1384 95),(R u63 Z2392 63),Z3742⟩,⟨(R Z750 u31 31),Z1781,(R Z2697 u114 114),Z3896⟩⟩,⟨⟨(R u65 Z231 65),Z1043,Z2065,(R Z3093 u59 59)⟩,⟨Z486,Z1251,Z2240,Z3553⟩,⟨Z638,Z1447,Z2476,Z3786⟩,⟨Z795,(R u98 Z1838 98),Z2757,Z3935⟩⟩,⟨⟨Z300,(R u18 Z1083 18),Z2103,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z529,(R u18 Z1290 18),(R Z2324 u111 111),Z3601⟩,⟨Z665,(R (R Z1522 u32 32) u62 62),Z2598,Z3817⟩,⟨(R u18 Z891 18),(R (R Z1900 u97 97) u103 103),Z2876,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z964 u81 81),(R u39 Z1965 39),(R (R Z2938 u59 59) u61 61)⟩,⟨Z377,(R u95 Z1157 95),(R u98 Z2163 98),Z3427⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),(R u126 Z2365 126),Z3716⟩,⟨Z720,(R u98 Z1739 98),(R Z2671 u50 50),Z3864⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4130,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z2031,(R u126 Z2997 126)⟩,⟨(R u1 Z424 1),Z1218,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z620,Z1403,(R u63 (R u39 Z2399 39) 63),Z3758⟩,⟨(R u95 Z764 95),Z1799,Z2710,Z3908⟩⟩,⟨⟨(R u65 Z238 65),Z1053,Z2076,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R Z506 u66 66),Z1265,Z2281,Z3574⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3792⟩,⟨Z805,(R u39 Z1854 39),Z2782,Z3940⟩⟩,⟨⟨Z314,(R u82 Z1103 82),(R Z2112 u97 97),(R u63 Z3270 63)⟩,⟨Z536,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨Z669,Z1534,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R Z2883 u55 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4070 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R (R u39 Z1983 39) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨Z398,(R u95 Z1166 95),Z2174,Z3463⟩,⟨Z590,(R u95 Z1368 95),Z2370,Z3722⟩,⟨Z724,(R u39 Z1752 39),Z2680,Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4137,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1021,Z2054,(R u126 Z3010 126)⟩,⟨(R u65 Z441 65),(R Z1230 u96 96),Z2228,Z3521⟩,⟨Z626,Z1424,Z2446,Z3763⟩,⟨Z779,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3914⟩⟩,⟨⟨Z262,Z1065,(R Z2086 u33 33),(R (R Z3123 u108 108) u128 128)⟩,⟨Z513,Z1274,(R Z2299 u61 61),Z3579⟩,⟨Z654,(R u95 Z1474 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3800⟩,⟨Z812,(R u39 Z1867 39),(R u126 Z2793 126),Z3952⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1114 82),(R u34 Z2119 34),Z3319⟩,⟨Z543,(R u82 Z1322 82),Z2333,Z3639⟩,⟨Z675,(R u126 Z1546 126),(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z924,(R u34 Z1922 34),Z2901,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
