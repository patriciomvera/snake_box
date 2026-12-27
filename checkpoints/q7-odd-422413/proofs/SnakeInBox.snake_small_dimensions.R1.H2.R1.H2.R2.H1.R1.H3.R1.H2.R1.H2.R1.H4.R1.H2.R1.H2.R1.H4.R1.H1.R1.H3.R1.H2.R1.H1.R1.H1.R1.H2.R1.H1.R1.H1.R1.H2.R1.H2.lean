import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482797626) (lf 90119) (lf 90119)) (lf 32438747488267) (lf 183623811153934) (lf 2072701)) (node (node (lf 112711552868493) (lf 16913309820) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 999917878962176150) (lf 3244331)) (node (lf 5838659603) (lf 66524816023593) (lf 995415378645057692) (lf 3244397)) (node (lf 121506840682651) (lf 581699) (lf 1657386792527724592) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 15369502784) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 132505178546321) (lf 1958111)) (node (lf 1187857) (lf 102816619602099) (lf 136903762043093) (lf 3326269)) (node (lf 48929945346057) (lf 103366643761306) (lf 1908965) (lf 3187075)) (node (lf 157231907782670) (lf 13423403142) (lf 134706483716307) (lf 12886237248))) (node (node (node (lf 109960827576454) (lf 14362083414) (lf 109960827576454) (lf 109960827576454)) (lf 15906218125) (lf 981902380739747986) (lf 3293449)) (node (lf 1812111379) (lf 4094107701) (lf 122610379350219) (lf 3342663)) (node (lf 972865490711134344) (lf 106115557187757) (lf 16040960171) (lf 117657408552976)) (node (lf 1859747) (lf 14564270217) (lf 139104664576181) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 827488) (lf 10403045515) (lf 10403045515)) (lf 1071953480082833550) (lf 16443482325) (lf 3522845)) (node (lf 7748434236364146507923) (lf 3825655831) (lf 53332555816989) (lf 3473755)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 16175177933) (lf 117657945423896)) (node (lf 56628003266567) (lf 5436448781) (lf 843831) (lf 136351119769646)))) (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 6510223437) (lf 1711436585662906428)) (node (node (lf 3154255887) (lf 16912449638) (lf 3154255887) (lf 3154255887)) (lf 132504104607917) (lf 1777753) (lf 3457327)) (node (lf 84023517546404981246148614) (lf 33539064422427) (lf 14967070935) (lf 3408241)) (node (lf 121508719763613) (lf 1679561) (lf 132507057856689) (lf 15369207836))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 4094009357) (lf 50033618231379) (lf 3195139)) (node (lf 114908697059465) (lf 133602810945683) (lf 136903762043033) (lf 3473729)) (node (lf 10330573011789929414664) (lf 35738222026797) (lf 7047274535) (lf 3416479)) (node (lf 106113677861009) (lf 5973352521) (lf 134156727894226) (lf 14630469667))) (node (node (node (lf 1006739467) (lf 131955757547606) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417126) (lf 5973385299) (lf 3490065)) (node (lf 3422773267) (lf 7852236853) (lf 122610245066955) (lf 3359055)) (node (lf 1946378251) (lf 139100906021045) (lf 16040878283) (lf 9664512016)) (node (lf 10773348927599370633250) (lf 6107521035) (lf 9298276040563618513076) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 16241279072) (lf 13624369291) (lf 13624369291)) (lf 35737416622121) (lf 5973401671) (lf 3473695)) (node (lf 46731190542357) (lf 12282380454) (lf 68725987057741) (lf 3318163)) (node (lf 120409073868939) (lf 9298023808193998979228) (lf 15906480301) (lf 15369175064)) (node (lf 95668720124038) (lf 14027432139) (lf 8121131097) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 11611234443) (lf 6510223377) (lf 139104664395965)) (node (node (lf 122887) (lf 136355683172466) (lf 122887) (lf 122887)) (lf 1080969475564880044) (lf 53332287348761) (lf 3309875)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 193520556802136) (lf 3539313)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1085498367919390896) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 786499) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 102158438002440724053245970) (lf 3326211)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 1117012018828214424) (lf 3178821)) (node (lf 88520954929301) (lf 68723570860061) (lf 62129454243913) (lf 83572547584016)) (node (lf 105563922038928) (lf 14027399367) (lf 2007157) (lf 1876003))) (node (node (node (lf 5033287691) (lf 14630518874) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 5973385237) (lf 3211543)) (node (lf 10403094675) (lf 12685058197) (lf 999920078253867162) (lf 3539279)) (node (lf 3959644179) (lf 106115557138589) (lf 130857723052202) (lf 138548129792016)) (node (lf 1876141) (lf 13758980235) (lf 991347) (lf 11677491246))) (node (node (node (lf 24740957921293) (lf 1876070) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 5839052823) (lf 3195173)) (node (lf 954862087250813074) (lf 35737953558581) (lf 139103053766869) (lf 3473761)) (node (lf 981886983818403978) (lf 175926223011896) (lf 139104127393965) (lf 136349643374616)) (node (lf 2751782921) (lf 14832771277) (lf 8120901689) (lf 12214640694)))) (node (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (lf 12550758539) (lf 62128917192777) (lf 139104597278908)) (node (lf 79174434898054) (lf 63225475784723) (lf 66526963769417) (lf 3391803)) (node (lf 963853893275631750) (lf 103916399583387) (lf 860261) (lf 3252619)) (node (lf 157231907782670) (lf 6912811079) (lf 7852679251) (lf 12215148598))) (node (node (node (lf 9740205152083120300038) (lf 16241279043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686285) (lf 133605361377491) (lf 3547567)) (node (lf 7674638256168252850312) (lf 1482805) (lf 1558296054712647706) (lf 3293509)) (node (lf 720660063086346376) (lf 68723839311917) (lf 136905372803273) (lf 100065222246416)) (node (lf 417827) (lf 14564335817) (lf 139104933028083) (lf 1335398))) (node (node (node (lf 9597722763) (lf 131956025983066) (lf 9597722763) (lf 9597722763)) (lf 131403384938639) (lf 16443416787) (lf 3244315)) (node (lf 14161207443) (lf 1499191) (lf 1810525) (lf 3211609)) (node (lf 6107389979) (lf 139101174472861) (lf 68727060930605) (lf 100065759117336)) (node (lf 30239724216359) (lf 5436448843) (lf 942183) (lf 15369355310))) (node (node (node (lf 95117487743115) (lf 16242221170) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446929) (lf 122610110881943) (lf 3326245)) (node (lf 1677910023) (lf 66524279136281) (lf 139103053766813) (lf 3178857)) (node (lf 10478164998020038606868) (lf 12953551024) (lf 1958063) (lf 100066027552796)) (node (lf 3825541129) (lf 14832738445) (lf 136905574121688) (lf 133053121708086))))) (node (node (node (node (node (lf 286727) (lf 117660227125306) (lf 286727) (lf 286727)) (lf 10994466657705893576714) (lf 183623811121166) (lf 68726792364093)) (node (node (lf 112711552966797) (lf 16107044966) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 972895731106496662) (lf 3309867)) (node (lf 3691175943) (lf 66524816023577) (lf 1135028616763703452) (lf 3309933)) (node (lf 86322065875085) (lf 614467) (lf 1657386792259289136) (lf 119857237147676))) (node (node (node (lf 9597689991) (lf 12885737536) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 131955422757064) (lf 1949918)) (node (lf 10035389090457605750796) (lf 100617462112403) (lf 119311441764505) (lf 3350935)) (node (lf 48932092846103) (lf 102816283967642) (lf 1941733) (lf 3219847)) (node (lf 88521223381137) (lf 1646665) (lf 134706483716275) (lf 1335363))) (node (node (node (lf 109961364447366) (lf 14362124374) (lf 109961364447366) (lf 109961364447366)) (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3244301)) (node (lf 1812127763) (lf 3825639445) (lf 122610379350171) (lf 3375433)) (node (lf 972865490711117960) (lf 106115557187741) (lf 15906660555) (lf 119856431841296)) (node (lf 368675) (lf 15638012041) (lf 139104933028053) (lf 16643981347))) (node (node (node (lf 11476787339) (lf 1876064) (lf 11476787339) (lf 11476787339)) (lf 1071952929991475342) (lf 16443416725) (lf 3359007)) (node (lf 1220629) (lf 3691405335) (lf 68725718605853) (lf 3490139)) (node (lf 120407060603019) (lf 9298023808194401697948) (lf 16175177901) (lf 119856968712216)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 712759) (lf 138550143057966)))) (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 6510223433) (lf 1711436585126035516)) (node (node (lf 139279) (lf 133057014022256) (lf 139279) (lf 139279)) (lf 132503030833297) (lf 53332287348821) (lf 3506479)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 14967062742) (lf 3457393)) (node (lf 6936696433977169445004) (lf 1745097) (lf 132506789224625) (lf 10469818396))) (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 63228026200147) (lf 3227907)) (node (lf 114909770817679) (lf 102816619585683) (lf 136903762026649) (lf 3506497)) (node (lf 10330573028832560988180) (lf 35738222026781) (lf 6912794663) (lf 3506557)) (node (lf 88521156264080) (lf 7047159881) (lf 134156727894194) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 133055269191766) (lf 2885787659) (lf 2885787659)) (lf 1360113478899417102) (lf 7852433491) (lf 3522833)) (node (lf 5570453523) (lf 12685058227) (lf 122610245066907) (lf 3408207)) (node (lf 3959660571) (lf 103916399599773) (lf 16040878251) (lf 131951059927056)) (node (lf 1417379) (lf 12175256454401242972170) (lf 9150688575524852891828) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 16643981408) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 48934106488855) (lf 3490079)) (node (lf 86321931657363) (lf 12282380438) (lf 53332555702301) (lf 3375457)) (node (lf 837755303000948874) (lf 1581121) (lf 139104396091597) (lf 10201382936)) (node (lf 100066766635142) (lf 14832738507) (lf 8121131065) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 7583965201) (lf 139104127525053)) (node (node (lf 385039) (lf 138554706460786) (lf 385039) (lf 385039)) (lf 1080961229026328720) (lf 66526426882073) (lf 3326259)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 193520556802128) (lf 3178869)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1085498367650955440) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 1876035) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 120410953392339) (lf 3350935)) (node (lf 7674566190327676371080) (lf 6863008549520194945170) (lf 1794139) (lf 3195205)) (node (lf 119307817394327) (lf 35738221977629) (lf 62129454243881) (lf 85771570872336)) (node (lf 1335331) (lf 14564270279) (lf 68727597867123) (lf 1335397))) (node (node (node (lf 2885902347) (lf 14630559834) (lf 2885902347) (lf 2885902347)) (lf 131403519221927) (lf 7852433429) (lf 3277079)) (node (lf 12013707411) (lf 16443220149) (lf 999920078253801626) (lf 3162451)) (node (lf 6107127827) (lf 139101174472885) (lf 129757540335786) (lf 85772107743256)) (node (lf 1876149) (lf 14698504331) (lf 991335) (lf 117659421818926))) (node (node (node (lf 9887797121270329483274) (lf 16107044965) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446957) (lf 122610110882003) (lf 3227941)) (node (lf 954862087519248530) (lf 35737953558569) (lf 121510733455517) (lf 3490145)) (node (lf 981886983751221386) (lf 175926223011888) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 7046766631) (lf 15906513101) (lf 66527500640313) (lf 15369420854)))) (node (node (node (node (lf 2617319431) (lf 119859653066816) (lf 2617319431) (lf 2617319431)) (lf 6862972516324592599178) (lf 53331750363153) (lf 139104060407996)) (node (lf 95667176464522) (lf 32439284424723) (lf 53332287234073) (lf 3506491)) (node (lf 963870385950048390) (lf 102816351084699) (lf 893029) (lf 3277175)) (node (lf 19193348118) (lf 6912925767) (lf 7852679219) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 16643981379) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906250925) (lf 120410953375891) (lf 3383707)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 1558296054712582170) (lf 3342661)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 131957033566408) (lf 102264245534736)) (node (lf 1368227) (lf 15638077641) (lf 136905641320661) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 133055537627226) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 14832836821) (lf 3375389)) (node (lf 12013756563) (lf 3825655859) (lf 53332555817045) (lf 3277145)) (node (lf 85232590957988797898440714) (lf 139100905971869) (lf 13429734148748914294828) (lf 102264782405656)) (node (lf 56628003282983) (lf 6241755211) (lf 942167) (lf 11677777966))) (node (node (node (lf 112710479093899) (lf 16643981413) (lf 112710479093899) (lf 112710479093899)) (lf 106114751783085) (lf 122609976631447) (lf 3162407)) (node (lf 3691192343) (lf 35737953542169) (lf 139103053717661) (lf 3211625)) (node (lf 10478164998020038606860) (lf 12953551008) (lf 1974385) (lf 102265050841116)) (node (lf 7046897705) (lf 15906480269) (lf 16712106216) (lf 136351656640566))))) (node (node (node (node (node (lf 155659) (lf 119859250413626) (lf 155659) (lf 155659)) (lf 10994520700901422022666) (lf 183623408467982) (lf 1711436585663037532)) (node (node (lf 918828891648401546) (lf 16241279078) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849681) (lf 999917878962077846) (lf 3359023)) (node (lf 5838659591) (lf 94300641405253634983526424) (lf 1135028616763637916) (lf 3285391)) (node (lf 121508719730843) (lf 680003) (lf 132507192107241) (lf 10469769244))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 3288702989) (lf 114912656949392) (lf 3162371)) (node (lf 10035389090457605750792) (lf 133602945179827) (lf 136903762043081) (lf 3375425)) (node (lf 31337759285257) (lf 1548349) (lf 2007269) (lf 3375485)) (node (lf 106113677893785) (lf 5973286983) (lf 134706483585203) (lf 14362001443))) (node (node (node (lf 109961364504713) (lf 15369683030) (lf 109961364504713) (lf 109961364504713)) (lf 1433647) (lf 1089990970819895442) (lf 3293453)) (node (lf 3422740499) (lf 7852204085) (lf 121510733439179) (lf 3162443)) (node (lf 1269787) (lf 139101174472891) (lf 15906660523) (lf 9664462864)) (node (lf 434211) (lf 1663051) (lf 139104933028021) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 835680) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 1761367) (lf 3408159)) (node (lf 29138736029715) (lf 3691307031) (lf 68725987057749) (lf 3539291)) (node (lf 120409073885339) (lf 9298023808194401632412) (lf 16980484301) (lf 10201333784)) (node (lf 100617059360903) (lf 6241755149) (lf 13798705061769037660214) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 12483084346) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 7583965257) (lf 139104664527069)) (node (node (lf 3154255887) (lf 136355548954736) (lf 3154255887) (lf 3154255887)) (lf 132504104607889) (lf 53332287348809) (lf 3522863)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 53332555800657) (lf 3482023)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1085498367919587536) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 63228026216531) (lf 3260675)) (node (lf 97317584773257) (lf 133603213631667) (lf 136903761928345) (lf 3522881)) (node (lf 10330573028832560988168) (lf 68723839311931) (lf 1908841) (lf 3539325)) (node (lf 105563922071704) (lf 5973286921) (lf 134156727763122) (lf 786467))) (node (node (node (lf 1812062219) (lf 136353804124246) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 6241853525) (lf 3424531)) (node (lf 82814444134824463330082835) (lf 12148170901) (lf 122610245001371) (lf 3457359)) (node (lf 6107144219) (lf 139100906021037) (lf 130857723248842) (lf 133050571571216)) (node (lf 1482915) (lf 14698520779) (lf 9298262528114529304756) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 16912449632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446959) (lf 5973401623) (lf 3522847)) (node (lf 99516339658901) (lf 12282282134) (lf 68725987057693) (lf 3408225)) (node (lf 981870491076804746) (lf 35738222010417) (lf 139104396091565) (lf 131951596797976)) (node (lf 3288670247) (lf 15906480331) (lf 8121032793) (lf 119858981978166)))) (node (node (node (node (lf 89070240874630) (lf 138550948364346) (lf 89070240874630) (lf 89070240874630)) (lf 12550791339) (lf 62128917192781) (lf 139104597410012)) (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 66526963769429) (lf 3211577)) (node (lf 118209782145171) (lf 103916399648939) (lf 193520556769360) (lf 3309941)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 1085497268139327664) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 835651) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 133605092925651) (lf 3482023)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 51133398212635) (lf 3227973)) (node (lf 119307817394325) (lf 68723839311925) (lf 66528037642313) (lf 10939924496)) (node (lf 319523) (lf 15638012103) (lf 112434528969722038816768052) (lf 1876131))) (node (node (node (lf 5033385995) (lf 15369715802) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 14564368595) (lf 3424537)) (node (lf 10403111059) (lf 16443154581) (lf 990912328639266970) (lf 3342675)) (node (lf 3959644171) (lf 106115557073053) (lf 130857051963562) (lf 10200834072)) (node (lf 125356406571170) (lf 119860459298954) (lf 991319) (lf 119858445107246))) (node (node (node (lf 9887797121271134789642) (lf 16108003440) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416572945) (lf 119311441748119) (lf 3260709)) (node (lf 1237015) (lf 35737953558553) (lf 139103053766861) (lf 3514795)) (node (lf 1286173) (lf 175926222979120) (lf 1974511) (lf 10469269532)) (node (lf 3825606697) (lf 14027432077) (lf 13872496542763149099064) (lf 12214648886)))) (node (node (node (node (lf 1543626759) (lf 12885688384) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 62128917192721) (lf 1139544861982818492)) (node (lf 95667176464518) (lf 63225878470707) (lf 66526963769369) (lf 3522875)) (node (lf 1253401) (lf 103366643826858) (lf 958565) (lf 3424633)) (node (lf 19193348110) (lf 98531217821732469624815622) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 133605092909203) (lf 3178761)) (node (lf 1204243) (lf 3557187605) (lf 1558295504352788506) (lf 3162439)) (node (lf 972865490711134356) (lf 95509714816837451367415836) (lf 136355080077512) (lf 105562780467216)) (node (lf 1400995) (lf 14027399305) (lf 136905641320629) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 136354072559706) (lf 11476770955) (lf 11476770955)) (lf 1071953480082866342) (lf 16443449557) (lf 3391773)) (node (lf 14161240211) (lf 31339772698647) (lf 53332555817037) (lf 3359067)) (node (lf 102814874558611) (lf 139100905906333) (lf 13429788191944442740780) (lf 105563317338136)) (node (lf 30239724199943) (lf 6241787981) (lf 942135) (lf 131953073193006))) (node (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 122609976533143) (lf 3211559)) (node (lf 5838675991) (lf 66524816023605) (lf 139103053652125) (lf 3342697)) (node (lf 88521223397525) (lf 106115489988768) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 1400875) (lf 8707854109071898132620) (lf 16712106200) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483035194) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082665643) (lf 1712209) (lf 1711436585663037500)) (node (node (lf 1171471) (lf 16643981414) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 999917328870719638) (lf 3408175)) (node (lf 5838921751) (lf 1531963) (lf 1135028616360984732) (lf 3375473)) (node (lf 121506840682645) (lf 11953940565911115726914) (lf 132507057856721) (lf 10469810204))) (node (node (node (lf 11208302727) (lf 133053792796736) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 1728595) (lf 3187075)) (node (lf 88520417992841) (lf 133603213615283) (lf 119311441666201) (lf 3408193)) (node (lf 48932092846089) (lf 35738222026805) (lf 7047274567) (lf 3391869)) (node (lf 106113677893777) (lf 4899528713) (lf 133605898215603) (lf 14362632278))) (node (node (node (lf 1138699) (lf 14362132566) (lf 1138699) (lf 1138699)) (lf 11142049619144025096206) (lf 1744981) (lf 3457297)) (node (lf 5570224147) (lf 4094074901) (lf 121510733373595) (lf 3342667)) (node (lf 1946378259) (lf 103916399665309) (lf 15906463915) (lf 15369109520)) (node (lf 368681) (lf 6107537483) (lf 136905641074869) (lf 16912449571))) (node (node (node (lf 11476885643) (lf 16107044960) (lf 11476885643) (lf 11476885643)) (lf 35737416622125) (lf 5973401683) (lf 3440927)) (node (lf 29139004497941) (lf 100617327796375) (lf 53332555767837) (lf 3244381)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 16980484269) (lf 10201374744)) (node (lf 100067236438178) (lf 7315496973) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 12550774955) (lf 7584096337) (lf 139104664527037)) (node (node (lf 122891) (lf 138554572243056) (lf 122891) (lf 122891)) (lf 864788446912544912) (lf 66526963769431) (lf 3162419)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 1585320401323098192) (lf 3506545)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1085498367919587504) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 14630469699) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 63228026183699) (lf 3293443)) (node (lf 114909770817673) (lf 133602945163411) (lf 977398781112287384) (lf 3547567)) (node (lf 10330573028832560971784) (lf 68723570860077) (lf 66528037642343) (lf 3383707)) (node (lf 105563922071696) (lf 99135754527527676485877768) (lf 133605831098546) (lf 1335392))) (node (node (node (lf 2885804043) (lf 138552827412566) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 7852466261) (lf 3162391)) (node (lf 10134659219) (lf 16443154611) (lf 999920078253867210) (lf 3490127)) (node (lf 50031738724379) (lf 139100906021021) (lf 130857723248810) (lf 136349106503696)) (node (lf 1482925) (lf 120410282221707) (lf 9298276040562678857908) (lf 105564793733166))) (node (node (node (lf 15944059559947) (lf 835685) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688721) (lf 5839151127) (lf 3178789)) (node (lf 117108525703317) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3440993)) (node (lf 981886983818403986) (lf 1441187618913452080) (lf 132507057627309) (lf 133051108442136)) (node (lf 3825541159) (lf 13758980237) (lf 8121032761) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 11745452171) (lf 53331750395921) (lf 139104597409980)) (node (lf 96216999387271) (lf 32439284441139) (lf 53332287332377) (lf 3359035)) (node (lf 118209782145159) (lf 103916399648923) (lf 133056209641634) (lf 3342709)) (node (lf 1812127759) (lf 1630279) (lf 1990771) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 133605361361107) (lf 3514795)) (node (lf 7674638256168252850316) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3260741)) (node (lf 119307280490633) (lf 35738221912093) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 352291) (lf 13490512009) (lf 112434676543674628493180980) (lf 835619))) (node (node (node (lf 5033517067) (lf 14630568026) (lf 5033517067) (lf 5033517067)) (lf 131403384971431) (lf 14832804051) (lf 3522841)) (node (lf 12013723795) (lf 1098981675319574676) (lf 999919527894007962) (lf 3178841)) (node (lf 6107127819) (lf 139101174472877) (lf 1941613) (lf 10939990040)) (node (lf 1368103) (lf 1679437) (lf 991287) (lf 11677728814))) (node (node (node (lf 86321394720907) (lf 16241279077) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 122610110881991) (lf 3309861)) (node (lf 1677910035) (lf 66524816023607) (lf 121510733389981) (lf 3539297)) (node (lf 51131384569883) (lf 106115557105825) (lf 16175194287) (lf 10940022812)) (node (lf 3288670217) (lf 15906611405) (lf 136905641238745) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 12885729344) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 132505178579089) (lf 1139544861982818492)) (node (lf 95667109314694) (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 3277117)) (node (lf 48929945346069) (lf 103366643826842) (lf 1876195) (lf 3449251)) (node (lf 19193315342) (lf 118210990497927) (lf 7718199347) (lf 12885426211))) (node (node (node (lf 110511187435657) (lf 119861129461846) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 133605361344659) (lf 3227913)) (node (lf 1543675923) (lf 7852171315) (lf 122610379350227) (lf 3211591)) (node (lf 972861642219094152) (lf 106115557187765) (lf 16040960227) (lf 9664225296)) (node (lf 1466531) (lf 15638143177) (lf 139104664576213) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 138553095848026) (lf 13624254603) (lf 13624254603)) (lf 1071953480082866318) (lf 14564368533) (lf 3490077)) (node (lf 14161436819) (lf 3825655847) (lf 68725987057755) (lf 3391835)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 16980517101) (lf 10201096216)) (node (lf 56628540203047) (lf 7315529805) (lf 843863) (lf 133052584837166))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 999917878962176198) (lf 3162411)) (node (lf 3691175955) (lf 35737953443865) (lf 1135028616763703500) (lf 3178861)) (node (lf 103914654638235) (lf 12953452704) (lf 1657386792527921200) (lf 10469531676)) (node (lf 32438747504683) (lf 183623811153990) (lf 16712007896) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e3a2826f0fad 0x1f3e13782790f9d 0x1f3c39b826d0e79 0x226620783fe8f9f) (w 0x198a44dc3b90729 0x227e352889d8e5e 0x14bc43548a18336 0x12743b548a390ca)) (q (w 0x229e39786a4914b 0x1db2454c89f06e5 0x22ae4468867093a 0x204c456c1590335) (w 0x18e435648af90ba 0x2192458c3750d5b 0x1aaa452c887114a 0x22ce33583750c6e))) (q (q (w 0x1c7245ac145063d 0x564403471d8e3e 0x22e61dc84b0916f 0x1a1245dc4a70729) (w 0x227437548bd8e5e 0x1a5a460c19f117f 0x231637588c38e5e 0x231e441841d0e91)) (q (w 0x226a453c8a70d09 0x1cbc38348c987d2 0x23361fe83949197 0x1c02467c6390cd9) (w 0xe1c2ae86b50e32 0x192637a86488abb 0xc82468c21504c5 0x674125814503fa)))) (q (q (q (w 0x234e31d86630d0a 0x43c46ac1e505d9 0x23662d0854c91af 0x1e3246dc26d06e9) (w 0x19a246ec85909c2 0xbaa46fc6890e1a 0x107428a48e181ea 0x2396088848491c7)) (q (w 0x239e2e985d5108d 0x239c44385df1099 0x23ae0ac819c91d3 0x23b62ea85e30ff5) (w 0x23b442685d70fd5 0x174c2eb87f491df 0x1fec2f0888691e3 0x17cc2c148f391e2))) (q (q (w 0x1bac38383750a2a 0xac400a45f38d4a 0x174c42b48f5837e 0x19bc390868e91ef) (w 0x10a347c1c9053e 0xee424248f9804e 0xd40f448fb8762 0x23fe1d883a091fb)) (q (w 0x97c480c0650aa1 0x82c13f85631207 0x241e46f819c920b 0xdc40ce83251169) (w 0x18ec31a86a50cd2 0x67a342c6850d12 0x157c2c6490981f6 0x243625485fe9217))))) (q (q (q (q (w 0x1532487c5b90b59 0x227c0cf49118abe 0x1ca4376491386e6 0x14e42fc49158e4e) (w 0x24663d38014922f 0x1bca31dc63b0e49 0x2476355891b8dea 0x24861b9891f8a26)) (q (w 0x1b3a366c70d0d99 0x248e34586cf8dea 0x144a31dc63b0cc5 0x6660cc8925917e) (w 0x249e39387290d4d 0x24a60af81630029 0x1bac495c72f0db9 0x1a663948698925b))) (q (q (w 0x24a4402492f8cca 0x1eac00a49298f3a 0x5940ae81610f57 0x1f2400a49299252) (w 0x1e863d080149263 0x523d7c7af0029 0x8dc1b3479d8f3a 0x1aea499c37b06fe)) (q (w 0x24d633c83870c66 0x11fa251c4a31175 0x24741b948bb8872 0x24e631a8688926f) (w 0x185a49dc6a9049a 0x74c291852506be 0x3c0b7493d83a2 0x1ed400a416f82e2)))) (q (q (q (w 0x1ed614a830e82e3 0x24fe29185250c29 0x250642785d51129 0x1c42331c8cb0cc5) (w 0x46a465c5830c72 0x178c3f3494381aa 0x1e663cc8014928b 0x97a4a3c6390d19)) (q (w 0x9ec1be49498412 0x1fac17b884c9297 0x13d41ca494d9032 0x25463948726929f) (w 0x17f231bc6370cd5 0xbdc435466b8952 0x19c24a9c7ef103a 0x25560e486950e46))) (q (q (w 0x255e42085d510d5 0x1e9e42287a703a9 0x185a4acc6b1070d 0x7524adc5230a4a) (w 0x204a3e4c8810f92 0x19e24aec8030baa 0x1aec319c1c90c66 0x98a33cc3870586)) (q (w 0x16e42fe495f80c2 0x258e0b4832092c3 0xd041bc822f0639 0x14942de81d492cb) (w 0xc724b3c1bb0bfa 0x25ae18f896980ce 0x9344b6c8bd0dd5 0x25c610a855092df)))))) (q (q (q (q (q (w 0x20a24b9c5d1104d 0x21aa4bac7e70bae 0x209a4bbc7ef0bae 0xde24bcc8190bb6) (w 0x16e42d5497b8506 0x25fe2c1876c92fb 0x1b224c0c93b06e5 0x260e37586c98e5e)) (q (w 0x1ca436f49858806 0x26262dc85f8930f 0x100c4c5c6cd0cd1 0x263e144837c931b) (w 0x67a4c8c98d033d 0x1a2634486350cd2 0x1b24c9c2cb05d1 0x1754422499582de))) (q (q (w 0xcac3c9499790fa 0xcac3c54999865a 0xcac408499b901a 0x22cc0cf499d8f1e) (w 0x25564aa83049167 0x257c190499f90f6 0x524afc6210426 0xb3407949a18f2a)) (q (w 0x269627b818c9347 0x269e3c2814d10a1 0x26a628f85250b51 0x7a2344c6890499) (w 0xeec29e41e98376 0x212a4d5c5910b1e 0x26be2ef89ad8bb2 0x26c6406814b0f15)))) (q (q (q (w 0x26ce19f82a10639 0x26d629085250bf5 0x26de08582ab05d5 0x26e61dc83bf0b25) (w 0x160c4ddc6350e15 0x21b42718850937b 0x8fc2a849bf8f0a 0xfcc2b949c18462)) (q (w 0x9ac1ba43f38a46 0x271649383709387 0x19bc4e3c7210c49 0x16424e4c1c9000e) (w 0x229c1b949cb84ca 0x9ac19688a78496 0x189c3128006939b 0xbd417b87708c4b))) (q (q (w 0x79e0dd81e68c4f 0x145a31cc6390d39 0x1c9228bc1c10a3e 0x1a42aa469d9186) (w 0xeec21249cf80ce 0x15524e8c58f0b22 0x153a4e9c06300ca 0x18d435449d58abe)) (q (w 0x275e23085008c6b 0x185231ac6350e15 0x13c44a7470b8abe 0x172a4a7c4cf09e3) (w 0x8dc12f49d988ba 0xd4c30c49db8462 0xa7614e830e93bb 0x186a4efc4590885))))) (q (q (q (q (w 0x118430d49e18aae 0x1ac439086d293c7 0x1b1639086c48da7 0x27963ee826b0e95) (w 0x27924f3c24504da 0xbe441449e58f9e 0x27a621c84d685f3 0x27ae0188035090d)) (q (w 0x16324f6c45b0729 0x155c4e5453d8a7a 0x27be2ab85509397 0x27c629685b10bf1) (w 0x1a324f9c52d0bfd 0x1d5c00a468d9196 0x1c4e386b08eaf 0xa6c4e446b1870e))) (q (q (w 0xab41774297852e 0x232e29685fa8537 0x7224e3c2ad0645 0x8dc1bd4935926a) (w 0x117430a49f586fe 0x27e631c830e93ef 0x141249bc9370a21 0x1c3a281c503071e)) (q (w 0xab417545058dea 0x27f621c848093f7 0x27fe27a83cd09a5 0x16a2472c4a311c9) (w 0xecc2404a0188c2 0x45c00a4a03890e 0x8b449a4a05822a 0xbf4180845307ce)))) (q (q (q (w 0x5e40bd86090c16 0x1a9432d872506e2 0x282645f8510940f 0x51426c8a0b8336) (w 0x10e428489e9099e 0x135c1f584d0941b 0x284607e819a941f 0xbaa509c2ad0b5d)) (q (w 0x1ca43324a158546 0xf1c1e486b0942f 0xcec0a68a069433 0x286e4978310940f) (w 0x1852508c14b1422 0xcec1b84a1d847e 0xb3c2d285ca943f 0xa41db80429443))) (q (q (w 0x288e0d2837a876f 0x1b7a512c32d0ff9 0x12ec4568a17942e 0xb4c18e4a2782b2) (w 0x22fc28a4a29859e 0x1044516c19d1457 0x52c0cd4a2f8116 0x2dc01180429463)) (q (w 0x24b42884a338176 0x153251bc4b9146b 0x14143794a398aca 0x1bce15685aa8a0b) (w 0x145451dc98307fd 0x1f2c2f087da947b 0x2906515819a947f 0x290e2dd84a10bf9))))))) (q (q (q (q (q (q (w 0x1f2a522c40f0af9 0x8644e34a478bc2 0x1f842e987da9493 0x1452526ca431497) (w 0x177c3e94a4f8816 0x29363ed8a4d14a3 0x1f82529ca510fb5 0x1bb42884a558ba6)) (q (w 0x29661d0848294af 0xe1a52dc3431445 0x297620486bb8d76 0x144a52fc9270c15) (w 0xe8423f4a61880e 0x299645f819a94c7 0x299e37b86ad143d 0x29a623f80330901))) (q (q (w 0xc3a533ca670a21 0x14142874a6b8662 0x12242ff4a6d8afa 0x15f42878a6f8a5a) (w 0x29a45314a71881e 0x3d40ac8a4094c7 0x1f3423f84870912 0x12244658a6c94e7)) (q (w 0x29b620785809197 0x1ca4376870914e1 0x16c42e786050e4e 0x29c63ec87e30b52) (w 0x2954465c8cb0bf9 0xa9453885a3081e 0x1f6c3ee8557147e 0x15943f184df0ac2)))) (q (q (q (w 0x29c63ec8a4d072a 0x14b429785ff0fc1 0x103c287857d0912 0x1c9c39486ed0e12) (w 0x29c42d685b10c0a 0x1f6c3ee855709be 0xe542b287e30ac2 0x7a2538c7d9149a)) (q (w 0x29d617482eb0062 0x2942538ca710fad 0x1f542678a778a12 0x1f6c1fb83ed14e2) (w 0x29363ec8a4d072a 0x143a465c5a51195 0xba44b386ed0912 0x16c430287270e52))) (q (q (w 0x14fc20788cb0b56 0x14fe3ee8a4d0aae 0x188a393c92d0a25 0x1f8c26f8a3f0a7e) (w 0x294229fc5650ad2 0x14fc465c395086a 0x29543ed8a4d0fb2 0x232a29fc7d70fb6)) (q (w 0x29343ec853f0ac2 0x10e4528453f8fb6 0x1f6c526853f0faa 0x17f42d282ea8a7f) (w 0x1f843e5847b08e6 0x177c2e985e10fa6 0x14fe29f87db149a 0x16aa465c0d905d5))))) (q (q (q (q (w 0xe1a51fc5bd054a 0xcc17646b58d6a 0xab453983a1006a 0x103c2d787db148e) (w 0x51452040338fba 0x29cc2438a4901ea 0x12243ca83a1002a 0x1f6c2f087cb14c6)) (q (w 0x293608b82ec948f 0x1f2c5238a7193d6 0x1f7420787db0bc2 0x29ce0ac87cc948f) (w 0x35c06a83231482 0x2c1d0848701ea 0x298c2078489148e 0xce01987dd0a96))) (q (q (w 0x1542523c5b90c29 0xcc3114a79878a 0x121c07a8a0c8067 0x29c453184890742) (w 0xf343ed85e10f96 0x1f641ca80330faa 0xa5417540338fae 0x1f340ac8313141b)) (q (w 0x1f2c28487d513f6 0x29ee0fe87db0bc2 0x120c1d0803505d9 0x1cbc375850f0912) (w 0x17843e58a7b0d2e 0x1f543eb84df0fb6 0x259c17446978a12 0x17f410885a314f7)))) (q (q (q (w 0x154434b8479140a 0x188429f87950a9a 0x1f2c3ee87d7081e 0x120a53ec7db0bc2) (w 0x143c44c8489072e 0x1cbc39486eb0d96 0x56425d86dd0dbe 0xf4450289fb0f9a)) (q (w 0x1e5426f8a7d078a 0x1f5c20785090faa 0x1f6c2f087cb0fba 0x7f4462830c8d97) (w 0x12242a887cd0a1e 0xfac1928295055a 0x185c2d685fd09b2 0x1b2c3f185b9148e))) (q (q (w 0x1f6c29f85e10f96 0x1f743eb840f0c42 0x29443ec83950066 0x16c430440338fb6) (w 0x16f415285ac8d97 0x1b7e0ac84ba8dbb 0x133a35cc6b9070d 0xb3c2e7472f879a)) (q (w 0x2952462c5a90b5e 0x1642019c7db0066 0x15d43114a7d883e 0x752540c03314ff) (w 0x185c1f582cb1382 0x15d42dc8a470b5a 0x3d4336819e9507 0x260c289466d8d5e)))))) (q (q (q (q (q (w 0x10440458a858802 0x154439b83c5150f 0x16440ea822f0516 0x2a262ba87d90f2a) (w 0x28140cc821914e5 0x1cdc34b808b01ea 0x101c1f4841f0aa2 0x17843e586dd1512)) (q (w 0x2a0c3f184df0aea 0x1f6429f83950066 0x142c54087db0f2a 0x295454084b30fae) (w 0x8bc2c846978fb6 0x15d453b86229503 0x1b4e36983869507 0xcc34b8a830fa9))) (q (q (w 0x261428a40338fb6 0x26162508a628d2f 0x1b8a541c4ab0bf9 0x261452946e38dea) (w 0x5a426b49858066 0xce52180329513 0xcc259850b1309 0xcc53b87d48067)) (q (w 0x14f2019c7db130a 0x1ac1ea49858aea 0x295253bc54f0a9a 0x100a019c7db0066) (w 0x8c410d4a558d9e 0x1a743044a8b862a 0x2a36045819c8d3b 0xbac502821114f5)))) (q (q (q (w 0x174c2f087e10f96 0xba23cac7db0f2a 0x672502c2eb0062 0x2a3e0458a7b931a) (w 0xada4d1c0d31345 0x14942e542b7837e 0x173629285cc8b97 0x86a15ac1bf0569)) (q (w 0x6ec0f5421b837a 0x172629285c883d7 0x173a159c1bf0565 0x148429d45cf8a4a) (w 0x15ce29185729523 0x27924f4c50913d1 0x14944ec49e586d6 0x28862928a2093b3))) (q (q (w 0x80a545c1bf1515 0x6ec47e4203836e 0x16de28e85b691fb 0xf2a1cec3810739) (w 0x6dc10243cb8706 0x14de28c8536840b 0xa7a2dac51d0b69 0x146c2ad429f8372)) (q (w 0x10c61c284308ab7 0x24120f1c1b503c5 0x6e434749058aee 0x1a3e3e1899e8373) (w 0x1a4cfc3831431 0x18c4003462f8c5e 0x18a631480068c63 0x1a315c62b000d))))) (q (q (q (q (w 0x193406640078c5a 0x18b633781c8819b 0x722326c6710391 0x19d40e4466f8ce6) (w 0x72633b81c88ce3 0xe1a339c6b3070d 0x1b0c1d743878d6e 0x179638d85e4875f)) (q (w 0x195232ec7290cb9 0x1c7c06646558e3e 0x191e3868646819b 0x192a32fc6f50cbd) (w 0x1abc32b464b8d5e 0x198635786608caf 0x193a33ac7210d79 0x1c8433d464f8e42))) (q (q (w 0x19ee390867e8cef 0x1932314c7230c51 0x1c8c339464d8e46 0x18fe38c863e8ce7) (w 0x19ba315c7190c55 0x1c6435a466f8e32 0x1e38280068cff 0xe1a338c7050ce1)) (q (w 0x1ba432043878e0a 0x191637486448c83 0x1ae2317c6e90c5d 0x1a8c34946af8dd2) (w 0x1a8635186a08d27 0x52318c6a30c61 0x73400a41bb8376 0x7060e08014839b)))) (q (q (q (w 0x520d9c1b30029 0x6fc00a41bd837a 0x72e0e58014837f 0x52351c7a30029) (w 0x1ee400a46b38f66 0x1ade3e080148d6b 0x5235cc7bd0029 0x1f1400a46bd8eee)) (q (w 0x5639a80148d87 0x752006c00d03a9 0x4c0ea40118022 0x75622c8a208027) (w 0x29aa374c699061d 0x340df46f5829e 0xfdc2c847058022 0x1c660eb82ec8e1b))) (q (q (w 0x2802374c6e90cc9 0x11642d7471b88ae 0x262c0ce471f8b56 0x18c2391c4050e43) (w 0x1ca60cf81050202 0x160239ac3390c65 0x36422047779376 0x110606f84408f47)) (q (w 0x44009800d1341 0x1ee621385ac8f67 0x7f451447bd852a 0x1c8639084008f83) (w 0x186a3e2c08b0826 0x45c4d04a01868a 0x25443044a19822a 0x29ae217899e9443)))))))) (q (q (q (q (q (q (q (w 0x199231dc63b0c09 0x285c25c4a219442 0x2a5644f83709527 0x15ca54bc5570a99) (w 0x3d42424a99846a 0x2a7601681ba9537 0x1c0e2ad86af0e05 0x8dc1494a9f8456)) (q (w 0xdf2550c37f06f6 0x1bd2551c2890682 0x138c2cf85990d3a 0x1bd62e186148d3b) (w 0x160a552c5b10bf9 0x12e2553c3750c6a 0x232a554c14d09c6 0xb4c30d48cb81be))) (q (q (w 0xbe01784869557 0x10c23d9c7d90f65 0x13f41ca46d38da6 0x116c4fb4aad89f6) (w 0x2abe239862293ef 0xc7a380c7010ab5 0x109c25c4ab1859e 0x2ad6146837c9567)) (q (w 0x2ade1da83b10b19 0x2ae62c883bb0b1d 0x16a255dc28d0b25 0x72255ec5bf086a) (w 0x1b9c2774abf8602 0xf342a644ef8cfe 0x1441e5467f8ac2 0x242a028c40307fe)))) (q (q (q (w 0x18cc37e46e78aea 0x182448a85108dfb 0xdc448e85109217 0x5a41e984d29583) (w 0x5a41e984d49587 0x2b1e1e28400958b 0xd141904ac9810e 0x2b3619589369597)) (q (w 0x15d42af88d90e15 0x2b3e55b847e91b3 0x1b9a568c9250335 0x2b3c569c3b9077e) (w 0x27a2567c5750abe 0x168430b4ad587a6 0x8640b0832095af 0x2b5e56b8a7695b3))) (q (q (w 0x13442d681450f69 0x138e2718a0695b7 0xd04503c20f0641 0x2b7e15682e895bb) (w 0xe52549ca930335 0xdfa570c4f709e6 0xfdc54c4ae3851a 0x17ea54cc54d0aaa)) (q (w 0x1a041014ae58b62 0x1b144ac4ae78cde 0xe7c2424ae980a2 0x2bb6146859095d7) (w 0x17f2577c56b0c29 0xf341ca4af18912 0x2bd629c839495e7 0x2bde25284a10729))))) (q (q (q (q (w 0x2be625684ab0729 0x226a57dc5d90fb5 0x17fa44dc45b07e2 0x17342fe4afd8a72) (w 0x294090819e95ff 0x2c0619683708243 0x17ea581c32d06e5 0xf3451c4b058b8a)) (q (w 0x159c1a6861a9473 0x17141a48618960f 0x186c18c85529613 0x27fe1e689ff0aca) (w 0x2c2e19080db0569 0x27fe51c862113fd 0x15f251cc3c5152d 0x1bc44dd860513e2))) (q (q (w 0x17f24f8c6ed12a2 0xd2c5034a978b8e 0xd1c150831e961b 0x2c4616985cc961f) (w 0x159c589c35d0c35 0x10ae2158a6a962b 0x1f7a535c32d126d 0x15d429d4afb95f6)) (q (w 0x1f6c2ef87d3155e 0x2abe1df80330fb2 0x11d417585a50bf5 0x17843e584a50066) (w 0x2abc3ed85df0fa6 0x1eca58bcafb1496 0x11ec50c86dd0422 0xcc1da84829633)))) (q (q (q (w 0x2c6c2d382ea9637 0x164258cc6231632 0x292450c4b1d880e 0x5140ac8b1b0f9a) (w 0x1c9c25b84bb084e 0xcc1da847e8f9b 0x1f3620787cc9433 0x154258dc5bd0bf9)) (q (w 0x2c661e2854d1632 0xa2c39b47cd8f9a 0x1cde20384110b22 0x1cdc58c8727096d) (w 0x14e43d98033084e 0xce58d87cd0fba 0x1f7420789f10a25 0xcc2ab853f0a72))) (q (q (w 0x17843e587e309be 0x1e544e340338fb6 0x1f6c2f087cb055a 0x1c9c25c814514e6) (w 0x1f742078a19084e 0x2c5c01986210aea 0x292c57d87e309be 0x1822019c7db14a2)) (q (w 0x83c18e44b7938a 0x17fa39bc2ad0a7f 0xce58b8a4b0066 0x294c21c85091431) (w 0x1ece21f85ae8f2b 0xcc3ea87950bfd 0x2bec3eb8a4b162e 0x16e455785fa8067)))))) (q (q (q (q (q (w 0x291a3cac5b90bfa 0x1e5401947cd89e2 0x1652019ca4b15f6 0x133a3cac56f0516) (w 0x291a3eac3f707da 0x3d424347d789ea 0x14243ea8af68fb7 0xab418f47d58872)) (q (w 0x16f415385ac8fbb 0x2bdc3ea87d68fc7 0x185c1a785008fab 0x185a3ebc5b9148e) (w 0x15ac52349c58ada 0x11042d549f1872a 0xd041bc44418b52 0x292e1568a749433))) (q (q (w 0x17f2528c2350435 0x11641ca4a538b86 0x2abe2b3861694e7 0x164213ac2750c65) (w 0xe5257dc5630516 0x1ca237ac4f10dea 0xc7a394c19d0292 0x160258bc2cf05a6)) (q (w 0x182258cc5130a0a 0xe2c28045b38b66 0x9cc13b8632963f 0x672591c3751643) (w 0x41c0cf4b25828a 0x2ca615d81b8964f 0xde429682650afd 0x69c1bd4b2b8bf6)))) (q (q (q (w 0x1abc38a85b4965b 0x2cbe1f589ec8e2b 0x1c52598c34506f5 0x2922164c2c9089e) (w 0x4542404b3382d2 0x16ec2d44b35887a 0xb243024b37886a 0x59c26b42c98c16)) (q (w 0x27dc1ca4b39887e 0x1bda4fbc55f15a6 0xac419148b19162 0xaa615485ac9677) (w 0x15f459ec5050a29 0x2d062478514967f 0x160a5a1c4550889 0x10744718b458a0a))) (q (q (w 0x2d262e285fc968f 0x17325a5c5c50c31 0x2d3e2fd8b4d88ba 0x12e25a8c4ed1215) (w 0x14b42c14b53829e 0xc406c81ba96ab 0x29ae26f8a6a81b3 0xc825abc2170aa1)) (q (w 0x114433c4b598426 0x5e40fa822507c2 0x13b4533422582f6 0xcec27689368cf3) (w 0x2d6e18187fa94cf 0xc8a5aec6f70a25 0x247c5814b5f842a 0xcc4305491f89be))))) (q (q (q (q (w 0x2d8e0fe825e96c3 0x97a52fca5f1605 0x2d9e04a8b65842e 0x2da624e83031581) (w 0x18c25b5c4951269 0x18225b6c15102aa 0x2dbe19a8371058a 0x2dc613382690c59)) (q (w 0x18ba5b9c0f9093d 0x2b325bac15302ae 0xbec1b84b7789c2 0x9a40e44b79864e) (w 0x443cc4b7b84ce 0x18ca5bec7f30026 0x5941904b7f8602 0x1aec13882749703))) (q (q (w 0x9d62708a3684e3 0x16a25bec00d16f9 0x1b25c1c45d08aa 0x9fc12f4b85842e) (w 0x2e261658618970f 0x2e2e26980dd099d 0xf525c6c4550f45 0x2e3e2aa854f07da)) (q (w 0x2df25c8c9830801 0xd441bd4b7d8fe6 0xede1db80b29727 0x2e561aa835116f9) (w 0x2e5e0c880d10329 0x1eca5ccc3bf0729 0x16aa3d9c79911ea 0x2df25cdc2a70b7a)))) (q (q (q (w 0xc725cec341067e 0x6725cfc32101b6 0x12a43b24ba1829a 0x9325d1c2f512a6) (w 0xfa4212468d8d1a 0x8dc1658368974b 0x2ea606b81be974f 0x121c24083b30741)) (q (w 0x16ba5d6c43b1757 0xb3c2d74baf8872 0x27225d8c4390b52 0xacc2d74bb38442) (w 0x97a5dac4391762 0x6ec1314bb78aee 0x2e8c3f74bb9837a 0x2eee1fb85729747))) (q (q (w 0x29462aa8a510a99 0x27225dec1e905d9 0x14020edc1e103b6 0x186430b8bbf87ee) (w 0x27be1e289ee9783 0x18b25e1c9b510f9 0x12242fc4bc58cf6 0x2f261448a18978f)) (q (w 0x2f2e1df83b50909 0x2f36315864300e5 0x154a308c6111621 0x8fc2b94b1187ee) (w 0x2f461358b02979f 0x27225e9c1df10c9 0x1632037c06f00e2 0x2e642fd40718a72))))))) (q (q (q (q (q (q (w 0x2f5615981d31733 0xb2c2a983150565 0x159430a861707d6 0x131418a855297af) (w 0x2e62262c6150c2e 0x16ac2d480df17ae 0x1f5a5cccb830b72 0x74c29182b3098a)) (q (w 0x37c5eb8b831732 0x17f42dc85ab0b52 0xfb42aa44c58b72 0x177c41143ed8a9e) (w 0x220a5ccc8190faf 0x2f664248bd78bbe 0x2f6e41185e10fcd 0x1fbc5eec5e110c9))) (q (q (w 0xe6e1cd840297bf 0x160a5f0c40f0b05 0x17844414be38826 0xefc5484be58fee) (w 0x2cfe2078b3e97cf 0x2e462078b910a29 0x2fa62ef85e10fd5 0x2fa442385e30fe9)) (q (w 0x2fae5f385fa97d3 0x2fb6407814b0f19 0x22ca5f7c4ed0a21 0x148c3824bf181f6) (w 0x15342aa8b9b041e 0x110433f84c917aa 0x2fac53f857508e6 0x16ac2d480df1706)))) (q (q (q (w 0x15d42b1854e8883 0x110622085fc9737 0x2f5644485e10ff9 0x21025f5c40f0801) (w 0x2f3c1904bf38bbe 0x98a5e7c3ed0a9e 0x209a5fac579042e 0x1ada5fbc74d0502)) (q (w 0x2fe643c8011001a 0x2fe25fdc27b0019 0x9ec3824bfd84f6 0x44006879c97ff) (w 0x6ec12e4c019016 0x300e008800d037a 0x97c12e80611539 0x30060098c00953b))) (q (q (w 0x300a602cb9f1539 0x30141904c038026 0x172a603c207180b 0x302630d861708c2) (w 0x153a605c0130f41 0x446054c0d8476 0xbba605c821001a 0x972607c1e5021e)) (q (w 0x8c418f4c118aee 0x278c2e54c138646 0x3056105826293c7 0x1e4a2e4c9e30b91) (w 0x1d4a4f1c4df09c2 0x1d8a60bc791093a 0x1dea60cc85d093a 0x2eaa60dc80709c2))))) (q (q (q (q (w 0x7941774c1d887a 0x30862088514983f 0x13b442f4c238912 0x185a612c9e30f06) (w 0x1944f44c278b72 0x30ae19f837a9853 0x1ee2468c57911a1 0x30944df47b98b62)) (q (w 0xac0188260937f 0xbb41748ba90c42 0xfc42788500985b 0x2e6a617c461155a) (w 0x4c28b8c318416 0x14ea619c2af0546 0x30d62fd85fd077e 0x11741c5853b0bfd))) (q (q (w 0x134a29dcc350b9a 0xea61bc3d302c6 0x109200dc3ad0036 0x19c18f403b871e) (w 0x30e616782d31452 0x145a61dc40f0a25 0xfc09d4c3d8b46 0x2e061a78b808277)) (q (w 0x1c2a61fc34506f1 0x186a385c55f1556 0x1642555c617185e 0x8bc2a84c2f8aea) (w 0x15d455c4c418b22 0x29e653c84009887 0x311625d83c51381 0x185a623c06902d5)))) (q (q (q (w 0x185a624c5c50692 0x10841ca4c4b8abe 0x31360b284d08843 0x932627c35b0c31) (w 0x136430d4c519246 0x3156034817298a7 0xd8e1b181cf06c9 0xd96431848f1785)) (q (w 0x124e24784930ec9 0x124c3b8849110d5 0x210424e87608927 0x316606f82b698af) (w 0x2eda62dc2cf0b4a 0x162e1dd8a910b16 0x124e2498c571099 0x2d25dbc2cf05d1))) (q (q (w 0xed45314c578786 0x15e43114c5d88fe 0x9ec1ab837898bf 0x318e031825c98c3) (w 0xbb417480d7056d 0x109c3718b5298cb 0x240e10b890298cf 0x212631cc6304c1)) (q (w 0x186c02d8c6987f6 0x17fa635c18f032a 0x124a636c47f076a 0x17e2637c4890bfe) (w 0x14941c98521095e 0x13444df4c71871a 0x27842c04c7389b2 0x31d62b2861a93c3)))))) (q (q (q (q (q (w 0x1fd263bc40f0fed 0x171c1ca4c798bbe 0x31ee1438b7c8b8f 0xb5a63ec0ed0285) (w 0x182407182950b62 0x1a644a88179061e 0x28b263fc3310cba 0x1452640c093081e)) (q (w 0x24c5c84c83881e 0x24861958920990b 0x12ba63ecaf918f9 0x2e32643c389071e) (w 0x11843084c8988ea 0x22ee28488ba8c23 0x25c233fc5750cfd 0x7c400d49718af2))) (q (q (w 0x7c620f87948037 0x307a382c0130e09 0xdac5d14795822e 0x307e3108baa9747) (w 0x31b2481c5791205 0x26a44624c6d894a 0x1b4e1c286d2918b 0x30d238ac51d0e29)) (q (w 0x74c63e4c35936a 0x76e0da81da98fb 0x26e04d80090139 0x1a7204ec4f513fd) (w 0x202c600469d8662 0x1c7c2e785aa93ff 0xbe015802e9803 0x322e004800b02d5)))) (q (q (q (w 0x24d2646c55f0fed 0x246c2884c8f8456 0x324e1a983789923 0x1cca64ac4110ea1) (w 0xfa41ea4c978822 0x326e2918a769933 0x327e28f8c9d8722 0x328629085230b1d)) (q (w 0x26aa651c3a10909 0x2641304ca58aee 0xac1764ca798c6 0x32ae0338a9c9953) (w 0x86a656c40f10c9 0x32be2a7854d00d6 0x3c237ec6fd0a6d 0x7940dd4cb188c6))) (q (q (w 0x32d616985fa9967 0xbaa65bc4130e89 0x30d265cc5fb059e 0xfb42b94cbb8b7a) (w 0x4c5dc4cbd8a9e 0x9ec5fd80111773 0x4400986c2997f 0x330e43e8cc1801a)) (q (w 0x3042662c0d502d9 0xf0c0214cc78416 0xd0419f8c029993 0x332e06a831e9807) (w 0x186a666c11305d5 0x14243114ccf8ada 0x15b42e489c499a3 0x334e11a831c8b93))))) (q (q (q (q (w 0x3400880130381 0xa843824cd58a3e 0x336613d8a1899af 0x5b2338c6710d3d) (w 0x1a7e5cf832100d2 0x18c266dc43914d1 0x18c266ec149028e 0x338635d8cdf81f2)) (q (w 0x153a671c66102f1 0xf4c5444ce58a2e 0x15dc142825e99cf 0x33ae1a58cd699d3) (w 0x98a676c3230642 0x145c2a94097812e 0x33c61438cd699df 0xc8a679c2ad0639))) (q (q (w 0x33de1758cf581aa 0xab456f803105d5 0x33ee66b82ea99f3 0x2c8435d4cfd8062) (w 0x121c1d989ec99ff 0xecc25849ed8902 0x340e192831c9a03 0x17f2682c4c70d3d)) (q (w 0xfdc6774d0788b6 0x342e6828cee9a13 0x32a2686c10f027d 0xee42ff4ca9805a) (w 0xa842e643bb8776 0xaac67b4d0f855a 0x3446155831c99ef 0x274a689c5790aa9)))) (q (q (q (w 0x32f2468c8d10af2 0x4541754c0d981a 0x12e43dc86089a2b 0x144448a85b28f73) (w 0x2d3e5a785fe922b 0x2d342e6845914d1 0x34661a4831e9a2f 0x1ae033806b13d1)) (q (w 0x1d5a49dc93b06dd 0x343b480110026 0x11c40cf47578ed2 0x287650e86189a37) (w 0x7e41d6848b1269 0x145428983e50452 0x28c052837306ea 0x227432386a50dd6))) (q (q (w 0x149c5f141f98cd2 0x5643348a8f1376 0x8a6045841311d6 0xeb6009800d0379) (w 0x1092209ccd51801 0x30062c785930ad6 0xe542b58aab0b21 0x43c0d54d1d8b86)) (q (w 0x52c3c14d1f85da 0x348e0ce88eb1a43 0x4400681bd13a9 0x14942e28cd50026) (w 0x15d41bc82891896 0x2b962968ae49897 0x6f44eac57513a9 0x4c008800d19aa))))))))) (q (q (q (q (q (q (q (q (w 0xd4c1ab85e71786 0x16e42fd4c4b9896 0x34860ac8d209a4b 0x185a693c3450639) (w 0x17844424d29868a 0x4c00687ae9a57 0x5343bd4d2d8022 0x1d6c07e88029a5f)) (q (w 0x92c46f88ea9a63 0x34d600880149a67 0x92a696c8631a59 0x3435a4d3792da) (w 0x21c469cc0110026 0x34f61a9837a9a77 0x1a225fcc01317f1 0x203407d808903be))) (q (q (w 0x134269fc75b0e76 0x142421c8a0f13da 0xed41df88ba9a83 0xec41dc88ba9a87) (w 0x350c5978c5c9a8b 0x10e428484d113d2 0x30ec04988c09a87 0x352604984049a8f)) (q (w 0x934124804f1765 0x35361a687369a97 0x15426a7c26d06e5 0xbd41b84d51879a) (w 0x355667e82ec9aa7 0x177c3f781171081 0x14c1014d578bc2 0x15ca101c30d061e)))) (q (q (q (w 0x7cc29b4d5987f6 0x4440de41f38a52 0x332c0dd4d5b821a 0xbac01882d31872) (w 0x29d2018c2cf05d2 0x24c3444d5d859e 0x21a42de886a9abf 0x35743f785dd0bae)) (q (w 0x358e50b8aa89ac3 0xa7c2da86930e2d 0x16c457842bf857e 0x17e2349c6090a22) (w 0x20926b2c5250a42 0x2da3e7c9e70f9e 0xa041be42918522 0x359e15685ac93cf))) (q (q (w 0x6726b4c28706f9 0x18b26b5c1590112 0xc0c1b84d6d8ab2 0x1cd619a87349adf) (w 0x1c5a6b8c6c917d5 0x13c10247179642 0x13a427286ba809f 0x35d622787149ae7)) (q (w 0x139416287170b69 0x246c4a885130c0e 0x1c262be870f0e12 0x93238bc3d30aa9) (w 0x293a027c249009e 0x5a448c4a4f8932 0x35e624a86ae9aef 0x21c6bdc3c517d5))))) (q (q (q (q (w 0x35fe07a819a9afb 0x211a4b1c21912c5 0x43c09e4d818bc2 0x15761f1855c9b07) (w 0x2faa6c2c4df0a25 0x1e0251cca451472 0x24c0ce4d8789da 0x1cac2f88c909b13)) (q (w 0x1c0a648c609096e 0x254448d8607149e 0x2b026c5c6a70d56 0x17ae64885eb0bd2) (w 0x1892560cd810fd5 0x19bc3804c9182aa 0x36060a587808e03 0x272e30589cb06e5))) (q (q (w 0x35426c6c27f0f4d 0x1a041014d518ac2 0x261c3dc466f8cde 0xd543d3468192a2) (w 0xc440438b628f73 0xd445114b63833a 0x36463758c3a9b1f 0x6a41bf4d93913a)) (q (w 0x233c31c8b629b2b 0x1ee61a887b896c7 0xc440d0c92f0341 0x366620e8d849b2f) (w 0x1ac26cdc1030c49 0x114c05f801d0752 0x144c30483e10092 0x5e40ce819b0a22)))) (q (q (q (w 0x18dc48d872502f6 0xc3c34d88c30cbe 0x126198814b09da 0x2fe0ac84df15a1) (w 0x1e9a229c2cb12f5 0x2ab232fc35b06ba 0x36762b6861b1572 0x1604289855718a5)) (q (w 0x1aa435589bb1236 0x17f42b28af898a7 0x368624a86ba9b3f 0x13c26d1c4d90e15) (w 0xb40f54da59572 0x36a625f85ac9b4f 0x6726d5cda704b9 0x134c41f4dad913a))) (q (q (w 0x2d4a6d7c14502b2 0x52c1874db189c2 0x27e64fc86f69b67 0xc3a6dac5b90c31) (w 0x16426dbc37105b6 0x107c53b4db994c2 0x26e41fb83949b77 0xb740cf49b98b22)) (q (w 0x32460a88c909b7b 0xa5a6cdc0ff1b35 0x7fc10081dd03b2 0xa5e26f860883bb) (w 0x30ba6dfc0df0565 0x116c4dc4dc18abe 0x9ac044893a9373 0x370e46f824a9277)))))) (q (q (q (q (q (w 0x371626f81590d01 0x66c0cf809116d9 0x37262e8884a9b8f 0x372e42585d11099) (w 0x37160ac87b51b89 0x14542d8852d178d 0x26ec48d8607148a 0x1a9c35486ab12a2)) (q (w 0xa142c84bc7881e 0x101c20885570e82 0x30ec289860b1092 0x1aac48d86a712a2) (w 0x15442038ac89b9b 0x158c105859104be 0x308c58d4ac984fe 0x308e14287a70e82))) (q (q (w 0x181c3d382b90e29 0x101c20585910aae 0x1e9a6e7c5e7105a 0x373c28a84891636) (w 0x1b242cb8ac91846 0x246c35389510d4a 0x373427284e90d56 0x14c42938ae89593)) (q (w 0x97c6be855095d3 0x82c4b38c2c9847 0x35f631089031846 0xeac57483870bc9) (w 0x12246be82650b06 0x103c5e385150aae 0x210c4168ac91092 0x12cc2cb85e705b2)))) (q (q (q (w 0x1aa44dd86a50d92 0x139427486ab1236 0x2db22f2c6211b9a 0x126c6b98dc701f2) (w 0xcb42f283709593 0x2b044748803109e 0x2b02574cc5f1082 0x10dc36e45e58bca)) (q (w 0x158429c83950f4e 0x21142c885930ac6 0x373610585509b8f 0x161c1ca87a7079a) (w 0x2c6c2fe85ff0b76 0x19ba2c3c3bb108a 0x182c5b782270372 0x142337cb03065a))) (q (q (w 0x1bfc1cc80518d8a 0x156e113855b0e06 0x16d41cc80510e25 0x156c30382c50e2a) (w 0x54433784e909ca 0x18e45b186c912a2 0x145437b86eb0dda 0x371c20385870912)) (q (w 0xb643d28843105a 0x2b0412285970bce 0x211c0fa84b30c42 0x2c0c1328ae90af6) (w 0x213c1968c5f0bca 0x14647488031082 0x156e33986d9093d 0x233c5b183a31592))))) (q (q (q (q (w 0x155c6be86d11522 0x12242ff852d0e12 0x144c28a84e909ca 0x179c3d28843105a) (w 0x2ba43108ac10b2e 0x317c2f28b0304ca 0x200c427832d11d2 0x21040288849081e)) (q (w 0x308c10587a68b0f 0x2b9430345b58c42 0x25442da8557148a 0x1bc437686c91376) (w 0x2c0c13285870dd6 0x213c1968c5f0bca 0x32ec42488031082 0x317c28588e900a2))) (q (q (w 0x8bc11d855080a3 0x112c06582be8b0f 0x254418784b90c12 0x23ac3328699130e) (w 0x2bd22dac4df02b2 0x17962c885930ade 0x1794210c41f0841 0x30ec26c8dae8cdf)) (q (w 0x1b2448d819d1af6 0xdcc35286ab113a 0x24c53f884904da 0x213c19680510fa6) (w 0x932362c8031082 0x3d445e86ff8e32 0x1c261b989130d4a 0x1443e9809304ca)))) (q (q (q (w 0x200c560884f065a 0x54407c862e8e2b 0x6740cf81c902aa 0x1bdc35688cf16f2) (w 0x122425585150ec2 0x107c1ca85bb0bfa 0x9ac13482670e82 0x371c20383bb0e12)) (q (w 0x1e944228843105a 0x1f4c04985b5107e 0x23a42f3859700a2 0xb64420884f065a) (w 0x1b1431088031582 0x35ec2a845b58e2a 0x2f1c0fe86c90aae 0x9b41b988a70d4a))) (q (q (w 0x1b1431085b51092 0x210402887d30126 0x23a4401884f065a 0x182c2ab8db880a3) (w 0x1a9c35589511236 0x1b161528a748b6b 0x2ca238ac28b0f4d 0x326188830d0192)) (q (w 0x182420584091ae9 0x2b26289851116de 0xf2c1cc840b07fd 0x211a572c6c70d76) (w 0x3d44564ae9935e 0x1460288ae895eb 0x20625b1c07d016d 0xb3c29d405180a2))))))) (q (q (q (q (q (q (w 0x9fc652453b986a 0x12fc22b87a2978f 0xa942e085ad05d6 0x2afe55f83748f47) (w 0x1e9c38587a31b91 0x211453f855f178e 0x30b25e3c84d1582 0x2f1c4244c2398c6)) (q (w 0x329655c8aaa978f 0x1e025e3cbc700a1 0x13645568489159a 0x171438585390bfa) (w 0x21141328d8d160a 0x19fc37a4acd9006 0x13844b0883f0a2e 0x3d45208ad10912))) (q (q (w 0x1e04619814b05d6 0x2aac0f2865f1232 0x240c55c8407185a 0x29fc2af8acd1b82) (w 0x21245608803108a 0x14440c8841178e 0x25845f38d248cbf 0x211c2bd89af0deb)) (q (w 0x36d41df8aac959b 0x17f25e3c9611a4a 0x2c142e28a91077e 0x197c56688e8960b) (w 0x258232fc0510fa6 0xc9426c89370912 0x26bc2af8c27148e 0x294c1ca4acd908e)))) (q (q (q (w 0x2ae43a0841f13ee 0x2b34132826b1b82 0x2b3642088450abe 0x15fc26c8557148d) (w 0x3494244852d126e 0x17645f3c84b12c2 0x1aa44dd8849108e 0x9b4420832506e6)) (q (w 0x14432f8acd1092 0x2f9a616c8e91032 0xdcc35485d91376 0x1e045e389ac97cf) (w 0x21145f389ad8656 0x9b442388411006 0x23a46168acd1092 0x197e32f881900a2))) (q (q (w 0x23a45f383251359 0x1f4c424884704da 0x200c42285790aea 0x197c02888191082) (w 0x1f4e04988ea8cbf 0x67c0eb80f505d9 0x2b360768360935b 0xf9c025822d1799)) (q (w 0xc4430580f701f2 0x18e44a88a3102f6 0x1bdc37688cf0cc2 0x29d2025c14b0662) (w 0xbdc1b8422d8506 0x22421f3c82b0ffa 0x2172330c5d50bb6 0x4fa5e6c89509be))))) (q (q (q (q (w 0x11942854be7804e 0x30ce6348192985b 0x335a460c8c10a29 0x7940b88ced040e) (w 0x51407a82eb05da 0x5c64db819d033e 0xbb40fe81d7048d 0xc940a280f50642)) (q (w 0x233c1b9819d033e 0x18aa123c6ad128e 0x33b432c87b11066 0x404023821302b6) (w 0x6740cf8171020a 0x5942598175060e 0x22743758c208203 0x9ac12341018202))) (q (q (w 0x40437b8033020b 0x142c208808b0a2a 0x40623285d51052 0x33b20b8c1e51845) (w 0x20a23d8c21302c2 0x1ec436148338baa 0x100a634c1710f63 0x1b442088cbb88d2)) (q (w 0xcc1358089048e 0x31a6247836518d2 0x1ec64db88d70f61 0x1b44208839b110d) (w 0x1ec40198089048e 0xd944148c6904ca 0x23b44db8101091e 0x17543a74101835e)))) (q (q (q (w 0xbba080c10106cb 0x4c00680110376 0x8cc0c942ef99ae 0x144a3d8c34b19da) (w 0x8c41b44c698822 0x24d26bac31f0646 0x19640ad43e187c2 0xf7c305415b8c56)) (q (w 0x18ae1788b7b0d5e 0x21c175831b04bd 0x5140cd819d01ea 0x196610c81bc8637) (w 0x35ee1568cf90646 0x93a6bec20f19ad 0x7f446fc19f11be 0xbac19181d701ea))) (q (q (w 0x18bc5bd4d8d85d2 0x36e611a83209b5f 0xf4c2854dc7847e 0x86419083691382) (w 0x26dc6bd86609b9f 0x217434086649af7 0x6ec07a81690336 0xab456f8cf905d6)) (q (w 0xcec6bd8661028a 0x175444a879109da 0x20ce41989b70346 0x34b2080c10111da) (w 0x2b7e18f83470696 0xbac08782190399 0x35ee4db8d750646 0x21442d9868110d1)))))) (q (q (q (q (q (w 0x19940b48951137e 0x3d4087819b0f5e 0x26dc0a2886d05d6 0x119408089569ba3) (w 0x374e20887388203 0x1bac33289510d25 0x10a43814693913a 0x261c4a884b90c0a)) (q (w 0x199420b841b083a 0x105e26f819b15a2 0x66c20b83390d25 0x11bc532441789be) (w 0x2a4a20dca370a22 0x106e20d846708da 0x100a214c489126d 0x1bac46786c91a36))) (q (q (w 0x11a44c8446f8dee 0x2646237851508da 0x178c39c8dd30116 0xcf26e9c1a31527) (w 0x9fc66b46718ce2 0x224019831b0a76 0xab40a289b5033a 0x37562ed88848637)) (q (w 0x37661568dd78bbe 0x1a8c35985b1082d 0x43c2fe80151252 0x376417580f50266) (w 0x68c183814502c2 0x1ec466b4417936e 0x4d64da85fd026a 0x64a6edc7b10019)))) (q (q (q (w 0x176675832100ba 0x343c0778ddb037e 0x26dc4da82a1026a 0x43c00881bc99d7) (w 0xc7c17583470696 0x26d420b8ceb0646 0x105e6e98101136e 0x24c46eeccf91bad)) (q (w 0x244a6efc9b702c2 0x1744984de18112 0x4d468780ef1bb6 0x1764db89b50542) (w 0xc7c1a3834b0f91 0x374c20b8ddf00ba 0x15a42a8405d8202 0x105e2d18554826b))) (q (q (w 0x374e2f185db0ff1 0x87416181f507c1 0x5e41b9837102f6 0x223a161c32506d2) (w 0x2a74337803304da 0xc941b48373046e 0xf5c1ca4369863a 0xc8411f854e87c3)) (q (w 0x2440ad4ddb841e 0x85404b4ddf811e 0x31e62f18c78812f 0x17fc2d8848916a1) (w 0x2be42fe4b518bf6 0x26dc6ee86bc9bc7 0x3d46ec82ea9bbb 0x13b40a286930336))))) (q (q (q (q (w 0x142c0b48ddd0676 0x4cc58d4ddd88ca 0x37961568d7505d6 0x118c0df803d1a19) (w 0x34364db85fd1a1e 0xbac16981330bf9 0x1e3a6f3cd75063e 0x375a6f4c4ed0bb6)) (q (w 0x224a6eecddd1bca 0x37b61568deb8bb6 0xc7408780671261 0xb0a6f7c9b705d6) (w 0x144c2888447091a 0x1a943758369137e 0x227451481690cba 0x66c2fe89310cca))) (q (q (w 0x3d4099810f0632 0x26dc4da82eb1bde 0x1e4c3e3887f107a 0x37b46ee81af028a) (w 0x37946f542c39bba 0x17463c8ddd0586 0x83c09a405d8202 0xda602e89448587)) (q (w 0x251623282ad12f1 0x58461c87b11815 0x4c408785fd0f42 0x26dc41082eb0266) (w 0xda408081af128a 0x340c34947b180ba 0x5143d0819b00ce 0xbac6f380f5021e)))) (q (q (q (w 0x1df427689b7128a 0xda43d8882b0346 0x378202ec10100ba 0x178c3f7436984d6) (w 0x1eba4a2c05d0f63 0x2b7c1758161021e 0x176c4344979936e 0x1744bc8adf855a)) (q (w 0x18224bcc1af128a 0x16c40b48951137e 0x66c2fe87af0cca 0x3d4099810f028a) (w 0x26dc56f82eb1bce 0x20740d187850676 0x40402e897910da 0xb3c2fe405d928a))) (q (q (w 0x25160d48a928203 0x1d3a216c42d1121 0x25e66348511091e 0x31a63c88c971681) (w 0x13b444a8c951681 0x1d2a4bcc97918d2 0x335a5a0c411081e 0x30e40084c699792)) (q (w 0x144c6348b409a07 0x26d456e8cd69bbb 0x24c5fd80329bc3 0x5a40ce8379002a) (w 0x37840a283170636 0x6a46ee86f7119e 0x37a415089b5136e 0xab46f582ad034a)))))))) (q (q (q (q (q (q (q (w 0x17f468181ba8637 0xba44b28133021e 0x26dc616831b05d6 0xc6e02e8945136a) (w 0x6ea5fdc2ad0cc1 0x51401983230426 0x233c0cf819b0126 0x3d417489790dee)) (q (w 0x5345054ddd85d6 0xbac0878ddc9bc3 0x6a40d2831b17f6 0xc6e02e8945136e) (w 0x340c2fe4de98f62 0x374410c83229bd7 0x43c3d7896b064a 0x37ac43589b705d6))) (q (q (w 0x2594099810f0f5e 0x37a44db8adf05d6 0x1740d2831b10c6 0x6240c0831e80bb) (w 0x37462308d0e8637 0x31e42f38bc31af9 0x1740c081890642 0x335a6becc7917f6)) (q (w 0x141c2f38bc30586 0x31e46e885fd08b6 0x1746be85030982 0x35f45fd8c789afb) (w 0x130c6f388329afb 0x35f418d8503035e 0x2a42419cc7900ba 0x17ec4da84ad18d2)))) (q (q (q (w 0x1746e88bfb0bfa 0x17f25fdc833128a 0x43c6ee89670c22 0xbac174831f0266) (w 0x130c4db8add17f6 0x6940d489450a06 0x1fba419c05d1066 0x1ec24a2c5e315be)) (q (w 0xc6c28184c31af6 0xc6e02e88331afa 0xc7c19f83411a59 0x69428184c3128a) (w 0x17602e88330636 0x116c18dc3bf095d 0x97a3d8c5fd0bf6 0xeec62b483384fa))) (q (q (w 0x189c5ad8758928b 0x189c17c875c92cf 0x189e3d4815a85f3 0x3f456fc093033d) (w 0x2fee6ec8c7896b7 0xeb262bc5d110f9 0x36d415a43ad8022 0xd3c0ae81811612)) (q (w 0x64c2b2808498d3 0xad411a800f01d6 0x1c12042cdb50c36 0x5b26bdcd651692) (w 0x1fda6bec0130022 0xd246964dd184da 0xb7c1264dd9869a 0x18a43284ddd9386))))) (q (q (q (q (w 0xa2c38246518212 0x37a62af888c9bcf 0x2dea3a5c55f0e95 0xd346694deb96ea) (w 0xd24018861699a7 0x37862708de09bdb 0x2c24042c085063d 0x2e0427c834f02ca)) (q (w 0x130c1904def835e 0x37c61a68235143a 0x2c2e0e782351615 0x159c2b28af91af5) (w 0x37ce310805d0a46 0x13d46bd89a915f1 0x309c523834d097e 0x281e1a68a06897f))) (q (q (w 0x13c46fac3cd09a9 0x35ec25689b515f2 0xad40b380df140e 0x142c6f98c49097e) (w 0x12fe310805d08ca 0xc7c2618b090759 0x148c232850b063a 0x183c6f14df399a6)) (q (w 0x17429185651be6 0xc7a6f1c4bf0c42 0x291a6f9c61b0986 0x2fe26d4c5b91b52) (w 0xeb42a74bf990f2 0x374a6fbc62119aa 0x142c25f8de31b52 0x12fe310805d08ca)))) (q (q (q (w 0x144a6dcc34d1b71 0x13640fe8d379a6e 0x37026f1c61b0642 0x32942f24df9880e) (w 0xc844e2822f0b86 0x1796310834d1b72 0x130c652c34d199d 0x12b42784ccf8bca)) (q (w 0x37f65848b491bf7 0x75426ac54709a9 0x59430c831f0c36 0x151e5c084f9069e) (w 0x236a3bbc7770cd1 0x37fe136840f18a6 0x135225fc4bf11d9 0x18646da861b13be))) (q (q (w 0x2e0427c834f02ca 0x23b61368a6c89ab 0x26ec476800d0d71 0x5a40ce8b090cd2) (w 0x26dc4da81450986 0x91c38849df8126 0x29b6049826d11da 0x26d44ef8cd7063d)) (q (w 0x277e2af85670aae 0x4cc1774b818066 0xd341a4860f0bfa 0x2ea2177c9b51702) (w 0x4fc66b810f041a 0x26d457c8395007e 0x13d4230832101e6 0x186c30b8df30986)))))) (q (q (q (q (q (w 0x11944db84d51703 0xf4c2a84df39892 0x160c53785149c03 0x1aa435589bb1236) (w 0x9b4207837314df 0x38163108e009c07 0x44703c1bb05d1 0xd3466b8e09801a)) (q (w 0x26d41778c491be6 0x43c6aa42ef936e 0x258c3d04c49936a 0x35564db85671892) (w 0x382e1a683491815 0xc547024d559aaa 0x31243d081691b1a 0x24c6aa8df3069a))) (q (q (w 0xbbe01989b705de 0x26dc62489630f5d 0x73c2b38b809893 0xbbc6ec89b71892) (w 0x12fc4db84d5035e 0x188402e84650a16 0xab46dc8c0885df 0x2e064ad831f0e0a)) (q (w 0xe441c98501127d 0xf465480b49893 0x172c1c58423037e 0x9042b8823b19e6) (w 0x73c11a8ca519a6 0x355630d8619136e 0x43c536855f0d71 0x186c2ab8d5519f6)))) (q (q (q (w 0x256c4db84c302d2 0xc7c1508b809b73 0x15526dcc0331b72 0xc6418b8a050382) (w 0xc663108169099a 0xab46c6c0931b19 0x36e418c8e0d8cc2 0x26dc310805d0066)) (q (w 0x335c2b38c088633 0x1e845028cf90542 0x382c41089b712c6 0xbbc2a381af0632) (w 0x12fc616862100ba 0x130c0b48d548633 0xb5a4b1c1cf1702 0xa846b082eb0262))) (q (q (w 0xc646ec89631a5a 0xbbc2a381af097e 0xbbe616862100ba 0x11642e685a50a7d) (w 0xf0c02080290906 0x17f448681cf027e 0x66218cc50b0952 0x1ebc00a84df0822)) (q (w 0x3d408889311252 0x5740be850b0632 0x24c0b2834b02c2 0x5f60a28307035e) (w 0x66647685051875 0xfc09f80d101e5 0x118c07943198716 0x2d1461d40d181a2))))) (q (q (q (q (w 0x105c15a44bf881e 0x188418e8b9f0d3e 0x14162c88a90882f 0xc6409f80af015a) (w 0x4340d181cf0c42 0x270411f806902da 0x344310820f082e 0x24342fe81cf0346)) (q (w 0xcc0be850b0952 0x24c349819c815b 0x213c3c0833b09da 0x2b428488411032) (w 0xbbc0a2817d0346 0x137c3a140ad8066 0x2b458640d18ea2 0x9b425f417d835e))) (q (q (w 0x14fe19d86928633 0x1e340498ba1111e 0x268a2a3c31910b2 0x19b437b45cd88c6) (w 0x101c0578513027e 0x20946c98ba0815f 0x151c40d80930efa 0x164461e8dba8a8f)) (q (w 0xcc31085470516 0x12a42fe890d0a5a 0x28845d0466d8346 0x21443c280930676) (w 0x16c4336886d103a 0x142c4df84a90bfa 0x1642336c1a30066 0x2bc42487158e2a)))) (q (q (q (w 0x17f429685cd0632 0x24c0d186210bfe 0x9b43378848815f 0x12242558a6704ca) (w 0x213c3c084ed015e 0x19b428488411032 0x5f40d18d751b8e 0xcc1778621015a)) (q (w 0x34da056c1d1039e 0x2be0198b410f9e 0x9320bec4d90325 0x12ae35288bd05ca) (w 0x101c4248dc70e29 0x6742898c3b028a 0x1a94355889d1236 0x1e042768093143e))) (q (q (w 0x73c3108819109e 0x1e3419d888e8cdb 0x1e340a688588e2b 0x30ec48e88da9253) (w 0x258e2f08748923b 0x144c2088a218e72 0x2ac25a2c89d0dd6 0xeb41914ab1868e)) (q (w 0x5145588b818e0a 0x24c6b28b45033a 0x1c1418e4b458066 0x1c14191417f82fe) (w 0x2ac20bfca2902fe 0x18dc1d6819d028a 0x5fc0fe824b0d16 0x24c5a280d104d6))))))) (q (q (q (q (q (q (w 0xcc25485fd1aca 0x28a62f0882282ff 0x2b4285817f17b5 0x270c6de824c82ff) (w 0x9ac3568947119e 0x2e7e1d2855a968b 0x144c28a83db09ca 0x1b4437b84010806)) (q (w 0x213c3a08411168a 0x20b442188190fd6 0xbbc08e817f0a12 0x2f7c01980930bce) (w 0x37452c417f835e 0x34de0b6800b021a 0x34dc58b87051ae9 0x14b42a385391a06))) (q (q (w 0x12a46b2890d0bfa 0x2b022a3c50b137e 0x2f7c2a3c5470a12 0xbbc056817f0346) (w 0x233c59240ad8066 0x144c0fe86f70642 0x1d3a057cb41015e 0x2c5e208817f8bae)) (q (w 0x144c37b8b4502fd 0x175c3f64b17962e 0x1ff2681c85d164b 0x23ba6aac8950bae) (w 0x10243584d758a12 0x144c0a381490206 0x227448d819d033e 0x1a9435584950932)))) (q (q (q (w 0x287c2768679028f 0x21344a687810126 0x1e9440c87eb109e 0x287a24cc82d1086) (w 0x1e0c17b8679028e 0x217442987a9105e 0x1a943758ac8828f 0x1774332889d12a2)) (q (w 0x20ec3c8833b1742 0x24c0a385d70126 0x1fec19d85ea828f 0x2daa0a3c1470ef2) (w 0x9a4358c3330812 0x293c289851104ce 0x1a94375837507ce 0x1e4c17b8ba1113a))) (q (q (w 0x1f1c44a885f0ffa 0x24c0a3883d10fe 0x126428489bf12ea 0x2b605688f2828f) (w 0xf9e0568def0a15 0x12662088b4516b9 0x7bc338483d92c6 0x92c12682c10442)) (q (w 0x1ab44a389c306e6 0x104413585130dee 0x258e3f887970e72 0x19c241ec83d0065) (w 0x20f44b14a1f8442 0xcc0498601060e 0x5142f28c0a907b 0x144c37b88cf033a))))) (q (q (q (q (w 0x20f439e80af0822 0x179601980931aca 0x1b6c1c385dd10ed 0xf6c22683a5093e) (w 0x100420185150706 0x10445a286d10dee 0xd3c0428320889b 0x20f61d6831c810b)) (q (w 0x2146348b6b99a6 0xd3c2f284d90c36 0x2d246b281af02ea 0x21605683e70952) (w 0x18041838b1712c5 0x24c019897502ea 0x214c27743e78066 0x23b42eb8de889df))) (q (q (w 0x17962ab8b450e22 0x1d3c17b8dff0e95 0x179626c861b0bca 0x155c38888ed1919) (w 0xc0417e8a1e92c7 0x251c4e183730496 0x9ac4b189c38d5a 0x1fc43cb87390ff6)) (q (w 0x136430d86010bca 0x5d41a783e712ea 0xcc18381af0126 0x2165ef80ad010a) (w 0x1e9a1f3c8d30d49 0x17964228dfd199e 0x40c16e89471a95 0x144c6a386f701fe)))) (q (q (q (w 0x155c3bb42dd881e 0x13640bb861b033a 0xbc4179837305ba 0x103c0498dff18a6) (w 0x77c42342dd84da 0xdcc35288bd049a 0x212413682dd064a 0x142c3c080930bca)) (q (w 0x210c3d288190fd6 0x27cc2bf41df905a 0x83c20b86168eef 0x35ec41e44178ace) (w 0x140241ec4a91692 0x20f2469c591083e 0x14246248417882e 0x160a41ec4a91692))) (q (q (w 0x17744454a1f93e6 0x35f41914b178fee 0xd346bd8c53875a 0x12a46248b49107a) (w 0x20f60d181df0a12 0x12a45a48863082d 0x20f44208dd90a12 0xf9c1ba44178346)) (q (w 0x20f62048da087cf 0x293c289851119ba 0x1aac44e891b033a 0x369430d4c698d4a) (w 0xf9c132855f0c42 0x210c41682dd1092 0x24c3f587a5108a 0x139c35d48458066)))))) (q (q (q (q (q (w 0x20f42884c8d89d6 0x3374646883d8a26 0x67c0ce8a4f0206 0x1a94355889d1236) (w 0x24c422832506e2 0x21344a6850b0f02 0x1e9442088190fd6 0x2116019882d1086)) (q (w 0x21ec3e182dd0f21 0xb766ff82f71076 0x1fec5d0889d0be5 0x9b416e87ed0ef2) (w 0x144216ec093081e 0xdc452785130d62 0x1a94375826704d2 0x138417b889d07ce))) (q (q (w 0x1eec439888d033a 0x1fdc41b892910b2 0x234a2f9c0930f1a 0x27142b68ca508c2) (w 0x107c4eb46b18c42 0x157c6e0861b0c2e 0xf9c4a6c26511a7 0x14243c889c585ee)) (q (w 0x1ac2667c0330126 0x1f0466146b18516 0x234c30b82650496 0x2e8433489391bd2) (w 0x2714358809310ba 0x14240198093199e 0x185c2e08b7c8f83 0x1fec2e887f90abe)))) (q (q (q (w 0xb742f986b10f82 0x302a16ec0330a12 0x1ac42af86170b82 0x209c3758c3b104a) (w 0x13845d085d1113a 0x20a43be80931036 0xb76019850905ba 0x26ec5f589ef11d9)) (q (w 0x1a9435481fd0d92 0x18841368373114e 0xbdc54a45f38126 0x1fdc494888d033a) (w 0x330c2eb8b7c85ef 0xb7616e834d0692 0xdd4192894d10cd 0x2274352837111b6))) (q (q (w 0x21440a68093033a 0xb7440e878512a6 0x68c20b88450a12 0xbbc01980ad010a) (w 0x3bc5f381e8810b 0x2b608982ed0952 0x1bdc16ec4d90a25 0x5940828d8d19d6)) (q (w 0x23442084110a16 0x23640c8741035e 0x6bc2fe80ad1a1d 0xbbc0468ccd0952) (w 0x142a046c033010a 0x105e4db81af09aa 0x1114358c8fd0905 0x6bc15682ed015a))))) (q (q (q (q (w 0x142466684a90226 0x2144db808d082e 0x2b667c8d76811b 0x26dc42389af1bca) (w 0x130c6f144178346 0x9b419285570c36 0x21242078e0314da 0x142c04984170bca)) (q (w 0xbbc01988411032 0x7a220bc08d010a 0xbb42e6813f007a 0x12a408985fd0bcb) (w 0x2340d18417199a 0x2b46c6408d810a 0x174442582ad136e 0x20f2056c033109a))) (q (q (w 0x91c31986f7149e 0xccc19b83e70602 0x93220bc093064a 0x1a9463488bd003e) (w 0x24c20b83731226 0x1bac5278c8c882f 0x674180889d0c66 0xccc19b817707ce)) (q (w 0x3232180c093064a 0x30c0a4801f0c62 0x246c0ce824d149e 0x1a94355889d117a) (w 0x24c18083731226 0x214056850a8603 0x2d72056c08d05de 0x2174208810509be)))) (q (q (q (w 0x14423e0c8950e9e 0x20f612386f70be2 0x246c28985eb1929 0xf9c1ba83250d56) (w 0x93a41ec093107a 0xa6c34281fd03ae 0x1d32342c2ad19e6 0xdb434288458ba2)) (q (w 0x9ac3a885eb064a 0xcc0498113107a 0x30c25a86268d0b 0x229c44e8057033a) (w 0x22cc19286a50042 0xe042f883e706ea 0x1bdc20184010a2a 0x104413581050da2))) (q (q (w 0x1424183868501a2 0x14243e080330126 0x219202bc0330126 0x1a1643586278ba6) (w 0x333202bc17500ae 0x136c2ad47c1855a 0x144c28a83a507b6 0x1b4437b84030802)) (q (w 0x1d3c42e8411020a 0x41641d887b10d6 0x144c60484110e95 0x333437b82ad0542) (w 0x9ac4224247848e 0x1f04057857b048e 0xe82123c0330126 0x172c241838b006a)))))))))) (q (q (q (w 0xbb415081d513b2 0x136430c8113199a 0x7561a787c1048e 0x21a2123c26b1385) (w 0x7543e0855b8ba2 0x21408e8057020a 0x24c0d78509011a 0x15e1778033015a)) (q (w 0x25ca082c39714a9 0x75641482eb055a 0x2b4089808d00ae 0x16645644057810a) (w 0x1a943758aa90c12 0x199444e898712a2 0x21743c8833b1742 0x26fc41d886b112a))) (q (q (w 0x1a940a28dac85df 0x1d2e2e8878e8b97 0x224a41ec5eb0676 0x1f042ad883d0ba2) (w 0x14244df809305de 0x37b41458cc285df 0x101c4468de90b22 0x227437585131876)) (w 0x21743c884e11742 0xcc049862110d6 0x107b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406571143),(8,125356406571147),(9,125356406571155),(10,657604719695413264),(13,1188999232510689289),(23,999917328870269063),(24,134702725259445),(25,1425454),(29,117112015749264),(36,309515236545801054768156917789),(37,7160000102906590091807376822968336),(39,91284893901607603404111910),(40,1135024766727962710),(43,67404698835508679593369744),(46,76171108290306255799656535),(53,1094495120404078731),(55,16616688715103144019930474951534026758),(56,9187564047075276095689),(66,67404698835513078512361625),(70,75263860383661485056073881),(75,8781492448434473541767),(77,11678122127),(78,1139534965237194939),(86,67405510514773068648554649),(87,4868253730677899875649546665820174),(95,4612122917624391098390),(100,52174511276858908223245567086349860904),(102,127242468005662085500534803),(104,9298140877039728304144),(108,116009685147786),(128,136903694655667),(130,235858599477262),(144,708183912710852071506625830926),(154,1071969424813433002),(157,65289410570967669760229521),(163,5111781305784405308431838846042159),(173,1825580289944514897476308764278790),(183,119859250954395),(184,8781654582419776725127),(190,6936682921528617173085),(191,136349105971216),(204,4169450602750603173935),(208,173174826385422),(217,80273610948643),(220,282280554095039643588122443794),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(234,9150449854505012084800),(237,2089335797133173826439968242941962),(238,2028404386284037923464322595741730),(239,2821383225908148375699088380233864255212535855),(241,10847144912192706764806),(243,12215238823),(244,11678310534),(245,12215181446),(248,1085495067303846033),(249,1621361843598065703),(252,3200293065054567012813739536248985118822244366),(257,94911671369464737698267180),(258,1342104577746755594),(269,837765199746654346),(274,25942769225122153660684405521167855167062856146970),(276,4169428081451716706321),(278,1085473625350750385),(291,589389664995419254611488629172004578271246),(312,16617053857906804223007045228454756369),(314,3579078226249758515226),(328,4868293345967603203088656224075916),(331,14020088509750865256508),(333,1094477526070509718),(334,11585073225236054728730),(335,11289920813158069854226),(340,1099011913835520147),(345,837769598330101906),(346,1089971177462849682),(347,1089973376486105234),(351,36272091640008663909163026),(353,1071969424813547693),(356,517249969341432039186687935647780430217282),(366,193528878342224),(375,41875712456992799794725478311655907375),(379,5030631858817643734134109080354830),(380,1116998270905163831),(384,254551317058779366365930851627030106357789),(396,4169432588352093691951),(397,1049458024551973016),(433,1135012671898730652),(434,136349106233360),(436,292766964282212369),(451,14794739153262386675778),(461,1504258906229702670),(462,12027736550504451858438),(470,125356406571179),(471,124523196739434889154707464),(475,62871485144761566481203340),(477,16711819465),(485,1486237360156401674),(496,125358554284109),(499,56826412896935903909765134),(502,130857051988138),(505,1135039063399211180),(521,9298276039459945726124),(523,2085368782861801308084237943895626265330466845),(525,436899747497435162),(528,1085492868750647441),(532,8006323827735697784880),(533,284756435538809090376894529542),(534,9150674997646566547539),(536,12470512451469814947858),(544,1121530463943147702),(550,329413271567029220766462735121799582982158),(553,1085473625216540847),(567,194069641429006),(585,136353804386393),(588,29319845619328535547224078),(593,1026940026482163865),(597,11843057419692470886414),(603,4612208486566060326968),(607,508963939007823920),(610,1139547611231699126),(618,76473745555579981345824914),(625,68457777383735339923533166142359355421),(631,4421872330836653025046226767724572),(632,1139536064883155144),(641,138553297944732),(642,8781713156704870924464),(651,1982691),(667,13282196222757367775272),(669,9298280542513844224179),(670,74962293218737005824442568),(671,86749614598901636551680029),(675,2810232853308436838736128265285010725280596015),(685,16241336416),(686,307042076661126502511570075692),(697,1135039063399170220),(707,130855441146029),(709,1049453623887872142),(729,14020088512500852293692),(730,794830351783288799239164624956),(731,13724936101522781667380),(739,9187582055974079889589),(740,76473708765689468830515373),(741,21543215118),(742,134702188167317),(743,1135043461982617780),(754,4969725198306591503605613087342737),(757,4612231007314788229180),(761,8227756816963029401647),(776,134706416558269),(786,14351864145614343323654),(787,991328),(788,14499438098204019736582),(789,2329486767356351424437063343924869841002446768916767563810),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3023169),(795,3514655),(796,3547451),(797,1292601820317581404),(799,3252489),(800,3318025),(802,3318029),(803,3481873),(804,3514641),(805,3547409),(806,14499591230488700059682),(807,3186967),(808,1744450650320982378149293051691014),(810,3449113),(811,3547417),(812,102815814008966),(814,3416349),(815,117660630597718),(816,16644980823),(817,3023135),(821,136905573982361),(822,2810197462446895565875177043869541221257379887),(823,616566986126428274668372074641),(824,2515266397298923014271456770277404),(825,14499591248083033849922),(826,3187015),(827,3186983),(828,4612122915974116999197),(829,3186987),(831,132506319544525),(832,1032515441575152628765896966170),(834,2031712),(836,216198623187353614),(838,34155991687194967395319822),(839,614054529363309102598229131288),(841,10589552563342484930620),(843,436897547735842830),(844,3416379),(846,4612203982417885093917),(847,8043694750228364476572),(848,3350845),(849,80273610948675),(854,3547457),(855,14942313105852063088706),(856,7969961829222810181782),(857,80273610948709),(858,80273610948710),(859,1089951383434608754),(860,1080944184179867760),(861,15052993570294320398402),(862,702641815480746012),(865,1116972981198831736),(866,133602945179822),(868,3383631),(869,1711502556964552764),(870,3481935),(871,3514703),(873,282280555275775397087943393298),(878,1121529911972389045),(879,1558296054712582203),(881,3514715),(883,139104396050640),(884,1292566082363998234),(889,1099011914909311159),(890,139104933011696),(894,2434149150677748454006948261855266),(895,11142657661718971670542),(896,277331515718200797126260490274),(897,277331515718236839119298248748),(898,125356406628524),(900,6751801097942045417486),(901,139104395952309),(902,8892402621749313249456),(906,9298239962829606625341),(907,1071980970826350731),(908,12282150951),(909,133605831188693),(910,3449209),(911,133605831123122),(912,43985431379982),(913,40686628061198),(915,190771777732688),(916,123623216985055448724119566),(919,999920078253867213),(922,123617277192009961460531234),(923,1094478076094898349),(933,133051376934940),(939,98967590469656),(955,13577925153312285229104),(970,968374537145409671),(972,819735405792378934),(974,837749804301860922),(976,864771402066083904),(977,76473524212669345443537077),(979,117659825176662),(981,981864992377716826),(983,80273610948704),(984,1121530462466654360),(985,601707171482019217629267410998),(986,1414228693312036890),(988,963876435814228054),(990,134156726722611),(992,1094492919501873305),(994,62127373238289),(996,138550546104444),(998,76473745663678469782593736),(999,8855301942176215605295),(1001,157236270161967),(1002,76473745663674071132086487),(1003,12885614656),(1005,999917328870719511),(1006,1094478076094898330),(1009,1121529911972421813),(1049,8781438404139701903502),(1054,42041865956466820973203175061878612088),(1099,783705507583754289),(1100,1504264404458881094),(1101,125359158403281),(1102,3383583),(1103,2629919),(1104,21542158358),(1105,136347026006112),(1106,136349643227225),(1107,2398346971951317467150),(1108,157784281153584),(1109,1117024659184681049),(1110,157236270161942),(1111,10552654622728702066710),(1112,194068164837424),(1113,292764765326065678),(1114,103366643826715),(1115,102261024579611),(1116,1117012018828288152),(1117,1094495120471548102),(1118,3383599),(1119,2892063),(1120,436897547735449614),(1121,3383611),(1122,9298276039463033012434),(1123,1080943082252017745),(1124,1026940026280878283),(1125,14161469587),(1126,584376615431939793531317059724),(1127,3547423),(1128,1017916331868340363),(1129,76473450403156907976261777),(1130,100617059221639),(1131,100617059246215),(1132,9335147008512400974026),(1133,1441214007528063023),(1134,8855419025868775497821),(1135,211692274780913678),(1136,12282380311),(1137,1585329197751664657),(1138,68916963040788673358667911),(1139,1753209),(1140,2031830),(1141,157236270161934),(1142,13577312604388260847663),(1143,16644751542),(1144,1491065),(1145,2031798),(1146,1094477525801844870),(1147,14630723674),(1148,109962371203209),(1149,999917328803635350),(1150,13356089511),(1151,14027382918),(1152,1071986465095934091),(1153,129754184671371),(1154,132502896615563),(1155,20334198798),(1156,157233853964302),(1157,4612208489316651565116),(1158,136904768675993),(1159,1139547611231568050),(1160,1139543212849643722),(1161,292766964349321230),(1162,37783396492990289057349692),(1163,1121530463808848073),(1164,963850593868234838),(1165,3514721),(1166,4169401060404111015983),(1167,37782510941179012280967216),(1168,29319845686888028321480733),(1169,2744623),(1170,157786428899408),(1171,3121473),(1173,3383643),(1174,2892123),(1175,2580767),(1176,1134987379708313724),(1177,9298028310144358809756),(1178,2028448957264014187371642338213922),(1179,3579082729848245289008),(1180,3481903),(1181,2398346976349363945489),(1182,1139536612692541596),(1183,16980418780),(1184,138555109851260),(1185,963870386218524806),(1186,75264229359069306633175180),(1187,3547439),(1188,8781442908839042203787),(1189,869298093920985248),(1190,76473450403156906633994289),(1191,76472970805842434749710536),(1192,3416445),(1194,2434136757675242939008448914014232),(1195,16644751456),(1196,14315123807345938333762),(1197,16980418748),(1198,136353804664890),(1199,8228094636420488282251),(1200,139104933011672),(1201,1069656667245235582209328857135),(1202,106115422896301),(1203,1116992773347090489),(1204,846779546229497995),(1205,103366643826827),(1206,2892079),(1207,1589797059895279630),(1208,129755929600175),(1210,136352328237120),(1211,16644489312),(1212,106394770402078996147478615),(1213,132504104698031),(1214,1139547611231699122),(1215,111230030526305587991805976),(1216,2398346971951317434382),(1217,2892111),(1218,9150670557827808493768),(1219,3416411),(1220,1139547611231748312),(1221,2744607),(1222,157785287868430),(1223,1085473625686253728),(1224,53332153073678),(1225,103916131229862),(1226,539802914745270831757384581259),(1227,16644874454),(1228,1134992872366907451),(1229,837755299443515453),(1230,8929061886975671803965),(1231,247615514018863101733507317766),(1232,783706608773414958),(1233,116560246309013),(1234,66196252509633430609363084),(1235,119857237196827),(1236,16309330130),(1237,9150670558927857156272),(1238,157242444013582),(1239,16242098279),(1240,102265051201563),(1241,869297544702107818),(1242,2040037),(1243,102816619372691),(1244,72846562308902719162286256),(1245,3481969),(1246,1914091971019407408),(1247,138553096110173),(1248,130855441244333),(1251,1094477526070542490),(1252,2028404384168011861222355525255174),(1253,7708108003859339623253832595152956),(1254,37781330205424963308101646),(1255,130857051578507),(1256,8892402629995381784720),(1257,130857051480203),(1258,139104396001450),(1259,1103503419372044444),(1261,1071960626908471438),(1262,1139544860908855477),(1263,2821383228234479976858188560303818564845445167),(1264,111230510447942460804562992),(1265,1134992874514653275),(1266,1080959577744744497),(1267,869298093920878737),(1268,1094495120404332698),(1269,999917328870465671),(1270,68916963067816319242567830),(1272,626472924476876542457211945160),(1273,16711876713),(1274,12953428128),(1275,1139543212178481356),(1276,1589803657770450970),(1277,133603213631638),(1278,8966117539351138853014),(1279,102266662387770),(1280,1139540462862344379),(1281,999917328870744214),(1282,12282380423),(1283,139100771688602),(1284,157786428899416),(1285,436899747295608854),(1286,12282150963),(1287,999919527894032538),(1288,3210003717241516040217),(1289,1094498968359362743),(1290,100617461874835),(1291,2842911),(1292,106115422879917),(1293,1292566082363932698),(1294,139104597278893),(1295,13577925153312284999728),(1296,12214992912),(1297,106115489833113),(1298,9297978704020017471542),(1299,414381198463688726),(1300,12885426231),(1301,157786428866640),(1302,436897547735482382),(1303,53332219740177),(1304,157234122432534),(1305,62871522110311706454532236),(1306,190771777732696),(1307,3579082731499056414746),(1308,911224823001645758592762781710),(1309,194069171617862),(1310,436897547735875654),(1311,1121529913046130869),(1312,436897547735482390),(1313,136905506873557),(1314,1657386792527921249),(1315,1139547611231781084),(1316,1094477526070411403),(1317,133603213631662),(1318,118209782268039),(1319,193522167455817),(1320,8781668103664690380938),(1321,139104932790485),(1323,228704928890968),(1324,7969961829224554872966),(1325,106115422724249),(1326,123314123386402266510065730),(1327,37782916774043986845720624),(1328,193528073035868),(1329,999917878962176200),(1330,23689642006),(1331,4612122915974116933661),(1332,999917878962176135),(1333,37782510941183410327478320),(1335,11843931153757664575536),(1336,999917328870596743),(1337,1103507267192979656),(1338,12282380462),(1339,1071986468854644940),(1340,12323497027703075897358),(1341,43985162944526),(1342,8892402629995448893585),(1343,1974494),(1344,8892402629995650195627),(1345,136905573965977),(1346,436899746759131150),(1347,53332488568849),(1348,8191340772507713495179),(1349,851278747542053002),(1350,19193348113),(1351,43985162944529),(1352,16108036296),(1353,100065222598743),(1354,157784281153592),(1355,136903694917813),(1356,9298240007917235052746),(1357,999917878962077719),(1358,8781442908838840983698),(1359,277331515718236839119298248765),(1360,1080970025119252624),(1361,1085473625619144864),(1362,16711876725),(1363,4169432579004432842800),(1365,9335115476167445512380),(1366,1139536064882999453),(1367,139104597016749),(1368,1103484725190959258),(1369,1558361475721682970),(1370,1085473625686147217),(1371,1085498367919333575),(1372,1085498367919333552),(1373,8892402627796627103889),(1374,1139544311555875029),(1375,8194885798074113179570465707229218),(1376,14362787926),(1377,999920078253678731),(1378,990912328639144075),(1379,183632065593358),(1381,1139516821147566234),(1382,623979815212880184710983262357),(1383,9335137990867450216649),(1384,436899746758737942),(1385,139104395927753),(1386,1094495120403939467),(1387,626471110903657156280055333052),(1388,103366643654795),(1389,6369280803736230665563365718851643),(1390,106115422855322),(1391,19193520150),(1392,1026942225773822109),(1393,132504104468625),(1394,67797402364884203993368181265519886346),(1395,247603725590029681966163705866),(1396,16242098262),(1397,8191327264457543041159),(1398,8892402629995650359441),(1399,1139544862318362829),(1400,16712106073),(1401,1026941125792456904),(1402,157240296955963),(1403,1121521666105204940),(1404,1121521666105114777),(1405,1085498366040055953),(1406,136905372664009),(1407,9298280542512233480372),(1408,1441220604597854264),(1409,1441220604597854256),(1410,139104932987061),(1411,139102986395821),(1412,1139547609687875765),(1413,73148756690155549895319725),(1414,102815948316826),(1415,842273747780214938),(1416,1017935025579573418),(1417,1139540462862180509),(1418,139102986281117),(1419,133057014579312),(1420,4169450602750603296816),(1421,136905506881717),(1422,1085498367919128657),(1423,995415378108162204),(1424,123616834470152191827386402),(1425,1012731670370424791560442249250),(1426,119858982232154),(1427,157236001693710),(1428,282280554205729115229634494482),(1429,111230362982079015997546604),(1430,106115489833105),(1431,1026942225639629000),(1432,139101174456480),(1433,1094495118525128843),(1434,8966117537701804040339),(1435,1121529913046393045),(1436,8966117539350199099539),(1437,1094477525197996179),(1438,202866405605456),(1439,508966138500882520),(1440,131951059804241),(1441,1089990971155439762),(1442,15975173132047974801422),(1443,4169432588351825117201),(1444,139104932790453),(1445,1139547609687883957),(1446,1135041812513890484),(1447,1135044011537268916),(1448,9187523452546893447197),(1449,12765561280206010277917),(1450,1657452763560935472),(1451,1071986467243679883),(1452,846779546028163211),(1453,157236001628185),(1455,102816284008602),(1456,14020088505352482938909),(1457,62870636653085369849487502),(1458,1071953480082636939),(1459,1071953480082661515),(1460,4464548965583463874585),(1461,76473302874240315311947954),(1462,15089733922307694616582),(1463,14020966716625669070901),(1464,117269494144196338226946082),(1465,851739018086837868878413094919),(1466,14942272563556993163270),(1467,29319808829428677921341469),(1468,1441187618846318617),(1469,122105197422654854925770786),(1470,100067639132214),(1471,1012671525831125987457279295522),(1472,1026923531458674842),(1473,133605831155925),(1474,7453272820385374634123),(1475,8892402596458196713614),(1476,1139544860908757171),(1477,999920078253801619),(1478,981904030141407383),(1479,1071980970759241866),(1480,508960090112999438),(1481,106115020095645),(1482,869298644146430006),(1483,8117414157133615882380),(1484,14362869824),(1485,132506319167658),(1486,869298644482179126),(1487,2434136767347830231678982065504280),(1488,157236269916174),(1489,8006855301971831169081),(1490,114912589840528),(1491,9298023808193931911324),(1492,98416425255046),(1493,999917328870326406),(1494,8191340775253002576006),(1495,1094498968963571890),(1496,1094498968963571893),(1497,16616688737389691836617105506075492358),(1498,73450582456316567458594962),(1499,134702456807590),(1500,589328374113175135752700379270),(1501,1135039063399309484),(1502,100616992112774),(1503,1067474622353146012),(1504,9335151499467107565724),(1505,1876088),(1506,11031603344631304355874),(1507,9335174031210213507229),(1508,132504104689837),(1509,1049460773398061206),(1510,9298276025712023183453),(1511,76171182144857987270131866),(1512,11806479192865622056977),(1513,52780249505831),(1514,16912924796),(1515,16107044951),(1516,16107880560),(1517,12886392896),(1518,786487),(1519,1491040),(1520,1657386792259428400),(1521,1657386792259026961),(1522,16107618416),(1524,1753270),(1525,1504264404458881038),(1526,1080966175620202523),(1527,1585335794821431325),(1528,2398328961401165651982),(1529,14362140768),(1530,96218408665227),(1531,8929021365024385925136),(1532,133052987965554),(1533,12550824023),(1534,73147133340642768407642226),(1535,68915892971992665942253714),(1536,76473450493253091390259344),(1537,71939498851666691932684463),(1538,8781496958631842013354),(1539,8781496958631842013357),(1540,9335169527061367193780),(1541,105565197271104),(1542,9298240007917234692266),(1543,824256600088977543),(1544,1085464278964977830),(1545,102816283992218),(1546,1071952930192801934),(1547,9150287705671201398812),(1548,9150566928848098377817),(1549,837755298839748666),(1550,8966117537147685855366),(1551,1076478522535624838),(1552,193520556769297),(1553,8781654582419776725158),(1554,1135026963334570077),(1555,1139547611231781052),(1556,8966104026349072146571),(1557,106115422920864),(1558,14967062615),(1559,132506990543024),(1560,132506319184045),(1561,4807475826508591366795195292188810),(1562,16712106224),(1563,999920078253432971),(1564,134702725243019),(1565,193521630584924),(1566,16443531443),(1567,139101174456496),(1568,8892402629995650433197),(1569,132506990485680),(1570,104580864898119952862240794),(1571,914332989407846546),(1572,139103590629532),(1573,139104932995265),(1574,8191345281055680061597),(1575,1139544860908757149),(1576,1508732266602610702),(1577,68916815340722098634326172),(1578,981896331680506002),(1579,16644874355),(1580,1089987120784113843),(1581,134704335896755),(1582,1049460773465284818),(1583,1818799),(1584,139101174358189),(1585,1071953480082833547),(1586,1089973376687440038),(1587,15828256725347812728861),(1589,626464157735231702525732356240),(1590,1121518367436062921),(1591,127557711364185),(1592,136904567341208),(1593,9298158927726081425501),(1594,139102986543292),(1595,1080963972637270070),(1596,1491031),(1597,7121262966551994310710),(1598,75263159357832243644145800),(1599,1032498818955813392054854328346),(1600,508960090112778266),(1601,193521630584920),(1602,508960090112999471),(1603,119311374590104),(1604,119861331779735),(1605,102265051635847),(1606,123314123386407213708361757),(1607,18112759891526742782501747786997104674),(1608,14351864159359312551942),(1609,139101174407344),(1610,1134986279256858705),(1611,702640713217220636),(1612,119860794843274),(1613,1071982620563947724),(1614,130857253486810),(1615,15973785818),(1616,132507124932784),(1617,8191327264457475932294),(1618,1139543211641364653),(1619,8781442908838572458118),(1620,12282093703),(1621,8781442908837834277003),(1622,7584137297),(1623,8781713152855103619244),(1624,1103480874954039442),(1625,824254950284607626),(1626,136904768463029),(1627,79172421288017),(1628,1121523862846480534),(1629,1504251209648308238),(1630,9298240007917234651306),(1631,71939498851661743459262606),(1632,1117018063994454136),(1633,136351522848888),(1634,981870491076845706),(1635,1085464278965002406),(1636,128103306305670),(1637,846779546229465235),(1638,118209782366361),(1640,15973703895),(1641,1139541010403442861),(1642,15235186860),(1643,1026923531660058796),(1644,106115422871725),(1645,8966117539351138852999),(1647,123615100178949695544115210),(1648,16617053857906804222867418794854334474),(1649,15975294731985484988436),(1650,133056880804010),(1651,999919527893885067),(1652,1085463728873414798),(1654,8412557571358597554330),(1655,133056746307754),(1656,68915893003520062491336849),(1657,1094478076094898346),(1658,842270998262898835),(1659,102816619511955),(1660,133603213631623),(1661,1026923531660001430),(1662,8412557571358731853959),(1663,18777373889419200718953653516160606242),(1664,1117012018828206232),(1665,136354073067610),(1666,66800641758581733673107611),(1667,136905574031573),(1668,1089992619617501354),(1669,599234313791788976297798238363),(1670,5111783779548679231942298262708362),(1671,9298262511619103187123),(1672,846779546565165203),(1673,124258371362986),(1674,118209782366355),(1675,76171366630310925731004551),(1676,1139513522210095258),(1677,157236001824782),(1678,5132066197919035590657188356915376),(1679,6752256017036995592327),(1680,119857236893723),(1681,1288149350664855566),(1682,139104933011688),(1683,1139516821147631786),(1684,1139544861982597307),(1685,16241279031),(1686,12081004640),(1687,837755298705260571),(1688,963872585039691799),(1689,3357573160184586780686),(1690,68915413320599808318160912),(1691,539807147055685747224343683210),(1692,125356406571110),(1693,12081004646),(1694,139101174407328),(1695,56220659070828900197466159),(1696,8966144560948835467414),(1697,8966167083895043580058),(1698,1094495120404390089),(1699,508960090381213718),(1700,183623408468015),(1702,1139544308938367149),(1703,1441214007528095791),(1704,1085498366778515626),(1705,1441187618913443865),(1706,138555109589116),(1707,83022188437600),(1708,1135039063398908045),(1709,968367938397724810),(1710,134702456807598),(1711,26391433494550),(1712,134702322532448),(1713,1292601818639646749),(1714,16711983320),(1715,1099011913835569335),(1716,869298093786661009),(1717,1288079525166833681),(1718,960679253586773158480243392546),(1719,1441218405574606873),(1720,1860048775021150222),(1721,123315045737123898500644930),(1722,136354408915126),(1724,1002768005516987078039959044162),(1726,8412697181297912807579),(1727,19194372122),(1728,963856087936098331),(1729,7969817686545534189703),(1730,1585335794821455952),(1731,7895909093815544946774),(1732,19193520154),(1733,3579439765654551956537886165965279334700122156),(1734,842273747578863663),(1735,106115020071065),(1736,226506979418204),(1738,106114684493969),(1739,2213875024314650247182),(1740,12987070839973862924305),(1741,14351864157160289263626),(1742,626470506440711303673425535133),(1743,9335174031760573628569),(1745,139104395632733),(1747,12215181455),(1748,76473745663678469447049394),(1749,8781469930986696687759),(1751,16616688747293212372292601787174699014),(1752,12765583798204147130397),(1753,1414163272303001629),(1754,1139547611231649980),(1755,96725650417215588662698010),(1759,950361788171845811),(1760,139104395854000),(1761,1292559484488859662),(1762,1032536902406527520764768780347),(1763,130304678666394),(1764,133055269249110),(1765,136355683942486),(1766,1071986467243679917),(1767,41875509632896461231051803511795957899),(1768,8855256846250518388783),(1769,16241836119),(1770,16241180759),(1771,1982551),(1773,1071980968678891674),(1774,792372901440348734391310229518),(1775,222849156487367541195838472207),(1776,436899197539819542),(1779,8892357563211104788625),(1781,16617195810013112862227187352484405254),(1784,76473561169208987493032109),(1785,344407132332559384446420175316264976261207),(1786,990912328639291546),(1787,1062974871351754924),(1788,139104395591761),(1789,76473745596116228430831769),(1792,1071986468384489611),(1793,9186987508795926085679),(1794,1062972122304168075),(1795,824256598142697606),(1796,8412539555311357624466),(1798,9150427334305905303599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c422c34d19f5 0x105c132826d10b2 0x214c3d4882f0f06 0x253420b48d39892) (w 0x1efc41c88771116 0x227437585d11876 0x2114049874b1742 0x33ea20bcc4911a6)) (q (w 0xc041368859194a 0x214c3d4882f0f06 0x31243e0841709b2 0x1d2a180c5090226) (w 0x44c20b830109c2 0x1f042ad85090f82 0xbbc0198509107a 0x214056808d0066))) (q (q (w 0x44c0ea80570346 0x15e042808d015a 0x201c196810706d1 0x21643687ef0e8a) (w 0x212046c1590835 0x197a042c65f1526 0x75602b80ad98f2 0x1b3c201872914b9)) (q (w 0x357c345846b0c6e 0x122c2468093049a 0x9b4337880e85df 0x75c4ff82ef04ca) (w 0x25845a485c318ca 0xcc31084890bfa 0x2024400879b136a 0x14442058c8c85df)))) (q (q (q (w 0x18dc48d87290a2a 0xcdc0f789548603 0xdcc1ba824d0666 0x2032199c68b0d56) (w 0x15c32f83378bbe 0x34741ae8704882f 0x17f45a4853914ea 0x106e4da86210bfe)) (q (w 0x1a4c14a88e11461 0x1ca62ef888888d7 0x1d2e0498709065a 0x9ac41ec5df0e91) (w 0x22223a5c74b108b 0x13b444448d38d26 0x2664469878b1253 0x11be2378514929b))) (q (q (w 0x25344a9c9b10339 0x68c4a6c0930bbe 0x11ba3a5c0330e96 0x10440fc819f08da) (w 0x1efc41c887703f3 0xc941938db50e9a 0x11b604987090bb6 0x186450e835b0e09)) (q (w 0x12b41758c010bee 0x9944f2841b0266 0x18840d784f908da 0x1d2c019850b136a) (w 0x15c32f81d5082e 0x36d46fd89608837 0x1c242ed8325133a 0x29d2236c9b50126))))) (q (q (q (q (w 0x1e2c0a5830f052a 0x254c237c6650d32 0x1d2e04985df1336 0x197c019841b0346) (w 0x105e20b81d500ae 0xc3c1b882bb12a9 0x199444e86990d4a 0x68c3c2814b033a)) (q (w 0x99c13582690e8a 0xb6408e832d0e12 0x21a220dc7ad10c2 0x1c242ed8325178e) (w 0x26d43a281af04d6 0x6742ef846e92a7 0x68c3c2832b0296 0x24c20d886d12a6))) (q (q (w 0x7542f3865f0066 0x105e02b8417100e 0x251c46789ad0499 0x104428a86f70837) (w 0x299c3bd81a30e76 0x91c37b446f8126 0x6bc20881750a2a 0x24c404879b0e76)) (q (w 0x1f0c0fc874e92a7 0x1754193883b10f6 0x7e604987090126 0x197c0fc826b06c9) (w 0xcc0ea841712ba 0x17543c841f980ae 0xd924b9c32b06cb 0x1a9444e819d0296)))) (q (q (q (w 0xd964b9809306e6 0xdc434782bb061d 0x227434c86a5135b 0x1e440a5819d0cca) (w 0x9a44b980930baa 0x7e40d1836504ce 0x197c019811d12ba 0x105c0ea82d900ae)) (q (w 0x197a0eac41712ae 0x75602b81d50fae 0x137c22689611029 0x179c402811d0932) (w 0x120c082868a83f3 0x17f40eb8c5b049a 0x1f9408982ed05d6 0x142423284a903f2))) (q (q (w 0x22c2082c41104d6 0x137c23785130be2 0x23642c1880e83f3 0xf1426c84830bda) (w 0x10042898811072e 0x1bdc38885d10806 0x254c12384890da2 0x1f9408981f9102a)) (q (w 0x104408288130bae 0x2024402873b04d6 0x5d404985090f36 0x1a946ee4105835e) (w 0xcb42f941f99272 0x24ea123c85f10b2 0xcb41b482e105ca 0x1ff21b2c7ed10be)))))) (q (q (q (q (q (w 0x247c334889d03f2 0x104413583650fa6 0x12644b0844c83f3 0x258c53c43658bce) (w 0x19a446781fd0d9a 0xd943f687d31a66 0x1884135841103f2 0x14242328a21023a)) (q (w 0x1ac21b2c4a90126 0x33342fe82ed18b6 0xcc25483650226 0x105e24a84ee86cb) (w 0x1004527851507b6 0x12645a286d10dee 0x104442e87ed105e 0x6c31f8642889b))) (q (q (w 0x93428983e500ea 0x24e437580a50146 0x227410081ff0c8e 0x1f4c6998a2f0cd2) (w 0x7e4300844d02b2 0x1ce200dc26b0822 0x142400d807582fe 0x24e437f401b8126)) (q (w 0x17a428a417f8cd2 0x1394274891b1b16 0x15ec2f586ab03fe 0x91c1968bd1139a) (w 0x20bc429841110be 0x14541f2841683f3 0x91e0518a4f0a26 0x19a444e86470dd6)))) (q (q (q (w 0x91a1f2c82f0822 0x20bc20886491236 0xdcc184824a848f 0x67412386ab0d16) (w 0x21740fc860107ca 0x5fc3e941f984d6 0x37120fcc26b03f2 0x1d22123c699065a)) (q (w 0x44c0fc874f0ba6 0x47408283650036 0x15c01980930a12 0x6e0ea81af02ea) (w 0xbb2082cbd30fdd 0x9340eb81050226 0x1f4c13586691272 0x6c40388510e8a))) (q (q (w 0x142402b80330126 0x1784406401b83aa 0x14fc6e08814820b 0x179c082833304ca) (w 0x18dc404879b023a 0x22743758513080e 0xb045bf41059742 0x92c1ba83730442)) (q (w 0x1aec40a8dc104ca 0x414409849509c6 0x101c204840b101e 0x1bac28985111876) (w 0x19a444e89390d4a 0x1dec0498c1b1742 0x1e6c4008809100a 0x44c2f28ccc820b))))) (q (q (q (q (w 0x17f442b85e10fda 0x1e2a0fcc5090952 0x6e21b2c7790bc2 0xaf42cf82db0fe2) (w 0x5e4065826704d2 0x36c41b98371061e 0x19741b2832b09c2 0x1a9433289870d32)) (q (w 0xf41d042bd913a 0x316c09f8483007e 0x44c66685fd0b9a 0x12a40fc8159057a) (w 0x142401980931a46 0x804204807283f3 0x3234185851302f6 0x2dec31982950c8a))) (q (q (w 0x99c13482fd199a 0x175c1b983710fda 0x1e0c527832b0296 0x217442987a9105e) (w 0x1a9433286990cba 0x24c691889d0dd6 0x175c3c840738a12 0x9946fc417b8ef2)) (q (w 0x17cc1b9851305ee 0x51c0bd832b09c2 0x348c44e86eb0d4a 0x14441e38d78828f) (w 0x1aba100ca4f0dbe 0x293c10084dd09b6 0xbf419383708403 0x1dd43c8820116f6)))) (q (q (q (w 0x333215ec77f0f0e 0xcac17bc30f052a 0x51c08986ff057a 0x1bac0fc807302b2) (w 0x1a644c389390d4a 0x348c3328669113a 0x15c01981050126 0x2840ea850908ca)) (q (w 0x1fba039c01b0346 0xa541b882db199a 0x227434c86a5061e 0x269c3e9832b0cca) (w 0x1cc40388510f0a 0x15c019801b0346 0x208a00dc1d50a12 0x1b6c24f80738ba6))) (q (q (w 0xe9426d8105870e 0x205c40f8a2f0a26 0x10041e38411151e 0x119408e873d0822) (w 0x51e284881b103a 0x144420584490209 0x138440b881f0a26 0x13846d886df078e)) (q (w 0x1bac0a381a30efa 0x19a444e89870d9a 0x206c47581590cca 0x6c40e87ff0126) (w 0xcc0ea84650a12 0x255200dc11d00ae 0x9ac38440578fe2 0x7f412741058112))))))) (q (q (q (q (q (q (w 0xccc31b8ba0828f 0x7563f887970ef2 0x181430483df153d 0x2dac585870483f3) (w 0x143450f42bd92b6 0xaf430d430b8912 0x1c4418542bd9b6a 0xf7e1458b62874b)) (q (w 0x62c2fe83f915f1 0x3b41a38ab1031e 0x105e03f80b287cb 0x29d2226c20d0641) (w 0x1f40c8446f99ae 0x138e5bd8abe892b 0x13be004800b02d9 0x14fe1b888db0e29))) (q (q (w 0x268a2cfc6211bb5 0x117e0a0813908be 0x17960088cd71a31 0x2c22f9c70518a5) (w 0x34676807d045e 0x18fe587803d1952 0x1452321c6211b9d 0x62a322c403173e)) (q (w 0x19261a583210466 0x2ba226c34b0899 0x64426c8ae11572 0x371c1908233045e) (w 0x59431081d10696 0x5945868b80815f 0x26d41f246b1936a 0x6c47781650d62)))) (q (q (q (w 0x2bc66b43e58a16 0x36342f38bc30126 0x2c2057c03302ca 0x8bc686809f026e) (w 0x335c03e8649089a 0x179c5e1863f19da 0x11360498708826f 0x363426a8137015d)) (q (w 0x2be0b28033136e 0x59409bce0d0065 0x36341568dc889ab 0xf9405784d5109a) (w 0x142c019801b02ca 0xaf658482bc815f 0xf9600680131a69 0x1bdc27584e70c89))) (q (q (w 0x10445a284990da2 0x210c3a087eb0f02 0x24c08e8a93105a 0x12662f380af0066) (w 0x2e0226ac90f1ba5 0x18aa275c349069a 0x144428984510816 0x1a94375817906e6)) (q (w 0x199444e865d12a2 0x13b419d8093033a 0x366c349819e88a3 0xbc431684510292) (w 0x19b419d84ed05e6 0x77c2a3884f043a 0x210c3d287eb0f02 0x24c24c8c79105a))))) (q (q (q (q (w 0x1c120efc0af0066 0x77c47742f1859e 0x1acc135833283bf 0x6ce35e80150366) (w 0x2814176802708bd 0x18dc0d942f3821e 0x6ce0a28169033a 0x1af400a833b0209)) (q (w 0x3634150864288a3 0x142c16c85e70366 0x24c222fc0330126 0x2e942c8445188a2) (w 0x117c22844999572 0x281c66b44518066 0x4740d98d8d08a2 0xb6428580330126))) (q (q (w 0xbcc4da89b70bce 0x6ce00d80af03be 0x5a40e08a131bad 0x6fa228c9b70996) (w 0xa844db86211b9e 0x142c17984511b1a 0xcc4ef8df288bf 0x18ae3078d9e8a8f)) (q (w 0x114422f84eb0a8d 0x6c4da82f30366 0x77c057850b0066 0x6c17984508367) (w 0x2bc28581b3026e 0xab4574413783be 0xbcc48c81691b1a 0x12240a041b3936e)))) (q (q (q (w 0x77c09b81b288a3 0xcc00d850b015e 0x240058172815f 0xf420b8c7c826f) (w 0x171c2fe41b3839a 0x31f457c803f03bf 0x3b40c5807f082f 0x2ab457c813a88bf)) (q (w 0x7440758b9709fa 0x186209dc07d06ba 0x17141ad841709fa 0x2cc015811a89d7) (w 0x3408d45478282 0x170c1ca803f0282 0x12522e3caf90bfa 0xff457c449586ba))) (q (q (w 0x2ec015823b0282 0x2642316c03d0166 0x72c049862d080e 0x944a1462d80fa) (w 0x60c57c813d0286 0x31dc4c8402580fe 0x24c32f81838bc6 0xe5231fc0af0066)) (q (w 0xff2321caf915fa 0x65407786430ac2 0xac09c43fd86c2 0x3b40d981cd007a) (w 0x105c69c41b387fa 0x6cc203841f0736 0x18b436680250c7e 0x24c0a2819d0cd2)))))) (q (q (q (q (q (w 0x58c0af84c3099a 0x2bc32f80850a16 0x1fca012c01b0066 0x2c9c6e841b38bc6) (w 0xff635688cf06e6 0x101c01584510a29 0x114601e80bb0162 0x2dc01f80651199)) (q (w 0x2a40a040658176 0x14541f4848900da 0x19420383bb0846 0x1bdc228811b0396) (w 0x8dc11880ef07fa 0x6440c68325047e 0xeec2a3406580fa 0x13dc5708af9007e))) (q (q (w 0x8dc077866e80db 0x1b40c8818d00ca 0x19603e850b0c42 0x8dc57089450bfd) (w 0x26940c5818d15f2 0x2c00780eb013e 0x24c03e850b00ca 0x632032c0330366)) (q (w 0x60a036c191159a 0x63c07780a98c86 0x1b403f841706c2 0x13cc054411b8126) (w 0x194049811b09ee 0x6c04281b3004a 0x2bc32f850b0066 0x132c15984d4804b)))) (q (q (q (w 0x13e449f84eb02be 0x21666a897c80cb 0xe3c04284431be9 0x24fc27582b30b8e) (w 0x4c28584f9092a 0x13e424a893f09d6 0x9454980650a16 0x2bc32f801b0a16)) (q (w 0x3bc0208142804b 0x26d457c86430716 0x1040778d828083 0x1064da8af90c86) (w 0x196310828f0b21 0x2164da870514e9 0x632054c9b5082e 0x4e2077c4f301de))) (q (q (w 0xb9c0a0411b81da 0x170c1ca83c314ea 0x26d457c85ff0bfa 0x13f42b8861a8307) (w 0x2d2404241b386ba 0x31aa042c9b515f2 0x3822147c0ed06b6 0x4c4da83fd8e0a)) (q (w 0x60c5e38c64882f 0x26d40e7835d0366 0x72c087817e8307 0x5140b1815f033a) (w 0x1045a089908887 0x110a020c0330126 0x20f2228c093108a 0x4160198325020a))))) (q (q (q (q (w 0x114427b80830321 0x41608280330082 0x99401e8ca90161 0x58c0af84430396) (w 0x240404f444380fa 0x2cc11d822f1952 0xe5401f83bb0176 0xfe03e89b50c42)) (q (w 0x8dc701866f17ad 0xfc27b8191064a 0x26d4310844301de 0x41403e80330126) (w 0x34013811a807f 0x381a05dc10f05da 0x58c0af80ef837e 0x3b407583fc820b))) (q (q (w 0x1f3c2268325031e 0x1b41fd83f500ca 0x414019804109ee 0x1064da803f0176) (w 0x2a403f84f700d9 0xfc05d81050082 0x26d420b403f936a 0x104275828e8083)) (q (w 0xfc27c89b50306 0x197c00d80250a16 0x2bc0564025815e 0xcc4a68336807f) (w 0x1f340f48c6480cb 0x18840e7856d1572 0xb4c1af406d936a 0x13d42b5861b0c2a)))) (q (q (q (w 0x2794036c06d010a 0x216019846d04ca 0x994136806d101d 0x24c17783010666) (w 0x1e6c40088090ef6 0x21416c85e7023a 0x194285874b0066 0x6c012803f05e6)) (q (w 0x96057865f0066 0x23a201fc4df0119 0xb846af4025804a 0x12ac459406585be) (w 0x24c032837500db 0x101c5408320810b 0x144c5be8557028a 0x246c0768605033a))) (q (q (w 0x1fdc09e89510c6e 0xc6407a86870d16 0x7ec6af824d0b62 0xf9c02b81ef0bfa) (w 0x188419283350672 0x24c0428797023a 0x102c4cf84048153 0x14ac0f08153089e)) (q (w 0x67412686090a26 0x1b244a8891b0fea 0x1a9c355889d117a 0x2a41b989370d4a) (w 0x1e5c3f681d509be 0x24c08e80850fe2 0x17643fa40a98066 0x2be4b087f9015b)))))))) (q (q (q (q (q (q (q (w 0x12a404280bb8ffa 0xcc25485090152 0x1fb42f088568153 0x9408dc509020b) (w 0x21bc41a8dae8307 0x102c38082c88323 0x1bac28885130812 0x137c332889d12a2)) (q (w 0x6740ab8d9a83ab 0x20dc5b881d5033e 0x9b404988730f76 0x78619a826904ce) (w 0x155c43788350591 0x101c204840b0b22 0x254437585110a26 0xa3e3108665113a))) (q (q (w 0x40c0ab87b70321 0xa3c0cf819d01fe 0x9942f085dd03c2 0x3fe19a809309be) (w 0x1e5c3f880ad03a9 0x83c5be41038fd2 0x6740a2832108be 0x3fc3bc87390206)) (q (w 0x9b4192833b066a 0x24c134826b04ce 0xb8455284b681ff 0x24c2f088d3033e) (w 0x16ec33741038c02 0x17f415c87f916fa 0xdc43fa80570bb2 0x1e5c3fb87390b6a)))) (q (q (q (w 0x188426f80ff0206 0x9942548d65023a 0x9a4135826704da 0x22245a48d3881ff) (w 0x359431085911b8e 0x101c6e088888207 0x64644e86eb0a26 0x6420eac2bd1111)) (q (w 0x178444181d509b2 0xb7205dc4a90176 0x220c08181d5080e 0xb94127868b1236) (w 0x7f425480330bc2 0x4ec69c41038642 0x16e43fc82b50bb2 0x1ce43bc8b490bfa))) (q (q (w 0x51418f81030ffa 0x67c0ce8ba101ea 0x24c2548d650176 0x258444240bb8066) (w 0x40e2f085dd1112 0x40c3fe834d16f9 0x2ec25485fd05a6 0x9b4132818301fe)) (q (w 0x6c01280a904d6 0x9c0f440a98066 0x44c05dc2ed0282 0x6c25480a901ff) (w 0x40e47980a9804a 0x4ee44885d9110d 0x2a401281030f82 0x40e00f86508153))))) (q (q (q (q (w 0x2a20c1c5091649 0x54c08141d591e2 0x22f40ce824d02ae 0xdcc48986a5113a) (w 0x78626f85ea8207 0xa3e2e885d31109 0x6d412742b58f82 0xad40ea42bd836e)) (q (w 0x46a054c0250152 0x142442e84a901fe 0x1a643528db681ff 0x22220eac665113a) (w 0xad62f0880d065a 0xad615a8a250fc9 0x36d426c81911105 0x20343e988850c02))) (q (q (w 0x17842ee826504da 0xad41928033010a 0x3fc25482b5015e 0x23cc00d80250152) (w 0x5640ea87d2810b 0x2be01985e1101a 0xc3c1b882bb00ad 0x199444e86990d4a)) (q (w 0x5643e9826704d2 0x1e5c3f487e50206 0x47404280af0126 0x9405480ff08ca) (w 0x309a02bc0330036 0x2ea042c56706ba 0x3332057c1130952 0x3b409e40bb854a)))) (q (q (q (w 0x14f2076c87d1982 0x128c253856b083e 0x1e4444a8d9d01da 0x1884192832b065a) (w 0x1d3c4d6887d0226 0x99c1358269111a 0x1a64352826504da 0x24c332889d02fe)) (q (w 0x2bc40981590fa6 0x3fc02b82d90226 0x94019801b023a 0x175c3f240578152) (w 0x1fa410084e281db 0x1bac2eb87f10f2e 0x199444e89870d4a 0x3b43e98329064e))) (q (q (w 0xaec5bd40ed8306 0x1bac18783710402 0x227434c89870d4a 0x40c0ac87d30cca) (w 0x1fc43cb87e90fca 0x60c07680930bae 0x3b6019811d08ca 0x203207fc50911ed)) (q (w 0x8045bd41038ba6 0x22743758665130e 0xe0c39141838fa6 0xaf40c141918702) (w 0x24e42e9886f0322 0x24c3e9866902fe 0x44c0818159064e 0x2a402b80ed01fe)))))) (q (q (q (q (q (w 0xbda0bfc033004a 0x5643e986650d32 0xcc07f817f0206 0x94054805701da) (w 0x15e2ef8864804b 0x2a60128841004a 0xc744b58a050379 0x3fe3108afa81db)) (q (w 0x21020bfc2c50c0d 0x343c2fe418380ae 0xad62ec88648403 0xf542a842c590d2) (w 0xb7e506830e8593 0x2f743f780af0d09 0x9601280a90036 0x372a054c621171d))) (q (q (w 0x10ac25c42e18cc2 0x158453e42e58976 0x137c44442ef8c42 0xbde3838b5485e7) (w 0x4400680130d79 0x26bc6ea88468603 0xcce27c861a8633 0x4400680130d71)) (q (w 0xce626d86ba866f 0xd761b0823d0319 0x32ba1f3c9b50c55 0xfd6310854f0462) (w 0x105e2d48dbf0b55 0x25841f3851707e9 0xfac30d43e78952 0x29dc31083f50a9a)))) (q (q (q (w 0x945ed442b8c42 0x1644145873c8887 0x113631084070822 0x206a227c5bd0bf5) (w 0x2062228c8190a12 0x9400d85df015e 0x130430d401b8886 0x2be310854d07ea)) (q (w 0x208c00d85d31051 0x1cc414401b804a 0x110e3278958804b 0x103c412856d0899) (w 0x10ae057842a889b 0xeb214ec29d0e99 0x177435b445f845e 0x2b62ee80ac88db))) (q (q (w 0x129e0568d2b0ff1 0x1722255c5091081 0xd041d644c186ae 0x672261c31f0646) (w 0x24c69144d58296 0xd4c66a44e3900a 0x14f61bd84eb86ae 0x151e27089251741)) (q (w 0x4f22b8c8cf0339 0x138a2dac47b08e6 0x23ac40a45c79742 0x104e38284128b93) (w 0x175e2f985090f4d 0x18621fec01307f9 0x18ae17085c10f46 0x18ae315899707f9))))) (q (q (q (q (w 0x186a316c1cf0525 0x6a4571463f85ba 0x19162768d468c87 0x44c424884f0f02) (w 0x142442b464981ea 0x1e140a58a8c8ca3 0x148c1fa4661834a 0x157c29e842a8cdb)) (q (w 0x148c2f08d388a7b 0x363c5ca8cd507ea 0xa7439c46b1846e 0x199420886990e76) (w 0x340c2e38547029a 0x19ac2da85ad02f6 0xc9463c8ac10a12 0xd9c16882cb05a6))) (q (q (w 0xcc32180930d62 0xdec29e837f046e 0x774126429d8036 0x1a6449c8311061e) (w 0x52c54686650cd2 0x34b43a28d8f0f0a 0x1eb441887ef100e 0x190c049829d10c2)) (q (w 0xdec11b83250066 0x77600d837f04ca 0x4c008841708d9 0xfd4291860f001a) (w 0xdfc11b8c7b09d6 0xa7600d837b06a6 0x2a82236ca931581 0xa7600d81dd053a)))) (q (q (q (w 0xfd465e85230759 0x19121fac62119aa 0x103c2a34107820e 0x340c0498b170a7b) (w 0x19ac2da85ad02f6 0x363c16982cb05a2 0x2fa41fa850906f6 0xcc1bf837b046e)) (q (w 0x2f7c14e81dd0036 0x33542e0851683bb 0x312c479429d8c2e 0x158c24c89c085a3) (w 0x6a423644998c42 0x1d2322c01b0b6b 0x325420883310d26 0x22743758513192e))) (q (q (w 0x10442a346b19a46 0x1ac439d877b100a 0x24c3228509137e 0x6940d482d10066) (w 0x772168c01b03ba 0xc2a2dac01b0b6a 0x1ac6399817b04de 0x1ac42a383e71a05)) (q (w 0x1bac289851511ba 0xcc334889d1376 0x171c3bd43e78a12 0xf9c359cd230d63) (w 0x2d040198093034a 0x142400d81dd0352 0x6c1bc82d10b6a 0x13644f088dc87cf))))))) (q (q (q (q (q (q (w 0x22744dd86eb0a26 0x142435985b58cd2 0xcc04981a50c8a 0xddc13281a91682) (w 0x77416883e70036 0x1bdc46786b287cf 0x11b428489bf0a26 0xf143e2446d8126)) (q (w 0x2d0423646458296 0x6a40d282d107ce 0x2f7c00d803303ba 0x1ae4322801483bb) (w 0x4c00883010aaa 0x32bc29183ad001a 0x5631089ff19aa 0xb4630b83eb13ad))) (q (q (w 0x17cc2aa84cd0985 0x33541a183ad0e0a 0x30ac551837d1942 0xf9e31081a9051a) (w 0x11b61a181a506f9 0x11b41bc833f0bad 0x328450c837f00ba 0xc7a236cc3f0c42)) (q (w 0xb3c61c85391a6e 0x19ac48684a9067e 0x26d452d850b0be6 0x1f242c48b508987) (w 0xcfc6fb8d2d0602 0x312c4da8a5b064a 0x30c03743018512 0x67c05181d9003e)))) (q (q (q (w 0x233c325824d033a 0x104428986f7128e 0x210c42082b909da 0x1fac3a087a5105a) (w 0x1743d38781109e 0x130c284830106f6 0x24c13286211896 0x296c1f3846d0512)) (q (w 0x188464e85f280df 0x104403a40a399aa 0x24c0bd8d030a8e 0x296c0378d7512ee) (w 0x6c01981dd07ce 0x2a464e83ac80df 0x1e2203accd50c42 0xeb43d38875020e))) (q (q (w 0x1f240518cbd0a12 0xd045ce8cd51a5a 0x41e3108345067e 0x83c2c384cd0d3d) (w 0xde40d4829315ba 0x188452d810706f6 0x1bc0ee801b0066 0x41e2768c3a80df)) (q (w 0x1884650849907f9 0x3354336870483b3 0xb2c0ec823703bb 0x6c037864314ea) (w 0x2bc29183fc83b3 0x29d2057c35309d6 0x2bc1fa83018596 0x76400d806f0a16))))) (q (q (q (q (w 0xb2c0ee43e7846e 0x1bc11b83e7199a 0x2be1ab80ae83bb 0xba4502810b0375) (w 0x347c5d443e785d6 0x52c399446d85da 0x12665f6826f0e76 0x1002261c0930e41)) (q (w 0x75c261849918a2 0x38141e283e708da 0xfd411f82311382 0x7643108b410602) (w 0xdfc0d48093034a 0x142c057803303ba 0xfd60c1801b00de 0x6a40498b411509))) (q (q (w 0x1d144d387c48987 0xf144df84c310ce 0xb2c00a89c106ae 0x6a41fa8509199a) (w 0x7640ee837f034a 0x6c03780330c42 0x31241788616802b 0x171c64b41d98abe)) (q (w 0x1a2c31b891b0a26 0x776049824d0126 0x1e1419886e91a45 0x77440389a710da) (w 0x7620eec093137e 0xb4430d41d98512 0x764149823b0b0e 0xbb414a81d703ba)))) (q (q (q (w 0x18842858113199a 0xdec0d48a230066 0x1bc00a837904ca 0xa7421541d98036) (w 0x7761bc82890abe 0xb8214eca7500dd 0x33542c482a50bfe 0x92c0fe85551c0a)) (q (w 0xa2428482650c42 0x67c334893907a6 0x11b407a81330126 0x19fa168c1a905da) (w 0xb862fe8af90a2e 0xb82178cd811005 0x26d438282cf054a 0x6744bc82f085c3))) (q (q (w 0x9321fac6371236 0x255c04983f50d16 0xa7416881d705c2 0x994511828903ba) (w 0x541bd81a906f2 0x1424019801b00de 0x2d0420041dd83b2 0xa7636781a90126)) (q (w 0xa7440386610e89 0x75c126868b0c6e 0x38141e283e708da 0xa4c117823b0b0e) (w 0x99404981d903ba 0xdec51183790352 0x1bc3108033002a 0xc5453a40158036)))))) (q (q (q (q (q (w 0xff466a85230a9e 0x766310833f0682 0x28c107869f0b0d 0x18842858ccd0542) (w 0x75c6af89a08147 0xba4502896b01ea 0x256c02e41dd85d6 0xa843108cd70f4e)) (q (w 0x2b74266858680bb 0x28c66881dd00ba 0x7641bd837904ca 0x188400a89b714b6) (w 0x1d0a00ac01b00de 0x216200dc7330a8e 0x144a02ec78d0a8e 0x246c2718d231836))) (q (q (w 0x9bc126868b0c6e 0x24c5a0801b00ba 0x17644b82288037 0x1be1ab835307f9) (w 0x28e18f896b02d9 0x766024833108d5 0x21cc41b878d101e 0x76214ec88f0f76)) (q (w 0x217c42987a9105e 0xde20ecc8050f06 0x1ec430c42d18512 0x1d6a215c5c505c3) (w 0x1daa235c7630fa6 0x1eaa236c7590bc2 0x130e0098011001a 0x6ac143842b07f9)))) (q (q (q (w 0x10ae037837906f6 0xc7c4b58cc505d5 0xde41bd81ab19e2 0xde414681aa8b8f) (w 0x256c1fe45d786f6 0xcde43a83368c8b 0x19865ad840f1455 0x24c207814b1459)) (q (w 0x19fe3a9876d0eb6 0x2ba178c2f11b11 0x2be2858245068a 0x33c41758ccb03b9) (w 0x18aa0eec37904ca 0xdec1bc81ab050e 0x2be1228015015e 0x540578c710855))) (q (q (w 0x151c60c40af848a 0x305c4558093081e 0x103c46e85108857 0x1acc44e85b50dd6) (w 0x14f22dac5090126 0x10ac2da453d8126 0x175c1bc85c704ca 0x14246248245002a)) (q (w 0x1424624806f015e 0x12845df442b815e 0x17142fe86190c2e 0xde40d5828707fa) (w 0x1bc2848c4906f6 0x2bc2848c490856 0x2d02057c245002a 0x69c6b4442b834e))))) (q (q (q (q (w 0x130e42a84c28b6b 0x16d42b6828913a1 0x6ce1ac86210366 0x1f4c315c49d1025) (w 0x186a235cc1908d6 0x2d0431f46b38302 0x6ce1ac81b30476 0x1cc231fc3590c89)) (q (w 0x144c208874f093a 0x18fc6d186458a22 0x91400a82931896 0xdec0d386f70366) (w 0x24c20d835906f2 0x2bc1ac837904ca 0x233c3258120815f 0x23ac50387fe8243))) (q (q (w 0x20640a285091036 0x1bdc4678b5b033a 0x144c26c8b148367 0x206231fc44d0366) (w 0x23ac3ff464b8a12 0x24c31f875c8d7b 0x18fe1228015015e 0x142458786bd1035)) (q (w 0x2d6c0ce8819028a 0x136438588248d7b 0x1ba628a8511081e 0x122424e8b491051) (w 0x227437586e90dff 0x2bc049875d0d7a 0x18fc6058245002a 0x1244325463f815e)))) (q (q (q (w 0x151c0d985151036 0x91400a875d089a 0x2d6c5d084508367 0x227437586e8889b) (w 0x24c31f877d089a 0x2bc12280150eba 0x54057875d0dfe 0x1df40d98c0b048a)) (q (w 0x2be05780930c7e 0x22520d9c74707c9 0x1f4a1f2c773093a 0x1ac2226c6f7119e) (w 0x12cc22684518126 0x144431fc6f7119e 0x11aa325c4b3137e 0xcc4305872d119e))) (q (q (w 0x1d6a358cc170966 0x2bb4455462b8c56 0x144c61d8557080e 0x188431f86b10c8a) (w 0xf9412280150c56 0x12cc4df8245002a 0x1dc2325c64b0d63 0x1dca374c5d516b6)) (q (w 0x233c37446ff96b6 0x2cb43a746e98dee 0x3062384c4110baa 0xbc2399c4930a12) (w 0x213a178c4e30a12 0x1d2e4df85091b0e 0x144437b88cf05e1 0x1ccc37487758e96))))))))) (q (q (q (q (q (q (q (q (w 0x1d4a374c245002a 0x5437f84ed16b6 0x13b43c846ff848a 0x11942ea89410f0f) (w 0x1f0607f888e8f47 0x106a3d1c7a30a21 0x211637b87eb8126 0x145428884df1929)) (q (w 0x1912466c8451163 0x23341f2884509be 0x17f2422c245002a 0x9943f548cd95ee) (w 0xff2469c6f70fd7 0x26d4144822d059e 0x106c1d2422d8bfa 0x2d0428984df111e))) (q (q (w 0x24c4588489045a 0x211446983a584ca 0x14243a0484584ca 0x1c2446cc4110e86) (w 0x1ccc28a837b034e 0x2162384c245002a 0x122411688490a12 0x1c4428a85130616)) (q (w 0x24c132841b11b2 0x1454208883c8617 0x14b45a0897e91e3 0x12242488c6f045a) (w 0x5420d871111e2 0xc2c2328265048a 0x211446980930e12 0x106e1bc837b034e)))) (q (q (q (w 0x1c2644784ed0f19 0x2116288867f0cc2 0x124458d85db0edd 0x91400a88450912) (w 0x211424984910eae 0x23c6122801508ca 0x203c19b8c7f0f19 0x30ec332888f17da)) (q (w 0x23c6478874b05e2 0x23c20ecc9bf03b1 0x3d46af48d391a6 0x23c617482eb03ae) (w 0x35942fe83fd059e 0x278c28884890d62 0x6ac14388d30c7e 0xde4132841b0bae))) (q (q (w 0x106e122801506f6 0x1d1a31fcb410a29 0x59458783fd0822 0x1d1e46c84650a16) (w 0x1454244822d0e65 0xc2a116c2890e8e 0x2b743998165185a 0x6ac11682930c7e)) (q (w 0x21d2116c245002a 0xa3428a81dd081e 0x35940ee430b86f2 0x8b418584890e66) (w 0xdec20d8245002a 0x137c1f241dd86f2 0x22c41d2822d8c8a 0x21d2185c245002a))))) (q (q (q (q (w 0xa344f185c71876 0x774259830b034e 0xdec20d8245002a 0x124442741dd86f2) (w 0x1e1c44a430b8ee6 0x8b611688b0874b 0x77437b87eb06f1 0x145458e884483bb)) (q (w 0x91400a86210eea 0x1d4c083876c8837 0x21243a58c3a820f 0x41e18581070922) (w 0x144c20184690e95 0x24c0838591080e 0x91400a86210a12 0xbc437f8a608617))) (q (q (w 0x1b4408388cf0b22 0x106c0ec85090616 0x41e12280150c42 0x2d6c3a9814b0eb5) (w 0x1bdc46782f11b12 0xd541228015020e 0x41e0ee823f046e 0x101c2c88c3b0539)) (q (w 0x7664f186210a26 0x24ac22881591889 0x76437b86eb119e 0x8fc08384b313c6) (w 0xc041fe8355046e 0x7741228621136a 0x1ccc3d18774820f 0xa76122801503b3)))) (q (q (q (w 0xa744f186b10a21 0x12cc4568450853b 0xa7437b86e9119e 0xd4416582eb01ea) (w 0x3354336429d83ba 0x762178c24507fa 0x192c12280150dd2 0x41c14e82f106aa)) (q (w 0x245443c410783ba 0x2f0c37984ed093a 0x1d5c66a85250f12 0xd0c1a083fd0f92) (w 0x91400a8107067e 0x1e9a083c1dd064a 0x23dc42e41d98baa 0x4a601c812883bb))) (q (q (w 0x144c14ec40f1155 0x177c42b42f18a22 0x1ca4427430b907e 0x11a6248876a8837) (w 0x1422e3c99318c9 0x206c028c5090fae 0x2274375851109be 0x20ac3ae80930d7a)) (q (w 0x91400a80af020e 0x20a46ae85fc8c7f 0x1d7431f8489093a 0x91400a80af020e) (w 0xbac3328d7e8c7f 0x12414a814b18fe 0x20ac31f877d09da 0x1ffc40f88170f3e)))))) (q (q (q (q (q (w 0x1442325c0af020e 0x14440d84df089a 0x1cf2028c7ff1056 0x101c208882501fe) (w 0x1bac226c5131876 0x206c26f87d3113a 0x14424888190a12 0x5441587ff0eba)) (q (w 0xd8c3254051848a 0x41c0288c0b0c7e 0x5945874051815e 0x137c276881b0efa) (w 0x18fe5048b5a86c7 0x1d7428488190922 0x1df2325c245002a 0x20a2336c6bd1742))) (q (q (w 0x1444244849d0bfa 0x24c336889d0dd6 0xc41b1864b1036 0x2bc083875d1056) (w 0xc7a018c245002a 0xd2c0b2881917f6 0x13b440d877d0a12 0x78a1b1c82b09be)) (q (w 0x92c12785d903da 0x19f415681fd104e 0x18a41a5831f0642 0x3e43be814502ae) (w 0x67c5d0819d0186 0x144437b8947119e 0x206c40b879f05b2 0x91400a875d06c6)))) (q (q (q (w 0x10020f6c0af020e 0x18c44cf86bb0812 0x67406180f902ae 0x1bac46786c9033e) (w 0x125c24d844d0dee 0x192c40d809303da 0x1d740188c0b06c6 0x205c3cf8245002a)) (q (w 0x1440578107103e 0xcdc0d38b928063 0x188c2ba88451682 0xd541bc40518a2a) (w 0x2112057c2890f16 0x1444fa80af0856 0x47428a85df081e 0x233c5ad405189da))) (q (q (w 0x1c12028c0510dee 0x14431f40af9786 0x69c55a40518e52 0x24c5a088c0820f) (w 0x1244300805083db 0x2cb2028c36b0062 0x1c144be436386b2 0x36d450e835309d6)) (q (w 0x1984441442b8b72 0x23a42ef84911896 0x146028872908ca 0x35459d854b1425) (w 0xbac08c844d9196 0xc641568cf90c46 0x4741b5803100a2 0xccc0d5405188ca))))) (q (q (q (q (w 0xdec1bc82870476 0x13060e784c08667 0x175a31fc3410e6d 0xeb4385837b0302) (w 0x130466b831d063e 0x13061a2895b1896 0x175e1b5803114fd 0x168c2d387b1099d)) (q (w 0x48436845498a92 0x154c1e28b910802 0x994117823b0a92 0x1ee40d383790e82) (w 0x124049840f0f02 0x200c474884913ea 0x213c3d2882d1086 0x48614a811d0f4e))) (q (q (w 0x1bac0218c6d05e1 0x66c203889d016a 0x1845d580f515a2 0x5ac645828700f2) (w 0x51426c81810356 0x72a2a4c4d7099e 0x27d42a483d314e2 0x48421c89a90e0a)) (q (w 0x188c53a82a5055e 0xc408e805114fe 0x2eaa090c24506d6 0x15261768487006a) (w 0x13640cd88bf05e1 0x192e26b84cf028a 0x1bac61d8a7f1091 0x200c26f87d3113a)))) (q (q (q (w 0x2a42330c83f109e 0x19b62fe85fb094a 0x233c22888ad09c5 0x26fc28884518dee) (w 0x17fc24481ed034e 0x31b42a48a9101ea 0x1c144fa866d18b6 0x9144da8a75054a)) (q (w 0x19f61b580310aea 0x154c11f823b06f1 0x137c6a346b18422 0x1ac426187c9066e) (w 0x7a40df82ed01ea 0x64a19bc24514ea 0x1af61aa83790472 0xa1c05a823d06f1))) (q (q (w 0x13fc35e81aa847b 0xe3438289f5047a 0x121425888b90712 0x32a41768035004e) (w 0x289a11ec137022e 0x130c3e489ff09be 0x26fc22882f08dd3 0x13fc37486bd08a3)) (q (w 0xf441e28c5501ea 0x7a40df833705da 0xa942d380f1047a 0x19f42ba824514ea) (w 0x10f41b580310c46 0x174c438423d886a 0x1af63828cc3066f 0x144330811d0479))))))) (q (q (q (q (q (q (w 0x8f6090836b0062 0x18ac1f280bf1831 0x11440d38b4103da 0xa9438280f513ea) (w 0xc41228a750a92 0x2d0434b445186d6 0x26a422846e98126 0x4742ba867d047a)) (q (w 0x188c02881210cc2 0x3082090c36b0062 0x191411680d11832 0x8b62e4885e81a3) (w 0x204a11ec3550b69 0x217a228c80d0ba6 0x22322dac81502b2 0x145447188c70ba6))) (q (q (w 0x19161f884fe8b93 0x198608a81170381 0x4861228a4b0241 0x6ac33ec35106f1) (w 0x1bfe0e78aa10526 0x1bfa385c24514e9 0x1243c081a714fe 0x1e9441688431006)) (q (w 0x19b2394c245109e 0xc4394866d94fe 0xb2c167837b06d6 0x1c2c14a80d7056e) (w 0x1ca60908051023a 0x127445285d91121 0x1dd608e81ed0e8f 0x1d3a3a3c11d0e8d)))) (q (q (q (w 0x172446387878ba6 0x172644e86eb0a2a 0x1c2628a840f0e11 0x227437582f10e8e) (w 0x1bfc0d3811d15be 0xdac018824514fe 0xdec39480f5023a 0x35c15b82e71326)) (q (w 0x14ea385c70b0242 0x1ca617589b514fe 0x1ca23a3c4110e99 0x1e42394c36b0062) (w 0x1f0c43d88950092 0xbb23d1c8131076 0x174444547a58e16 0x1f5e049824c8f73))) (q (q (w 0x1a2c48d87090a21 0xde40d382650fae 0x1bfc17582cb06f6 0x176444946ff848a) (w 0x155c26c839d0c16 0x33bc26983090d82 0xf140ba815b0c62 0x12640db81fd00a6)) (q (w 0x93412781450802 0x251c2b886c912a2 0x3dc37b86eb0dda 0x2d043ba83810a2a) (w 0x56e25980930dd2 0x144464187b90749 0xe94025879082eb 0x204c41d87c3112a))))) (q (q (q (q (w 0x12c64287b88097 0x141c26983c502ea 0x56c050823d1916 0xe341d186ff001a) (w 0x115422284b10712 0x23a44f584850912 0x7a40058017006a 0xc412287a503ae)) (q (w 0x484385872906d6 0x12e2eb811d00a2 0x2ef2050c28f0275 0x4ee24282ed006a) (w 0x26d40adcbc908dd 0x24c20788c082eb 0x29d2237c849074b 0x2bfa360c9b50a76))) (q (q (w 0x2d3c548838b077e 0x1bfe53a82a10dd3 0x222c384c5d91105 0x175c37f80a08e17) (w 0x12e0258121048a 0xbaa090c35705a1 0x10e42a442d18e0a 0x13440348ba88e53)) (q (w 0x103c46e464b8c96 0x10e43258a748eeb 0x24fc08b80f50856 0x145426c87750857) (w 0x2b7c44e86eb0a22 0x91423781ed06c6 0x11be07a836b0062 0x215a199c3570665)))) (q (q (q (w 0x11ba325c78b1bc2 0x12c2eb8051023a 0xccc39487a688df 0xbac152836b0062) (w 0x20fc0ac8c808667 0x2aba394c8491006 0xcdc057477586ae 0x1e423d2c2eb05a2)) (q (w 0x14f6446885d0a7a 0x152462d87750f49 0x14408e83330e52 0x12c1b580310bae) (w 0x14623782eb054a 0xcce2408d01090d 0x149c1bc82650b05 0x1b3429e840306b2))) (q (q (w 0x1364334842b1376 0x24c2078d47033e 0x25844558493110e 0x12241b58031048a) (w 0x2634235442b81ea 0x24c2078439072e 0x22ac2498549090a 0x1274215848912c2)) (q (w 0x4741b5803100a2 0xada028c5d70096 0x10ae53a866d059e 0xdac0188245022a) (w 0x1524465842a88d7 0xdac018824508d6 0xada215c3190142 0x31940f48a750016)))))) (q (q (q (q (q (w 0x11be2fe85c508d7 0x6f2028c0510855 0x152c50988cb19f2 0x33cc156831f00ce) (w 0x2b72215c623068a 0x335c0d58b070302 0xde41bd8a7519e2 0x33ea336c34512b6)) (q (w 0x19b2394c34512b6 0x12c028811d048a 0x160c29384028097 0x19b60ac830e80a3) (w 0xff2009c0131c0d 0x25ba3d2cd8f06aa 0x1ee604488e304de 0x1e323f5c23b0525))) (q (q (w 0x20dc3dd88730092 0x2012401c88f101e 0x207e3bd8819829a 0x20fe4da87a51445) (w 0x1d3a421c5d10ee1 0x2852422c88d0f72 0xb4c1bc484f8216 0x14a45a348ab8c5a)) (q (w 0x100a458c26f0f72 0x251c364824d0a56 0x2f8c45cc7110e0e 0x12242ff852d04de) (w 0x29fc3b6841d1162 0xc4398876b0112 0x1f5a458c04b06d6 0xbb40ce81d70932)))) (q (q (q (w 0x1bdc07a8947119e 0x24c41f851503da 0x31cc28941ed9682 0x1ac444e80690dd6) (w 0x3d40878ba915be 0x30f42e683c3027e 0x29d43828a9118b6 0x2c6c2fe8b41136a)) (q (w 0x7b424485ff107e 0x9141b5803114fe 0x91453f86c11162 0x1d5a0f6c36b0062) (w 0x1d4c11e81a71726 0x1dcc53a82950092 0x1d9c3aa875f0eb6 0x1e9418083668933))) (q (q (w 0x6a41bf837b050e 0x9144da81ed0932 0x9bc2c141ed8096 0x1daa180c52f083a) (w 0x12c24cc7710ba6 0x1ac608988e88b9b 0x174c44187b90e91 0x44c17681d7108a)) (q (w 0x7b42e685d711d2 0x17340d28aa08d83 0x1d4e0f682450bae 0x1d04423870f0601) (w 0x7a400d8cdb07ea 0x123c32482ed03ae 0x29d414a88030f46 0x12241b58031048a))))) (q (q (q (q (w 0x175c0f685cd0126 0x7b405086c10ea6 0xc06049824a8037 0x29d21fac1ed0b99) (w 0x91411e8d8f0d7a 0x27d436283668b9b 0x6a40f685cd06f6 0x2841fa82450036)) (q (w 0x2f1c24c401b83da 0xd64511804b0ed2 0xbdc2ff41ed8036 0x1ee41268489117a) (w 0x10740448c6503ae 0x18b40f6876f1086 0xde41b182650e62 0x288c2eb876d048a))) (q (q (w 0x7b6025801b06b2 0x6c4b084890cfd 0x12642eb81ed0096 0x17643b542f78096) (w 0x12c17b876f06c7 0x213424488ba8097 0x100c1cd8515072e 0x19a444e86cd0dd6)) (q (w 0x14f4049840f033a 0x52c17bc88d110e 0x29fc37a88130f22 0x6c1b5803103da) (w 0x151c21c885687eb 0x44c049840f0a92 0xc4473878b1106 0x12c0f685d306d6)))) (q (q (q (w 0x1e0a0f6c3f50bae 0x11ba1faca31115a 0x7b405083190952 0x6e122801b0096) (w 0x12e00d82451495 0x6c12281750dfd 0x92a025c04b0142 0x23f424241ed920e)) (q (w 0x126610c80ee88df 0x8bc50081811595 0x292c26082930fd6 0xd141bd81ab187e) (w 0x130600d804b048a 0x56e1a2895b02b5 0x8bc5008d0b1595 0x292c0ad82930fd6))) (q (q (w 0x296c1a28c3f048a 0x56e00d804b0982 0x7f40a2809303d9 0x56c6788d27063e) (w 0xd144ad8c3f04ca 0x1e0200dc04b0036 0x10a025c78b0bbe 0x2c605880b7077a)) (q (w 0x35620adc355131d 0x142466d42938482 0x130612287ce877b 0x5c229ec5211a85) (w 0x35c66541718c42 0x175e3108c228b9b 0x1bf2324cca11355 0x146c381467f8a32)))))))) (q (q (q (q (q (q (w 0x1b0628d87008d7b 0x19ba2aec51b0ab9 0x3414190466f83a2 0x14ee4da853a8dfb) (w 0x26e204bc579012d 0xa2c33747019942 0x1c0e20884008cdf 0xeb201dc38b0075)) (q (w 0x53c13a470f846a 0x7660ec8cc284eb 0x15261758c590a91 0x28c2398c01b12ad) (w 0x156c435474181fa 0x2fe23a9c01b0ab7 0x4a3aac341067e 0xcfc057800d0022))) (q (q (w 0x4e11b89b50bce 0x153a3abc2ab037d 0xdfa3afc5170af2 0xca3b3c0330506) (w 0xd544a547698af2 0x1e0662f80328edb 0x1a123d2c5d310d5 0x1f3e01987b98036)) (q (w 0x24d23ebc3971535 0x21aa299c5330a62 0x10e426847a38f46 0x20fe00d87809007) (w 0x317c019801b0c4d 0x2116105825e9087 0x24ac18787bd16a5 0x9ec1bc48b19186)))) (q (q (q (w 0x1db469d48d386aa 0x23762e9888291b3 0x15e4019801b10d5 0x133a421c8430c46) (w 0xcc46d949018872 0x24664678af4920f 0x1dec39d80891741 0x31843824935900a)) (q (w 0x2506518878a9277 0xca4a1c2ab1a29 0x24bc3e949458ea6 0xba4128831c9297) (w 0x32f24a9ccd7129b 0x58c56a495584a2 0x258e1578d1492bb 0x1ac12f8a9d1851))) (q (q (w 0x25be2e98d3a92d7 0xcca4b9c1bd1979 0xabc08a85ad08ba 0x1ad24bbc43d166a) (w 0x1dc0d649798ba6 0x282a4bec0b9016a 0x5140b48161184a 0x22924bcc9791492)) (q (w 0x3d44bc897f8ba6 0x284156897705d6 0x246c641497991d2 0xcb46b7898d8d56) (w 0x222441188830ed6 0x25e442184510ba6 0x1ac44fd497992fe 0x2eaa358c9790142))))) (q (q (q (q (w 0x222453588570872 0x239c22885d30226 0xcc421807304da 0x317c4bc86b10142) (w 0x137c25b498f91ba 0x17c42f4832d10ae 0x222225bc4510ba6 0x1cc25b89978ba6)) (q (w 0x197c08984810872 0x2844c78489091e 0x12de42189790d62 0x1ac6190834d0bc9) (w 0xd241a681691af9 0xab41098cf30646 0x1ac410685e492f3 0x38e071817c8bcb))) (q (q (w 0x23a20bec5570c39 0xaac0de461d9286 0x236a18fc321063e 0x106419c46b18d5a) (w 0x3dc28a85110c62 0x2cf42c14339893a 0x1bdc2f786b0931f 0x103c1368515131e)) (q (w 0x18d446d46b18066 0x9b42f685f10b06 0x1cc3588635881e 0x197a358c0331086) (w 0x263e244848f0902 0x1792358c6b111b9 0x84c2bc854f0a46 0x84c19182ad0a2e)))) (q (q (q (w 0x144419280e29343 0x1bac03b83710256 0x172418186550d4a 0x66c3b58667113a) (w 0x38e07a81130c96 0x424223811d0665 0x1c36a86530862 0x23ac00e80c70c62)) (q (w 0x1bdc21388cf115a 0x760ac8511146e 0x1a9435d8b791645 0x66c520889d0832) (w 0x2de42db85f4818f 0x2564356871d0a6a 0x189437b86ef0e26 0x31c07b80f90672))) (q (q (w 0x1252063c1590606 0x2d1c3a48d3b0346 0x2ec2e983750bde 0x42181c8e7051e) (w 0x9e43a481a3092a 0x2634181433990e2 0xa3c05d85d30672 0x1e2c063876b11ce)) (q (w 0x136426e84e109b6 0x215c0ac80e3003a 0x239c023860105b2 0x20d43db85d50ba2) (w 0x2da200ec5d310de 0x136427c876b1336 0x10e46a084d10226 0x24ac6c840c790e2)))))) (q (q (q (q (w 0x2a9a071c1590972 0x1434270878b0672 0x263c21380e309b2 0x17c445281130176) (w 0x31c42b801d0bda 0x239c14784510ba6 0x764d0884300e6 0x15e4063c2170e2d)) (q (w 0x1ac400e84b68607 0x21c44bc80a0803b 0x160a19cc1610ba6 0x2a7220cc3750bde) (w 0x26ec20c82650af2 0x145437b86f10d5a 0xe8447d80b68863 0x99413c87490346))) (q (q (w 0x17c421c8aa702de 0x1204242828f0bda 0x123c452865f0226 0x174c20784310912) (w 0x12dc421833900e6 0x18402d800f0d62 0x16b200ec01d00ce 0x258c1474073886a)) (q (w 0x742e986b511d2 0x8541558322803b 0x3545d588e88673 0x13e4268443181ba) (w 0x7600e88dc892b 0x1b0a25bca490141 0x12de25b85358c3a 0x19a44dd86cd00a1)))) (q (w 0x9b420787d30126 0x217444387e11026 0x22344218829096e 0x23a40508ad5003a) (w 0xa3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406571143),(8,125356406571147),(9,9187347847351838892209),(10,14966702233),(13,106115153797167),(14,74962256253162121000329313),(18,16644571200),(23,999917328870269063),(24,1004403328727646255),(25,1425454),(29,14295900304),(31,563003285842878523),(32,136901480054956),(36,309515236545801054768156917789),(37,14362574876),(39,91284893901607603404111910),(40,5030631860026606528324773677678689),(43,786519),(46,430846659170246546517828001809),(50,31339772772399),(53,1094495120404078731),(54,97018695353035392436002830),(55,1139536063003861175),(56,9187564047075276095689),(57,1099011914171326642),(58,1004422575752052874),(66,1139547611231264925),(70,436899747497435195),(75,842269348726972551),(77,11678122127),(78,1139534965237194939),(80,2031858),(81,8043627195683594010770),(84,1017936125963354250),(86,1491059),(87,98968060395640),(88,53198639705774138227523718),(93,1094492919233421465),(95,4612122917624391098390),(99,1071980970826391691),(100,52174511276858908223245567086349860904),(102,127242468005662085500534803),(104,106394770402113081545195617),(108,116009685147786),(113,4169401060405856059451),(118,846779546565230738),(119,100615112966278),(127,1085490119702847633),(128,136903694655667),(129,12483239994),(130,14631223386),(131,1085473625686122641),(141,122609976393818),(144,139104395731117),(148,46528334626506628647457288874960748550),(154,1071969424813433002),(155,119859250946183),(157,8191327264456335278230),(163,1360181098864492558),(173,1085473624679514269),(183,119859250954395),(184,1004403334030155911),(186,9187564022332975931566),(189,136351656935452),(190,1139544860908814445),(191,14020088505350335438901),(193,1753184),(200,4496506894),(204,4169450602750603173935),(208,173174826385422),(217,98967590404112),(220,282280554095039643588122443794),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(234,10588723865274370416666),(236,136353804615852),(237,2089335797133173826439968242941962),(238,16644784218),(239,9187505488183344824501),(240,4612231007314721120316),(241,10847144912192706764806),(243,12215238823),(244,11678310534),(245,12215181446),(246,216198623455821838),(248,1085495067303846033),(249,1621361843598065703),(252,63140865388219903148654454255768895554),(256,76171514087164425658622131),(257,94911671369464737698267180),(258,1342104577746755594),(269,837765199746654346),(274,25942769225122153660684405521167855167062856146970),(276,4169428081451716706321),(278,10552672637127211581454),(286,106114483200145),(291,126039482375448200147902523),(312,16617053857906804223007045228454756369),(314,3579078226249758760989),(327,1982585),(328,4868293345967603203088656224075916),(329,138554573168781),(331,14020088509750865256508),(333,1094477526070509718),(334,9150666008039900520529),(335,11289920813158069854226),(340,1099011913835520147),(345,837769598330101906),(346,942176),(347,1089973376486105234),(350,166029410197518),(351,36272091640008663909163026),(353,1071969424813547693),(354,1982560),(356,8781713148458265034890),(360,1026921332435419286),(366,193528878342224),(367,11585379519488806314010),(368,9335174031759029797016),(370,7017998479299053705291418459914246),(375,1085490119501545617),(376,12987624852550708895836),(377,1134963187700703323),(379,614091710584229987971991199770),(380,1116998270905163831),(384,166029477404714),(385,124259512213643),(389,14631485530),(396,1982678),(397,1049458024551973016),(399,6936818045460759527558),(409,74961592138866218084008086),(411,1876089),(412,842273747377537171),(430,41875144472763757057525538908229812372),(433,10201489432),(434,12215091228),(436,292766964282212369),(451,14794739153262386675778),(461,1504258906229702670),(462,12027736550504451858438),(466,508960090112778262),(470,125356406571179),(471,124523196739434889154707464),(475,62871485144761566481203340),(477,16711819465),(478,1094495120471548039),(485,1486237360156401674),(495,72845455256526777952116878),(496,125358554284109),(498,9298275989428407902297),(499,100617260572810),(502,130857051988138),(505,1135039063399211180),(506,1288149350664855574),(510,125356607963308),(521,9298276039463166967980),(523,9003105606937009897652),(524,111232981865750740874043440),(525,16913186940),(528,1085492868750647441),(532,8006323827735697784880),(533,9335146998065228374199),(534,9150674997646566547539),(536,1117014763781644422),(544,1121530463943147702),(545,10293733599277256081474),(550,8966194082950402990227),(551,136905507012789),(552,16644522042),(553,1085473625216540847),(559,125356406612139),(564,684603224963620951),(565,1089973376687440046),(566,12215058456),(567,8191327264455731241110),(585,136353804386393),(586,9335052420824926757018),(588,842273747109036166),(593,1026940026482163865),(595,1982646),(597,122610244124758),(603,9150427334305905688696),(607,508963939007823920),(608,1080969473349263407),(609,119858848432218),(610,1139547611231699126),(618,157234122432526),(625,10552519497145681395759),(629,139103456207037),(631,119857237680263),(632,1139536064883155144),(641,138553297944732),(642,8781713156704870924464),(651,1982691),(665,18777475348516194467834805788690710562),(666,9150427334304831946872),(667,13282196222757367775272),(669,1135044011537334451),(670,1094502817254269082),(671,96723363809133160428929071),(675,436899197002948622),(676,73148203409429978859077782),(685,16644980832),(686,37480722217142522764345388),(696,29058351118),(697,1135039063399170220),(707,130855441146029),(709,1049453623887872142),(719,1017936123883004058),(729,14020088512500852293692),(730,1135026965348057115),(739,1089975026156232870),(741,21543215118),(742,103366643605651),(743,1135043461982617780),(747,1004403334030155942),(754,9335079424828692971659),(757,4612231007314788229180),(761,8412697185146740506780),(776,134706416558269),(786,14351864145614343323654),(787,991328),(788,14499438098204019736582),(789,9150422813660022513722),(790,1080963428250927248),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,4464621025927891525679),(795,3514655),(796,3547451),(797,1292601820317581404),(799,1094480824873967789),(800,3318025),(801,132504104411281),(802,1135028616763703505),(803,3481873),(804,1117025214712873136),(806,14499591230488700059682),(807,3186967),(808,122609975738458),(810,3449113),(811,3547417),(812,102815814008966),(814,3416349),(815,117660630597718),(816,1022435325195247754),(817,3023135),(821,136905573982361),(822,1414180314800414770),(823,9187564047073665196177),(824,2515266397298923014271456770277404),(825,14499591248083033849922),(826,3187015),(827,3186983),(828,4612122915974116999197),(829,3186987),(830,106115020226717),(831,297137347494716228791800496162),(832,1032515441575152628765896966170),(834,2031712),(836,216198623187353614),(838,34155991687194967395319822),(839,614054529363309102598229131288),(841,10589552563342484930620),(843,436897547735842830),(844,3416379),(846,4612203982417885093917),(847,8043694750228364476572),(848,3350845),(849,80273610948675),(854,3547457),(855,14942313105852063088706),(857,9335115454173991379099),(858,80273610948710),(859,1089951383434608754),(860,1080944184179867760),(861,15052993570294320398402),(862,33853944717761840547381292),(864,33853944681719847509622818),(865,1116972981198831736),(866,133602945179822),(868,3383631),(869,1711502556964552764),(870,3481935),(871,3514703),(873,282280555275775397087943393298),(878,1121529911972389045),(879,1558296054712582203),(881,3514715),(883,139104396050640),(884,1135044011537334452),(889,1099011914909311159),(890,139104933011696),(894,8154375214670621786268),(895,76171514204273409133043886),(896,8892402621749917253808),(897,1504255606821888014),(898,125356406628524),(900,16107069552),(901,16242311280),(902,8892402621749313249456),(903,130307430187179),(906,9298239962829606625341),(908,12282150951),(909,133605831188693),(911,133605831123122),(912,43985431379982),(913,40686628061198),(915,190771777732688),(916,9334921798841735151766),(919,999920078253867213),(920,1117010368285564975),(921,9150589446846235230297),(922,123617277192009961460531234),(923,1094478076094898349),(928,1288077326143430681),(931,1089950282312065105),(933,9298163401634934923350),(937,1117025761448353839),(938,1089977225380847730),(939,842273747645841542),(943,133056746086570),(947,132504104468526),(948,1957934),(950,869290946961080477),(954,139104597057709),(955,13577925153312285229104),(960,1818670),(963,136349106364432),(970,968374537145409671),(972,819735405792378934),(974,837749804301860922),(976,864771402066083904),(977,9298276008122253246514),(978,16643842144),(979,117659825176662),(981,981864992377716826),(983,80273610948704),(984,1121530462466654360),(985,601707171482019217629267410998),(986,1414228693312036890),(988,136352395354159),(990,134156726722611),(992,76170554820422352447176816),(994,62127373238289),(996,138550546104444),(998,76473745663678469782593736),(999,136352395354286),(1001,157236270161967),(1002,76473745663674071132086487),(1003,999917878961037335),(1005,999917328870719511),(1006,1094478076094898330),(1009,1121529911972421813),(1013,1080994214576504976),(1025,8966117539901095993498),(1036,981886977240703003),(1039,981886983817609243),(1049,8781438404139701903502),(1054,9664389136),(1055,122058744193121),(1057,136354341593271),(1058,1071953480082890894),(1063,100617461899411),(1099,783705507583754289),(1100,1504264404458881094),(1101,125359158403281),(1102,3383583),(1103,2629919),(1104,21542158358),(1105,136347026006112),(1106,136349643227225),(1107,2398346971951317467150),(1108,157784281153584),(1109,9039985566143269421200),(1110,157236270161942),(1111,10552654622728702066710),(1112,8377239354492949303023205873852442),(1113,292764765326065678),(1114,103366643826715),(1115,102261024579611),(1116,13614161041142954975246),(1117,1094495120471548102),(1118,3383599),(1119,2892063),(1120,436897547735449614),(1121,3383611),(1122,9298276039463033012434),(1123,1080943082252017745),(1124,1026940026280878283),(1125,14161469587),(1126,1121530462936424652),(1127,3547423),(1128,1017916331868340363),(1129,106114617548957),(1130,100617059221639),(1131,100617059246215),(1132,7121253956602819747942),(1133,1441214007528063023),(1134,16107118704),(1135,211692274780913678),(1136,12282380311),(1137,1585329197751664657),(1138,68916963040788673358667911),(1139,1753209),(1140,2031830),(1141,157236270161934),(1142,13577312604388260847663),(1143,16644751542),(1144,100617259712559),(1145,2031798),(1146,1094477525801844870),(1147,14630723674),(1148,109962371203209),(1150,13356089511),(1151,14027382918),(1152,8966117539901095993546),(1153,129754184671371),(1154,132502896615563),(1155,1414199006430904349),(1156,157233853964302),(1157,4612208489316651565116),(1158,136904768675993),(1159,1139547611231568050),(1160,1139543212849643722),(1161,292766964349321230),(1162,37783396492990289057349692),(1163,1121530463808848073),(1164,238054401597499),(1165,3514721),(1166,4169401060404111015983),(1167,37782510941179012280967216),(1168,29319845686888028321480733),(1169,2744623),(1170,157786428899408),(1171,3121473),(1172,1134963187700703261),(1173,3383643),(1174,2892123),(1175,2580767),(1176,1134987379708313724),(1177,9298028310144358809756),(1178,86446239720617425618026543),(1179,3579082729848245289008),(1180,3481903),(1181,9335079428127026733231),(1182,1139536612692541596),(1183,16980418780),(1184,1288115262180515862),(1185,118210050842771),(1186,1117025761448353966),(1187,3547439),(1188,8781442908839042203787),(1189,173179188764719),(1190,6936818045462370459823),(1191,76472970805842434749710536),(1192,3416445),(1193,68915708536079325261586604),(1194,623994324130676626219697799335),(1195,16644751456),(1196,14315123807345938333762),(1197,16980418748),(1198,1094495120403964043),(1199,8228094636420488282251),(1200,139104933011672),(1201,133605092679827),(1202,106115422896301),(1203,1116992773347090489),(1204,846779546229497995),(1205,601710798259604159010306146443),(1206,2892079),(1207,12081004665),(1208,129755929600175),(1209,623994324130676623468972294278),(1210,136352328237120),(1211,74962366933644158732271763),(1213,132504104698031),(1214,515041091275998237371667669128),(1215,136349643382873),(1216,2398346971951317434382),(1217,2892111),(1218,9150670557827808493768),(1219,3416411),(1220,1139547611231748312),(1221,2744607),(1224,53332153073678),(1225,103916131229862),(1226,539802914745270831757384581259),(1227,16912449657),(1228,1134992872366907451),(1229,837755299443515453),(1230,8929061886975671803965),(1231,247615514018863101733507317766),(1235,119857237196827),(1236,16309330130),(1240,102265051201563),(1241,869297544702107818),(1242,2040037),(1245,3481969),(1246,1914091971019407408),(1247,138553096110173),(1248,130855441244333),(1251,1094477526070542490),(1252,2028404384168011861222355525255174),(1253,7708108003859339623253832595152956),(1255,130857051578507),(1257,130857051480203),(1258,139104396001450),(1261,1071960626908471438),(1262,1139544860908855477),(1267,869298093920878737),(1268,1094495120404332698),(1269,999917328870465671),(1270,68916963067816319242567830),(1272,626472924476876542457211945160),(1273,16711876713),(1274,12953428128),(1275,1139543212178481356),(1276,1589803657770450970),(1277,133603213631638),(1278,8966117539351138853014),(1279,102266662387770),(1280,1139540462862344379),(1281,999917328870744214),(1282,12282380423),(1286,12282150963),(1287,999919527894032538),(1288,3210003717241516040217),(1289,1094498968359362743),(1291,2842911),(1292,106115422879917),(1293,1292566082363932698),(1294,139104597278893),(1296,12214992912),(1297,106115489833113),(1299,414381198463688726),(1300,12885426231),(1302,436897547735482382),(1303,53332219740177),(1304,157234122432534),(1305,62871522110311706454532236),(1306,190771777732696),(1307,3579082731499056414746),(1308,911224823001645758592762781710),(1309,194069171617862),(1310,436897547735875654),(1311,1121529913046130869),(1312,436897547735482390),(1313,136905506873557),(1314,1657386792527921249),(1315,1139547611231781084),(1317,133603213631662),(1318,118209782268039),(1320,8781668103664690380938),(1321,139104932790485),(1323,228704928890968),(1324,7969961829224554872966),(1325,106115422724249),(1327,37782916774043986845720624),(1329,999917878962176200),(1330,23689642006),(1331,4612122915974116933661),(1332,999917878962176135),(1333,37782510941183410327478320),(1335,11843931153757664575536),(1337,1103507267192979656),(1338,12282380462),(1339,1071986468854644940),(1341,43985162944526),(1343,1974494),(1345,136905573965977),(1346,436899746759131150),(1347,53332488568849),(1348,8191340772507713495179),(1349,851278747542053002),(1350,19193348113),(1352,16108036296),(1354,157784281153592),(1355,136903694917813),(1356,9298240007917235052746),(1358,8781442908838840983698),(1360,1080970025119252624),(1365,9335115476167445512380),(1366,1139536064882999453),(1369,1558361475721682970),(1371,1085498367919333575),(1372,1085498367919333552),(1373,8892402627796627103889),(1374,1139544311555875029),(1376,14362787926),(1377,999920078253678731),(1378,990912328639144075),(1379,183632065593358),(1381,1139516821147566234),(1383,9335137990867450216649),(1384,436899746758737942),(1385,139104395927753),(1386,1094495120403939467),(1387,626471110903657156280055333052),(1388,103366643654795),(1389,6369280803736230665563365718851643),(1390,106115422855322),(1391,19193520150),(1392,1026942225773822109),(1393,132504104468625),(1394,67797402364884203993368181265519886346),(1395,247603725590029681966163705866),(1397,8191327264457543041159),(1399,1139544862318362829),(1400,16712106073),(1401,1026941125792456904),(1403,1121521666105204940),(1404,1121521666105114777),(1408,1441220604597854264),(1409,1441220604597854256),(1410,139104932987061),(1411,139102986395821),(1415,842273747780214938),(1416,1017935025579573418),(1417,1139540462862180509),(1420,4169450602750603296816),(1421,136905506881717),(1423,995415378108162204),(1424,123616834470152191827386402),(1428,282280554205729115229634494482),(1429,111230362982079015997546604),(1431,1026942225639629000),(1432,139101174456480),(1433,1094495118525128843),(1434,8966117537701804040339),(1435,1121529913046393045),(1436,8966117539350199099539),(1439,508966138500882520),(1440,131951059804241),(1441,1089990971155439762),(1444,139104932790453),(1445,1139547609687883957),(1446,1135041812513890484),(1447,1135044011537268916),(1451,1071986467243679883),(1452,846779546028163211),(1453,157236001628185),(1455,102816284008602),(1456,14020088505352482938909),(1458,1071953480082636939),(1459,1071953480082661515),(1460,4464548965583463874585),(1462,15089733922307694616582),(1463,14020966716625669070901),(1464,117269494144196338226946082),(1465,851739018086837868878413094919),(1466,14942272563556993163270),(1467,29319808829428677921341469),(1468,1441187618846318617),(1469,122105197422654854925770786),(1473,133605831155925),(1474,7453272820385374634123),(1475,8892402596458196713614),(1476,1139544860908757171),(1477,999920078253801619),(1478,981904030141407383),(1481,106115020095645),(1482,869298644146430006),(1484,14362869824),(1485,132506319167658),(1488,157236269916174),(1489,8006855301971831169081),(1490,114912589840528),(1491,9298023808193931911324),(1492,98416425255046),(1493,999917328870326406),(1494,8191340775253002576006),(1495,1094498968963571890),(1496,1094498968963571893),(1497,16616688737389691836617105506075492358),(1498,73450582456316567458594962),(1499,134702456807590),(1500,589328374113175135752700379270),(1501,1135039063399309484),(1502,100616992112774),(1504,9335151499467107565724),(1505,1876088),(1506,11031603344631304355874),(1507,9335174031210213507229),(1508,132504104689837),(1509,1049460773398061206),(1510,9298276025712023183453),(1511,76171182144857987270131866),(1514,16912924796),(1516,16107880560),(1517,12886392896),(1519,1491040),(1520,1657386792259428400),(1521,1657386792259026961),(1522,16107618416),(1524,1753270),(1525,1504264404458881038),(1526,1080966175620202523),(1527,1585335794821431325),(1528,2398328961401165651982),(1529,14362140768),(1530,96218408665227),(1531,8929021365024385925136),(1532,133052987965554),(1534,73147133340642768407642226),(1535,68915892971992665942253714),(1537,71939498851666691932684463),(1538,8781496958631842013354),(1539,8781496958631842013357),(1540,9335169527061367193780),(1542,9298240007917234692266),(1543,824256600088977543),(1544,1085464278964977830),(1545,102816283992218),(1546,1071952930192801934),(1547,9150287705671201398812),(1550,8966117537147685855366),(1551,1076478522535624838),(1554,1135026963334570077),(1555,1139547611231781052),(1557,106115422920864),(1559,132506990543024),(1560,132506319184045),(1561,4807475826508591366795195292188810),(1562,16712106224),(1563,999920078253432971),(1565,193521630584924),(1566,16443531443),(1567,139101174456496),(1568,8892402629995650433197),(1569,132506990485680),(1571,914332989407846546),(1572,139103590629532),(1573,139104932995265),(1574,8191345281055680061597),(1575,1139544860908757149),(1579,16644874355),(1582,1049460773465284818),(1583,1818799),(1584,139101174358189),(1585,1071953480082833547),(1586,1089973376687440038),(1587,15828256725347812728861),(1590,1121518367436062921),(1594,139102986543292),(1595,1080963972637270070),(1597,7121262966551994310710),(1599,1032498818955813392054854328346),(1601,193521630584920),(1602,508960090112999471),(1603,119311374590104),(1604,119861331779735),(1605,102265051635847),(1606,123314123386407213708361757),(1607,18112759891526742782501747786997104674),(1608,14351864159359312551942),(1609,139101174407344),(1610,1134986279256858705),(1612,119860794843274),(1613,1071982620563947724),(1615,15973785818),(1616,132507124932784),(1617,8191327264457475932294),(1619,8781442908838572458118),(1620,12282093703),(1621,8781442908837834277003),(1622,7584137297),(1623,8781713152855103619244),(1624,1103480874954039442),(1625,824254950284607626),(1626,136904768463029),(1627,79172421288017),(1628,1121523862846480534),(1629,1504251209648308238),(1630,9298240007917234651306),(1631,71939498851661743459262606),(1633,136351522848888),(1634,981870491076845706),(1635,1085464278965002406),(1636,128103306305670),(1638,118209782366361),(1640,15973703895),(1641,1139541010403442861),(1642,15235186860),(1643,1026923531660058796),(1644,106115422871725),(1647,123615100178949695544115210),(1648,16617053857906804222867418794854334474),(1649,15975294731985484988436),(1650,133056880804010),(1651,999919527893885067),(1652,1085463728873414798),(1654,8412557571358597554330),(1655,133056746307754),(1656,68915893003520062491336849),(1657,1094478076094898346),(1658,842270998262898835),(1659,102816619511955),(1660,133603213631623),(1661,1026923531660001430),(1662,8412557571358731853959),(1663,18777373889419200718953653516160606242),(1665,136354073067610),(1667,136905574031573),(1668,1089992619617501354),(1672,846779546565165203),(1673,124258371362986),(1674,118209782366355),(1675,76171366630310925731004551),(1677,157236001824782),(1680,119857236893723),(1681,1288149350664855566),(1682,139104933011688),(1684,1139544861982597307),(1686,12081004640),(1687,837755298705260571),(1688,963872585039691799),(1693,12081004646),(1694,139101174407328),(1695,56220659070828900197466159),(1696,8966144560948835467414),(1698,1094495120404390089),(1699,508960090381213718),(1700,183623408468015),(1702,1139544308938367149),(1703,1441214007528095791),(1704,1085498366778515626),(1705,1441187618913443865),(1706,138555109589116),(1707,83022188437600),(1709,968367938397724810),(1712,134702322532448),(1713,1292601818639646749),(1715,1099011913835569335),(1717,1288079525166833681),(1718,960679253586773158480243392546),(1720,1860048775021150222),(1721,123315045737123898500644930),(1727,19194372122),(1730,1585335794821455952),(1735,106115020071065),(1738,106114684493969),(1739,2213875024314650247182),(1740,12987070839973862924305),(1747,12215181455),(1748,76473745663678469447049394),(1749,8781469930986696687759),(1752,12765583798204147130397),(1754,1139547611231649980),(1760,139104395854000),(1761,1292559484488859662),(1762,1032536902406527520764768780347),(1766,1071986467243679917),(1771,1982551),(1775,222849156487367541195838472207),(1776,436899197539819542),(1779,8892357563211104788625),(1781,16617195810013112862227187352484405254),(1784,76473561169208987493032109),(1787,1062974871351754924),(1792,1071986468384489611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ddc3c880eb12ed 0x350424480e110ba 0x45459a82af087a 0x14436188e90142) (w 0x1f8413684b71026 0x74414888d10fa 0x271c05040519086 0x7429a80510426)) (q (w 0x3ae0bf837081c3 0x160c19483270a65 0x1ab40bfc9bb06e6 0xc9e28a86f70de2) (w 0x3d44958ab31755 0x103c61d8ad10dd6 0x12f41e28b84896f 0x24ac5d58077084e))) (q (q (w 0x28bc37580f50e9e 0x19a2299c5151482 0x5fe44e86a502fe 0x14d624d8b7919fd) (w 0x68c24288ff016d 0x1dc29a87710226 0x5fc13282790e9e 0x20ec3e1889d0d4a)) (q (w 0x1224207888710f6 0x18c407b849e8a6b 0xe8c33986bb0db2 0x3d404884850742) (w 0x122429a88af11d6 0x21ec41d87c30a66 0x177c02388431052 0x136c26e840f110e)))) (q (q (q (w 0x56425b84e10f22 0x38440988e900a2 0x14ce00e885d111a 0x23ac3a7827902fd) (w 0x136c2998087012a 0x103c0ac84b709ba 0x21ec41d87c310ba 0x210c4148887111a)) (q (w 0x14447480e11026 0x23a40508ad5003a 0x23a44b180a080a3 0x14600e80510d86) (w 0x23a2070c57916cd 0x1e4442e84e1096e 0x74446816102d2 0x12da299c051028a))) (q (q (w 0x223402888e9028a 0x29022dbc01d10ba 0x103c40988af0a6a 0x103c0bf87d28a6b) (w 0x21ec41d87c304da 0x33820bfc85d1026 0x1dc4193849b01ee 0x335429a80bb081e)) (q (w 0x344c12f82650b0e 0x2840bf87e10af2 0x136c27084dd0f22 0x20ec3e1885d0b6e) (w 0x11c0a2888710f6 0x204c033806100d2 0x20a4028853311d2 0x5fe00e888d1086))))) (q (q (q (q (w 0x1f8217bc2f70141 0x5fc0b182f718be 0x5fe0288145003a 0x1440bf84310d85) (w 0x1154651401d803a 0x2da028c4450716 0x254674417f8346 0x1460288baa85ef)) (q (w 0x72193c32d0bd5 0xfac1ea443194fe 0xc7e5ac831e8a67 0x222229ac2cf1711) (w 0x11442e98823064e 0xc9c1798856864f 0x3742d745b78ba6 0x116c53145c981b6))) (q (q (w 0x17b61e287228bab 0x9340fe852b0aa2 0x35022fac0930496 0x1a6c16f461d822a) (w 0x83c2b48cee85bf 0x1ac610983228c97 0x42039c5bf00e5 0x16ba2dfccbf1292)) (q (w 0x163236ac2af087a 0x2eb2290c5210a46 0xed41d046d9822a 0x7040e589728ddf) (w 0xec61d8847e8e27 0x1f9a23fc8750729 0x56425c42f985f2 0x1c764568a170e2f)))) (q (q (q (w 0xb7a01dc03b0c89 0xa0405b46458dc6 0x354c07d88a0816f 0x22be28f8c9a8fc3) (w 0x13fa47dc7b50d01 0x272a47fc3890716 0x1bdc37686ad12a2 0x1d0c19684110a26)) (q (w 0x16b24a4c8511036 0x115c23086390f6a 0xfdc30584ff0e5a 0x23ea396c4d90aae) (w 0x1ed635286a71186 0x1cb42c882651606 0xcb426c803b02b2 0x25ce23085fc91f7))) (q (q (w 0x29fc177897989fe 0xfc44bc42ef850a 0x1a9444e87d2931b 0x9941428b030066) (w 0x252e4a5830e931f 0x16424d0c98f0c91 0x1cb44d0898f131a 0xcb42ba88fb02b2)) (q (w 0x10444928a8c8e5b 0x109c4c3871691f7 0xc43e98a630cca 0x20a43f382ef0066) (w 0x23ec39e85d30bc2 0x208c40e88ff09b2 0x2522396c72d02b2 0x1cb42ba84d90076)))))) (q (q (q (q (q (w 0x252614584c28077 0x25e4386c3f10e19 0x217401d8b1b1292 0x214440d832d0bd6) (w 0xee2ba84d90e5a 0x41e5ca81070e71 0x26122f5c01b0ecd 0x25ea396c3f107ee)) (q (w 0x6c01987670312 0xec34288f30a06 0xfac2c3870c9293 0x118427f8d2d131b) (w 0x25242ba85fd1636 0x6c4bd8032931f 0x69c3a485e10e72 0x2b8c3a449a18312))) (q (q (w 0x26842f581070bc2 0x263c0ac84d911f6 0x3352083c03b0a06 0x1534144898f9636) (w 0x26862ba83f70e1a 0x268e00580d714b1 0x2c6c01988d30985 0x17843f649a58036)) (q (w 0x214442b8949134a 0xee281803b020e 0x101c53187c10f91 0x1bac38b8513084e) (w 0x1f4c332889d130e 0x225458d82ef0066 0x23ec3a888890ba6 0x21b447f857b09b2)))) (q (q (q (w 0xee01d885f02b2 0x2192083c9971129 0xbbe18385d30b6e 0x20a412386ed1875) (w 0x1364177886b111a 0x23ec3a442ef8076 0x2e4c46c45b7834e 0x219400d80330b6e)) (q (w 0x69c47d874e91b3 0x2e4c3b684129293 0x21f400d80331292 0x56446c85d310d6) (w 0x1364177850311e6 0x109c07142ef83ba 0x252634c8dc48827 0x3ec6a349a58cca))) (q (q (w 0x23ec2f087389357 0x69c0ac8bdf0b6e 0x23fc54885fe8b6f 0x1b7a177c03b05de) (w 0x104c53147278e4e 0x217c26c88ff10da 0x104e01d82ef111e 0xcc213879514b1)) (q (w 0x1f4c38b85fd0b46 0x24ac44a87fd1532 0x174c2f080f5119e 0x2b441e286f70dd6) (w 0x103c0ac87270a26 0x104c31088ff10da 0x223c42f84d91112 0x295a01dc2ef0076))))) (q (q (q (q (w 0xbbe414886b048e 0xbbc3138307064d 0xc9e2ba870085df 0xb6e18682db0191) (w 0x1b042a8826d0ed1 0x89c16d81b703fa 0x2c045b7860b03ea 0x1474356863912a2)) (q (w 0x24dc48586f70dda 0x1e02113c32d0a22 0x994193886704da 0xcb40ac87b51606) (w 0xfc426c8851103a 0x89a16dc45b09fe 0x12241f583f707ae 0x1f4c3c0422789b2))) (q (q (w 0x1bdc46782271036 0x165c26c82db0a22 0xec22d84ff0912 0xc36207885885b7) (w 0x1d12209c84311e5 0x34b202ec1a700ba 0x317c02e8b9313ea 0x21444328a7f10ce)) (q (w 0x1ce202ec2db0a06 0x3d407d8487076e 0x12dc05f8427005e 0x16dc2078a2f146e) (w 0x29fc5f2846d02b2 0x122425483f907e2 0x17441f810509b2 0x116c28184ff0826)))) (q (q (q (w 0x335202ec2db0076 0xb6e0d28d8f0eda 0x5416d82ef03b9 0x122426c84b1118a) (w 0x17447f84730a06 0x206a16dc03b08b6 0x18e4581831302b2 0x2f7c28886f70d5a)) (q (w 0x16b46fb8295054a 0x163413285870bee 0x226c24484d9064e 0x18842a881fd1352) (w 0xbac61e8c3485df 0x5643f087ef076f 0x214440e8765065a 0xc4c50687e68a3b))) (q (q (w 0x208c31c81590bc2 0x144411386f71036 0x165c26c82ef0a3a 0xb6c25484790912) (w 0x2cbc2a881fd0a9a 0x188447f84731352 0x116c02e84ff07ee 0x1f4c42842278076)) (q (w 0x18dc48d851105df 0xcc049824b0d16 0x136419382650506 0x2dc39c43278912) (w 0x28bc07d8033010e 0x56405f87d311d6 0x143c37b88cf0b6e 0x2f94236840f020a))))))) (q (q (q (q (q (q (w 0x89c19383b717be 0x12a42a6855103fa 0x2cbc1fb83f905b6 0x140c47f84ff1136) (w 0x188423984791352 0x116c24484d900ba 0x28d436f405d8076 0x41e02e8106816f)) (q (w 0x79436e8c150f91 0x21c01984270af2 0x56425b87d30e2e 0x217c53f888f045a) (w 0x1bac49586f7119e 0xc1c2f087fd0a22 0x41c444848909b2 0x89e02e803b10da))) (q (q (w 0x1f4c019820b1bed 0x188423985510dba 0x22242f087fd044e 0x41c28886f7119e) (w 0x21b442f848909b2 0x17444088ff165e 0xec22d84ff07ee 0xcac2e987908077)) (q (w 0xc1c16f805d9336 0x89e07a810791e6 0xb6e25c871d0dc6 0x120a193c28504c1) (w 0x144421386f71232 0x223225bc159146e 0xc1c02e451d91ba 0x16362af8c4280bb)))) (q (q (q (w 0x922dbc389163d 0x109c0ee815905b6 0xb6e26c85b714c6 0x2baa19bc33710f9) (w 0x2ab4218860b822e 0xec16d88f3066e 0xa544fc42db8d0a 0x2aac0398513064a)) (q (w 0x1cb44c28501080e 0x1ce2db84d90abe 0x30ec089891b020d 0x174c5b488830ed6) (w 0x89a083c05d11e6 0x103c61d8ad11236 0x34840398107111a 0xec26c8c49004a))) (q (q (w 0x17d410b803280e7 0x19a41e289390aa2 0x19844568a27114a 0x56447980f50226) (w 0x1c5c1928644820f 0x41c241842715ae 0x2adc53b8265096e 0x564479855f0b1a)) (q (w 0x2b4414e84b6820f 0x56407a847d0226 0xa762e08cd4844f 0x29dc2a886170416) (w 0x16b41528cd488fb 0x11f42b3860d0b52 0xc94019842708fb 0x24ac16f87d30e2e))))) (q (q (q (q (w 0x1bac48d83c5119e 0x103c61d87270dee 0x56408382270a3a 0x13ec1ca84d911e6) (w 0x1cc27e8621115e 0x77401d868505b6 0x104c083c03b12c2 0x185c144829c85b7)) (q (w 0xa762af858d14ee 0x261453b84eb1555 0x3124310872d0abe 0xbaa25bc5b70076) (w 0x13ae08980bb1276 0x1e5413082a517fd 0x120c1d0800b006a 0x348c25c8087084e))) (q (q (w 0x1bdc37588cf1256 0x13ac34282f1044e 0x16dc624862109b2 0xec08388f3096e) (w 0x1a1201ac2db02b2 0xdac01a80330062 0x77416d810711e6 0x22bc14e8aac806b)) (q (w 0x41c01d835909fa 0x89e01a82db0c42 0x236214ec1a713cd 0x12de43581590ba6) (w 0x23ec3c344fb89b2 0xa7427d815911b2 0x13ee01d835909b2 0x13ec0198031096d)))) (q (q (q (w 0x23cc01a836b09b2 0xe7225bc2db020e 0x3e431486bf0ba6 0x67c201815502a2) (w 0x1b243a1808b151a 0x1bdc375829d119e 0x103c28783a30066 0x1ccc3b18aad0036)) (q (w 0x215442e885110b2 0x89c25b882f0f52 0x23cc01a83591446 0x41c26c846505b6) (w 0xd601d89610076 0x24f428085b70e59 0xec01a845b060e 0x15d445789f6820f))) (q (q (w 0xec08384fd044f 0x82c3824107806a 0x15e460780bb0aa2 0x160c2f78790853b) (w 0xcc136892106de 0x1bc435689bb053a 0x74207850f0dee 0x23cc012851d00ba)) (q (w 0x41c24484d90d0a 0xfdc1c885b70962 0xd422d850107d6 0x109c495871680bb) (w 0x45c28789ed0dd6 0x23cc28e801d081e 0x122426c84b1071a 0xcdc251429d88b6)))))) (q (q (q (q (q (w 0x41c01a8685053a 0x77401d805d09fa 0x1ce039868480bb 0xb7c019832508f9) (w 0x2dc0ac87d3078a 0x1bdc48d88cf11e6 0x122426c86850a22 0x1cc27e84790c42)) (q (w 0xd402e84730076 0x13ac479405d83ba 0x12c41c88413002a 0x116c01d85b70a02) (w 0xca039c05d006a 0x104c479803109f6 0x1741b5868500e6 0x1ef425c405d83ba))) (q (q (w 0x1bdc31c81590cda 0xca039c6eb1256 0xc1c380857709c6 0x24dc132850107e2) (w 0x122428886f7119e 0x2f04192885109b2 0x17401d85b908b6 0x1a6a05bc81b006a)) (q (w 0xb2c18885ad18ce 0x15444e08d2d03fa 0x53c19285b90aea 0xe6429883ae820f) (w 0x2c8409286bb081a 0x41c433837306e2 0x196c0bc80e701d2 0x20740a788b10d4a)))) (q (q (q (w 0x1eb43b2878510ca 0x16e424488611062 0x24da073c3250952 0x1cc28840e984da) (w 0x16e424480e700e7 0x1dd469640e7864a 0x39c1a980730b72 0x1ce19285b90912)) (q (w 0xfac03980b70de9 0x2f0428083d707ee 0x136401d85b908b6 0x130a05bc03500ba) (w 0x1cc05b877506a6 0x2f041eb83f707d6 0x16e422d84d90a02 0x1ce01a805d0076))) (q (q (w 0xd6401980e91041 0x256c23f8579064a 0x2ab41138863115e 0x174252807309fa) (w 0xec01a848908b6 0x358c49a403589b2 0xee40288150ef6 0x5840ae81bd1539)) (q (w 0x1ce14589fe80bb 0x1f74033815d0379 0x322417540b799e6 0x9b40498bf081cf) (w 0x1fbc4338ba30eca 0x39c50940e9903a 0x16942fe4107855a 0xd4228412594c6))))) (q (q (q (q (w 0xfdc1f5897082bb 0x11846b388f282f3 0x5740bc84ff08ae 0xa7622b85d4844f) (w 0xb6e3fb8c3b0fdd 0xdbe1c8839309fd 0x154410c866113f5 0x115c2308d668727)) (q (w 0x10361a180ec875f 0x5741138a4b11e5 0x20342f087e4844f 0xeb222bc0350827) (w 0x16f42d08553041e 0x35b2230ca630bfa 0x24740cc8b6f05fe 0x1f9c35689510c4a))) (q (q (w 0xe0c1e487970fe2 0x1bdc37680f901ee 0x14446a38c851356 0x3a45ea8be508da) (w 0x136423084890952 0x16842fe40e98066 0x29fc07443c994c6 0xfac1fb836f044e)) (q (w 0xa7427f845702f2 0x83c00640e991fe 0x10f42de831d037a 0x2b6453185fd024a) (w 0x51c19041258686 0x67420181450a56 0x1fd44a388cf0d92 0x24c4d586f70dd6)))) (q (q (q (w 0x2f7c207846d0a1e 0x12240a3c34317ca 0x296c53f8033024a 0x13640748c5f08ae) (w 0xdbc47f82270a06 0x13fc57b897281d3 0x11861b78179024b 0x7b41a382a71169)) (q (w 0x9940fe809319aa 0x1c342a685510586 0x25cc27f83f707d6 0x1f8c1d68550868f) (w 0x2bdc23982c307ee 0xcc1a38621165e 0xdbc47f850308c2 0x89c07486210826))) (q (q (w 0xdbc0924347806a 0x9b44f984be824b 0x11865ed8be517be 0x118423987e30759) (w 0x5e416185510066 0xd1c09283f707d6 0x89c01a84d90826 0xd1e074862106de)) (q (w 0x56a230c3eb1341 0x25e20adcadd0302 0x1f8c6fb418188c2 0x60457b847307ee) (w 0x263a0adc36f02b6 0xb0c01981470912 0xfdc1f581790a9a 0x115c52d815b024a)))))))) (q (q (q (q (q (q (q (w 0x13640748621068e 0x2632074c2270a06 0x27fc4bc81478aea 0x15320adc0351636) (w 0xfdc0a386dd19aa 0x56c5978af708e6 0x23fc113857514fe 0x30ea0a3c0e906de)) (q (w 0x24c0fe824b12da 0x9b426c83c90aa6 0x56e4078c5f0066 0xbec2948bc5009d) (w 0x12fc4a3855905fe 0x1d6c37b8199123a 0x56c24484a90a1e 0x136462f803304da))) (q (q (w 0x1ffc40688090f36 0xc02027c80f081e 0x32cc176415b84da 0xcc10b866112c6) (w 0x30ec37b894702b6 0x18842a6855103fa 0x4941fb83eb009e 0x1ffc4038147101e)) (q (w 0x89c01a84d9102a 0x292a027c0e911fe 0x19642a9414782f2 0x27ec1e48b35022e) (w 0x33cc0c289c682b7 0x188c0ad81070a96 0xfac1fb88ff0a06 0x89c07483af09fe)))) (q (q (q (w 0x33e44a18498820f 0xfac08386210aa2 0x13c1d784ff07ee 0x6242f5404f81d2) (w 0x85c330410792f6 0xfac2a68551076e 0x15e4083812507ee 0x41e403801b0066)) (q (w 0x258c08382ad0819 0xd411380e9009e 0x3a6082804f8a06 0x3a41d7814709fd) (w 0x13e0278035100a 0x3a604582791165 0x14041f583f70a99 0xd3466a4107957a))) (q (q (w 0xa745e081258692 0x13142dc84570b6e 0x243a0a3c04f11e6 0xc542fe815b88e6) (w 0x140430983eb0aa2 0x341c31085b91782 0x23cc2dc8457028e 0x256c5e34147809e)) (q (w 0x115c4798147069e 0x19c6794147809e 0xc9448940678fba 0x19c13680930303) (w 0x74077881d10ce 0x25dc4fd80f5022e 0x14040bc8ccd0066 0x57453f83af055a))))) (q (q (q (q (w 0x33e405b4179828e 0x5740bc8185869e 0xe4a0bcc04f028e 0x41c28083f707d6) (w 0x18840278147075e 0x5740bc8185020f 0x1ca20bcc147009e 0x10ac08380b7022e)) (q (w 0x5e40ae83450c7e 0x229a05bc147009e 0x1544132809303fa 0x41e1f585750e1a) (w 0x203c2fe826d0851 0x14041928613020e 0x201c2db829d1782 0xd43ff85b909b2))) (q (q (w 0x13c05b8c5f0066 0x2bdc58d89fe820f 0x21640584fd010a 0x2f044e086dd06bd) (w 0x17f422d8b2f08e6 0x21408386210b6e 0x16e40a380351016 0x2582042c04f016e)) (q (w 0x16e41568d6701ce 0xd4c1ab89fe81cf 0x17f457b83f7184e 0x16e4073880b010a) (w 0xd40278147016e 0x6fc0158262806b 0x27c2015c2ab05ce 0xa94057404f927e)))) (q (q (q (w 0x2be69f87e4810b 0x17f205bc5631881 0xcc440640e78b76 0xb2c23541078f16) (w 0x11aa0a3c17514ea 0x5762fe8a75059e 0x97a0bcc1eb194d 0x34ba0c2cc111b4e)) (q (w 0x67a0c4c19b115a 0x1a7c68942278116 0x8ac33f429d842a 0x216a1a3c5830b02) (w 0x75c344434999a2 0x9b403688da869f 0x1b6049826d00ca 0xd221afc2d9094d))) (q (q (w 0x233c113434989c2 0xe4e3eb840286df 0x1aea1d7c2d50bf9 0x2c021dbc4970936) (w 0x5721e4c8eb113e 0x3d4113415d82ea 0x10365db85fc82eb 0x75c467817505d9)) (q (w 0x24c5f1868d0e22 0x10a6491840282eb 0x22743648393033d 0x10ae6e088928727) (w 0x115e24084590bf9 0x25f40ae8a970b7d 0x45c08a8cc90d6e 0x2bdc1ca84570226)))))) (q (q (q (q (q (w 0x14e41af87f910f2 0xb3c666415d8b26 0x115e20685fd11f2 0x12a466488f91499) (w 0x15bc05a8bf908ae 0xd7c3fc815d07f6 0x5762c985390b22 0x209a22bc2a31a29)) (q (w 0xd7c3fc801b04da 0xf0c2ff445b90d2 0x2d403e81ac88c3 0x112423386d288fb) (w 0x144c1f1858088cf 0xf8e20a86eb0e0e 0x67400f80c30211 0x24c23fc19f049a))) (q (q (w 0xe1c1f1889d117a 0x127c36b86db0c9e 0x375c41c8877023a 0x12662f3886906be) (w 0xbfc0e4822b0eed 0x236c6a786af05f6 0x21dc352870707c6 0x6c41387bf1072)) (q (w 0x129e434835f0ff2 0x1aa40f984151379 0x18941ba86f912b2 0x3dc07c812300a6) (w 0x67c126819d0496 0x129c44e88bd0126 0x21dc2f384990ede 0x209c24487bf1072)))) (q (q (q (w 0x21a41af87f90036 0x7cc31a889083e7 0xd7c3fc801b104e 0xf6422141f390d2) (w 0x24c202847f0726 0x227445e86c9072e 0x44c00a86a5090a 0x12742f8876f06ea)) (q (w 0x122441c88771122 0x209c1228dd71096 0x21a41af87f90036 0x11641f0838687b3) (w 0x17f424085390db6 0x44c00a890d093e 0x4762f38489023a 0x17fc2fe853914e5))) (q (q (w 0x1056049840287c3 0x224c2e2821d17f1 0xbfc39a85fd0c66 0x21dc1ba837305f6) (w 0x122409d44438f7e 0x1fe46eb884b048a 0xf8462e447f86be 0x1a9422186bb07ae)) (q (w 0x21e4049819f113a 0x6c413883910ee 0x1dbc1af87f910d2 0x122423f80f50bfe) (w 0x7cc44583d9023a 0x1fe46eb884b048a 0x21e443b883906be 0x5140fe8cec88ff))))) (q (q (q (q (w 0x674125878f1022 0x227445e8ba111d6 0x12661af87f910f2 0x129e20484dd0a25) (w 0x1a9437584430d76 0x142442d80930932 0xf6408e876f08fe 0x6c41381f31116)) (q (w 0x20e443b8879048a 0x1224434835f0ff2 0x127a08ecdd71096 0xe1c35d86db0886) (w 0x179c244883910ee 0x5c402e831e83e7 0x15dc54b83fd04fe 0xcec408878f18ba))) (q (q (w 0xe542e188931606 0x14e40f983d707c2 0xdcc19285ff0bfa 0x1fe4425848910f2) (w 0x2dcc312405d86be 0x55c1c389590db6 0x29fc284885b094e 0x246c0cf819d0186)) (q (w 0x17435286ab113a 0x21a43df883910ee 0x4740198dd71096 0x33340d5405d8bce) (w 0x124055829503e7 0x234c11f878f0b22 0xdfc4088bf913b6 0xa0c449875505a6)))) (q (q (q (w 0x209c62585fd12f6 0x1efc41c887700ba 0x375c425848910d2 0xcc2bb835f0ff2) (w 0x160202ec0a1023a 0xbfc4dd83e3191e 0x244c334889d05f6 0x2fe21c3c19f1166)) (q (w 0x14ec16783d998c2 0x21a400d803305d6 0x2f821f1c35f0ff2 0x3d40cf86691376) (w 0x17f42bd886907c6 0x110e41385ff0a5a 0x2fdc471836f0ded 0x6c01982d306f2))) (q (q (w 0x21a41af87f9104e 0xf645a6436f8912 0x17ec1f180f506de 0xcc18c84a51522) (w 0x209c2bd88690036 0xca1b7c35f0ff2 0xd7c3fc801b07b2 0x110a1ecc6e910d2)) (q (w 0xde41328bf70116 0x6c01983d905a6 0x209c2fe857b10d2 0x2841b7835f0ff2) (w 0x6ac20f815c86df 0xbac6668af708f2 0xb4c1a884530bfa 0x21e412a823117f2))))))) (q (q (q (q (q (q (w 0x171c18c837f0aee 0x222c14183790eaa 0x21a400d803306de 0xd7c3fc88270142) (w 0x6ac17b81ba82bb 0xd442298ccd1a2a 0xf660f2828306fe 0x16c42fe84a90355)) (q (w 0x144c37689510c12 0x16441a484070156 0x2fe4469823f0f1e 0x171c0ae825f07b2) (w 0x224c19287550632 0x284625837906fe 0xdbc44585770506 0x1fe4413801b0066))) (q (q (w 0x268a0aec86906be 0x264337838b0942 0xdbe175800f1196 0x2a7415b859f14fd) (w 0x79428b82eb06de 0xc642bb825f17f2 0x6321b7c35f0ff2 0xd242fe878f1962)) (q (w 0x1454289848909b2 0x16437587470362 0x6ec54e889d05ee 0x3d40898115033e) (w 0x5741b5886906de 0x97c04381e50632 0x6361af87f90aee 0x125c1ed827100b9)))) (q (q (q (w 0x100c28a85130732 0x227436686eb0e06 0x44c0cf876f0cd2 0x1efc41c887701ea) (w 0x574434835f0ff2 0x1e3a02ec319110a 0x28bc0d8814b0316 0x20442fe84890952)) (q (w 0xb2c66b82cf059a 0x1d343a3805d05d6 0x6ec54e82f700b2 0x5741b5886910f2) (w 0x97c04381e50632 0x73c1af87f90aee 0x63422b818d0572 0x1661af87f90632))) (q (q (w 0xc6422b82170375 0x1641af87f903ca 0x1e3c0248892831b 0x226c2fb81930c3e) (w 0x36c06982951346 0x20440dd8d151196 0x82455c85910b1e 0x1c3c10382330462)) (q (w 0x79402c818d17f2 0x1efc41c887710f2 0xd7c3fc831910d2 0x45435b40598aee) (w 0x318c1768ca9031b 0xc642bb805904c2 0x145202cc35f0ff2 0x191c37580a5024e))))) (q (q (q (q (w 0x19a444e827901d2 0x2540cf874d0e8e 0x2d940ae8869010e 0x1dbc08b81150d6e) (w 0xd7c3fc83190226 0x15e402c888b01ea 0x3a61678c34814b 0x2941758059056e)) (q (w 0x49e007835f0ff2 0x14429d81690bc9 0x49c109825f0c42 0xc64175805910f2) (w 0x1fe405282ed03ca 0x2f3a093c00f06be 0xd7c3fc88790bca 0x31c42d42718a2e))) (q (q (w 0x9e413888110452 0x18c04a80610e9a 0x221428b812704b2 0x29417680591116) (w 0x1660ae835f0ff2 0x2a2031c98b17d5 0x145c12a85490a12 0x6ec4a182eb0546)) (q (w 0x29417681e500b2 0x21141af87f90632 0x232c1518c1f17f2 0xbb40f280590376) (w 0x1fe418c80a505d6 0x45c0c6405986be 0xd7c3fc8319014b 0x19040608128824f)))) (q (q (q (w 0x8ac29881c90c5e 0x160c16082ff0122 0xdd40cf82270b02 0x233c32b89bb06e6) (w 0x145437b86f10d5a 0x64a094c40f1482 0x5143c78077075e 0xdcc0cd832502ee)) (q (w 0x9f435688cf17f2 0x12fc3a6871109b2 0xe1c296808b0b06 0x122424b849b0bfe) (w 0x20e443b840f0252 0x57402c82650f7e 0x44c3b7804710d2 0x1fe407a81270632))) (q (q (w 0x172093c88506be 0x1d1c5fc808b0572 0x222c142827f0e9a 0x1764348059024e) (w 0x224c03d8aad0329 0x21e41b98b03133a 0x145203dc81102ba 0x1aac48d81278e8e)) (q (w 0x12a457b81b100f6 0x1adc29c85fd0912 0x32e416782cb059a 0x9fc5fc8cd708ae) (w 0x9941b58879050a 0x794175886902ba 0x17418c805905da 0xbaa03dc35f0ff2)))))) (q (q (q (q (q (w 0xd7c3fc805d01d2 0x273c2f240e980f6 0x21e400782b70a76 0x3a428b825305d6) (w 0x1fe402e807b05da 0x2ab2094c05906be 0x224c254813f08c2 0x62c58181930362)) (q (w 0x36c0698811133a 0xdcc09481bb1286 0x8e43a6841d14de 0x3a45fc827d046e) (w 0x79418c807b1116 0x99402e82ed05d6 0xdac434887900b2 0x1661af87f902ba))) (q (q (w 0x18c202ecbcb1521 0x154318407b81ee 0x3a628984011ae6 0x2e1a094c5090db1) (w 0x594676418b8aee 0x16602c80a0831b 0x9560ae80f51165 0x24c12ccdc3033d)) (q (w 0x7f407a80590fbe 0x101c201427184ca 0x10342b08af6856f 0xd7c3fc88790e1e) (w 0xd2415b85908693 0x221418c80a10a56 0x1b34125845b1116 0x67c46f86691272)))) (q (q (q (w 0x7f407a80590fbe 0x24c3ef427184e2 0x24c13842b780b2 0x237a138c0590fbe) (w 0x1f7c13881d7056e 0x9c60fe80f500b2 0xd26004800f0231 0x92c22d85751115)) (q (w 0x24c56f86691272 0x7f407a80590fbe 0x375c425427184e2 0x126c24b811c86df) (w 0x47602c87df10d2 0xe1e09582c716f5 0xf3c1d283e11115 0x58c24a84d308ea))) (q (q (w 0x216c3c788930a12 0x21e426d84e709ca 0xdbc05280590fbe 0x1364050835f0ff2) (w 0x67c44e86eb0a22 0xe6643480f5056e 0x724489822104b1 0x88617d82ff16f6)) (q (w 0x88412a838706e1 0x1f7c0ae87bf10ee 0xdbc089876f00b2 0x199c32a835f0ff2) (w 0xadc0cf889d0d4a 0x102c357425581ea 0x14441ee839904aa 0x21a441c88770a2a))))) (q (q (q (q (w 0xadc0cf889d0dd6 0x35cc304425581ea 0xf5c1ca85c31126 0x18cc35785390b62) (w 0x8841b685ff0bfa 0x20e443b887905f6 0x67c33289510f7e 0x126c24480f5056e)) (q (w 0x99c1348869092e 0x47422d888b02ba 0xdbc089876f04aa 0x1643ef835f0ff2) (w 0x102443442218142 0x144c1ed840084b3 0x19a4366886904b2 0xadc0cf889d0dd6))) (q (q (w 0x1e4121425981ea 0xae44498bf90ada 0x9641db86330e6a 0x222c1108371064a) (w 0x99422d826904ce 0x22743528255023a 0x44c3b782b7033e 0x20e443b836f014a)) (q (w 0x21a41af87f90f7e 0x3d402c87df02ba 0x47409340a584e2 0xd7c3fc81130ede) (w 0x1bac0ae826b10d2 0x1d34044819f113a 0x3d402c87df014a 0x7bc5d940a586de)))) (q (q (q (w 0x92c0618053003e 0x251c0cf819d049a 0x24c093c2c1119e 0x20e443b837506e6) (w 0x1643ef815d0f7e 0x21a428a86f70d5a 0x4bc1d3803883df 0x42417d8371058e)) (q (w 0x1c31e8b710ca6 0x346c01080550c4a 0x1054200819d0186 0x9ac134809315be) (w 0x233c32b86c903de 0x145437b86eb0d5a 0xd7c3df883910ee 0x1643ef815d10d2))) (q (q (w 0x101c19a842a800f 0x860ae8265000e 0x14ac28889830809 0x93c33881e31ae6) (w 0x18bc029814900aa 0x30c4a380931922 0x19dc31988cf15be 0x93c18482048073)) (q (w 0x19ec01c8001003e 0xdc40108b7b16e2 0xd7c3df883910ee 0x21a4003840b0126) (w 0x251c0ae826704d2 0x1643ef88cf15be 0x14c38c824e8003 0xa3c18280f90c5e))))))))) (q (q (q (q (q (q (q (q (w 0x21dc5bd864d0d2a 0xd7c3fc87bf1072 0x1f7c1338269014a 0x860ae80c300b2) (w 0x5418c84a90275 0xbf417d88910ede 0x233c56f80010042 0x5741af87f9128e)) (q (w 0x1643ef8093014a 0x20400a88e48003 0xae417d8bf90ede 0x8602c815d10f2) (w 0x2941af82ed0ff1 0x1e3c03e8cfc8073 0x18cc6488c8d1022 0xb405a802116e2))) (q (q (w 0x23f40f48027002e 0x20e443b88790072 0x21a41af87f90f7e 0x1643ef826704d2) (w 0x5e132831902ba 0x865fc8af703bd 0xb405a807d00fe 0x16443c81e9004e)) (q (w 0x1e3c02ac0390632 0x14e400b837102ee 0x4ea00bc26502ba 0x21e416881f115ee) (w 0x1fe465c831900b2 0x164c31080a506be 0x28413280170103 0x101c00086f70a22)))) (q (q (q (w 0x21a4003840b0e8e 0x165429c80548003 0x1614311401784ca 0x155c30385b10bf6) (w 0x1e3c42d8509002e 0x35cc5f784df0e6a 0x9a43df883910ee 0x14440ae80590fbe)) (q (w 0xe200bc31910d2 0x161430a85f708de 0xc6405280590c42 0x15b42b580208073) (w 0x14e401c85910043 0xc6400b88930102 0x246c28884d90142 0x435386ab12a2))) (q (q (w 0x102c3a3840710f2 0x61328869000e 0x8629c88790041 0x35cc319873501d5) (w 0x155c010889300ab 0x21a43df883910ee 0x5c449402182ba 0x9a401085910072)) (q (w 0x57402c87df04ce 0xc64434851109b2 0x15b45fc401784ca 0x155c65c80551126) (w 0x144405080170b2a 0x22744a886a50dd6 0x99c000819d0cca 0x20e443b826504d2))))) (q (q (q (q (w 0x5741af87f90f7e 0x24c3a38407014a 0x1c20580590fbe 0x14c318400190d2) (w 0x93412580c3003e 0x227445e8adf033a 0x33f40f440178126 0x20440c682ed046a)) (q (w 0x216c00b86a51606 0x299c6b984df0f1e 0x21dc43c855f1126 0xd7c3fc87bf1072) (w 0x29402c87df02ba 0x443480070816 0x335c01683de803f 0xbb417581a303d2))) (q (q (w 0x1e3c40882ff0ede 0x21e45338b030e6a 0xd7c3fc87bf10ee 0xdcc052805910d2) (w 0x224c6b9815d06ea 0x21dc1b983250c36 0x13640ae88691072 0x224c28b89d48043)) (q (w 0x5c1258d7303fa 0x7c01086a5117a 0x101c3df883910ee 0x1643ef80930e8e) (w 0x443480070816 0x1ab40938374800f 0x1c28889370dee 0x20e443b80930002)))) (q (q (q (w 0x1f7c0ae88690f7e 0x11f405c400180b2 0x1fe4052813a800f 0xbaa00fc05906be) (w 0x7c07f8bf90202 0x1f7c0ae826b0e9a 0x375c42580a500b2 0x12241af87f90142)) (q (w 0x5409d401f8002 0x1fe400f811d0ede 0x1224052805906be 0x7e0008dd71096) (w 0xdd41b981270da1 0xe4c1cb86a5082a 0x4743b78015090a 0x5743df883910ee))) (q (q (w 0x375c4258489014a 0x8602c87df0126 0x10cc3758d8510b5 0x29443484810726) (w 0xb602c87df0126 0x100407c80f7133d 0x1bac46786c915be 0x126c26f85130dee)) (q (w 0x54284876f10b6 0x2845298893005a 0x9ac3a68421088e 0x24c00f84070042) (w 0x42448dd71096 0x21a43df887710f2 0x602c87df02ba 0xdca00fc1fb0cfd)))))) (q (q (q (q (q (w 0x863568375024e 0x3dc09580c10335 0x17fc1da8a90805b 0xe600a84a9090a) (w 0x24c01086f70a29 0x1efc41c8877023a 0x103c3ef845b02ba 0xe43b7888b10d2)) (q (w 0x29400083190142 0x3c655400180b2 0x14e1e080428073 0x1a5a02ac0930e45) (w 0xc940be4059881e 0x1ab44dd837311da 0x9b428a86f70de2 0xfbc1ea4081881e))) (q (q (w 0x2e637e8cee814b 0xce2060c2ab19e9 0xc440e40c381aa 0x3ae23c850a8063) (w 0x2ee2080cba51381 0x62a006c011001a 0xbe2084c00d0416 0x31742fc411d92ce)) (q (w 0x4be2b68b12824f 0x4ee1fa81891009 0x1fbc3b289a70fc1 0xfa453b4149903a) (w 0x82c41941778a9a 0xb4c16585ac82fb 0x33644a983788313 0x6360e9833f0317)))) (q (q (q (w 0x30120d1c4df0a21 0x77e103834104f6 0x2cfa0f1cdab04bd 0x123435d41ef8aae) (w 0xb1c4e441f18916 0x4ac0fb80190446 0x67c0968375005a 0x133c62384d08033)) (q (w 0x4b631683788257 0xbaa0fbc87519f5 0x271c3af41fb862e 0x7dc11f823103f6) (w 0x7dc0f2831e83ef 0x5a40b0829c83f7 0x7940fd80db0d72 0x81c0fb8cf30a2e))) (q (q (w 0x8160fb8207063a 0x25a435c82151a21 0x7dc43a820519ae 0x23420fbc1e503f6) (w 0x7dc17641fb8a2e 0x6600c837083ef 0xcfc41288a106e5 0x276c54e800d04ca)) (q (w 0x15e40a2832510ea 0xba40f286b900c2 0x7dc06080f50646 0x2ffc4898824801b) (w 0x98c12e808704ca 0x3415082e70af2 0x30407a8875064a 0x184015400d83ee))))) (q (q (q (q (w 0xc842bc82e704c6 0x8540fb800d063a 0x45408b86b8801b 0x1e0c36f877a8057) (w 0x21640ac880e8183 0x7de1368248822b 0x4e1bd801306fd 0x682102c92f120d)) (q (w 0x20d0c9070296 0x1a946a742078bb2 0x4fc053813c8443 0x9e44548a8c814f) (w 0x33242c580b4827b 0xb9c15681fa8447 0xe2c1df820083f7 0xa841568b4f1522))) (q (q (w 0x1fac35981aa8403 0x312c56e8c3f1542 0xab418c4243869a 0x92e3ab81170493) (w 0x5da127c4c10601 0xa5a12ac62107e6 0x1d4212cc373124e 0x2e6a131c88f0f8a)) (q (w 0x83628b8705041a 0x9c657b8af90231 0x1e2c3a4833b06d1 0x83213cc8231112) (w 0x92c4da82a1055a 0xa7622c8444841b 0x7ee01981fb0495 0xfac1fb821919dd)))) (q (q (q (w 0xade004827118ea 0x26d41508b070e09 0x2e610c80b88573 0xadc2fe82b90c1a) (w 0x92c15582ad15b2 0xade1068201136a 0x15fc412871506e5 0x19a444e89bb0d4a)) (q (w 0x9c41f58d088573 0x26d400486110bfa 0x542848118858f 0x17f2168c0091586) (w 0x92214ecb43053a 0xb1c168829d18ba 0x7ec12282b7062a 0x17fc15682ab0496))) (q (q (w 0xbe63078ce48493 0x188417c8517179d 0xc5c18a85fd0492 0x926156820d056e) (w 0x219c3c68de110b1 0xbf6106820085f3 0xe9444e82211039 0xbf41a282f915be)) (q (w 0xc9407a82490912 0xadc18a82c705a2 0x92c10681fb048a 0x208a110c2ad0556) (w 0x227410386a51a9e 0xd0c385824995be 0xadc19280f50442 0x7ee156820d03f6))))))) (q (q (q (q (q (q (w 0x83656f898b1a91 0x8865a08cb710cd 0x5860b48161137d 0x188410c89cf179d) (w 0x240fd8bbc8497 0xe442128520856f 0x33ea163c621071a 0x84c17b82c7120a)) (q (w 0xbb215bc1fb056e 0xadc10042c783f6 0xab45e486fe8403 0x90c60442b799b2) (w 0xab450c823b19e2 0x541a081d10542 0xadc2ad41d199b2 0x336415680330036))) (q (q (w 0xade15689448487 0x1c120e8c1d10485 0x744150834512b6 0xb4615687528487) (w 0xcc0c58c5717f9 0xa8415582ad05a2 0x3284601418b86f2 0xaae31082b70506)) (q (w 0xa843108cd51979 0x7440c583150556 0x2f0c66b418b8486 0x62e0e8818b0bce) (w 0x7320c6c18d07f9 0x26cc19f82190b9a 0x28142f38bc307fa 0x7360c5896505d6)))) (q (q (q (w 0x25940e6818d0f9d 0x36640d9418d8316 0xa0c140885510ea 0x84c191803902d2) (w 0x1cac48d80c30376 0xd0c3c484ed0b66 0xbac1748621064a 0x147c3798bf9140a)) (q (w 0x34a4440896503a6 0x6c3ec85250a46 0x25341bc403990fa 0x218c00d87d90072) (w 0xe60e6818b031a 0xb3c174825119c9 0x185c31085c11926 0x62e63083fc8187))) (q (q (w 0x6363108cd10069 0x30e4ad80c30315 0x14241ab835303b1 0xd641a983fd1892) (w 0x1ba061c0c306ae 0x2d0458c406f8a46 0xa0413285570317 0x30c037897b1926)) (q (w 0x6ce174853509b2 0x21c5a08925033d 0x176c42441cd97ea 0x6cc44581cd0056) (w 0xbb407a8c930502 0x30c037897b054a 0x6ce174853509b2 0x33c16b860d1865))))) (q (q (q (q (w 0x213c17581ab01aa 0x7ca067c0ef0546 0x273c285805f0326 0xb5428b80c71a26) (w 0x73631086190b82 0xb5c0c381310355 0x4c617581cd0c1a 0x4c429a84d90315)) (q (w 0x25ec12880cf04ca 0x324c14081b303ca 0x148c2ab83fd1a7a 0x25ec28e80c300de) (w 0x30c2b380c300de 0x1d0445f8bee80df 0x142442687710e66 0x1d3c1408d9510ba))) (q (q (w 0x30e276814b11f6 0x33e5c9876d1985 0x104404580fd1181 0x6943a787710e66) (w 0x30c3c880cf034e 0x30e42e8509109a 0x69c3a7815911f5 0x204c06184df019e)) (q (w 0x33e03788950072 0x53c098c4df11f5 0x225406180cf0f22 0x1d3c01c881300de) (w 0x112c2ce82be830f 0x137c13a890b0196 0x1bb4253418b8662 0x1a7444884670d02)))) (q (q (q (w 0xcc426f887b0196 0x338a065c295029e 0x36c438e86e5023e 0x1dc40c5849b0196) (w 0xb640c381a90f46 0x1e440a7833109be 0x1bc44a80c3019e 0x1c7208fc0391026)) (q (w 0x10b4426418791c2 0xdec4998ccd0312 0x126c06541b3884e 0xa540c381b30ee2) (w 0x1e4444a84df0f46 0x27e2065c0391026 0xb640658bef0316 0x1e440a788950662))) (q (q (w 0x33c08f80391026 0xe440988950186 0x1db44b740c380de 0xff2065c0331726) (w 0x2ec47440cf866e 0xdac08fc5d102ba 0xa94147415d8186 0x233c45680f505d6)) (q (w 0x30c4bf85110dee 0x57601980cf02ba 0xf943a88159145d 0x26fc0658d8f034e) (w 0x33c259815d09be 0x576019806f0186 0x203c5f1852f1019 0xde44bd873b04ca)))))) (q (q (q (q (q (w 0x33c0658351034e 0x137c28886f11376 0x1bc061815d102a 0x4ea065c0390066) (w 0xe415282eb01ea 0x61c2e88810830f 0x233c06784b30196 0x205426f85110dee)) (q (w 0xcc03780c302ba 0x47c31540cb8072 0xdac067815d0196 0x32e01c80330186) (w 0x30a04cc9030131 0x33e01c80330206 0x40e13d86211089 0x16442ab86051111))) (q (q (w 0x144c28884070bd2 0x199444e89510dd6 0x174c13d862111d6 0x231c0d4876a823f) (w 0x1bac2898511093a 0x47c2e988eb113a 0x1bc0618103010e 0x227437580d0823f)) (q (w 0x26fc116823d034a 0x1bc01c811f09be 0xdfc08180870966 0xcc065827b019e) (w 0x174c32888e68197 0x30c12280cb019f 0x144c207888e8207 0x24a4025411f8c12)))) (q (q (q (w 0x30943a585090bbe 0x47e61a85b1023e 0x2ae42c880ab0201 0x254408f823f0c42) (w 0x234c44e86eb0cca 0x276c630832506fe 0x40c13d862106f2 0x276c04384d48203)) (q (w 0x6a404c411f8c42 0x67c40285091a62 0x9ec1bf811f1742 0x18844ed8087047e) (w 0x348c284804a8133 0x276c04380990ef6 0xde40b888d30c42 0x12e080827b0072))) (q (q (w 0x210204cc6cb1869 0x2ac0d5839b199a 0x12aa055c087080e 0x2644df81018bbe) (w 0x241c14a80ab0b22 0x19a434c89510d9a 0x219404384d50cca 0x8fc4ed886d0f0a)) (q (w 0x3184469837f064a 0x201c13d862106f2 0x255a04cc0390096 0x12c34240ab8a12) (w 0x2d5c06c404b8132 0x26631081890992 0x7f41f38a110ec9 0x26428b854f018e))))) (q (q (q (q (w 0x201c31085091082 0x264c1a88785064a 0xe469682cb05d6 0x3ac2fe40998096) (w 0xbac43280990f4a 0x12c69682cb05a6 0x8a408088508133 0x1d14132886710ca)) (q (w 0x2644bd83790502 0x219204cc039100e 0x32dc201857d0a4e 0x34b2063c7450116) (w 0x3ae02582830cfa 0x6ac07580c710cd 0x2642ab850b0226 0x89c33486cd1376))) (q (q (w 0x60a04cc0f50e8a 0xb1204cc0990a12 0x97c04a80d90312 0x199434c831103fa) (w 0x1e14192814b1462 0xa040d383790bae 0xe440386210132 0x26607a804b1a5a)) (q (w 0xdec1698c350d09 0x12c69682450ece 0xbac15282c4818f 0x12c69680c70132) (w 0x145c03789548133 0xb2c1528c3506f2 0xbb41758453059e 0x1be04c804b0c42)))) (q (q (q (w 0xc6a063c1030131 0x2c6c22784370266 0x81c06cc5090dba 0x2c6a075c06f018e) (w 0x1bc10386dd171a 0x103428b89548203 0x40423d84790dba 0xa0c025862101d6)) (q (w 0xb82075c06f018e 0x2d242e284790266 0x142406c83188203 0x222446380bf10ae) (w 0x31c08080eb101a 0xe41bb82830502 0x36603780f50132 0x1bac061848f17dd))) (q (q (w 0x211c276889d0d26 0x2034444878b1282 0x81a075c0990072 0x4cc25784550312) (w 0x32d461a85fd0a72 0x1bc07a80eb11d2 0xb4c1a883251926 0x2452075c0d906f2)) (q (w 0x32c42f885b0e66 0x1d2c0c485fd0186 0x142423d84790226 0xd4416980eb08ca) (w 0x3646498379064a 0x1be0378099048a 0xdec1698c35018d 0x1be122806f0ece)))))))) (q (q (q (q (w 0x31c037804b0081 0x1be143837e8097 0x19a42c386cd158d 0x32dc1aa822706f2) (w 0x188455081ab0e8a 0x3f4019809310ce 0x543b285091082 0x68443640998096)) (q (w 0x8f41bc878506ae 0x24c07e8099050e 0x1d9401985091082 0xe4403804b002a) (w 0x21440ac894a8187 0x12c01988070186 0x180c59540c38072 0xba4632886d0b46))) (q (q (w 0x93426c81d70c36 0x261c4dd89390dbe 0x153c3328669078a 0x99431087d30b0e) (w 0x219c044822f0476 0xe40258033100e 0xc941bc82870e8a 0x26442840c78082)) (q (w 0xc941bc8287018e 0x12c53a40998082 0x10404c80c3052a 0x24c31b84d48133) (w 0x29d414a89070d36 0xde443683550f0a 0x201c04c82890242 0x10402580390066)))) (q (q (q (w 0x26602580330036 0x30e025801b0065 0x31e1ab85670c35 0x12c01980990f71) (w 0x36600d8d608197 0x51c657858906f1 0x188436285fb0a2e 0x30c6b0855b039e)) (q (w 0x1b1401c804b0196 0xca061c0cb0096 0x9f4019405580aa 0x406049803281d7) (w 0x22242ef803f10c9 0x1a22081c5df0616 0x21208fc867112e 0xdec1bf85c7046e))) (q (w 0x28c2090c2e90bce 0xcc442f4133840a 0x261c18784bb0182 0x348469186650d32) (w 0x2e4c0d3812c828f 0xa8453a412d86a2 0x2bb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,515041091276092816812334497928),(6,1080966727188471920),(8,125356406571147),(9,1121502422638190752),(10,14966702233),(11,15238852613418789494818),(12,3568508561317665567577734331429801237109981194),(13,106115153797167),(14,9150666046528579223649),(15,297137347494716231541116469282),(16,1072086299601892661888882589710),(18,16644571200),(21,8855405529915917942896),(22,10552798666439797186579),(23,999917328870269063),(24,1004408282301333551),(25,1425454),(26,133605495619799),(28,122608500039863),(29,623987673119892091971343695919),(31,563003285842878523),(32,136901480054956),(36,309515236545801054768156917789),(37,122608500007087),(39,76473745663681218024734920),(40,73148203422956718444920966),(41,119307213283462),(42,95662478245914),(43,786519),(44,508960090112966670),(46,1080992018573484182),(49,1292595221972467726),(50,31339772772399),(51,1094478076094898315),(53,1094495120404078731),(54,62126769496111),(55,106114483224721),(56,9187564047075276095689),(57,8892168412026620747834),(58,1004422575752052874),(61,123615100178949695544049670),(64,626471412470475264000929570863),(66,1094475326778867832),(70,436899747497435195),(75,842269348726972551),(76,1121518915715260596),(77,11678122127),(78,1139534965237194939),(80,2031858),(81,8043627195683594010770),(82,119860391682186),(83,7969682573058819367055),(84,1017936125963354250),(85,136354408915040),(86,1491059),(87,56221765911549398990848047),(88,53198639705774138227523718),(91,1085498366040293549),(92,73148719945286740270612619),(93,1094492919233421465),(95,4612122917624391098390),(96,104580127014836859749089308),(97,132506118004919),(99,139102986444973),(100,52174511276858908223245567086349860904),(101,122608500007092),(102,127242468005662085500534803),(103,14966267994),(104,106394770402113081545195617),(108,9039773891463224868911),(112,96768768483467),(113,4169401060405856059451),(115,136905506881749),(116,32156760415885819592554069688405928398093610500102),(117,97318390079534),(118,846779546565230738),(119,100615112966278),(127,1085490119702847633),(128,1425423),(129,1135026967226802235),(130,14631223386),(131,837755300987322429),(132,8892402625595724652686),(138,1080983769819512859),(141,122609976393818),(142,1116998272919207993),(143,594263812443230432954331349006),(144,9187347845702302875808),(146,139103456174267),(147,9187577549076723065042),(148,986406528176251014),(149,67103500542408130997485714),(150,1080970025589129373),(151,1139543211641249949),(152,563003285842378769),(153,562982392370012182),(154,1071969424813433002),(155,119859250946183),(157,1288149352678916118),(158,508942496047513617),(163,5111707018198155783237668954325006),(164,65893541538462498779037756),(173,76473745663671322218782898),(174,102816619602094),(176,1135009920837574749),(183,119859250954395),(186,55312525679948288034725905),(187,1071986468854644945),(188,8781469930986696474758),(189,136351656935452),(190,1071952930192629902),(191,62870636581023926715531404),(192,851216066922332174),(194,8892402600306688778410),(196,133604757184693),(198,133605629862103),(200,4496506894),(204,4169450602750603173935),(209,1585335794821455960),(220,282280554095039643588122443794),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(228,14905419600110310195234),(229,95117554827398),(234,10588723865274370416666),(237,2089335797133173826439968242941962),(238,16644784218),(239,1071962826737049773),(240,4612231007314721120316),(241,1071956778684899498),(243,12215238823),(244,11678310534),(245,12215181446),(246,216198623455821838),(247,1067415241073893464),(248,123314123386405015691821122),(251,11142342363015744405542),(252,63140865388219903148654454255768895554),(253,1121499123834839191),(256,76171514118675878886400139),(257,94911671369464737698267180),(259,1982567),(262,40686628233238),(269,837765199746654346),(272,16107307089),(273,4726237245441444848388429166248070),(274,25942769225122153660684405521167855167062856146970),(275,19193315345),(276,4169428081451716706321),(286,106114483200145),(291,126039482375448200147902523),(292,8929088884930312003606),(293,9298240001319963680907),(295,11142914389993918423082),(298,76171182090813144554938540),(300,37783211944481458322112560),(305,9298239956233342238746),(312,75264044963701557141061766),(316,76169410888086656026796054),(328,4868293345967603203088656224075916),(329,138554573168781),(331,14020088509750865256508),(333,1094477526070509718),(334,1121529362753675410),(335,11289920813158069854226),(340,1099011913835520147),(345,837769598330101906),(346,942176),(348,710653753731745931708299280432),(350,166029410197518),(353,1071969424813547693),(354,1982560),(355,1121499123834839206),(356,8781713148458265034890),(365,1585399022444314678),(366,193528878342224),(367,15791237168294584082458),(370,7017998479299053705291418459914246),(375,1288149346638323759),(376,12987624852550708895836),(377,1134963187700703323),(385,124259512213643),(390,1080983763846643793),(396,1982678),(403,8892402596457726746766),(409,74961592138866218084008086),(411,2031845),(419,500915584819723041118006952914951292125218),(420,117657945956491),(423,752127529204236302),(430,41875144472763757057525538908229812372),(433,10201489432),(434,12215091228),(462,12027736550504451858438),(470,125356406571179),(472,8191327264458147504329),(475,123314123386405014953541657),(477,16711819465),(478,1094495120471548039),(484,4612095881731566403598),(485,1486237360156401674),(498,9298275989428407902297),(499,100617260572810),(502,130857051988138),(521,12483739706),(522,183623811121199),(523,9003105606937009897652),(524,111232981865750740874043440),(525,16913186940),(528,1085492868750647441),(532,166581380890638),(536,1117014765660586081),(544,1121530463943147702),(550,8966194082950402990227),(551,136905507012789),(552,16644522042),(559,125356406612139),(564,684603224963620951),(565,1089973376687440046),(566,12215058456),(585,136353804386393),(586,9335052420824926757018),(593,1026940026482163865),(595,193520556793933),(607,508963939007823920),(608,1080969473349263407),(618,157234122432526),(631,119857237680263),(632,1139536064883155144),(641,138553297944732),(642,8781713156704870924464),(651,1982691),(654,16644964464),(665,121510666264714),(666,139102986346675),(667,13282196222757367775272),(669,1135044011537334451),(670,1094502817254269082),(671,96723363809133160428929071),(675,436899197002948622),(685,16644980832),(686,37480722217142522764345388),(696,29058351118),(697,1135039063399170220),(707,130855441146029),(719,1017936123883004058),(730,1135026965348057115),(735,71939498851661743324774539),(740,133605830647955),(741,21543215118),(742,103366643605651),(743,1135043461982617780),(754,9335079424828692971659),(758,111605128052750),(761,8412697185146740506780),(773,8191327264457543311495),(782,73450656243292862095245459),(786,14351864145614343323654),(787,991328),(789,9150422813660022513722),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(795,3514655),(796,3547451),(797,1292601820317581404),(801,132504104411281),(804,1117025214712873136),(805,1089983823323029677),(811,3547417),(814,3416349),(815,117660630597718),(816,1022435325195247754),(817,3023135),(821,136905573982361),(823,9187564047073665196177),(825,14499591248083033849922),(826,3187015),(828,4612122915974116999197),(832,1032515441575152628765896966170),(834,2031712),(839,614054529363309102598229131288),(841,10589552563342484930620),(844,3416379),(847,8043694750228364476572),(848,3350845),(849,80273610948675),(854,3547457),(855,14942313105852063088706),(856,842270998598467723),(858,80273610948710),(860,1080944184179867760),(862,33853944717761840547381292),(865,1116972981198831736),(868,3383631),(870,3481935),(871,3514703),(874,1094498968694874259),(878,1121529911972389045),(883,139104396050640),(884,1135044011537334452),(887,15637995654),(890,139104933011696),(898,125356406628524),(900,16107069552),(903,130307430187179),(905,9298240007911865663622),(907,1558296054712647739),(909,133605831188693),(911,133605831123122),(912,43985431379982),(913,40686628061198),(919,999920078253867213),(920,1117010368285564975),(921,9150589446846235230297),(922,123617277192009961460531234),(923,1094478076094898349),(939,842273747645841542),(972,819735405792378934),(974,837749804301860922),(976,864771402066083904),(977,9298276008122253246514),(979,117659825176662),(981,981864992377716826),(983,80273610948704),(984,1121530462466654360),(985,601707171482019217629267410998),(992,76170554820422352447176816),(998,76473745663678469782593736),(1001,157236270161967),(1002,76473745663674071132086487),(1005,999917328870719511),(1009,1121529911972421813),(1025,8966117539901095993498),(1036,981886977240703003),(1039,981886983817609243),(1054,9664389136),(1055,122058744193121),(1057,136354341593271),(1058,1071953480082890894),(1063,100617461899411),(1099,783705507583754289),(1100,1504264404458881094),(1101,125359158403281),(1102,3383583),(1103,2629919),(1105,136347026006112),(1108,157784281153584),(1109,9039985566143269421200),(1110,157236270161942),(1113,292764765326065678),(1115,102261024579611),(1116,13614161041142954975246),(1117,1094495120471548102),(1118,3383599),(1121,3383611),(1122,9298276039463033012434),(1124,1026940026280878283),(1125,14161469587),(1126,1121530462936424652),(1127,3547423),(1130,100617059221639),(1131,100617059246215),(1133,1441214007528063023),(1135,211692274780913678),(1139,1753209),(1140,2031830),(1141,157236270161934),(1143,16644751542),(1144,100617259712559),(1145,2031798),(1146,1094477525801844870),(1147,14630723674),(1149,53332488175633),(1150,13356089511),(1152,8966117539901095993546),(1153,129754184671371),(1154,132502896615563),(1156,157233853964302),(1157,4612208489316651565116),(1158,136904768675993),(1159,1139547611231568050),(1160,1139543212849643722),(1161,292766964349321230),(1163,1121530463808848073),(1165,3514721),(1167,37782510941179012280967216),(1170,157786428899408),(1173,3383643),(1174,2892123),(1176,1134987379708313724),(1180,3481903),(1184,1288115262180515862),(1185,118210050842771),(1187,3547439),(1188,126039482375448200147861563),(1191,76472970805842434749710536),(1192,3416445),(1196,14315123807345938333762),(1198,1094495120403964043),(1199,8228094636420488282251),(1200,139104933011672),(1201,133605092679827),(1203,1116992773347090489),(1205,601710798259604159010306146443),(1210,136352328237120),(1214,515041091275998237371667669128),(1216,2398346971951317434382),(1217,2892111),(1219,3416411),(1220,1139547611231748312),(1224,53332153073678),(1225,103916131229862),(1226,539802914745270831757384581259),(1227,16912449657),(1228,1134992872366907451),(1233,7969961829224555110547),(1234,86749393237972751969910843),(1235,119857237196827),(1237,4169401060403439853593),(1240,102265051201563),(1242,2040037),(1245,3481969),(1247,138553096110173),(1248,130855441244333),(1251,1094477526070542490),(1255,130857051578507),(1257,130857051480203),(1262,1139544860908855477),(1268,1094495120404332698),(1269,999917328870465671),(1270,68916963067816319242567830),(1274,12953428128),(1277,133603213631638),(1278,8966117539351138853014),(1280,1139540462862344379),(1281,999917328870744214),(1287,999919527894032538),(1289,1094498968359362743),(1292,106115422879917),(1293,1292566082363932698),(1294,139104597278893),(1296,12214992912),(1299,414381198463688726),(1300,12885426231),(1302,436897547735482382),(1303,53332219740177),(1304,157234122432534),(1305,62871522110311706454532236),(1307,3579082731499056414746),(1308,911224823001645758592762781710),(1309,194069171617862),(1310,436897547735875654),(1311,1121529913046130869),(1312,436897547735482390),(1313,136905506873557),(1314,1657386792527921249),(1315,1139547611231781084),(1317,133603213631662),(1320,8781668103664690380938),(1321,139104932790485),(1325,106115422724249),(1327,37782916774043986845720624),(1329,999917878962176200),(1330,23689642006),(1332,999917878962176135),(1333,37782510941183410327478320),(1338,12282380462),(1339,1071986468854644940),(1341,43985162944526),(1343,1974494),(1345,136905573965977),(1346,436899746759131150),(1347,53332488568849),(1348,8191340772507713495179),(1349,851278747542053002),(1350,19193348113),(1352,16108036296),(1354,157784281153592),(1372,1085498367919333552),(1373,8892402627796627103889),(1374,1139544311555875029),(1376,14362787926),(1377,999920078253678731),(1378,990912328639144075),(1381,1139516821147566234),(1383,9335137990867450216649),(1384,436899746758737942),(1385,139104395927753),(1388,103366643654795),(1389,6369280803736230665563365718851643),(1391,19193520150),(1392,1026942225773822109),(1394,67797402364884203993368181265519886346),(1395,247603725590029681966163705866),(1399,1139544862318362829),(1400,16712106073),(1401,1026941125792456904),(1403,1121521666105204940),(1404,1121521666105114777),(1408,1441220604597854264),(1409,1441220604597854256),(1410,139104932987061),(1411,139102986395821),(1415,842273747780214938),(1416,1017935025579573418),(1421,136905506881717),(1428,282280554205729115229634494482),(1431,1026942225639629000),(1432,139101174456480),(1433,1094495118525128843),(1435,1121529913046393045),(1436,8966117539350199099539),(1440,131951059804241),(1444,139104932790453),(1445,1139547609687883957),(1453,157236001628185),(1455,102816284008602),(1456,14020088505352482938909),(1462,15089733922307694616582),(1463,14020966716625669070901),(1464,117269494144196338226946082),(1466,14942272563556993163270),(1468,1441187618846318617),(1469,122105197422654854925770786),(1473,133605831155925),(1477,999920078253801619),(1484,14362869824),(1490,114912589840528),(1491,9298023808193931911324),(1492,98416425255046),(1493,999917328870326406),(1495,1094498968963571890),(1496,1094498968963571893),(1498,73450582456316567458594962),(1501,1135039063399309484),(1502,100616992112774),(1505,1876088),(1510,9298276025712023183453),(1514,16912924796),(1516,16107880560),(1517,12886392896),(1519,1491040),(1522,16107618416),(1524,1753270),(1525,1504264404458881038),(1526,1080966175620202523),(1527,1585335794821431325),(1529,14362140768),(1539,8781496958631842013357),(1542,9298240007917234692266),(1543,824256600088977543),(1545,102816283992218),(1547,9150287705671201398812),(1550,8966117537147685855366),(1557,106115422920864),(1559,132506990543024),(1560,132506319184045),(1562,16712106224),(1563,999920078253432971),(1565,193521630584924),(1566,16443531443),(1567,139101174456496),(1573,139104932995265),(1574,8191345281055680061597),(1575,1139544860908757149),(1582,1049460773465284818),(1583,1818799),(1584,139101174358189),(1590,1121518367436062921),(1595,1080963972637270070),(1597,7121262966551994310710),(1599,1032498818955813392054854328346),(1601,193521630584920),(1603,119311374590104),(1605,102265051635847),(1609,139101174407344),(1610,1134986279256858705),(1612,119860794843274),(1615,15973785818),(1622,7584137297),(1623,8781713152855103619244),(1627,79172421288017),(1629,1504251209648308238),(1630,9298240007917234651306),(1634,981870491076845706),(1635,1085464278965002406),(1638,118209782366361),(1641,1139541010403442861),(1642,15235186860),(1647,123615100178949695544115210),(1651,999919527893885067),(1652,1085463728873414798),(1655,133056746307754),(1657,1094478076094898346),(1659,102816619511955),(1660,133603213631623),(1662,8412557571358731853959),(1663,18777373889419200718953653516160606242),(1665,136354073067610),(1675,76171366630310925731004551),(1680,119857236893723),(1681,1288149350664855566),(1682,139104933011688),(1693,12081004646),(1696,8966144560948835467414),(1698,1094495120404390089),(1699,508960090381213718),(1700,183623408468015),(1702,1139544308938367149),(1703,1441214007528095791),(1704,1085498366778515626),(1706,138555109589116),(1707,83022188437600),(1709,968367938397724810),(1712,134702322532448),(1717,1288079525166833681),(1720,1860048775021150222),(1721,123315045737123898500644930),(1727,19194372122),(1739,2213875024314650247182),(1748,76473745663678469447049394),(1754,1139547611231649980),(1766,1071986467243679917),(1771,1982551),(1775,222849156487367541195838472207),(1776,436899197539819542),(1779,8892357563211104788625),(1781,16617195810013112862227187352484405254),(1784,76473561169208987493032109),(1792,1071986468384489611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f20b8c2c705d1 0x27ea0c1ccf30b9a 0x2bdc3054187889a 0x148c387418b872a) (w 0x6ae28489008343 0x4a20d9c5b90b51 0x15d46a841298016 0x19e0338182839b)) (q (w 0x48205bc575016d 0x15dc0c240138026 0x60e0db8ae68243 0x42206fc0df1345) (w 0x2b6405c41098aea 0x6162f384308173 0x6720e8c00f12d5 0x226044826b1152))) (q (q (w 0x1ac20e9c4a90779 0x18c0cf41d982d2 0x496092861880c7 0xd4c01980d90c31) (w 0x36642180cb0096 0x142402587310065 0x199469141f39086 0x156c04982a50d02)) (q (w 0x201c428814f0662 0x6c4df878510da 0x32c0258033025a 0x36442180c30072) (w 0x30c42140d983e6 0x26ec451857e829f 0x155c04984d50cd2 0xd4c649861704ca)))) (q (q (q (w 0x3584433812d0f0a 0xcc00d88070196 0x7ce42180390096 0x6c0f980ab0a05) (w 0x32c0258033025a 0x2ae0a780d91086 0x21c04988450065 0xba407a834e81b3)) (q (w 0x327c008412d85d6 0x2062008c62100ea 0x10405540759a42 0x28641bc833f0083) (w 0x104630846a829f 0x7ce05586f5160a 0xcc00d86f50589 0x324c04c8c5f0156))) (q (q (w 0x12c62f42058156 0x2e426385328427 0x33cc11d8a0119de 0x57422f80411596) (w 0xd1401c862304a6 0x2f0c10281f302e2 0x2fca05cc0ab0bce 0x23f42d282e7090e)) (q (w 0x73c374809914ea 0x2e4019801b10ca 0x14ea04cc0ab186a 0x2ac2f38a75010a) (w 0x2ea2042c0990172 0x21417482ed1aae 0x84c019801b10ca 0x2bdc61e8b108133))))) (q (q (q (q (w 0xf4c0d5812d00d6 0x14b442885fb0bfe 0xcc44b81750452 0x2ac2f38bc318be) (w 0x219c65b88650132 0x210410387450116 0x20fc40388650bbe 0x17f423c8348825b)) (q (w 0x12c00a88ab177a 0x24055812d0196 0x3d44fd404b8132 0x6c04986e9023e) (w 0x75c05c80331156 0x2ac0258171186a 0xe6025803918be 0x12e055808502e1))) (q (q (w 0xe40258281029d 0x12bc0d589948097 0x2d41dc889b1192 0x1e411185ff00a6) (w 0x16fc02085bb04ae 0x2f0c61a82d30dd2 0x12c00480b90bce 0x69c1bc8099012a)) (q (w 0x2ac140837f0352 0x8241b340418072 0x69c020899304b6 0xa0404a837906fe) (w 0x12c01c80990172 0x69c09987848083 0xbb4009829501ea 0x7a440380ab05d2)))) (q (q (q (w 0x104019801b10da 0x2405c80390096 0x30c53f80138132 0x13b447d40138026) (w 0x22244d887490f16 0xe620483ca8037 0x9fc2c88c990aa1 0x1062b1820b120a)) (q (w 0xcb458189490d4d 0xcb44d288ea8097 0x1e62b98a7680a7 0x2164e98c0d04bd) (w 0x15840bb845f0b21 0x174c13c409987da 0x3d402180070f46 0x120c00a80330026))) (q (q (w 0xe8412f81930566 0x244e989cf0496 0x8ec11f82350152 0x6342b984230526) (w 0x118c55e8b37052a 0x142453b84350b52 0x1c7c06f8621071e 0x42003cb830716)) (q (w 0x29dc00380ab8ac6 0x1e2848621071e 0x2e63b180fb0fd9 0x652061c1eb12bd) (w 0x32e0b9816f00b6 0x186a08fc35d031d 0x1d0a096c34d19a6 0x1cec39e8751123e)))))) (q (q (q (q (q (w 0xec04981468267 0x2bc15c8d228077 0x3c40c984c10126 0x92c4e789d312fa) (w 0x9041bc80a9001e 0x155c11f823b0342 0xe241dd83c314ee 0x5429686211522)) (q (w 0x26ec51c40af8066 0x30ec37586f10d92 0xa4c53b414f8c42 0x2bc008407f80fe) (w 0x2be003818d0a12 0x6740cf84b50171 0x155c5228711119e 0x16d20aec3c50a9a))) (q (q (w 0x18c39080b909be 0x2f945ef840f02ba 0x2f7c0a78be480c7 0x18e284862100c6) (w 0x2e6008820b03c5 0x53e310845f1819 0x209205cc6210171 0x223c42c880f00a6)) (q (w 0x2bc0a780b882bb 0x2be3108509193e 0x18841fd83ef0a99 0xfb410583ac829f) (w 0x188464f85ff15ee 0x149c3fa416f8a12 0x2f9446780591212 0x5d628a86f708da)))) (q (q (q (w 0x37e21e80df0b5d 0x24c5f589831875 0x3c40c98be5137e 0x634284800b026e) (w 0x7ce0198015000e 0x2d04244817500c5 0x1c4c05a80df0126 0xe240f9809f0086)) (q (w 0x29440bb8a77078a 0x844119823517be 0x1884107822f0462 0x14240088033002a) (w 0xfb457b85fe8087 0x327c057816f0086 0x18e47986210a12 0x7b44a886050b69))) (q (q (w 0x24c12784c10d0e 0x64c4df81ad0522 0x53c2ab89cf13a6 0x1e4657821b06c2) (w 0xcc0c6862104aa 0x292c00a80f10026 0x142400380630daa 0x1d4060409f83fa)) (q (w 0x130434381ed130e 0xe245198093049e 0x29dc1e289bf035a 0x29440b9819302ee) (w 0x8c41088233046a 0x18840fe809f045e 0x3c40098033031a 0x18c36a8a4b002a))))) (q (q (q (q (w 0x45203ac509000e 0x98a04fc9a70332 0x24c04f819d0c76 0x64c4df81ad0162) (w 0xf1402f8557047e 0x303400489cf13a6 0x32f405485550a9e 0x3c40188a4b00ea)) (q (w 0x142431080150066 0x4c36a8007031a 0x207c0ce405f80c6 0x33c42e40639a46) (w 0x27e105801080eb 0x47c0d8807f0325 0x21604280a880ff 0x17c057c0110416))) (q (q (w 0x5202fc5090c42 0x212057c621015e 0x216284809f0c42 0x86c04fc2ad11e5) (w 0x1bdc4a3824e8163 0x26fc0d682f10522 0x4c1b0868500fe 0x92c4e789d3082e)) (q (w 0x7f42fe814f0162 0x188465e825500f2 0x2bc07884730b56 0x16a421e80070a12) (w 0x17c2d880850066 0xbb420b4079831a 0x11ec004824b03d2 0x17c2d880850b52)))) (q (q (q (w 0x6b4519803a80ff 0x64c1e28389137e 0x2944009817714ee 0x8d41178233026e) (w 0x2a2c0e5820f0086 0xcc03c807f0152 0x10f405780f1010a 0x16ac2d48295084e)) (q (w 0x1424310805f0b62 0x29da003c007031a 0x142464f80990156 0x219a003c621000e) (w 0x14c3ce403b82ba 0x1ebc49887ab0f42 0x1d2021c087012a 0x33fa02fc2df02b2))) (q (q (w 0x1bac2c08b79094e 0x19a444e89bb0d4a 0x159c0084075881e 0x1e6310850914ee) (w 0x159430d82310021 0x1c0c6807907da 0x30a003c6210a12 0x652008c16d09de)) (q (w 0x12a403cc0f10362 0x1a41ea838f0bfa 0x9f411c85870022 0x14243108c0703be) (w 0x168c15682b119aa 0x27c190818d000e 0x1a7c07f80788023 0x4d41f48a9107de))))))) (q (q (q (q (q (q (w 0x17ec57b84a1094a 0x1e628486210bfa 0x90402d80a50aa1 0x11e423b803680b7) (w 0x8f42fe809b008a 0xf5434f81c10712 0x54190850900d2 0xdc16188cc806f)) (q (w 0x147c31081e700f2 0x27c15682b119aa 0x1c2d18011002a 0x1c66a820f031a) (w 0x1bdc356853e8023 0x192408e82f1004a 0x12944648504806f 0xdc2fe85fb0942))) (q (q (w 0x2e400a80330292 0x2e9c11f89bf1382 0x4419283410696 0x18842d182ad024a) (w 0x335428f818d0a12 0x2d043904011800e 0x2e451980330126 0x12a417581ad0292)) (q (w 0x16b41d085cf0906 0x10f42c88389071e 0x70464c83d5198a 0x270427783c500d2) (w 0xd041a58237047e 0x83c18e805b064a 0x63409685090c42 0x33540088c13028a)))) (q (q (q (w 0x9ec05c4011800e 0x1424009800719aa 0xcc411e8364806f 0x137c47d86811442) (w 0x19945ea81590026 0x4c5ef841311d6 0x14240098093020a 0x1c66a80370066)) (q (w 0x30ec5f240458022 0xc4c0fe85510ac6 0x22741e286990dd6 0x188403181470cca) (w 0x24c2848d21137e 0xdc0198bdf0826 0x11414a800719aa 0xb2201bc0130022))) (q (q (w 0x64c11982410106 0x36c069803706aa 0x188402282b3001e 0x1c66a818d0a12) (w 0x63406380130022 0x291a01bc00719aa 0x4ca022cdb5047e 0x288202dc7451682)) (q (w 0x4140ac8bd50262 0x442848bdf0826 0x1e607d80be80c7 0x18c66a827d0171) (w 0x2f6a031c0070a12 0x24c082841300a6 0x18c0198bdf17aa 0x18e01b80110a12))))) (q (q (q (q (w 0x33540c6804511e5 0x362031c063000e 0x240c53a407f84ca 0x19842b3861b046e) (w 0x63450e85a305d6 0x14c03f804a8107 0x1d743b1875b0ee6 0x9f43a8407f8eca)) (q (w 0x216049808b0066 0x101c64a840f0f81 0x56402580850e42 0x9f43a2404b84ca) (w 0x22741778a8d0066 0x12c4368b030d4a 0x16a025c26502b2 0x137c020827d150e))) (q (q (w 0xc440e882b0066 0x9942c383c50096 0x30ec0ae404b8c42 0x20ac01984df0082) (w 0xc63108031103a 0x126c24b855d00e9 0x22743758c831876 0x1abc5bd824c80eb)) (q (w 0x100c24d84970a56 0x30bc01984070a2a 0x1d401d80410ac6 0x14c3e3887f1112) (w 0x5640c8821d094e 0x1bac33486cd1272 0x23ac44e86a516f2 0x9140c1403b81b2)))) (q (q (q (w 0x198414a804714ea 0xc44187804783ea 0xcb458183c905be 0x2de401d886110da) (w 0x1a6435286eb0062 0x23ac332889d0c6e 0x1fc10e804b01b2 0x56431085090106)) (q (w 0x203c07f873a8063 0x144c61d84070822 0x6746f580208077 0x233c56f809301f2) (w 0x149c13b858280eb 0x65c5ba84030392 0x9f439d408581f2 0x67c113809581b2))) (q (q (w 0x2540ce40998c42 0x103c04c808511f6 0x1d40198041101e 0x1b244dd895116de) (w 0x1bc437686ad119e 0x137c01d86f70dd6 0x202440a87ff101a 0xc4403879b1002)) (q (w 0x1424041807f043a 0x3ac3a140318c42 0x2a34049803b81b2 0x11c5814075833a) (w 0xc441878b0116f2 0x18dc34c86a505be 0x188403a8665113a 0xcb42848853043a)))))) (q (q (q (q (q (w 0x13a42728ae4808f 0x2c0c0fa86930c66 0x1b343528b0116f2 0x1d61968669113a) (w 0x36431780f9033d 0x2c0c0fa82650392 0x21610e86211602 0x1a0c348829f0405)) (q (w 0x3e4312862f16e2 0x188413280d9033e 0x76c4c04095843a 0x1a0c348829f0406) (w 0x2660cf80f90c5e 0xee049808b0075 0x1a9446180950131 0x216196821d010a))) (q (q (w 0x14ac20a80391a91 0x126c07440399302 0x21641868c83012b 0x266429882f0f52) (w 0x164420380950a29 0x158c019803904ca 0x1b2448d80990082 0x2145bc86a50d56)) (q (w 0x67c07c8b6d0d8e 0x5440aa80750076 0x215c196885d008e 0x217c402881b11ee) (w 0x21443d4882f10a6 0xb6410e85970062 0x1884284808300fe 0xc41578ccc8063)))) (q (q (q (w 0x3354008803700c6 0x2d042014039800e 0x17c34283970d9e 0x168c2d3866b0906) (w 0x240c2b484a3199a 0x21c01c81c10086 0x147c12e825f03ca 0x82c31080410226)) (q (w 0xdc0318031002a 0x44284800719aa 0x21446b888588073 0xf1402586a50116) (w 0x161c13e837300b6 0x54020803904ca 0x4401b80630062 0x1884284800719aa))) (q (q (w 0x33342d18c348073 0xe619680388077 0xec44a88131052 0x188428480150082) (w 0x335400880370062 0x1142021c00700c6 0x10401d80250072 0xc43108509002a)) (q (w 0x18c66a8011006e 0x9f40704039800e 0x10c01c89968077 0x28742d182ea8073) (w 0x18c01881130072 0x63466a8011006e 0x15140904007800e 0x56c5a44011985e))))) (q (q (q (q (w 0xc6003818d0a6a 0x16b401bc4731635 0x1a1401cc0070b7a 0x10c1528bde8087) (w 0x69c3c94043800e 0x3ec5178de10ea2 0x1f8c3b9837b0b6a 0x122423984a90312)) (q (w 0xc458d885f0ffa 0x11e02180070a12 0x63402389dd1aa9 0x17046aa4047800e) (w 0x11e00380470b7a 0xca025c5bd11e5 0xa0c51084131ad6 0x233c548805b851a))) (q (q (w 0x129424481a30dee 0x6241bc87e3089e 0x11c4798b1b08e6 0x142408280070086) (w 0x17e33588f2808f 0x18e09c84790285 0x16b4239847b0281 0x1c03182d5059a)) (q (w 0x5ec19d825880c7 0x17046aa8d0312ea 0x142402f85b10b7a 0x11c1328043000e) (w 0x5ec19d890a80eb 0x98203fcd5512ea 0x5e431080270046 0x1d400a862100c6)))) (q (q (q (w 0xaa2011c047035e 0x982013c007087a 0x4fc053803d03d6 0x122407081e31ab6) (w 0xb542e089bf00fe 0x8c02f85b10b7a 0x1424310801500ea 0x8e0238043000e)) (q (w 0x104a01cc03911e5 0x1bb45ea81051292 0xa9c2fe84890a22 0x1c2de80430072) (w 0x14244798031137e 0x1dec19d88148073 0xa9c051403d9332 0x142401c8325007a))) (q (q (w 0x23cc2de80270062 0x2bc46f04027800e 0x206c3ae877d01f6 0x23cc01385bd0fce) (w 0x10c00385090046 0x17046274023808e 0x104c12386ec804f 0x12245ea8bdb0346)) (q (w 0x10c08d88f30bfa 0x6340118027008e 0xc600382a7059e 0x1f8a01cc0cb031d) (w 0xde00388f3006e 0x104a008c2850021 0x445f2403d8e2e 0x104c3e980331442)))))))) (q (q (q (q (q (q (q (w 0x144c61d84070822 0x1b9449588cf0dd6 0x16ac2d68427007a 0x12c01b80430062) (w 0x462848105000e 0x4408d84df17a9 0x1c01180270086 0xbcc47b4011831a)) (q (w 0x11ec17540238ba6 0x9e0088007054a 0xe437b88cf0275 0x31fa018c1b101a2) (w 0x1ccc31583e5029a 0x22743758511182e 0xde4df813b0cca 0xe14224832f0d79))) (q (q (w 0x12e414b84a70c0a 0x1ccc31583e50af6 0x2b4428882f10752 0x1bac3328951130e) (w 0x2f3201cc19b113a 0x64c0a280390046 0x1984018803700ee 0x258c17580ed01ea)) (q (w 0x16bc2d882d50b82 0x9c0c485ad0dba 0x4400982a50176 0x14240c680070086) (w 0x461968a5e800f 0x8e2a681a10aa9 0x9e42788d701dd 0xc632f80131581)))) (q (q (q (w 0x203a01bc40f1049 0x28fc2204039881e 0xaec319403d8b7a 0x3540e085ae8087) (w 0xf4c24084d11752 0x1c0d5843914d2 0x14542058d72808f 0x1984479404b8a22)) (q (w 0x128c57b845d0666 0xa545d78047079a 0x2b6c0348145061e 0x142443881ab09a2) (w 0x2bdc1de405f8872 0x35c33081bf11e6 0x27a46a08a0f07a6 0x16b414a830f028a))) (q (q (w 0x136430485b10b52 0x21c4284843900be 0x60a02fc9510d32 0x892002c1b9000a) (w 0xdc428985110752 0x197435286eb06e6 0x18e1958665113a 0x307203ac9e90069)) (q (w 0xba005c00b000e 0x2d7a017c5090872 0xfc4267407791ea 0x351421c8425174a) (w 0x20e0ac84bc80ff 0x216580889f1159 0x29fa04ac0070c45 0xcb40ea4099800e))))) (q (q (q (q (w 0x1c6368ae08137 0x141a04fc43910e2 0x298c1c4838b159e 0x28e04f8439000e) (w 0x17e083805f0dd9 0x1f5443288890a22 0xc1c04f80a30912 0x136447985e110e2)) (q (w 0x416c85e31582 0x178c56080350bba 0x27e16c85dd0002 0x17740008b1b1a75) (w 0x28e2f082d911e6 0x1bdc41188cf00b5 0x219418381a314d6 0x128402788890912))) (q (q (w 0x129404f85dd0002 0xb6447985e31582 0x41202dc2650bc2 0x15842c8805b0e5e) (w 0x2bdc2ee8001000e 0x178c560857510e2 0x178416c88f3013e 0x12240ac8a3680b7)) (q (w 0x10e408284df084e 0x1284027888900b6 0x28c25285dd0002 0x27c2f18ac110ca) (w 0x13e2f082d911e6 0x27d432181a50035 0xb8c4a0401b8bc2 0x1e2c4d880490136)))) (q (q (q (w 0x1edc4378835060e 0x1f40bf40a38bc2 0x6743a480870516 0x208c051809b151a) (w 0x11444483070036 0x21942ee8001009e 0x178416c88f3013e 0x56440181048037)) (q (w 0x2b04003801b028a 0x177400082d90bc6 0x16c023401b813e 0x42f18ac10872) (w 0x16e04f82d90bba 0x3ec51383c5016d 0x11b402d810509be 0x13c02288890036))) (q (q (w 0x23cc2ee800110ca 0x6e2f0809f05b2 0x122426f896117a9 0x21940ac8a2f11f6) (w 0x23cc52184211442 0x178c56085dd0002 0xb642f088710036 0x13e1d88a62808b)) (q (w 0x1084022807f0209 0x23cc438801b1486 0x178c56080070bc2 0x6e2ee800105b2) (w 0x136427b805f0a1d 0x1f541e688890356 0x103c438848915ee 0x23cc00d8be50bc2)))))) (q (q (q (q (q (w 0x2b042ee8001060e 0x28ea022c2d90bc6 0x57c03a8c3b078a 0x2624283895d0d6a) (w 0x31741cb84d90712 0x22ec1de804714c6 0x2f94003840f008a 0x2b0421c88f30036)) (q (w 0x177400082d90bc6 0x23cc52185e110ca 0x416c85e31582 0x137c07140458bba) (w 0x41400d8be510ca 0x178402289611112 0xb6447985dd0002 0x120407a80be80b7))) (q (q (w 0x414003805b084e 0x2b0402289611112 0x23cc2ee80010bc6 0x6c5f28865081e) (w 0x11b202dc5e105b2 0x11408284a900f2 0x219400d8be5081e 0x178c56088f300b6)) (q (w 0x291a00dc5e105b2 0x2bdc00d8bd50aca 0x178c560803500b6 0xb6447985dd0002) (w 0x6e02285e110e2 0x2a12022c46910c9 0x135c26883c509b2 0x1bac16e84ce80b7)))) (q (q (q (w 0x674390889d078a 0xeda02dc05b028a 0x13744ac405f80f6 0x39c1ca407989b6) (w 0x2ebc000407b95ee 0x1fe045873880fb 0x1bd204dc08b0e9d 0x375c560409f9896)) (q (w 0x4c477809f0026 0x28e2d78000813f 0x2052c90f0001 0x2bdc5a440998132) (w 0x2e0058000814f 0x2a60ac832d061d 0x2055c27f198d 0xa9400040af8872))) (q (q (w 0x2de2de80008163 0x205cc5ad0001 0x16e400040bb8b46 0x30621b8000817f) (w 0x2061c43f0001 0x16ec00040c7855a 0x33e15880008197 0x2068c2af0001)) (q (w 0x165c28b40d393d2 0x37e509800081b3 0x2071c8c50001 0xa6c00040e7948e) (w 0x3ae36e800081d3 0x2076c71b0001 0x1f5400040f19176 0x41e58d800081ff))))) (q (q (q (q (w 0x208aca4b0001 0x2e0c000411b9672 0x4865da8000823f 0x2092cbb10001) (w 0xef4000412d8f66 0x4ce67c80008263 0x345a09ac7370001 0x349400041378b2e)) (q (w 0x1ae03580008273 0x209dc7cd0001 0x350400041418a7a 0x51e2cb8cee8287) (w 0x14ea0a4c9610001 0x36a4000414f8b2e 0x56e2cb831882a3 0x2050c5970141))) (q (q (w 0x258c000415d93f6 0x1462cb805082db 0x20b7c1d10001 0x165c32541738c3a) (w 0x5de2e4800082eb 0x201ac0350001 0x353400041798356 0x5fe4e3800082f7)) (q (w 0xa720c4c1b30001 0x19c000418d8b2e 0x63e0e9800080cf 0x9220c3c1870001) (w 0x11c00041918b2e 0x1d603a8000808f 0x201ec03d0001 0x25740004007800e)))) (q (q (q (w 0x14e02980008327 0x204ac0950001 0x2ccc000407780ee 0x65e4fe8000832b) (w 0x20ccca430001 0x1ec000402f805e 0x28400388e88003 0x6862078a3c80f7)) (q (w 0x2e20d2c5d30fe9 0x47400c41ab852a 0x47458040198fce 0x155c008411d8fce) (w 0x4443d7401184ca 0x6960d287fa8223 0x1f40bb80d70285 0x379c05a40d78242))) (q (q (w 0x103c20887f70e72 0x62447941218fe6 0x29945f74177815e 0x1de40a281770ffa) (w 0x121c07a8c4d09a2 0x1fbc24480af000e 0x5de3f980d701e2 0x2bdc0988ce70f31)) (q (w 0x33c0578007141e 0x33e3f980d700fa 0x2cc05a8c7b0359 0x21c243802900fe) (w 0x22740cd819d01ea 0x63c24485110dd6 0x4b41f883f90262 0x5140b281690a0e))))))) (q (q (q (q (q (q (w 0x2bc00380e3019e 0x13643f980d7024a 0x233c6bf40b381da 0x144427a86f713da) (w 0x4c424487ef0166 0x2bc0038169025a 0x2ce26c87f301ae 0x2ca05ac0cf0349)) (q (w 0x28f2059c0b5028a 0xe543f783ef0242 0xa4244811f1192 0x4b40178131073e) (w 0x5dc1e28169072e 0x35c059817909a2 0x1c3f9807d024a 0x2bdc4794029815e))) (q (q (w 0x4c40bc87f3079a 0xecc22e8af28167 0x36c24381970172 0x1a4059879901aa) (w 0x1c3f9817909a2 0x16c40d54069815e 0x1f94198890b061e 0x25c3e540b38ffa)) (q (w 0xe5c02c809300fe 0x7044f58ad10fb6 0x514059811b02d2 0x13c4597877900ea) (w 0xa4057800715c2 0x1bdc31c840f09b2 0x1fcc03487ef1906 0x129447940598912)))) (q (q (q (w 0x1de202cc7f700b2 0x27b427b84f50166 0x1c0a2819b01ea 0x1bdc31c88cf015e) (w 0x12243f987ef0a22 0x1ff203fc06909b2 0x1ce427c8abb023a 0x13645188a870ef2)) (q (w 0x3d41e28af70946 0x5040a180d3141e 0x2bc00387e500fe 0x1bdc46786ad1136) (w 0x12243f987ef0a22 0x1642ba806909b2 0x1ce455d801880ff 0x66c543819f009a))) (q (q (w 0x2bdc25180f50eb2 0x131c1f581410286 0x1fa43cb87f1078a 0x195c46786ad1136) (w 0x1fcc3f785110dee 0x15d403484d90912 0xc9c3e5401980b2 0xbc4f587390126)) (q (w 0x5140e088fb033a 0x6403a811b1512 0x1c02c857500fe 0x1bdc4678029015e) (w 0x136424487ef0a22 0x1b9c16d401980d2 0x25443758b610ffa 0x28c42ab8665113a))))) (q (q (q (q (w 0x1ac3f287790aa2 0x3543cc8ce70326 0x4c403484d9098e 0x13c62e819701ea) (w 0xbe05780070032 0x2440478631076d 0xffc20285110812 0x19a444e86cd0dd6)) (q (w 0x30ec24b81f8809b 0x1bac39285130a22 0x23cc03887f680b3 0x1ff402c86c91132) (w 0x1f94518877909f2 0x13456f87cb00ee 0x13643f487970fe2 0x13c07a839700d2))) (q (q (w 0xf1407883a10746 0x4343ac80bd0a86 0x2e42d880290382 0xbc06983d31752) (w 0x640988007032e 0x1fba014c7ef015e 0x15e43fb87cb1a8e 0x65c07a80290aea)) (q (w 0x1c03484d90032 0x2fc56989168033 0x2352014c55f0276 0x26d419b402f822e) (w 0x6e00d8412809b 0xe52027c0130159 0x1342514059809a 0x1d60268af680d3)))) (q (q (q (w 0x2b8203bc04d01fd 0x13457c407f809a 0x2ce0268704812f 0x33f205ac04d129d) (w 0x1344f640bd809a 0x38e0268142819f 0x5ca076c04d0bc9 0x13408440ff809a)) (q (w 0x46e02684208213 0x9c208ec04d0be5 0x1340c5411f809a 0x602680008243) (w 0x35a053c04d014d 0x13401440d7809a 0x13605e81708053 0xe0c04140bd839e))) (q (q (w 0x178441a4083870a 0x1b3444c8830824b 0x20b42ef8834825b 0x2004518877e8277) (w 0x1a8c07a81950326 0x4a405780071756 0x6820a0c1250fd2 0xe0c1c081310912)) (q (w 0x4c641b813b1062 0x1b4446781410275 0x20dc1c188311132 0x1f42098c1310702) (w 0x1cfc391809319d2 0xe040a2806111f6 0x18641881310706 0x1ac03083d301a5)))))) (q (q (q (q (q (w 0x30dc562812a80c3 0x1c007806109b2 0x174c41d4061815e 0x11c1e6883500ea) (w 0x13dc0b5406b82f2 0x45c07180e9019e 0x4943f486a313d6 0x1ac03080af000e)) (q (w 0x18609287e90252 0x4ea035c5631b99 0x2bbc03a406180c2 0x33e01a80bf0292) (w 0x23c204cc0990275 0x15e43e8826d018e 0x4943f48013102e 0x254074c099106e))) (q (q (w 0x3a60748622812b 0x3a403080950a15 0x20c09686e0812b 0x18441783830702) (w 0x26441b80951002 0x1842ec883480c3 0x20e2ec882280c3 0x67204acb99000e)) (q (w 0x337a04cc08f02ae 0x1642074c06101ee 0x1c28541258236 0x4c654a819a825b) (w 0x4ee2698b8b02d5 0x211a0a0ca1b0335 0x18840204045808a 0x16406580b88083)))) (q (q (q (w 0x192455c80d901a2 0xf3426481e50376 0x30c4055827f0082 0x18842b1890500d6) (w 0x1b4465d85148083 0x2ae248851480d7 0x34ea0a1c5df0ed5 0x1e2c58780d90b3e)) (q (w 0x215c0ac814d101a 0x5140ad80ad0a12 0x1e3848006829b 0x2e20b2c2010ead) (w 0xcc448585b10b36 0x2d426c888f0092 0x122403a83cd0276 0x142428e84811406))) (q (q (w 0x35443987bb001e 0x59c40780dd01b6 0x1840af878d10ce 0x1c2407f400f97b2) (w 0x3e0078bd917ca 0xdcc1b881f50191 0x188a024c6ad0c72 0x43424040b5830e)) (q (w 0x32603086308173 0x19ca06ac06112b1 0x18431240db80c2 0x4ee030855c81bb) (w 0x377a0afc06103f1 0x184010416b80c2 0x5ce03083b68043 0x7c200bc061002d))))) (q (q (q (q (w 0x184025417780c2 0x18e03080628097 0x17a03cc06100f1 0x3408a405f80c2) (w 0xc1c018400d97ca 0x6e16c801a80c3 0x5f20c3c509032d 0x40c030417d8af2)) (q (w 0x2074044874480c3 0x2b406b8be88113 0x40e2ef803081af 0x13420c4c5090835) (w 0x10a4126418b815e 0x22e42c185290a4e 0x4cc03382ea832f 0x87c5944067818e))) (q (q (w 0x23c06e41a183ea 0x335401141a580f2 0x6ae207805a8047 0x6b626f892511d5) (w 0x29a0d7c2171c01 0x29e1ad8b4b09fa 0x320c16083ab003d 0x1a94375837306ea)) (q (w 0x60607a8180803f 0x34ea0d8c15301b9 0x2843c5812f014e 0x2224284812d0bb2) (w 0x1c284812d0bb2 0x14440d184d909c2 0x3dc0d282e4814f 0x5340ce819b0122)))) (q (q (q (w 0x3de20585d90f6e 0x4be0ce809105c9 0x1bac467892b01ed 0x142409680a70dee) (w 0x4b42ec814c814f 0x17643a440f78a12 0xa84189880c8347 0x7f408482eb052a)) (q (w 0x3d401981a319d2 0x28b40cd80870126 0x142409685d901ee 0x145437b8639119e) (w 0x34ea003c0a7000e 0x24c019808702fa 0x2c140a782ea814f 0x28b40cd80f5014e))) (q (q (w 0x233c03d8749029a 0x15ec641840f0dee 0x142409685d9000e 0x1c0a68a2e800f) (w 0x1e284812d0bb2 0x17c35081c50679 0x3e426f84dd02e6 0xf1c33a80d4814f)) (q (w 0x1b242018401073a 0x9cc05385130dd6 0x3e4091837506e2 0x233c04c88eb033e) (w 0x151c24d84970d5a 0x4ec52240a7881e 0x3de13b82730a6e 0x160c2c0822b003d))))))))) (q (q (q (q (q (q (q (w 0xc35280f706e6 0x1bec0ce839d113a 0x36c26f84b50cea 0x1004253851301aa) (w 0x1b4437b87110806 0x103c24d8497014e 0x1c4409d85808007 0x48c456833c814f)) (q (w 0x233c1b9837505f6 0x66a053c0a70d5a 0x14dc0a985830cc6 0x70c0e380e90192) (w 0x36c35086fb014e 0x137c27084dd02e6 0x23c207849b092e 0xd1a053c0030122))) (q (q (w 0xbec17f85ff0f86 0x1ab44dd837306ea 0x12fc37b86f10a5a 0x126c24480a70a26) (w 0x24b417240a7881e 0x33433340c98a26 0x66c217829901ca 0x5cc02f80dd0c66)) (q (w 0x53406484dd00f2 0x29c13b82730f6e 0x103c001808f0122 0xe24d85d10bb2) (w 0x36444189111111 0x12f4064c3c5014f 0x66c2178665130e 0x137c047805f01ba)))) (q (q (q (w 0x29ec24d807909ba 0x17c0ab81b080bf 0x126c03c8675073a 0x1b34064840080bf) (w 0x24407c819f0cd2 0xc2ec862100be 0x14240968013012a 0x1edc00384df08ca)) (q (w 0x17e284812d0bb2 0x24ac3db814d025d 0x144c37b86eb119e 0x142409685d900be) (w 0x66a02fc0070936 0x29a03cc09901d2 0x12ec2cc83c502be 0x19944c389510972))) (q (q (w 0x1764310814d00f2 0x4b400980950006 0x125c28684650a12 0x17c20481730936) (w 0x4b42ec87b7000e 0x142409680ad0a12 0x142409685d910ae 0x142409685d910de)) (q (w 0x120c465818c8007 0x235c48684a90dde 0x4b41b180150226 0x2b403d80030a12) (w 0x162001c509025a 0xad409640078ac2 0x442001c0030a12 0xf442c3405f821a))))) (q (q (q (q (w 0x2e086800a80f3 0x142a047c56501cd 0x177c02240918006 0x2660018761008b) (w 0x304c26689c10269 0x3b2053c0c70c42 0x5a40e540c982d2 0x3360b28c1302ce)) (q (w 0x24206ac00302b5 0xc408387a7014e 0x124c24484911582 0x26606a80990006) (w 0x26400180451081 0x26609980cc808b 0x12a053c32906e5 0x1a943758b790c66))) (q (q (w 0x244c44e826704d2 0xcb407e809316b6 0x5740268118819b 0x2940a880c31be2) (w 0xc4063807b017e 0x237a052c0031582 0x7f410a80330126 0xbac0eb811919ee)) (q (w 0x31c03d804d02e2 0x2640018ac10062 0xc403d8091014a 0x572052c0031582) (w 0x2b0401880a501ea 0x2f62052c0d50006 0xa429680e703de 0xc43281390f62)))) (q (q (q (w 0x30e03d80bf008a 0x17ec06083bf00b1 0x41c05b80eb190e 0x36e03d80031a76) (w 0x67c016879b02d5 0x1ab446786571602 0x3f40558a410dee 0x104019402d8cf2)) (q (w 0x21bc3db880d019a 0x2ae0228865014a 0x55417f82fb0305 0x1bdc520802d0092) (w 0x2ac5ec8c83081e 0x21bc3db832d019a 0x36c10e8865101a 0x178c07e80450006))) (q (q (w 0x30c0c480950966 0x24406a80a50bbe 0x2642ef80da805b 0x1ec04880c3005a) (w 0x2fa405285df01aa 0x4c5f4402d8006 0x1d82016c003005a 0xb601680030286)) (q (w 0x1ae2022c8b710a1 0x13240514049801e 0x188466a80b30046 0x1bac035402381aa) (w 0x89c045889d119e 0xc018883d0822 0x17ec0e68a9080d7 0x2dc2568097042e)))))) (q (q (q (q (q (w 0x5406a8107004e 0xf9a013c02d0122 0x35401d81cb01a2 0x9c011802d11ae) (w 0xee0168091002a 0x6ec61a80bb0605 0xbb401180d10082 0x235c04880d505d6)) (q (w 0x15a011c02d002a 0xec01180f500d6 0x1ec0018031004e 0x5fa011c00317d2) (w 0x7040de80df0996 0x42c0ae402781aa 0x31c0ec8c0f004e 0x244016801501aa))) (q (q (w 0xe001802317d2 0xc62f401594fe 0x20a402988948047 0x103c00f8582804f) (w 0x10242748512803f 0xee0b9804a805b 0x10601682fb0c66 0x1c1c00f40578d1e)) (q (w 0x1ae0118032803f 0x7a03dc0030c45 0x12a00fc6a5014e 0x1364031404b82ee) (w 0x1e345f6812b09aa 0x103c3dd8873001e 0x3e001809300b6 0x1f60df81c100f9)))) (q (q (q (w 0x22e0da81f70f75 0x246228815903b9 0x1e4427c818b11d1 0xc0a58145112a) (w 0x222424a89b0812b 0x51447385d3015e 0x24422880950006 0x45c0c240918142)) (q (w 0x25e07180958006 0x2661368093032d 0xbc01940a3911a 0x221c00e840f0146) (w 0x764358003111a 0x28e47988e9002a 0xc432802f0309 0x9b46568418814b))) (q (q (w 0xca053c51d0ba6 0x174c05380a5814a 0x19a444e89bb0d4a 0x174c04980a4814f) (w 0x28c00a80a7033a 0x24647988e90122 0x5e2051c0030355 0x121c03f83970bda)) (q (w 0x25c04a8c8b1406 0x25600180af030a 0x33a40b680e10379 0x26c0198285005e) (w 0x21ac01380870126 0x12013c85d0c02 0x353c15d827304ee 0x1a6435280a91606))))) (q (q (q (q (w 0x22b40a08665113a 0x160ac832d010a 0x204c04880270039 0x3140d0401d8142) (w 0x2a41888b011606 0x199444e86990d4a 0x23ca013c159065a 0x18044098061003a)) (q (w 0x784313401d8122 0x7422888f7065a 0xf4c361401d8122 0x18404b862680c3) (w 0x3fc07180d3022e 0x7405088e9028a 0x7d410f805680c3 0x1bac1878b030576))) (q (q (w 0x199444e86990d4a 0xcb40cd81310282 0x15202bc7c310f6 0xe5c0bc802f078a) (w 0x280c2438c8b00fe 0x15c07a80e31756 0x21ac00180af05b2 0x254017810080ab)) (q (w 0x174c4328003030a 0x114403088e900aa 0x23cc00e80910142 0x156031819c803b) (w 0x15e17580b10165 0x8200ec01d0049 0x4f2010c947057a 0x1d144368867065a)))) (q (q (q (w 0x1d2030c807008a 0x2032031c149011e 0x176442b40858bb2 0x158429c8000811f) (w 0x62ba8c2f0b26 0x1c243db826d003d 0x1ac3e9889d0bb2 0x5400e80850bce)) (q (w 0x9b40cb408f811e 0x1ac04c880e8123 0x223a01cc80d0072 0x65c00f409580c6) (w 0xaf404a840f04da 0x19a444e80531272 0xcc2f387d30126 0x106a029c0350046))) (q (q (w 0x2045ec403f807e 0x8c0a480330912 0x23426c803f017e 0x7401c80530062) (w 0x1aa01cc08f002a 0x215c18688590132 0x201cc0150072 0x2c0c04482650236)) (q (w 0x664067886d065a 0x22742ef86a50062 0xad462f803305de 0x1144328807003a) (w 0x15a01fc0030072 0x23ac019808702fa 0x1407a802705de 0xd4031886d00c2))))))) (q (q (q (q (q (q (w 0x219c2ec85df0062 0x201c16c801d007e 0xe4428886110ca 0x1401c8bde800b) (w 0x1e2c4d88054800b 0x1e2a013c86f0f6e 0x2222013c02709da 0x1ad201cc86f0096)) (q (w 0x4a406c802f0606 0xf2a01fc5d9000a 0x1b1c61d815507b6 0x5c37b819d17d6) (w 0x7c010889d0d92 0xfc019809304da 0x1764384886f0f6e 0x214259801d0bce))) (q (q (w 0x7e0ad8005002a 0x104439d80730001 0x28c02d880f080e 0x40c00180af01d6) (w 0x3c2000c093101a 0x45c08f820d072e 0x38c50783c501ea 0xfe00180af09ae)) (q (w 0xe5c0bc83c51a91 0xac090848709ee 0x5400781630092 0x5140ce86690d9a) (w 0x5b40cc80a3007e 0xc0008093015e 0xae3378d3a801f 0x1162ef84f30aea)))) (q (q (q (w 0x7d418780430071 0x244c34c86eb03fe 0x199444e8d970262 0x514391819d08e2) (w 0x11426784d1078a 0x10243db886f01d6 0x24c4c884110e92 0x116001832d0bbe)) (q (w 0x14e403880110b25 0xf2008c4d900fe 0x164038802b0a86 0x15d400884d3079a) (w 0x1d2420381450006 0x177c04989910822 0x7fc13480428023 0xc441b983710072))) (q (q (w 0x1a6435286eb061e 0x440ce8665113a 0xcb401380450182 0x10245ec80290836) (w 0x264443787b7081e 0xc400080930bbe 0x740118033001e 0x49a000c005003e)) (q (w 0xc05780bf00ee 0x4600082b4801f 0x4ac28380791775 0x1ebc0c9816f035e) (w 0xc057802f0af2 0x7e007819902da 0x24c01f85cb1a9d 0x21b4196801f0066))))) (q (q (q (q (w 0x219c403816d001e 0x4443280150206 0x6002801d0002 0x400280d901ad) (w 0x7e00c8be88023 0x2a0a013c0030e5d 0x18c5ea40298196 0x31dc0498035035a)) (q (w 0x2fa400c88f30fda 0x4c00d87ef009e 0xc53f80230066 0x1e29c80068047) (w 0x8e01180130825 0xae001843b0171 0x339a017c0031585 0xc09b40338006))) (q (q (w 0xf600181848073 0x17201fc00300a1 0xc09040438006 0xe00180b4808b) (w 0x452024c245112d 0x3c01a404b848a 0x1c2c9400f80c6 0x15fa003c11b024a)) (q (w 0x12a4015404f84da 0x8c00887e68057 0x7c00240118036 0x1600d80230fce) (w 0x8c00080230105 0x2bc05140118022 0x3c41581ad1036 0x24c00e89910062)))) (q (q (q (w 0x1ffc412881d006e 0x4008806b0046 0x540118011000a 0x16016803a8003) (w 0x2008c03d0f5d 0x864000401b841e 0x7e0b48000803b 0x2011c3430001)) (q (w 0xc84000402d863a 0xde19180008063 0x201dc0c70001 0x12c000402f805e) (w 0x12e04e8000807b 0x2028cb070001 0x2b2c00040539402 0x15e61f800080ab))) (q (q (w 0x2019c0330001 0x574000405994b6 0x1764a1800080b7 0x2030c1750001) (w 0x7ec0004063823a 0x1ce0b0800080e3 0x203bc1950001 0x5ec00040799856)) (q (w 0x206099800080ff 0x2041cb310001 0x1340004085817a 0xe0018000809b) (w 0x2006c00d0001 0x324000406780ce 0x4600886c28003 0x1e7a041c1a90105)))))) (q (q (q (q (q (w 0x51a043c1b70116 0x2eea044c3d3003a 0x740448031047e 0x1ad200fc02f003e) (w 0x114000802f8bb2 0x364025807514a6 0x14cc0a3400180ba 0x13400d80510ace)) (q (w 0x64200dc05d005e 0x3d4038802d064a 0x6c004801d007e 0x1ac02e80130002) (w 0x182000c0ad0e12 0x10c2fc8075079a 0x21402681170072 0x2602e801f005e))) (q (q (w 0x45c01c80430bf5 0x351c15a401b810a 0x1c400e803700e6 0x6c01f802f01ea) (w 0x2b4000805d0012 0x56c050870900d6 0x10439a83708003 0x26002826704d2)) (q (w 0x200dc6a50dd6 0x13c4394001802a 0x2fa200ec5190a36 0x16a00fc001001e) (w 0xc007804d0232 0x7e00f800100fe 0x24c0c0402d91e6 0x1ac136805b00ce)))) (q (q (q (w 0x54012851d0002 0x1200fc01f005a 0x2f7c2368017802e 0x246c352826d17aa) (w 0x21c00e88db0d56 0x1a9435488bd1376 0x1ac00f8bdb11b6 0x65a00ec001001a)) (q (w 0x1945ef87f518ee 0x4006826d0126 0x7600e8bdb00d6 0x1fbc3ac80090ff9) (w 0x21bc00d40098fe2 0x17845ea8bdf08da 0x1a9437582bd0012 0x2b7c334889d1272))) (q (q (w 0x1ce2004c0931166 0x1ac132826b000e 0x1bdc00b40078aea 0x1c1ba80210d4a) (w 0x66407d87970fe2 0x23cc5ea8bdf08da 0x1ac00080930012 0x48c39a89128013)) (q (w 0x137c37b8511000a 0x6400381050042 0xbd417f87970fe2 0x24c5ea8bdf08da) (w 0x6644b3800100d6 0x400e800912ce 0x165f4801f17b6 0x1e03580010079))))) (q (q (q (q (w 0x24c0514005800a 0x23ca004c06b10ca 0x404f8013001e 0x1784004400f800a) (w 0x40578015001a 0x2f7c26f89aa8013 0x4c0358bd5020a 0x1400a800d001e)) (q (w 0x4c23680090002 0x69c5104009800a 0x994137802306fa 0x31dc2a381970ef2) (w 0x1fd400c87ef0fda 0x1ac00980090126 0x40028015001a 0x16002801317d2))) (q (q (w 0x3d402f84d91a8d 0x3e1e18a908013 0x1dc001810f01dd 0x4002803b05d6) (w 0xac019807c802f 0x4002818f015e 0x11a00bc01717d2 0x1403581870012)) (q (w 0x2600080af0066 0x4200cc01711e5 0x6403b80030102 0x9a001c001002e) (w 0x34004806909ea 0x260028001015e 0x34035806d1451 0x31dc04840118002)))) (q (q (q (w 0x443f380930fea 0x1ac000800d17be 0x1c42003c015000e 0x51413285810ae2) (w 0x155c2a0805500ae 0x34004803500a6 0x403d80150442 0x20c0358093013e)) (q (w 0x18a004c005000e 0x6a402c807900de 0x460018005000e 0x1bac2c185130091) (w 0x67c334889d1376 0x14b4007813f01ea 0x34486810701e6 0x88403584a90016))) (q (w 0x1c002802900b2 0x1644df8be90002 0x240038013000a 0x23cc03580930006) (w 0x5400880070026 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h84 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4051,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1037,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3177⟩,⟨⟨Z289,Z4152,Z289,Z289⟩,Z1216,(R Z2219 u123 123),Z3521⟩,⟨(R u15 Z525 15),Z1412,(R Z2377 u112 112),Z3813⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2056,(R u127 Z3260 127)⟩,⟨Z353,Z1262,Z2252,Z3604⟩,⟨Z574,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2946,Z3988⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4115 u112 112),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3357⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2304,Z3651⟩,⟨(R Z616 u92 92),Z1528,(R u117 Z2730 117),Z3907⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z2998,Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4133 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1180 u95 95),(R u98 Z2160 98),Z3458⟩,⟨Z455,(R u59 Z1351 59),Z2333,Z3738⟩,⟨Z652,Z1548,(R u117 Z2782 117),Z3929⟩,⟨Z936,(R u34 Z1918 34),(R u63 (R u59 Z3036 59) 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,(R u39 Z2013 39),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u15 Z308 15),(R Z4157 u115 115),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1223,Z2223,Z3540⟩,⟨Z536,Z1455,(R u127 Z2420 127),Z3827⟩,⟨Z713,(R u98 Z1735 98),Z2898,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1093 18),Z2065,Z3319⟩,⟨Z386,Z1271,Z2259,Z3617⟩,⟨(R Z587 u16 16),Z1502,(R u59 Z2603 59),Z3875⟩,⟨Z820,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3397⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2313,Z3680⟩,⟨(R u15 Z620 15),Z1533,(R u117 Z2738 117),(R Z3912 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1867 39),Z3013,Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4138 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1187,(R u59 Z2178 59),Z3464⟩,⟨Z472,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2343,Z3756⟩,⟨Z664,Z1552,(R u117 Z2789 117),Z3933⟩,⟨(R (R Z966 u84 84) u115 115),(R u98 Z1932 98),(R u59 Z3074 59),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1059 117),(R u39 Z2020 39),Z3222⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4165,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R Z1230 u84 84),Z2230,Z3560⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3832⟩,⟨Z721,(R u98 Z1740 98),(R Z2909 u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4085 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2088,Z3327⟩,⟨Z400,Z1280,(R Z2275 u112 112),Z3632⟩,⟨Z592,Z1510,Z2653,Z3895⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1826 98),Z2965,Z4002⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4124 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R u34 Z2132 34),Z3424⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R Z2325 u125 125),Z3688⟩,⟨(R u15 Z630 15),Z1538,(R (R u117 Z2750 117) u125 125),Z3917⟩,⟨(R u82 Z912 82),(R u117 Z1888 117),(R u63 (R u59 Z3019 59) 63),Z4020⟩⟩,⟨⟨⟨Z261,(R Z4142 u115 115),Z261,Z261⟩,Z1196,(R u59 Z2190 59),Z3489⟩,⟨(R Z509 u66 66),Z1395,Z2361,Z3761⟩,⟨(R Z668 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2799,Z3938⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),(R u59 Z3081 59),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u117 Z1069 117),Z2028,(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1245,Z2240,Z3591⟩,⟨(R Z560 u79 79),Z1481,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1752 39),(R u59 Z2915 59),Z3984⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4097,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1114 82),Z2102,Z3339⟩,⟨Z404,Z1288,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨(R Z612 u92 92),Z1515,Z2690,Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2992,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4129,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1174,(R u98 Z2151 98),Z3445⟩,⟨(R u65 Z447 65),Z1341,Z2329,Z3726⟩,⟨(R u15 Z634 15),Z1542,Z2768,Z3923⟩,⟨Z922,(R u34 Z1906 34),(R u63 (R u59 Z3029 59) 63),Z4027⟩⟩,⟨⟨⟨Z276,Z4148,Z276,Z276⟩,Z1202,Z2203,Z3496⟩,⟨(R u15 Z517 15),Z1404,Z2365,Z3793⟩,⟨(R Z694 u16 16),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u127 (R u117 Z2847 117) 127),Z3944⟩,⟨(R u18 Z984 18),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4054,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1046 u53 53),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3197⟩,⟨⟨Z293,(R Z4154 u115 115),Z293,Z293⟩,Z1217,(R Z2220 u123 123),Z3524⟩,⟨(R u15 Z529 15),Z1413,(R Z2378 u112 112),Z3816⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4073 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1087 18),(R (R Z2058 u103 103) u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z377 u16 16),Z1264,Z2253,Z3613⟩,⟨Z575,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z814,Z1799,Z2947,Z3991⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4116,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1126,(R Z2114 u97 97),Z3375⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),Z2306,Z3652⟩,⟨(R Z617 u92 92),Z1529,(R u117 Z2732 117),Z3908⟩,⟨(R u18 Z886 18),(R u98 Z1841 98),Z3003,Z4013⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1181 u95 95),(R u98 Z2163 98),Z3460⟩,⟨Z459,(R u59 Z1357 59),Z2339,Z3739⟩,⟨Z653,Z1549,(R u117 Z2783 117),Z3930⟩,⟨Z941,(R u34 Z1922 34),(R u63 (R u59 Z3037 59) 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1053 117),(R u39 Z2016 39),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4162,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1224,Z2224,Z3542⟩,⟨Z541,(R Z1468 u31 31),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3829⟩,⟨Z718,(R u98 Z1736 98),Z2904,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2070,Z3321⟩,⟨Z388,Z1273,Z2265,Z3618⟩,⟨(R Z588 u16 16),Z1503,(R u59 Z2614 59),Z3878⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4121,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3399⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),Z2315,Z3682⟩,⟨(R u15 Z621 15),Z1534,(R u117 Z2739 117),Z3914⟩,⟨(R u82 Z902 82),(R Z1877 u53 53),Z3015,Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4139 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,Z2179,Z3465⟩,⟨Z486,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2344,Z3758⟩,⟨(R Z665 u79 79),Z1606,Z2793,(R Z3934 u115 115)⟩,⟨(R (R Z967 u84 84) u115 115),(R u98 Z1936 98),(R u59 Z3075 59),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u39 Z2021 39),Z3223⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4166,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R Z1231 u84 84),Z2233,Z3561⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3842⟩,⟨Z722,(R u98 Z1742 98),(R Z2910 u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),Z2091,Z3328⟩,⟨Z401,Z1282,Z2276,Z3633⟩,⟨Z598,Z1512,Z2654,Z3896⟩,⟨Z830,(R u98 Z1827 98),Z2966,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1162,(R u34 Z2137 34),Z3427⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R Z2326 u125 125),Z3697⟩,⟨(R u15 Z631 15),Z1539,(R (R u117 Z2751 117) u125 125),Z3918⟩,⟨(R u82 Z914 82),(R u117 Z1898 117),(R u63 (R u59 Z3023 59) 63),Z4023⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4145,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1197,Z2197,Z3491⟩,⟨(R Z510 u66 66),Z1399,Z2362,Z3762⟩,⟨(R Z670 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2805,Z3939⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z3091,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1070,Z2029,(R (R Z3227 u125 125) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1247,Z2241,Z3595⟩,⟨(R Z564 u79 79),Z1490,(R u34 (R u18 Z2560 18) 34),Z3855⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1763 39),(R u59 Z2916 59),Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4099,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1115 82),Z2103,Z3341⟩,⟨Z405,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z613,Z1516,(R (R Z2696 u84 84) u115 115),Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2994,Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3451⟩,⟨(R u65 Z449 65),(R u59 Z1345 59),Z2330,Z3729⟩,⟨Z643,Z1545,(R Z2776 u53 53),Z3924⟩,⟨Z924,(R u34 Z1910 34),(R u63 (R u59 Z3030 59) 63),(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z282,Z4149,Z282,Z282⟩,Z1210,Z2209,Z3498⟩,⟨(R u15 Z518 15),Z1406,Z2374,Z3794⟩,⟨(R Z695 u16 16),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2859,Z3945⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1048 u53 53),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z296 u66 66),(R Z4155 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1218,(R Z2221 u123 123),Z3536⟩,⟨(R u15 Z530 15),Z1418,(R Z2379 u112 112),Z3823⟩,⟨Z707,(R u34 (R u1 Z1668 1) 34),Z2886,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1088 18),(R (R Z2059 u103 103) u112 112),Z3317⟩,⟨(R Z378 u16 16),Z1265,Z2257,Z3614⟩,⟨Z579,Z1500,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z815,(R u34 Z1801 34),Z2948,Z3995⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4117,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1129,(R Z2115 u97 97),Z3378⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2307,Z3661⟩,⟨Z618,Z1530,(R u117 Z2733 117),(R Z3909 u112 112)⟩,⟨(R u18 Z887 18),Z1852,Z3004,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4135 u112 112) u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2170,Z3462⟩,⟨Z462,(R u59 Z1361 59),Z2341,Z3741⟩,⟨Z654,Z1550,(R u117 Z2787 117),(R Z3931 u112 112)⟩,⟨Z960,(R u34 Z1923 34),(R u59 Z3042 59),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u39 Z2017 39),Z3220⟩,⟨⟨(R u39 Z310 39),Z4163,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1228,Z2228,Z3543⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2446,Z3830⟩,⟨Z719,(R u98 Z1737 98),(R Z2906 u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),Z2076,Z3323⟩,⟨Z396,Z1274,Z2269,Z3619⟩,⟨(R Z590 u16 16),Z1504,Z2647,Z3879⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1814 34),(R (R Z2961 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4122,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3405⟩,⟨Z429,(R u82 Z1322 82),Z2317,Z3684⟩,⟨(R u15 Z622 15),Z1535,(R (R u117 Z2747 117) u125 125),Z3915⟩,⟨(R u82 Z903 82),(R u117 Z1886 117),Z3016,Z4018⟩⟩,⟨⟨⟨Z244,(R Z4140 u112 112),Z244,Z244⟩,Z1191,(R u59 Z2180 59),Z3467⟩,⟨Z497,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2345,Z3759⟩,⟨(R Z666 u79 79),Z1617,Z2794,Z3936⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u59 Z3079 59),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4064,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1064 117),Z2025,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z329,Z4167,Z329,Z329⟩,Z1235,Z2235,Z3582⟩,⟨Z554,Z1478,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4091 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2093,Z3335⟩,⟨Z402,Z1285,Z2285,Z3635⟩,⟨Z604,Z1513,Z2664,Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2989,Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4126,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R u98 Z2145 98),Z3434⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),(R Z2327 u125 125),Z3706⟩,⟨(R u15 Z632 15),Z1540,(R (R u117 Z2752 117) u125 125),Z3920⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R Z1900 u97 97) u103 103),(R u63 (R u59 Z3024 59) 63),Z4024⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4146,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1199,Z2200,Z3493⟩,⟨Z512,Z1400,Z2363,Z3763⟩,⟨Z671,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 (R u117 Z2834 117) 127),Z3941⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R Z3097 u64 64),(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4070 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z2031,(R Z3228 u125 125)⟩,⟨(R (R Z351 u79 79) u103 103),Z1248,Z2242,Z3596⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1770,Z2922,Z3986⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,(R u82 Z1119 82),Z2106,Z3351⟩,⟨Z406,(R u18 Z1296 18),(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨(R Z614 u92 92),Z1525,(R (R Z2697 u84 84) u115 115),Z3903⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z2995,Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1177 u95 95),(R u98 Z2157 98),Z3452⟩,⟨(R u65 Z450 65),Z1349,Z2331,Z3733⟩,⟨Z650,Z1546,(R Z2778 u53 53),Z3925⟩,⟨Z934,(R u34 Z1916 34),(R u63 (R u59 Z3031 59) 63),Z4030⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,Z1211,Z2214,Z3500⟩,⟨(R u15 Z519 15),Z1407,Z2375,Z3800⟩,⟨Z698,(R (R Z1656 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨Z1023,Z1955,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4056 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1051,Z2011,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z300,(R Z4156 u115 115),Z300,Z300⟩,Z1222,(R Z2222 u123 123),Z3538⟩,⟨(R u15 Z531 15),Z1447,(R Z2381 u112 112),Z3826⟩,⟨Z710,(R u34 (R Z1729 u2 2) 34),Z2897,Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2064,Z3318⟩,⟨Z384,Z1268,Z2258,Z3615⟩,⟨Z585,Z1501,(R u59 Z2602 59),Z3874⟩,⟨Z817,(R u34 Z1803 34),Z2958,Z3996⟩⟩,⟨⟨⟨Z194,(R Z4118 u115 115),Z194,Z194⟩,(R Z1150 u31 31),Z2117,Z3395⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2311,Z3670⟩,⟨(R u15 Z619 15),Z1532,(R u117 Z2736 117),Z3911⟩,⟨(R u18 Z890 18),(R u39 Z1854 39),Z3007,Z4015⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4137 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1184,(R u59 Z2173 59),Z3463⟩,⟨Z471,Z1381,Z2342,Z3745⟩,⟨Z663,Z1551,(R u117 Z2788 117),Z3932⟩,⟨(R (R Z965 u84 84) u115 115),(R u34 Z1924 34),Z3071,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1058 117),(R u39 Z2019 39),Z3221⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4164,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R Z1229 u84 84),Z2229,Z3553⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3831⟩,⟨Z720,(R u98 Z1739 98),(R Z2907 u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2083,Z3325⟩,⟨Z397,Z1277,(R Z2271 u112 112),Z3620⟩,⟨(R Z591 u16 16),Z1509,Z2652,Z3881⟩,⟨(R (R Z827 u79 79) u112 112),Z1824,(R (R Z2964 u123 123) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3422⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R Z2323 u125 125),Z3686⟩,⟨Z628,Z1536,(R (R u117 Z2748 117) u125 125),Z3916⟩,⟨(R u82 Z910 82),Z1887,Z3017,Z4019⟩⟩,⟨⟨⟨Z249,(R Z4141 u115 115),Z249,Z249⟩,Z1192,(R u59 Z2186 59),Z3488⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),Z2354,Z3760⟩,⟨(R Z667 u79 79),(R (R Z1628 u31 31) u64 64),Z2795,Z3937⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R u59 Z3080 59),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4065,Z88,Z88⟩,(R u117 Z1065 117),Z2026,(R (R Z3225 u125 125) u128 128)⟩,⟨Z332,Z1236,Z2236,Z3589⟩,⟨Z558,Z1479,(R (R Z2538 u97 97) u115 115),Z3849⟩,⟨(R u15 Z735 15),Z1746,Z2912,Z3983⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,(R u82 Z1113 82),Z2096,Z3337⟩,⟨Z403,Z1286,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z606,Z1514,Z2671,Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2990,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4127 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1168,(R u98 Z2148 98),Z3439⟩,⟨(R u65 Z446 65),(R Z1337 u92 92),(R Z2328 u125 125),Z3725⟩,⟨(R u15 Z633 15),Z1541,Z2753,Z3921⟩,⟨Z917,Z1905,(R u63 (R u59 Z3025 59) 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z275,Z4147,Z275,Z275⟩,Z1200,Z2201,Z3495⟩,⟨(R u15 Z513 15),Z1401,Z2364,Z3764⟩,⟨Z681,Z1646,(R u127 Z2841 127),Z3942⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),Z3111,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2053,(R Z3229 u128 128)⟩,⟨(R (R Z352 u79 79) u103 103),Z1259,Z2247,Z3602⟩,⟨Z569,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1781,(R u59 Z2928 59),Z3987⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,(R u82 Z1120 82),Z2109,Z3353⟩,⟨(R u1 Z408 1),(R u18 Z1297 18),Z2303,Z3644⟩,⟨(R Z615 u92 92),Z1527,(R u117 Z2727 117),Z3904⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2997,Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1179 u95 95),(R u98 Z2158 98),Z3456⟩,⟨(R u65 Z452 65),(R u59 Z1350 59),Z2332,Z3735⟩,⟨Z651,Z1547,(R u117 Z2781 117),Z3926⟩,⟨Z935,(R u34 Z1917 34),(R u63 (R u59 Z3035 59) 63),Z4031⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1212,(R Z2217 u123 123),Z3517⟩,⟨(R u15 Z524 15),Z1411,(R Z2376 u112 112),Z3810⟩,⟨Z700,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨Z1025,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
