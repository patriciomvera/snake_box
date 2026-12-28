import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 12550774955) (lf 15906513101) (lf 133605831098546)) (node (lf 774704907479523466) (lf 132503030800529) (lf 122610110881943) (lf 1056889)) (node (lf 118207768879251) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 14832345237) (lf 864793395117523100) (lf 16040878283) (lf 3309941))) (node (node (node (lf 11208302727) (lf 1572928) (lf 11208302727) (lf 11208302727)) (lf 1450157) (lf 131955422757008) (lf 1117027414004367540)) (node (lf 44533509398541) (lf 11289920815357093109778) (lf 8120901717) (lf 3514795)) (node (lf 101715631349909) (lf 136902151184567) (lf 193520221225040) (lf 3293509)) (node (lf 1482921) (lf 1745101) (lf 16980484301) (lf 3441023))) (node (node (node (lf 110512261111943) (lf 126458199326806) (lf 110512261111943) (lf 110512261111943)) (lf 792729753094504590) (lf 120410953375891) (lf 136905573990584)) (node (lf 3422740499) (lf 7852171315) (lf 67626206978131) (lf 3408159)) (node (lf 50031738724379) (lf 9150449853405299277976) (lf 128108608413863) (lf 3490139)) (node (lf 100617059360903) (lf 5973352521) (lf 62129722695729) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 14295916693) (lf 14020102025499227619420)) (node (lf 86321931657363) (lf 1396146674501828630) (lf 999920078253867210) (lf 3359023)) (node (lf 981870491076804746) (lf 12953542837) (lf 136904835915977) (lf 3457383)) (node (lf 12416524455) (lf 120410282221707) (lf 67627817787443) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 11745452171) (lf 15906480269) (lf 68727597867093)) (node (lf 1140973575) (lf 8855234388183685070992) (lf 122609976533143) (lf 1056833)) (node (lf 118209782145171) (lf 66524279136281) (lf 121510733389981) (lf 3350935)) (node (lf 19193348110) (lf 1581121) (lf 130857723248842) (lf 3424633))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 1941677) (lf 63228026200147) (lf 66528306077785)) (node (lf 97316510998665) (lf 133603213615283) (lf 8120901657) (lf 3244301)) (node (lf 119309428072601) (lf 106115288703129) (lf 1859683) (lf 3162443)) (node (lf 56628003282983) (lf 1468220762355195910) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 900803498022609030) (lf 138552827412566) (lf 900803498022609030) (lf 900803498022609030)) (lf 1071952929991475342) (lf 1089988771796639890) (lf 8389615731)) (node (lf 5570453523) (lf 12148170901) (lf 12765696388745191374922) (lf 3522847)) (node (lf 6107127819) (lf 67623924949019) (lf 1071984270166769830) (lf 3408225)) (node (lf 819750800968704134) (lf 15638012103) (lf 13577380161132188991536) (lf 102264782405656))) (node (node (lf 11476885643) (lf 132503030849709) (lf 16443482325) (lf 16980549853)) (node (lf 1237015) (lf 101717107957911) (lf 999919527894007962) (lf 3522863)) (node (lf 1279038238836817932) (lf 12550840477) (lf 132506789159081) (lf 3342697)) (node (lf 11879653513) (lf 1679437) (lf 67627683307571) (lf 126454307012636)))) (node (node (node (node (lf 4764803079) (lf 1523770) (lf 4764803079) (lf 4764803079)) (lf 3288703019) (lf 5436448785) (lf 139104933028083)) (node (lf 9961448974183116652550) (lf 1466419) (lf 999917878962077846) (lf 3227907)) (node (lf 963870385950048390) (lf 66524816023577) (lf 1135028616763703500) (lf 3473729)) (node (lf 106113677893785) (lf 1441222253865271344) (lf 130857051963562) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 63228026183699) (lf 13872528070710125068344)) (node (lf 7674566190327676371080) (lf 133602945163411) (lf 119311441666201) (lf 3424537)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 16242229475) (lf 3293523)) (node (lf 56628540137479) (lf 127008023044231) (lf 1974511) (lf 102264245534736))) (node (node (node (lf 2885787659) (lf 136354072559706) (lf 2885787659) (lf 2885787659)) (lf 35737416622121) (lf 7852433491) (lf 8255332411)) (node (lf 12013723795) (lf 16443187381) (lf 122610379350219) (lf 3260709)) (node (lf 102814874558611) (lf 1414197357163462682) (lf 66527500755017) (lf 3514795)) (node (lf 1035927981531652230) (lf 14027399305) (lf 132507057856689) (lf 119856968712216))) (node (node (lf 1155085) (lf 106114751783057) (lf 1761367) (lf 25636634746)) (node (lf 5838675991) (lf 101167352135846) (lf 8389369947) (lf 3326259)) (node (lf 121506840682651) (lf 16980074653) (lf 1080992019110232232) (lf 3375473)) (node (lf 15637749897) (lf 7315529805) (lf 13651140116928103333938) (lf 138548935098396)))) (node (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 132505178579089) (lf 139104664576181)) (node (lf 95667176464522) (lf 32439284424723) (lf 5973401673) (lf 3326211)) (node (lf 119307280507029) (lf 101717107974297) (lf 1135028616360984732) (lf 3178821)) (node (lf 105563922071704) (lf 106115221553312) (lf 1639371844329504812) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1982578) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417102) (lf 120410953392339) (lf 136905641107641)) (node (lf 7674638256168252833928) (lf 1089973376486105234) (lf 1117012018962530504) (lf 3391773)) (node (lf 1946378259) (lf 9150449853405433594024) (lf 1612345848116068390) (lf 3490135)) (node (lf 127005338443943) (lf 1646665) (lf 1958063) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 7852433429) (lf 68727732084829)) (node (lf 14161436819) (lf 1499191) (lf 122610245066955) (lf 3424553)) (node (lf 120409073885339) (lf 12550824091) (lf 13282160193960348811304) (lf 3309923)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 136349643374616))) (node (node (lf 112709673787531) (lf 132504104607917) (lf 1540278906820018198) (lf 8658067569)) (node (lf 3691175943) (lf 100617260679318) (lf 6241820701) (lf 3506487)) (node (lf 121506840682645) (lf 16980123821) (lf 16040960203) (lf 3506545)) (node (lf 1342104577746755594) (lf 14832738507) (lf 133605898215603) (lf 131953073193006))))) (node (node (node (node (node (lf 141838208024582) (lf 119858981978166) (lf 141838208024582) (lf 141838208024582)) (lf 11611234443) (lf 14027432077) (lf 2007157)) (node (lf 918828892453707914) (lf 132504104607889) (lf 119311441649815) (lf 8658034753)) (node (lf 100615582834823) (lf 35737953558553) (lf 139103053766869) (lf 3391803)) (node (lf 8117288054694580748428) (lf 1135012671697354924) (lf 16040878251) (lf 3342709))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 131955422724240) (lf 1135041812513849524)) (node (lf 10035389090457605750792) (lf 102816619602099) (lf 5973385241) (lf 3547567)) (node (lf 119307817394325) (lf 101717107875993) (lf 193522637176920) (lf 3342661)) (node (lf 1482925) (lf 14228750536) (lf 16980484269) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 1071953480082866342) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 5570224147) (lf 7852204085) (lf 51133398278171) (lf 3440927)) (node (lf 3959644179) (lf 1531963) (lf 131407143526567) (lf 3244381)) (node (lf 127005875364007) (lf 5436416009) (lf 62129722499121) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 14832836821) (lf 14020102025499227553884)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 999920078253867162) (lf 3440943)) (node (lf 981886983818403986) (lf 12953542829) (lf 136904835915945) (lf 3506535)) (node (lf 11342766217) (lf 13758980235) (lf 64329148555347) (lf 1277980)))) (node (node (node (node (lf 9799024774) (lf 136351656640566) (lf 9799024774) (lf 9799024774)) (lf 12550758539) (lf 8707854109071898132620) (lf 68727597867061)) (node (lf 3154255887) (lf 8855301943827497320592) (lf 999917878962176198) (lf 3162371)) (node (lf 118209782145159) (lf 35737953542169) (lf 139103053766813) (lf 3375425)) (node (lf 19193315342) (lf 1441222253865271344) (lf 130857723248810) (lf 3449251))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 63228026216531) (lf 66528305946681)) (node (lf 114910844559501) (lf 133602810945683) (lf 136903762043093) (lf 3244303)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 23757373539) (lf 3342667)) (node (lf 30239724199943) (lf 1468229558448218118) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 1089990970819895442) (lf 8389615707)) (node (lf 10134659219) (lf 16443154611) (lf 12765696388745191374874) (lf 3178789)) (node (lf 6107389979) (lf 67623924883483) (lf 1071983720075411622) (lf 3440993)) (node (lf 1035927981531660455) (lf 13490512009) (lf 13577380161132188794928) (lf 105563317338136))) (node (node (lf 13624369291) (lf 106114751783081) (lf 14832803989) (lf 16980484317)) (node (lf 1677910035) (lf 101717107859607) (lf 1810525) (lf 3162419)) (node (lf 1279072873654468628) (lf 16980074677) (lf 136904835670185) (lf 3244397)) (node (lf 15637815465) (lf 5436448843) (lf 13651140117479000129618) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 7583965257) (lf 136905641320661)) (node (lf 96216999387275) (lf 32439284441139) (lf 999917328870719638) (lf 3260675)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 995415378645057692) (lf 3506497)) (node (lf 106113677893777) (lf 12953526449) (lf 1941613) (lf 3244411))) (node (node (node (lf 1122313) (lf 1785946) (lf 1122313) (lf 1122313)) (lf 26941189316623) (lf 12470404365078758055954) (lf 13872528070709319761976)) (node (lf 7674638247921714299016) (lf 133603213598867) (lf 136903762043033) (lf 3490073)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 1892455) (lf 3342675)) (node (lf 10847144912192706764806) (lf 117661167575174) (lf 16175194343) (lf 105562780467216))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 5973385237) (lf 8255135803)) (node (lf 14161207443) (lf 1482901) (lf 122610379350171) (lf 3309861)) (node (lf 120407060603027) (lf 1414197357163397146) (lf 66527500754985) (lf 3539297)) (node (lf 1384489) (lf 15638143177) (lf 132506789224625) (lf 126454038577176))) (node (node (lf 9887797121270329483274) (lf 132504104607919) (lf 1540279456911474758) (lf 1958111)) (node (lf 47832447000599) (lf 101167352135830) (lf 6241869853) (lf 3359031)) (node (lf 10537361557) (lf 12953493661) (lf 1117020816129196200) (lf 3441009)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 134706483716307) (lf 100067235512366)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 132505178546321) (lf 139104933028053)) (node (lf 95667176464518) (lf 63225878470707) (lf 8120901719) (lf 3350935)) (node (lf 88520954929289) (lf 136901614297269) (lf 14967070935) (lf 3195205)) (node (lf 105563922071696) (lf 178126521466952) (lf 16980517101) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 2031736) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899384334) (lf 133605092925651) (lf 136904835801273)) (node (lf 1543675923) (lf 1482805) (lf 977398781112287384) (lf 3490077)) (node (lf 1946378251) (lf 9150449853405433594008) (lf 1612345298024710182) (lf 3539287)) (node (lf 100616656707719) (lf 5436416071) (lf 16040911023) (lf 126453501706256))) (node (node (node (lf 5033517067) (lf 138553901154406) (lf 5033517067) (lf 5033517067)) (lf 35737416605713) (lf 14564368595) (lf 68727732019293)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 122610245066907) (lf 3162411)) (node (lf 120409073868947) (lf 12550758555) (lf 13282196226605859799080) (lf 3342691)) (node (lf 7046897705) (lf 1663051) (lf 1085498367650955440) (lf 138548666662936))) (node (node (lf 112710479093899) (lf 132503030833297) (lf 122610110882003) (lf 1056893)) (node (lf 5838659591) (lf 1515577) (lf 8389369933) (lf 3522871)) (node (lf 10805813389) (lf 16980123805) (lf 16040960171) (lf 3539313)) (node (lf 102816082665643) (lf 15906480331) (lf 134156727894226) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 15906611405) (lf 68727597867123)) (node (lf 1171471) (lf 7084346957107568115856) (lf 122609976631495) (lf 1056881)) (node (lf 118207768879239) (lf 66524816023607) (lf 121510733455517) (lf 3506491)) (node (lf 1812127759) (lf 1135009372759752860) (lf 16040681643) (lf 3252619))) (node (node (node (lf 10134610055) (lf 119859653066816) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1728595) (lf 1135043461982617780)) (node (lf 88520417992841) (lf 100617462112403) (lf 8120901705) (lf 3383707)) (node (lf 101715094446217) (lf 136901614297257) (lf 193522637176912) (lf 3211591)) (node (lf 12081004712) (lf 1630279) (lf 15906480301) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 133055269191766) (lf 110511187435657) (lf 110511187435657)) (lf 1071953480082866318) (lf 133605361344659) (lf 136904768684216)) (node (lf 3422773267) (lf 12416622771) (lf 67626206978075) (lf 3473695)) (node (lf 6107127827) (lf 32439015923739) (lf 1071984270166999238) (lf 3318163)) (node (lf 127005338427527) (lf 14027399367) (lf 62129454063665) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 16443449557) (lf 14020102025498824900700)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 999920078253801626) (lf 3457327)) (node (lf 981886983818403978) (lf 12953542813) (lf 136905372803273) (lf 3539303)) (node (lf 15637749927) (lf 14698504331) (lf 64329148555315) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 837765199746654346) (lf 1712209) (lf 13724918087124272185396)) (node (lf 3154239499) (lf 8855301943827497287824) (lf 999917878962176150) (lf 3187075)) (node (lf 819738705199775878) (lf 66524816023605) (lf 139103053717661) (lf 3408193)) (node (lf 157231907782670) (lf 175930450911288) (lf 130857723052202) (lf 3539321))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 50033618214931) (lf 13872528070710125199448)) (node (lf 97317584773257) (lf 102816619585683) (lf 119311441764505) (lf 3522833)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 23757471843) (lf 3162451)) (node (lf 56628540203047) (lf 127008023060679) (lf 139104127393965) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 5973385299) (lf 8389615675)) (node (lf 12013707411) (lf 1515701) (lf 12765696388745191309338) (lf 3195173)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 1908841) (lf 3473761)) (node (lf 1035923583082487942) (lf 14564335817) (lf 13577380161131920359472) (lf 1245208))) (node (node (lf 13624500363) (lf 97318524493969) (lf 16443416725) (lf 139104597410012)) (node (lf 1677910023) (lf 100617327796375) (lf 6241869909) (lf 3277107)) (node (lf 1279072873654468620) (lf 12550774941) (lf 1117024664621465800) (lf 3309933)) (node (lf 12416524425) (lf 7315497035) (lf 13651140117479000129586) (lf 133051376877596)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 5436416017) (lf 136905641320629)) (node (lf 96216999387271) (lf 63225610018867) (lf 1777753) (lf 3285391)) (node (lf 10330573028832560988180) (lf 94300641436780481642561560) (lf 1135028616763703452) (lf 3522881)) (node (lf 106113677861009) (lf 12953460897) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 9740205143287027277830) (lf 1884262) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 25841409253391) (lf 12470512451469814947858) (lf 136905641238745)) (node (lf 7674638256168252850316) (lf 837769598330101906) (lf 136903762026649) (lf 3522841)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 1612345848116297798) (lf 3359063)) (node (lf 100617059377319) (lf 126457260597382) (lf 16175194287) (lf 1179664))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 7852499029) (lf 13946297033705831219258)) (node (lf 12013756563) (lf 2007221) (lf 121510733439179) (lf 3326245)) (node (lf 102814874558603) (lf 11585104749883086422042) (lf 66528037642313) (lf 3162467)) (node (lf 3825541159) (lf 14564270217) (lf 1085498367919587536) (lf 131951596797976))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 1540279456911474710) (lf 1949918)) (node (lf 3691175955) (lf 828762948696850582) (lf 68725718605853) (lf 3424567)) (node (lf 10537361549) (lf 16980123829) (lf 1117024664621220008) (lf 3457393)) (node (lf 1400875) (lf 7315496973) (lf 134706483716275) (lf 105564793733166)))) (node (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (lf 1417387) (lf 131955422757064) (lf 139104933028021)) (node (lf 95667109314694) (lf 63225610002451) (lf 5973401625) (lf 3449251)) (node (lf 119307817394327) (lf 106115288719529) (lf 14967062742) (lf 3227973)) (node (lf 160532187676712) (lf 1679561) (lf 16175177933) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 2064508) (lf 92919001325703) (lf 92919001325703)) (lf 1360112928808026126) (lf 133605361361107) (lf 136905574121688)) (node (lf 1812111379) (lf 3825639475) (lf 1117012018828214424) (lf 3522845)) (node (lf 3959660571) (lf 9150418326558640242840) (lf 131407277777123) (lf 3359067)) (node (lf 127005875314855) (lf 5973286983) (lf 1974385) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 14832804051) (lf 114852675792889672658419804)) (node (lf 46731190542357) (lf 31339772698647) (lf 122610245001371) (lf 3244331)) (node (lf 120409073868939) (lf 102816351084699) (lf 136905372803303) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 181424519471114) (lf 1990771) (lf 100066027552796))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 119311441748119) (lf 8658067521)) (node (lf 5838921751) (lf 35737953558581) (lf 6241755165) (lf 3178809)) (node (lf 14832378013) (lf 16980025501) (lf 15906660555) (lf 3391859)) (node (lf 11745468587) (lf 13758980237) (lf 134156727894194) (lf 105565330604086))))) (node (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 12550791339) (lf 14832738445) (lf 66528306159669)) (node (lf 1140973579) (lf 8855301943827497320616) (lf 122609976631447) (lf 8657969217)) (node (lf 118209782161559) (lf 66524279136297) (lf 139103053766861) (lf 3522875)) (node (lf 19193348118) (lf 1135012671294636188) (lf 15235375275) (lf 3375481))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 1417357) (lf 50033618231379) (lf 2039929)) (node (lf 114909770817679) (lf 133602945179827) (lf 5973286937) (lf 3211529)) (node (lf 119307817394313) (lf 136901614297241) (lf 193522637144144) (lf 3342663)) (node (lf 1368103) (lf 56630687899719) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 136353804124246) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082833550) (lf 981902380739747986) (lf 1121530463204868280)) (node (lf 5570256915) (lf 1482931) (lf 67626072694811) (lf 3490079)) (node (lf 3959644171) (lf 67623924949035) (lf 1071984270166999206) (lf 3375457)) (node (lf 127005875298439) (lf 14564270279) (lf 13577380161132188991568) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 14564368533) (lf 16980549869)) (node (lf 954862087519248530) (lf 101717107957927) (lf 990912328639266970) (lf 3506479)) (node (lf 1286173) (lf 16980123835) (lf 136905372803241) (lf 3309929)) (node (lf 12416589993) (lf 119860459298954) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 1006706695) (lf 105565599039546) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 7583965261) (lf 13724936101522781667380)) (node (lf 3154239495) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3195139)) (node (lf 963853893275631750) (lf 66524816023593) (lf 139103053652125) (lf 3440961)) (node (lf 88521223381137) (lf 175930450911280) (lf 129757540335786) (lf 3187075))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 63227757748243) (lf 13872528070710125199416)) (node (lf 6493974569610265067656) (lf 133603213631667) (lf 136903762043081) (lf 3178773)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 16309346531) (lf 3277139)) (node (lf 56628003266567) (lf 118210990497927) (lf 1135039063399170220) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 133055537627226) (lf 1006739467) (lf 1006739467)) (lf 62125695688749) (lf 6241820755) (lf 8255332443)) (node (lf 10403111059) (lf 12416622741) (lf 122610379350227) (lf 3227941)) (node (lf 85232590957988797898440714) (lf 1414197357163462698) (lf 66528037642343) (lf 3490145)) (node (lf 1035927981128999046) (lf 15638077641) (lf 132507057856721) (lf 117657945423896))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 9003002018649834406036) (lf 1056891)) (node (lf 3691192343) (lf 828762948696850582) (lf 6241869901) (lf 3309875)) (node (lf 10805813403) (lf 16980074669) (lf 1117024664621465768) (lf 3285391)) (node (lf 15637881001) (lf 6241787981) (lf 13651140117478999998514) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 7583965201) (lf 139104664576213)) (node (lf 79174434898054) (lf 63225878454323) (lf 5973401685) (lf 3293443)) (node (lf 10330573028832560988168) (lf 106115288719541) (lf 1135028616763637916) (lf 3547567)) (node (lf 88521156264080) (lf 106115288670369) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1966192) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 12470512453668838203410) (lf 136905641238713)) (node (lf 7674638256168252850312) (lf 1089971177462849682) (lf 136903761928345) (lf 3244315)) (node (lf 1269787) (lf 7084382990303170461848) (lf 1612345848116297766) (lf 3424599)) (node (lf 96218610196615) (lf 126458200121478) (lf 1958119) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 6241820693) (lf 2072701)) (node (lf 14161240211) (lf 16443154581) (lf 121510733439131) (lf 3211559)) (node (lf 120407060603019) (lf 12550824107) (lf 66528037642281) (lf 3228003)) (node (lf 7046766631) (lf 15638012041) (lf 1085498367919587504) (lf 133051108442136))) (node (node (lf 95117487743115) (lf 106114751766673) (lf 1540279456911376406) (lf 8658067577)) (node (lf 5838659603) (lf 101167352037526) (lf 8389369941) (lf 3473719)) (node (lf 14832345243) (lf 12953428125) (lf 16040960227) (lf 3482023)) (node (lf 32438747504683) (lf 14027432139) (lf 134706483585203) (lf 1425454)))) (node (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 114912656949392) (lf 136905641074869)) (node (lf 1187857) (lf 11289920813158069854226) (lf 66526426882073) (lf 3482023)) (node (lf 119307280507017) (lf 106115288719513) (lf 1585337443753328720) (lf 3260741)) (node (lf 1417385) (lf 1745097) (lf 16175177901) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 119861129461846) (lf 110511187370119) (lf 110511187370119)) (lf 97318524510375) (lf 133605361377491) (lf 136905574121656)) (node (lf 3422724115) (lf 3557187605) (lf 1794139) (lf 3359007)) (node (lf 6107144219) (lf 9150449853405433495704) (lf 128108608643239) (lf 3391835)) (node (lf 127004935774343) (lf 7047028807) (lf 62129722695761) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 16443416787) (lf 14020102025499227619436)) (node (lf 10182981059645284720658) (lf 1396146674501828646) (lf 120410684874907) (lf 3309867)) (node (lf 837755303000948874) (lf 102816283967642) (lf 132506789404841) (lf 3424615)) (node (lf 11879653543) (lf 14698520779) (lf 67627817787475) (lf 102265050841116))) (node (node (lf 112710479126669) (lf 132504104607913) (lf 122610110881991) (lf 8658034801)) (node (lf 100615582834835) (lf 66524279136309) (lf 8389369885) (lf 3211577)) (node (lf 10537312397) (lf 16979959965) (lf 15906660523) (lf 3424627)) (node (lf 102815948431499) (lf 14832771277) (lf 134156727763122) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd612c82630fe9 0x1fd43d682570f65 0x1fd61e683a28f5b 0x1d72434c08b0471) (w 0x21ae385875d8f3a 0x1c2c35fc79d0d7d 0x1b8a437c18710db 0x21ce3af88718f16)) (q (w 0x153c43ac4a90fa5 0x21e63ce870a90ef 0x21ee42f84a90fa9 0x1c5243ec14b030d) (w 0x21fe1c887158d46 0x1c4a43ac87510b1 0x220636383910d42 0x1c3c441c78b0f11))) (q (q (w 0x1dca443c62f110b 0x12f23b9c7890f16 0x14bc2a24889879a 0x223625883a29117) (w 0x1d2a447c79d0dc1 0x149c3c4c7890f16 0x18b2449c6311123 0x52c40b48958a9e)) (q (w 0x1afc3a348979096 0x19c244dc18b1133 0x1e1a352c6a50f36 0x1e743a3489d8f3a) (w 0x22863ce879a913f 0x149c451c6710e8e 0x1c063ce8700914b 0xbca453c69f0ec1)))) (q (q (q (w 0x22843c348a983c2 0x1b82455c6711143 0x227437946e190f2 0x22b617d82f2913b) (w 0x1fd2457c1e50ae9 0x1a8c36448b187ee 0x22d610382489167 0xbda45bc1ad046d)) (q (w 0x162245cc1030382 0x95c1c848bb8be6 0x213427987ea917b 0x23063d28670917f) (w 0x1b2433886a30f4d 0x1b943bb86c48d93 0x231607482f29187 0x622463c1050921))) (q (q (w 0x18c27248c98296 0x2336159800a9197 0xa7c365878f0dd5 0xc1416f46eb833a) (w 0x23461688624919f 0x1242469c0210095 0xed246ac3c5079a 0x19c2c648d7878a)) (q (w 0x9a42cf88d9848a 0x3bc0c548db83fa 0x237e16282b491bb 0x1752470c7010e15) (w 0x12cc32248e38b36 0x239e30885fe91cb 0x23a61c7886d0315 0x23ae4178365103d))))) (q (q (q (q (w 0x203a476c3290349 0x23ae475837b06e2 0x1c4c477c7510e9d 0xe62479c52511e3) (w 0x1a7437a48f584fe 0x23de44c85248d3b 0x23e63cb87990e19 0x23ee0a981570015)) (q (w 0x1d1c39ec79d0e79 0x2054325881e91fb 0x2406350870491ff 0x1b04381c7990e05) (w 0x240648087409207 0x5460a881550015 0x1c8a482c73d0f29 0x241e36a839b0d36))) (q (q (w 0x23b23d0c7a10ce1 0x12b444648ed865e 0x24260e18242911b 0xe3a485c43f0915) (w 0x1a7c372490d91e2 0x2446388823b121f 0x58e0b2800902c5 0x18c20b2c79d0de5)) (q (w 0x5943854913910a 0xd4248bc2e3122b 0x1a8437c49198522 0x247636382e31237) (w 0x1b0c39bc78b0e6d 0x1cd2490c477123f 0x1a7436147358f3a 0x1b1c48d82e49247)))) (q (q (q (w 0x1b943bb87a2924b 0x1dde11d86e58ce2 0xbe2374c6a30dd1 0x141c1d149278386) (w 0x200424d880a9253 0x24b639a87469257 0x1b1a497c7990f2d 0x12cc32046a18d42)) (q (w 0x24ce0f281a49263 0x67437f87910d99 0x1bfe13281a48d9b 0x1bb249ac6490cc1) (w 0x1a5636882a10d2a 0x692368c7190735 0x1a6c36a4937865e 0x1844320469b833a))) (q (q (w 0x1bfe13586fe8dab 0x190432286151265 0x8ec44787469273 0x24f6220848c9277) (w 0x163249fc2070485 0x14bc2c54941840e 0x2516488838e9287 0x20b24a3c7990e7d)) (q (w 0x18f24a4c67d0cee 0x169c2ec494b8c22 0x1a24340882c929b 0x1bd643886f4929f) (w 0xb4c235818101cd 0x21c616382f08303 0x1bfa0c0c0cb0301 0x922438c1c310e2)))))) (q (q (q (q (q (w 0x21e43cd49518386 0x192443cc671071e 0x2556102824892a7 0x62a4abc54f0a71) (w 0x1b3418949599102 0x1b3616480e68627 0x256e11d88c30315 0x15ca46bc8d70bb5)) (q (w 0x25762ec85d7079e 0x1b1c3d2c7510f49 0x257e364818a8d8f 0x2586342868110bd) (w 0x258e07f82ad05e5 0x25961e683d30bb5 0x16324b3c69f0ee9 0x16ba4b4c21d0452))) (q (q (w 0x68419d496b8802 0x68c19e433b867e 0x9541c8433d833e 0x1dfe3c5877e867f) (w 0x25b602f8065015d 0xe320e5c1e10395 0x6b4425496f91f2 0xb341c249719006)) (q (w 0x25d63c3863292e7 0x8f24bbc70b0719 0x1e3c34546f58dea 0x67400186cb12f3) (w 0x1df63cc877c92f7 0xe3a4bec46701cd 0xbba4bfc2390dc2 0x1a2c00149818522)))) (q (q (q (w 0x2274319468b8d1a 0x117428c468d85c6 0xc0c18287d8913b 0x67c0d083849307) (w 0x1a8e3518706930b 0x14ea383c3090c61 0x1a7c37b4987835a 0x1a403585908def)) (q (w 0x19403385909313 0x263618283909317 0x1c424c7c59b0b15 0x180c336469f8d3e) (w 0x264e0fa82489323 0x81c1224995834e 0x1a7e34f8774932f 0x166c33647758722))) (q (q (w 0x24a628189289333 0x1104274499b89c2 0x1194310499d82b6 0x268648a82e0933f) (w 0x164c4c849a3871a 0x26960ad84e29323 0x9124d3c2d50cd9 0x9124d4c21d0442)) (q (w 0x1bdc3b049ab83be 0x1d8614d83508def 0x7ca4d6c45f0891 0x1a8c1a743d587aa) (w 0x26c60d682de935f 0x1cb24d9c24b0bb5 0x26d638c872d8f1e 0x20f2394c78f0e51))))) (q (q (q (q (w 0xf240f949b78c0a 0x9543de49b98796 0x8b412b89bb8ff2 0x26ee3d689ba937b) (w 0x13a24dfc3091059 0x1e2c3af49c1887e 0xac01784928ebf 0x271623183a29387)) (q (w 0x17542ec81eb0ae5 0xd060cf83408ae7 0x18c24e3c45d0745 0x67c14549c9893e) (w 0x15340f9428b851a 0x272e148835e851b 0x18f432081ef0ae1 0x273e0f081cc939b))) (q (q (w 0x274e17c89d185e6 0xe624eac24b0731 0x1e5433149d7859a 0xc4bc871893b3) (w 0x17fc41c47198736 0xa4c14c897a92f3 0x19a416a86248527 0x276e29485fc8533)) (q (w 0xd7a4eec2af05f1 0x241c0ce49df855e 0x27861108398920f 0xe1a4f1c4650cd9) (w 0xe8a4f2c66905aa 0x1a244174047808e 0xf1c1d949e78cf6 0x2436486852293d3)))) (q (q (q (w 0x145628a83a10a2d 0x1de228bc4170a4d 0x10fc24649eb8ea2 0x141c1ef84e493db) (w 0x231e44688c693df 0x268a4f8c4690bf5 0x127429149f38cde 0x12bc31e49f58cde)) (q (w 0x7bc32049f78ad6 0xf1c24649f98c7a 0x22c3d749fb8926 0x1a540ce47f38fe6) (w 0xffc20380b28d2b 0x250e2db894293fb 0x27fe0c3891f08e9 0x2806084810b0015))) (q (q (w 0x61c501c8990a45 0x13a41fc84e2940b 0x3541ac815e940f 0x282e07881869413) (w 0xbca506c2af0c01 0x1e643604a0f854a 0x19c445086309423 0x148a509c6051143)) (q (w 0x251c3cf4a159146 0x13c433884c9142f 0x14bc2fd4a198cf6 0x240e48183529437) (w 0x62a50ec2290cd9 0x28861708a1f9246 0xe32511c2290349 0x244c1c64a258cfa))))))) (q (q (q (q (q (q (w 0x9fc2eb49138d06 0x8c1e5804a944f 0x28a62ae85da8047 0x284439f4a2b8ce6) (w 0x10b421387188e7f 0x10b62a685da884f 0x61a508c8990a4d 0x22443194a2d827a)) (q (w 0x2482448c54f0952 0x28be50580f1093a 0x2e405a801d0095 0x192c27884cc9463) (w 0x26ae4d582489467 0x23f626588fd0a45 0x1b1e33886c70311 0xf7434c87090e55))) (q (q (w 0x16842c4472b8006 0x1d3e4f5874e946b 0x1ce24f5c2af0bf9 0xb8248dc2e11236) (w 0x22cc50549239246 0x247c0c54a378ea6 0x28440c3491f88ea 0x248649081869473)) (q (w 0x277a51dc07500dd 0x9f41cc4a3d8416 0x290625f851c947f 0x19c2521c1df0399) (w 0x1e5c3cc879f8f3e 0x19c43d28738948b 0x1b2443e47a588ee 0x1d2429146c98ca6)))) (q (q (q (w 0x29261da848e948f 0xbda525c4ff1429 0x2852526c1bb0646 0x291432e4a4f89e2) (w 0x1c8e391839a94a3 0x293a529c137030d 0x227c3794a4f8c96 0x227e17085230de7)) (q (w 0x149252ac0850315 0x1d4439c4a57881a 0x296610588cc8e73 0x296e15a80090419) (w 0xd5452ec6a30f4d 0xed42454a5f8ce2 0x1d4c38a8a2494c3 0x1bee38b86fa94c7))) (q (q (w 0x299633882e10f4e 0x299e245802d0919 0xb82531ca630a45 0x1bec1724a6981fa) (w 0x29865338a6094d7 0x19c2536c8990311 0x22ac44a47a38f46 0x29be01581cc9157)) (q (w 0x29ba538c2f105e6 0x29be17882f30342 0x61a50cc64b1431 0x79c17b4a7381fa) (w 0x1d2c39b847494eb 0x29e618e82f094ef 0x158c2a381e10c89 0xe8c2d281a494f7))))) (q (q (q (q (w 0x185415385fc94fb 0x1e5c3cc8a4694ff 0x1c7638e839a8f2f 0xeca523c5b70ce9) (w 0x1514540c547005e 0x1514457854a9507 0x2a162ae863c915f 0xbca543c6110cd9)) (q (w 0x1d1c2924a898c72 0x19c43cdc79b0f3a 0x2a2e24089388f3b 0x17fa546c1e50ae1) (w 0x1332547c615054e 0x1c841cd4a918296 0x2a4e1ef84e08e43 0x189254ac64b0ce1))) (q (q (w 0x2a5e2fd86010596 0x266a4e1c9c305ed 0x1e243164a9987be 0x14ec0eb855a9537) (w 0x16c433a41d78a6a 0x2a762b381a48a6b 0x1d024dac9b50735 0x118c27047418ea2)) (q (w 0x2a860ae84e8953f 0x15ca52eca5d0ce1 0x3942374aa38b62 0x140e281866c88df) (w 0x162c2c4806d07cd 0x297652e8350954b 0x2a52553c46514c1 0x132a3cdc4f10f36)))) (q (q (q (w 0x83250bc671142e 0x175254ac357043a 0x4dc1af4aa98aba 0x2ab618889129557) (w 0xbc2557c3030721 0x1902558c2f30056 0x78c4694ab38642 0x1b3606686cc91a7)) (q (w 0x26ea4e0c51b1381 0x11a414c49bb8712 0x225633f88948533 0x293255ac6890a4d) (w 0x16d446d4a4d8206 0x145e342851691b7 0x2432438c39310e1 0x19f44a9490d8d12))) (q (q (w 0x2246340889092a7 0xa34bc6970005 0x1a3c00146998d32 0x1a4634880028d1f) (w 0x672001c6930005 0x1b3c0ce46938d96 0x676369819c8d97 0xe6a0eec6d903b9)) (q (w 0x1c7c1cd46cf8e36 0x19563c986548737 0x1ae2338c7a70ce1 0x1e2c35846b98f32) (w 0x7763c581dc8d63 0x1aea359c7510d65 0x1c5c35646bb8ea2 0x1ad638b86b48d5b)))))) (q (q (q (q (q (w 0x1d5235ec7170d79 0x1e3c36d46d38f1e 0x1a3e3c8868e8db3 0x1d5a367c7910d9d) (w 0x1e1434846db8f0a 0x1b2e3c286ca8d23 0xa38bc7850e39 0x1dbc1cd40038ede)) (q (w 0x1c6e3a287308737 0x1c8234bc7450d2d 0x1c24378471d8e8a 0x1a6638486988de3) (w 0x293a384c67d0715 0x19ec3cd471f8cf6 0x1cc617488de8e43 0xbe23a2c0210399))) (q (q (w 0x10142ec4751804e 0x15442a989068eab 0x1c06989d28aa7 0x1dbe352870a8eaf) (w 0x172a3c2c715071d 0x1bba34fc38f0d3e 0x220c319478b8d2e 0x11744f8478f8d86)) (q (w 0x17f422f86008f23 0x1e662d986748f27 0x62c07d80f70d31 0x1e9e3098a848f37) (w 0x111a4f8c9470f3d 0x3642234a4f81a6 0x2ae631285fe956f 0xe4255dc6990eb5)))) (q (q (q (w 0x92c1c74abd8ede 0xe444428632957f 0x1754125854d1583 0x10942ff4ac38bb2) (w 0x282a563c291158b 0xa444ed4ac9827e 0x22b614888ac93b7 0x11d409b842509c5)) (q (w 0x2b3607889fe9597 0x2b3e46086a1030d 0x1982568c7150719 0xcc40d24ad38f2a) (w 0xe3256bc32b15ab 0x1cfc265476f8ede 0x164410f85ae8e7f 0x2b6e079847495b3))) (q (q (w 0x231256ec0270015 0x166c5524adf8522 0x166438e876c95c3 0x165c2ca89068edb) (w 0xe64110828895c7 0x2b9630d866c8513 0x1232573c13714e5 0x167c2eb4ae9884a)) (q (w 0x2bb6301864095d7 0x2bbe09f84f50995 0x18823abc0d90ead 0xa42494af185aa) (w 0x2bc6578866c95e7 0x149a57ac3f90b11 0x26d421a4af791de 0x15660ed8558886b))))) (q (q (q (q (w 0x26d6286850f0745 0x11be30b843b08dd 0x1a6257cc64f1181 0x118c4f14afb818e) (w 0x2bf624a8a1493c7 0x124424580d30895 0x16663b5859895ff 0x175a3b5c3ad0a89)) (q (w 0x222a580c5d9079e 0x14bc2c4488b8b6e 0x183a582c5b71607 0x17ea161c6330586) (w 0x18b2583c6170876 0x18642fe42c38586 0x6f417b4b09854e 0x11dc06184369617))) (q (q (w 0x15643184b0d88e6 0x1d0c28045598c5a 0x32421945018e2e 0x1622064c5ed0bd6) (w 0x6922f5c59d07be 0xa0c1cc471786e6 0x238e2d888e28e87 0x1982587c51b0a69)) (q (w 0x23c429147978f2e 0x1d4a589c38d1623 0xf942724b1595a2 0xf942734b1782ba) (w 0x1b340984b1982ba 0x152c1e485469637 0x2c7e07e89f2963b 0x29ba53bca770a45)))) (q (q (q (w 0x148a537c62511a2 0x22ec4cc4b2189fe 0x2a9245dc5b10b36 0x2c8e2978b0307f2) (w 0xada592c3b10921 0x1242593c35f058e 0x23dc0c34b29875e 0xf341e988e29657)) (q (w 0x2cbe1f289c0965b 0x2cc630c82a90bf9 0x1982599c0e101b5 0x60409a4b358c56) (w 0x16542e341818266 0x171e0748ae88b2b 0xa4459bc4250bdd 0x2cee32886a49673))) (q (q (w 0x39a59ec2af05e1 0x32e09981350196 0xe8a59fc2fb0719 0x7225a0c5090a0a) (w 0x2d0e2a38545005e 0xbe417b82c50571 0x2d1e24a8640968b 0x2d261c68a1505f6)) (q (w 0xe8a5a5c3df0745 0x12ac1d14b4d8aca 0x15843b54b4f895e 0x15141e38a828ed7) (w 0x12dc25a83a29507 0x2d4e199839896a3 0x1fd623183ff0fe9 0xe8a5aac6230c81)))))))) (q (q (q (q (q (q (q (w 0xccc3224b578b42 0x2d6e0a984e296b3 0x18fa4c0c2fb1301 0x28d25aec61d0636) (w 0xd6c2c74a3587be 0x2d7e1ef89ef0b42 0x2d7a5b0c51b0ce9 0x14c25afca350ce6)) (q (w 0x2d7c33a8b638b6e 0x2d9e15682f896cb 0xbdc22f8541091d 0xc9c08386450c82) (w 0x2dae18d864096d3 0x188a5b6c425091d 0xc943224b6f85aa 0x19125b9c56316e3))) (q (q (w 0x159c2eb8b7583ce 0x27a25bbc59b0b62 0x11fc2a24b79805a 0x2a2654485fc96f7) (w 0x19825b5c61516d5 0x24a4543496f92de 0x2dfe077818696fb 0x2e0620283fb09c1)) (q (w 0x2d3a5c1c507150d 0x2e0621f851b1702 0x2e1630a82a90bfd 0x2e065a78b811705) (w 0x17f25c1c07d015d 0x29c255bc5fb156e 0x16dc3b54b87855e 0x6142654b898a5e)))) (q (q (q (w 0x2e360f585709717 0x27325c7c59d0745 0xf725c8c39f0c36 0x7321eec6d10e52) (w 0x2b6a394c5670aba 0x2b941d14adb893a 0x4ec3cd4ae59252 0x2d042724b938312)) (q (w 0x2cb44f184b8972b 0x65c1cc44b98b36 0x854027897a972f 0x2e663028934842b) (w 0x1c923c4c7890a45 0xdd40d24b9b8d9e 0x144a5cfc379173b 0x98434d4ba1873e))) (q (q (w 0x4dc0c4426184ba 0x2e962f382e09747 0x18325d3c0fd0315 0x61a306c71d0f02) (w 0x2712263c475098e 0x1d042664ba987f2 0x57451e4bab9182 0x110c084848c975b)) (q (w 0x10ec30985fa975f 0x2cb44f183a29763 0x21fc3a949e38b36 0x2ece16382b490ff) (w 0xd7a5dac55f144d 0xfe44e34bb78566 0x2ee61d28476938f 0x2d6a3c0c71d0f01))))) (q (q (q (q (w 0x2a6c2934b5b888a 0xe842d38af09537 0x158c19a864495e3 0x18cc2e283909777) (w 0x220c38585c58a4e 0x23043d086a511de 0x1d3e3a785cc977b 0x11d25dfc4170a2e)) (q (w 0x18144894bc18856 0x240648083529787 0x28825e2c61d0c81 0x1a8c1a94bc781de) (w 0x2f2e19886449793 0x18fc5e6c4650c45 0x2f4616a863e979f 0x132a3a7c74f0a4d))) (q (q (w 0x2bb43304bd38282 0x22be29788ae95db 0x2f5601580d30015 0x298a5ebc2090b19) (w 0x13fc4864a6389fe 0x2f6e188880a97b3 0xd7a5eec4a90f8d 0x23cc1c74bdf840e)) (q (w 0x12a440548f389e2 0x1a2c35780de97c3 0x15542ab8ae281bf 0x2f8e32687fa8d5f) (w 0x24c5f2c2090489 0x24c13a8be497cf 0x12a41888b1297d3 0x50c0a386989627)))) (q (q (q (w 0x2fb6186838c97d7 0x2fbe12682510d25 0x1a5a548c6531521 0xe325f8c1450292) (w 0x10644a6430b8616 0x934128819c929b 0x2fd6163835e97e7 0x2fde232845b0bf5)) (q (w 0x16425fcc095048d 0x14bc5fb4bfb8a62 0x2ffe134824497fb 0x1cea600c45b088d) (w 0x24b455a4c038f0a 0x301e0dc8546980b 0xf9a527c45b149d 0x30262c8858b07f6))) (q (q (w 0xb0a435c86b0a6d 0x193443c42c38f02 0x302e19783988f03 0x1a244604c0d84fa) (w 0x30461bb8716981f 0x2b0612b854f1581 0x2b62609c1e5039d 0xe8a56ccb030a5e)) (q (w 0x2ff45418b0387a6 0x17f25fec52f0b6e 0x90a60ac2a90c2a 0xd840d24c178372) (w 0x148a60dc3631833 0x4fc0c44c1d8e8e 0x308649484e2983f 0x190a611c1a70475)))))) (q (q (q (q (q (w 0x1ba46114c258c06 0x122c5ea8490984f 0x15340d3868c9853 0x2572346c5450a96) (w 0x107a615c19f04d2 0x118c2714c2d87ee 0xb1c1c34c2f8746 0xe42619c2211863)) (q (w 0x3440054917922e 0x17ec16582b4986b 0xf1c1da4c378c02 0x30ee249848d1873) (w 0x180261ec43f0c01 0x30fe21f85fb0596 0x10fc61f82b50c01 0x31061028b26987f))) (q (q (w 0xbda617ca07185d 0xc0c48b4c438386 0x152c0f281c8922f 0x311e1d68c458a8a) (w 0xbca624c4050b5d 0x7340d081e10572 0x7d44e54c4b968a 0x223c0b2823705ca)) (q (w 0x313636c86929397 0x17ba5cdcb9b0751 0x1ba411b4c4f8efa 0x314e14d82de98a3) (w 0x8da557c257155d 0xf2424846e18dc2 0x160454f4c5587a6 0x1a443548072953f)))) (q (q (q (w 0x1aa605987b480e7 0x30e25b7c66916dd 0x30e6249848d0052 0xf7c27284050b1d) (w 0x316611485ae98af 0x316e01380290a95 0x139262ec6050c5d 0x317e550844908ba)) (q (w 0x1122630c49f1129 0x10f46104c6388ba 0x69c11b4c218746 0x319e17e897a98cb) (w 0x7325c7c965171d 0x1b5c0d94c698a82 0x2c0c31f41b38d1e 0xd5c15a468f91be))) (q (q (w 0xfe4163858f0daf 0x163a635c5a10cda 0x31b633684d506ae 0x31be2c8867309c9) (w 0x31c62bc84d90ce9 0xd5c335835918dd 0x18fc46f8c6d18e2 0xe8c5a783d3156e)) (q (w 0x17f42fd80d918d6 0x692635cbf70c22 0x237c1628c6d86de 0x364635864113f2) (w 0x31ae30885fd0bf6 0x31be2c583fb0b21 0x20ca638c08b0f69 0x257a639c83d0e3e))))) (q (q (q (q (w 0x95c4104c7581de 0x173420b87b498ef 0x68436b4c7993ce 0x17ec06c83d30ae2) (w 0x315c63946d78bfa 0x31bc339849518d6 0x31ee5fb83d30746 0xad263ec0fd08e9)) (q (w 0x17f406c81a106b2 0x17ec2b886d718f6 0x8042c746d787a6 0x12ec19a81a50b4a) (w 0xe8c162839d07be 0x2b6a63dc0d911be 0x20c43e680f31236 0x26c43fb4adb8ffe))) (q (q (w 0x31ec25b8ada98ff 0x2fdc2128291087e 0x17ec36b863f05f6 0x1a143d04adb8bfa) (w 0x20cc41b883d0c96 0x2b5263dcc7f0d3a 0x20d256ac2c506c6 0x19d42dc87ff18f6)) (q (w 0xbec56d8ab708f6 0xa4463586d70c7e 0x1b5e5fb85fd0bf6 0x2b6e408813d0fc5) (w 0x31ee40c813d0fd5 0x158c640c2c70349 0x2c1456c8a830b4a 0x16dc23d8ab709b2)))) (q (q (q (w 0x17f42fd8c6b148e 0x18fa36bc6d717ee 0x15ac4b28ad983ce 0x305410081a50746) (w 0x17ac26c868f0b22 0x14d42d8847b156e 0x17ec06c8bf70dae 0x167c2c5468f8bfa)) (q (w 0x3f451046d78b62 0x20a43d68c789443 0x19f4343886098f3 0x259c63c89bb12b2) (w 0x31e6638818b0d8a 0x8a42c54c838fee 0x237c643c201190b 0x27e432082c5034a))) (q (q (w 0x17f42fd80d90d1e 0x31e60598c789913 0xd8c03380b31905 0x31ac114858f07ce) (w 0xe742dc854d05f6 0x3a421f83cf07ae 0x1b5c2db89cd18aa 0xb140d288df0402)) (q (w 0x17ec06c89f90c82 0x19cc347863d0bfa 0x1841f34c839912 0x884641822b0b1e) (w 0x16dc4e6839d087e 0x237c10086d71912 0x27e432082c5034a 0x1a3c2fe85fb01b2))))))) (q (q (q (q (q (q (w 0x3a40128c7880c3 0x1ff407e882298f3 0x1c54459838d0316 0x1ffc58f88209907) (w 0x279c64188310ce2 0x1fdc63c8031010a 0xf9456a800b0442 0x6942a682fb0522)) (q (w 0x72c06c88df058a 0x2b5663b85c88397 0x31c258fc8b30311 0x163a63cc0850166) (w 0x89c0e58c838452 0xf5c1e78061156e 0x16dc4e6839f0792 0x80436b8c890b72))) (q (q (w 0x18f446f82c5034a 0x31ac347864113f2 0x1862fe85fb01b2 0x72e6378c590b15) (w 0x73a347c9af0ce1 0x26be12282410b76 0x914121806315b9 0x3226112858a95bb)) (q (w 0x322e0e0810305f1 0x32362fe879311a1 0x18c2647c5b50485 0x8741af47898f12) (w 0x324e58e83b29923 0x151a64ac52f0a95 0x7841214c978a5e 0x1d7429b4c9983ce)))) (q (q (q (w 0x327622e84469937 0x16a4615c5b51855 0x32862d1858a993f 0x20da651c5b903fa) (w 0x13cc3f84ca5882e 0x12a43e84ca789e2 0x105c4484ca990a2 0x32b627987de9957)) (q (w 0x30ea657c59b0bad 0x70417c4cb18886 0x32d62dc8c089967 0x214a65bc5b70a91) (w 0x32e665387e709fe 0x20a4dbc9b71071 0x32ee05780b70806 0x32d265ec1e1048d))) (q (q (w 0x16e445a4cb5840e 0x33061038590997f 0x20aa562c6031589 0xf4c1ea4cc38bfe) (w 0x33161038c9887ab 0x432663c3310731 0x2fe2664c48d14ce 0x173c20e4bf9836e)) (q (w 0x91a2e7c401079e 0x19cc665c0250056 0xbdc1788c35199b 0x33460fe86d6999f) (w 0x18fc32083d31519 0xe7c546864499a7 0x3356669862308ca 0x108a66bc6790cbd))))) (q (q (q (q (w 0x107a210c421073a 0x153c2e444238742 0x14c266dc25719b3 0xb544cc4cdd8bea) (w 0x15742d985d699bf 0x338e2d885d899c3 0x25a2672c5b11601 0x2f4a1edc4cd07b6)) (q (w 0x1a2450a4bd38ca6 0x33a624082f699cf 0x138a675c41b0745 0x1c1da4ced82b2) (w 0x222a57fc44b15fe 0x1e8a677c3d3078e 0x15841d14cf18c9a 0x19ec340886699e7))) (q (q (w 0x2b2444c852099eb 0x2af2290c49d09e6 0x2eaa564c6890606 0xf3c2ba4bab8282) (w 0x33e6190864499ef 0x33ee24d849d0fb1 0xae267ec4a90f9d 0x33fe16585f701b2)) (q (w 0x33ee67d8cfd108d 0x34063e6849d1061 0x340e24583c914c1 0x90a682c5b90ce9) (w 0x34415c4d0780ca 0x4ca684c2f705e2 0x2362685c03d020a 0x341c12348d98412)))) (q (q (q (w 0x18fc2328b8e9a0f 0x7941234b8f8c8a 0xf243224d0d83d6 0x191467d4d0f8916) (w 0x138c65c4d11892a 0xd9415a4d1389d6 0x69268ac0cd0d9a 0xe8a68bc27f04f2)) (q (w 0x9f40d2461f8c3e 0x38c09a4d1984ee 0x1c8c04686989a37 0x2d441968d1a9a3b) (w 0xe741d084ba9a37 0x293e23e8a4e9a3f 0x242a5b7c46916dd 0x16c42f5490b8a36))) (q (q (w 0x25062dc89408bd7 0x33f2554c5b31551 0x16cc5da4cfd8936 0x140e30b8502976b) (w 0x2e62690c67d071d 0x16ec60b4b998cee 0x32be2d88cae982f 0x3452659c10b1965)) (q (w 0x12b42374d158592 0x2fb633b8bec88df 0x236266dc67f19b5 0x1a241c648d98b72) (w 0x343e2578d0e9a47 0x284a455c67f1155 0x12ac5b44a138cee 0x25be33e896e96d3)))))) (q (q (q (q (q (w 0x2b52589c6811625 0x1a0454d4ad58d0a 0x2eae3298baa9537 0x26a561c6831585) (w 0x11ba04cc099000a 0x192c577409b8a1a 0x14360048c4088df 0x284a557c687155d)) (q (w 0x16dc5914a138c92 0x23ce34488f295df 0x1e02457c5b7115d 0x1a1c56047818cfa) (w 0x1a4435580909583 0x1e4c31285fc8123 0x2bce0128af28d57 0x57a591c1c11689))) (q (q (w 0x2542620c005000e 0x13ac27149518b76 0x222c2978a809a4b 0x349e51185d89503) (w 0x692694c3f707cd 0x732695c31d062e 0x1242696c2b9000e 0x25c1234d2f876a)) (q (w 0x9417b4d319a0e 0x34d60e18cd29a67 0x2c742ba4d3785ee 0x7f412145758a8e) (w 0x216c2a788669a73 0x1624036820c9a77 0x86c1064d3d8b16 0x2c164a18b0500da)))) (q (q (q (w 0x342206ec0dd120d 0xe9c2134d3f83be 0x162c63785ae884f 0x215c2a788629a83) (w 0x324e649854a9a87 0x351642286051091 0x5826a3c45f0919 0x33c0864d49819e)) (q (w 0x35360fe8c8e9a97 0x241623789050cc1 0x30aa6a7c4090105 0x120425d4c2b8b3e) (w 0x354e08382f29aa3 0x32326aac57f0bad 0x77c59e4d57855e 0xa8c0d24d59970e))) (q (q (w 0x357622f86229ab7 0x357e430860510b9 0x299a6b0c54f0c5d 0x4e434c4d63887e) (w 0x3b434c4d658276 0x35a60ac84e49acf 0x162a6b5c4170a49 0x6f42984d6d8a62)) (q (w 0x2a861f28aa09adf 0xd7c6b8c36d1ab5 0x35d604a82489ae7 0x71c112821b1ad9) (w 0x16345b1858e9aef 0x35e6067835e96c7 0xac1794d7b85e6 0xbca6bec2af167a))))) (q (q (q (q (w 0x35fe01581bb1ab6 0x123424983c71389 0x36061e384bc938b 0x4c26c1c40516c5) (w 0x9c6994d858206 0xf3c1e686449a67 0xabc15186229b0f 0x362e0e082489b13)) (q (w 0x262a6bdc2ad1af5 0x35026c6ccbf0b72 0x164c2b94c899912 0x363e08482f28ae7) (w 0x356a692c4251a49 0x364617982f7037a 0x19dc3248a451731 0x132c56286608cef))) (q (q (w 0x1a943a08795158b 0x14da6c9c64b1182 0x2f3c67c4d958a9e 0x305a6cbc567179f) (w 0x56c56e4d9984d6 0x192c3528ad29b37 0x18fc5e6864495a7 0x36661038d989b3b)) (q (w 0x69419b827915d5 0x152416881e105d6 0x12042448645150a 0x692575c55d0b66) (w 0x299a6cfc31b064a 0x36865e6862308be 0xe2a6d1c3370c81 0x6d417b4da59222)))) (q (q (q (w 0x7840d24da78646 0xbe41798da9859a 0x36b618e81a49b57 0x90a6d7c51b1065) (w 0x36c613f85b5036e 0x175c2ed85a7083d 0x20d40d687fe9b67 0x9fc2b38cae9b6b)) (q (w 0x36e609e87e69b6f 0x263a6ddc1891192 0xde40d2498f8b62 0x36de6db8b9e9b7b) (w 0xe8a6dfc6110c7d 0x52c6dc4dc18832 0x370e2d98b429b73 0x1f3e07e80ef0f9d))) (q (q (w 0x22926e2c6810f39 0x4fc3ef4dc78d02 0x1f2407888129b93 0x1f1c07888009b97) (w 0x3bc3e947cf8f9e 0x31443384801835a 0x202c0d6885898a3 0x281c4e284e290b3)) (q (w 0x242a6e6c51b087e 0x33c26e7c3c907a6 0x3f41714cf18cf2 0x374e0818c349ba3) (w 0x1dd612b877519b5 0x276a6eac1df0491 0x18bc46785370c06 0x276e441869d0ebe))))))))) (q (q (q (q (q (q (q (q (w 0x14c4650c2011941 0x1bde37b85369baf 0x16326ecc257071d 0xc0c1c64ddb87be) (w 0x377e6bf82f69bbb 0xbc26f0c4090b5d 0x4140054de38642 0x158c5e54de58202)) (q (w 0x95404589589797 0x1bc637887829bcf 0x148c3c1c603168d 0x1eb44144b478cc2) (w 0x79c14347ad937a 0x37a600482b4937b 0x2d405881e9050d 0x37b61828abc9bd7))) (q (q (w 0x192c27a867d1209 0x37be19a81a4920b 0xabc2ff4df1865a 0xc0c4d08aae9be7) (w 0x194c103881c9343 0xd060d183409beb 0x6226fbc6bf030d 0x37ee0a58df98116)) (q (w 0x1c726fec6490d49 0x40c6ef4dff89ee 0x165620785949c03 0x1c8a701c05503f1) (w 0x1642702c4fb09ee 0x380c11d4e0787ca 0xb543554e03846e 0x37fa704c9eb055e)))) (q (q (q (w 0x40c17b4dff89f6 0x17746844e0b838e 0x374e1f28dd29c1b 0x383e2a38d0d0ae9) (w 0xc1e18382ff0d35 0xe8a708c3e50015 0x6b429b4e13963a 0x172c32d85249c2b)) (q (w 0x1c4c477871112ce 0x386622289a49c2f 0xeca5f2c98b17c9 0xece58e854b18b6) (w 0x1f9270dc6991c09 0x2cd450a4e1d89fe 0x1a944bb86a50f2a 0x387e22285fe966b))) (q (q (w 0x18fa710c1470d15 0x19343b74e238aba 0x1b2c2cc4e258cfa 0x1b2e09e87e48b33) (w 0x6925e4cbc90ce1 0x16746ed4e2784d2 0x18043c984469bb7 0x24bc4a38ac4888f)) (q (w 0x24de1bb89368f27 0x2141234ac58732 0x38ae2da86749c53 0x2b160c883731589) (w 0x2b1656283730dfd 0x38b630a832b0c81 0xe8a717c0f90d15 0x106420d8b510f4e))))) (q (q (q (q (w 0xf0438c47a79456 0x116405d80131457 0x149433083f3009e 0x5ac0c481870a46) (w 0x1a84477879502da 0xd4438287010d76 0x19ec326813d09fe 0x52c2788b2a9c63)) (q (w 0xb140d24e338cf6 0x38de1bf81a49c6b 0x157c6574e3986fa 0x38f62d08b509c77) (w 0x17fa609c0271825 0x1afc0c44e3f899e 0x1c2c35f8b7e9c83 0x61c1a486a49c87))) (q (q (w 0x13cc5e94e458d7e 0x392634488789c8f 0x159c725cb510c89 0x2cda726c3350b4e) (w 0x19443b04b378c06 0x393e0f78cae8ec3 0x2aa2728c7030ec1 0x1e02729c593081a)) (q (w 0x1c545a44e5584ae 0xefc2ad4b498ce2 0xe8a2adc5370a76 0x395e2ec8965080a) (w 0x14bc58285d11b85 0xb7616e818a8ba3 0x2c1611e818505c9 0x1a4c6e1c1431c41)))) (q (q (q (w 0x38862d78b628d27 0x1982717c0f51c5d 0x1a243b74e5989e2 0x39762978c6a9cb7) (w 0x67429586070bd9 0x140c6e046078eb2 0x397e2ec8b011b83 0x3986047808d0d2d)) (q (w 0x338a731c0d90569 0x185c7094e658b36 0x395a709c5b70a5e 0x52c3c94e5788c6) (w 0x324a733c64d09e2 0x37fc5f94c938a5e 0x52c48c8e669cd3 0x7f42c649198c9a))) (q (q (w 0x86c112858c9ccf 0x176c2d58b4c9cd7 0x106467545ab8bb2 0xbda2d5c5ab169b) (w 0x1c2c074888f1846 0x29c2611c38f11d2 0x332c61a4ceb854e 0x70c62182f11a0e)) (q (w 0x334c1658cd49cdb 0x393e1378e4e9cdf 0x2b92667cd07199d 0x3fc0054e718bd6) (w 0x36fc1e98b8c9ce7 0xf4c3204b8d8daa 0x2d765ae861d0ae2 0x4c2584c52f1611)))))) (q (q (q (q (q (w 0x16847094e7581d2 0x39de17d8b149c27 0x17242758593150d 0x36fc24a854d121a) (w 0x250a73cc6890daa 0xb341784e7b843a 0x7bc2eb4e7d858e 0x3a060da8d089cff)) (q (w 0x175a741c0e30705 0x8640394b8f971e 0x3ac07683f500a2 0x28b40b683530cc6) (w 0x22cc35e86a3125e 0x4f432687530e92 0x20ac467880880a3 0x86618287dc80e7))) (q (q (w 0xa821fac649109d 0x13c4428478b8f16 0x11c428e4e8590ce 0x3a265d387fe9d0f) (w 0x1e3a745c7531166 0x176c1828ba70a9a 0x103465288210ffe 0x2144f38e8b0a4e)) (q (w 0x126c41d478f9076 0x1e3e4cb878f1d17 0x2e9a4c6c2551319 0x20824cbc70b0d7e) (w 0x1ffc6388997131a 0x1e3c3fb883b13ce 0x29cc57d8c7c8f1f 0x105439180870112)))) (q (q (q (w 0x148c293845509f6 0x1cd444188ef0c62 0x1c3c38989970d7e 0x22618283910e16) (w 0x20824cbc89b0a4d 0x20f412587ff0112 0x279c3c78e8b1076 0x18b432c86708113)) (q (w 0x814005478f8a9a 0x6d40e08d7315f7 0x3a360ac8963199e 0x1034652878f0bb5) (w 0x1d4c3c685230a4e 0x3a343fb82550f0a 0x1e3e41d88211d0e 0x20f2746c1c1199d))) (q (q (w 0x6923c7c9e70f1e 0x20dc134826f06d2 0x29541244e8f8a2e 0x77c6d3820501d2) (w 0xda411081a50016 0x258c74787531166 0x35dc1424a559172 0x35f40818a4d05ee)) (q (w 0x1afc385838e9aef 0x2c026879b1d1f 0x92c4b18e051aee 0xa1410d8d729aef) (w 0x149c20a8d769d23 0x22c3c287530a46 0x1e3c52a87f70496 0x1e3e410883d13ce))))) (q (q (q (q (w 0x29560cd80891d16 0x25da6bbc6bf12ed 0x182c150497782ca 0xc3768bc31226) (w 0xb840298015018a 0x3f45d38a731ba2 0x1ebc1828d7712ee 0x1ecc3e189e70686)) (q (w 0x29543da40038936 0x22400187c08ddb 0x22674585228007 0xc640d2836d0335) (w 0xe37680030646 0x684376c19f070d 0x2edc33b880894ab 0x1f7400584ff02b6))) (q (q (w 0x23340394e93860a 0x2e8c1af82911786 0x14747498d7712ee 0x21404a8093034e) (w 0x99c0fd82450486 0xaa45ef407393ce 0x3ec07b821483f7 0x4dc0c4818702da)) (q (w 0x24bc5cc880903f6 0x1d4c3a488b30d7a 0x1f7427f8bd90a46 0xaec24d8305061e) (w 0x7ec5e18808842b 0x2140d38cbe83f7 0x35dc0fd8ba71ba2 0x1f74573849b12ee)))) (q (q (q (w 0x69410a8d7714c6 0x126c4f3847100e6 0xd7c10e838680e7 0x2954039883c83f7) (w 0xc0c7883b00e7 0x1a4435b814e842b 0x234062871f029f 0xb840c581870356)) (q (w 0x35dc4bb8a631ba2 0x126c3ff830501fa 0x1ade1a1883d0357 0x2e9c53981391cc1) (w 0xbf43a98bf31166 0x13fc5ec8a630a46 0x1fdc35b883a8d7b 0x8564f38821042a))) (q (q (w 0x1afc52ac0e914a5 0x356c38582f306be 0x6d41258267071e 0x8140498249048a) (w 0x258c4f388b90016 0x2e8e105800a95cf 0xabc6be8bc386be 0x230e461823c9d27)) (q (w 0x3a5e0fa8e958316 0xbcc1af81a701d2 0x4e44bd4e9985e2 0x62c0c3808d011e) (w 0xbda74dc2f301d2 0x175c29f851d1ba6 0x80436b8b6312ba 0x21743768d5b0b3e))))))) (q (q (q (q (q (q (w 0x11c474d82af0546 0x1d24459892f1732 0x944126830d0ea6 0x298c291824b04ae) (w 0x279c3f184ff17b2 0x374e24d8ae70fee 0x257274dc4251be5 0xbdc6ad81c70452)) (q (w 0x147274ec103149a 0x3a7e1c3896907ca 0x2e8a6e9cdd31079 0x258c179835f0206) (w 0x95c74e885e9d43 0x2a4a9c9530496 0x3a8415189531d3e 0x258c2388e9310c6))) (q (q (w 0x374c4338ae70fee 0x192c3c94953831e 0x61c42886c115cf 0xbcc00580e902ba) (w 0x3a7609b82af1afa 0x1743858abf0165 0x2c35f840d00c6 0x46c08181871656)) (q (w 0x2fea55fc13701d2 0x2c0b081c709ba 0x10ac4f8846e97f7 0xd745fd815d10a2) (w 0x192455f82f305ee 0x13fc4a98e9d10c6 0x279c6e988670fde 0x330a4a9c963031e)))) (q (q (q (w 0xb5423a8b99084a 0x20bc17981fb01d2 0x20ac3248a14957f 0x2afa5fdc4ff055e) (w 0x22cc5fd82f314aa 0x24bc3a387350ea6 0x13fc24d85230e92 0x254c416882f0fc2)) (q (w 0x63c4f3821512a7 0x298c3f142158006 0x208424d82fb13ce 0x2afe16681fa94ab) (w 0x218a52aca551079 0x295441d4bfb9bfa 0xe001818f042a 0x182c304804f01bd))) (q (q (w 0x1ae44b7816d02d6 0x2d22027ca250e1a 0x2d1a06fc6610c06 0x1afc3a386c1125e) (w 0x25be3508c0e8c13 0x1fda06fca4501bd 0x91c3fb4a45840e 0x92c04281a70466)) (q (w 0x1e2e062878a968f 0x1fdc3f9825512fd 0x1fce0fa87af040e 0x2e9c5a4cc711489) (w 0x2fcc5224cc38fe6 0x11dc29383bb1bfe 0xe3417e80fd0a46 0xfc43b64dfd871e))))) (q (q (q (q (w 0x199429282170b86 0x1a6c1268a4487e3 0x190430183f11c0a 0x37f424a8499092e) (w 0xe3c1c681d905fa 0x24bc39b870b0e8e 0x330c36086c30d7e 0x176a3b6c35f0fe6)) (q (w 0x90c4dd87f38ace 0x92c2938dfd081a 0x24fc4dd4a45871e 0x291424a86450ace) (w 0xb941c781a70496 0x1a7439b870b0e8e 0x291607e86c30d7e 0x21463889ab0fed))) (q (q (w 0x6945228cc3174e 0x1db43ff836d0522 0x279c001818f06d2 0x26ae24a8c1c8edb) (w 0x29ca3b6c16f0ed9 0x692491c0fd1246 0xcb419a8a4586da 0x27fa3b6c0030eda)) (q (w 0x1db441e44c18982 0x3076081800a8edb 0x35c2661c2011ae5 0x4746b8c2f703ca) (w 0x37f619386410c7e 0x13c474ec64b0cc1 0x26ec63888e89d43 0xbdc07482430fee)))) (q (q (q (w 0x356c0f281eb0ace 0x2f34322836d06ae 0x63c15782a31bfa 0x24cc3224dfd864e) (w 0xbc41b4836d023a 0xc9c4f38dfd05e6 0x23a23b6c76d0006 0x14bc63749338116)) (q (w 0x13fc07e87dc9bfb 0x3a9650a8ea3959e 0x2fca753c5a50b19 0x192441c4ea985fa) (w 0x3a9624a8ea49d57 0x10ac482878311f9 0x29cc3ee88091006 0x192c1fa47838c12))) (q (q (w 0x25a23c1c78307eb 0xe1c7438ead89ba 0x3ac61f8838e9d5f 0x2e3a759c4ff0fc5) (w 0x3ade1408eb58ace 0x1e0c5c280d71801 0x4dc23882d50c82 0xb5c73a47839972)) (q (w 0x3a943048641030e 0x3aac751800b006e 0x57426d815b170a 0xc4f38eaf0f06) (w 0x1e0e3b6819b026e 0xe1a73ac0430261 0x1e0c41e4ea392d2 0x1ffc6bb8a728f07)))))) (q (q (q (q (q (w 0x279c3c182fb026e 0x19043018eb08f07 0x148c24a8499092e 0x1afc497870b0e8e) (w 0x279c5398d778d82 0x125453b4ea59972 0x18545c28641084a 0xfa61f483a29d5f)) (q (w 0x1a5c0ce820f070d 0x27cc006830105fa 0x3a7c09d81390016 0xacc06f864b0fce) (w 0x11c475781fb0522 0x3a9465c80fd13ce 0x1d4c5a38a6a8273 0x4ee24a8523121a))) (q (q (w 0x32e409c83f501bd 0x18341f8413993ce 0x148c1f98499092e 0x1c2c3a3816d071e) (w 0x1b0435f86b9125e 0xfc607e8a731656 0x321c0d2856b1695 0x184c2fa85f709ce)) (q (w 0x4ec0fd86410c8a 0x7ec1488d77174e 0x37a09dc0fd1d5e 0x35d209dc13b1d56) (w 0x3acc09d460d840e 0x1db43c189e70272 0x13fc06f41398006 0x62a752c7dd1aeb)))) (q (q (q (w 0x4e43ff4eb19aee 0xa4407e89a28273 0xcb40fd87ff1347 0xc4f3813905f6) (w 0x20d209cc7830eda 0x2d4432047838aba 0x25a42c583df0bea 0x3ae60fd83870452)) (q (w 0x3aee1d1856b0c89 0x3af6114822119c1 0x20f275fc3df16a1 0x35d43f141398272) (w 0x4745b54ec193ce 0xc9c15781fb05e6 0x2c01b8d849d87 0x258c3208d8908da))) (q (q (w 0x4743204d85864e 0xc9c0fd82f305aa 0x3a8c0748eae9d8b 0x213c03582af05e6) (w 0x3a8e4f38cb902c2 0x3b1e3f68d7d0015 0x12dc25a8a4d14f9 0xd746c2800b16c6)) (q (w 0xc9c4b182af0546 0x61c27f8d7694fb 0x3b1c53e82f301d2 0x66c751815d09ba) (w 0xc9c4b189e7026e 0x29f676086490c96 0x3a7c6c28ebf12d1 0xa8c3768d5b0336))))) (q (q (q (q (w 0x29f47618ec5109e 0x11c4760864b0c92 0xc3b68139107a 0x4e61008ea68007) (w 0x2f7a376c899174d 0xcb4757476d826e 0xc4104a7d83f6 0x36160ae800a8007)) (q (w 0x7e2499c2551265 0x3f43ff4ea38dbe 0x1fdc638895f1d4f 0x3b061ca82449d7f) (w 0x28543ca849515d9 0x31c23a4ec38d4a 0x190437e84950d16 0x1bfc15d82cb062a))) (q (q (w 0x69c0ea8015048e 0xb94170808500a6 0xe2407e8ba714e6 0x3b0a00ac6270522) (w 0x543ee880d09fe 0x19c435087390df6 0x6440898ebf1182 0x20f20eac333032a)) (q (w 0x7560ea83158cf6 0x20f43a384ff0111 0x2e9c37ec6bf0fc6 0x371627f8dc49d87) (w 0x3b0e6388ec30ffd 0x3b1e3f184ff1079 0x3b2e4518ec98112 0x7560ea8cf50322)))) (q (q (q (w 0x20f2766c76d14e5 0x3b343ff4ecf8c12 0x3b1c1998ecf1d9b 0x7540ca81911d7e) (w 0x3ad613f8eb49d7f 0x1fda75fc3151d7d 0x3b32761ccf51d86 0x3b0c76487531166)) (q (w 0x6440ea8ebf19ea 0x32943da41d5832a 0x12545ac8783194b 0x6b475985250a46) (w 0x1afc34e874705ca 0x1ffc07e8ba70d86 0x2d623c1c29118e2 0x329424a82c7153a))) (q (q (w 0x1ffa75fc5250a46 0x22cc37d8735002a 0x3afa00ac7530e8e 0x1fdc1b180151d66) (w 0xccc33781130f06 0xb540d24015907a 0x2d6432085670f07 0x14942918ca5092a)) (q (w 0xccc5d386bf0e8e 0x3afe1b18c710ffe 0x2d641b085671a4d 0x1034652849504e6) (w 0x2aaa693c5250a46 0x1ffc5d38a731692 0x1fdc69387531166 0x54763866f1d7e)))))))) (q (q (q (q (q (q (q (w 0x560ea81950322 0x31c45a48ec10fed 0x22cc3ff8ba7010a 0x543378ec90ea6) (w 0x560ca819103aa 0x7561b185671ab5 0x148c652849516b2 0x79417b4aab8a4a)) (q (w 0x2acc31f811d1693 0xd8c6ad86610c06 0x2aac3a4892f063e 0x644759867b032a) (w 0x7943c14aab907a 0x4745ac8ab31a4f 0x3ace17982f106c6 0x2aae00a831f1556))) (q (q (w 0xfd4429864f10c9 0x20f41578eaa87eb 0x3acc0018aab002a 0x2aae0018015063e) (w 0xabc7558cf51d95 0x2bec1af4eb3907a 0x61c63881370fee 0x3b243a988b30316)) (q (w 0x281257dc2f301d2 0x40c57d4ebf827e 0x2aac67a8eb305e6 0xc7c4b181950322) (w 0x1e72001c003002a 0x126c42f4aab882e 0x3b0e2b185489d83 0x66a765c2a91071)))) (q (q (q (w 0x2e9a766c00302fa 0x104438c4ecf968e 0x3b4e182883a9da3 0x227a379c6f305c1) (w 0x219c07e849b060a 0x208244fc82f101a 0x8a46184ed581be 0x11a41f44ed79282)) (q (w 0x191432087230ad6 0x126424b8201034a 0x359435e8eb9092a 0x35dc7588a73011e) (w 0x134c27582a90fc6 0x3b5c3fb883901fa 0x279c410864909a2 0x3b543ff86bd8a2a))) (q (q (w 0x3b340c789e709d6 0x21e26b2c83d0006 0x1cc3fb4d778496 0x279c41083430356) (w 0x359444f81ab9076 0xc2758ecd031e 0x208244fc29113ce 0x2144fe824b121a)) (q (w 0x148c3a988b3174e 0x19244044d6589d6 0x20f46b287fd1d4a 0x125423181270a32) (w 0x66c4f38b850c82 0x7ec0d189e5099e 0x227c0be851509a6 0x1adc3fb41278006))))) (q (q (q (q (w 0x20840d5886700e6 0x5f40cd89e7024e 0x268c41040738006 0x1cc17d89e70ffe) (w 0x14542698abe824f 0x1cc09381ab82fa 0x11a46c440738006 0x1ade0be8002824f)) (q (w 0xbdc0f281391ab5 0x118c28c863f023a 0x1cc09383270c82 0xc35b851509a2) (w 0x1c2a10ac2150a33 0x20b44338a2517f6 0x279c10a82fb14aa 0x146435b8073055e))) (q (q (w 0x134c7628952842b 0x5f40d585150336 0x1cc4f38003042a 0xbdc6c88a8c80e7) (w 0x18fc08e84b703aa 0x49c759831f0c82 0x54001819106c6 0x2dbc32041ab80e6)) (q (w 0x33d457d41d59272 0xbc408e810303aa 0x258c1b181ab05e6 0x6440ca8015063e) (w 0x27ca001c00300e6 0x20ca00ac30301e6 0x12ea039c52309e2 0x18fc23181ab87a6)))) (q (q (q (w 0x15ac1d141d58c82 0x14662788ad2842b 0x1f1a35bc2670489 0x1f2a44fc98317b6) (w 0x6924a9c983137e 0x5c0a749839986 0x11d423b80c700a6 0x22cc39a8a0b0316)) (q (w 0x268e07887530e8e 0x91a4dfc10f05ed 0x91a4f2c26d036a 0x21e255fc1b514ea) (w 0xcb43204afb84ae 0x3440984bdb8c3a 0x1b5430d82b70d9a 0x2f6c021833513f2))) (q (q (w 0x6925fdcbdb034a 0x35963088cc393f2 0x1c82752c2571219 0x6b43bb4eb1882e) (w 0x23471786d08eef 0x133460f844d07d6 0x251c1e088b30996 0x1e7c3ce8671142a)) (q (w 0x3ace09f84f3159e 0x11341f5808f1a39 0x132c2668c1f0862 0x28544a383c11166) (w 0x13cc3cf879d0ce2 0xcfa68ec64f027e 0x9543c24eb985f6 0x3b362cd885e9d8b)))))) (q (q (q (q (q (w 0x19cc6f68b4712bd 0x22cc76783909dab 0x692767c6730e2a 0x3b5e17983230632) (w 0x11d275fc4f31d7d 0x285456787390986 0x129476844c39182 0x148c29281490942)) (q (w 0x3d435f88ef0312 0x379c385871301f2 0x1c62768c08b131a 0x3d425084a5081e) (w 0x61c2918525011a 0x1c4c35f88ef183e 0x4fc27988bd0e16 0x1c2c07c8df69db3))) (q (q (w 0x37de09f88bd1db2 0x1dea76cc3710335 0x18fc2a685c90f0a 0x3b6e12b86110b26) (w 0x168476ecb5117f5 0x19cc001818f0b46 0xdbc2838edc9dbf 0xf7c2734edd950e)) (q (w 0x2fec25b8b511252 0xadc0ad80d906de 0x63c76f836b1dba 0xc238851d1db2) (w 0x37c431f4bfb8ce6 0x1c444b38ad50a9a 0x199c41b8257071e 0x1fdc2c9836f0b36)))) (q (q (q (w 0x2a1a56ac6730006 0x175a71fc6111c7e 0x3b7633985670502 0x158c2a484951771) (w 0x69c0d688351776 0x4dc1af81f5046e 0x1ffc0d280fd14e6 0x1afc44787350ce6)) (q (w 0x2ee612b838f0e16 0x2ee40d28edd106d 0x2fec56a836b06de 0x19cc00187f71db2) (w 0x166c41b4ad59042 0xfe45a889f89773 0x1844339858d034a 0x10347324bfb950e))) (q (q (w 0x39367268edc9dbf 0xdbc770c36b0349 0x20a4772ce4d1dc7 0x3b64773c6890d0a) (w 0x2b56339800315aa 0x3ba63e083050f5d 0x10942f4860312f1 0x1cec3c68c7d0c62)) (q (w 0xb8476a8ecf0522 0xc1424d897705c6 0x25de3ff883b01fa 0x2b5656a894f1042) (w 0x3b561d1856b0349 0x190430d85a10b46 0x139a775cbdb0c8a 0x6940dd800b02ba))))) (q (q (q (q (w 0x11242d683fb0546 0x2d4417982f71252 0x3bac08e84b7096a 0xc9c4b184711db6) (w 0x139a1fdc7f71772 0xf942c64bb9935a 0x2934005820b1dd7 0xc9c4b18673034a)) (q (w 0x19cc7754eed86d6 0xfec1b78eec9ddf 0x38061938e0087f7 0x147456a83fb1041) (w 0x3b9c339800308e2 0x19cc00183710336 0xd64558800a87f7 0x258c7494ee782ba))) (q (q (w 0x36442988e069d27 0x300c23a4eed8ce6 0x2c6441b842504ae 0x3a4777866b0b36) (w 0x126c526800b1dda 0xdbc4b1883b034a 0xc1ab8c0386d6 0x2ac45e14eed8ce6)) (q (w 0x1fdc7738e931dda 0xfec4a7882112c6 0x31b21fdcad51d0e 0x2b541fd83230632) (w 0x20f21fdc6730006 0x3acc3f14ad58e42 0x20f25e1cdaf0ffe 0x20c2743cdaf0a32)))) (q (q (q (w 0x11b43664e938a36 0x19043018e869dcf 0x3a4c4f3851d0966 0x394c2924e8787f6) (w 0x24bc47786030cba 0x1c343898835150a 0x3ac419f8777106e 0x1ed432584f104aa)) (q (w 0x36bc41e87ff1042 0x1fdc4f3851d18e2 0x4a417d83fb1d26 0x192c5e1465d9d0e) (w 0x2132729cdaf107a 0x20c2743c7eb027e 0x63c4f387f71ca6 0x8ea32ec3fb0cba))) (q (q (w 0x1ba4459833f05ba 0x3b4216ec2550e2a 0x20ec3da84f1060a 0x36bc41e87ff1042) (w 0x394e74989e70a3a 0x61c04780f5009d 0x289438586bf0312 0x1f8c3258305027e)) (q (w 0x20f43ff88211076 0x192c59a404f9b5e 0x146c65c804e9d63 0x1974729818f1062) (w 0x13e3fb83fb0226 0x1a24410465d9db2 0x20e43278bc29ca7 0xdbc6f84bc39b5e))))))) (q (q (q (q (q (q (w 0x2f0c76cc6d51da3 0x21725e1c4b3031e 0x3bb63f5884d1a3a 0x31b25e1cbc31061) (w 0x20a42598e4d17b6 0x2f0c34486851046 0x13f427c87229787 0x23bc76f852489fb)) (q (w 0xe340d287130502 0x37dc41b836f06d6 0x20ec3f184f3060a 0x63c6d787ff1042) (w 0x19745e18831129e 0x13e1fd87f7009e 0x66a32ec5cd106d 0x354c08388e51ae2))) (q (q (w 0x13c19383fb1062 0xfee1fd88309787 0x2da42a0844b091d 0x3b9c0988037039a) (w 0xabc32082f703ca 0x354c259810711ca 0x2f0c0c783fb0a36 0x2da6027832712c6)) (q (w 0x19c25e1cc2705ed 0x36bc41e864b1d8a 0x69c11e4c278f6a 0xdc461387f69ae3) (w 0xfec0cd8b69129e 0x37de3908824984f 0x208276fc36f1dad 0x22cc60f4c27984e)))) (q (q (q (w 0x36bc758883c9de3 0x253c28d8cb91076 0x20e41578ede9d63 0x36bc3f18d1d1dbf) (w 0x3bce0c781070fee 0x3ac276bcd5b1dad 0xfec5b4894f1de6 0x2084613818f009e)) (q (w 0x14a42a68e14809f 0x3f449987b487f7 0x309e3448b698ffe 0x35d270ac7f71062) (w 0x35d641e87e30c9a 0xfec41a4eb19022 0x397463582fb0c7e 0x1c2c41c838d0c22))) (q (q (w 0x1b0c35f86510ebe 0x1f8c56d8a2d159e 0xfee40887ff01fa 0x1a240c787f71d62) (w 0x3bce02788311c2a 0x3bcc418894f12ed 0x3a45e14ef39042 0x20425e1c95f0ce2)) (q (w 0x1c4c1c74ef5809e 0x2f6c2b38e369def 0x28b271bc3270c8a 0x1824462c291118a) (w 0x3bee1488a5c9df3 0x3bf663883271845 0x3bf477fc2550f69 0x3bf40c78d749dfb))))) (q (q (q (q (w 0x31c46114d758fee 0x36cc2b38e389dfb 0x92c4dd8e37096e 0xc9c339819b1dfa) (w 0x3bcc77a8d750fee 0x20dc2d38b7c9377 0x1b5473c84b716a2 0xa441a886511072)) (q (w 0x259c51680e905e6 0x1c2c38886bf0e02 0xc9c3f18adb071e 0x166c25b8b7c9b67) (w 0x194471bc8390daa 0x8c456d88371792 0x2b6c3634e7984ae 0x3bf650e81a48d8f))) (q (q (w 0x148c0f282a709d6 0x4743a382f705e6 0x18446df86bf092a 0x31ec42e81890daa) (w 0x1b1c3288e37064e 0x63c6d982571cf2 0x1fdc28e8d751376 0x3bd47798327009e)) (q (w 0x12542a68bbe9377 0xa126bac6d51b7e 0x1934429428583d6 0x3c060de8d089deb) (w 0x25fc385834b1c81 0x2c32781c879071e 0x1ccc27e8f058776 0x8c44644f078d32)))) (q (q (q (w 0x23043c08bc90d42 0x3c0a784c6530296 0x1fdc4088eff18e2 0x1e0441e4eff809e) (w 0x3dc3288f069e17 0x28b443c8ab509f2 0x20ec3f1849b121a 0x23bc781808f011a)) (q (w 0x1c2c38986bf0e6a 0x166c72f4f03871e 0x1934328883d1072 0x8c456d88371792) (w 0x2d2a72fc24b0ce6 0x3b342c68b010a06 0x219c32881f510c6 0xaf47188351069a))) (q (q (w 0x1c0c385838d0626 0x4f40c486c10d7e 0xc4e33987ef10be 0x20da431cadb0311) (w 0x39943f54b4b9cca 0x3c362068b4a9e0f 0x92c35f8747156a 0x2c52787c49b04ae)) (q (w 0x10345f78ab5061a 0x3ec09e8f071b86 0x20f4787818b0312 0xc4c24d86c70c9a) (w 0x95c12682511cbe 0x3bfc0c78f030496 0x20c43fb81131022 0x26ec77982d9009e)))))) (q (q (q (q (q (w 0x3ae2189c51d097e 0x26ee3528bc30e16 0x2f0e2cd841b1b81 0x2ac408e87290c89) (w 0x1ca619382f305e2 0xc4e41086890625 0x30b26b7cd6f1a11 0x166c2c68e651602)) (q (w 0x194c3384dc18ce6 0x1ffc6d787b505ba 0x31a216ec68918e2 0x33fc0f2848f005e) (w 0x354c472864105ee 0x12cc16e8107064e 0x21b446442dd8fee 0x20ec6d787b5131a))) (q (q (w 0x26363448c710ffe 0x69c72fc2fb05ed 0x243c385823b067e 0x232412a86c50d7e) (w 0x1a246388daf0f6a 0x204416e898d020e 0xb76189804f0fee 0x1c141c7823106a5)) (q (w 0xfcc515433f8e26 0x149429184530176 0x23bc0b5816d10fa 0x13cc19f86bb0d42) (w 0x36bc6dc87e30ca6 0x1a2428d808f011a 0x36bc3298c0e8177 0x204405d8dbb0d42)))) (q (q (q (w 0xc4c28d804f0fee 0x354a027c2dd031e 0x208205dc2fb1df6 0x1574322404f809e) (w 0x20fc07e880282d7 0x9543448c2285bb 0x19244dd43138116 0x20f474c82af1072)) (q (w 0x564344832706e2 0x10b2229c7f704aa 0x20dc20686331d22 0x145c55a82fb0646) (w 0x20ec1b8849b0f1e 0x3b143a9878d08a6 0x31c43da8159184e 0x1fdc339851d1062))) (q (q (w 0xc9c189442d8d12 0x3a3c5c944538fee 0x126c55a841509fa 0x1d4c229883b0112) (w 0x1ed43f182551d8a 0x10b470a883118e2 0x3742044c6890fee 0xcb40d2442d922a)) (q (w 0x3141188b0488a7 0x392437486fb029e 0xd0c3448671159e 0x1302118c08d011e) (w 0x272c38544c1898a 0x3a3c5398137071e 0x131612b80fd0d12 0x1aee344842d0721))))) (q (q (q (q (w 0x131a3c7c6591225 0x1d4c3a388b30e6a 0x131c2608522898f 0x2fbc71782e28983) (w 0x251c1f584cc898f 0x2456277879f0f3a 0x191425b8a811799 0x26362ae86731c46)) (q (w 0x8c438a8b47071d 0x3f434486730ce2 0x2bc20182149377 0x19040f58613016e) (w 0x301463e42158c8a 0x139c0588425081a 0x2d445a083df00fe 0x10c10a8495096e))) (q (q (w 0x192441c836d034a 0x59c25f82fb1376 0x21441e815906d2 0x19c476782308807) (w 0x20da118c0fd0d12 0x103420c824b1c2e 0x1fc05880af071a 0x694021821516a2)) (q (w 0x192441c836d1be2 0x1a2404284030462 0x20f41b48167097e 0x20d40d6855a842b) (w 0x1b4c4c687690a5a 0xbf41808bef0d36 0x20dc126862705f6 0x6b441a423184ae)))) (q (q (q (w 0x20dc11887a71ba2 0x20e41c7824b04ae 0x192434e875f0e16 0x2e9c4af86c30d7e) (w 0x3f4344883d042a 0x8561b883691062 0x4dc09d86bd03f5 0xbec17e8eaf07e2)) (q (w 0x189c07e86890ce6 0x29f209dc64909fe 0xa4435f8a73026e 0x4ec1c689f30e16) (w 0x13fc06f86491072 0x1ffc07e8689107a 0x3a3c539413b8fc6 0x8c63ff8689026e))) (q (q (w 0x27a427380071359 0x18fc2a4892907be 0x2eec2b184b716a2 0x69c0d688351cba) (w 0x6947268837098a 0x20c43ff867306de 0x10046f543f186d6 0x2df42d684090b4e)) (q (w 0x100e36a84b716a2 0x95c0d28e4d106d 0xdac1f8823106de 0x22428e82150276) (w 0x1fdc41887ff009e 0x1ffc10a813b1da2 0x1474418804f0fee 0x1a2441889770112)))))))))) (q (q (q (q (q (w 0x10c0ef80ae8277 0x8c66ad8a70842b 0x5821f8c40d0161 0x2112262c005000e) (w 0x169e41f87e51a3a 0x1b322d6c673190d 0x2ac4099812b08ce 0x2ba35ec0370206)) (q (w 0x1b4e6b9807d0436 0xdc5268d331c02 0x69403282148f4f 0xabc59e835f06da) (w 0x69210ac07506d2 0x25de1b48d7303fe 0x7ac452840d0171 0x2636320863f092a))) (q (q (w 0x2f34311846d0269 0x19244bb8043131a 0x2c03a82151072 0x5641b486890f4e) (w 0x6923d3c963107a 0xdc5268d330da6 0x35dc05c46d386d2 0x10c32488a5081a)) (q (w 0x1d410a89771072 0x20ec24d86d30016 0x20c434489630f4e 0x260a10ac83d02b2) (w 0x5641b482150646 0xdbc52a421586e2 0x1af476b83271076 0x2a35ec103149a)))) (q (q (q (w 0x1e9e0ae86d382b6 0x2ba4c1c6731d3d 0x29c4711811f050e 0x1940d086411dae) (w 0xa8c16a835f00be 0x3b6c71f405f8346 0x2ee2032c689055e 0x24a420e863f07c2)) (q (w 0x2c40578d8703d6 0x14c40748d90823f 0x3bdc350898b0316 0xf863448673010a) (w 0x2d445b98b910195 0x1941f0811f00f2 0x20dc0d282570086 0x17c4c18ee506de))) (q (q (w 0x1af44b1800b0f4e 0x4ec28e8831042a 0x17e02787f70112 0x2cf41af81df12d9) (w 0x2e8c6014065855e 0xdac0d2804300ca 0x17c41d8dd306de 0x1a2433989630016)) (q (w 0x20c410a86bd0f4e 0x13c3fb80890276 0x298c41e405f8a3a 0x20ec0d2849b06de) (w 0xbec19383230632 0x20c410a87e300be 0x13c044813b0a3a 0xb2c0d2405f8d12))))) (q (q (q (w 0x2c0461685d880cb 0x11430f864080f3 0x1fea044cd1b16a2 0x50c63340cb8296) (w 0x934128808f011a 0x1e044af8acf0ede 0x1ffc41e80fd0c9a 0x20c434487f71022)) (q (w 0x186c76a411f80be 0x20e209dc6450c82 0x23a432880850806 0x20dc12b868910f2) (w 0xdfc6f881a51c9a 0x1ffc5b4837d01fa 0x13c08f851d1022 0x17c41886890fee))) (q (q (w 0x4cc2058b50823f 0x2c405c8025044a 0x159c3224215806e 0xf86741818284a3) (w 0x10c03f8b510269 0x100e07081a50306 0x19cc2ec82850ba9 0xc9c0448382850b)) (q (w 0xc4e18987b48113 0x125445246bd8fee 0xdc10a8133081a 0x134c26e800b0206) (w 0x1f4193815702a6 0x1fdc72a8836842b 0x3940c144d39022 0x5058a0a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(10,4538290891037950230553),(17,109412682498185),(35,954875282531164297),(39,1004408281698148505),(40,874024357973806524243017670672),(47,67405510514773068648489025),(48,1121530463943147702),(50,134702188298408),(57,1585386924192800856),(60,8892402629995314675856),(68,343046002215761761019454982915115803943057),(72,1697181528371671154694),(76,11678122127),(77,9335146994218279608473),(93,532369530894241101872961626138),(100,7505328437694192634765444486185044),(101,837769592356388891),(110,188188648554790429151388180501),(111,9187055078187324899393),(143,5050872177251402934023236124614721),(147,9298262516566905512115),(156,1071969424813547693),(157,76473745542063684704436396),(167,27202970889757340920266758),(168,102814874558598),(177,119859250954395),(178,3383607),(181,1121528813870317752),(192,8154433759264942268552),(206,222104838832168),(213,1049458024551973016),(217,30829600828698431366184966),(229,1135039063466459306),(234,9187577548526832779416),(235,891425031574052344718489616454),(238,127243279689435022388150280),(253,76169411027718040785748122),(266,2776746345479684552175762950025792258397175930),(268,6715317470896962609180),(280,69520134538887693346373800),(296,1121528812863422633),(304,1842034374364004401),(322,596758433787095266784433242256),(324,72542670448848202592682128),(325,1080969475564880016),(326,6789194545579405934697),(329,17833685210871661313736710),(332,16645005533),(353,62476312257366017395436919340032163912),(366,981902378725490711),(387,1842038771873669164),(389,1441222253865246745),(393,828762946414321711),(394,2064513),(413,1116998273120780440),(414,1116994424628682904),(415,1059715363755811503846897958927),(416,1116998273120706712),(461,220457719136328),(473,8781690634858845749391),(490,8006792252681929171110),(493,104580864826034321277804570),(494,378344155174731786),(496,41875144472762849846561920230465151116),(500,14228717645),(504,5903611203607747166289),(506,138554707230843),(509,5132066180085202666190557692829743),(513,338957794955547872271789967283912499683473),(528,16107839632),(529,117112015749264),(531,255043154365291878823684554758),(534,1445703312900284454),(538,34457559077345613054541842),(547,8966135553199758000274),(553,1121498023584923801),(567,1558314196654506013),(604,1139547061341593814),(608,4722920475657497141270),(609,4722915972057869770774),(610,119857237680263),(611,6287707926264115781526423093952522),(617,1080966176828268609),(638,224306613780509),(640,37480131907821365445066780),(641,1139544312226996437),(642,66196547657538609962229900),(646,8929066404873044705419),(650,138553297944732),(651,193521630511121),(652,70377133736027),(656,409875400215470105),(666,1974494),(681,36573880323514957748928556),(684,7627077366491404415415201427030088),(685,891425031574052344718489354278),(697,74962293218733705947316333),(698,74962256325246109491724454),(714,13577380167729594302541),(716,4132561606655254822952),(723,73148055830957293189120047),(725,75264524673627465488638097),(726,124259780747437),(738,7627057617479473467768582313615416),(739,999917878961135639),(743,15906709713),(744,601711705396560126660692000936),(757,132506319544525),(771,8195009592381048160960178007932968),(772,86749614864631059211829340),(774,8781492448434473541767),(783,1121531011081502901),(810,14610379820359375077434),(814,13577884572536523063344),(824,28992077946),(827,68727597850716),(837,213856219643910),(838,39549218670828435062730467063766638614),(839,576527826472550442),(840,218254266155014),(841,2176950012070290743302),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,4722875449006535221296),(848,3514655),(849,3547451),(850,27717009530),(852,7674638246272312606736),(853,9298276039463032750258),(854,3547409),(855,37783396483989687744757812),(856,3449113),(857,3514649),(858,3547417),(859,8781438404139701903502),(860,3416349),(861,3210026233591258021926),(862,828762948428234817),(863,3383583),(867,837755301188812814),(868,70374851567638),(869,963856087936098331),(870,116560246309013),(871,216059672625224),(872,213310893555784),(873,986391133134340230),(874,1139547611231617208),(875,132506319167658),(876,3186987),(877,3252579),(880,1445681871819456550),(882,20335034490),(884,3547439),(885,34456378341592113233592338),(886,194069641224206),(888,3055923),(889,1589801458478759958),(890,1400645325454360590),(891,1400676665629884454),(893,3547447),(894,10589566141765291868247),(895,106114953126063),(896,3383611),(897,3416379),(899,113643749955257344559865881),(900,1441220604597829680),(906,3547457),(907,106114416181405),(908,3099395317538511470598),(909,3318099),(910,222656742391880),(911,8389353560),(912,8389353552),(913,224306009833544),(916,75264524425910794151272601),(917,342314804574240774),(918,3187027),(920,837771247530205330),(922,3383639),(923,3449175),(924,3514711),(926,3383643),(927,10588980588047464284186),(928,3514715),(929,1085473625417711761),(930,1035923583082487945),(935,4722875446808048959536),(936,824256598411174023),(938,8892402621749313249456),(939,1035943925054292115),(942,3383655),(943,3449191),(944,1414193508872806426),(949,9187550532427432255689),(950,102816284008475),(951,70376931991608),(953,3088753),(954,316949224232551298954036707375),(955,38690127697123120131727374),(958,3416435),(959,3449203),(960,68723839295536),(961,16443080872),(962,238052857880624),(964,4722911482202406191160),(965,34456525915544701768908806),(967,37783470306985982367899704),(968,133605831188693),(969,8458366497383761163950502485647386),(971,4722929499901061202008),(972,16175128798),(973,1842129483595890698),(974,70376932212816),(975,27918336122),(976,28186771578),(977,28455207034),(978,4722915970408535080982),(979,120409073868934),(982,8855301942176215605295),(999,117659959230487),(1017,9187564047073396785321),(1018,14832836817),(1024,8486186851289478258711),(1068,9150620988537844391975),(1073,157242646298638),(1076,1360113478899417105),(1077,1445712661903589414),(1078,2629919),(1079,21542158358),(1080,1040437629077037231),(1081,2941231),(1082,1117019161626460249),(1083,8486186887577791701081),(1084,70376931991600),(1085,1117024659184681049),(1086,157236270161942),(1087,1589841041568497712),(1088,1292603466162044976),(1089,3449209),(1090,3088705),(1091,11843386222602074521656),(1092,1117012018828288152),(1093,133606233923782),(1094,119311441690777),(1095,3383599),(1096,4464621029225822355481),(1097,4722911482202137690168),(1098,13872496542763753201752),(1099,1035947773545725979),(1100,2892063),(1101,23689609230),(1102,1135028616293875868),(1103,1116992773347090489),(1104,4722915988552423243832),(1105,23690477690),(1106,70376932180048),(1107,3481959),(1108,824256599686439062),(1109,4501550553319300980824),(1110,100615380738099),(1111,9150679567226287751366),(1112,119311240405195),(1113,3547423),(1114,1071959527396786318),(1115,11142297321521979711530),(1116,828762948495417479),(1117,9335147008512400974026),(1118,11806492730053185962031),(1119,1080983767806247005),(1120,28723642490),(1121,1292558934397468686),(1122,10552366373102573477917),(1123,8191322754810400415879),(1124,157236270161934),(1125,8191345281055142830219),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,1135043461982617785),(1129,109962371203209),(1130,999917328803635350),(1131,72846562326922064265871494),(1132,129754184671371),(1133,132502896615563),(1134,157233853964302),(1135,837771247731761298),(1136,2629947),(1137,139104396050640),(1138,1121523864993988761),(1139,1139547611231568050),(1140,576496489652731918),(1141,86319984803898),(1142,106115288629401),(1143,3514721),(1144,2892097),(1145,562999986569617456),(1146,1085473625417785504),(1147,157788509274192),(1148,3121473),(1149,120407060603014),(1150,38690127647603318124593178),(1151,1135026965348048954),(1152,1562816144866623514),(1153,1292600167224393754),(1154,4612208486017445404701),(1155,3099395317540793450536),(1156,8781690611216795689130),(1157,1094495120471548102),(1158,50583440990256),(1159,3481903),(1160,1445681871819423758),(1161,544999332492353592),(1162,576527828620255258),(1163,38688024552122086167093270),(1164,126042102344548467646095419),(1165,1544765462205054998),(1166,1292563883072208918),(1167,396364601467518990),(1168,396364600662245398),(1169,391843957598208026),(1170,1292563332980850710),(1171,1040432131183337622),(1172,139103053766856),(1173,1117010367546597430),(1174,2892119),(1175,3416445),(1176,1121530462063755417),(1177,576496489585623057),(1178,14020102025498824958044),(1179,869296444988956825),(1180,9187573042176412975271),(1181,1589797059895279630),(1182,8191340775807120490643),(1183,1071959527463968934),(1184,129755929600175),(1185,133606502359210),(1186,4722659243236857790478),(1187,3416411),(1188,136352327803005),(1189,1139547611231748312),(1190,9335137999662871871633),(1191,16644571265),(1192,1040432130981970062),(1193,1116998270905163831),(1194,8781492448434473517195),(1195,13208413754460270542886),(1196,4722659247634971279374),(1197,216198623187353614),(1198,74962293218737005958398120),(1199,70376931639310),(1200,16644964481),(1201,842274297670213779),(1202,1085498366644265136),(1203,3481969),(1204,15973564589),(1205,1135039063399211180),(1207,19261243457),(1208,8486484158686758821927),(1209,1135009373095297180),(1210,15200693644016407478328),(1211,6899906534668695191691),(1212,134154512908402),(1213,1918659564040838266886),(1214,977380085656101010),(1215,4722659243236857823246),(1216,824250001340702771),(1218,138550948733084),(1219,13208332681418425950255),(1220,130857051578507),(1221,130857051480203),(1223,139104396001450),(1224,139102985822317),(1225,1071952929722843179),(1226,1071952928111419431),(1227,576509136183934990),(1228,139104597450972),(1229,9335052420824927125704),(1230,8191340775256492564627),(1231,1117027414004408500),(1232,34154552728568326877552662),(1233,106691024391288892244066329),(1234,8191345281055680061587),(1235,139104060407989),(1236,130853629173902),(1237,226513958994012),(1238,1103514963975757970),(1239,55012618834602977764950150),(1240,11437445227251558137903),(1241,1085498367650955313),(1242,139103053611165),(1243,138554706436213),(1244,7416487435123968778406),(1246,8855301948225745174700),(1247,64684320575451787437424774),(1248,1094495120404332698),(1249,67103316034420703403098247),(1250,8191349782456284315798),(1251,121510196502728),(1252,113643749955257344492765209),(1254,9187577558973267247304),(1255,1035929630799093894),(1256,69519986937908557633470598),(1257,8486326530506415587462),(1258,106115221422129),(1259,106115020226720),(1260,15200693646216638857308),(1261,69955552220664109067963232467118645286),(1262,1094477526070509718),(1263,1094477526070542490),(1264,106115221528736),(1265,139104395927756),(1266,8781474434036165386382),(1267,16913006721),(1268,119311374540934),(1269,1099011914909311159),(1270,8966117539351138853014),(1271,1139532766213939354),(1272,23287824506),(1273,4538191806898345754646),(1274,1585334694974251033),(1275,1121530462063894697),(1276,136905573990569),(1277,999917328870744214),(1278,8154384215269987958920),(1279,396364601467551766),(1280,118209782145162),(1281,157788509274200),(1282,576511335744094230),(1283,999919527894032538),(1284,98416760938634),(1285,157236001456153),(1286,1094498968359362743),(1287,828762948898046099),(1288,157788509241424),(1289,563016481593032760),(1290,70376932212824),(1291,4722915972607826870298),(1292,68725584314442),(1293,134156727935186),(1294,139104597278893),(1295,20871036942),(1296,391843957598208014),(1297,15906275496),(1298,175930249584696),(1299,8892402629997260972201),(1300,9187564047074940551344),(1302,157234122432534),(1303,47833453641753),(1304,515043509127709532471063355532),(1305,1558314196654440474),(1306,1139541562776838349),(1307,194069640986649),(1308,576509136183967766),(1309,61057026490673648194666635),(1310,1094477526070411403),(1311,869295894494970001),(1312,14967029851),(1313,1035925232752582790),(1314,102816418168989),(1315,1892574),(1316,69521204589670402100478086),(1317,576529479968161821),(1318,100616656593031),(1319,119861331779735),(1320,4722929499901061333084),(1321,19194404886),(1323,193528073289820),(1324,1094477525802115206),(1325,56221766037669437796352171),(1326,576527826472550426),(1327,4722915954463133220890),(1328,8486502191785355919560),(1329,4722929481205940682781),(1330,4722915952814201389078),(1331,999917878962176135),(1332,1396163716999209010),(1333,1950088878576943126),(1334,23689641998),(1335,623996742240588306150480822446),(1336,8486331036855090659496),(1337,157236001693722),(1338,824256049930616982),(1339,4722780862419714064406),(1340,869295345343209638),(1341,9187550532427432263849),(1343,1121529913046130869),(1344,8966189604093008986312),(1345,8781695141208057913558),(1346,1121530463808970968),(1347,1139547611231781084),(1348,75264598406563314047271062),(1349,616567590035877197583085789335),(1350,1080992019110232231),(1351,1121529911972389045),(1352,1558296054712582203),(1353,999920078253867213),(1354,98417969029258),(1355,9298276039463033012434),(1356,9335052420824927150280),(1357,544999333566283856),(1358,1121528814004240556),(1359,72241693543703085688987858),(1360,999919527893885067),(1361,9150670557827942711496),(1362,1071986468854644940),(1363,74055192953587272416641224),(1364,1121528814205984976),(1365,576527830096773137),(1366,544999332492353561),(1367,11806425149669825175577),(1368,101167352135815),(1369,1121530462130938039),(1370,193519952724033),(1371,9003105606939157643476),(1372,76171477315273469722001586),(1373,195164521971718),(1374,576527826875252784),(1375,8781474434036165427342),(1376,36574175471422335386845231),(1377,596759038729620380977033912376),(1378,106114617417881),(1379,134156726722611),(1380,549474892358483993),(1381,846818090371742449085144326166),(1382,396364601467551769),(1383,70376931672086),(1384,238052857880632),(1385,576529479565541467),(1386,16912179280),(1387,136902151184556),(1388,1121530463204548777),(1389,12483526683),(1390,8781442908838840983698),(1391,101167351095319),(1392,9335137999664281501900),(1393,37783101318056363772248104),(1394,9335174027361318961352),(1395,1032515441575166157706788298778),(1396,999917878961684563),(1397,75264524642108318028071063),(1398,940909693458982192140556124252),(1399,1094504467327066330),(1400,9335169527061703000269),(1401,999917328870269063),(1402,1071986468854669517),(1403,235853834813520),(1404,235304079220827),(1405,576527830096551983),(1406,119305602547804),(1407,4908912643605202259445476209877192),(1408,1085498367919333552),(1409,128107668996300),(1411,1139544311555875029),(1412,1139544311891157173),(1413,1040432681274646678),(1414,846853145309220565352855535686),(1415,16175030487),(1416,176480206946392),(1417,66526628028441),(1418,194072392769592),(1419,999920078253678731),(1420,990912328639144075),(1421,534854176828931903333271257224),(1422,1071983720075436198),(1423,29058351118),(1424,1585337445967921181),(1425,73146875099735434166681735),(1426,8523395679932774531207),(1427,8929066404872709161106),(1428,8191327264457543041159),(1429,576511335207223318),(1430,139104395927753),(1431,1094495120403939467),(1432,1139544311555645621),(1433,63475173277808086433841299),(1434,4722929499901396746305),(1435,13651694112460438921266),(1436,13651540972480922288243),(1437,227057742012475),(1438,1094477526137757862),(1439,175934276632641),(1440,121510733349021),(1441,71939646596776408078729384),(1442,8929061901822569136274),(1444,1049439880529387670),(1445,139102180999280),(1446,132505379938449),(1447,136903762043084),(1448,136903761952921),(1449,1121502421899804825),(1450,76171514204260216671240372),(1451,139104127451336),(1452,1121523865061171353),(1453,8966117539901095518355),(1454,626472924366146514227314466984),(1455,1139534965237194939),(1456,15973703895),(1457,133056746307754),(1458,9335142494467345981627),(1459,842273746773524627),(1461,1121529912375042229),(1462,972895730300797011),(1463,16443654365),(1464,1121523865061089449),(1465,1121523315305275561),(1466,1121523865061040297),(1467,1139547611097399465),(1468,119311374540951),(1469,71939646596776410830545111),(1470,9335174031210750632136),(1471,157233853972505),(1472,9335174031209609765079),(1473,53199119357155448965939336),(1474,1121529911972421813),(1475,73450729886136926427529384),(1476,1121529913381937353),(1477,104576584816600607742943247),(1478,76473745663680668939780273),(1479,9187564047075007463600),(1480,9335174029561080512725),(1482,8191340768109532520602),(1483,7121271971550816567440),(1484,1711436585998639196),(1485,3173218324833016274950),(1486,139101174333608),(1487,16980123816),(1488,995415378108162204),(1489,102815814008966),(1490,93696068076206599713513494),(1491,157236001693710),(1492,121510599155912),(1493,4722780864068108902429),(1494,1094495118525128843),(1495,8966117537701804040339),(1496,1121529913046393045),(1497,102266796662930),(1498,1085497268072095913),(1499,1094477525197996179),(1501,1121523315305160857),(1502,38690127778219801946103864),(1503,4722875446808048697361),(1504,12618090910408166268950),(1505,9335147008512333848721),(1506,1139547609419415733),(1507,252231819058159630),(1508,576527826472484890),(1509,1121523315305357481),(1510,1135041812513890484),(1511,623997044361371742119478616244),(1512,136904768422069),(1513,12765561280206010277917),(1514,116009685147786),(1515,1071986467243679883),(1516,562998336295403549),(1517,1139547609419391129),(1518,819738703186042934),(1519,102816284008602),(1520,1116992769119141913),(1521,837769594638655542),(1522,1071980967940710539),(1523,1071953480082661515),(1524,1085498363825234059),(1525,224854087524358),(1526,1441220608355999797),(1527,1747432393037717551),(1528,222657211752454),(1529,1819489987075645487),(1530,102816485294234),(1531,133605831155925),(1532,8781442908838773792903),(1533,5132066197314388145828752105226393),(1534,1094501717608415436),(1535,8892402596458196713614),(1536,981904030141407378),(1538,188572150399041),(1539,8781695141208057569449),(1540,1071980970759241866),(1541,869291496448458905),(1542,869287647553724561),(1543,28723593281),(1544,12953387165),(1545,1049465169229701263),(1546,1121529913046163637),(1547,1040428282691272873),(1548,106115422847144),(1549,12953542824),(1550,824242854582960266),(1551,157236269916174),(1552,76473524208164645633589402),(1554,1121523865061097589),(1556,8191327264457341853834),(1557,1117025214175502509),(1558,114912589840528),(1559,8191340776356541169818),(1560,1135012671227527324),(1561,1135012671227568284),(1562,98416425255046),(1563,8966135548799832473746),(1564,8486502191235264069775),(1565,8486502191235264069766),(1566,1094498968963571890),(1567,73450582456316567458594962),(1568,102265051635847),(1569,1040432681274695830),(1570,71939609680754869359984774),(1571,589329282504820461436558229638),(1572,1135039063399309484),(1573,599232499111764944048062873734),(1574,164380478373928),(1575,15385134060407697850418),(1576,4722915948415617941542),(1577,11437499272096421175334),(1578,1049460773398061206),(1579,8338928240844275531930),(1580,138554573168844),(1581,1071983720074961031),(1582,113643749973274493660758072),(1583,4908892835657731691631724427624587),(1584,113643491678320666228744217),(1585,1089992620221554834),(1586,1360178899908419626),(1588,8597079050343285055622),(1589,1139547611231699126),(1590,139100771745960),(1591,130857051988138),(1592,9664061455),(1593,16913219672),(1594,576527826203910158),(1595,105560699969583),(1596,7674638245172531814415),(1597,1080966175620202523),(1598,1540279456911474743),(1599,11437765008663691845682),(1600,12013895848),(1601,124258371346602),(1602,130857051725994),(1604,9298240007917234692266),(1605,824256600088977543),(1606,9298276039463032791218),(1607,1085464278964977830),(1608,102816283992218),(1609,8966189603542111928454),(1610,1094505566838505638),(1611,1094505566905884838),(1612,1071958427885191337),(1613,1860043827621675046),(1614,995415378779332754),(1615,9335169526511208620205),(1616,1139541562776576173),(1617,139103388950701),(1618,16107307089),(1619,138548934844507),(1620,1117012564556595289),(1621,4464621029224211488785),(1622,837755298839748666),(1623,139104396050608),(1624,73450730043779953600913542),(1625,968374537145409671),(1626,1017933375103950986),(1627,127558852591782),(1628,138553096110173),(1629,435806883542358030672054009992),(1630,8781483441785578791054),(1631,102816082608270),(1632,1071980969685639343),(1633,1121530462130831532),(1634,1071959528067948713),(1635,1121502421899878560),(1636,67103352950441142543122578),(1637,1071953480082710663),(1638,1004399485672153223),(1639,71939314343690258917744806),(1640,132506319184045),(1641,9187577558973266985127),(1642,623997044361407791257462669479),(1643,14020088513050675388524),(1644,111225898316026438285582384),(1645,111225640025577860217970735),(1646,134705611301043),(1647,139104395952309),(1648,1121528814205984944),(1649,132506990543024),(1650,132506990485680),(1651,67076384030785),(1652,8228225256203448934566),(1653,73450729872625577655386280),(1654,8191345281055680061597),(1655,133606166700233),(1656,233104854622267),(1657,1121524415823773900),(1658,16913465473),(1659,1117024664621293736),(1660,1121523865061171383),(1661,136353804386393),(1662,117657945710681),(1663,134704335896755),(1664,14362542169),(1665,8597218688323234226386),(1666,1818799),(1667,1071953480082833547),(1668,8929061902373466046630),(1669,65289927187896921448718471),(1670,1071984816164249742),(1671,9187478466036227449016),(1672,1044952773643403353),(1673,9298158927726081425501),(1674,954869236089905301),(1675,132504104632497),(1676,106114953126033),(1678,576523980329312285),(1679,119311374590104),(1680,175930249584688),(1681,21475369016),(1682,999919524135018579),(1683,134705812177063),(1684,119860794843274),(1685,106115288719532),(1686,599232499111751435999570624679),(1687,69521425955105635021537414),(1688,8781442908838572458118),(1689,101167351849095),(1690,75264635363083714307678375),(1691,75264635363083714307678358),(1692,1071953480082890918),(1693,9298276032309361516649),(1694,8781713152855103619244),(1695,73146875104243433854083241),(1696,9298240007917234651306),(1697,9150675058121249792105),(1698,9298249001915302977622),(1699,9039904513996642492566),(1700,981870491076845706),(1701,819740354534367366),(1702,1085464278965002406),(1703,1067447680156934282),(1704,8228225254555254980759),(1705,968375087236792473),(1706,8892402627797902033067),(1707,76171477315281164759933111),(1708,73450729886136926427553966),(1709,842273747646120104),(1710,1135041812513841332),(1711,9298249016208954138736),(1712,113643749955257346237980728),(1713,8966117539351138852999),(1714,9335174031209408135340),(1715,1841985993033531402),(1716,8191345281055143190685),(1717,1585337445162647569),(1718,1090001967546941610),(1719,73148387746265227249221801),(1720,1360178899841269774),(1721,6899906535768945041562),(1722,626472924476619782295688445969),(1723,97315369992257),(1724,842270998262898835),(1725,842274297670353043),(1726,1094477526137757831),(1727,6899911046515666509959),(1728,1117012018828206232),(1729,1089992619617501354),(1730,986391133134405766),(1731,136903225057464),(1732,9298262511619103187123),(1733,8781474434036232470663),(1734,1017916331868340363),(1735,968375087236792467),(1736,8523238036351483216022),(1737,73448811159008440918695962),(1738,13208413754460270772262),(1739,5111783787408689352836095596200105),(1740,1040437629345456297),(1741,71939166783244619765596315),(1742,9298280542513306992820),(1743,136901614297260),(1744,76171366630310925731004551),(1745,616567892008974100318041473176),(1746,38688024556625686398550030),(1747,824254950418882710),(1748,12416549031),(1749,100617260728470),(1750,869296445190471852),(1751,14967038042),(1752,8892199934474763706503),(1753,344407131987666802739921538663809378902064),(1754,126456051392551),(1755,139104932995265),(1756,119857236893723),(1757,1288149350664855566),(1758,139101174399144),(1759,1139547611231748280),(1760,9335137991414588457104),(1761,213858971246598),(1762,563017031751434269),(1763,67078330187856),(1764,837755298705260571),(1765,963872585039691799),(1766,1094495120403939478),(1767,1094502817254269129),(1768,1396163716999208998),(1770,8781447412438468468878),(1771,9335142503264177053869),(1772,1441222257086570543),(1773,1085498366778515626),(1774,1441222253865263129),(1775,6899911046515666370695),(1776,1135039063398908045),(1777,1121502422369714342),(1778,118207768879242),(1779,4722659247634904170513),(1780,837769598330101899),(1781,4868293345967603203088656224075916),(1782,4722915988549000421424),(1783,1121498024121827481),(1784,136901614207129),(1785,1099011913835569335),(1786,9150373284511226986587),(1787,981890280272298048),(1788,157233317101585),(1789,1288079525166833681),(1790,1094505566838562986),(1791,222659493994568),(1793,91284893901607603404111910),(1794,224308761436232),(1795,1071980970826350731),(1796,9298276039463032807607),(1797,1040432681274515591),(1798,6863017558368784269427),(1799,614090803816416128956676489358),(1800,120410147537030),(1801,9335156016812308357286),(1804,8966117539901095764115),(1805,4612104892776360001542),(1806,963856090553622614),(1807,1099011914439475347),(1808,76171255940829387741823146),(1809,1121530463808970936),(1810,68723839295544),(1811,1085466478122492072),(1812,1071953480082833423),(1813,16175055023),(1814,1121529912375124149),(1815,213858702778378),(1816,68723436568605),(1817,562999986569568278),(1818,101716839465128),(1819,76473745654661921725685874),(1820,16979919005),(1821,1139543212379472041),(1822,1139547610828972185),(1824,27716173838),(1825,176475307458585),(1826,1860057018808033302),(1827,1558295504352665629),(1828,8187813936),(1829,1121523864255791257),(1831,1139543209292456105),(1832,1878064270491967514),(1833,1572993),(1834,563012080190840879),(1835,8892402621749917253808),(1836,14020102025499227619419),(1837,8187813944),(1838,1139547611231740086),(1839,100616455241785),(1840,222654258888719),(1841,950361788171845811),(1842,139104395854000),(1843,1071986467243679917),(1844,37782363281649782474809391),(1845,130855441146029),(1846,8781690611767021273263),(1847,623997044361407791257462661287),(1848,76473745654671270393635016),(1849,824242854582894726),(1850,65288783422201560281809041),(1851,194076218490945),(1852,23112771381190381162670631512511995754610401075215),(1853,133606502359213),(1854,12282405030),(1855,8892402629994106716329),(1856,73146875104243433854066857),(1858,1135043460169924701),(1859,1080983767806246939),(1860,157242377297934),(1861,16643727447),(1862,71939314343690258917744775),(1865,14967070806),(1866,211692274780913678),(1867,770141377353924622),(1869,1099011912292032595),(1870,14020102025498824769627),(1872,1711438235534524507),(1873,1819486138248028170),(1874,508957341333856303),(1875,12214525975),(1876,14905261976872869568559),(1877,16241369211),(1878,1071979321558933659),(1880,9298280511721880682561),(1881,4722915972055654850589),(1882,9187564047072390217897),(1883,9187564047071786115217),(1885,9187451442788792991913),(1886,136905372786861),(1887,576510785988304918),(1888,1117024656500138071),(1889,9187550532425552830630),(1891,16912711773),(1892,12987642871347533578327),(1893,102816485367922),(1894,1139547061072363632),(1897,136343804387383),(1899,6899906536868456636566),(1900,9335174031209408192665),(1902,9187564045974891733137),(1903,9334894775042934227058),(1904,139100771680424),(1905,16980074664),(1907,134702188167317),(1908,9150404794861318774800),(1909,1071986468384489611),(1910,73148867505710934919086127),(1911,1062972122304168075),(1912,238050374557710),(1914,1135026961119920187),(1916,41375953785297323068401357955554238493),(1917,806214710231261210),(1918,1139544860908748968),(1920,73148535320217816925634729),(1921,5030423857686818337234993824530479),(1922,6937420966373134871370592548429897),(1924,4722929482855208149039),(1925,138542827659312),(1926,139100032991313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141411085ab09a5 0x1a24339807d042a 0x4aa10ac8110c9a 0x293401b81a501c6) (w 0x55c0a9800b0206 0x224284807f07c2 0x147441e86bd042a 0x47c193805f009e)) (q (w 0x2d445ed813a8113 0x79468440e3864e 0x69409dc6450daa 0xae40f28dbe842b) (w 0x60c08c82f305ee 0x694526800b00f6 0x100c2878327042a 0x4660a9800a80f7))) (q (q (w 0x69452688fb00f5 0xdfc071831306fa 0x13c044851d0a16 0x47c193805f0fee) (w 0x2260f182f680f7 0xfea071c6891d61 0x20c43fb80e30d12 0x20da08fc07b00be)) (q (w 0x39e436386511c6e 0x14744088db304ae 0x1ec08f832701c6 0x1ee02f86890fee) (w 0x20f2071c6531de9 0x222c41a411f8c9a 0x22541d2854d0307 0x113c22a84730c5a)))) (q (q (q (w 0xfbc24d84130a02 0x6941408284842b 0x20dc5a5859b19be 0xdfc55a840d042a) (w 0x20e439a888311de 0x1944385870f0e26 0x142c43c838f121a 0x59c3c0849b1e16)) (q (w 0x1fdc25f86891e06 0xeec3028b0c842b 0x164c38d8dff0cbe 0x13dc18685d917e6) (w 0x1dbc39c8795081a 0x303c35288a5166a 0x126c34486730c9a 0x3c3445243138496))) (q (q (w 0x95c125849b0d12 0x20e45e18b4a87c3 0xc4c41e83e10ca2 0x92c25f88370f6a) (w 0x20ec10a825504ae 0x20c403d851d1022 0x20e202fc7f700be 0x192c327883d1db2)) (q (w 0x1a2427880de80f7 0x8561b8883c81bf 0x1ffc75987e301be 0x36bc03d86890fee) (w 0x25da03dc05f0966 0x3b9c06fc00b02aa 0x239432081e50042 0xbcc099812f12c6))))) (q (q (q (q (w 0x1ec083832705ee 0x1ee02f84b3009e 0xf9c24780050769 0xf86439823c8627) (w 0x396a03dc07b1075 0x1c41f843fb860a 0x13cc0b680430a4a 0xdac3f181a5027e)) (q (w 0x214638837106de 0x1ae41fd864b107a 0xe4438988ef0e1a 0x1f8a038c689060a) (w 0x1afc0388c1f06e2 0xc1434483910e16 0x1c61fd864b107a 0x20d41c681ad10d5))) (q (q (w 0x2a942a685290a5e 0x1ed420c859b195e 0x95c12a8b4b106e 0x20f441c80710496) (w 0xc141fd864b0c9e 0x20f2038c6890ce6 0x36bc325864f1dbe 0x13c410a43f1820e)) (q (w 0x30c68e84cb0fc6 0x2fc434b8839159e 0xc346a98bf3055e 0x303c3b7874105f6) (w 0x2341f88daf0d12 0x5240fc4403811e 0x1b642018189047a 0xc3417b8bef034e)))) (q (q (q (w 0x1a84374876f05f6 0x39241268c0f0ce2 0x1c43ff810707e2 0xd0c28d86891b5e) (w 0xfc6372823c80e3 0x1fdc027807100f5 0x31a4247407180be 0x4cc67f81e50042)) (q (w 0x23946a9864105ee 0x25bc464407b864e 0xe3c754838c8807 0x1a9407a870b1cc2) (w 0x1a2419f86a110fa 0x194c201814b0ca6 0x36bc3fb88110ffe 0x204219fc05f00e2))) (q (q (w 0x12cc03d44038ca6 0xa9c6a9407b820e 0x1ec41d44198632 0x1c402f804f067e) (w 0x1ffc182876e809f 0x100c6d7407b8d12 0x253203dc07b067f 0x2ec3b744038ce6)) (q (w 0x36bc408814b0d12 0x17c038804f00f6 0x1ee3298dae809f 0x17c038833f009d) (w 0x17e1918b0a809f 0x3c22038c6f505c9 0x1a1c57d40bb8cfa 0x16442fc84e6867f)))))) (q (q (q (q (q (w 0xbdc1788c3507ca 0x362432044d38ce6 0x7bc0f085468a0b 0xa6c52e45ab8ce6) (w 0x1af6021812a8cfb 0x30221d9c6730765 0x101c05846c78ce6 0x94619a8250880f)) (q (w 0x1b6619686150c81 0x1b96430864b1099 0x1ffa10cc2190fdd 0x19cc75b46f59da6) (w 0x13b627687228e37 0x34f23a2c1e30e89 0x21ae339858b043a 0x21ce2fd8e630bf9))) (q (q (w 0x1f82044c0890265 0x2e4475d48eb91d6 0x25b614882e4929b 0x139a4b7c6150c7d) (w 0x29646374977884a 0x1a6448a87229307 0x2636046808f030a 0x11da4ddc5f50c7d)) (q (w 0x1f82213c475084e 0xac400549cb89e6 0x13e02788209457 0x7ac52ac21b0349) (w 0x654638886294fb 0x2bee33888b30322 0x2eaa582c3630349 0x3a244184b0b89e6)))) (q (q (q (w 0x19c445988330a36 0x9fc5cf4b0d98e2 0x2e7a5b4c399168f 0x2da65b48b93865e) (w 0x23de27988f7183d 0x2eae16382d50bf9 0x2ee6243847b025d 0x21825e1cc1f1065)) (q (w 0x207a601c6850cf6 0x15cc3314c099192 0x1e743ca840d107a 0x354a2b9c6730d4a) (w 0x1d0a58dc1071636 0x2bdc3734743832a 0x308e083883095ef 0x309e41b82590f69))) (q (q (w 0x257a633c27f1821 0x3bc43f14c698c9a 0x321e6388671161a 0x1ddc41c85d11069) (w 0x38c433d864d0536 0x20443ff883d0fc6 0x9fc633824b0fee 0x1fdc3a18c710732)) (q (w 0x19f22e8c04f16d2 0x34641cc467d8ca2 0x13c68cc37518cf 0x36ce72886c09a37) (w 0x31ec6df818910ba 0x1a144b08819100e 0x36fc74585269ba7 0x1afc41c88310e8e))))) (q (q (q (q (w 0x23dc0c4867d1b5e 0x20443ff87e315b6 0x329463881eb1ba6 0x17441cc8d1b0512) (w 0x346e027837b0fee 0x2e9a071c0e311fd 0xdcc0d28c0d18e2 0x23043508a2d0fc6)) (q (w 0x1a8c48c48ff81fa 0x20e432686710f3e 0x20c46d7814b0cfa 0x1ffc41e864d11fe) (w 0xe641108c031022 0x346c02787f70ba2 0x1a42f984e68ba3 0x107c106899915e2))) (q (q (w 0x2c042c3821d1252 0x36dc3398dc11cca 0xe54034c59b10d6 0x2c340a58bc891ff) (w 0x23dc3ef4af18ca6 0x37ea578cc7115e2 0x20743e088591186 0x157c4198af10d02)) (q (w 0x39940fa840d173e 0x36dc6388dc1195e 0x23fe3fb88ff072a 0x19cc2cf807912d1) (w 0x2bc608f881080f3 0x346e28e84bf161a 0x346c28d80e3190d 0x23fc3fb81950322)))) (q (q (q (w 0x13c2e88191032a 0x6540c888ff062a 0x20ea47fc04f0ba2 0x96441c849b1aea) (w 0x1ed432880fd1472 0x20443ff8b4b15b6 0x1fdc0c8883115f6 0x65447f8ca50842)) (q (w 0x32b25a5c04f0ba2 0x1e7435088331b76 0x2f0c3ef4c879182 0x194c4194bc39b76) (w 0x1f7c47b88149a37 0x2d2c28d8c8700f6 0x32943fb8c710322 0x13c2e8819511fe))) (q (q (w 0x1b5471e8bfa80f7 0x1d841a9885d03ea 0x31ec0c486c10e06 0x1a144b08819100e) (w 0xde41ba807b0cde 0x17440ca8c710322 0x1ee47f804f0fee 0x20da5a5c51b190d)) (q (w 0x13a2e5c5930b96 0x1a1441b4bfb872a 0x17445fd807a990f 0x147425f8b0c80f7) (w 0x32945788c711696 0x64447f807b1806 0x13c3fb85d1032a 0x69410e8dc080f7))))))) (q (q (q (q (q (q (w 0xcbc5b48195072e 0xca449b43978652 0x2b6c33e88388ba3 0x257429788110ffe) (w 0x25cc2cf821d0dae 0x19cc19783330ba2 0x194432688648ba3 0x23fe324881a90cb)) (q (w 0x174249bc865103e 0x1ec1cb833319ea 0x1ec1948d17009e 0x11420e4397809e) (w 0x174605a80af07ee 0x14c426c839f1571 0xfdc65b83e7083a 0xa415a80b919ee))) (q (q (w 0x2740038027003a 0x25a443585d100ce 0x2e7c0d28229044e 0xca41978673032a) (w 0x13c03d8333072e 0x13c5c9807a8ba3 0x20f46e287e292e7 0xddc6528af11076)) (q (w 0xcbc2e88973034a 0x1ec19983970652 0x346c4084397809e 0x1ec1c983968ba3) (w 0x19cc75a407b809e 0x2c045da85728727 0x276441e43978ce6 0x32e41cb85930d4a)))) (q (q (q (w 0x36ba1cbce9319ea 0x1ee22b9c83d0c96 0x15cc28e49738c96 0xe4c1cb8e9306ce) (w 0xc1b28361034a 0xd9c33983630732 0xcbc1948b04872f 0x9e460c4397872e)) (q (w 0xc418427984fe 0x9e613c839693b3 0x1ea1cbc6811075 0x13a13cc04f04f2) (w 0x212a55cc07b1836 0x25cc3e14b0d8c96 0x2d2e0ca8c0c92e7 0x7d42568d1506bd))) (q (q (w 0x7a411c812b0266 0x2da619783990496 0x173401981a70519 0x1ed412c80a30476) (w 0x3a1c0748b69072a 0x259c0c4818b026e 0x1d3437488b30d5a 0x300c65285250ea6)) (q (w 0x2d2c638832f06ca 0x9e428e8cb906ce 0xd9c3fb8ab906ca 0xd7a051c07b009e) (w 0x8e40fa8d410bea 0x1d4c53686e9026e 0x18fc24a8bcd0a4e 0x19cc12581eb16b2))))) (q (q (q (q (w 0x300c638819f0342 0xa365a5832f194a 0x19cc14689d90731 0x119c68a428d865e) (w 0x3a41af812b0266 0x119e0c4818b026e 0x4cc11c849515ed 0x62c23380e903ea)) (q (w 0x20c2233c3990496 0x119c35f87471d92 0xcbc1b2839903d2 0x2d2c65283671806) (w 0x31c4339828d13b2 0x28c28d83671696 0x2ae403d82790fee 0x1e40d2407b809e))) (q (q (w 0x1e411081a480f3 0x3a5c2c84079858e 0x3b2440940a38ce6 0x257c35f88650e8e) (w 0x31c4051852f0316 0x9e637e818a8147 0x6443948cf50145 0x29c45cf87f70732)) (q (w 0x2c1f281a701d2 0xbcc07f82f11562 0x1d0c03c8d530a3a 0x28e027807b063e) (w 0xc7c3a18c7112b5 0x3a40d380a30496 0x1d0c03c82f305e2 0x13c03d87f7063e)))) (q (q (q (w 0x2b6c3268ace80f3 0x3a46018811107a 0x6941b982c705e6 0x13c03d831f173a) (w 0x9e2051c22100f2 0x3a408e8c231566 0xc7c16a82c705e6 0x1fdc0ca8c710322)) (q (w 0x2ac473942799806 0x47c1a8428d85e6 0x62436087031022 0xa44233cadb18e2) (w 0x8a410e8eef051a 0x64403c8279034a 0x1fdc0518399032a 0x1ec18f851d173e))) (q (q (w 0x6442334079809e 0xb1c0d28379032a 0xe6403c8d530522 0x1ec3fb831f0146) (w 0x38c43f14079809e 0x1b2c40940a3907a 0x23bc0c48ec904f3 0x306c03c44678d42)) (q (w 0x23dc3dc4079809e 0x23dc42646ad8f56 0x32b429246cb8fd6 0x1a8447788331b76) (w 0x1b2c12c823b0dce 0x25846388ca50d5a 0x6441c28caf0d5b 0x77c0f2839911ca)))))) (q (q (q (q (q (w 0x147408382f7034e 0x2d2c0cf81a1063e 0x13c03d87f700f2 0x4d40b984d28d97) (w 0x149c0fa84eb092a 0x243c3a382390a4a 0x32940c586c50d7e 0xbdc68480e91806)) (q (w 0x92c13f81e903be 0xc7c0c8837b0732 0x2d2c6388a4d0342 0x259c613865c89a7) (w 0x25842a6818b0d8a 0x47408d813b03e6 0x31c40d082f701d2 0x1a84431411b994a))) (q (q (w 0x69c613823b0dce 0x67c1c28c710236 0xc7c1cc80690342 0x1b2c26983851696) (w 0x67c027807b0fee 0x1632034c0790342 0x243c11c81f50b96 0x32940c586c512ce)) (q (w 0x38444b08c710ce6 0x342407480ff1b7e 0x9fc0f581df05ee 0x134c1c280690496) (w 0x67c0d0831f0d96 0x1fdc03c8b4b149a 0x2c6a034c04f00f6 0x176c4468c2d073e)))) (q (q (q (w 0xd5c6a0859118de 0x7940f1853106ce 0xbdc02f82af03be 0x67c33981071aa6) (w 0x46e18f83651696 0x211c51e86771089 0x2c1c984ff02ba 0xe6400187e51092)) (q (w 0x258c526867304fe 0x46c28e831f06ca 0x3784037400386ce 0x2c0ae820b1dde) (w 0x38440cf83670006 0xc7c4b1811b0a3a 0x3b044214003949a 0x26400180688237))) (q (q (w 0x13c03d80791696 0x13e08e82f68007 0x2064034cef91c61 0x214a03cc8610fd6) (w 0x38c40a87e700d2 0x193c329881a80d3 0x2054328884e80f7 0x194c3e4407b80f6)) (q (w 0x194c3fd43938fa2 0x2dec53d44d39006 0x127426045cb8ce6 0x130624e80f10986) (w 0x6f42b18dbf1a11 0x8be11785c88987 0xb0c2a6854f0305 0x1d1c41c89f509f2))))) (q (q (q (q (w 0x103c32883a51106 0x28bc36186bf0826 0x2b6c5168a39159e 0x3c440887e31076) (w 0x33ec3e68183906e 0x1976418822d0006 0x2662365c27f1cc9 0x24a41d185310c2e)) (q (w 0x106c71d859b10d6 0xe640cb84030d96 0x147432b865d04fe 0x2e7c1b3822d0006) (w 0x14dc2c9822e8807 0x1534294834d150e 0x18442fd829109d6 0x20e447385231b7e))) (q (q (w 0x1c0c3af89670e8e 0x1b1435f8651084a 0x2b3c56686c10d86 0x1f8c56d8835145a) (w 0x1f340788811106e 0x149a117c22d0006 0x8bc418465d94da 0x2e7c09d84c3092a)) (q (w 0x100c6db836706ea 0x100e18e8b9e845f 0x12a441d422f845e 0x2c12373c7cd0d97) (w 0x13cc50a46fd862e 0x20443f18daf0ca6 0xc373822f06ce 0x33744354729845a)))) (q (q (q (w 0xbcc17b8cd30cce 0x2e7c09d84c30902 0xc846db836706ea 0x8be116822f0e52) (w 0x6ca394c31d0df9 0x9642e6823b0aae 0x21440a5881c8367 0x1d36254881c8aaf)) (q (w 0x8ba3d5c6e70a45 0xc6c5e2422f86f6 0x8be117882093b3 0x148c517c4f11079) (w 0x1f6c254886694db 0x2bde45187aa9573 0x1b9a3a6c74d0f91 0x20c258dc22d0006))) (q (q (w 0x19344094b699b5e 0x146c6544b7b9092 0x38744244b9399f6 0x282a5daccb90a36) (w 0x22cc5e2c7cd15b6 0x30365b48bfb8ea6 0x1fba67bc22d0006 0x38c4514d1589fe)) (q (w 0x345e53688a3897e 0x2ae445184f10f55 0x228e11680031a2e 0x340468bcec70a45) (w 0x1a665c80689a37 0x20443f180511079 0x371665285269aeb 0x374e3d584f11571)))))))) (q (q (q (q (q (q (q (w 0x29b268acd1510cd 0x37e43db4dd39ba6 0x2be657c88389bf7 0x61c3e680f116d1) (w 0x385660f87e29c03 0x12ec1d085af1a79 0x14fc71185610902 0xbcc5388ab30c7e)) (q (w 0x68c16382d51cfa 0x146c68d4e178ce6 0x3034034822d0006 0x1a61bb822d0006) (w 0x23404780c10d31 0x23247188a2d0e46 0x20443f186090946 0x1e4207883d0f9a))) (q (q (w 0x149420683c10bb2 0x8b400186730a46 0x1e625f80e3194e 0x1cf4408814b07b5) (w 0x329c07180790e8e 0x8841148069097e 0x19cc70b81a506ee 0x345a034c22d0006)) (q (w 0x1e611680031726 0x1e46538b1b0a45 0x12fc07186a480f3 0x1e603c874719ee) (w 0xddc03c43db86e6 0x1a41ed8079834a 0x2c1403c40699836 0x1a603483170642)))) (q (q (q (w 0x19cc03cc27f0fe5 0x9f40c98cc687b7 0x371420680788fe7 0x139a03cc6730a4e) (w 0x7d46374b059c22 0x147440a834f169e 0xac40be8b0501c6 0x2f3c6638cff0bea)) (q (w 0x77c1488cf90c7e 0xbdc17981e50376 0x38040c5813701d2 0x68411680030ce6) (w 0x1fcc6388365063a 0x1e43a988b30d46 0x340203cc0690fe6 0x8b400188330a36))) (q (q (w 0x12045a4407980f2 0xd3e18e8ab30c7e 0x22cc4978e591811 0x12fc07187530e92) (w 0x32945178524960b 0x29b424a8cf90ace 0x14741a78603160a 0x1fcc6388079097e)) (q (w 0x207203cc36500d2 0x180c32f862d0c9a 0x1094273857d0bf6 0x24bc441873708ea) (w 0x3a40c586c10d86 0x34246388b69107a 0x7940b7819305ee 0x176c1cc85930a9a))))) (q (q (q (q (w 0x684339827f0bb2 0x10341b28069063a 0x2e4c29184eb0a4e 0x29b6116800300f2) (w 0x9f4582c1930731 0x2c6c5368dc49637 0x1e45c98069063a 0x8f2536c22d0006)) (q (w 0xbdc0d388c10696 0x62c0c480e91b96 0x1d4c47786e91166 0xd94116800314da) (w 0x1a418e8b1b18e2 0x1e445188330a36 0x2cf45e7407986ca 0xc740d081df03d6))) (q (q (w 0x8dc2e085369147 0x180c0fa85290cca 0x334c1af8601106a 0xabc21281a7037a) (w 0x20e40788475167a 0x17063e68831106e 0x1702332ce6f05ed 0x3b1c41e88c10c92)) (q (w 0x24bc70081371d6a 0x1ba445987350eba 0x1d4c3a3874911de 0x8b400186731a36) (w 0x68403c8385063a 0x340428d8069033e 0x20cc11680030a36 0xd5c66e81ca8b83)))) (q (q (q (w 0x33e41ed81e505e2 0x149424a840d1796 0xe1418e86730a46 0x1e4653819f0342) (w 0x170425f851d069e 0x3a7441e43db80d2 0x180c1ed8749125e 0x12fc653851d069e)) (q (w 0xd3e03480790b82 0xc28d80791a35 0x15fc51343db845a 0xabc0f2835f0d56) (w 0xc740d08839167a 0x2e4c3398a150c92 0x4dc41e8ec7069e 0xf6c3a988b31c02))) (q (q (w 0x67c0d08079070a 0x8b400184bf00d2 0x20d42948d948b83 0xabc0d381bd0d56) (w 0x20ec41b8839167a 0x170450a86490342 0x1d1c3ae8ec7107a 0xc25f8b9307b6)) (q (w 0x1e41c2831d045a 0xd3c034819f0342 0x4fc157879287b7 0x20f432587e315f2) (w 0x1eac3a488ef1066 0x8b400183db1972 0x67c0d08079070a 0x23d2034c34f00d2)))))) (q (q (q (q (q (w 0x32ac41a4079863a 0xd3e41d87b5106e 0x1a441043db8f9a 0x280c43e4069845e) (w 0x50c70d422f89e2 0x2b3c209808d011e 0x1706326883712be 0x44c2388c111a35)) (q (w 0x204432686a48e93 0x2b2a3a4c7490e8e 0x3c43d08acf0e6e 0x23d643288fe8f27) (w 0x220c52885bf0c59 0x1d2441e45bf8f42 0x204411788328e93 0x31c46528996845f))) (q (q (w 0x184450e8b9c91ff 0x2fdc2b584ba932f 0x692501cdbf0daa 0x2e1c1b1854314fe) (w 0x289e33a8321167a 0x2edc536c5831419 0x2b2e0878757019e 0x35f433a82f3037a)) (q (w 0x265a57cc2af167a 0x2b3a5a4c61103aa 0x19444084b9d95b6 0x2d2441c8b9d181b) (w 0x11c4089874906f6 0x1e4a5a4c32101e2 0x291a3c9ca1509d6 0x1e4a655c38900d2)))) (q (q (q (w 0xdec0c14793893a 0x195c5a4849d0a6a 0x1d263a4838900d2 0x34f25a4c4550585) (w 0x382267bc5b10b36 0x1bf45c34d958a5e 0x1d24513822d1b2a 0x1bf6116838900d2)) (q (w 0x1e4a513c49d18e5 0x1a441e88390c92 0x289c37e8c738712 0x20ca37ec74906ce) (w 0x1a429a47498982 0x19344084d958712 0xe24034883d0f26 0x1274117883c9b8b))) (q (q (w 0x35ba117cdc501e2 0x15f42704d6f8342 0x10940ea866d0bf6 0x2b6c0c18acd0c22) (w 0x195c24e84710226 0x1bf418e853506f6 0x1d241c48069045e 0x20e460687928307)) (q (w 0x60c1c480690e92 0x1a41168af88307 0xc7423881130712 0x289a117c1830dfa) (w 0x60c1b3822f18e6 0x12c68787aa8307 0x103435f80b30e8e 0x30ec0748b2b030e))))) (q (q (q (q (w 0x310413b807700c6 0x13ac0b8819702be 0x57e27484e1026e 0xf94005810b1385) (w 0x10fc0d289e102be 0x124c0178c3a82bf 0x22643d5417185ee 0x138409b84eb030e)) (q (w 0x2b6c0c3422f89d2 0x1d265fb8a968dfb 0x13823c9c39f154d 0x17fc2c088d108d2) (w 0x160427049c3991a 0xebc25e8b4117ee 0x124c2468c3b1882 0x291c4e182e91b9a))) (q (q (w 0x23424e1c43f0cea 0x57c41847938f26 0x291c53882a70562 0xe2403481130306) (w 0xc844e1415f845a 0xe24034815f1062 0x20c20afc1830226 0x26ac48548d18306)) (q (w 0x343c0c383b50d7e 0x1384117813709d6 0x42c0848e111382 0x10fc523817101d2) (w 0x23444d5c31d1217 0x44c1c4806902be 0x18fc257857082bf 0x20ca468c3211566)))) (q (q (q (w 0x22cc4e1c81110fa 0x32e42918a278ea6 0x33e424a88ff0326 0x343c0b8857101d2) (w 0x6944f088d119fe 0x8b41908a71054e 0xe240348a470b62 0x2a9e1018c8291a3)) (q (w 0x2b3613b82270165 0x27845668377032d 0x842488889034a 0x42c69982f7005e) (w 0x32e451387aa9113 0x694566c377144f 0x22240e682f701d2 0x291c1168a71054e))) (q (q (w 0xe24034867511a2 0x2e2c41948898876 0x1d1c459873d1786 0x32e451387ab0ea6) (w 0xddc6d64b2b81c6 0x10944448b2b062e 0x20c433a88d10226 0x57c1c480690306)) (q (w 0x2ae47198ca89113 0x64c65288ff0e9a 0x69407489e1144e 0x8b45388171054e) (w 0x1eaa0c9c38900d2 0x2cc03e8cb91aea 0x10741ed809f04ee 0xebc01184bd0742))))))) (q (q (q (q (q (q (w 0x30ec61c8493091a 0x1e4c2ff81a505d2 0x22240c982fb062e 0x44c2d88a4711a2) (w 0x19d40c1815f1062 0x1ca011c38900d2 0x1ce6e988531952 0x1ca03ecc0910a5)) (q (w 0x23fa0c9cc711136 0x2f2c4c284950fe6 0x64c58d8a268f27 0xe2403487990f26) (w 0xc740de82f701d2 0x12542d888fe8f27 0xc740cf8a791272 0x3a41c480690cea))) (q (q (w 0x33fc5278ab29113 0x9fc2b381f29137 0x124245849511fe 0xbb444d8d0f076a) (w 0x1a4074810b1112 0x18fa024c31d0712 0xbdc0b881e519fe 0x26143f9804905e6)) (q (w 0x1e4c18e838900d2 0xc745828a268093 0x26120c9c19304fa 0x64a245c27d160a) (w 0x309a0c9c04901d2 0x1d4c374823b0a6a 0x69c2458c7100e6 0xe24034819305ee)))) (q (q (q (w 0x20c40118049063a 0x8e0af81830226 0x277a024c3a10979 0x1d4c2c188b314a6) (w 0x125423e8523141a 0x294a0afc67501d2 0x2c3a98a3d1166 0x32e40af8cf90f56)) (q (w 0x26ac0f2810906ca 0x2cf45238b8715f2 0x34ac17980e91afa 0x8b401182af06c6) (w 0x8e089838900d2 0x57e1168cab14e1 0xb1c15c41938642 0x64e011819301a2))) (q (q (w 0x31c43a68c691571 0x2ca23ec11311fe 0x2c03b83e51196 0x149c01984eb081a) (w 0x1ac43a381170f56 0x1bf408986c30d7e 0x2b340d2827706ee 0x44c23e86cb034a)) (q (w 0x57c17d83170a6a 0x1a441881090216 0x64c07481830712 0xae41768e7c8067) (w 0xce019802301a2 0xbdc29a8a471cdd 0xe24034832105e6 0x33ec509884482bf))))) (q (q (q (q (w 0x1fba0c9c849108e 0x1e4e40e88671c62 0xbec5238c3b0325 0xbdc17c800701b2) (w 0x57c1c48069168a 0x44c0c180230066 0x33ec38f883e8327 0x3514455483f9092)) (q (w 0x33ec421884111ea 0x2172422c849108e 0x2042423c8611426 0xb1c17940a38146) (w 0x21943524889862e 0x345402887ee90cb 0x20f2028c81d10ce 0x14444dc8391426))) (q (q (w 0xd3c04f83771a2e 0xae40d282f305f6 0x211424884951112 0x32ac0e68007005e) (w 0xe24034822d0326 0x60c011803302be 0x20f2019cd950226 0x148c29388110b82)) (q (w 0x1d1c432881080a3 0x386c41e405180a2 0x6220afc8370826 0x1a84374823d00b2) (w 0x64e04688c10ce2 0x207c40d82fb1425 0x6240d3814705ee 0x1a840af808d0326)))) (q (q (q (w 0x229450a80eb01da 0x24dc41d80511182 0x2d140178c4a80a3 0x684780415f8eae) (w 0x10342d885da8327 0x62c35f87470a4e 0x1d5c0b88830869f 0x31c41a780e91896)) (q (w 0x60c1c48069045a 0x6ec13f848b0326 0x68418e8d0903ca 0x11f21a7c0230066) (w 0x122c66a805101d2 0x6846848193069e 0x146019831d0046 0x3a462587570919))) (q (q (w 0x33e43e0808b12be 0x34240dd81e51a22 0xc740c981a1045a 0xc7449b848b092a) (w 0x1a401980510952 0xce01181130712 0xc84028c3630461 0x8c61b18d5a8327)) (q (w 0x217a1a7c89b1075 0xbec1a7447d908e 0x17061188de2869f 0xd3c028c22d00a1) (w 0x42c0e685c11037 0x8c01981831062 0x29c22e0c22d1956 0x206c332c3210cca)))))) (q (q (q (q (q (w 0x365465580330046 0x2d522e0c5c1045a 0x2f3c2b8839f07a6 0x206e1908a710546) (w 0x211618e81a11b2d 0xd94423cec71429 0x315c7088e2090cb 0x1d1c352889b87ea)) (q (w 0x67c418810b1a2e 0x2c105815d0a62 0x42c08483f506ca 0xe24034883110ca) (w 0x2192465cd951956 0xab41ab83591136 0x232c17b82f30376 0xc740cf838900d2))) (q (q (w 0x17046ca8cab0a62 0x170601181830066 0x20e4432c6491079 0x345c3a386a51137) (w 0x206c36548cb86ca 0x8c1168d951956 0x20ea019c5c10066 0x3402468c4951796)) (q (w 0x188c22f84951a06 0xe240348cf90c82 0x1b2c18e81a1092a 0x1704254803311a2) (w 0x5c2011c1130046 0x1a944ba4033887e 0x20cc75f87e28b83 0x20440a588328c47)))) (q (q (q (w 0xdec48586228d97 0x3a41c480691062 0x8c0c181130806 0x1a4019883091a3) (w 0x174446040338712 0x213247ac9c30d42 0x242e63d88bf11fa 0x20cc3f1872b1615)) (q (w 0x242c6e3840f1022 0x3ac076883b0ba2 0x2c026837b11ea 0x334c1bc81a50376) (w 0x20c40b8842519fe 0x1a46ca81830066 0xbdc65580230712 0x234417982b1054e))) (q (q (w 0x12346c084928067 0x242e3088cd291a3 0xce01984030045 0x25d624a86d50dcd) (w 0xcc4ba83210dcd 0x188a019c0230226 0xdd415c497586f6 0x18c02e80b29357)) (q (w 0x77c0058e1109ca 0x26ac1788a7103c6 0x148c29384eb081a 0xdec37e86bf0e8e) (w 0x42c08488ff12ea 0xe24034822d01d2 0x5c43ab89aa92eb 0xe24034897505e6))))) (q (q (q (q (w 0x100e4188403045a 0x73453880070571 0x190430e8d0903ca 0x1254373832119f2) (w 0x60c089822d0806 0x32ac0198d950046 0x213c75f87ec8067 0xae665688148307)) (q (w 0x100e4cf8d470c41 0x8e01183670065 0x230447785bf0a3d 0x147e0a583508067) (w 0x1e1c20784131691 0x1a946e38a151156 0x21140c945bf8a9e 0xb424189e88327))) (q (q (w 0x206471887ea8907 0x9e46fd462190c2 0x1f7c09f88148fdb 0x181427880328fbf) (w 0x1f643ea87d70fa2 0x3fc50740338fb6 0x6600c81b292eb 0x217c68a8aab0f81)) (q (w 0x267e01187cc8367 0x77c17b80e911fd 0x6446088b531357 0xbcc14880a29387) (w 0x270c051c8ff01d2 0x30440f58b529387 0x344c29249e98322 0x2a9c35f806b0e8e)))) (q (q (q (w 0x3a40818c350dfa 0x337477383d70262 0x29c40d2857119fe 0x27a45b58641194a) (w 0x14d44e1849519f2 0x267c116838900d2 0x67c1c243d79956 0x33e45b589e907ae)) (q (w 0x267c29a89c3092a 0x34221ebc38900d2 0x47455949c399aa 0x68416a86650512) (w 0x267c29a83d71386 0x32ac1c48069045a 0x38c460887c487af 0x1f6c2458a710522))) (q (q (w 0xb1c53846658f92 0x9f413b8c11070a 0xf5c332819516a6 0x9de6558023045a) (w 0x153c20b82590b99 0xf5c29a87d487af 0x1f4c32686a50ee2 0x1f243ed87d90f52)) (q (w 0x1996011838900d2 0xbdc01780d91895 0x41c6a98491091a 0xa244d5839893d3) (w 0x19940c88d95045a 0x1ba4d5ccab04ee 0xe8c1f1840b0af6 0x5fc0b983b707b2))))))))) (q (q (q (q (q (q (q (q (w 0x4d40838c3501ca 0x7a417b82f10302 0x26452681eb03be 0x19d414483990842) (w 0x1a44d584950322 0x32ac6ca86650712 0x28a072c277045a 0xf5a051c0e51b2a)) (q (w 0x119c3db88410ef2 0x69c0e686ad1ac6 0x1e4c24d8c2305ee 0x8b453882910c42) (w 0x1254655838900d2 0x9dc332898518e2 0x28c0728d951956 0x5fe01781cc81cb))) (q (q (w 0xdcc1448d3f0731 0x126c0d941818322 0x12544f481810fda 0x24dc46086a10146) (w 0x1a41168d9501ca 0x32ac13b86650712 0x1f144628e308147 0xddc245871681cb)) (q (w 0x193446086a101ca 0x28c01187c90fb6 0x6541b98c6681cb 0x9f467583848303) (w 0x8b40c0839913c2 0x28c07281951956 0x29c46968d088303 0x6541b98a3f0323)))) (q (q (q (w 0x29c416381908367 0x3940c081b3130a 0x28e0518cab045a 0x77411d800f0069) (w 0x1a9c0ce81a904a6 0x18bc367871d0c16 0x128425283d70b2a 0x17043b887870dd2)) (q (w 0x153c35286710f42 0x36543ea8cab0fa6 0x83c19087d905f6 0x193418e8317034a) (w 0x28c18f87c90fb6 0x50c00c40238046 0x257c0c4823b028e 0x1a840458259082e))) (q (q (w 0x1dc437483d71182 0x8a00cc6a50ce2 0x13c5a9403586f6 0xc7c36a8b8d1216) (w 0x2adc4948996809f 0x158429e84b50966 0x1b54308804f0ac6 0x14d441d831f1b7e)) (q (w 0xe240348675133e 0x65468c404f8046 0x3294638865c8147 0xc7c01a8adb0146) (w 0x28e6ca8023133e 0x13c051849b1061 0x9f401b81cc8147 0x1ab40ca83990256))))) (q (q (q (q (w 0x69c21d843f0d9a 0x41c6a982f702e2 0x1a4051831f045a 0x189c4cf80350712) (w 0x13e6558d95009e 0x1f9a051c259177d 0x692072ca2d10fa 0xe644f0837503be)) (q (w 0x2e7407482f715f6 0x8c4cf8035063e 0xd660688388047 0x20ea011c04f0046) (w 0x7941cc811d19f2 0x2cf45c38d5905e6 0xc7c655822d055e 0x1f0a027c023133e))) (q (q (w 0x105c3ca87bf126a 0xfd4776879d0d4a 0x26b40938d1309c6 0x47408386410c06) (w 0x378c17b8359032a 0x6844518cd50732 0x8b40c989631036 0xc7c1b2838900d2)) (q (w 0x267c027883b0046 0x10bc0a7404f9956 0x2c5c6318aa082e3 0x126c465418187ea) (w 0x308c24d88fe8323 0xe6407485b1032a 0xabc6ac867505e6 0x13c1c48069045a)))) (q (q (q (w 0x8c4cf831f1956 0xc7c65580508327 0x344a028c023133e 0x1b341ac879d08c2) (w 0x78c0ca8131194a 0x308c17982f70112 0xd9442384950936 0x13c011899f063e)) (q (w 0x3654028838900d2 0x163c62b85ae8367 0x67c179835706b2 0x7740c88c2283bb) (w 0x1a40d983f51c22 0x64c298804f0712 0x8c18f89631956 0x36544cf8051149a))) (q (q (w 0x13c1b38022809f 0x1f5424e88428047 0x1f1424e87e4809f 0x1f0c051886080a3) (w 0x22aa0c8c8611a76 0x2a7c5fb41938c0a 0x6ce21f8d6311a2 0x2bc05a83d10095)) (q (w 0x7761158d4e8097 0x358a115c22b1bc1 0x8b43d642778a36 0xc7e3398abe8513) (w 0x172a1e8c6731d19 0x16dc54043d78ac6 0x10be34388bc882f 0x39b2230c6790b29)))))) (q (q (q (q (q (w 0x19fc66c44678b76 0x12d63398cce8917 0x60229ecdb71089 0x8746d541818012) (w 0x4ee192813a8af7 0x224a261c3250985 0x1a1c3ba45958d02 0x18863428bbe8b97)) (q (w 0x298a28cc67b0a31 0x19ec30446658cf6 0x1a9e3438dd88c13 0x3a82306c5b90c19) (w 0x60449b46ad8cf6 0x4ee0d0813a8303 0x37b2261c1a10985 0x19ec48c47178d06))) (q (q (w 0x108e1cf84228eeb 0x20dc41a89b71129 0x87e10f81a48ef3 0x30ea3c9c54f0c41) (w 0x1f220d9c43f0366 0x1ede3eb87ad8ca2 0x1efe3d886530f71 0x1f162e08a131a75)) (q (w 0x1f9617881df14e1 0x8841b088a30349 0x1fa40a0884a8fdb 0x20d463087cc9037) (w 0x2252422c8371076 0x24fa3b9c48b0ee6 0x2a449c1b50b72 0x16ec2ba48a3855a)))) (q (q (q (w 0x126c40948bd8386 0x232e68287f6918b 0x1f162e087c51a85 0x11f247fc5b90b15) (w 0x275c0d2447d8f8a 0x1e603c87f704e6 0x216a3e2c49b1091 0x372c23a48498b7e)) (q (w 0x192443048139026 0x8c465491990ba 0x265e0fe8244926b 0x1cf41a88ac717a5) (w 0x684740499f8e02 0x27865718cd69357 0x13824f4c0230fed 0x4f41a84a0f887e))) (q (q (w 0x28fe24a8ae8944f 0x212a529c26b1125 0x1a62531c8170ca6 0x2072043c4fd010e) (w 0x231440e44fd8ca2 0xb0e44182c294f3 0x8ba540c2ad1b1d 0x2cba54fc43f07ca)) (q (w 0x153c62e4aa782ae 0x2ae443d87870fae 0x11f435284a910ea 0x17fc23288d090eb) (w 0x110c5d782b10212 0x24f6084893c91a3 0x2b02555c1c31a71 0x290c4df4abf8622))))) (q (q (q (q (w 0x2b3643c8820937f 0x148c41189a30f95 0x12fc4d284eb121a 0xe1c0b38acd07ea) (w 0xd7c10d82870342 0xab417780d3019e 0x24d41258a43137e 0x1de20b3c34319f6)) (q (w 0x78c0e6421b99f6 0x20bc0c9882a850f 0x1a943c3821a9347 0x371a0c0c00b0302) (w 0x1fdc0c88ca51d56 0xc4426088248323 0xce67d883f0066 0xa1c05b817b0165))) (q (q (w 0x34c177809d108e 0x10342758033134a 0x59c23e8dc7142a 0x33ec15681910012) (w 0x1de2019c9350302 0x148c3a581679106 0xfd406989a509d6 0x64663b823682f7)) (q (w 0x69c0c881670dc5 0xd7c0fa817b05de 0xcc1fa891902b6 0x6043fb82ad126a) (w 0x39543e5403399f6 0x20a20b3c7d50fb6 0x1f5a0bdc8271346 0x1f543ed87d30326)))) (q (q (q (w 0x60623e817b0622 0xd3c0194193926e 0xce67d89350326 0xc443ed871f0fa1) (w 0x33ec1fa817b10ea 0xd3e1f28c5e8437 0x86a41fc21b0016 0x225241fc83f1b0a)) (q (w 0x1f6c3e987d70c0a 0x86a4d1c7870faa 0x20fc1568bdf02b6 0x268a019c033126a) (w 0x33ec43a86a50622 0x24dc49a8cfb02f6 0x27444ee40338066 0x16e4565821b855e))) (q (q (w 0x209241fc0330cea 0x212438f88151caa 0x3954410484981c6 0x1d1c39a8813107a) (w 0x139421284eb0a46 0x177442483e509d2 0x204e3fb8cfb126a 0x20643ea83111c49)) (q (w 0x24d4409882910c2 0x1f32409c033107e 0x21240ab8d17146e 0x1fdc41885dd19f6) (w 0x182c2a94875826e 0x9346e383ef09ee 0x193467388a10b82 0x20643ea83110f02))))))) (q (q (q (q (q (q (w 0x1fdc414886110aa 0x154c43a88128aa7 0x24d467d8033107e 0x1d2c44188448b83) (w 0x180c27184eb0a46 0x1d2e15884450bfe 0x1d2c0a98bfb1a2d 0x154c42485c10016)) (q (w 0x24d441885dd0fee 0x341467d8033107e 0x2d8c62b8c588067 0x14c40ae83e50416) (w 0xab408489d28b83 0x204e2e083f48e97 0xcfa0c0c1810016 0x21ec3eb87cb0c92))) (q (q (w 0x1d2c0c084a91572 0x341401989350fee 0x55465c8a048303 0x2c51e813702ba) (w 0x2b3c3258ca88faf 0x2c51e813702ba 0x274c07487d71572 0x19d415785b911a2)) (q (w 0x1d320c0c0330302 0x64c3fb84a902ce 0x8ba0b3c9351a0a 0x2c0d983e501d2) (w 0x21245b0843f11a2 0x59c2ee89350aa6 0x34140c087f70066 0x1e045f682608067)))) (q (q (q (w 0x259c38584610e46 0x1f2c678864d0d4a 0x1d3455c887b10ee 0xcc25484a1094a) (w 0x5ea019c9350302 0x59e417882b0c92 0x5ee4b189cf16cd 0x204c35287870ef1)) (q (w 0x5ee07f817a8303 0xcc0bd81810015 0x37fc5f988788303 0x18b42a88193942a) (w 0x60668281808367 0x41c2468b3913a5 0x20ac4118605045f 0x126c24a833f105e))) (q (q (w 0x9863cf877d0fee 0xfd40bd85c10015 0x98649a826087eb 0x357c42e822f0235) (w 0xfd43cf877d04c2 0x34140c084950066 0x28f40ae88248237 0x606417800b0c96)) (q (w 0x602117c6591219 0x32e450a86e51d4a 0x2c51e815502ba 0x5ec3fb8c230936) (w 0x46c33a85b90436 0x6ca08dc033126a 0xcfc43088551abe 0x1fdc0b3847d061a))))) (q (q (q (q (w 0x24dc49a86a50f0e 0x69c4c041678236 0x255c30285ef0c5e 0x209c417882b0a9e) (w 0x1df43528787067e 0x24dc3d0875f0f3e 0x2e6414b8e688303 0x357c42e85ef071e)) (q (w 0x60441488611032 0x124424683a5084a 0x126c2528831020e 0x1e543be8167092a) (w 0x1fdc352879f0e16 0x46c49b8033126a 0xcfc41041679a0a 0x6ce3fb89350303))) (q (q (w 0x205c3b9865b1219 0x207a117c64d045e 0x208412b822f023e 0x46c49a81b30fee) (w 0x55c5ca422f9a0a 0x64c00583b907ca 0x13ac3f5884d16b6 0x2854525871f17da)) (q (w 0x206432686a50e16 0x1d405a41578fee 0x2c652818f0126 0x1fac426824b16b6) (w 0x1c7c3c084eb081a 0x193450a8dc71496 0x20a4430881902ae 0x46c0198935045e)))) (q (q (q (w 0x53434540b582ce 0x255c26586d1035e 0x259c453874108c2 0x33c402684f11182) (w 0x203c00588250a9e 0xcfc0718827105e 0x2ebc25284a10fee 0x38c24883a5084a)) (q (w 0x20c4083848d087e 0x59c05a84950936 0x341449a80330236 0xfb40d48906829b) (w 0x198c29c8709042e 0x1d7c314862b0c16 0x1e8428c870b0f2a 0x12843fb8a190d4a))) (q (q (w 0x34142788855094a 0x5344148861109a 0x109421f83a501c6 0x20c4083848d0922) (w 0x59c05a84950936 0xce49a80330236 0x39d205ac4eb162d 0x24d4410411b8646)) (q (w 0x2b0418887cc829b 0x2d44864157906a 0x5340ab87f6816b 0x212c68e885682af) (w 0x1b9c0ab41678fd2 0xd7c0fa897e82af 0x6a632788328327 0x3a451e8183067e)))))) (q (q (q (q (q (w 0xcc1b887f7029a 0x41c51e8009069e 0x264466d418382ae 0x13ac4418967112a) (w 0xe3c486870f0e22 0x193c43c41af84ae 0x95c0d788571096 0x241a741af8fee)) (q (w 0x86c05a81ae845f 0x53412b80330306 0x5ec00540b58fee 0x2d60ab80b502f7) (w 0x95c074886f071d 0xbec1ac82f28307 0x60c10d81671582 0x5343fb815502ba))) (q (q (w 0x1a9a05ac0b5026e 0x61c35f81678e16 0x55c05a817a8307 0x28f41b885a6816b) (w 0x20e20bdc7f7020e 0x86c19f81af8352 0x1fdc0a6803302f6 0x5ee05a849b02ae)) (q (w 0xc8c044811b0335 0x123421c86cd1dc6 0x82c1af8371045e 0x24d40bd8c230436) (w 0x126c24a81570066 0x223c6324089816a 0xe3c191870b05de 0xdac1b781f5034a)))) (q (q (q (w 0x39cc00582ad06be 0x53412b80330112 0x274a044c1570fee 0x126c0448c2306b2) (w 0x22641b8157016a 0x29da05ac6e1071d 0x13a4272842509d6 0x126c47a83e50237)) (q (w 0x3a40ab81071062 0x104c27641578112 0x3ac29385230d32 0xdfc6f5417b8952) (w 0x13cc3f0818f00ea 0x1d62938523081a 0x255c060823514bd 0x12842528b9b131a))) (q (q (w 0x5ec3e580750936 0x1ecc4648085011e 0x24543a386a10ebe 0x1a9446087a10032) (w 0x2094329814b0d92 0x1343fb8827101e 0x1362e8833e8033 0x1fdc49a82d90032)) (q (w 0x243200cc0330112 0xf94272807589d6 0x10fc01a417b84ae 0x126c418833f091a) (w 0x20843fb817b092a 0x22449a81570032 0x55e15c890c8033 0x5ee070818f0255))))) (q (q (q (q (w 0x2d427c81f7120d 0x55c32987e7121a 0xbd40d3828702f6 0xe4c00582b101fe) (w 0x55e3fb807b0f7e 0x290c1ec8123016d 0x36c02281cd03ca 0x111461082f5076e)) (q (w 0x20e44f78dcd0562 0x27440887b50ca2 0x55c3e68e730016 0xc34206840f0826) (w 0x1d3c17d8311061e 0x153c12b8ac10146 0x2a022c7f7067e 0x2a03dc07b175e))) (q (q (w 0x126c418807b127a 0x1fdc19f8045092a 0x126c5d78830808b 0x11142718075092a) (w 0x194c328884b10ae 0x11440b800b067e 0x95c00c80890066 0x20c200cc7f7029a)) (q (w 0x11624a849b091a 0x2ca03ac0e90305 0x1ed417b8a43050e 0x1d3c17d840d00ea) (w 0x4dc2a78ac10146 0x2084031805d04ae 0x20d400c89350fee 0x41c54f87b680bb)))) (q (q (q (w 0x10fc0af407581d2 0x20c403a848d0922 0x17424a849b0952 0x20843fb81b3009a) (w 0x55a026c9350112 0xbec188830f061a 0x1d3c560840f0826 0x35c2a780450146)) (q (w 0x95c0058a63019e 0x33c005405d8fee 0x13e4161870e80eb 0x1f8c328890d071e) (w 0x104c08c854f1022 0x195c2a7874f081e 0x1ee3fb883504ae 0x1d402280d70015))) (q (q (w 0x1340d9805d00f6 0xcc04480191042 0x381a00cc837126a 0x62019c5b90412) (w 0x10ec2ff40199a0a 0x81c156835e808b 0x203c3298824809b 0x1ee4e5882480bb)) (q (w 0x2132044c50b09c5 0x20ea04ec8190ca6 0x6d40d240198032 0x285451f84ca8147) (w 0x2f9a08cc8c10e82 0x3a408c41238b72 0x116c6974119959e 0x620a6c44b073e)))))))) (q (q (q (q (q (q (w 0x1d2c00541578a6a 0x136026800a82bf 0x263a0a6c14d1875 0x6ce67b8183843a) (w 0x90a0e6c3f907cd 0x16d4137822f836a 0xa1e302879684c3 0xa5e1e383cb0261)) (q (w 0xb0e2b4804707b1 0x1802177c2110dd5 0x298217ac0d501ae 0x1e44288434f88c6) (w 0xf1e38187748773 0xd421e5c1091b99 0x1c4c382838d115a 0xfd66ab8d7c87db))) (q (q (w 0x2d8a209c02f0921 0xd7a225c2010b4a 0x185c0224461840a 0x11f62218600808b) (w 0xf241da44ed8562 0x10bc12b89108aa3 0x21540d688ce8aa7 0x88c04145a5900e)) (q (w 0x169e05880b70447 0x1ff22d2c5a50ff1 0x9424845c192a6 0x52c26545ef8052) (w 0x4660a581188c17 0x364a314c3090d19 0x390c6ee462b9df6 0xe741cf85108cb3)))) (q (q (q (w 0xfc60d683f08cb7 0xee2331c0951455 0xee6577852f080a 0x38c275814b0c55) (w 0xbec576462b8686 0x1a2e3cf8e5b125e 0x182a366c3ff0ea9 0x182a370c14b1202)) (q (w 0x101455146eb93e2 0x39ac366470987fe 0x19ec315474b87f2 0x1c0688a488c57) (w 0x18ae31588328e9b 0x20f23a7c56716e1 0x344398462b8c56 0x1d561d788c68e63))) (q (q (w 0x1f8a3b9cca91429 0x28b23bac8331c8e 0x1de63f184350186 0x4b23bec91d030d) (w 0x33923cbc0e10202 0x2c1c28947b78b36 0x1f5e577852f080a 0x4623f4c39d1741)) (q (w 0x42c59441198ca6 0x132c22687788ff3 0x24541e089470d42 0x28543ce879f1182) (w 0x13ac23886530296 0x194c30547798bba 0x1d040748b6d0c17 0x203e32988c10d92))))) (q (q (q (q (w 0x15c00980c30e55 0x23243058a91122a 0x1a843a0814b0d92 0x13ac329894f1182) (w 0x1174289460b9066 0x1dd2409ca610e12 0x1dd632988c10e82 0xb342d889690701)) (q (w 0xd0c3f489cd138e 0x20fe36a8a470c22 0x211634286891051 0x26d42b288330232) (w 0x13ac5238d03107e 0x18ac30586110c7a 0x121c39888e68233 0xfe44e383128e63))) (q (q (w 0x1f5c16681a512d2 0x18444fc86d50fd2 0x203c41943138ce6 0x26d42b283c9108a) (w 0x18f408c87310626 0x13ac30586110daa 0x204a08cc62b0686 0xc4e2cd8aef0fd2)) (q (w 0x109441989610ee9 0xc4c3f487d714c2 0x18ac08c837b0c56 0xdd43a682b48627) (w 0x1c24289845d008a 0x18ac08c83430fae 0x25843bc460b8fd2 0x182e30588330e63)))) (q (q (q (w 0x182c3a6c37b0c55 0x1a84072460b8232 0x147e329851e8eeb 0x147c42886810045) (w 0x3a43fb87750e0a 0xc740f282f7096a 0xa0c5cf8291195e 0x2a8c2898423008a)) (q (w 0x18ac3eb87090b36 0x46430587310fd2 0x462141c8330626 0x36f2141c2830e9a) (w 0x184436a89f90656 0x46631581190506 0xa0e3f487d70e11 0x2852189cce71041))) (q (q (w 0x144c141860b92c2 0x118c24a862b09d6 0x182a382c6530232 0x194c382850f13c6) (w 0x46424a862b09d6 0x2114291450f9066 0x147c56384ca8c17 0x1cf43a986a30296)) (q (w 0x5044cf451f8e8e 0x17fc21286e08283 0x25a40d281f5058e 0x238c2d885670b1a) (w 0x1f8a370c6530c22 0x1c163298db9133e 0x182a0a0c6530281 0x184424a86e10a3e)))))) (q (q (q (q (w 0x9f4663451f8ca6 0x1d1c64385228c17 0x125428f8db70e0a 0x10141fc88330c22) (w 0x118c275851307fe 0x26d408c850f0c56 0x18ac08c850f095e 0x219c341882e8233)) (q (w 0x104c10d450f9292 0x4fc5bf441393ba 0x1f643f7880b0a3f 0x11be23787e28c57) (w 0x1eba370c1ad1289 0xc4a382c7bb035a 0x128421a47318dce 0x1dd608589dc8e9b))) (q (q (w 0x1f323bcca4f1511 0x3692407c7ff18ea 0x6e47614813913e 0x7142a5483f8b76) (w 0x2aba424c5bb0762 0x20dc3ff87cd1622 0x1de450648579042 0x7ac1214779855e)) (q (w 0x21be08c881090bb 0x250243ac3050719 0x1ffa43cc40507f2 0x1a94385882110ea) (w 0xd942b9883b0a1e 0x11a42318df314c2 0xee443c851108ba 0x143e43785150cb6)))) (q (q (w 0xd3a43ac30513b5 0x342c44f434f88ba 0x20840d2838d05f6 0x110c005836902fa) (w 0x5f6352870b14c2 0x5f2456c71f1019 0x5f667a84eb15fa 0x5f4463c64b1079)) (q (w 0xfe409c858d0416 0x14541a78511080a 0xee42d8865b10de 0x299440082de82fb) (w 0x468c7a10d3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(10,4538290891037950230553),(12,74962256289212361784475776),(17,106115154051119),(25,124259512213643),(26,16241868923),(34,1139544310817661106),(35,954875282531164297),(36,1117012018358452376),(37,435805674616520401644369838214),(38,6899906538516784431238),(39,1080981568514555993),(40,963856092365529116),(46,981890284366291008),(47,1040432130579177622),(48,1121530463943147702),(50,134702188298408),(52,1004403330808021039),(56,16624574905800796888285198),(57,12987642871351694524544),(58,85222285721734),(60,8892199938872944361518),(61,981890282352779328),(62,10552672637127211581454),(67,28110181767801028426719238),(68,9335052420824926757018),(72,1697181528371671154694),(76,11678122127),(77,9335146994218279608473),(78,1080983769819603056),(81,824257699600760999),(90,4722659243236857823270),(93,562999985562935343),(100,7505328437694192634765444486185044),(101,837769592356388891),(110,188188648554790429151388180501),(111,6899906534668695126150),(113,138553096355963),(114,1288149350664855574),(140,1094496220117393467),(141,549711573584510973498450698262),(143,16912441403),(145,96768768483467),(147,9298262516566905512115),(156,1071969424813547693),(157,9335174016363987919017),(160,124830593980743725642899485),(166,599232500440088165882096926854),(167,27202970889757340920266758),(168,102814874558598),(171,9150621010532305518720),(175,69521167570066619963097222),(177,119859250954395),(178,3383607),(179,226506979156015),(181,1121528813870317752),(184,2332699959924212464562009437978630),(189,55616380669045303061651592),(190,343045836853397591452970520017202459361371),(191,1035937327380496551),(192,105561304473647),(193,139104396001453),(200,11142698173774585741350),(201,463043377573878745002741719054),(206,222104838832168),(212,14630740083),(213,1049458024551973016),(215,16242131067),(217,1139543212044009646),(229,1135039063466459306),(230,121510666264714),(234,9187577548526832779416),(235,891425031574052344718489616454),(238,130302598029450),(253,76169411027718040785748122),(266,12550643836),(268,9150404801458388541468),(269,73450729886136376067539078),(271,130304208887976),(273,918831641232777354),(277,138554573168781),(279,8781474434586324058281),(280,869297544702091432),(296,1121528812863299737),(304,1085468127255675049),(315,1094495120471548039),(316,963872585308356635),(321,5132063721434494033522633754648732),(322,596758433787095266784433242256),(323,38690238463192243689455704),(324,1080969473349263407),(325,1080969475564880016),(326,828762948696744074),(329,17833685210871661313736710),(331,7416487435122425118868),(332,16645005533),(348,981886983817895994),(353,4888595568657767060404891605606545),(366,981902378725490711),(375,282266651374322594358569009170),(378,133605830647955),(387,1842038771873669164),(389,1441222253865246745),(393,105561304301656),(394,2064513),(399,8228072111824878878862),(413,1116998273120780440),(414,1116994424628682904),(415,67077793128495),(416,1116998273120706712),(423,8486502194534135013576),(457,981886983549706264),(459,2031745),(461,220457719136328),(473,8523413698179507732623),(476,1135040712264098010),(483,1878134643665625147),(485,8966104026351018393747),(488,8228076619823022727303),(490,8006792252681929171110),(491,9187519004481060266153),(493,9150666050924545441848),(494,378344155174731786),(496,1616818107568144398),(500,14228717645),(502,1059731987519132634538133905434),(504,38690127697123120064577550),(506,76171477315281164759916679),(509,67078329999415),(513,74962440810696296556298390),(515,66800826302568819349110920),(521,4929195053208780138374133886337174),(523,1094502268303753416),(524,1094492919233421465),(528,16107839632),(529,14295900304),(531,6936839127603273488371326264623110),(534,1445703312900284454),(535,1441214007528063023),(538,34457559077345613054541842),(547,8966135553199758000274),(549,1089983823323029677),(553,1121498023584923801),(560,842270998598467723),(563,1040432681274704047),(567,1558331241366511698),(574,1094498968694833299),(577,14564253847),(581,13577348635934797389872),(602,8228076619823022727334),(604,1139547061341593814),(608,70374851797017),(609,9335174024610325127337),(610,119857237680263),(611,6287707926264115781526423093952522),(617,981886985562972214),(630,1094498968694874259),(638,1116994970424639603),(640,37480131907821365445066780),(641,1139544312226996437),(642,623997043402050974995499638963),(646,8929066404873044705419),(647,76171477315278418061484207),(650,138553297944732),(651,193521630511121),(652,8389558363),(655,1288079524898250777),(656,409875400215470105),(666,1974494),(670,9187568552321285021865),(680,128108541304966),(681,4169256925423617753102),(683,1117012566838542363),(684,7627077366491404415415201427030088),(685,891425031574052344718489354278),(697,138553432137851),(698,74962256325246109491724454),(701,100617260720278),(714,544999332492476472),(716,4132561606655254822952),(722,6288141257870824840332470433357874),(723,515044717463179285298995609736),(725,1040455773703315625),(726,124259780747437),(735,316950131259015956098381045848),(736,9150449851754151936057),(738,7627057617479473467768582313615416),(739,999917878961135639),(741,36574175493948579860906031),(743,15906709713),(744,14631256187),(757,132506319544525),(759,999917878961627271),(771,8195009592381048160960178007932968),(772,10589552595779957243996),(773,1121502421430042769),(774,842269348726972551),(783,1121531011081502901),(784,508963938403483665),(785,981870489264390166),(788,39549218670828435062730467063699283990),(789,86447346507247450219020379),(810,14610379820359375077434),(812,576496490122526745),(813,138553297944777),(814,576509136183967758),(817,73448995856160250357997706),(818,562998336295469085),(824,28992077946),(827,68727597850716),(830,576523978181894170),(837,75263601840979988619952193),(838,39549218670828435062730467063766638614),(839,576527826472550442),(840,218254266155014),(841,2176950012070290743302),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,4722875449006535221296),(848,3514655),(849,3547451),(850,27717009530),(851,175929444278319),(852,7674638246272312606736),(853,9298276039463032750258),(854,208915598835803),(855,37783396483989687744757812),(856,3449113),(857,3514649),(858,3547417),(859,8781438404139701903502),(860,3416349),(861,3210026233591258021926),(862,55616823422429918951276689),(863,3383583),(867,1017936125963354250),(868,70374851567638),(869,14631256091),(870,1085498366912733360),(871,216059672625224),(872,213310893555784),(873,986391133134340230),(874,1139547611231617208),(875,132506319167658),(876,1121529912375025817),(877,3252579),(880,38689426549711533328687118),(882,1135039062123438192),(883,16644243545),(884,3547439),(885,4722915972607826870331),(886,194069641224206),(888,3055923),(889,1589801458478759958),(890,136351656190009),(891,1400676665629884454),(893,3547447),(894,157242646298646),(895,106114953126063),(896,3383611),(897,3416379),(898,8486322008206566809616),(899,113643749955257344559865881),(900,9150670554528803823816),(906,3547457),(907,549505679355207728),(908,3099395317538511470598),(909,9187564038825448906897),(910,222656742391880),(911,8389353560),(912,8389353552),(913,224306009833544),(916,106115422953655),(917,342314804574240774),(918,3187027),(920,1116998270905696348),(922,3383639),(923,3449175),(924,3514711),(926,3383643),(927,10588980588047464284186),(928,3514715),(929,1085473625417654417),(930,126455515504777),(932,9298276039463033053394),(933,1085498366912733357),(934,299615947176828843780154654738),(935,1121528812863414441),(936,824256598411174023),(938,8191322754810601742471),(939,1035943925054292115),(942,3383655),(943,3449191),(944,1414193508872806426),(949,9187550532427432255689),(950,102816284008475),(951,70376931991608),(953,74961444281140666488815706),(954,8966085996559346221191),(955,38690127697123120131727374),(956,75264598406563866084860087),(958,252231818252861462),(959,3449203),(960,68723839295536),(961,16443080872),(962,238052857880624),(964,4722911482202406191160),(965,34456525915544701768908806),(967,37783470306985982367899704),(968,133605831188693),(969,4464621029226359160849),(971,65289927079803932852248712),(972,16175128798),(973,1842129483595890698),(974,70376932212816),(975,27918336122),(976,28186771578),(977,28455207034),(978,4722915970408535080982),(979,120409073868934),(981,1585403418477854812),(982,837753101829955608),(987,139104395796656),(991,981886983012835344),(994,1135024762164027481),(999,117659959230487),(1003,76473524248698142731198620),(1007,981886983817609243),(1010,8486331036855090684078),(1012,121510666248348),(1014,9298280515572252205233),(1017,1121502421430018193),(1018,14832836817),(1020,8191327264457543311495),(1024,8486186851289478258711),(1031,819738703656075278),(1033,5030488237823817948158127096774670),(1037,8486484144393913065499),(1055,1121523314097250473),(1058,16107700353),(1059,1134992876595265624),(1060,1040455773166362759),(1067,594269254011623494500521541679),(1068,9150620988537844391975),(1070,8781699614017601216678),(1073,157242646298638),(1074,16912441459),(1076,1360113478899417105),(1077,1062973771840176302),(1078,2629919),(1079,1094496220117393594),(1080,1040437629077037231),(1081,9003105606937009897652),(1082,8539496120686536751460355525763110),(1083,8486186887577791701081),(1084,121509793718447),(1085,1117024659184681049),(1086,157236270161942),(1087,1589841041568497712),(1088,1292603466162044976),(1089,3449209),(1090,3088705),(1091,11843386222602074521656),(1092,106115154485398),(1093,133606233923782),(1094,119311441690777),(1095,3383599),(1096,4464621029225822355481),(1097,842273747444818089),(1098,13872496542763753201752),(1099,1035947773545725979),(1100,2892063),(1101,16913416315),(1102,1135028616293875868),(1103,1116992773347090489),(1104,4722915988552423243832),(1105,842273747645841542),(1106,70376932180048),(1107,3481959),(1108,824256599686439062),(1109,4501550553319300980824),(1110,1135007167763120182),(1111,9150679567226287751366),(1112,119311240405195),(1113,3547423),(1114,1071959527396786318),(1115,11142297321521979711530),(1116,828762948495417479),(1117,9335147008512400974026),(1118,74962256293718160435437736),(1119,1080983767806247005),(1120,28723642490),(1121,1292558934397468686),(1122,963872582959571002),(1123,16912441435),(1124,157236270161934),(1125,1818670),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,569498361975336235176437366831),(1129,109962371203209),(1130,999917328803635350),(1131,72846562326922064265871494),(1132,129754184671371),(1133,132502896615563),(1134,157233853964302),(1135,837771247731761298),(1136,2629947),(1137,139104396050640),(1138,1121523864993988761),(1139,1139547611231568050),(1140,576496489652731918),(1141,864759302471499804),(1142,106115288629401),(1143,3514721),(1144,2892097),(1145,562999986569617456),(1147,576510785451433998),(1148,3121473),(1149,120407060603014),(1150,38690127647603318124593178),(1151,129757540114602),(1153,1292600167224393754),(1154,4612208486017445404701),(1156,8781690611216795689130),(1157,76473745663680668939780263),(1158,50583440990256),(1159,3481903),(1161,544999332492353592),(1162,576527828620255258),(1163,38688024552122086167093270),(1164,1135040163111460976),(1165,1544765462205054998),(1167,396364601467518990),(1168,396364600662245398),(1169,391843957598208026),(1170,1292563332980850710),(1171,1040432131183337622),(1172,139103053766856),(1173,1117010367546597430),(1174,2892119),(1176,1121530462063755417),(1177,576496489585623057),(1178,122058744193152),(1179,138554706968699),(1180,9187573042176412975271),(1181,1589797059895279630),(1183,1071959527463968934),(1184,129755929600175),(1185,133606502359210),(1186,4722659243236857790478),(1189,1139547611231748312),(1190,626472924366146531820909822121),(1191,16644571265),(1192,1040432130981970062),(1194,8781492448434473517195),(1195,13208413754460270542886),(1196,4722659247634971279374),(1197,216198623187353614),(1198,74962293218737005958398120),(1199,70376931639310),(1200,16644964481),(1202,1085498366644265136),(1203,3481969),(1204,15973564589),(1205,1135039063399211180),(1206,1396214294466838550),(1207,1121529913448792245),(1208,8486484158686758821927),(1209,1135026962529476624),(1210,828762948898070675),(1211,990912328102002771),(1212,134154512908402),(1213,1918659564040838266886),(1214,977380085656101010),(1215,4722659243236857823246),(1217,73451025209694036388372614),(1218,138550948733084),(1219,13208332681418425950255),(1220,130857051578507),(1221,130857051480203),(1223,139104396001450),(1225,1071952929722843179),(1226,1071952928111419431),(1227,1071953480082890894),(1228,139104597450972),(1229,9335052420824927125704),(1230,8191340775256492564627),(1232,34154552728568326877552662),(1234,8191345281055680061587),(1235,139104060407989),(1236,130853629173902),(1237,8929061902373466005673),(1238,1103514963975757970),(1239,55012618834602977764950150),(1240,11437445227251558137903),(1241,1085498367650955313),(1242,139103053611165),(1243,138554706436213),(1244,7416487435123968778406),(1245,9187573050975391776947),(1246,8855301948225745174700),(1248,1094495120404332698),(1249,5111783787408652625982233968566452),(1250,8191349782456284315798),(1252,113643749955257344492765209),(1254,9187577558973267247304),(1255,1035929630799093894),(1257,8486326530506415587462),(1258,106115221422129),(1259,106115020226720),(1260,1139547609419407541),(1262,1094477526070509718),(1263,1094477526070542490),(1264,7707625171273973757992912927752232),(1265,139104395927756),(1266,8781474434036165386382),(1267,16913006721),(1268,106115154428032),(1269,1099011914909311159),(1270,8966117539351138853014),(1271,1139532766213939354),(1273,4538191806898345754646),(1274,1585334694974251033),(1275,1121530462063894697),(1276,136905573990569),(1277,999917328870744214),(1278,8154384215269987958920),(1279,396364601467551766),(1280,118209782145162),(1281,626472924476808980763803721880),(1283,999919527894032538),(1284,98416760938634),(1285,157236001456153),(1286,1094498968359362743),(1287,8966117539901095993546),(1288,157788509241424),(1289,563016481593032760),(1290,70376932212824),(1291,4722915972607826870298),(1293,134156727935186),(1294,139104597278893),(1295,20871036942),(1296,391843957598208014),(1297,15906275496),(1298,175930249584696),(1299,1414197357163462685),(1300,9187564047074940551344),(1302,157234122432534),(1303,16912195675),(1304,515043509127709532471063355532),(1305,1558314196654440474),(1306,1139541562776838349),(1308,576509136183967766),(1309,61057026490673648194666635),(1310,1094477526070411403),(1312,14967029851),(1314,102816418168989),(1315,1892574),(1317,576529479968161821),(1318,100616656593031),(1319,119861331779735),(1320,4722929499901061333084),(1321,869297544702058665),(1322,98967926169768),(1323,193528073289820),(1324,1094477525802115206),(1325,56221766037669437796352171),(1326,576527826472550426),(1327,4722915954463133220890),(1328,8486502191785355919560),(1329,1035947773545898086),(1330,4722915952814201389078),(1331,999917878962176135),(1332,1396163716999209010),(1333,1950088878576943126),(1334,8966194095595055407275),(1335,623996742240588306150480822446),(1336,8486331036855090659496),(1337,157236001693722),(1338,824256049930616982),(1340,1117010367815032890),(1341,9187550532427432263849),(1342,128105185681579),(1343,1121529913046130869),(1344,968376736571383955),(1345,8781695141208057913558),(1346,1121530463808970968),(1347,1139547611231781084),(1349,616567590035877197583085789335),(1350,1080992019110232231),(1351,1121529911972389045),(1352,1558296054712582203),(1353,999920078253867213),(1354,98417969029258),(1355,9298276039463033012434),(1356,9335052420824927150280),(1357,544999333566283856),(1358,1121528814004240556),(1360,999919527893885067),(1361,9150670557827942711496),(1362,1071986468854644940),(1363,1094495120403964043),(1364,1121528814205984976),(1365,8781690611216795689133),(1366,544999332492353561),(1367,11806425149669825175577),(1368,101167352135815),(1369,1121530462130938039),(1370,193519952724033),(1371,9003105606939157643476),(1372,1135043455740772441),(1373,195164521971718),(1374,576527826875252784),(1375,36574175471422335386771481),(1376,36574175471422335386845231),(1377,596759038729620380977033912376),(1378,106114617417881),(1380,549474892358483993),(1383,70376931672086),(1384,238052857880632),(1385,576529479565541467),(1386,16912179280),(1387,136902151184556),(1388,1121530463204548777),(1389,12483526683),(1390,8781442908838840983698),(1391,101167351095319),(1392,9335137999664281501900),(1393,37783101318056363772248104),(1394,9335174027361318961352),(1395,1032515441575166157706788298778),(1397,75264524642108318028071063),(1400,16912957563),(1401,999917328870269063),(1402,1071986468854669517),(1403,1116976279062528092),(1406,119305602547804),(1407,4908912643605202259445476209877192),(1408,1085498367919333552),(1409,128107668996300),(1410,869295894964707473),(1411,1139544311555875029),(1412,1139544311891157173),(1414,1035947769452257382),(1415,16175030487),(1416,176480206946392),(1417,66526628028441),(1418,194072392769592),(1419,999920078253678731),(1420,990912328639144075),(1422,1071983720075436198),(1423,29058351118),(1424,1585337445967921181),(1425,73146875099735434166681735),(1426,8523395679932774531207),(1427,8929066404872709161106),(1430,139104395927753),(1432,1139544311555645621),(1433,63475173277808086433841299),(1434,4722929499901396746305),(1435,13651694112460438921266),(1437,227057742012475),(1438,1094477526137757862),(1439,175934276632641),(1440,121510733349021),(1441,71939646596776408078729384),(1443,139104395731121),(1445,106114214731921),(1446,132505379938449),(1447,136903762043084),(1448,136903761952921),(1449,1121502421899804825),(1451,139104127451336),(1452,1121523865061171353),(1454,626472924366146514227314466984),(1455,1139534965237194939),(1456,15973703895),(1457,133056746307754),(1458,9335142494467345981627),(1460,14966014038),(1461,1121529912375042229),(1462,972895730300797011),(1463,16443654365),(1464,1121523865061089449),(1465,1121523315305275561),(1466,1121523865061040297),(1467,1139547611097399465),(1468,119311374540951),(1469,1135024766324793430),(1470,9335174031210750632136),(1472,9335174031209609765079),(1473,53199119357155448965939336),(1474,1121529911972421813),(1476,1121529913381937353),(1478,76473745663680668939780273),(1479,9187564047075007463600),(1480,9335174029561080512725),(1481,1117015313335664729),(1483,7121271971550816567440),(1487,16980123816),(1489,102815814008966),(1490,93696068076206599713513494),(1491,157236001693710),(1492,121510599155912),(1493,16309305525),(1494,1094495118525128843),(1495,8966117537701804040339),(1496,1121529913046393045),(1497,102266796662930),(1498,1135029712113606742),(1499,1094477525197996179),(1500,67405547493827958780666004),(1501,1121523315305160857),(1502,38690127778219801946103864),(1504,12618090910408166268950),(1505,1288149352678916110),(1506,1288131758479573079),(1507,252231819058159630),(1508,576527826472484890),(1510,1135041812513890484),(1512,136904768422069),(1513,12765561280206010277917),(1514,116009685147786),(1515,1071986467243679883),(1516,562998336295403549),(1517,1139547609419391129),(1518,819738703186042934),(1519,102816284008602),(1520,1116992769119141913),(1521,837769594638655542),(1522,1071980967940710539),(1524,1085498363825234059),(1525,224854087524358),(1526,1441220608355999797),(1527,1747432393037717551),(1528,222657211752454),(1529,1819489987075645487),(1530,102816485294234),(1532,8781442908838773792903),(1533,1589872933513396311),(1534,1094501717608415436),(1535,8892402596458196713614),(1536,981904030141407378),(1537,16913399937),(1538,188572150399041),(1539,8781695141208057569449),(1541,869291496448458905),(1542,12483256435),(1543,28723593281),(1545,1049465169229701263),(1546,1121529913046163637),(1547,1040428282691272873),(1548,106115422847144),(1549,12953542824),(1550,824242854582960266),(1551,157236269916174),(1552,76473524208164645633589402),(1554,1121523865061097589),(1556,8191327264457341853834),(1557,1117025214175502509),(1558,114912589840528),(1559,8191340776356541169818),(1560,1135012671227527324),(1561,1135012671227568284),(1562,98416425255046),(1563,8966135548799832473746),(1565,8486502191235264069766),(1566,1094498968963571890),(1567,73450582456316567458594962),(1568,102265051635847),(1569,1040432681274695830),(1570,71939609680754869359984774),(1571,589329282504820461436558229638),(1572,1135039063399309484),(1574,164380478373928),(1575,15385134060407697850418),(1576,4722915948415617941542),(1577,11437499272096421175334),(1578,1049460773398061206),(1581,1071983720074961031),(1585,1089992620221554834),(1589,1139547611231699126),(1590,139100771745960),(1591,130857051988138),(1592,9664061455),(1595,105560699969583),(1596,7674638245172531814415),(1598,1540279456911474743),(1599,11437765008663691845682),(1600,12013895848),(1602,130857051725994),(1603,1966209),(1604,9298240007917234692266),(1605,824256600088977543),(1607,1085464278964977830),(1608,102816283992218),(1609,8966189603542111928454),(1610,1094505566838505638),(1611,1094505566905884838),(1612,1071958427885191337),(1613,1860043827621675046),(1614,995415378779332754),(1615,9335169526511208620205),(1616,1139541562776576173),(1617,139103388950701),(1618,16107307089),(1619,138548934844507),(1620,1117012564556595289),(1622,837755298839748666),(1623,139104396050608),(1624,73450730043779953600913542),(1625,968374537145409671),(1626,1017933375103950986),(1627,127558852591782),(1628,138553096110173),(1629,435806883542358030672054009992),(1630,8781483441785578791054),(1631,102816082608270),(1632,1071980969685639343),(1633,1121530462130831532),(1634,1071959528067948713),(1636,67103352950441142543122578),(1637,1071953480082710663),(1638,1004399485672153223),(1640,132506319184045),(1641,9187577558973266985127),(1645,111225640025577860217970735),(1647,139104395952309),(1648,1121528814205984944),(1649,132506990543024),(1651,67076384030785),(1652,8228225256203448934566),(1654,8191345281055680061597),(1655,133606166700233),(1657,1121524415823773900),(1658,16913465473),(1661,136353804386393),(1662,117657945710681),(1664,14362542169),(1665,8597218688323234226386),(1666,1818799),(1667,1071953480082833547),(1668,8929061902373466046630),(1669,65289927187896921448718471),(1670,1071984816164249742),(1672,1044952773643403353),(1677,12987642852655836102784),(1679,119311374590104),(1680,175930249584688),(1681,21475369016),(1682,999919524135018579),(1683,134705812177063),(1684,119860794843274),(1688,8781442908838572458118),(1689,101167351849095),(1690,75264635363083714307678375),(1691,75264635363083714307678358),(1692,1071953480082890918),(1694,8781713152855103619244),(1696,9298240007917234651306),(1700,981870491076845706),(1701,819740354534367366),(1702,1085464278965002406),(1704,8228225254555254980759),(1705,968375087236792473),(1706,8892402627797902033067),(1708,73450729886136926427553966),(1709,842273747646120104),(1710,1135041812513841332),(1712,113643749955257346237980728),(1714,9335174031209408135340),(1715,1841985993033531402),(1716,8191345281055143190685),(1717,1585337445162647569),(1718,1090001967546941610),(1719,8929246551057766998185),(1720,1360178899841269774),(1721,6899906535768945041562),(1723,97315369992257),(1724,842270998262898835),(1725,842274297670353043),(1726,1094477526137757831),(1727,6899911046515666509959),(1729,1089992619617501354),(1731,136903225057464),(1732,9298262511619103187123),(1733,8781474434036232470663),(1734,1017916331868340363),(1735,968375087236792467),(1736,8523238036351483216022),(1740,1040437629345456297),(1741,71939166783244619765596315),(1742,9298280542513306992820),(1743,136901614297260),(1744,76171366630310925731004551),(1745,616567892008974100318041473176),(1746,38688024556625686398550030),(1747,824254950418882710),(1748,12416549031),(1751,14967038042),(1752,8892199934474763706503),(1753,1292596318933803034),(1754,126456051392551),(1755,139104932995265),(1756,119857236893723),(1757,1288149350664855566),(1759,1139547611231748280),(1760,9335137991414588457104),(1761,213858971246598),(1763,67078330187856),(1764,837755298705260571),(1765,963872585039691799),(1766,1094495120403939478),(1767,1094502817254269129),(1768,1396163716999208998),(1770,8781447412438468468878),(1771,9335142503264177053869),(1772,1441222257086570543),(1773,1085498366778515626),(1774,1441222253865263129),(1775,6899911046515666370695),(1777,1121502422369714342),(1778,118207768879242),(1779,4722659247634904170513),(1780,837769598330101899),(1783,1121498024121827481),(1784,136901614207129),(1785,1099011913835569335),(1786,9150373284511226986587),(1787,981890280272298048),(1788,157233317101585),(1790,1094505566838562986),(1791,222659493994568),(1793,91284893901607603404111910),(1794,224308761436232),(1797,1040432681274515591),(1798,6863017558368784269427),(1799,614090803816416128956676489358),(1800,120410147537030),(1801,9335156016812308357286),(1802,157240632500238),(1804,8966117539901095764115),(1807,1099011914439475347),(1809,1121530463808970936),(1811,1085466478122492072),(1812,1071953480082833423),(1813,16175055023),(1814,1121529912375124149),(1815,213858702778378),(1818,101716839465128),(1820,16979919005),(1824,27716173838),(1826,1860057018808033302),(1827,1558295504352665629),(1828,8187813936),(1829,1121523864255791257),(1831,1139543209292456105),(1833,1572993),(1834,563012080190840879),(1835,8892402621749917253808),(1837,8187813944),(1838,1139547611231740086),(1839,100616455241785),(1840,222654258888719),(1842,139104395854000),(1843,1071986467243679917),(1845,130855441146029),(1847,623997044361407791257462661287),(1848,76473745654671270393635016),(1849,824242854582894726),(1851,194076218490945),(1853,133606502359213),(1854,12282405030),(1855,8892402629994106716329),(1858,1135043460169924701),(1860,157242377297934),(1861,16643727447),(1866,211692274780913678),(1869,1099011912292032595),(1873,1819486138248028170),(1874,508957341333856303),(1875,12214525975),(1878,1071979321558933659),(1882,9187564047072390217897),(1885,9187451442788792991913),(1886,136905372786861),(1887,576510785988304918),(1891,16912711773),(1892,12987642871347533578327),(1893,102816485367922),(1894,1139547061072363632),(1899,6899906536868456636566),(1902,9187564045974891733137),(1904,139100771680424),(1905,16980074664),(1907,134702188167317),(1908,9150404794861318774800),(1909,1071986468384489611),(1918,1139544860908748968),(1922,6937420966373134871370592548429897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23443e38be119cd 0x17044d847c7913e 0x1a743e388270ffa 0xa442b987c78f42) (w 0x144422e84690bfe 0x1fdc0be80030e12 0x33d432d850f09d6 0x21bc28a83650772)) (q (w 0xda42c186aa82fb 0xb7a384c17706be 0x1ff63d0869d1b6a 0xbec68581790261) (w 0x6946f2803d0ffa 0x163c105820114b2 0xaa41488a610bf2 0x21645de8854807b))) (q (q (w 0x12543fb82df18fe 0x1e8434e803d0dea 0x13ac3fb82910f8e 0x33d43ff86750e12) (w 0x10141fc88c71042 0x21bc28a834f0a22 0x143c0be83b90cb6 0xc2b98730807b)) (q (w 0xd9428784eb007a 0x69201ec51510de 0x277425e81bb0832 0x82c0af8a010826) (w 0xfe438481390b1a 0x14541a78511080a 0x57e15783b90cb6 0x5e622e84691be5)))) (q (q (q (w 0x19cc2c684870af5 0x14441fc840502be 0xee40bc8a6f1be6 0x21bc287803d055e) (w 0x36d412b8c50807b 0x7d40afc821106e 0x29844e685f30b1e 0x6b4403417d93ce)) (q (w 0x12cc42b450f90aa 0x279c275817d092a 0x17cc4e6417d8fee 0x231c0be457b94c2) (w 0xfe4202803d0a6a 0xd3c288886f10f2 0x21ba0bec65b0772 0x14540be870986ca))) (q (q (w 0x2e144fc8a4482fb 0x14445a7845d08d2 0x1a2c410473190f2 0x368a345c9e7107a) (w 0x11742348b8513f2 0x1a2e275868a8f8f 0x2e141428edd0349 0x1fd423d8139080a)) (q (w 0xa163398ba9169e 0x6b43fec0ef122d 0x216c40687db0496 0x144432586cd105e) (w 0x1fdc14287c70d16 0x196c28a87310006 0x5f4339881113ce 0xa1608c803d0772))))) (q (q (q (q (w 0x14445a784691399 0x15cc0af44698cb6 0x21e42c687f703ea 0xa14234840507f2) (w 0xf408c89e71022 0x1c240be86730772 0x16c43a541198a2a 0x57c6cf8d5882bf)) (q (w 0x57e43c85b10d9a 0x2ebc0858ba30b1d 0x277a0bec4130af6 0x5f43bc858302ee) (w 0x101432d85150cea 0x14440af887907f2 0xf41dc811902f2 0x35f45408ba282bf))) (q (q (w 0x19cc2c681391b3e 0x144420283f902be 0x46401e886f02f2 0x4661f08536807b) (w 0x3afa01ec03d1065 0x4e63e686e701de 0x1c3a0afc7d70079 0x1ffc6da842f10ea)) (q (w 0x1bd441b88350a9e 0x144c3fb82831076 0x57c01e834f1a0a 0xf9a0bbc7e9129e) (w 0x2a8c4a0842317d2 0x220470a417d8b36 0x32fc12180850496 0x1bdc4674283840e)))) (q (q (q (w 0x20dc2a78283034e 0x114294829102fa 0xc43c85130f22 0x1bd43ff88350272) (w 0x1fa4419883b0fc6 0x21bc01e81770ce6 0x4e6410894f02be 0x21ba0bbce410e15)) (q (w 0x4e601e813906e2 0x4e20bec8ef0a45 0x4e601e886f06ce 0x215a141c1e71719) (w 0x1752142c495108a 0x12cc14285b10ace 0xdbc1ff81a513f2 0xd3c289866b06d6))) (q (q (w 0x13ac68287f70fd2 0x4e40af861110de 0x11ec473415f807a 0x6941ab89f9050b) (w 0xdac1b783f90b1a 0x19cc30885130cd6 0x2e144fc8c6c8773 0x57c1dc845d08c6)) (q (w 0xf409c861110de 0x4e601e886f06ce 0x4e20afc2cd0349 0x4e601e886f06e2) (w 0x1eac12b831110fd 0x208441d88370f9a 0x21b46ec43b9929e 0x208441b818707c3)))))) (q (q (q (q (q (w 0xee61dc87f68827 0x354c22ec3230349 0x144c43c83b90832 0xdbc0bc82af09d6) (w 0x4e4437803d0a6a 0xee601e886f06e2 0x28044ee81bb0435 0x16341b5820b034a)) (q (w 0x144c20283f910f2 0x4e41b781790fae 0xee41b88673007a 0x21ba0bcc03d10de) (w 0x5e601e817906ce 0x367c36a8a4f05e5 0x18441578df306de 0xf409c817910de))) (q (q (w 0x29841a78afe807b 0x26dc41d4139807a 0x32cc084800a82f3 0xb34179434f85f2) (w 0x10160d28d5b0773 0x10140da8c9905ed 0x362a20cc673080b 0x29ac3b24469804a)) (q (w 0x1c60d680708a23 0x1ffa28ac61313f1 0x73a2bdc8311442 0x73c6984583804e) (w 0x323c60982448cb7 0x20cc215846e8d17 0x3722237c831107a 0x1c8a366c18710fa)))) (q (q (q (w 0x1fda251c4a3094e 0xe3417d824b08ce 0x363a384c38f1bb2 0x31542b842a5854a) (w 0x1cc609e81888e47 0x2ffa3a5c0eb0d31 0x5646b947798b6a 0x159c1928b8e8f8f)) (q (w 0x14004810e8faf 0x113c0638718904f 0x115c05e8718818f 0x115e2d98a28889f) (w 0x1d5e00387571875 0x61a422c59f19c1 0x2f60758115017a 0xa8242ac40116c5))) (q (q (w 0x21a2150c60f0de2 0x1d444e9460f84b2 0x1d4639a84748de3 0xab46bc4857884a) (w 0x21be0128cbe90d3 0x3a6a43ec5bb0a95 0xc94179487f8c06 0x234618c82f29103)) (q (w 0x35420adc15b0a39 0x30b44b448f58006 0x159c56c85da9203 0x4f449149078ce6) (w 0x2d4412849118536 0x52c09f88ea922f 0x2476166864091d7 0x89c05c49238c3a))))) (q (q (q (q (w 0x7f43bc492f8442 0x8740d24779834a 0x190416689f9127b 0x25260af8640928f) (w 0x17024a7c3d30c7d 0xa6c17245c1913e 0x258e65f87f692a7 0x39c24c0cd030c79)) (q (w 0x3af40d2498d8b36 0x2646542861d16ee 0x39607286cd1029 0x1b36729838d00f5) (w 0x267e2c483f71549 0x18f433685651251 0x16c1f983dc9347 0x133441c816d0852))) (q (q (w 0x36e40a083531c8e 0x20443f184bf0ba2 0x4e202dc73d0e02 0x340402d89a31b5e) (w 0x23bc29285230782 0x1c2c38687130d72 0x19b41b784eb071a 0x159417d832706fe)) (q (w 0x6942d4863d0c82 0x20ca02dc74f13b2 0x4e641c864f131a 0x16c30885310305) (w 0x27640d28e531042 0x2af202dc9910e9e 0x1e7417d840d1366 0x13ac49485650c8e)))) (q (q (q (w 0x26640e688211ca6 0x16c42cd858900da 0x35dc657406d931e 0x187410e81a50ace) (w 0x394c410898f00da 0x14c459f86d480db 0x2084352870b00da 0x2d2036ce531322)) (q (w 0x204410387f71b6a 0x7d43db86510496 0x31ac4c781391072 0x174209cc8211ca6) (w 0xb344d181a506de 0x14c45bb86d50c22 0x264402d859b0272 0x13542c7405b80da))) (q (q (w 0x17442d1821d143a 0xc6c0f782af034a 0x18442fd85fd18d6 0xb8a036c6d51296) (w 0x8dc371869d01de 0x81c3fb8db504ae 0x1ffc328881103ea 0x95c3fe41398f9a)) (q (w 0x23fc3fb8db50283 0xbec6f887cd0272 0x2dc432287ff1072 0x208472981a50ad6) (w 0x2b941b5805b106e 0x20cc328881116be 0xdbc03688390c9e 0x1b441c86511022))))))) (q (q (q (q (q (q (w 0x199c1b58cc28273 0x1b441c86511022 0x326a09cc1390b46 0x17246cf87711b6a) (w 0x14a441a85930b46 0x36d41938d0082db 0x23bc6e785370a46 0x1c2c38985d10eba)) (q (w 0x13ac0d2838b06de 0x95c0b68a87059a 0x14a441a88211ca6 0x7bc2a682fb0a62) (w 0x17442688d0482db 0xb340d2836f12d2 0x168c0af4183950e 0x1fdc2dc818303de))) (q (q (w 0x18440f789cd02da 0x4e429886d51296 0x1b209cc05b106e 0x305c771406d8a5e) (w 0x6942b18b7482db 0x81c1b7816d1246 0x1b441c86511022 0x19441b7881082db)) (q (w 0x60e09c806d1072 0x1cd44d085e908f1 0x20c4079838b0e16 0x208441b82571ca6) (w 0x7363e687ff1072 0x146c1d68b650745 0x7842a483a5039a 0x27e4322861b05f6)))) (q (q (q (w 0x6942b18b731776 0x20cc408836b0306 0x1b441c864f0ca2 0x4e40b687f70b6e) (w 0x2c3442d406d80b6 0x5b60da84b48273 0x1bd44104183864a 0x127c0788474839b)) (q (w 0x1744375881087bb 0x34342a343f39066 0xece33985750766 0x1ada214c4f515cd) (w 0x19cc6fe447983fa 0x16a6627879e89eb 0x187616a82c70bfd 0x191e33981fd1909))) (q (q (w 0x193e17b8b790c89 0x14fe2e9853f0485 0x148a2e9cc0b1835 0x1d1c2e246b789e2) (w 0x1b0c35f88830e16 0x11ae23580e68b8b 0x25ba371c2cd17a1 0xc25d432b8656)) (q (w 0x252e5418a7a8dd7 0x8cc171496f8ac6 0x9142c182429323 0x9e01381d08b07) (w 0xada0e8cb510da9 0xf7c4a040d981b2 0x118c25d42b78b42 0x26c618488a09347))))) (q (q (q (q (w 0x5aa4d9c15909cd 0x241a4dbce23179a 0x176a4dfc9f90fea 0xf7c6b449c7969a) (w 0x113402b87189397 0x24545e98a910186 0x1a840c480130e82 0xf0409e8acf1182)) (q (w 0x295238cc79d142a 0x24b45e049d183ce 0x1b1a496c49d0a4e 0x14c46c649d98a5e) (w 0x924049828e93b7 0x27c610289e79a0e 0x20fa3cfce530f3d 0x28164ed8b730906))) (q (q (w 0x206250cc5b90489 0x297a510c84d0296 0x95c11b4a298536 0xc843f683989457) (w 0x19e633c88c08fdb 0x16a51bc26f182d 0xf340594a3f93c6 0xea2023c3a3008e)) (q (w 0xf840c443bd877a 0x1b22521c66f07c3 0xb440d24a4981de 0xfe01f8130949f) (w 0x238e73281eb11c5 0x25623aac39d0ea9 0x32fa52cc30301de 0x81c2dc824503be)))) (q (q (q (w 0x29860818e7294bf 0x4ba52bc8ef14ad 0x34a2052c131014a 0x4dc1f04a6b80ce) (w 0x64e12b866f0326 0x26821f0c5df08e9 0xc0c17145df81de 0x20c1ef8b629343)) (q (w 0x22742744a7783ba 0x1fd472b489d89ca 0xd9c60189e894f7 0x14f615782310a7a) (w 0x276a118c23114a6 0x16ba4edc2ed055e 0x190c5b18d890742 0x276c41f85630906))) (q (q (w 0xba4157819f04c2 0x2502241c067040a 0x119c4db89f1044a 0x1412033c0670b76) (w 0x36742b8839f07a6 0xba4282c2a3055e 0x190c7138c8e8c87 0xa8c157848300ce)) (q (w 0x8c410282ed05d2 0x8c62dc8cc080cf 0x228c69982ed197d 0xdc4111448385d2) (w 0xdc40cc40b18162 0x2c613e80b10447 0x2c41b38b2d0515 0x361c1ce8d3303e6)))))) (q (q (q (q (q (w 0x32840d240b187a6 0x32dc6ce85310162 0x7c17682af07a6 0xba42418673005a) (w 0x2c615188a30206 0x15ac2b08dd70349 0x2c432086451b12 0xe7c1748673055e)) (q (w 0x25ac4cf40b18546 0x5c423a428b8ce6 0x257c5678737011a 0x192433d8a4b0f42) (w 0x24cc53b86a882e3 0x1a41ab837103d6 0x107430d86850c7e 0x26340d283a3106e))) (q (q (w 0x5c441e8ca1146a 0x12fc5b488391a02 0x3407482a30686 0x2c4339801f1a66) (w 0x42c29882e90206 0x42c28e88a3055e 0x13043e940b19146 0x1fda0b8c84b1082)) (q (w 0x752058c4830162 0x23e43564127824e 0x42c28e4483871e 0x190424a88468ac3) (w 0x1dfc41c85ed0c06 0x15843e3889b0f42 0x1574100836f1806 0x32dc2b18529034a)))) (q (q (q (w 0xa4433980b10a96 0xbb417482a3055e 0x1902058c8a3005a 0x11266ae844908b6) (w 0xa242b0cca50b99 0x1b1453b8967015e 0x66456781871232 0x16dc282819f03d6)) (q (w 0x34cc0748c030046 0x36742a68675003e 0x138c1ae813719da 0xabc15682a30892) (w 0x228c081810b024e 0x2c429a80b105d2 0x26b42bc866c824f 0x7521aec4e309ca))) (q (q (w 0x49c1ac835d0cd2 0xba415682af0cea 0x228c058810b0206 0x28546928474824f) (w 0x258a1aec7a10e6e 0x228c1748d3305da 0x24b44114127824e 0x95c41588250f96)) (q (w 0x3444027854d0b9a 0x109a027ce530a4e 0x20cc418808d081e 0x13c4af88371a02) (w 0x259c39b88ef0a6a 0x5c43d187a11182 0x342db8e53035e 0x2c409381030cea))))) (q (q (q (q (w 0x3a417488a30216 0x34cc1768963055e 0x902027c8a305d2 0x8a058c6ff06ae) (w 0x5c61b381279806 0x34cc02780b10a79 0xa8c17482ed1146 0x2c61fb8854809f)) (q (w 0x14c40d281ff0dad 0x7fe6ce89b70ace 0x14c41f189e302d5 0x82c4c7859b16c6) (w 0xfde174804f055e 0x109e5a78b51021d 0xa8c15783f703fd 0x14120ffc04f05d2))) (q (q (w 0x19c4a8824103d6 0xba415182af1b3a 0x13c10281ff05da 0xabc5028ee280cf) (w 0x1fdc033804f05da 0x816244854a80cf 0xa2463888e91041 0xfde63b88368483)) (q (w 0x190421383f91b05 0x43a224c00516de 0x2c5c29ec0030a36 0x5c41c345cd800a) (w 0x19c5238505033e 0x190e17482a303fe 0x15ac1d183e316c5 0x190c771861b0cce)))) (q (q (q (w 0x19041ab804f055e 0x35b2321c2e90c8a 0x19a6771866716e6 0x89c0cc8a310481) (w 0x2dcc0d283630442 0xe8420e81cb0a62 0x19a46018d89073e 0x190432186730006)) (q (w 0x19c116835701d2 0xabc15182e903fe 0x67c52385048483 0xe841ce88f51862) (w 0x8b40028241084e 0xab402781ff00ce 0x7fc033817105d2 0xd9c729862282e3))) (q (q (w 0x3a4120849502e2 0x8b41ab84490b9a 0xab4174804f00ce 0x60441b4171855e) (w 0x5c41b281af0483 0x8b41ab84490b9a 0xba402781ff00ce 0x120a027c2af055a)) (q (w 0x20f4410883304ae 0x82c0e54067906e 0x1dc02541718ce6 0x159c6ce404b800a) (w 0x95c55e4077864a 0xab66c88e6e83ff 0xbda174ce5300d1 0x6941928077055a)))))))) (q (q (q (q (q (q (q (w 0x1de02782a3055e 0xab63fb8cf50045 0x19cc0d2826b045d 0xd8c1ab89e90546) (w 0x23fa117c36719ea 0x1dc11742a3840e 0x28a03bc36306ce 0x21474a40a386c2)) (q (w 0x35ec04181f5008e 0x43c4138197073a 0x120430983650976 0x77c6ce8b710c7e) (w 0x1fdc60c81a103ca 0x3a40d38ab10fda 0xd8c051800305e6 0xd9c19080771bc6))) (q (q (w 0x28c1b382ac808f 0x1dc1788363008e 0x2d8401e40478e52 0x1a043c440778ce6) (w 0x17ec2678ab68147 0xc7425a422f8f22 0x694156c26b036a 0x109e1bc8375063b)) (q (w 0x112618b82c71aa5 0x2902241c2a711a1 0x33d457b44498892 0x109c02384bf01c6) (w 0x28bc3fb831d0892 0x25a224c7f7084e 0x11c408450591b2 0x99433989968b9b)))) (q (q (q (w 0x230435088c88c47 0x38c67a80850c87 0x188c25f8427008e 0x11263fb84490b9a) (w 0x173613286731555 0x36ec42686a10cf1 0x8a44d4895d010a 0x214c40a85cd06ee)) (q (w 0x994156867301c6 0x126c13c8188855b 0x47c4608a150d42 0xddc4d480851022) (w 0x109c41d8cf50ce6 0x34e208fc51b008e 0x47c15645cd8ce6 0x11247638047084e))) (q (q (w 0x47e1bb822d084e 0x2c042ec80a71201 0x25c0ca8d1a814f 0x230407188d90a36) (w 0xe641bb86bf0e8e 0xc841bc822907a2 0x99433989a9008e 0x300a156c6a1023e)) (q (w 0x8a44d482ad014e 0x47c19083790732 0x1cc2053c2650ce6 0xab633989a9010a) (w 0x146c6e581950a09 0xab460f818b102a 0x21411482650732 0xddc3f186731352))))) (q (q (q (q (w 0x994023832107a2 0x1f22053c11f014e 0x2f5c5ea411f9122 0xab6339861d09b2) (w 0x259c41b854f0ac1 0x216a1bbc8350f46 0x1f0a1e8c8170c9a 0x14163e288610f26)) (q (w 0x20643d88a790f25 0x146c1e885050c9a 0x20ec4b0837701c6 0x9cc1258047084e) (w 0x4740d5437784e2 0x2dac195851b087a 0x11c49b80e3151e 0x1d1c59087e28357))) (q (q (w 0xcae24d86fd0d7e 0x20f213cc279159d 0xcae67a82790656 0x1afc3a38ec916f5) (w 0x15fc12280850316 0x24dc0718bab055a 0x19cc41d8cf50656 0xdd41b98e7d008e)) (q (w 0xab644480e9072a 0x2f1441e8ec70c11 0x2acc08e831504f2 0x3a402382ad0356) (w 0xb541b983751112 0x2e4c143411d862e 0x112467a8853109e 0x38c30e8ab31076)))) (q (q (q (w 0x121c2408107176a 0xb5408e84710a36 0x8b4023837506e6 0x334c1bb411d9112) (w 0xe6473e82d510e2 0x8b418b811d00f2 0x29c18e4079814e 0x3ad4093407980f2)) (q (w 0x1e40d287f70ce6 0xa0c68440a78642 0x1f5208ec4c303be 0x210c42687eb0a42) (w 0x139c20680230d0a 0x2a1c0ee857d0166 0x7c45048d330bf2 0x43c0cb8a0303aa))) (q (q (w 0x12043088dbf104e 0x378c17b8d0901a2 0x4ec03c80030fee 0x36dc08e837b0732) (w 0x29c1908047034a 0x199c6b7886a823b 0x130c08e8cd31216 0x1e40d280a71b6e)) (q (w 0x20f2023c321008e 0x1fdc011867b06f2 0x8a023c04700f2 0x11c03c87f7072e) (w 0x29e03c89e8808f 0x4761cb8db70629 0xdd460140a7814e 0x11da023c0a7008e)))))) (q (q (q (q (q (w 0x24d2053c49d01e6 0x4740114127990e 0x2972011c1270fee 0x8a0cbcacf15be) (w 0x27a2011c1271c56 0x8e0118079008e 0x2a32023c4f114a1 0x13c17b40798a82)) (q (w 0xbc01689dc824f 0x277c10e8da8805b 0x21a40698a6c8357 0xbcc0d582f883bb) (w 0x150c10d41ab855e 0xbe40d582f50b72 0x776157800703ba 0x1f3441881291851))) (q (q (w 0x61c05780eb01ee 0x15436e869118e2 0x1afc4478a2b1c06 0x83c11382210e16) (w 0x95c0d28da50716 0x3441b8821059a 0x1d140bf86f1000a 0x16e42a187f7139e)) (q (w 0x14d41a180231ca6 0x78417d81a70cea 0x4dc15782f905e6 0x137c2c740558356) (w 0xfd431c8491088e 0x7741ad836f0452 0x6940168a0d0356 0xbcc0f085fd05a2)))) (q (q (q (w 0xb633a82af05f2 0x208441e89050fc5 0x5540ae836f1066 0x8c016800b034a) (w 0x7840d5867503ba 0x180c506842505f2 0xbcc02a85fd05a2 0xbec6be402d855e)) (q (w 0x1c2c419838d0f4e 0x61c36086bf0852 0x394c41087e3107a 0xabc1b681fb026e) (w 0x3a401181a306de 0x16e420987f680ab 0x14d407480231ca6 0x4a601681370cea))) (q (q (w 0x7740948a3d0015 0x21fc1ee41298cea 0x1c2c24f87351226 0x95c192838b1076) (w 0x20840d287cd1062 0xbec0118e53106e 0xb342dc8d7d0fee 0x4a46be81030216)) (q (w 0xb433a853500aa 0x19bc443842e805b 0x2e60cc80b880ab 0x176a094c49b1129) (w 0x126c29141558b6a 0x49e09382f082ff 0x19bc12a808b0dc1 0x5562b3815483f7))))) (q (q (q (q (w 0x89e1d18b4f0ff1 0x9e60dd8325024d 0x1cea143c97d0265 0x19bc23a82ad95a2) (w 0x10f42ff431781e2 0x146c507431d8c2e 0xcae30885fa8643 0x325a02dcdb700b5)) (q (w 0x1dc11743778b6e 0x47608e8e52845f 0x25d21c5c67b1641 0x1a146b543978632) (w 0xfd633d86b687a3 0x301a209c5b11bb5 0x1a040ab44278b76 0xa8e11482a282af))) (q (q (w 0x3ad2025c19f0095 0x16d434544298662 0x5063438140888f 0x14fa224cdb7147d) (w 0xe7c16144df8b66 0xe7e34387088587 0x1712282c6891779 0x1a2459a45218d06)) (q (w 0x150e34188748a7f 0x1dba033cc0300cd 0x394c1c745618d06 0x1afc385858f8712) (w 0x2862304c18b0b8b 0x189c0ab4623840e 0x19a62d88ae082af 0xb0a33cc31b16b9)))) (q (q (q (w 0x4243ab42c38836 0x1a0e25982768837 0x1a160a78053174d 0x1c1a343c55d171d) (w 0x2fc15046898cde 0x45417082c108b2 0x127c07983090d12 0x1e1c39d86fb0d6a)) (q (w 0x12543a840bf8e6a 0x127c18b42a18e16 0xc5e0ae84608583 0x1e222cc24b1c51) (w 0x16cc34340798792 0x11861c688208793 0x320224fc98b14bd 0x262c4a189af044a))) (q (q (w 0x2c0e181b90412 0x12142fe884910fa 0x19cc50d852f0886 0x127e24f8cb4844b) (w 0x33440d2855f084d 0x27646f486aa8d0f 0x22f40fe82a31946 0x1a1e2978687034a)) (q (w 0x1a262eb857f1931 0x9a42ec8d290b19 0x1a2e2cf81fd11b6 0x1a4669083c70e19) (w 0x2a92354c1711969 0x322412245af8b5e 0x175235ac98b0d5b 0x16744cf85d914fa))))))) (q (q (q (q (q (q (w 0x11c41e45d598de 0x33d428d88330ae6 0x17ec3018b071762 0x146c55285930876) (w 0x123a023c6730742 0x192c40646b78052 0x1f4407788028daf 0x1f6c077880c8dbb)) (q (w 0x1f24188881c8dc3 0x12141128c448de3 0x11c3398a970c4a 0x19cc4c146fd855e) (w 0x311a384c3a30e0f 0x1c1c0d283a3093e 0x11c28d86731942 0x123a37ec6fd055e))) (q (q (w 0x1c22383c5fb0c6a 0x11c33986fd0ed6 0x109c0f58c168dfb 0x147c1b687e28e13) (w 0x20cc4b686f90d42 0x152c0d3851b01de 0x1f3415787ff0ce6 0xec42a581bf034a)) (q (w 0x1bf442480030ce6 0x262410089d88dfb 0x7940d28c910ce6 0x180424285450a96) (w 0x1bf628d86730dfa 0x1dac1d1821d09e9 0x15140f281a5008e 0x19cc30084850a96)))) (q (q (q (w 0x1a1c2d1886a89eb 0x7940d284f50d56 0x180424285450a96 0x13d637e851b0ce6) (w 0x1a1e10182291285 0x1a4641986911021 0x6940e386870015 0x110c15a854b037a)) (q (w 0x19cc37e84f5090a 0x1c362d18e7a8d0f 0x152c31b848905ed 0x1912394c6730a8e) (w 0x15122a0c47f0a82 0xbb417385410e0e 0xbb62fd86730e52 0x16ac0de820505ed))) (q (q (w 0xbb4312870d034a 0x17ec27a80470ce6 0x240c6dd42058d0e 0xc2442842ed9b72) (w 0xe4c32984d3178e 0x7d404288110d1e 0x258469e89431a1a 0x7c40988e130abe)) (q (w 0x151c3088291034a 0x67c2ea85748a83 0x2c741d186110a82 0x6941bc83388a83) (w 0x152c23f854103de 0x11c28d86730a8e 0x81461b80d1019a 0x17ec30884f50dfa))))) (q (q (q (q (w 0x8344ec40cd8d0e 0x72219cc19f0372 0x33419c81a51946 0x30dc00480070a36) (w 0x33637e8687040a 0xf5c0d2821d13b1 0x30dc00480cd152e 0x146c37e8687040a)) (q (w 0x8a455240cd808e 0x19cc0cf8571073a 0x1f9c56987f08393 0xce609f8832840b) (w 0x1b144878db50479 0x21410283390312 0x110c242800b0062 0x5c41ab8601090e))) (q (q (w 0x1fdc6018cb9070a 0x35040fa86351272 0x7240d281f10ce6 0x146c06680610c6e) (w 0xce62b9880e840b 0x8ac55243859806 0x21463880b300fe 0x7c40f58205070a)) (q (w 0x1fdc0e4828b034a 0x33428d86730006 0x7260fe858280ff 0x29f46444205834a) (w 0x19cc102422b8ce6 0x3b9c23e80e6840b 0x11f656a883287af 0x4cc1eb818f194a)))) (q (q (q (w 0x11c1c28de50262 0x341c042851b00c2 0x8140f281f11a1a 0x18d431b807f0456) (w 0x1fe0308673019a 0x1622115cca51149 0xf5e339840907fa 0xff604280b30455)) (q (w 0xf5c1fe826d0455 0x31bc0fe81a50516 0x19cc3228495169e 0x146c35480e31806) (w 0x19cc4e88c8887fb 0x102465e82048813 0x7a40d244f58ce6 0x234c637824703fa))) (q (q (w 0x23941fe8b4f095e 0x19cc04284f50c8a 0x191424a822a83d3 0x322452a826d0812) (w 0x1aa40718c030ce6 0x239419c422b8a36 0xcd419c43fd9806 0x7a4115820507fa)) (q (w 0xe120f4cc03019a 0xa2c0f6840918f2 0x146c0cf85af07ae 0xd5c52d41ed8ce6) (w 0x7b4322847b0c02 0xc339819f1a82 0x32120f4c1e90fee 0x1fc0f481a5127a)))))) (q (q (q (q (q (w 0x2a54363407f8ce6 0x21cc0b886a903d3 0x146c03f86ab0c4a 0x9e40d2407f808e) (w 0x2c537820103db 0x5c415789eb0d8e 0xa2e01183828457 0x33403f84ed0456)) (q (w 0x72c10e851b008e 0x191c1c1422b8ce6 0x8ac28d86a9066b 0x1b1a03fc07f0046) (w 0xcd2115c6730d6a 0x1aa443983858046 0xf5e03f86030a36 0x2a540b8828b10e5))) (q (q (w 0xf5c2fe86731a82 0x32120b8c07f0c06 0x7a40b886730406 0x1fc30185fd07ae) (w 0x9e4312407f8a36 0x5c627689eb0016 0xb0c0f4cc710671 0xe8c5a78e53075e)) (q (w 0x5c43fb80030852 0x69402386c7041a 0x19cc2ea8aa50b3e 0x18020b8c51b00fe) (w 0x35c2101c4430566 0x31c43a980310dd2 0x121c16180730132 0x33d402083af08f6)))) (q (q (q (w 0x2c0b883a3152e 0x1b1c10681f50406 0x2a942cf81a5008e 0xc28d86730baa) (w 0xe0a018c07f0fee 0x167c4c48023147a 0x1fc28d85d5154a 0xce2020c0310ce6)) (q (w 0xce2039cc7119ea 0x31c403984291ca6 0x1fdc23d84850586 0x69402383a30006) (w 0x146c2ea8aa50b3e 0x1ce020867300fe 0x191424781e711ad 0x4340398a97169e))) (q (q (w 0x241d185690082 0x11c0018031000a 0x2a942cf81a5019a 0x146c03f86730baa) (w 0x189421483348063 0xc424f804710e6 0x1754552859f034a 0x106339851b00fe)) (q (w 0xc4020849f0709 0x1754552859f034a 0xc6339807f0a36 0xc943a781df19d1) (w 0x1ce0ef8a748083 0x25a03fca490f99 0x1e2a004c0070012 0xb941718099857a))))) (q (q (q (q (w 0x300c2148cf482e3 0x22106c6731ca6 0x9bc1228447138e 0xc0838da68517) (w 0x4ee23d813a8587 0x217a19aca23150d 0xce64038829060a 0xe1641a8d611075)) (q (w 0x1f8c1d7c4f30e31 0x220c1c281cd06f6 0x204441b85d10f42 0x190a1ebc9611066) (w 0x37d442843fd8ca6 0xc428d83d68813 0xf5e4398603019a 0x20da242c5d50cd1))) (q (q (w 0xc7c3fb82e919b6 0x1a9404280e90ee2 0x8c32983fd0d92 0x13d64b088331022) (w 0x20d22a0c3111121 0x168c0d2883b09ea 0x146c2428aa50b26 0x1adc18f44f58ce6)) (q (w 0x32cc08584bd0bee 0xf8c0d2800b0586 0x19b42c4886b043a 0x13d41ce8c6f0b42) (w 0x11c03b83d709da 0x146c0188485019a 0x4ec19a40478ce6 0x1dc023832b18d6)))) (q (q (q (w 0x11ec4fc40478062 0x1dc308832b066a 0x177c3ec413b8062 0xc7e405885f105a) (w 0x1692195c5cb1069 0xe34195870b02ca 0x1fdc2e0831f1042 0x19cc242849f0006)) (q (w 0x27ac2fe82910a36 0x19b42c980cd0276 0x11c03b83671ca6 0x375456e431f8062) (w 0x18e1af816100c6 0x146c023849f0005 0x396c41041618ce6 0x1eac1c288be8657))) (q (q (w 0x1c3c389888311de 0x180c2428821071a 0x19cc1b385c11ca6 0x4ec023851b0062) (w 0xc40b08371019a 0x2772066c31f008e 0xc7c2fb80cd1152 0x162a066c047090e)) (q (w 0xc433983570cce 0x11c06685fb0c02 0xc6018804718da 0x11e45287211725) (w 0x17043d58b151041 0x17642b840cd9ca6 0x18fc25584af1162 0xc19b80cd0c82))))))))) (q (q (q (q (q (q (q (q (w 0x32e42978969040a 0xd8c1b68c330452 0x19cc2fa82af1dc6 0x33601881a50a36) (w 0xbcc10280670fed 0x180c312848f0c72 0xe741d085ff076a 0xf9c6a484430bb2)) (q (w 0x1314035800b1a52 0xdb4110822912d2 0x146c339852f06c6 0x6940668c9106de) (w 0x14bc10240678062 0xc40d2826500d7 0x1fc40840cd8046 0x20cc3ff831500ff))) (q (q (w 0x19c28d80cd0006 0x3360d283790046 0x208209dc229150d 0x21420b0c83d0d22) (w 0xf1c408420587f6 0xc145124315907a 0xc110806a863f 0x1f32035c031034a)) (q (w 0x1ffc36588210cb2 0x19c28d83359ca6 0x1ffa035c0cd00d6 0x29c203fc83300fe) (w 0x168c110852f11b2 0x28742fa82f31402 0xcde03b813b0682 0xc563cf83151065)))) (q (q (q (w 0xcde28d833701c6 0x230435088c91065 0x19cc7298245010a 0x1ac19b800303fa) (w 0x38c01881a5019a 0x5821a0c0670a36 0x19c06683410496 0x58603388110a36)) (q (w 0x24ba1a0c2670245 0x25c06d81250242 0x26a446c8a6b0016 0x58c1798cb30442) (w 0xdfc2d185f50be6 0x41c0b08a1d12d2 0x33403583370006 0x146c33981a500ce))) (q (q (w 0xbe2033c03100ee 0x6d44f28a010cc6 0x2fe2035c0670ce6 0xed2066c26d0ce6) (w 0xf5425e41079372 0x41e19d8107091e 0x102c2068e530cb9 0x1254446813702ea)) (q (w 0x63c070879701b6 0x21406681070086 0x386339826d048e 0x1741c9870b1bb9) (w 0x62c4af86bf09a6 0x185c07080e90202 0x2a1c33683810bea 0x81c2bf8587010a))))) (q (q (q (q (w 0x146c3398243048e 0x14bc729819f00ee 0x334005844300d6 0x19c13681230062) (w 0xe04080817a81c3 0x2c0cf851b066a 0x3840f081e3019a 0x19c136812300d6)) (q (w 0x20cc27987e280d7 0x62435f87470a46 0xe741da848f092a 0x3524333894107ce) (w 0xdc45db85ff026e 0x188c10388cd010a 0x14bc729851b00d6 0xc4066800b0886))) (q (q (w 0x1ae033826d0246 0xe0c1038151176d 0x334005819f070e 0x1ac033826d0246) (w 0x176c2bf844680d7 0x1452070c67319c6 0x27dc5ab41078956 0x1dc3088a87020e)) (q (w 0x150c387412180ce 0x3ba40d3854f071a 0x90c3d787c10f76 0x20dc34f824b04c6) (w 0x164c2bf88211ca6 0x3582092c52f0cda 0x1ef4774838d110a 0xe120b0c7c10f76)))) (q (q (q (w 0xe3c3878883039a 0x58441b8e5304c6 0x49430188211ca6 0x14bc03b86730242) (w 0x20ba092c06b0062 0x49423e41619bee 0x79c59e41258a36 0x22920b1c1b51126)) (q (w 0x23cc41e81210dce 0x5ee1318e530ca6 0x60c17881eb1375 0xcd60da819f1b3e) (w 0x212c3e8854110a1 0x1eec2a087a8866f 0x146c19b817b0f82 0x371a0bdc0310a5e))) (q (q (w 0x213442f887b0ca6 0x5ee652851b02f6 0x1bc440b811f1031 0xcd4410817b103a) (w 0x329409282c302c6 0x1ac018852f00ce 0x12d42bf8e7e823f 0x9bc33981b504c2)) (q (w 0x3a1418f807c824b 0x125424788bb0ffe 0x22943ce870b0d42 0x1dc28d86a51182) (w 0x2a6c204407d9ca6 0x22ec301848f092a 0x146c03e80e31332 0xa42a6820700ee)))))) (q (q (q (q (q (w 0x21441085d7199a 0x91c2bf8587012e 0x5ee3398c8f1a0e 0x123c0748a1f05c9) (w 0x1f2130c2910bf2 0x2f7c2ff80e3090e 0x2141e687ff04c2 0xa2c122841f15ba)) (q (w 0x18942bf857d0b3a 0x32bc2eb88d702c2 0x5ec0d381e5036e 0x384211851b0ce6) (w 0x19c08f826f024a 0x1ae03580310a5e 0x19cc2b38689171d 0x1f6033826f0062))) (q (q (w 0x38403e840d00d5 0x19c08f826f024a 0x2ae2035c0310a5e 0x15cc023c8a5008e) (w 0x1b8203ec0031ca6 0x1ed208fc6dd0e42 0x1ffc41a882103f6 0x238a092c5c10656)) (q (w 0x266430b8125169a 0x14bc033807700fa 0x1ac3fb80030062 0xe0c2fa899880fb) (w 0x7940f78b3d05e2 0x6ec3ba4125833e 0xe0c2bf89df02a2 0x49465785d7070e)))) (q (q (q (w 0x67c01880770ce6 0x38c023412580ce 0x1f6092807c808f 0x1f942fa8999008d) (w 0xc2978e531ab2 0x47c4ac404783ce 0x165208fce5302c2 0x256442c880117ba)) (q (w 0x170472988211026 0x170408f89990c06 0x92c1408c71008e 0x19c03b851b00fa) (w 0x1fdc00180310a5e 0xa040f4404780d6 0x47e090806700fb 0x379c35089731181))) (q (q (w 0x17cc24780e90316 0x2d3c1d189f9078a 0xbec5a6859d18e2 0x47c5c785db0bae) (w 0x394c28d867302c2 0x1ac00187f70062 0x48403381070ace 0x1043eb4107808e)) (q (w 0x19c3398047020e 0x31c407486088083 0x494125828100e6 0x19c03587f705d2) (w 0x20f4373871e808f 0x159c039c51b1066 0x1034471806b0006 0x176a083c0670082))))) (q (q (q (q (w 0x238c023810700fa 0x19c3398041081a 0x1ac00187f71ca6 0x1f34181876e8083) (w 0x208472987ff0ae6 0x20ec3738abe808f 0x1f641a88370f9a 0x11c09081079042)) (q (w 0xc3fb80310a5e 0xba2023c04100d6 0x334c674411f80fa 0x2a2c178412593f2) (w 0x367c09285f51102 0x496033819f0062 0x1ac3fb8003023d 0x14bc0208047024a))) (q (q (w 0x11fc32240418062 0x10a40394047907e 0x1ae020867300ce 0x185c0f78b4d172d) (w 0x238c4cc8caf06f6 0x19c13f807700d6 0x28445e1406b8082 0x2a6c40e40738cde)) (q (w 0x123c24a807305da 0x379404b80850052 0x17cc2a68d0d03ea 0x32bc6e088d90c06) (w 0x146c1b3859b1332 0x2d2c339842900ee 0xc070840d158a 0x1ac018852f0046)))) (q (q (q (w 0xa6020806704fe 0x167444682610ffd 0x250403181a711ae 0x242238c8f1b62) (w 0x297c103808514d6 0x2b140708029130a 0x14bc03580031696 0xc428d867304fe)) (q (w 0xa6020802300ce 0x83465285730f39 0xa428d8b4b1972 0xc0338041158a) (w 0x14ec40d835280c7 0x1e743af86a30572 0x69c2e887a10ce2 0x123c1d183a51372))) (q (q (w 0x102c2f98617111a 0x161c6f280810cda 0x146c0fa82090afe 0x2b140cf852900ee) (w 0x25845a58ca50842 0xd9c29781210052 0xc135832f00c6 0xc6020803100ce)) (q (w 0x17fc1ec8487052d 0x199c1d180e7111a 0xad446c80450b42 0x78c0db8009012e) (w 0xc4121824503ca 0x2b14210806306ce 0xc5a5832f04d6 0x10401180670ce6))))))) (q (q (q (q (q (q (w 0x146c03f40318052 0x8c01489610062 0x1041b381210082 0x27e430185188053) (w 0x192c57b871f092a 0xa4106803109e2 0x146c419883d00ce 0xa1449140298052)) (q (w 0x1872018c029058e 0x1060148e2d08f6 0x6840208b9f10cd 0x106340867b0052) (w 0x11601483751079 0x132c22680c30869 0x3945e18185122a 0xf0446087410d42))) (q (q (w 0x36bc38f864b0f3a 0x195c65c85dd08e2 0x146c014837306c2 0x2ee2020c0450082) (w 0x1162ff82cd05a6 0xb54031c029058e 0xb5401440678052 0x4c2022c2a9008a)) (q (w 0xa2035c47b090e 0xb4c03540738c3a 0xa4166802900e6 0x4d2033c067015a) (w 0x4ca039c12b0902 0xb242ff847b090e 0x1ce014807305ae 0x104033819b00c5)))) (q (q (q (w 0xa2033c02905aa 0x14bc32d4045808a 0xc4c24a812f1996 0xb2c16b8bb90c02) (w 0xc01481a10ce6 0x1140718cb900ce 0x116020819b0a36 0x19cc03bc2250cb5)) (q (w 0x91a03fc0290342 0x763398021003a 0x19cc039804500ee 0x19c00180290342) (w 0x1fa010c0410336 0x11ec243812d003a 0xb4416282cf0bfe 0x19c00180290042))) (q (q (w 0x18a00ec0410336 0xa40cd801d0c32 0x824005401d8082 0x29401b82450043) (w 0x11ec243844300d6 0xb1c2ff82cd05a6 0x19c00180290ce6 0x48c005401d803a)) (q (w 0xa416a801c808b 0x18ac25487ca803b 0x1c2c3508ab9144a 0x394c35288c1142a) (w 0x10472987730b82 0x15cc28d8cb9003a 0x396c4758a1680c7 0x19e2e08e530ee6))))) (q (q (q (q (w 0x2c4c32c8db91039 0x19c269839300ba 0x194c72d40679ca6 0x1c2c35f81870dba) (w 0x1ec15c86cd1b72 0x17fc1b5842500ce 0x18c32b8619058e 0x104014851b0b82)) (q (w 0x11ec48e401d803a 0xa430a85ff00c7 0x2bf43204067803a 0x1047298067058a) (w 0xc465c80290c2a 0x2e12033c51b003a 0xc403380e300c6 0xa428d801d0c2a))) (q (q (w 0x6b436b8970803b 0xdf42b940318272 0x200a031c029003a 0x146c18a4067840a) (w 0x18c00e837d0082 0x1d32035c0290552 0x20ec48a8a1701ea 0xf0456788330ffe)) (q (w 0x20ca039ca150f3a 0xda400e4077945e 0xdf403b407b8052 0x1fe28d8029003a) (w 0xbec30a89310fa1 0x214c51280671bba 0x18c7298803104a 0xa4020801d06fa)))) (q (q (q (w 0x10941f9401d8a36 0x52c03940678bfe 0x394c2ee86151022 0x1c2c00e807f00ce) (w 0x1ac72984710d4a 0x146c014804100c6 0x121c1dc401d80f6 0x1874014801d054e)) (q (w 0xacc70f401d8052 0x139463184e88053 0x162410f85908083 0xe5c45c800a80c7) (w 0x194440440678632 0x2f8c406406b8ff6 0x14dc0be876280e7 0x2c2472e407b8a9a))) (q (q (w 0x1fe0d086e30ae2 0x12546df8e770a45 0x250c02e89cd0ae2 0x19bc0cf821d06f2) (w 0x1ea040c0350c22 0x12545318529035a 0x31ac26987f71b7e 0x341419889f91cba)) (q (w 0x2041c081a50046 0x13ac337866b00fe 0x184449489b50a6a 0x38d4473407b806a) (w 0x12dc5ed8dee8103 0x1c2c42b85fe814b 0x3cc4f9838d0522 0x142c1c984d300ba)))))) (q (q (q (q (q (w 0x69419283310702 0xbec01a86110cde 0x19bc58840ad859a 0xbec3378461092a) (w 0x12bc41880ad06f2 0x1ec2758495096e 0x6941bc806c8187 0x30c166861113f2)) (q (w 0xf4c36a40c3806a 0x1ec0618dbf01c3 0x29203dcaf1006a 0xe743f481d106fe) (w 0x30e2c18002814b 0x294056c0ad03a9 0x7441889b506fe 0xd4308807b092a))) (q (q (w 0x174125890c814b 0x13ac03f837514f6 0x125401a807b0ce6 0x1cc444c851681c7) (w 0x2d2c42680850f7e 0x6941c089bf1a1a 0x25a46f88dbf01c6 0x1f9c1fc84bb0dd6)) (q (w 0x118c05285130fd2 0x184400e8673092a 0x2044329803500f6 0x399452b8712814b) (w 0x8842898b91071a 0x69402e83f906fe 0x251c1668b9f0b1a 0x19cc275866f0cd6)))) (q (q (q (w 0x1ec4fc822f0a5e 0x29436a82fb0c22 0x27e404040a5806a 0x2b2040c6110daa) (w 0x25a4040849516a2 0x184400e88310ce6 0x29426784d10a0e 0x1ee578803500f6)) (q (w 0x182040c26f02a9 0x138a052c61514fe 0x299c1f2848d00ea 0x1d600e8321087e) (w 0x1fa031c0a500c5 0x248c37183d30b36 0x144429b40a5950e 0x298c26980f3035a))) (q (q (w 0xad406a84e70726 0x1a7c41b40ad8522 0x940598ca50512 0x139c29e85cf02ea) (w 0xba417b83810ba2 0x1fdc05680230562 0x15f42bf88e70486 0x12ec501845b0a52)) (q (w 0x7ac2b181e503e2 0x19bc2a683d30c76 0x7441886730b26 0x2a1c2d08b510b36) (w 0x4ec05281a513f2 0xd4578861100f6 0x134c00a805c815b 0x237c06a84e70726))))) (q (q (q (q (w 0x7441888e70522 0x18444fc85a116a2 0xc94635857d0662 0x6940568dbf150e) (w 0x2bc403d813b014a 0x1c5423040e3806a 0x10943e784750e76 0xbec198832501c6)) (q (w 0x16845a880ad1b7e 0x744188a870cde 0x2940d289f9092a 0x2bc4308807b0276) (w 0x10944ff40a5806a 0x139427087cf026e 0x35c06a88e6815b 0x1c2c42b88e681ab))) (q (q (w 0x3cc00a838d0522 0x2b41c984d300ba 0xcc41928c6b0afa 0x1254052866f05f6) (w 0x27e45a7883116a2 0xd43088a870b42 0x174200acaf100f6 0x15f41d1845b09c2)) (q (w 0x546df8a0307a6 0x18444fc8b51169e 0x2bc454385a1014a 0x1fa00ac07b006a) (w 0x69416686e301c2 0x4ec543859b002a 0x5601a807b15e2 0x20ea01acc7d0ffd)))) (q (q (q (w 0x214202ec8350916 0x1ee00a881d0ca6 0x5b203fc20913cd 0x9dc41840a584de) (w 0x2e0a056c4950936 0x1f7a06bc095006e 0x1cfc0c340e19b72 0x39630889f881c7)) (q (w 0xeca073cea7159d 0x32c401411f8372 0x4860de81268197 0x175c2ec84df0b15) (w 0x270401e41258ce6 0x1c00e8cb08257 0x4d66d38ed6825b 0x4e6670840108ad))) (q (q (w 0x55636a80e502bd 0x7421d84ad0919 0x33bc6148b1c82c3 0x16dc297801d075a) (w 0x5d624d88a482db 0x113a061c6730185 0x16dc64a417b8786 0x146c21f8af282fb)) (q (w 0x4ee09d81548337 0x16c42cd8af50cd1 0x146c00e81ae82ab 0x6be0d788a48377) (w 0x2c8a0e8c73908e9 0x33f455641d5800e 0x7be1d280a683d3 0x383a0f8c74914cd)))))))) (q (q (q (q (q (q (q (w 0x27820fdcc5b038a 0x752102c30d061e 0xaf4303420d8206 0x37fc32f85970d5e) (w 0x22ac31681db0aaa 0x1e543c384f70c0a 0x19fc3d0877f0d4a 0xc1c3ee421d8c92)) (q (w 0x197c3f085970046 0x8742528e05040a 0x192433f86a50f2a 0x1fba10ec4f70c0a) (w 0x14ac06442259426 0x1e1c6b087a10efe 0x1b443ac872d0d4a 0x89424d84a51bfe))) (q (q (w 0x329c27b84fb043a 0x181432486570cfe 0x19dc3f740c98fde 0xa642ff40c98192) (w 0x7433a421d9766 0x188c1b086fe844b 0x81c2dc81ca845f 0x98624d838a8397)) (q (w 0x9fe12c893b07a1 0x2f7a140c50b1ad1 0x92c3044285986a 0xa5e015886e8517) (w 0x2c2154c30905c5 0x167409c8aa9047e 0x8fe1968e4a8163 0x19d215ac32705e5)))) (q (q (q (w 0xb1449342b98376 0xb163a584a2857b 0xb260e081c302ad 0xb2e0f581df196d) (w 0x324a167c0231041 0x1a140c342d78b6e 0xbb6131878085d3 0x2ff2179c13f0fa1)) (q (w 0x20e2183c52f0bd6 0x31ac41c417d82fa 0xc5661e88388627 0x149a195c0230ffd) (w 0x180441c43358d02 0xcee6d98186866f 0x20e21a9c42503a1 0x2d3c4a6435791ce))) (q (q (w 0x47608e8c8686db 0x1912096c12d1071 0x2ec40843739a1a 0x8aa05dc83d1066) (w 0x19cc4aa422b83fa 0xe0e1388b5286eb 0x16621c2c6731211 0x9a46a64217842e)) (q (w 0x29619180a4870f 0x20e2191c0931475 0x10fc41c438d9286 0xa9e1538838871f) (w 0x20e2155c2ab1071 0x186441c43938c2a 0xed62fe88388743 0x20e21dcc5fb1071))))) (q (q (q (q (w 0x17d441c43c18a5e 0xf162fc88388787 0xe421e3c5f31071 0x4742934391823a) (w 0xf5e08e852287ab 0x18c21f3c6111071 0x47431943f3823a 0x100608e862e87f3)) (q (w 0x20e2204c43d1071 0x4742e4440b888a 0x108608e865e883f 0x1982211c11d0a49) (w 0xabc41c4435823a 0x10ee3098838855f 0x20e2159c2b31071 0x24e441c42b18562))) (q (q (w 0x10fe08e895e887b 0x20e2221c11d12b1 0x177429844459382 0x113608e8a14888f) (w 0x20e2227c11d14c9 0x47451c4461950e 0x11ee547883888c7 0x20e223ec11d11f9)) (q (w 0x222c41c4487960e 0x127e08e86a48917 0x1562255c11d1141 0x26c41c44ad823a) (w 0x12be08e86708137 0x230225ac11d0f41 0x4743d144bd823a 0x132e2818838898b)))) (q (q (q (w 0x20e2268c11d159d 0x2e0441c44d39712 0x13b645d883889bf 0x20e227ac5dd16c9) (w 0x47459d450396d6 0x144645788388a0f 0x25fa185c11d0615 0x30fc41c4513823a)) (q (w 0x18603088388a2b 0x20e228bc11d1149 0x308441c4523982a 0x14362ee850c8a4b) (w 0x2dba293c11d0d19 0x1aac41c452f8bba 0x105e20b88388a63 0x20e213bc2771071))) (q (q (w 0x4743ce453b9ab2 0x15062ee8da08a7b 0x20e22a1c11d1391 0x2e1441c45459be6) (w 0x152e5be88388a8f 0x20e22aac11d14b9 0x2cc441c45599b9a 0x15ce2ee8b628ad3)) (q (w 0x20e22bac6d51071 0x47472245879cba 0x163670c88388b13 0x1dda2c8c11d18a1) (w 0x47448a4597823a 0x167608e8bc88b33 0x1eaa2d1c11d1d91 0x4744a245a5823a)))))) (q (q (q (q (q (w 0x130608e84c08b57 0x20e2034c11d00d1 0x2eac41c45c990e6 0x173e08e88f68b97) (w 0x16fa2eac11d0cf9 0x17744e145bf823a 0x100e2ee84028baf 0x24da2efca1b1071)) (q (w 0x17744d545f38bba 0x86e10d88388beb 0xfb200cc11d0031 0x47405a43ed823a) (w 0x17de08e86c8816b 0x53208dc11d0235 0xf2c41c414d8bba 0x112e2ee844a8797))) (q (q (w 0x20e217ac2f51071 0x4741f8403d807a 0xc86190883887e3 0x285a2fcc11d0c51) (w 0x17740bc45fb823a 0xa0e141883882f3 0x2af22fec11d0f09 0x4743fe45ff823a)) (q (w 0x181e2ee8d5c8c03 0x2922308c11d1451 0x47452c4613823a 0xdde1bb88388c2b) (w 0x20e230bc11d15a1 0x4741d746198c3a 0x5fe08e817e875f 0x1e921aec11d06b9)))) (q (q (q (w 0xb441c461d823a 0x65e08e8196805b 0x2c9a0d5c1ab1071 0x1a0c41c46238bba) (w 0x7760ee88388c53 0x20e22d4c11d0b51 0x1774020431d863a 0x35606a88388083)) (q (w 0x2bda073c11d01cd 0x359441c462d823a 0x1d603a88388c5f 0x1aa095c12b1071) (w 0x4744d8406b8bba 0xff608e83fc8c63 0x20e2072c0e51071 0x2b441c401d803a))) (q (q (w 0x18ce5538838815b 0x20e2101c2031071 0x58c41c40298052 0x18e031883882c7) (w 0x20e2112c2251071 0x87441c416d82da 0x7fe08e81fe843b 0x8320eac5dd03a9)) (q (w 0x4ec41c420d8bba 0x18de5d688388277 0x20e231cc9ed1071 0x177406c416182c2) (w 0x7c60f8883881b3 0x2c2156c11d0559 0x17740d740b18bba 0x66c41c41af823a))))) (q (q (q (q (w 0x47608e81748337 0x20e20bac2d71071 0x1b6441c42d7860e 0x120e2418838860f) (w 0xf222eecee90f65 0x179421043c984e6 0x18ee492818c8bcb 0x1132321c1a10cf1)) (q (w 0x13d40d44659892a 0xe74024465b8376 0x197614889788093 0x72a32fc3df0641) (w 0x4dc4bb46618782 0x19a630184008cc7 0x348a045c08b0b2d 0x20ec4108401110a))) (q (q (w 0x2d1c657466f839a 0x1c444b3841e8ce3 0x156233cc6a704ae 0x145418a82f501a2) (w 0xc56301865c85eb 0x69228acd0d0349 0x24fa2e6c1c30b9a 0x293c542465d8ce6)) (q (w 0x19ee137826902d6 0x5fa33ec3051a45 0x7e233fc67d11e2 0xbec0cb46818426) (w 0xc1424d8504832f 0x75608581d48d07 0x107a045c2590115 0x1f1443342598b26)))) (q (q (q (w 0x1a1e60284748d0b 0xaa2344c3c10a61 0x5ec08b42a981e6 0xe420bdc3ef022a) (w 0x5ec35987131322 0x2084046808f0606 0x1afc07788dd030e 0x5ee1eb83d502ca)) (q (w 0x68c18d8d7f024d 0xa6614c89788d1b 0x157c60b8d55084d 0x28dc0d244278b66) (w 0xf244228ad68abf 0x153433443c984e6 0x328438481a48b67 0x16ec33082070ad2))) (q (q (w 0x167c73346618782 0x1a3e13782468cd3 0x22cc1c884590315 0x1b4c02644598e2a) (w 0x1a460e0804d8066 0x328402682970809 0x16e410385bd0396 0x14cc22381a9181a)) (q (w 0x7b634681ec809b 0x7f42c182290719 0x67c19e800304ca 0x3ac6b342658046) (w 0x16ec0dc868e867b 0x10165a685d8871b 0x348a2ddc01d0a39 0x20c2347c18710da))))))) (q (q (q (w 0x17fa34fc7cd1416 0x178437946a584c6 0xc2407780a307ae 0x135626a89c48147) (w 0x19b42018b4f00d9 0x13542bc836706d6 0x303443281bb0cea 0x662201c1a907be)) (q (w 0x31c42d380b3072a 0x111a059c083010a 0x32fc0058231038a 0xe8c21c899a838b) (w 0xec1b780b2872b 0xe5463888d50eaa 0x26740e287f709ea 0x30342018281010a))) (w 0x2c0d481bb10ca 0x6a46068403133a 0x1c58376 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(4,9866182799),(10,16711630971),(12,9150666050929243381894),(14,14967038066),(16,96218744242310),(17,1581239),(19,1035927981531652239),(20,1098998718152204402),(22,122058341539954),(24,76170813119880326979903527),(25,124259512213643),(26,1540331134025130066),(30,121510666362994),(31,65289410679054060817121415),(32,67103463626397585247453299),(34,792729751483719814),(35,616564265785057208372462739625),(36,136354006147224),(37,53199119357152700186869899),(38,6752296528540169281639),(39,1121499123834839191),(40,963856092365529116),(42,304569823950400479195195441199),(45,139104932995288),(46,13577920657409239253040),(47,1040432130579177622),(48,1121530462801936498),(49,9187550529677042188402),(50,134702188298408),(51,824258249356419210),(52,122607827943471),(53,837769594504372278),(54,1139547609419481211),(56,31131869222130632009891854),(57,1135009372893569078),(58,990912329042026610),(59,16913219677),(60,131957033328807),(61,119859250684024),(62,9150666050924544794671),(63,594283157027587551196007940235),(64,1121528812326477993),(67,28110181767801028426719238),(68,9335052420824926757018),(69,4501514517371563663377),(72,1697181528371671154694),(76,34456525938062699905761286),(77,9335020892325443477618),(78,1080983769819603056),(81,37178933583180225422221337),(82,8892335046861966876825),(83,1540278906014588953),(86,986362543550120025),(88,75264524642098419739189363),(89,4219246329085142195536257792466959),(90,292760367212609574),(92,515041091276016255618669183112),(93,1135026965347573807),(94,10552798666439797186579),(95,6957173540361199308395957176426521),(97,69521462695449952620183705),(99,28110587807869520008265734),(100,9150287690829002579996),(101,981886985562406939),(102,1004398935513636999),(106,1139547605325471858),(107,435807790716356108556700885127),(108,950359589014364275),(110,188188648554790429151388180501),(111,6899906534668695126150),(112,119859250954267),(113,4501419935184130883606),(114,1139547609419292786),(115,100063746121754),(131,9150666050927229861935),(140,31435871780638147534438414),(141,67103463572327997010272278),(142,67078330179664),(143,614090803558139192279955792041),(144,9187518983037966016681),(145,96768768483467),(146,72846488535438319966085290),(147,1121499123901980838),(148,13872496542763753201751),(149,995413728706117746),(150,1035946121862733938),(154,6899906538517992513686),(156,1121528813870227632),(157,1139547609688113266),(160,4169256924873861939225),(166,569519521498012310903213572211),(167,27202970889757340920266758),(168,102814874558598),(170,1139543212044296410),(171,1035949972367917177),(173,1004420377198420115),(175,12416549032),(176,968391028141899890),(177,842273747377660018),(178,3383607),(179,226506979156015),(181,1121528813870317752),(182,1040449724912582770),(184,6287829244992428595538186706436102),(186,1040449172807925874),(187,21542158350),(188,138555109056627),(189,124834578247777864470880281),(190,127006881923186),(191,193522167414871),(192,105561304473647),(193,9187482952041386860713),(200,11142698173774585741350),(201,56523849661879035453890574),(203,824225805977985050),(205,986406525491798130),(206,222104838832168),(212,14630740083),(213,842273745968218226),(215,119854485667920),(217,1139543212044009646),(221,14967038075),(226,7932775567513770418191),(228,71939572589096243238903976),(229,1135039062660833455),(230,136352328237113),(232,1932092624492707862),(234,7932937721842857205875),(235,891425031574052344718489616454),(238,1076463127560872050),(244,7895891077219287048217),(246,1121499123834781831),(247,1540340479806595097),(248,623996741539576004203577925746),(253,74962256325246109491781767),(255,549501281308704815),(257,1017931725836279922),(258,63140865403077904293563536420477870137),(262,6863013050369298194547),(266,12550643836),(267,4132561606655254863912),(268,9150404801458388541468),(269,69520134534379144305754226),(270,74961555222845776997793906),(271,130304208887976),(273,1139516271391678616),(274,15973671026),(275,75263823593769874975285383),(277,76171182090813144554660013),(279,106115422871694),(280,124258371461295),(287,1121523864255766681),(288,131954281234479),(296,1121528812863299737),(300,1657454962584387632),(304,1585335796432035869),(306,74962182470694926770610290),(315,986407080079450226),(316,1121499123834757255),(319,4169378517665150279694),(320,9335052420824390131869),(321,76473745650164368942637170),(322,6899870498174692049030),(323,3732409073848838952774638649884808),(324,1080969473349263407),(325,97311141314574),(326,828762948696744074),(329,17833685210871661313736710),(331,102816082485383),(332,1117014217717071986),(336,1445774783236685846),(337,124257364730029),(338,968375087236817043),(339,100617462112370),(340,11437526309087280939033),(341,99517816004722),(342,23018872888),(343,102816619585650),(344,100617327632498),(345,102816350888050),(346,1121496924475826326),(347,1139531116006826159),(348,15973671035),(350,8523229028602338467990),(352,37178933457073936754212889),(353,1004420926685913241),(354,3283862732437419278342),(356,999899734335611001),(357,127006882013353),(359,1499200),(363,8892371095453014081650),(366,981902378725490711),(372,5800992002147725756342504712716294),(374,563012080190840849),(375,282266651374322594358569009170),(377,981868283596857368),(378,8338914727845095194738),(387,1121515066619011186),(389,175926222954521),(393,1139547610090487922),(394,115456573587507),(395,986391134678147211),(398,1139531116543623282),(399,1441220608355999799),(400,990912328974811250),(401,61057211016662830317445259),(405,1581110),(410,193522167382096),(411,124258908258418),(412,9150666030035837517881),(413,517946396431826966),(414,224851805790218),(415,67077793128495),(416,96218878451851),(423,7932924208295196278922),(425,1932160244524965910),(427,1139547609016713330),(430,67103463356137622710444054),(438,626472924366146531271154008233),(441,75264413894068438199246990),(442,8228090126223186968715),(443,127558852329586),(449,9187347839653445312657),(450,8523400165387843002538),(451,132502896615590),(453,193522435817501),(454,1085494515534733454),(455,120410953375858),(456,175926222979120),(457,136905640812658),(459,100617461899411),(461,220457719136328),(463,1441278886633414721),(464,139104664068210),(471,67076316684317),(473,614090803558139192279955792038),(474,134155586650226),(476,134155586912370),(478,1468222412562161670),(480,15504007282),(481,134705409581170),(482,124808731189362),(483,134705409843314),(484,1121528813870129327),(485,8080642278820318175346),(488,193521630543889),(490,23623041104),(491,23623073880),(493,9150666050924545441848),(494,1540297598853333017),(496,103367696003077311214313494),(499,139104933027954),(500,14228717645),(502,129361814882703318066880538),(504,4501469454986473979918),(505,1693419988130136120),(506,193522435842136),(507,131954280636463),(508,1693419987324829752),(509,67078329999415),(510,6107389966),(512,1693419988130267192),(514,8892402629995918655633),(515,66800826302568819349110920),(516,120410819158130),(517,120410684416114),(521,132505849667754),(523,1044962121505898610),(524,67404514350054094482522262),(525,8486502191233452327059),(527,1657386792527921200),(528,1711436586065756268),(529,23623073872),(531,1085494515601891497),(532,1121528814339891369),(534,1445703312900284454),(535,1441214007528063023),(538,1711436586065756252),(541,136905641074802),(542,9187451427393482580082),(543,8187461646),(545,292764765326065678),(546,986406529451376754),(547,15436898419),(548,139104932995276),(549,923348986836131955),(550,8188035160),(551,549469944556175382),(553,1121498023584923801),(555,1121528813870252208),(556,130875001411683892525989910),(558,833266548458487961),(560,1139547610761887858),(561,48383880544278),(563,1040432681274704047),(564,8781474434036232544391),(565,995394484165582994),(567,12766281925974237085811),(572,1071952930192629902),(573,1121511768218574962),(574,4501419935184533995546),(577,824258247879999602),(578,9335137999664281501876),(579,1139534964968824946),(581,127558852591730),(591,3383418),(593,224306345377817),(597,549505682778030136),(598,931039717331005828323848421448),(599,3539066),(602,3440762),(604,1139547061341593814),(606,3506298),(608,6107619353),(609,9335174024610325127337),(610,3473530),(611,6287707926264115781526423093952522),(613,1139540462795399282),(616,8187494422),(617,1121523315238314098),(623,9335174018015335997554),(630,9335137989767670087794),(634,9335052420824591458419),(638,1116994970424639603),(640,37480131907821365445066780),(641,1121515066753458290),(642,4501550551668355506232),(643,27716902971),(646,6899902034917157068915),(647,8855473083357954695207),(648,9150666051477522923634),(649,292760367212609550),(650,8781699616766715854990),(651,8188002384),(652,8389558363),(655,1288079524898250777),(656,10588976095992507539512),(657,1121520564580032626),(658,76472749431394504344289394),(659,4827785482278861670450123736801302),(663,16443482227),(664,9298276030114096889970),(666,1974494),(669,69520134538887693547716722),(670,8188035152),(671,563017031751532609),(672,76171366540235082543718515),(673,13872496542762007986201),(674,1098993770350174322),(675,1121511768487010418),(677,9335174027361318928498),(680,128108541304966),(681,4169256925423617753102),(682,67074169126938),(683,1117012566838542363),(684,986406526230118514),(685,891425031574052344718489354278),(687,8892371074009718423722),(688,67078329999416),(692,1139534963089514610),(697,129755929460851),(698,1139547609419415666),(701,963870379573919758),(705,71939572589096243238879400),(707,1139547610426032242),(708,227053110976534),(710,8191345281054136230002),(711,21475369008),(712,549465545972727846),(714,544999332492476472),(715,4501469454986541129742),(716,67076316831770),(718,67074169061402),(721,1585405623943790679),(722,193530690732124),(724,549502933931802674),(725,292760367212576782),(726,124259780747437),(727,76171182144857989350785196),(729,1693488165703065656),(733,14967062642),(735,37481201958605724205244504),(736,1116998272919207993),(738,19260776496),(739,999917878961135639),(740,9003029023752843591794),(741,15168086130),(742,69823694154859408967196840),(743,50033148010510),(744,14631256187),(745,869297544232173721),(746,63225878470682),(747,5111783786803820583133962007117939),(750,9150449851753615007760),(751,134155922456690),(754,114852565098910582691356723),(757,132506319544525),(759,999917878961627271),(761,138550948356211),(762,6863017558368448749683),(763,6107389974),(764,4827785482278861670450123669446678),(765,549489738181656602),(766,29058670640),(767,67074571829296),(768,292764215570382873),(771,1135041810433212531),(772,35737349308430),(773,1121502421430042769),(774,842269348726972551),(775,1360149213027319825),(776,4501523500381562552346),(777,50031738937369),(778,292764215570276366),(779,29058670648),(780,14094344306),(782,549487538889867286),(783,1121531011081502901),(784,508963938403483665),(785,6899902032168378056819),(788,9187464955233519591538),(789,86447346507247450219020379),(790,136349643391068),(791,9335174016363585175666),(792,4501550553317622865945),(793,986406526431354994),(795,986391135013396594),(796,8191340775807120490610),(797,2029367048981885141006),(801,9335174029561080242357),(803,124259780649133),(807,75264192524140601371189414),(810,14610379820359375077434),(812,14563623004),(813,9335020887929409986675),(814,1004405533053411494),(815,990912328974835826),(816,1080990916712718450),(817,990912328101421083),(818,562998336295469085),(820,1085498365637419181),(823,1116998272918913128),(824,139104396050625),(827,68727597850716),(828,508966138500620335),(829,9187564043225642967215),(830,175929981149239),(831,544986138285711415),(832,1342132616232787978),(833,4501550551668288397367),(834,1135043459901522009),(835,3247018815225808298006),(836,9298276032862875959410),(837,1085498366711161005),(838,1121499123834855559),(839,35737886212118),(840,8338914712451731021991),(841,2176950012070290743302),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,157244525314074),(848,3514655),(849,3547451),(850,549501281308704785),(851,175929444278319),(854,76171182144857986464825486),(856,3449113),(857,3514649),(860,3416349),(861,3210026233591258021926),(862,55616823422429918951276689),(863,3383583),(869,14631256091),(871,216059672625224),(872,213310893555784),(877,3252579),(878,981884784526180375),(882,1135039062123438192),(883,16644243545),(884,3547439),(886,194069641224206),(890,136351656190009),(891,1400676665629884454),(893,3547447),(896,3383611),(897,3416379),(898,8486322008206566809616),(906,3547457),(907,549505679355207728),(909,9187564038825448906897),(910,222656742391880),(911,8389353560),(912,8389353552),(913,72544146395566073649102998),(917,342314804574240774),(918,3187027),(920,157234122432526),(922,3383639),(923,3449175),(924,3514711),(926,3383643),(928,3514715),(929,1085473625417654417),(938,999917328266371207),(942,3383655),(943,3449191),(944,1414193508872806426),(950,102816284008475),(956,1085466477988216974),(958,252231818252861462),(959,3449203),(960,68723839295536),(961,16443080872),(967,37783470306985982367899704),(972,16175128798),(973,1842129483595890698),(979,120409073868934),(982,837753101829955608),(987,139104395796656),(999,117659959230487),(1012,121510666248348),(1017,1121502421430018193),(1018,14832836817),(1058,1121528813869990061),(1068,9150620988537844391975),(1070,8781699614017601216678),(1073,157242646298638),(1074,16912441459),(1078,2629919),(1083,8486186887577791701081),(1084,121509793718447),(1089,3449209),(1090,3088705),(1094,119311441690777),(1095,3383599),(1098,13872496542763753201752),(1099,1035947773545725979),(1102,76170517976490847184847002),(1103,1116992773347090489),(1105,842273747645841542),(1107,3481959),(1109,4501550553319300980824),(1110,1135007167763120182),(1113,3547423),(1114,1071959527396786318),(1115,11142297321521979711530),(1116,828762948495417479),(1121,1292558934397468686),(1122,963872582959571002),(1123,16912441435),(1124,157236270161934),(1125,1818670),(1127,11437526296992653131814),(1128,824258249557745814),(1133,132502896615563),(1134,157233853964302),(1136,2629947),(1137,139104395853993),(1138,1121523864993988761),(1142,106115288629401),(1143,3514721),(1149,120407060603014),(1155,9187577559522553233577),(1158,50583440990256),(1159,3481903),(1160,4243142982560129671197),(1163,1121528812057993369),(1165,1544765462205054998),(1166,136905573990581),(1167,396364601467518990),(1168,396364600662245398),(1172,139103053766856),(1173,1117010367546597430),(1176,1121530462063755417),(1182,12080996520),(1188,1121530462130765992),(1189,75264413966151874183348393),(1191,1121530462198112440),(1192,1040432130981970062),(1193,11437499272096353927190),(1195,13208413754460270542886),(1197,216198623187353614),(1198,74962293218737005958398120),(1202,1085498366644265136),(1203,3481969),(1207,9187550532427432247465),(1208,8486484158686758821927),(1209,1135026962529476624),(1212,134154512908402),(1213,1918659564040838266886),(1216,75264635318068610969821394),(1219,13208332681418425950255),(1220,130857051578507),(1223,139104396001450),(1225,1071952929722843179),(1226,1071952928111419431),(1228,139104597450972),(1229,9335052420824927125704),(1230,8191340775256492564627),(1232,11437274089914821189654),(1233,995414829023428760),(1234,8191345281055680061587),(1235,139104060407989),(1236,130853629173902),(1241,8117553796212875288733),(1246,8855301948225745174700),(1253,8191345281055344517277),(1254,9187577558973267247304),(1256,101716906614955),(1257,8486326530506415587462),(1258,106115221422129),(1259,106115020226720),(1265,139104395927756),(1266,8781474434036165386382),(1271,1139532766213939354),(1273,4538191806898345754646),(1274,1585334694974251033),(1276,136905573990569),(1277,999917328870744214),(1278,8154384215269987958920),(1279,396364601467551766),(1280,118209782145162),(1283,999919527894032538),(1296,1080983769819512859),(1298,175930249584696),(1299,1414197357163462685),(1301,11142342363015744405542),(1302,157234122432534),(1305,1558314196654440474),(1313,4538407984627724795918),(1314,102816418168989),(1315,1892574),(1318,100616656593031),(1327,102816082632846),(1328,100615582834826),(1329,1035947773545898086),(1332,1396163716999209010),(1337,157236001693722),(1341,1085498366912831664),(1344,968376736571383955),(1346,1121530463808970968),(1353,999920078253867213),(1356,9335052420824927150280),(1358,1121528814004240556),(1360,999919527893885067),(1367,11806425149669825175577),(1370,193519952724033),(1372,1135043455740772441),(1373,195164521971718),(1376,36574175471422335386845231),(1377,596759038729620380977033912376),(1378,106114617417881),(1380,549474892358483993),(1389,12483526683),(1393,37783101318056363772248104),(1397,75264524642108318028071063),(1400,16912957563),(1408,1085498367919333552),(1409,128107668996300),(1410,869295894964707473),(1415,16175030487),(1417,66526628028441),(1419,999920078253678731),(1420,990912328639144075),(1423,29058351118),(1426,8523395679932774531207),(1433,63475173277808086433841299),(1435,13651694112460438921266),(1440,121510733349021),(1441,71939646596776408078729384),(1445,106114214731921),(1446,132505379938449),(1447,136903762043084),(1448,136903761952921),(1452,1121523865061171353),(1455,1139534965237194939),(1460,14966014038),(1462,972895730300797011),(1464,1121523865061089449),(1479,9187564047075007463600),(1480,9335174029561080512725),(1487,16980123816),(1490,93696068076206599713513494),(1491,157236001693710),(1501,1121523315305160857),(1506,1288131758479573079),(1514,116009685147786),(1516,562998336295403549),(1519,102816284008602),(1522,1071980967940710539),(1525,224854087524358),(1526,1441220608355999797),(1527,1747432393037717551),(1528,222657211752454),(1529,1819489987075645487),(1530,102816485294234),(1533,1589872933513396311),(1536,981904030141407378),(1542,12483256435),(1543,28723593281),(1549,12953542824),(1550,824242854582960266),(1554,1121523865061097589),(1557,1117025214175502509),(1558,114912589840528),(1559,8191340776356541169818),(1562,98416425255046),(1565,8486502191235264069766),(1568,102265051635847),(1569,1040432681274695830),(1570,71939609680754869359984774),(1572,1135039063399309484),(1574,164380478373928),(1577,11437499272096421175334),(1591,130857051988138),(1592,9664061455),(1598,1540279456911474743),(1605,824256600088977543),(1608,102816283992218),(1612,1071958427885191337),(1614,995415378779332754),(1615,9335169526511208620205),(1616,1139541562776576173),(1617,139103388950701),(1618,16107307089),(1620,1117012564556595289),(1622,837755298839748666),(1623,139104396050608),(1626,1017933375103950986),(1627,127558852591782),(1628,138553096110173),(1629,435806883542358030672054009992),(1631,102816082608270),(1634,1071959528067948713),(1636,67103352950441142543122578),(1640,132506319184045),(1641,9187577558973266985127),(1647,139104395952309),(1648,1121528814205984944),(1657,1121524415823773900),(1661,136353804386393),(1664,14362542169),(1665,8597218688323234226386),(1666,1818799),(1667,1071953480082833547),(1679,119311374590104),(1681,21475369016),(1682,999919524135018579),(1683,134705812177063),(1690,75264635363083714307678375),(1691,75264635363083714307678358),(1694,8781713152855103619244),(1701,819740354534367366),(1709,842273747646120104),(1721,6899906535768945041562),(1725,842274297670353043),(1731,136903225057464),(1736,8523238036351483216022),(1740,1040437629345456297),(1741,71939166783244619765596315),(1743,136901614297260),(1747,824254950418882710),(1754,126456051392551),(1761,213858971246598),(1768,1396163716999208998),(1775,6899911046515666370695),(1778,118207768879242),(1784,136901614207129),(1788,157233317101585),(1791,222659493994568),(1794,224308761436232),(1797,1040432681274515591),(1798,6863017558368784269427),(1800,120410147537030),(1802,157240632500238),(1813,16175055023),(1815,213858702778378),(1820,16979919005),(1828,8187813936),(1831,1139543209292456105),(1834,563012080190840879),(1837,8187813944),(1839,100616455241785),(1840,222654258888719),(1842,139104395854000),(1845,130855441146029),(1860,157242377297934),(1861,16643727447),(1873,1819486138248028170),(1874,508957341333856303),(1875,12214525975),(1878,1071979321558933659),(1885,9187451442788792991913),(1891,16912711773),(1893,102816485367922),(1894,1139547061072363632),(1904,139100771680424),(1905,16980074664),(1909,1071986468384489611),(1918,1139544860908748968),(1922,6937420966373134871370592548429897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb427584a90145 0x42408084e300d6 0x13f40058441019e 0x1ae0dd81a9002a) (w 0x30d44ce858506bd 0x1ac15c800b0f4e 0x1ae0e281bb0352 0x20dc6da83670321)) (q (w 0x103421187530dd2 0xa0427284eb0166 0x188c0fa82010b0a 0x1fdc082801f000e) (w 0x714035810b052e 0x6a427a85b70b62 0x1f2051c8650376 0xf3c1e689bd0c8a))) (q (q (w 0x2cc0cc841d015e 0x20840418c71010a 0x28c0ac836f06ce 0x6ec2d885b709ea) (w 0x1fdc082801f10ca 0x6a40e2806b052e 0x15ca00fcc0d0572 0x30341058b170cd6)) (q (w 0x6ec0d4801f07ca 0x2fd40d2401f90ca 0x16e41038a5f1352 0x28e0cf81c880d7) (w 0x262057c0c708e9 0x2e9c1728dd100a6 0x26645986fb14e6 0x3312059c56306ed)))) (q (q (q (w 0xf044a540cf8ce6 0x64604283728213 0xc940de864f0a91 0x10a20e2c5630ce6) (w 0xa441ab41c98ce6 0x59423a82e1084a 0x217432242818e6a 0x19cc0678207087a)) (q (w 0x16cc1da4297833e 0xa440d383c106ee 0x1a7444182e105c6 0xdce3cc85108573) (w 0x71c1b9863500c1 0xec40b6848b02fa 0xf0400e8005164a 0x8962db822482db))) (q (q (w 0x1c2c35383391cb5 0xe261c48373893e 0xfe20aac15519bd 0x88405143958a9e) (w 0x2e9a051c0030ce6 0x1ffc6f881a50322 0xa5c0d241918ce6 0x12bc4598190852f)) (q (w 0xc1c0518297002a 0x125400e88310006 0x646339868a803b 0xac41d1843b12f1) (w 0x2c4ae8b01088e 0xf7c26c81c30382 0x33441c382690322 0x167c0cf88db0cd2))))) (q (q (q (q (w 0x5425741918ce6 0x328c35642699166 0xee419b806503fa 0xcc04b800b0816) (w 0x7ee33983c103f6 0xcde41d849b0669 0x3f413182cf0ffd 0x126c2a784630c42)) (q (w 0x2b6c3da883b106e 0x329428d8831106a 0xf0408f81fa870f 0x47e001851b070e) (w 0x20c441d8c0d0239 0x47c652851b03f7 0x65e0cb8e5a823f 0x30340c884830349))) (q (q (w 0x21c0bf43879b4e 0xfb435088ef0e62 0x1ffc0118821070e 0x3a407e80fb01ee) (w 0x2044001851b1062 0x692043cadb0fc6 0x327c1dac8e319be 0x19442f383508773)) (q (w 0xeac2568001086e 0x1cbc39283b90a66 0x1c741cd86cf0ece 0x168c0bf84eb09f2) (w 0x220c39b874708ea 0x1b0436186bf0e06 0x105404381871242 0x16f4001840d0822)))) (q (q (q (w 0x1f8c40884bf023e 0x20ec24d87b515b6 0x2082000c51b1062 0x1ffc011838707da) (w 0x118c47780e901fa 0x20ec24d800107aa 0x20c408f881115b6 0x289a000c0030a36)) (q (w 0x3a43ff82b50522 0x22cc3518a2d14e6 0x20443f18adb095e 0x400a851b1062) (w 0x146c5e288308003 0x12741ea40878002 0x97c06e8168823f 0x163c18580a104b6))) (q (q (w 0x1afc38586c10d72 0x21e13480868143 0x37628d811f1061 0x28441083790769) (w 0x105456d8bc509d6 0x16942d187e30822 0x20c406e840d194a 0x21e28d8001010e)) (q (w 0x146c0008bfb1061 0x28404387cc8143 0xe0a043c7b50002 0x262428640a1832a) (w 0x121206ec673196a 0x4dc035415582aa 0x5a65d38a73010a 0x5b401583b102f9)))))) (q (q (q (q (q (w 0x5b611689d28057 0x96e00183271a6d 0x19d212fc1ad0551 0x40424641dd83ba) (w 0xc2e1ff840684d3 0xc562558315089d 0x18e21a8c653075d 0x16e423c43838a36)) (q (w 0xe6e28d899c870f 0x1a2a03fc5b900fd 0x13bc25143ab8b6a 0x821d7cab50846) (w 0x138a010cc4301fe 0x80c17a43b9871e 0xf3e0d4849e85eb 0x113c25e85e703a1))) (q (q (w 0x74618480f30c62 0xfb61dd83ef018d 0xffe1828ba507e5 0x100e2aa82db09a1) (w 0x8247358323051d 0xc8e25183f4851f 0x23bc23a8d2507ad 0xfd638587130e6a)) (q (w 0x2f423b801105d1 0x1acc3508739022e 0x460778a690df2 0x45c05e800f029d) (w 0x824775400f80a6 0xe4444283f2822f 0x4e45a78a8485d3 0x101e3398be487e7)))) (q (q (q (w 0x4e609c8b4f02d5 0xb4609c82d107e5 0x11e0f381eb008d 0x11fc5a780b1196d) (w 0x157428d85bb0cf6 0x79e15e8c428163 0xa6c467899506a9 0x624042883b0ffe)) (q (w 0x7ae35f81650e02 0x7ac38586f50721 0xaf603f8a0083d7 0x7341aacd231041) (w 0x241c4a4439186c6 0x125428c860302f2 0x20f4390871f081a 0xdac2af44118756))) (q (q (w 0xeac103898f088e 0x2da428d85bb0822 0x2c40f5441188e2 0x2b1412288210496) (w 0x184c30887cd03ea 0x16ec33981e70ffe 0xd443f186cb0376 0x17dc07483fd010a)) (q (w 0x20442388b690a36 0x10c439540b18822 0x1dc51985fb00ae 0x7ae25e8741107a) (w 0x111c1c680b10349 0x21400981eb02aa 0xeac1fe85f70b32 0x2da40dd85bb0ce6))))) (q (q (q (q (w 0x1044365881108e2 0x8841c240b18a36 0x11c15e415583fa 0x8c6cf84671886) (w 0x146c2dd84470386 0x2804165807e808f 0x8c2338c430912 0x146c2dd84470386)) (q (w 0xc6416181a483d7 0x7ac17d85050dce 0x111c0aa80471076 0x20dc0dd851b0b76) (w 0x11e01188210162 0x127c385839f106d 0x8c41081bb0162 0x146c651822a82ab))) (q (q (w 0x9620f5c0470162 0x824203858b0496 0x34d2115c6730a9e 0x2c115883b0f06) (w 0x6d40e081a5054a 0x2c424f8771106e 0x55441a80470376 0xdd4365404783d6)) (q (w 0x30d421f84d1010a 0xbdc17880e90216 0x11e0dd851b008e 0xd3c45183fd1021) (w 0x91c6838085012a 0x1ed42388b690ce6 0x17fc12588370d4a 0x2084058804705f6)))) (q (q (q (w 0x14120aac1bb0046 0x234418d883b0dce 0x6d417581a505ce 0x7ac02382fb02aa) (w 0x20dc0dd80231042 0xe440af40478162 0xccc1aa415583c2 0x204407787cd02aa)) (q (w 0x1ffc17d8c5305c6 0x146441e4155834e 0x2db42d4415f86de 0x20442fb829b01d2) (w 0x12cc03c860302be 0x1ffc5b488e51262 0x12bc37d804702aa 0x2c40dd849f0e16))) (q (q (w 0x1e6238851b0b76 0x204426881371921 0x1e43e6861301de 0x1ffc2388b690376) (w 0xd94410415f808e 0x1f8c0f0c3030383 0x1a84077851f05c6 0x7ae25786fb097a)) (q (w 0x1f344728d271261 0x69c3ff8b6903d6 0x12bc37d804702aa 0x16ec0dd849f0e16) (w 0x57e0af84710a36 0x1a8c40886cb0ec1 0x19f441041eb895e 0x20ec3ff849f0e16))))))) (q (q (q (q (q (q (w 0x133402b80908457 0x1f8c279805787a2 0x8b40c4822b06ca 0x1d043508747106e) (w 0x127c0f5815f097a 0x2da4058851b0b76 0x3d407c81bb08e2 0x1db426880470ffe)) (q (w 0x6ec02387ff03d6 0x15a0afc51b0b76 0x1f8c70a84f3027e 0x1e40f2806480af) (w 0xd940e688e51262 0x3d407787cd00ae 0xa4417282df01f2 0x69c0aa81eb02be))) (q (q (w 0x11c45b4851b0b76 0x1d1c3858837045a 0x12f43a086a1093e 0x6ec05884af0df6) (w 0x372032c0470ffe 0x24c430185ed0a52 0x396c17d82db039a 0x3d402b83651042)) (q (w 0x2da428d85bb01f2 0x1d1c41b822d08e2 0x12f43a086a1093e 0x6ec05884b50efe) (w 0x208202bc0470ffe 0x1f8c12583651c92 0x1344042813f048e 0x2da43398057087e)))) (q (q (q (w 0x15e03281bb08e2 0x1f3446e80851169 0x12f4350867300ae 0x19402387ff0376) (w 0x1844042899280af 0x15c40886cb1192 0x1a8402387ff00ca 0x146c2dd8673097a)) (q (w 0x11e2388b690376 0x184c3ff819700d1 0x95c22b883680af 0x1b2c02b40658496) (w 0x2da40dd851b1022 0xc3e687f708e2 0x163c0344057808e 0x54203cc0470fee))) (q (q (w 0x1f8c2478d730762 0x117c2328325043e 0x4e467083f30b9e 0x10345a68aeb05a2) (w 0x95c03287b5106e 0x11c45b4824b04aa 0xc946b9406580d2 0x4dc0d381f5024e)) (q (w 0x62470a823b0472 0x1e438586bf111e 0x1fdc2388b6900ca 0x19602b80470006) (w 0x1e618d83251489 0x13340c383eb0589 0x13cc09f83d70846 0x23bc385873d0d7e))))) (q (q (q (q (w 0x7d46b940b18e26 0x71c0de823702a2 0x1fdc03c8127034e 0x1e409c40dd911e) (w 0x3741258257106e 0x6ec38580b10fc6 0xc3e6847116d2 0x234047806900ae)) (q (w 0x2c602387f700ca 0x37a03cc07900ad 0x49c54081c7037a 0x12a03cc05700f2) (w 0x11c00181990442 0x1e0c24086408097 0x6f4005804b1b22 0x15c0938a81038e))) (q (q (w 0x19463880850046 0x12e03c80470fee 0x2c402582fb1a45 0x12e02387f700d2) (w 0x113426885990589 0x13cc09f808f011a 0x12f435087e31c2a 0xcf4191821480cb)) (q (w 0x1da03cc4d10b32 0x10d441e407786e2 0x75c264805b0bc6 0xea420783eb106e) (w 0x113424a84a70946 0x1d9c39383af00ee 0x1e40a28bf10d32 0x1d1c313808f011a)))) (q (q (q (w 0x12f43a083cf0f2a 0x2a7202dc4b50ebe 0x10342ec85db0452 0x1a6441b8369075e) (w 0x3ac12582570292 0x10fc2fe818901da 0x1d1c350806500b6 0x20d41e784bd095e)) (q (w 0x146c2dd86730096 0x1f342388b690376 0x1fdc03480570006 0xc442b0404b808e) (w 0x1a4025883b00b7 0xc3e687f70376 0x2b240e0404b808e 0x12bc37d82e30466))) (q (q (w 0x3bc032843f03c2 0x1f3402b804b0ffe 0x2da402387f70006 0x482023c1bb08e2) (w 0x2d0a025c4c3064a 0x1faa02bc5b70782 0x197a032c7f10192 0x11c52340699682)) (q (w 0x91c4e8824880ef 0x11c4fd83a280f3 0x326259813a8163 0x24206ec0470925) (w 0x40409640918362 0x3ae2d0846081bf 0x11c26885c70bf5 0x1034477811e81db)))))) (q (q (q (q (q (w 0x4860238830823f 0x52096c0471a01 0x11c28e413986de 0xadc0678eba827f) (w 0x5267568c90828b 0x19020a8c3931239 0x20820aac2cd05aa 0x16e011883b00b6)) (q (w 0x220c39b83e10a85 0x57c3878d2282bf 0x4b4167883b0622 0x16e090805b01e2) (w 0x65e41d81d10ffd 0x17040af870f06a9 0x20f441d8c0d06ce 0x20c43e781970c92))) (q (q (w 0x16e023812d00b6 0x19f4561811f0e25 0x4208fc6730b36 0x16c2dd415f8522) (w 0x180c2128544832f 0x1cec3c683dd0a86 0x7a20ccc3110c2e 0xb0421285df0c06)) (q (w 0xc4472d81b18622 0x26620ddc047059e 0x165404386030a16 0x132c561840d169a) (w 0x6920dec6730b36 0xdfc3fb89e506fa 0x2f141ed807d010a 0x3c441b85210316)))) (q (q (q (w 0xc440de81bb0ce6 0x16c0cb883b0242 0x6ee0118821025a 0x396c188878f1625) (w 0x20f441081bd8622 0x20ec011812d0376 0x6ec0cc88208377 0x48441d802300b6)) (q (w 0x51c0a180908333 0x29c1a4891a8123 0x17e436183a514e6 0x3cc33983c10572) (w 0x162417041bb8612 0x7063c687870df6 0x71e33983c10a4d 0x29a007c261001d))) (q (q (w 0x14c41d282911236 0x3cc1e081c70b96 0xd4c18a40a78612 0x21b40b440f3897a) (w 0x6643ff41d19a46 0x20d40e0839483af 0x11c0d888371022 0x6f441e811f01e6)) (q (w 0x16c44f883b025a 0x66402387cf1062 0x2fc0f741b183ae 0x2fe18481bb038e) (w 0x19c441b854f1069 0x20440e083f90a9a 0xc2407980bf1042 0xc240798af10cae))))) (q (q (q (q (w 0x20c409681b11076 0x66402d80470f9e 0x2fc07941b183ae 0x57a05fc6571076) (w 0x2fc41e86890cca 0xd0c25f83c10b96 0x5a403e87f681e7 0x20f408f88370a42)) (q (w 0x227c079883b037a 0x1f3c418805b025a 0x6c40cc8047032e 0x170405f40f383ae) (w 0x20c402d812d06ce 0x6c40cc80470f9e 0x29c41d40bf83ae 0x20c402d812d017e))) (q (q (w 0x208202dc1d7008e 0x1a7415440a786ce 0x5a412186c3034e 0x2fe339820704e6) (w 0x1a84477800f174d 0x97c3be86f90d66 0x3e41a83091b6a 0x1b0c41b88830729)) (q (w 0x3c3fb8169017e 0x29c41e8821106a 0x3cc02d883b0612 0x1f3c25f8831025a) (w 0xd0c0cc8047032e 0x11d2007c1d70362 0x220c34e873707fe 0x1f32053c6c300b7)))) (q (q (q (w 0xfbc057400f801e 0x1ce41dd801700a6 0x1874268843f089a 0x2be0d481af097a) (w 0x5c22683ed0a2d 0x11d4268843f00a6 0x2fe30e84bd0e72 0x3c400780f3802a)) (q (w 0x3b8208fc12d0242 0x88c05b404b8096 0x21463883a3079a 0x77c0f1895b0c36) (w 0x49c12b81a719a6 0x69402683250fee 0x12c3218837106a 0x1b409c8d1f13c6))) (q (q (w 0x3c40078821017e 0x47c023812d0242 0x20f432480be8097 0x3c4096804b009b) (w 0x1c2c691404b8242 0x57e07880be816f 0x65e2bd85e9123d 0x1c2c38988ef02f5)) (q (w 0x21452f87f7155e 0x112441b81a5032e 0x1ffc03683031a3e 0x3c409680471042) (w 0x57c1b5800f0272 0x4b4090804b023e 0x4b409080f1009a 0x18fc2048b028097)))))))) (q (q (q (q (q (q (q (w 0xe4c23d831b1a3e 0x3c02381a50a06 0x20dc12b80b4809b 0x43c6bd8b8f03ea) (w 0x14ec0d3882103ca 0x7b409387f70436 0xc9405f801502c6 0x11c339804d038a)) (q (w 0x3c409f800f025a 0x522026c04b0242 0x4fc026811f055e 0x16ea026c04b0ce6) (w 0x3c4079411f8096 0x12ec166894e824f 0xe4c0a8854708b6 0x5260d2800f008e))) (q (q (w 0x2da0a8c12d017d 0x20843ff83030502 0x484078804d025a 0x42205bc04b001e) (w 0x42602386730ac6 0x92c3fb8c710c29 0x361c4b2871b0102 0x18fc322843b0976)) (q (w 0x3c02386730ace 0x1fdc0d681408103 0x440ac829117be 0x20441a87e3106e) (w 0x12fc09683030cca 0x20f400781090686 0x1acc15f81148103 0x93437c80c50d2a)))) (q (q (q (w 0x443008dd10efa 0x199406787f71b6a 0x20f43ff83030102 0x20840e984bf016e) (w 0x3c41a181490212 0x47c007804d024e 0x12e096804b0242 0x1f8c14881591921)) (q (w 0x208418186650022 0x20f41a184bf0ffe 0x47c093804b06de 0x3c0968121009a) (w 0x192409c883c8023 0x15242b18b9e8097 0x1bec14d82e5034e 0x12bc40887ff074a))) (q (q (w 0x19cc1b380150c3a 0x8c418800f025a 0x1f3c0a8404d808e 0x11c01188310c92) (w 0x11c3e7804d107a 0x20c2026c0110046 0x8c02387cf02a2 0x16b40a440818022)) (q (w 0x20400a81090782 0x20f2026c00f009a 0x2fc00a864906ce 0x1f3c418800f025a) (w 0x3ca040c023008e 0x20c4007812d06ce 0x2de01180470f9e 0x5c3fb8db50131))))) (q (q (q (q (w 0x1cd446e816908ee 0x5e3a987471166 0xf5476387f31949 0x7243ff801713ea) (w 0x8c0238831025a 0x5e00780150022 0x5400b83630291 0x20405f864d001e)) (q (w 0x11c01188310f9e 0x13405b883d025a 0x82007c7cd0022 0x21417d89511c16) (w 0x3c339818b08b2 0x3a2c09040118386 0x214074828a802f 0xb3c4a88419070a))) (q (q (w 0xdbc0078003040e 0xbec12585fe8043 0x17c62181e70b9a 0xc167801101d2) (w 0x12f435084af001e 0x4475380be8023 0x3032026c121002e 0x86324883d0042)) (q (w 0x1ffc60680a702d1 0x84753883b1042 0x48400b800f0006 0x26a40d24017809a) (w 0x19cc21f808502aa 0x114a010c00f1776 0x2eec33d816b108a 0x3a9c010404d801e)))) (q (q (q (w 0xc24a80471062 0x8600780170022 0x8402380bf1061 0x11c00888311d4e) (w 0x2eec0aa81a48023 0x12c41e82b716a2 0x440d480150c92 0x460078003002e)) (q (w 0x11d43f184251365 0x20f439b87470716 0x21e41ef86c30d7e 0x1a1a00bc169056e) (w 0x269a010c4630cc6 0x1c3c33e404b8b42 0x1174706405b80b6 0x9bc213405f801e))) (q (q (w 0x6940da805e8103 0x11a404b8cbe80bf 0x17c1038691026a 0xcc007867300ce) (w 0x1ac004862280bf 0x266103823109ba 0x111c02f84471022 0x1de407f8da680bf)) (q (w 0x25c00780670016 0x29e019800f041a 0x2de41d849b017d 0x1a840738e89030a) (w 0xd0c32880a7097a 0x1474615812100be 0xc0088447008e 0x17cc28b40a7801e)))))) (q (q (q (q (q (w 0xa8c651881d118a 0x111c007800300be 0x7ea02fc0470a3a 0x29c652805f0686) (w 0x69202fc0470022 0x29e0078067014a 0x3f44a940c58066 0x126c07e805a819f)) (q (w 0x484410883b0ffe 0x11c28e8c2b018a 0x3c0018011088e 0x1374306828480b7) (w 0xa8c1188691026a 0xc4088033001e 0x11c28e8447001e 0xa440e6857a818b))) (q (q (w 0x13740358bdf010a 0x3c00188110462 0x17c062851d088e 0x3bf202fc0470022) (w 0x13ac30181791b4e 0x19c0bf812901fe 0xc41a883b0016 0xcc1068837001e)) (q (w 0x3c00184470a3a 0x1a0c41b406b808e 0x1ac410883b0ffe 0x194428387470f0e) (w 0x16c02f83431062 0x187a02dc0470022 0xcb411f86410aca 0x3c48b8b51034a)))) (q (q (q (w 0xc02d8cd10bd6 0x111c023851d001e 0x328c0d2405f8022 0xc9c03385f50bae) (w 0x3922035c447001e 0x20843da883704c6 0x31602d805f002a 0x29cc5d38091019d)) (q (w 0x27c40888350ffe 0x1a84418822d018a 0x5425786fb097a 0xcc02d805f00d6) (w 0x4422380470a3a 0x692035c00f0006 0xdac5a88b91028a 0x81c15181cb18de))) (q (q (w 0x147402d805f00d6 0x3c00180470ce6 0x492008c011088e 0xca40d2822903fa) (w 0x204139800f0e86 0x2e7c65c847c80b7 0x20c421581a91256 0x17e02380110046)) (q (w 0x3f419d8cad01c5 0x11c418842b00be 0x205202fc1a901c2 0x17c40182dd0676) (w 0x16c60d800101c2 0x11c56283c90102 0x16e0088023001e 0x1943ff89111021))))) (q (q (q (q (w 0xe640d282fb06f2 0x2d2c0ca80a113ae 0x20c4007800104e2 0x17e02380110046) (w 0x306a032cac5001d 0x4fc032805f1b32 0x3c001801100b6 0x8c49e80c280b7)) (q (w 0x275c007800304e6 0xc1398b4b032a 0x21c09f4065801e 0x16c0088ac500ca) (w 0x17a035c00f0006 0xc008813f158a 0x26202fc06b001e 0xc223802300ca))) (q (q (w 0x16c02f813f001e 0x17c1b381cb0022 0x111c008800f0006 0x294007401180b6) (w 0xeec00d80c680b7 0x11dc63e82e3066a 0x13ec0a3816511de 0x1a3c3858713055a)) (q (w 0x6e182831f0cfe 0x17e40285bf1015 0x1012032c0110b95 0x1ae265867304ea) (w 0x24600883c10b95 0xc00883c10c8d 0x24604881a5001e 0xeca04cc50b0cd9)))) (q (q (q (w 0x4402383c10102 0x20600780030372 0x2440dc80b30122 0x24600780030022) (w 0x19cc2cd827512b9 0xf64150858e813f 0x1bc1d180ab0152 0x109426d85a10496)) (q (w 0x45c04981230412 0xc744bc83b707ca 0xe8445c800b01d2 0xc641cb8483054e) (w 0xc00880470ce6 0x218a037c13f001e 0xbec691870b0d7e 0x25400582b1051a))) (q (q (w 0x6941c38341010a 0x208404f856f00de 0x3c00180110002 0x2440238831027e) (w 0x9b4022406f9c72 0x20ea022c00f0006 0x3a2c0104093823a 0x142c010c821194a)) (q (w 0x3fc7088045010e 0x369c526805b01d2 0x4fc007800300de 0x29a037c0471062) (w 0x27e61582750246 0x48c1258af11c91 0x296007800300ce 0x36c691813702ed))))))) (q (q (q (q (q (q (w 0xa34312846d05f6 0x102c15880ff12f2 0xd0404280950016 0x208405281a5070e) (w 0x4fc00780030002 0x20c2052c01100de 0x3a45788047016e 0x44037800f0906)) (q (w 0x32945788092814f 0xc05381a51856 0x2440238831001e 0xa3c091409380de) (w 0x19c45c88fb07ca 0x3c00186730632 0x54c59940a7827e 0x2c20582b101fe))) (q (q (w 0x694133834101ae 0x24c0c7809f014e 0x4fc0078003014a 0x82049c0110122) (w 0x384402281171892 0x16c07480ff0016 0x24c0cf8da7149a 0x3c001867300de)) (q (w 0x860238831027e 0x940b78173025d 0x1454276809709ce 0x1edc6578117185a) (w 0x9bc727859b11c6 0xc02386730972 0xdf41bf81a5001e 0x4fc00880870a16)))) (q (q (q (w 0x348c13185dc808b 0x23bc19b405b8b1e 0x16c410406f8e26 0x11c418883700de) (w 0x1160228ca50042 0xc008859b00d5 0x25e202dc13f001e 0x1fc005840b0556)) (q (w 0xc00881a30742 0x3a035c13f001e 0x73c035406f8146 0x1862035c06f034a) (w 0x8403781a5099e 0x1fe09f80910022 0x125438587350069 0x2f54125803f0b1e))) (q (q (w 0x160c12483a3084a 0x15fc18e897905a6 0x269c02582cd058e 0xe8400780030ce6) (w 0x1bc0d280650022 0x208403f8005027e 0x1ac04a80471062 0xc048802100b6)) (q (w 0xe0201fc045001e 0x84037803f0342 0x153c337404b8122 0x1722032c8351076) (w 0x1ae00886670afa 0x16c0488065106d 0x139c03580990c06 0x48c00581530816))))) (q (q (q (q (w 0x114066801104da 0x684285800f0006 0x4fc0258021007e 0x20ec24d801a807f) (w 0x20f402388311022 0x20c475387ff1042 0x6e01f8021008e 0x12dc5a885a10a95)) (q (w 0x4400785750043 0xc1c1288778807f 0x10fc24a8837010a 0xc00880bf05da) (w 0x20c440887b5001e 0xfc41e8015008e 0x208409f800f064e 0x104c2b840458036))) (q (q (w 0x12dc5a882090c7e 0x68428180670726 0xc9c09f80030022 0xac4146404b801e) (w 0x22e400883410016 0x9b40c1405b801e 0xc025805b034a 0xca02dc00f064e)) (q (w 0x644005825b0786 0x369c15a81a50562 0xc9c45c813f0022 0x112032c00f0006) (w 0x12c02d806501d2 0xfa022c01b0122 0x4fc007806f1be2 0x3c00e80be807f)))) (q (q (q (w 0x3a9c048801b002a 0x440238831008a 0x3fc0ad81aa8037 0xabc18b8c8b0016) (w 0x3c0018011008e 0x172c0d24045827e 0x441e080810546 0x12e00d800f0006)) (q (w 0x11c33082d70099 0x4fc00780030022 0x25e2025c01b0096 0x3b2c16a8bf509b6) (w 0xc103813f0022 0x7340e8404d801e 0x3c00188210ffe 0x6c02280471062))) (q (q (w 0x4400e800e80b7 0x16c025801b008a 0x1a6c1078296803b 0x5c1d38e0516a2) (w 0x1d1c00e847707ae 0x1afc18082fd0e6e 0x1340e8883d0d86 0xc008803f02d2)) (q (w 0x20d4410805b001e 0x4fc3ff80fd0096 0x11c00d80451062 0xe6413281a4802f) (w 0x9c45a5819513ae 0xc00886730002 0x600b813f001e 0xc13881950ba5)))))) (q (q (q (q (q (w 0xa00dc017001e 0x400b800f158a 0x28456280868003 0x4fc00780030002) (w 0x29ec0984001802e 0xf1458c846b1892 0x25c0888033022e 0x366c0db81e317be)) (q (w 0xd9413580090cba 0x81c0d2822f1932 0x4fc0088673009a 0xd8c02383670046) (w 0x6c0078003002e 0x2aec29640018002 0x2646388328007 0x3412007c0010f31))) (q (q (w 0x429a40118002 0x6e0008a46802f 0x1fda00ec0011c55 0x8343e640338022) (w 0x116328833e807f 0x37fa023c0010ce9 0x2fbc5f9872d1e0a 0x14fc186873909ee)) (q (w 0x47472d8c0f0f02 0xae4387404b8936 0x4f42018d22809b 0x20c202dc49f0e16) (w 0x370c5f740658ab2 0x6ca033c1890b1e 0x400d84471a0a 0x40ea815680d7)))) (q (q (q (w 0x2fc078803e80df 0x55c03788310936 0x19f43ff403f8002 0x1143fb803f00ff) (w 0x1c2c035883b106e 0x6c40886510a0e 0x1c2c33e8804807f 0x13ec10b4045893e)) (q (w 0x2fb421a8421061e 0x20f40bc8a250f02 0x1e5438585bd1076 0xfc40885f3093e) (w 0x1294102840080d7 0x22ac3c387950942 0x205c2a78605093e 0x17cc40e8819103e))) (q (q (w 0x1bc2e181fa8103 0x39543ca87f70842 0x181441b849f0f02 0x6c040883d1076) (w 0x1be01f85f300d6 0xce445584a50409 0x396c022879509ee 0x1bc302849f0a7e)) (q (w 0x17cc00d883d1076 0xfe410806b007e 0x1b440b0875507d1 0x1294654883114c2) (w 0x21342df849b0942 0x140068dc3002e 0x212c1fd80cb02ae 0x2044000814b10a2))))) (q (q (q (q (w 0x20c2022c03f0036 0xee40c2842508ea 0xc34275806709c6 0x34056856107ae) (w 0x4dc00e81570fee 0x1a8424f87470e16 0x1fc00084bd0e72 0xfc00d849f0e16)) (q (w 0x1ae02288111076 0x41c780890fc5 0x416482f680df 0x20402f83388103) (w 0xbec18680670fee 0xeec28084550956 0x3ec271842508e6 0xfbc074818501fa))) (q (q (w 0x4740bf835d09d6 0x12fc03788310936 0x127c3a3870b027a 0x20ec25e87390d42) (w 0xfc02281371022 0x17e000806b0036 0x156408080190439 0x2ae4056838f0772)) (q (w 0x218442d85bf0d0a 0x20ec035805f0002 0x4dc01f801b008a 0x40858156808b) (w 0x19b41e38d3c80bf 0x16c4285808906fe 0x42de87ef1d9a 0x1ae02f855880cf)))) (q (q (q (w 0x163c289818507e9 0x1492037c001026e 0x92c00089ef0f6e 0x2b4035883100de) (w 0x1fdc1a5813702ae 0x6ca043c001003a 0x19a048c999078e 0x4f409b801d010e)) (q (w 0x40c3e6406795e2 0x21e17d83110102 0x24e691888507f1 0x6743fb825d00dd) (w 0x24c186830f010e 0x20dc41a854f0d2e 0x1ac056800d1062 0x50c0a3813702ae))) (q (q (w 0x19c1a5883b0002 0x1b2c022803f0036 0x3f4032400d9022 0x19e4f9806581d2) (w 0x19a035c2190fba 0x19e4338073060a 0xd439d871500fd 0x1094418883b0936)) (q (w 0x19c28580890772 0x4f41a4800d00d6 0x4dc02286cb1022 0x20da006c001007e) (w 0x127c38580358d4e 0x1e2033c033008b 0x1ae00080810592 0xbe2033c01700cd))))))))) (q (q (q (q (q (q (q (q (w 0x4164806b054e 0x3a402287f70b72 0x1a840c4808509a2 0x1744033406b897a) (w 0xbc72f856080cf 0x41c78c3b0926 0xc345f98e48805f 0x20c407b8e610ac2)) (q (w 0x3a441d8189005e 0x1fdc25e84d10d42 0x20ea017c0011c56 0xfc00d802f00d6) (w 0x2072017c067001a 0xf7c058406b80fe 0x142c04d838f0642 0x3bc3f788310fb2))) (q (q (w 0x3a4405805b01fa 0x127c385806b00fe 0x19c017800d09a2 0x1a4446406b807e) (w 0x1f6c1c7838313f6 0x3f407787f11062 0x1ac40f880d00b6 0xfc01784d101d2)) (q (w 0xbe0008067001a 0x24a4616809109c1 0x16c43db8e65080a 0x1a6000859b0996) (w 0x1afc385858f0496 0x1ae01f801d0312 0x13ac48680ad02ad 0x92c13d8b4d076a)))) (q (q (q (w 0x20ec2cd80690996 0x743fb806b18e2 0x6c01f800d00ce 0x2a64058401d8002) (w 0x6402f81610eaa 0x443fb883b00fa 0x232a02fc001071e 0x1a600088371486)) (q (w 0x7dc35388e10699 0x3984377819d053e 0xc3c2e2818701ee 0x640568ac1061a) (w 0x20d400887f704ae 0x20c4034883b106e 0x440882d900be 0xbc006801b003a))) (q (q (w 0xbc5788067007e 0x1f3454c888c803b 0x3a4077838313f6 0xe3c3ff83050d1e) (w 0x3a9c347402f8002 0x20ec0178831039a 0xfc033801d001a 0xf5c30b8752805f)) (q (w 0x22341ef832109d6 0x20c43ed8383092a 0x1a3c07480fd01de 0xbc433880d060a) (w 0xfc0068067003a 0x202c2018e5a801b 0x195c05d88ca803b 0x3b2017c001001a))))) (q (q (q (q (w 0x17e278871f092a 0x1564222810b1c21 0x1fda033c1370796 0x396c0ab804b010e) (w 0x20c425f80010c9a 0xfc00d80671076 0x12e0068811005e 0x19e18680c105dd)) (q (w 0x13442aa859d03b2 0xb6441d87811cb6 0xfc408804b0c9a 0x9dc005404b801a) (w 0x18cc6f2855880d3 0x16c2018219026e 0x16e3268e5b0ffe 0x109470283bb08e5))) (q (q (w 0x13ac0c284e30f36 0x24ac0bf811d06ba 0x4dc0a3883b063e 0x1ce435087470e16) (w 0x16c418849f097a 0x20443268e5b0b82 0xfc006802f0096 0x19c268402f8002)) (q (w 0x7420185550b3a 0x1e0472d81d9005e 0x3402588110c9a 0x2d3a006c821007e) (w 0x32200ec13b01d6 0x2d443e6402f807a 0xbc02f883c807f 0x12e24a813a805f)))) (q (q (q (w 0xe3c1f384df1301 0x4549405b8002 0x24c459b848c80bf 0x20c43e683330966) (w 0x5407480fd01de 0x19e00088110536 0x230a035c4b316b1 0x1be31d818d068e)) (q (w 0x1ce129824f0525 0x17c42f684510865 0x12d43bf806680f3 0x1fe6da82e480cf) (w 0x7644bd82ff1075 0xfc42cb8c5303ee 0x1ccc03c852b035a 0x6145f580670eb6))) (q (q (w 0x12fc3bf81470286 0xa6c03f80fd01f2 0x443fb84b50d3a 0x19e2ea80230036) (w 0xbec0ca89d50b2d 0x314c3dc81850dba 0x28844b8808b05ca 0x1fdc011814b112e)) (q (w 0xa6c00d84b50d3a 0x19e00880670baa 0xd14039c073116d 0x1fc41a883700f3) (w 0x51c032843f011e 0x1ba425a869d026e 0x22343e64081895e 0x125422684eb00be)))))) (q (q (q (q (q (w 0x3bc4188383071e 0x2042688a7301d2 0x1aa040c4bd0d42 0xbfc29b85570a9a) (w 0x1d6c16f86930a5a 0x2fac1a281f704a6 0xb7436e83f10b2e 0x1d7c34e818501f2)) (q (w 0x6c4b88897096a 0x1e2035c14b0046 0x1ac21f82e5011e 0x51c44b8a2112e2) (w 0x12d434e80230296 0x1ae00d84af0dd2 0xbe419802f0f99 0x1e629b854f1075))) (q (q (w 0x20d441b8db5005e 0x20c400184b50ebe 0x3d407c80ef011a 0x1ac268818914e6) (w 0x1fdc01180670102 0x6c00884bd0d42 0x153c08c40678656 0x298c04e807b12e2)) (q (w 0x3e40c280650006 0x1c441a406b826e 0xb942a786f680e3 0x20d46da883b0006) (w 0x54038808f106e 0x50c1a5806b0692 0xe3288653028e 0x17c446837b0fb5)))) (q (q (q (w 0x30ea035c38f1682 0xe0c4fd806b1882 0x3bc00d8065071e 0x407e883101d2) (w 0x193432986511066 0x1cc41a406580ce 0x23c0468837068e 0x1a746da806f05ca)) (q (w 0x61c362890f0d86 0x8c00180650fee 0x19c00d80110fee 0x429a80230ffe) (w 0x23c0b840039022 0x3a8a008c053035a 0x165c02c82110d2e 0x3d407c818507e2))) (q (q (w 0x61c008818a80a7 0x9a202cc8b30df6 0x1242032c0010882 0x427240678002) (w 0x1be00084e880d7 0x281a038c0010919 0x44f740738002 0x2060008b1680f7)) (q (w 0x1492042c0011349 0x461740878002 0x22e000899a8113 0x30ea048c0011991) (w 0x468140938002 0x25e0008aa0812b 0x163204cc0010a81 0x400c409b8002))))) (q (q (q (q (w 0x276000811a8033 0x17ba04fc0010299 0x439140a18002 0x296000841a8147) (w 0xb2053c0011139 0x4113402d8002 0x10600080408153 0x272a055c00103e1)) (q (w 0x40ee40ad8002 0x2c61168c448003 0x292059c22d0435 0x8b401340a5845a) (w 0x15e1168056804f 0x372006c0030019 0xb8c4c383a501d2 0x2de0d681650eba))) (q (q (w 0x7600e805b0079 0xcc02280031041 0x3092001c00d002a 0x109429c85a90a9a) (w 0x3a40338071074a 0x1d7c25786fb05ca 0x5c001400d896a 0x5625980648007)) (q (w 0x1166008c9d0275 0xa02dc92b1159 0xd9400140658686 0x2ee1b0800280e3) (w 0xa05fc36b0005 0x82c00140c18402 0x3160ae80028187 0xa063c3590005)))) (q (q (q (w 0xd7c00140c986e2 0x33603281f88197 0xa067c2af0005 0xacc00140d786ce) (w 0x3861b7800281b7 0xa071c35b0005 0x19432a40818102 0x3b61b1800281cf)) (q (w 0xa078cb5f0005 0x148c0014085810a 0x3de6ad800281e7 0xa04bc0970005) (w 0x377c00140f98a8e 0x3fe2b4800281f7 0x53a04dc09b0005 0x1e9c001410180ca))) (q (q (w 0x2ce05980028213 0xa08ac44b0005 0x3b8c001402d805a 0x4666508002822f) (w 0xa08dc2790005 0x188c001404f809e 0x47e0c98002823b 0xa090c2030005)) (q (w 0x18dc00140298052 0x4965fa80028247 0xa093c0650d01 0x2b4001412d8cb6) (w 0x4be3468002815b 0xa098c8a30005 0xe6c001413583da 0x600080028273))))))) (q (q (q (q (q (q (w 0x14a001c0650021 0x19402c401180ca 0xbd4055800a80a7 0x4dc0654059871e) (w 0x196074804f09a2 0x2ae428864b10cd 0x4ee37d81cd1ba1 0x1a840c4801309a1)) (q (w 0x10b46914013897a 0x102c14c809a827b 0x143c30787048137 0x13144878c71047a) (w 0x50e3158850827f 0x4fa0a2cec70c59 0x6a40a2413f90ca 0x12405089fc828b))) (q (q (w 0x51402080a700d6 0x30c00580710072 0x4fc5a5827d0b0a 0x69401981f501ae) (w 0x272020c0470182 0x4e44188cfb0f9e 0x2d2c0208071028a 0x3042c281a5027e)) (q (w 0x11c06b81f50066 0x14424e82f28083 0x2d2c3e780af09a2 0x12641881a90fe6) (w 0x13ac4e688650cb1 0x29c0358607073a 0x6a432c405180de 0x1914303809480d7)))) (q (q (q (w 0x12465c806b13f2 0x1fcc023858500a2 0x3040d28331027e 0x10406b81f50066) (w 0x13ac33b883c8083 0x1d0423780851076 0x3440498865097a 0x474065800701b2)) (q (w 0x12602080d700e2 0x14619781950d79 0x18fc4fc856b0111 0x11ba035c0850a5e) (w 0x1ac0d484bd0e82 0x36406883310126 0x47406581a5000e 0x12406b80ed00e2))) (q (q (w 0xe2441040418082 0x36d451540498066 0x10fc008818880df 0x1c2c0e6842e810b) (w 0x104410806f111e 0x2082044c8370066 0x36d42a940958082 0x2860198305013b)) (q (w 0x95c05088590b55 0x73435d40a18066 0x28400f82351062 0x95c04480410092) (w 0x20dc3ff8033012a 0xcc19f80948093 0x50401f806c8113 0x36d401981a900f6))))) (q (q (q (q (w 0x22404a80490082 0x49a01fc7ff0066 0x20da024c213189a 0x243c037403f807e) (w 0x21940c0406d898a 0xa5417e82de8113 0xfc0448836812b 0xfe00b80410066)) (q (w 0x10625e86a10109 0x73404a84c70e2d 0x23425a869d1042 0x20c45a7800c810b) (w 0xb7c17282fb01fa 0xcc25a869d035a 0xea40ed8dd0801b 0x261c29b855b077e))) (q (q (w 0x2ec01f4095835a 0x20dc03688208143 0xcc01f812503ea 0x6b42c8406d8142) (w 0x2542f2882e814f 0x1a6439387690b1e 0x31bc2c9800d053a 0x111c05381f50b16)) (q (w 0x229c24f87950e16 0x23c25a869d098a 0x189c0198041011a 0x38bc14e807e801b) (w 0x20845f98bef1cc2 0x16f401f82bb001a 0x1a74050806d0b62 0x20d4020808d096a)))) (q (q (q (w 0x21441d400d8066 0x6b40508041001a 0xfc05f8033106a 0x2fc432400d8ffe) (w 0x692006c03f001a 0x255a01fc60b01da 0x5e441d8895077a 0x65434c8727007e)) (q (w 0x6b441b87b50f9a 0x29cc07780f5106a 0x127c3c380130176 0x37e426884c5114e) (w 0x12f43508189011a 0xcc0068137002e 0x2082009c8650ffe 0x1c2c0098035806a))) (q (q (w 0x21940198017093e 0x106071898e8027 0x1a9c410406d888e 0x127c385883701ae) (w 0x4c006803300da 0x6b41fb823a80db 0x1c2c01a407f906a 0x4dc0198a730d7e)) (q (w 0x34009804101ae 0x243c03f4035888e 0x20c400f81890d8a 0x1b406b8041006a) (w 0x3409b84470066 0x3600d87ff0026 0x4e1f280c30ae5 0xfa01ac6df0199)))))) (q (q (q (q (q (w 0x8a4624403f8176 0x32020c0810026 0x2dc408b406d859e 0x2e4403380a90aa2) (w 0x4b408f8b4f009e 0x13e019801f106e 0x3c408b832506d9 0x38409a4067888e)) (q (w 0x27a03fc0a50016 0x1fc00280c300ca 0x13c01980a500ce 0x13e006801b00da) (w 0x18f45a783df0229 0x4d408580990146 0x104005811b025e 0x7fa020c033014a))) (q (q (w 0x264051863f05f6 0x219408d812f0216 0x2c061806480cf 0x2940208067013e) (w 0x6c02788651042 0x20dc019800d0046 0x20433580128083 0x3dc526807c8027)) (q (w 0x7c07082cf023e 0x2940d480130016 0x6c00680410066 0x3401980230302) (w 0x8c044401f906e 0x3400f88370066 0x34c192806a803f 0x6a400581a50212)))) (q (q (q (w 0x4c40b6800d026a 0x6a400980e1026a 0x6c00686430066 0x10601182408027) (w 0x10432480131079 0x3ea009c00d0066 0x126c0818ac105f6 0x20ec418807d0032)) (q (w 0x20840708033106a 0x6c00688370046 0x4a2006c013003e 0x20d441d883102f2) (w 0x219441b849f0f0e 0x6c00f8013001a 0x36d405a400d802e 0x26843e6401384ae))) (q (q (w 0x32e429e40199b6a 0xf14065401f994a 0xa400580c3012e 0x18bc3f489a28053) (w 0x15dc07080c908c2 0x161c00e8047017e 0x341f383130052 0x31c414486088053)) (q (w 0x31c1ab40418066 0x35400580c5008a 0x342c3801d0052 0xa0c1e680b88053) (w 0x32408b862f0106 0x21c01d80bf01c2 0xee002800d00f6 0x20c23087f50171))))) (q (q (q (q (w 0xe40238d1f0aee 0x32408b862f0506 0x10418980f901c2 0x161c00e87cf1042) (w 0xe60148005001a 0x4dc26b804b13fd 0xe421280450076 0x20840208029000e)) (q (w 0x161c00e88310f9e 0x43c0594007801a 0x384000801d026a 0xa600680330036) (w 0x278a01cc0e5022d 0x7401c80071a3e 0x1e00680290b0e 0x25c0868c350135))) (q (q (w 0x76006838f0ab2 0x16dc1e083ad0161 0x172014c00d0066 0x21dc174403b84ae) (w 0x164c336860300aa 0xdcc01dc1430076 0x1afc12b803d0192 0x10bc38889670e16)) (q (w 0x3441b82251042 0x10601980070b82 0x6200ec007003a 0x342ac87ff01d2) (w 0xea00cc1650066 0x1afc12b83890192 0x10bc38889670e16 0xf401985c11042)))) (q (q (q (w 0x10bc38580190077 0xcc00e802b1042 0x3441b80070b82 0x24c1c780408033) (w 0x6400682251a96 0x14b405b88348033 0xe3c3ff80e70db6 0xec0068033097e)) (q (w 0x20841c4842f0e16 0x3441b80190056 0xcc00385c10cae 0x1cec09d87fe8033) (w 0x2c40d383a508ee 0xcc2db83c102ea 0x20ea00ec831001a 0x11dc39a878707f2))) (q (q (w 0xddc0be854d074a 0x3fc08c81a5037e 0x41c2db83c1003a 0x6441887cf19f6) (w 0x1c2e0800d0066 0x36d40a04007802e 0x76006802c8033 0x19940804007800e)) (q (w 0x20f4260869f017a 0x1afc35887cd1a02 0x1c2c387808d011e 0x20c412b842f0886) (w 0x1ffa01dc8370f9e 0x208401d87cd0606 0x3411280070066 0x1342174007801e)))))))) (q (q (q (q (q (w 0x208441b87ff1076 0x1ffa007c00d0066 0x1c41087cd0032 0x7400b88370066) (w 0xe742b18416800f 0x16dc06085af034a 0x20d200cc3c101e6 0x12bc006803300a6)) (q (w 0xf606b80068077 0x352c09585810241 0xe0c13b80750122 0x341c780070046) (w 0x14c3a983d68083 0x1f34019800d01de 0x12545a7805f09d6 0x6c1c788350082))) (q (q (w 0x22020c00d008e 0x6c01d8041007a 0x2401d404181de 0x1ffc02087cc808b) (w 0x1e2020c0070046 0x3407780530eca 0x14a43e68033035a 0xe3c04b883500b2)) (q (w 0x20dc00d803d0046 0x1040068007002e 0x1f3407780448083 0x1ffc00d803d0082) (w 0x3b1a020c0070046 0x14c3a989f500e2 0x20c40068033106a 0x1ffc3e680070076)))) (q (q (q (w 0x8c02087cf007a 0xe2003c01b000e 0x340108039801a 0x25c0054021800e) (w 0x1c314838f002a 0x36d435d4015801a 0x1f8c5ec883c807b 0x19e2020c82104ae)) (q (w 0x19142a6883d15c6 0xf417d830105fa 0x10412b8499092e 0x11601988371042) (w 0x11424a8041106d 0x8400a88310066 0x4a010c7ff0036 0x2343bd841f0092))) (q (q (w 0x36d441a895b00a6 0xc0417e86450a9a 0x208412b803d05f6 0x6c418800d0066) (w 0x5441880fd002a 0x10628480ac8027 0x1045a88013106d 0x4e3ff80070042)) (q (w 0xad409180011839 0x60068007019e 0x600080170025 0x341c7809700d1) (w 0x1d8c47783d68027 0x41406e83a5130e 0x13ac02c800b0a52 0x12c41ef805f0116))))) (q (q (q (w 0x20d40098495111a 0x341c780df012e 0x6c0198001000e 0x95c0e6803c8043) (w 0x20dc41880331042 0x1ffc000801b0042 0x7346da813c8043 0x2c3c41880331042)) (q (w 0x1ffc00d80010042 0x29ca000c00d005a 0xcc35f81650006 0x256c0b380fd001a) (w 0x208412b8db5106a 0x20c401980fd106e 0x2c1f180628007 0xac0908bbb0746))) (q (q (w 0xf0400384b309a6 0x15a010c5b7001a 0x644b78c6f19e6 0x10ec01085b70066) (w 0x342c383c100c2 0x3a9441040198002 0x3ac2758033106e 0x3401c849516a2)) (q (w 0x440174021800e 0xcc00488350076 0x1ffc003800d0226 0x2400187fe8013) (w 0xe01080190002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1794240),(1,136905305358518),(3,152),(6,115),(7,74962256293699468669681686),(9,120411020517522),(10,16711901399),(11,241),(13,231),(14,183),(15,9298239996917420523642),(17,1581239),(19,1035927981061693487),(20,1040449724912943238),(21,127008022519922),(24,76170813119880326979903527),(25,46),(26,222104301953034),(31,136902150979729),(40,7121204404911619604625),(44,623996741539562493402816790642),(45,9298276023517160628278),(46,13577920657409239253040),(47,120960977617101),(55,91282385702895668034920490),(56,1581213),(57,120410617782426),(59,1892567),(75,14698561675),(77,1117013116057706610),(78,69519949751626503601643534),(85,1135043460169949304),(93,1581237),(97,1400971),(107,2072769),(109,12013690994),(110,118211594469526),(111,1035946122064060530),(118,1581229),(144,124259243548786),(178,3383607),(205,986406525491798130),(230,136352328237113),(319,4169378517665150279694),(323,3732409073848838952774638649884808),(389,8154384206473894936712),(441,74962256118053581617635375),(455,120410953375858),(480,15504007282),(529,23623073872),(535,1441214007528063023),(579,1139534964968824946),(721,1585405623943790679),(863,3383583),(882,1135039062123438192),(886,194069641224206),(929,1085473625417654417),(1094,119311441690777),(1095,3383599),(1142,106115288629401),(1203,3481969),(1209,1135026962529476624),(1219,13208332681418425950255),(1410,869295894964707473),(1415,16175030487),(1423,29058351118),(1445,106114214731921),(1491,157236001693710),(1591,130857051988138),(1592,9664061455),(1618,16107307089),(1628,138553096110173),(1629,435806883542358030672054009992),(1754,126456051392551),(1840,222654258888719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2c1d180c318dd 0xac09084870052 0x262db800d0782 0x20c407e81cd001d) (w 0x2600187ff0012 0xdcc00783050155 0x1dc41880fd0066 0x400188210012)) (q (w 0x3c02d8802801f 0x4001800900ee 0x5946da82e28003 0x20ec182842f0e16) (w 0x398401a40098066 0x174109809d011a 0x1c44447896700de 0x20ec182842f0e16))) (q (q (w 0x2407a803304ae 0x1ffc41080010006 0x600b801d106e 0x2ec0d2400381ae) (w 0xa1a007c0010013 0x23b4021805100e2 0x44405d80ed001e 0x1c00081950046)) (q (w 0x40ca803e801f 0xc2c02f4011800e 0x4c0cd8037111a 0xe3c06f80970016) (w 0x40ca801b001a 0x36c04d4019800e 0xf4c2b6401d801a 0x9c01281f30266)))) (q (q (q (w 0x401180070066 0x845828cba8043 0xdc47681a504fa 0x1c0008195000a) (w 0x1400e800e800b 0x6400080ed0176 0x23b2002c01b0022 0x1c002874301da)) (q (w 0x13fc21140058002 0x2e9c35f87470fc6 0x20c43ff800f98e2 0x5c00a883d194a) (w 0xc000802300e2 0x261a008c033000a 0x4dc1d28b1f0eca 0x14a4082807301ba))) (q (q (w 0x4c02c800b111a 0xe3c06f8097106a 0xc003800d0ffe 0x44019800518e2) (w 0x2e00080230036 0x146528071001d 0x20f43ff80010066 0x8c00588310006)) (q (w 0x1c4000400b8002 0xc37685a2801b 0x20c4019800518e2 0x2c0068011161e) (w 0x1600080230ffe 0x45a580ed0011 0x9fc3724007800e 0x32e400f89730062))))) (q (w 0xcc00180010046 0xcc638800500e2 0x5c000801b000e 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h79 h94 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u117 Z1058 117),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z294 u66 66),Z1227,Z2203,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z542,Z1399,Z2354,Z3589⟩,⟨(R u94 Z716 94),(R u94 Z1547 94),(R u117 Z2738 117),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4067 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2061 u103 103) u112 112),(R Z3015 u114 114)⟩,⟨Z369,(R Z1260 u17 17),(R u48 Z2235 48),Z3337⟩,⟨Z603,Z1427,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3639⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R u117 Z2787 117),Z3883⟩⟩,⟨⟨⟨Z177,Z4118,Z177,Z177⟩,(R Z1176 u95 95),Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2282,Z3462⟩,⟨Z628,Z1446,Z2630,Z3739⟩,⟨Z960,(R u34 Z1810 34),Z2872,Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,(R u98 Z2152 98),(R Z3200 u30 30)⟩,⟨Z486,(R (R Z1364 u31 31) u59 59),(R Z2323 u125 125),Z3536⟩,⟨(R Z666 u79 79),(R u94 Z1527 94),Z2681,Z3789⟩,⟨(R u82 Z998 82),Z1887,Z2919,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1065 117),(R u98 Z1950 98),Z2977⟩,⟨(R u15 Z305 15),Z1231,Z2214,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z554,Z1404,Z2364,Z3613⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1606,(R (R u117 Z2747 117) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2070,Z3085⟩,⟨Z391,Z1268,(R u48 Z2242 48),Z3375⟩,⟨Z610,Z1432,Z2488,Z3661⟩,⟨Z924,(R (R Z1768 u33 33) u39 39),Z2794,Z3895⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4123,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1181 u95 95),(R Z2114 u97 97),(R u63 Z3125 63)⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R Z2297 u47 47),Z3467⟩,⟨(R u15 Z633 15),Z1466,(R Z2645 u123 123),Z3759⟩,⟨(R Z964 u81 81),(R u98 Z1828 98),(R Z2881 u55 55),Z3924⟩⟩,⟨⟨(R u65 Z237 65),Z1212,(R u98 Z2160 98),(R u94 Z3222 94)⟩,⟨Z512,Z1370,(R Z2328 u125 125),Z3543⟩,⟨(R (R Z692 u16 16) u30 30),(R u94 Z1532 94),Z2692,Z3800⟩,⟨(R u82 Z1008 82),Z1905,Z2931,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4053 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1077 18),(R u48 Z2026 48),Z2992⟩,⟨(R Z323 u39 39),Z1235,(R Z2221 u123 123),Z3321⟩,⟨(R Z564 u79 79),Z1413,(R Z2376 u112 112),Z3617⟩,⟨Z815,(R (R Z1631 u16 16) u31 31),(R (R u117 Z2752 117) u125 125),Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z4103 u39 39) u103 103),Z139,Z139⟩,Z1132,Z2083,(R Z3094 u59 59)⟩,⟨Z401,Z1277,Z2258,Z3434⟩,⟨Z615,Z1438,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3704⟩,⟨Z937,Z1792,(R u127 (R u117 Z2834 117) 127),Z3902⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4131,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1187,(R u34 Z2125 34),(R u63 Z3137 63)⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2304,Z3493⟩,⟨Z650,(R (R Z1470 u30 30) u31 31),Z2655,Z3763⟩,⟨(R Z969 u81 81),(R u98 Z1838 98),Z2898,Z3930⟩⟩,⟨⟨Z247,Z1216,Z2170,(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63)⟩,⟨(R u15 Z519 15),(R (R Z1389 u95 95) u123 123),(R u48 Z2332 48),Z3561⟩,⟨Z701,(R u94 Z1536 94),(R Z2696 u114 114),Z3826⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R Z2938 u59 59),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),Z2053,Z2998⟩,⟨(R (R Z350 u79 79) u103 103),Z1247,(R u48 Z2228 48),Z3327⟩,⟨Z595,Z1423,(R Z2381 u112 112),Z3632⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1657 u95 95) u128 128),(R (R Z2776 u50 50) u53 53),Z3875⟩⟩,⟨⟨⟨Z173,(R (R Z4111 u39 39) u103 103),Z173,Z173⟩,(R (R Z1153 u31 31) u55 55),Z2091,Z3113⟩,⟨Z405,(R Z1286 u81 81),(R Z2270 u112 112),Z3452⟩,⟨(R u15 Z619 15),Z1442,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z950,Z1799,(R u127 (R u117 Z2847 117) 127),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u34 Z2137 34),Z3183⟩,⟨(R u65 Z452 65),Z1341,Z2313,Z3510⟩,⟨Z654,(R u94 Z1479 94),(R Z2670 u50 50),Z3773⟩,⟨(R u18 Z981 18),Z1850,(R Z2909 u128 128),Z3938⟩⟩,⟨⟨Z277,Z1223,(R (R Z2196 u47 47) u59 59),(R u63 Z3266 63)⟩,⟨(R u15 Z529 15),(R (R Z1393 u95 95) u123 123),(R u48 Z2342 48),Z3578⟩,⟨Z710,(R u94 Z1541 94),(R u117 Z2729 117),Z3831⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1936 98),Z2958,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4040,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u117 Z1059 117),(R u98 Z1944 98),Z2965⟩,⟨(R Z298 u66 66),Z1228,Z2205,(R u63 Z3271 63)⟩,⟨Z546,Z1400,Z2361,Z3591⟩,⟨Z719,(R u94 Z1548 94),(R u117 Z2739 117),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R (R Z2062 u103 103) u112 112),(R Z3016 u114 114)⟩,⟨(R Z378 u16 16),Z1262,(R u48 Z2236 48),Z3339⟩,⟨Z604,Z1428,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3641⟩,⟨(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u117 Z2788 117),Z3884⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,(R Z1177 u95 95),Z2106,(R Z3121 u123 123)⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),Z2283,Z3463⟩,⟨(R u15 Z630 15),Z1447,Z2633,Z3745⟩,⟨Z961,(R u34 Z1812 34),Z2875,Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,(R u98 Z2154 98),(R Z3201 u30 30)⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),(R Z2325 u125 125),Z3539⟩,⟨(R Z667 u79 79),(R u94 Z1528 94),Z2682,Z3791⟩,⟨(R u82 Z999 82),(R u117 Z1888 117),Z2920,(R (R Z3949 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4048,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u117 Z1069 117),Z1955,Z2978⟩,⟨(R u15 Z308 15),Z1232,(R Z2217 u123 123),Z3317⟩,⟨Z558,Z1406,Z2365,Z3614⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1628 u30 30) u31 31),(R (R u117 Z2748 117) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2076,Z3087⟩,⟨Z395,Z1271,Z2252,Z3385⟩,⟨Z612,Z1433,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3670⟩,⟨Z934,(R (R Z1769 u33 33) u39 39),Z2795,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R Z2115 u97 97),(R u63 Z3127 63)⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R Z2299 u47 47),Z3488⟩,⟨(R u15 Z634 15),Z1467,(R Z2646 u123 123),Z3760⟩,⟨(R Z965 u81 81),(R u98 Z1829 98),(R Z2883 u55 55),Z3925⟩⟩,⟨⟨(R u65 Z238 65),Z1213,(R u98 Z2161 98),(R u94 Z3223 94)⟩,⟨(R u15 Z513 15),Z1375,Z2329,Z3553⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1533 94),Z2693,Z3813⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),(R Z2933 u59 59),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),(R u48 Z2028 48),Z2994⟩,⟨Z329,Z1236,(R Z2222 u123 123),Z3323⟩,⟨Z565,Z1418,(R Z2377 u112 112),Z3618⟩,⟨Z817,(R u94 Z1643 94),Z2753,Z3869⟩⟩,⟨⟨⟨Z141,(R (R Z4104 u39 39) u103 103),Z141,Z141⟩,Z1135,(R Z2086 u33 33),(R Z3096 u59 59)⟩,⟨Z402,Z1280,Z2259,Z3437⟩,⟨Z616,Z1439,Z2594,Z3706⟩,⟨(R Z941 u17 17),(R (R Z1794 u97 97) u103 103),(R u127 Z2837 127),Z3903⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,(R u34 Z2132 34),(R u63 Z3140 63)⟩,⟨(R u65 Z447 65),(R u94 (R u82 Z1331 82) 94),Z2306,Z3495⟩,⟨Z651,(R (R Z1471 u30 30) u31 31),Z2656,Z3764⟩,⟨Z970,(R u98 Z1839 98),Z2904,Z3934⟩⟩,⟨⟨(R Z270 u2 2),Z1217,(R (R Z2191 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),(R u48 Z2333 48),Z3572⟩,⟨(R u94 Z703 94),(R u94 Z1538 94),(R Z2697 u114 114),Z3828⟩,⟨Z1021,(R u34 Z1918 34),Z2946,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),Z2056,Z3003⟩,⟨(R (R Z351 u79 79) u103 103),Z1248,(R u48 Z2229 48),Z3328⟩,⟨Z596,Z1424,(R u127 Z2420 127),Z3633⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u117 Z2781 117),Z3880⟩⟩,⟨⟨⟨Z174,(R (R Z4112 u39 39) u103 103),Z174,Z174⟩,(R (R Z1154 u31 31) u55 55),Z2093,Z3117⟩,⟨(R u1 Z408 1),Z1288,(R Z2271 u112 112),Z3456⟩,⟨(R u15 Z620 15),Z1443,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z951,(R u34 Z1800 34),(R u127 Z2850 127),Z3912⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4157,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1196,(R u98 Z2145 98),Z3185⟩,⟨Z455,Z1344,Z2315,Z3517⟩,⟨Z663,(R u94 Z1481 94),(R Z2673 u50 50),Z3774⟩,⟨(R u18 Z985 18),Z1852,(R Z2910 u128 128),Z3939⟩⟩,⟨⟨Z282,Z1224,Z2197,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u15 Z530 15),Z1394,(R u48 Z2343 48),Z3579⟩,⟨(R u94 Z711 94),(R u94 Z1542 94),(R u117 Z2730 117),Z3832⟩,⟨Z1051,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u98 Z1948 98),Z2966⟩,⟨Z300,Z1229,Z2207,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z547,Z1401,Z2362,Z3595⟩,⟨(R u15 Z735 15),(R u94 Z1551 94),(R u117 Z2742 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4069,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2064,(R Z3017 u114 114)⟩,⟨Z384,Z1264,(R u48 Z2240 48),Z3341⟩,⟨Z605,Z1429,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3644⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,(R u117 Z2789 117),Z3885⟩⟩,⟨⟨⟨Z185,Z4121,Z185,Z185⟩,(R Z1179 u95 95),Z2109,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2286,Z3464⟩,⟨(R u15 Z631 15),Z1464,(R Z2641 u123 123),Z3756⟩,⟨Z962,(R u98 Z1826 98),Z2878,Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,(R u98 Z2157 98),(R Z3203 u30 30)⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),(R Z2326 u125 125),Z3540⟩,⟨(R Z668 u79 79),(R u94 Z1529 94),Z2690,Z3792⟩,⟨(R u82 Z1000 82),(R u117 Z1898 117),Z2921,Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R Z1070 u81 81),Z2011,(R Z2989 u50 50)⟩,⟨(R u15 Z314 15),Z1233,(R Z2219 u123 123),Z3318⟩,⟨(R Z559 u79 79),Z1407,Z2374,Z3615⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R u117 Z2750 117) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2077,(R Z3092 u59 59)⟩,⟨Z396,Z1273,Z2253,Z3399⟩,⟨Z613,Z1436,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3697⟩,⟨Z935,Z1780,Z2799,Z3900⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,Z1184,(R u34 Z2119 34),(R u63 Z3128 63)⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1325 82) 94),(R Z2300 u47 47),Z3489⟩,⟨Z637,(R (R Z1468 u30 30) u31 31),Z2647,Z3761⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R Z2884 u55 55),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1214,(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1381,(R u48 Z2330 48),Z3559⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1534 94),(R Z2694 u114 114),Z3816⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),(R Z2934 u59 59),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R u48 Z2029 48),Z2995⟩,⟨Z332,Z1239,Z2223,Z3324⟩,⟨(R Z588 u16 16),Z1420,(R Z2378 u112 112),Z3619⟩,⟨Z820,(R u94 Z1646 94),Z2767,Z3873⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z4108 u39 39) u103 103),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1141,(R Z2088 u33 33),Z3111⟩,⟨Z403,(R Z1282 u81 81),Z2265,Z3439⟩,⟨Z617,Z1440,(R (R Z2615 u55 55) u59 59),Z3716⟩,⟨Z948,(R (R Z1795 u97 97) u103 103),(R u127 Z2841 127),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,(R u34 Z2134 34),(R Z3149 u53 53)⟩,⟨(R u65 Z449 65),(R u94 (R u82 Z1332 82) 94),Z2307,Z3496⟩,⟨Z652,(R Z1473 u31 31),Z2664,Z3765⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R Z2906 u128 128),Z3936⟩⟩,⟨⟨Z275,Z1218,(R (R Z2193 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z524 15),(R Z1391 u123 123),Z2339,Z3575⟩,⟨(R u94 Z705 94),(R u94 Z1539 94),(R Z2699 u114 114),Z3829⟩,⟨Z1023,(R u34 Z1924 34),Z2947,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u94 (R u82 Z1107 82) 94),(R (R Z2058 u103 103) u112 112),Z3004⟩,⟨(R (R Z352 u79 79) u103 103),Z1251,(R u48 Z2230 48),Z3333⟩,⟨Z598,Z1425,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3635⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),(R u117 Z2782 117),Z3881⟩⟩,⟨⟨⟨Z175,(R (R Z4113 u39 39) u103 103),Z175,Z175⟩,(R (R Z1155 u31 31) u55 55),Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R Z2275 u112 112),Z3458⟩,⟨(R u15 Z621 15),Z1444,Z2621,Z3733⟩,⟨Z952,(R u34 Z1801 34),Z2859,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R u98 Z2148 98),Z3198⟩,⟨Z472,Z1349,Z2317,Z3521⟩,⟨Z664,Z1490,Z2678,Z3784⟩,⟨Z995,(R (R (R Z1875 u33 33) u39 39) u53 53),Z2912,Z3944⟩⟩,⟨⟨Z287,Z1225,Z2200,(R u63 Z3268 63)⟩,⟨(R u15 Z531 15),Z1395,(R u48 Z2344 48),Z3581⟩,⟨(R u94 Z713 94),(R u94 Z1545 94),(R u117 Z2732 117),Z3835⟩,⟨(R u117 Z1053 117),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1064 117),(R u98 Z1949 98),Z2969⟩,⟨(R u15 Z302 15),Z1230,Z2209,(R u63 Z3273 63)⟩,⟨Z548,Z1403,Z2363,Z3596⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1552 94),(R u117 Z2745 117),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2065,Z3071⟩,⟨Z388,Z1265,(R u48 Z2241 48),Z3352⟩,⟨Z609,Z1430,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3651⟩,⟨Z917,Z1754,Z2793,Z3886⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,(R Z1180 u95 95),(R Z2112 u97 97),(R Z3123 u128 128)⟩,⟨(R u1 Z424 1),(R u94 (R u82 Z1319 82) 94),Z2295,Z3465⟩,⟨(R u15 Z632 15),Z1465,(R Z2642 u123 123),Z3758⟩,⟨Z963,(R u98 Z1827 98),(R Z2880 u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,(R u98 Z2158 98),(R u94 Z3221 94)⟩,⟨(R Z510 u66 66),Z1369,(R Z2327 u125 125),Z3542⟩,⟨Z671,(R u94 Z1530 94),Z2691,Z3799⟩,⟨(R u82 Z1007 82),(R (R Z1900 u97 97) u103 103),Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u48 Z2025 48),(R Z2990 u50 50)⟩,⟨(R u15 Z317 15),Z1234,(R Z2220 u123 123),Z3319⟩,⟨(R Z560 u79 79),Z1412,Z2375,Z3616⟩,⟨Z814,(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R u117 Z2751 117) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,Z2080,(R Z3093 u59 59)⟩,⟨Z400,Z1274,Z2257,Z3412⟩,⟨Z614,Z1437,(R u117 Z2525 117),Z3703⟩,⟨Z936,Z1781,(R Z2805 u114 114),Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4130,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1186,(R u34 Z2122 34),(R u63 Z3136 63)⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2303,Z3491⟩,⟨Z643,(R (R Z1469 u30 30) u31 31),Z2652,Z3762⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),Z2897,Z3929⟩⟩,⟨⟨Z244,Z1215,Z2166,(R u63 Z3232 63)⟩,⟨(R u15 Z518 15),(R Z1388 u95 95),(R u48 Z2331 48),Z3560⟩,⟨(R u94 Z700 94),(R u94 Z1535 94),(R Z2695 u114 114),Z3823⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R Z2935 u59 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u48 Z2031 48),Z2997⟩,⟨(R (R Z348 u79 79) u103 103),Z1242,(R u48 Z2224 48),Z3325⟩,⟨(R Z590 u16 16),Z1421,(R Z2379 u112 112),Z3620⟩,⟨(R (R Z825 u79 79) u112 112),Z1649,Z2768,Z3874⟩⟩,⟨⟨⟨Z172,(R (R Z4110 u39 39) u103 103),Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),(R Z2089 u33 33),Z3112⟩,⟨Z404,(R Z1285 u81 81),Z2269,Z3445⟩,⟨Z618,Z1441,(R (R Z2616 u55 55) u59 59),Z3719⟩,⟨Z949,(R (R Z1798 u97 97) u103 103),(R u127 (R u117 Z2843 117) 127),Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R u34 Z2135 34),Z3177⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2309,Z3500⟩,⟨Z653,(R u94 Z1478 94),Z2665,Z3769⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R Z2907 u128 128),Z3937⟩⟩,⟨⟨Z276,Z1222,(R (R Z2195 u47 47) u59 59),(R u63 Z3265 63)⟩,⟨(R u15 Z525 15),(R (R Z1392 u95 95) u123 123),(R u48 Z2341 48),Z3577⟩,⟨(R u94 Z707 94),(R u94 Z1540 94),(R u117 Z2727 117),Z3830⟩,⟨Z1025,(R u98 Z1932 98),Z2948,(R (R Z4022 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),(R (R Z2059 u103 103) u112 112),Z3007⟩,⟨Z353,(R Z1259 u17 17),Z2233,Z3335⟩,⟨Z600,Z1426,(R u48 (R Z2456 u47 47) 48),Z3637⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R u117 Z2783 117),Z3882⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,Z1156,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z414 1),(R u18 Z1296 18),Z2276,Z3460⟩,⟨(R u15 Z622 15),Z1445,Z2624,Z3735⟩,⟨Z953,(R u34 Z1802 34),Z2871,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u98 Z2151 98),(R Z3199 u30 30)⟩,⟨(R Z483 u2 2),(R (R Z1363 u31 31) u59 59),Z2320,Z3524⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2680,Z3787⟩,⟨(R u82 Z997 82),(R u117 Z1886 117),Z2918,Z3945⟩⟩,⟨⟨Z288,Z1226,Z2201,(R u63 Z3269 63)⟩,⟨Z541,Z1398,(R u48 Z2345 48),Z3582⟩,⟨(R u94 Z714 94),(R u94 Z1546 94),(R u117 Z2733 117),Z3837⟩,⟨Z1057,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),(R (R Z4038 u39 39) u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
