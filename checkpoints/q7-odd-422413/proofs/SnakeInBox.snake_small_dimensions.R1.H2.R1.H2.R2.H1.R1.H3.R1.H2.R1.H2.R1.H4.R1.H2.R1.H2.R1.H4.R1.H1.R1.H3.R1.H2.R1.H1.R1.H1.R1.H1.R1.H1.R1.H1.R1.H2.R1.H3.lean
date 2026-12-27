import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 31339772796967) (lf 1859683) (lf 126453501706256)) (node (lf 936845489248256140) (lf 139101174472891) (lf 64329148424243) (lf 936845489248256140)) (node (lf 6107389979) (lf 14027432077) (lf 25636634746) (lf 6107389979)) (node (lf 1450121) (lf 119311441649815) (lf 3293515) (lf 1450121))) (node (node (lf 7305658333200028598407) (lf 66524816023607) (lf 66528037642343) (lf 105565330604086)) (node (lf 1220629) (lf 12953518256) (lf 68727597867093) (lf 1220629)) (node (lf 86322065875085) (lf 132505178579089) (lf 3482023) (lf 86322065875085)) (node (lf 4094009387) (lf 12691760790363645214744) (lf 3391835) (lf 4094009387))) (node (node (lf 13624254603) (lf 1531963) (lf 16040878251) (lf 126456722931776)) (node (lf 100615582834835) (lf 117661167575174) (lf 13872528070709319761976) (lf 100615582834835)) (node (lf 221199) (lf 133605361377491) (lf 3309867) (lf 221199)) (node (lf 62125695688749) (lf 12765696388745191374874) (lf 3457393) (lf 62125695688749))) (node (node (lf 3154255887) (lf 103366643826858) (lf 16175194343) (lf 2064508)) (node (lf 119309428007063) (lf 1486237360156401674) (lf 68727329366109) (lf 119309428007063)) (node (lf 56628003266567) (lf 14832836821) (lf 3391803) (lf 56628003266567)) (node (lf 63225610018867) (lf 68725718605901) (lf 3375485) (lf 63225610018867)))) (node (node (node (lf 9799024774) (lf 1396146674501730326) (lf 16242229475) (lf 100065759117336)) (node (lf 3422773267) (lf 138551351550138) (lf 13651140117478999998514) (lf 3422773267)) (node (lf 102814874558603) (lf 8707854109071898132620) (lf 8658067569) (lf 102814874558603)) (node (lf 1908873) (lf 122609976533143) (lf 3490127) (lf 1908873))) (node (node (lf 10268844169) (lf 11511056563710617616408) (lf 132506789404873) (lf 131953610063926)) (node (lf 116558434312338) (lf 1679561) (lf 139104933028083) (lf 116558434312338)) (node (lf 121508719730843) (lf 131955422757008) (lf 3244315) (lf 121508719730843)) (node (lf 26941189316623) (lf 136903762043081) (lf 3244381) (lf 26941189316623))) (node (node (lf 11476885643) (lf 67624059232283) (lf 130857723052202) (lf 119861129461846)) (node (lf 118209782161559) (lf 14027399367) (lf 136904835801273) (lf 118209782161559)) (node (lf 237593) (lf 1089990970954121427) (lf 3457327) (lf 237593)) (node (lf 62126769446929) (lf 121510733439179) (lf 3424627) (lf 62126769446929))) (node (node (lf 3154239495) (lf 102816283967642) (lf 16040911023) (lf 136355548954736)) (node (lf 972878684850667668) (lf 119860459298954) (lf 114852675792889672658288700) (lf 972878684850667668)) (node (lf 15503581351) (lf 16443416725) (lf 3375425) (lf 15503581351)) (node (lf 11289920815357093109778) (lf 121510733455517) (lf 3383707) (lf 11289920815357093109778)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 1612345848116068390) (lf 1245208)) (node (lf 12013707411) (lf 4362575921) (lf 134706483585203) (lf 12013707411)) (node (lf 120409073868939) (lf 183623811153934) (lf 8657969217) (lf 120409073868939)) (node (lf 32438747488267) (lf 999917878962077846) (lf 3342675) (lf 32438747488267))) (node (node (lf 1812062219) (lf 12416639129) (lf 16712081641) (lf 1523770)) (node (lf 47832447000599) (lf 1630279) (lf 136355885498580) (lf 47832447000599)) (node (lf 121508719730829) (lf 63227757764691) (lf 3522847) (lf 121508719730829)) (node (lf 1360112928808026126) (lf 136903761928345) (lf 3260771) (lf 1360112928808026126))) (node (node (lf 86321394720907) (lf 67623924883483) (lf 68727060930637) (lf 126458467762266)) (node (lf 963870386017198226) (lf 14564335817) (lf 136904768684216) (lf 963870386017198226)) (node (lf 532505) (lf 5973385299) (lf 3424565) (lf 532505)) (node (lf 106114751783057) (lf 120410684874907) (lf 3252619) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 1085498367919587536) (lf 96216999387275)) (node (lf 1269787) (lf 6241787981) (lf 139104664395965) (lf 1269787)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3178821) (lf 100617059360903)) (node (lf 133603213598867) (lf 139103053717661) (lf 3506559) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 1044962122311188646) (lf 1277980)) (node (lf 12013756563) (lf 106115490054320) (lf 134156727763122) (lf 12013756563)) (node (lf 981886983751221386) (lf 7583965261) (lf 3293443) (lf 981886983751221386)) (node (lf 11745452171) (lf 66526426882121) (lf 3490135) (lf 11745452171))) (node (node (lf 5033385995) (lf 16711688377) (lf 16040960171) (lf 136351925076026)) (node (lf 3691175943) (lf 12027736550504451858438) (lf 66528305946681) (lf 3691175943)) (node (lf 990895282651873420) (lf 12470512451469814947858) (lf 3260709) (lf 990895282651873420)) (node (lf 1071953480082833550) (lf 51133398278219) (lf 3506535) (lf 1071953480082833550))) (node (node (lf 112160656171146) (lf 11585104749883086422042) (lf 16980484301) (lf 1884262)) (node (lf 101715094462613) (lf 8560262142083443769480) (lf 8255332443) (lf 101715094462613)) (node (lf 19596214316) (lf 14564368595) (lf 3473719) (lf 19596214316)) (node (lf 16174686353) (lf 990912328639266970) (lf 3506553) (lf 16174686353))) (node (node (lf 95667176464518) (lf 68723839311925) (lf 1085498367650955440) (lf 95667176464518)) (node (lf 3959644179) (lf 15906480331) (lf 139104597278908) (lf 3959644179)) (node (lf 1515687) (lf 119311441748167) (lf 3342661) (lf 1515687)) (node (lf 7852204085) (lf 1135028616763703452) (lf 102264245534736) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 31339772698647) (lf 23757373539) (lf 136349106503696)) (node (lf 936845489248256136) (lf 139100906021021) (lf 63228563054643) (lf 936845489248256136)) (node (lf 85232590957988797898440714) (lf 15906611405) (lf 1958111) (lf 85232590957988797898440714)) (node (lf 1908913) (lf 122609976631495) (lf 3359055) (lf 1908913))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 62129454243913) (lf 119858981978166)) (node (lf 86321931657363) (lf 106115490054320) (lf 68727597867061) (lf 86321931657363)) (node (lf 103914386186389) (lf 132505178546321) (lf 3514795) (lf 103914386186389)) (node (lf 7315365933) (lf 12691900403601361141784) (lf 3440987) (lf 7315365933))) (node (node (lf 10403045515) (lf 33539064487963) (lf 16040681643) (lf 131954281152576)) (node (lf 118207768879251) (lf 126457260597382) (lf 136905641238745) (lf 118207768879251)) (node (lf 188431) (lf 120410953375891) (lf 3359023) (lf 188431)) (node (lf 35737416622097) (lf 12765696388745191309338) (lf 3482023) (lf 35737416622097))) (node (node (lf 3154239499) (lf 103366643826842) (lf 16175194287) (lf 131956831289446)) (node (lf 119307280490633) (lf 14698520779) (lf 68727329366077) (lf 119307280490633)) (node (lf 56628540137479) (lf 16443449557) (lf 3522875) (lf 56628540137479)) (node (lf 32439284424723) (lf 68725718605853) (lf 3391869) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 1396146124410372118) (lf 1892455) (lf 102264782405656)) (node (lf 5570256915) (lf 138551351550108) (lf 13651140116928103333938) (lf 5570256915)) (node (lf 120407060603019) (lf 5436432455) (lf 8658067521) (lf 120407060603019)) (node (lf 1044936280432230536) (lf 999917878962176198) (lf 3539279) (lf 1044936280432230536))) (node (node (lf 110511187435657) (lf 12953526455) (lf 16175145191) (lf 136351656640566)) (node (lf 116558702747794) (lf 1745097) (lf 136905641320661) (lf 116558702747794)) (node (lf 103914386137229) (lf 131955422724240) (lf 3326235) (lf 103914386137229)) (node (lf 1360113478899417126) (lf 119311441666201) (lf 3318163) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 32439015923739) (lf 129757540335786) (lf 1753174)) (node (lf 118209782145171) (lf 14564270279) (lf 136905574121688) (lf 118209782145171)) (node (lf 237585) (lf 981902380739747986) (lf 3506479) (lf 237585)) (node (lf 12953460911) (lf 121510733439131) (lf 3277173) (lf 12953460911))) (node (node (lf 122887) (lf 1548349) (lf 13577380161132188991568) (lf 138554572243056)) (node (lf 7969822186296669536392) (lf 1679437) (lf 114852675792889672121417788) (lf 7969822186296669536392)) (node (lf 12282290311) (lf 1761367) (lf 3473729) (lf 12282290311)) (node (lf 102816619585683) (lf 139103053766861) (lf 3408255) (lf 102816619585683)))) (node (node (node (lf 13355786375) (lf 101167352135830) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 10403111059) (lf 4362543153) (lf 133605898215603) (lf 10403111059)) (node (lf 981870491076804746) (lf 183623811121166) (lf 3162371) (lf 981870491076804746)) (node (lf 1342104577746755594) (lf 999917328870719638) (lf 3359063) (lf 1342104577746755594))) (node (node (lf 2885804043) (lf 16711622839) (lf 16175145161) (lf 126456320278586)) (node (lf 3691175955) (lf 6912811079) (lf 138554908754132) (lf 3691175955)) (node (lf 846763051944411276) (lf 63228026216531) (lf 3277089) (lf 846763051944411276)) (node (lf 792729753094504590) (lf 977398781112287384) (lf 3309923) (lf 792729753094504590))) (node (node (lf 112710479093899) (lf 11585104750433446281258) (lf 68727060930605) (lf 131956025983066)) (node (lf 963870385950048390) (lf 15638077641) (lf 8389615731) (lf 963870385950048390)) (node (lf 532497) (lf 7852433491) (lf 3359031) (lf 532497)) (node (lf 132503030849681) (lf 999920078253867210) (lf 3375481) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 1085498367919587504) (lf 96216999387271)) (node (lf 3959660571) (lf 7315628109) (lf 139104127525053) (lf 3959660571)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3195205) (lf 127005875364007)) (node (lf 102266796662930) (lf 139103053652125) (lf 3539327) (lf 102266796662930)))) (node (node (node (lf 11208417415) (lf 35737953558581) (lf 1071984270166769830) (lf 105564793733166)) (node (lf 14161240211) (lf 106115490054320) (lf 133605831098546) (lf 14161240211)) (node (lf 1286173) (lf 7583965257) (lf 3326211) (lf 1286173)) (node (lf 12550758539) (lf 66526426882073) (lf 3539287) (lf 12550758539))) (node (node (lf 5033517067) (lf 136902151184537) (lf 15906660555) (lf 138550948364346)) (node (lf 5838659591) (lf 127008023060679) (lf 13872528070710125199448) (lf 5838659591)) (node (lf 8117414155484147122316) (lf 12470512453668838203410) (lf 3309861) (lf 8117414155484147122316)) (node (lf 1071952929991475342) (lf 51133398278171) (lf 3539303) (lf 1071952929991475342))) (node (node (lf 1171471) (lf 103916399648939) (lf 139104396091597) (lf 1966192)) (node (lf 119307280507029) (lf 1663051) (lf 8255332411) (lf 119307280507029)) (node (lf 1368103) (lf 14832804051) (lf 3506487) (lf 1368103)) (node (lf 132504104607889) (lf 999919527894007962) (lf 3539321) (lf 132504104607889))) (node (node (lf 95667109314694) (lf 68723839311917) (lf 1085497268139327664) (lf 95667109314694)) (node (lf 6107127827) (lf 13758980237) (lf 139104060407996) (lf 6107127827)) (node (lf 1368201) (lf 119311441748119) (lf 3293511) (lf 1368201)) (node (lf 7852236853) (lf 1135028616763637916) (lf 105562780467216) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 23757471843) (lf 138548129792016)) (node (lf 936845489248239752) (lf 139101174472861) (lf 13651140117479000129618) (lf 936845489248239752)) (node (lf 102814874558611) (lf 14832738445) (lf 1949918) (lf 102814874558611)) (node (lf 1515657) (lf 122609976631447) (lf 3440975) (lf 1515657))) (node (node (lf 9731907719) (lf 66524816023605) (lf 66528037642313) (lf 1490998)) (node (lf 117108257235091) (lf 630857) (lf 13724936101522781667380) (lf 117108257235091)) (node (lf 103914386186381) (lf 131955422757064) (lf 3547567) (lf 103914386186381)) (node (lf 1433647) (lf 136903762043093) (lf 3490139) (lf 1433647))) (node (node (lf 11476787339) (lf 33539064422427) (lf 130857723248842) (lf 136352327729216)) (node (lf 100615582834823) (lf 1646665) (lf 136905641238713) (lf 100615582834823)) (node (lf 1812127759) (lf 133605092909203) (lf 3408175) (lf 1812127759)) (node (lf 62126769446959) (lf 12765696388194831515674) (lf 3539313) (lf 62126769446959))) (node (node (lf 122891) (lf 103366643761306) (lf 1958119) (lf 136354877866086)) (node (lf 828746454143238280) (lf 13758980235) (lf 114852675792889672658419804) (lf 828746454143238280)) (node (lf 12282355879) (lf 16443482325) (lf 3277117) (lf 12282355879)) (node (lf 63225878470707) (lf 12839352759550854397980) (lf 3416479) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 101717107957911) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 5570453523) (lf 1581121) (lf 134706483716307) (lf 5570453523)) (node (lf 120409073885339) (lf 5033746447) (lf 8658034801) (lf 120409073885339)) (node (lf 1400875) (lf 999917878962176150) (lf 3211601) (lf 1400875))) (node (node (lf 13490069641) (lf 106115288719513) (lf 16712016103) (lf 105565599039546)) (node (lf 1237015) (lf 1745101) (lf 139104664576213) (lf 1237015)) (node (lf 121506572181645) (lf 1728595) (lf 3473695) (lf 121506572181645)) (node (lf 1360113478899417102) (lf 136903762043033) (lf 3514795) (lf 1360113478899417102))) (node (node (lf 13624500363) (lf 67623924949035) (lf 130857051963562) (lf 131955757547606)) (node (lf 118209782145159) (lf 15638012103) (lf 136905574121656) (lf 118209782145159)) (node (lf 532509) (lf 1089988771796639890) (lf 3522863) (lf 532509)) (node (lf 11879702673) (lf 122610245066955) (lf 3309941) (lf 11879702673))) (node (node (lf 3154239495) (lf 35738222026805) (lf 13577380161132188991536) (lf 138554706460786)) (node (lf 972878684850667656) (lf 5436448843) (lf 139104664527069) (lf 972878684850667656)) (node (lf 15503646887) (lf 47834326425623) (lf 3522881) (lf 15503646887)) (node (lf 133603213631667) (lf 121510733389981) (lf 3441023) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 101167352037526) (lf 1071984270166999238) (lf 131951596797976)) (node (lf 12013723795) (lf 8657575993) (lf 134156727894226) (lf 12013723795)) (node (lf 981886983818403986) (lf 183623408467982) (lf 3187075) (lf 981886983818403986)) (node (lf 102816082649227) (lf 1777753) (lf 3424599) (lf 102816082649227))) (node (node (lf 5033287691) (lf 136901614297241) (lf 16712016073) (lf 131953878499386)) (node (lf 5838659603) (lf 6912925767) (lf 138555110105300) (lf 5838659603)) (node (lf 990878240020267148) (lf 50033618214931) (lf 3178789) (lf 990878240020267148)) (node (lf 1071953480082866342) (lf 1117012018828214424) (lf 3424615) (lf 1071953480082866342))) (node (node (lf 112710479126669) (lf 11585104750433446281242) (lf 16980517101) (lf 136354072559706)) (node (lf 1253401) (lf 15638143177) (lf 8389615707) (lf 1253401)) (node (lf 4362280977) (lf 6241853525) (lf 3408183) (lf 4362280977)) (node (lf 12953460881) (lf 999920078253867162) (lf 3424633) (lf 12953460881))) (node (node (lf 79174434898054) (lf 68723570860085) (lf 8892402629997261095088) (lf 79174434898054)) (node (lf 6107144219) (lf 14027432139) (lf 139104597410012) (lf 6107144219)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3227973) (lf 127005875298439)) (node (lf 133053122240658) (lf 1135028616763703500) (lf 95667175669776) (lf 133053122240658)))) (node (node (node (lf 13355901063) (lf 66524279136309) (lf 1071983720075411622) (lf 1425454)) (node (lf 14161436819) (lf 12953551032) (lf 2007157) (lf 14161436819)) (node (lf 4093878299) (lf 7583965201) (lf 3350935) (lf 4093878299)) (node (lf 102266259726474) (lf 66526426865689) (lf 3211609) (lf 102266259726474))) (node (node (lf 10403029131) (lf 16711622809) (lf 15906660523) (lf 119859653066816)) (node (lf 5838921751) (lf 118210990497927) (lf 13872528070710125199416) (lf 5838921751)) (node (lf 990895282651824268) (lf 133605092925651) (lf 3326245) (lf 990895282651824268)) (node (lf 1450033) (lf 50033349713947) (lf 3285391) (lf 1450033))) (node (node (lf 3154255887) (lf 103916399648923) (lf 138554573168844) (lf 1982578)) (node (lf 101715094462601) (lf 6107537483) (lf 8255135803) (lf 101715094462601)) (node (lf 30239724199943) (lf 16443416787) (lf 3522871) (lf 30239724199943)) (node (lf 1466419) (lf 1810525) (lf 3187075) (lf 1466419))) (node (node (lf 792713258540826760) (lf 95509714816837451367415836) (lf 1990771) (lf 792713258540826760)) (node (lf 3959644171) (lf 14832771277) (lf 1139544861982818492) (lf 3959644171)) (node (lf 1908903) (lf 122610110881991) (lf 3342663) (lf 1908903)) (node (lf 93091568025198314593337364) (lf 14967070935) (lf 119856431841296) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 16309346531) (lf 85772107743256)) (node (lf 3422740499) (lf 105565801365660) (lf 13651140117479000129586) (lf 3422740499)) (node (lf 120407060603027) (lf 15906480269) (lf 8658067577) (lf 120407060603027)) (node (lf 1908921) (lf 118211661586583) (lf 3457359) (lf 1908921))) (node (node (lf 10268778631) (lf 66524816023577) (lf 136905372803303) (lf 126456051843126)) (node (lf 117108525703317) (lf 178126521466952) (lf 13724936103172250435636) (lf 117108525703317)) (node (lf 121506572230797) (lf 114912656949392) (lf 3383707) (lf 121506572230797)) (node (lf 26941189349415) (lf 119311441764505) (lf 3539291) (lf 26941189349415))) (node (node (lf 13624270987) (lf 67624059232299) (lf 130857723248810) (lf 138551351017536)) (node (lf 118207768879239) (lf 5436416071) (lf 136905641107641) (lf 118207768879239)) (node (lf 157231907782670) (lf 133605361344659) (lf 3440943) (lf 157231907782670)) (node (lf 62125695688721) (lf 122610379350227) (lf 3391859) (lf 62125695688721))) (node (node (lf 3154239499) (lf 846779546229620890) (lf 1958063) (lf 138553901154406)) (node (lf 972861642219094152) (lf 14698504331) (lf 114852675792889672658419772) (lf 972861642219094152)) (node (lf 11745419399) (lf 14832803989) (lf 3350935) (lf 11745419399)) (node (lf 63225610002451) (lf 139103053766869) (lf 3359103) (lf 63225610002451)))) (node (node (node (lf 10134560903) (lf 100617327796375) (lf 1612345848116297766) (lf 119856968712216)) (node (lf 10403094675) (lf 4362575929) (lf 134706483716275) (lf 10403094675)) (node (lf 120409073868947) (lf 183623811153990) (lf 8658034753) (lf 120409073868947)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3162451) (lf 32438747504683))) (node (node (lf 1138699) (lf 136902151184567) (lf 15638257865) (lf 119859250413626)) (node (lf 3691192343) (lf 14228750536) (lf 139104933028053) (lf 3691192343)) (node (lf 121508719730837) (lf 50033618231379) (lf 3490079) (lf 121508719730837)) (node (lf 1360113478899384334) (lf 136903762026649) (lf 3162467) (lf 1360113478899384334))) (node (node (lf 7453250302387237781643) (lf 67623924949019) (lf 1941613) (lf 1785946)) (node (lf 819738705199775878) (lf 13490512009) (lf 136905573990584) (lf 819738705199775878)) (node (lf 204817) (lf 1089990970819895442) (lf 3309875) (lf 204817)) (node (lf 16174686383) (lf 122610245001371) (lf 3342709) (lf 16174686383))) (node (node (lf 385039) (lf 35738222026797) (lf 13577380161131920359472) (lf 138555109113976)) (node (lf 972878684850651272) (lf 6241755211) (lf 139104664527037) (lf 972878684850651272)) (node (lf 15503515783) (lf 1540279456911474758) (lf 3547567) (lf 15503515783)) (node (lf 133602945163411) (lf 139103053766813) (lf 3473791) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 100617260679318) (lf 1071984270166999206) (lf 136349643374616)) (node (lf 14161207443) (lf 11806492703664571351088) (lf 134156727894194) (lf 14161207443)) (node (lf 981886983818403978) (lf 1712209) (lf 3227907) (lf 981886983818403978)) (node (lf 12550791339) (lf 66526426882133) (lf 3473751) (lf 12550791339))) (node (node (lf 2885902347) (lf 12953526425) (lf 16040960203) (lf 133053390143546)) (node (lf 47832446984211) (lf 6912794631) (lf 2039929) (lf 47832446984211)) (node (lf 990895282651873428) (lf 63227757748243) (lf 3195173) (lf 990895282651873428)) (node (lf 1071953480082866318) (lf 1794139) (lf 3457383) (lf 1071953480082866318))) (node (node (lf 112159850864778) (lf 11585104750433446215706) (lf 16175177933) (lf 138553095848026)) (node (lf 84122774184073) (lf 14564270217) (lf 8389615675) (lf 84122774184073)) (node (lf 1297071878934036496) (lf 7852466261) (lf 3424567) (lf 1297071878934036496)) (node (lf 16174817457) (lf 999920078253801626) (lf 3449251) (lf 16174817457))) (node (node (lf 95667176464522) (lf 68723570860077) (lf 1085498367919390896) (lf 95667176464522)) (node (lf 50031738724379) (lf 14832738507) (lf 139104597409980) (lf 50031738724379)) (node (lf 1450151) (lf 122610110882003) (lf 3293509) (lf 1450151)) (node (lf 133053390676114) (lf 995415378645057692) (lf 100065222246416) (lf 133053390676114)))) (node (node (node (lf 13356032135) (lf 35737953558553) (lf 1908841) (lf 102266795671606)) (node (lf 7748434236364146507923) (lf 12953551024) (lf 68727597867123) (lf 7748434236364146507923)) (node (lf 6241361947) (lf 12396716465226405969936) (lf 3449251) (lf 6241361947)) (node (lf 3288703019) (lf 66526426767385) (lf 3342681) (lf 3288703019))) (node (node (lf 11476770955) (lf 1116998273120780440) (lf 15906463915) (lf 1572928)) (node (lf 47832446984199) (lf 127008023044231) (lf 13872528070710125068344) (lf 47832446984199)) (node (lf 221207) (lf 118211795902611) (lf 3244331) (lf 221207)) (node (lf 35737416622125) (lf 12765696388745191374922) (lf 3375473) (lf 35737416622125))) (node (node (lf 139279) (lf 102816351084699) (lf 1974511) (lf 2031736)) (node (lf 119307280507017) (lf 6107521035) (lf 2072701) (lf 119307280507017)) (node (lf 56628540203047) (lf 14295916693) (lf 3211577) (lf 56628540203047)) (node (lf 32439284441139) (lf 68725718605909) (lf 3219847) (lf 32439284441139))) (node (node (lf 936828446616682632) (lf 106115557187741) (lf 64329148555347) (lf 936828446616682632)) (node (lf 6107127819) (lf 15906513101) (lf 1056891) (lf 6107127819)) (node (lf 1515697) (lf 122610110881943) (lf 3244363) (lf 1515697)) (node (lf 1499191) (lf 14967062742) (lf 1179664) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7260e381c90c35 0x7242fa81c50bf5 0x17d616882ae8393 0x151a2fdc05d0359) (w 0x19c62da861b8bae 0x19ce32c84210cbd 0x15b233ac5e90ad1 0x3c4131456d8a4a)) (q (w 0x17562eb85d48cef 0x105233cc1010c61 0xeac157467b880e 0x19fe2f485428cfb) (w 0x1402340c4210975 0x174a341c5270bce 0x17a42f346858bd2 0x16de29085b68bcf))) (q (q (w 0x5e410946878826 0x179e2f385d28d13 0x19d42a1468b8a02 0x19d634285528a87) (w 0x16fa342c2f50be9 0x1494298468d8bd2 0x1a3e0cb81ba8a63 0x16fa348c15f0355)) (q (w 0x17c428046938cfe 0x15242e1852c8d2b 0x1a5e05682128a5b 0x17fa34cc0c70721) (w 0x7c4004469b82a6 0x1a7e11082048d3b 0xe42350c273052d 0xb0a351c2c905a2)))) (q (q (q (w 0x11c22446a58592 0x9ac33b46a7836e 0x1aa622a84708cef 0xa9c2d485d10ae9) (w 0xeb426843e587ca 0x16a625484988aeb 0x161a355c23101c9 0xc4c2f785878b86)) (q (w 0x92c10546ad8a02 0x1ac60eb82a08d5f 0x155a2c4c5ad0b11 0x42c004451f8a3e) (w 0x18ea35ac1070d67 0x1582317c62f09aa 0xa0c33045618bca 0x142c33046b78c62))) (q (q (w 0x41408480088d73 0xa9c28e85788d77 0x17b428045798a7a 0x19f61d3867c8bdb) (w 0x152235ec3410715 0x15ac0d786bf8a42 0x45c00381148ad7 0x45e33a8208822b)) (q (w 0x1652360c5230ab5 0x17a42c945958bae 0x1712361c5d30b27 0x82a2e2c46f0a4a) (w 0x6ba360c52f0d82 0x170c2f746c58a8e 0x6bc2a4c5010a92 0x1b26292854c8d8f))))) (q (q (q (q (w 0xaba365c173042d 0x17942f146cd87d6 0x148e291852e8d9f 0x189431f82210cbd) (w 0x1b4626984e88a5f 0x14760ac851d0a79 0x133a29ec0430375 0x5f426846d38952)) (q (w 0x1b5e0cb81b48dab 0x155236cc1970891 0x101c22345558ac2 0x17a62f485828ac3) (w 0x19122d0c5e50b41 0x191236dc50b0a0e 0x197a36ec50d0a22 0x143432f46df8a0e))) (q (q (w 0x1b8e22d84768dc3 0x1b9631f850f0cbd 0x6bc2abc61b0aad 0x1b9e0c184d08c37) (w 0xd9e1b3812f0155 0x1042374c5d70b09 0x14f413246eb8842 0x4d229ec503032a)) (q (w 0x6540db46ed87da 0x1a963528478832b 0xcfe1d3833f0719 0x17c2377c17d08f1) (w 0x1b8432d45f18b5a 0x3040f582128dc3 0xb4416a84788de3 0x148629085c08de7)))) (q (q (q (w 0x1722349c69308d9 0x11403e45c98bae 0x113c23946f5807e 0x6340ee82608def) (w 0x1bee0c382d88df3 0x6c237ec5d30981 0x177428945578aae 0x56400085350dff)) (q (w 0x171e2f285c68e03 0x144e28a85130001 0x14562938553040d 0x1302293c49f0911) (w 0x185a2a9c2090cea 0x158a30bc21f0442 0x57c20945258a4a 0x124025844c8ac7))) (q (q (w 0x114023844c8ceb 0x1c1622a84468e07 0x13d22c1c68d0b05 0x115427a468d893a) (w 0x1b361f386cc8e0f 0x12c2349c6930359 0x113c346470986c6 0xf2e1e582648d1b)) (q (w 0x13d2385c10f07a9 0x79412a470d8962 0x1c461ae834c8e1f 0x94a389c2d70315) (w 0x10a423847158a4a 0x1c660af82048e2f 0x163e2b885dd0b1d 0x13e238dc41f0819)))))) (q (q (q (q (q (w 0xb340c5471d8502 0x88c322418b859e 0x1c861a083da8e3f 0x12f2391c5d70b69) (w 0xd841574117822e 0x11c40c184768e4b 0x1ca622784488e4f 0x1cae2658187099d)) (q (w 0x85a2a6c5c50a99 0x1bfc2b845c58d12 0x1c022b8c2a70002 0x57437fc1df03c6) (w 0xa7c0bf829c8e5b 0x1cc620084968e5f 0x9a2399c1ed042d 0x15e40ac473583da))) (q (q (w 0x1cde1b184f48af3 0xb02016c02d055d 0xab41fd47398596 0xb8c1eb43f987f2) (w 0x19f434c43fb87d6 0x1cee1b284948d33 0x132e21a83a90995 0xf522b0c4650ac1)) (q (w 0x126a39ec3db05ee 0x179c25f473f83da 0x1d0e24f87418a02 0x15c23a2c5a10bd5) (w 0x106a3a3c2dd05be 0x12523a4c2d30592 0x1244258474b880e 0x1d3e0eb84728e9b)))) (q (q (q (w 0x1d46281842708f1 0x1d4e19a832f0ae1 0x10723aac1ed092d 0x12623abc41502fa) (w 0x13a3acc49d03ba 0x66c39a475b80a2 0x1d7e21584168ebb 0xa723b0c1d50541)) (q (w 0x17ac2804763850a 0x178e2f185e50bd7 0x179628085f10b31 0xb0c1c745f186e6) (w 0x1d9e11882148ecb 0xa723b4c0c502d6 0x178c272476b84fe 0x1db611b876289cb))) (q (q (w 0x1d7e22e816f0ebd 0x1caa3b7c4010899 0x16b42cc4771872a 0x1dce05e85f08b33) (w 0x17ca3bac19b0d39 0x140412c87778a4a 0x1de611b82a084b3 0x15723bdc2c30715)) (q (w 0x81c2f9855d8ade 0x741c6456f8a02 0x61c150477d8716 0x1e062ae820a8eff) (w 0x14023bdc77d0ef5 0x17042e185ef8bde 0x170e34586808b83 0x852345c4210819))))) (q (q (q (q (w 0x8ac108478382fe 0x105c0bc84d08f0b 0x11942824787885a 0x105c00f82c08f13) (w 0x12a427a401f882a 0x63416d84488f17 0x131e26382128f1b 0xa823c7c2350429)) (q (w 0x100420646e78dce 0x1e4e08083c28f23 0xf4a2bbc577054d 0x1354280479585c6) (w 0x1e5c2f384c08f2f 0x12d424a45e78446 0x1e6622f85048f2f 0x16922c7c58f054d))) (q (q (w 0x4441ed45a58b5a 0x1dde3bb85008b5b 0x1c9a3cdc0bd040d 0xf9c27a479d88be) (w 0x111402682e88f3f 0x1ddc12a47a1888e 0x16d637485b48eef 0x1ba615880ad071d)) (q (w 0x1d1628087450781 0x223d1c27f04c5 0x109c23847a5812a 0x1b0e361836e8f4f) (w 0x1c82055c0910155 0x1434340472187fa 0xcfe061833e8d03 0x228cc5190001)))) (q (q (q (w 0x145c000451b8a36 0x145e29a81588003 0x56229ac53702b1 0x14ec0ac45378a72) (w 0x7f62a881fc82b3 0x1402153c573054d 0x175c0fe45018be6 0x14e62ee85ae83fb)) (q (w 0xa9a29ac5df0a69 0x174400042a78bbe 0x14ee2de85b08003 0x15ea29bc5bd0a6d) (w 0x16ac2c045518b56 0x14662d585188ae7 0x14aa2bbc5ab0aed 0x159c28d452b8ace))) (q (q (w 0x159e1ae874c8a37 0x15da2bdc50b0d41 0x1a022c0c399072e 0xc0c23b45ab8d86) (w 0x16c604b85c48b5f 0x16f613180490225 0xf022e2c6830ad1 0x153a2e8c4e90cee)) (q (w 0xd6c39d454f8a32 0x125c1ae849a8baf 0x177e13d851c8bbb 0xd2a2f9c5a10bd5) (w 0x2741a54677812e 0x1b0e19684988d43 0x13ea398c1dd0e61 0xafc1c9473b8502))))))) (q (q (q (q (q (q (w 0x11ac2c1830e8e9b 0x1eae00b80088f53 0x1e8234bc1dd0d2d 0x11442bc47ad88aa) (w 0xad4356457988a6 0x3d41f183c08d5b 0xf8e04e85b081eb 0xe4a2d8c1bd053d)) (q (w 0x163c19c47af8032 0x111417a87268673 0xfcc157458f8f42 0x1ec627d872787e2) (w 0x1a523d9c18901d9 0xd8439b47b589b2 0xe2c04b834e8e6f 0x76c14f47b78722))) (q (q (w 0x8dc15147b9850a 0xb3416484708547 0x11dc169847288e3 0x19ee232867a8f77) (w 0x11123dec4070f2d 0x1f0623287bf880e 0x129626081f90949 0x1306256833d0929)) (q (w 0x852252c4a50975 0xbbc18747c382da 0xb8c22242ef85e2 0xd0c35942f188ae) (w 0x1ace1fe83d307ae 0xb823e2c0c70725 0xd6189830f006a 0x1aa23e3c2fb00fd)))) (q (q (q (w 0xb9c1ec46a988be 0x8c410947c98222 0x2ae05580ea8f97 0x1f3620e82cd082d) (w 0x98a3e7c28104c9 0xbdc3d047d1821a 0x9a23dfc4070f7e 0x11c41c547d383ea)) (q (w 0xb4416a86a888e3 0x117c22a84710fab 0x1f5e173872088e3 0x1f6615d842f0cf5) (w 0x9923edc48d09ed 0x223eec19b0212 0x1e823efc0c70186 0x26c1a647db8fb6))) (q (q (w 0x2ec3a347e187ae 0x1f9615a836e8fc7 0x13a425184a10af1 0x117422244a189d6) (w 0xc64228846a8af3 0xaac15d87b68fcf 0x1fae26d86828fd3 0xaba3f6c1ed0421)) (q (w 0x85a3f7c3ed07d2 0xe9415747f183ee 0xb2c00f43a58752 0xebc157401f882a) (w 0xbf42fa43af8762 0x1f841e945f586c2 0x1fce22c82ae8fc3 0xf523fac23b09a1))))) (q (q (q (q (w 0xff428247f7820e 0x99404c81f48ff3 0x119420447fb84c2 0x17b42e484848ffb) (w 0x1d4618b8750890b 0x10b43ffc23309a1 0x11cc0bf84d09003 0x200e22a845f0862)) (q (w 0x112a402c02901d9 0xdf420a480785b6 0x179419987e486fb 0x131c24b441589b2) (w 0x179617e82ae898f 0x98a404c3dd09d5 0x12a4395480b83da 0x12543508496901b))) (q (q (w 0x203e200844a8d43 0xaba408c457055d 0x1fbc1eb44af895e 0x1b4624f86d09027) (w 0x81a40ac2ab07ed 0x8bc14e48178902 0x206e17b87249033 0x20761a280cb0719)) (q (w 0x11543ea8737055d 0x1f56215874e8e6f 0x173240fc1f104d1 0xd1c3fb45778aee) (w 0x1fde1ac834e8b9b 0x2086156845b0e19 0x208e216823d09a1 0x95a412c1dd0421)))) (q (q (q (w 0x6f414d48278a4a 0x20ae1b184b29053 0x3dc1e0482d899a 0x20c629784bc905f) (w 0x18aa419c18d0359 0x65c134462b844e 0x20de203844c906b 0x6da2bdc5c50af5)) (q (w 0x146a2e2c0710332 0x145a41cc0f901fa 0x13743c9483b837e 0x3ec07f85188f27) (w 0x1b8e19086e281ff 0x99241ec1bf02b1 0xd6424a483f821a 0x1cc0dc484186c6))) (q (q (w 0xf5c04d83d29087 0x211e0b48416908b 0xba233bc3590ced 0x2126226844705f2) (w 0x1de22bbc5770949 0x23c09e484b83aa 0x624042408f8272 0x213e0b481b4909b)) (q (w 0x2146132809904c1 0x18c4429c1ed0cb9 0x184242ac4d709a6 0x215e10f852f075a) (w 0xc9a2a6c54d035d 0xd841ea485985ea 0x1fdc1c8485b855e 0xf5c1ad85e490bb)))))) (q (q (q (q (q (w 0x7cc24d45e587b6 0xe3416582c290bf 0xd0424d48618726 0x21961a0885e90c7) (w 0x85242dc73d10b5 0x215c312486782e6 0x21a615d875690af 0x1132435c2bf0839)) (q (w 0x7dc109486d833a 0x1c02437c7f102f2 0x71c2fc416182c2 0x21c60f284888bf3) (w 0x1222394c2db0e51 0x1b240d548738b8e 0x21de0f2820490eb 0x12ca436c45f10d9))) (q (q (w 0xc0c22544f189e2 0x107243cc2e307ae 0xf5a43dc0170032 0x16b62d6834d06b6) (w 0x2092380c1910e01 0x6ac129882582b6 0xd3243ec6c90a4a 0x57c32c487f86b6)) (q (w 0x204637988109103 0xbdc225825b03e5 0x220e22c84f509ee 0x13dc1e4825b0895) (w 0x13cc1e543c989ea 0x113428183d68797 0x10dc1e68504910b 0x13e412e8884886f)))) (q (q (q (w 0xf1c27c43cb8796 0xf2c21c825b0a0a 0x1a840f983c9086e 0x125404e8883074a) (w 0x1cac42084a9092e 0xbe422643c78952 0xddc35042f9888e 0x125422182e30a0a)) (q (w 0x71434943c99082 0x1bc31f83cb8a22 0x1114227861d0cb6 0x135407a4437883e) (w 0x1684330864f0c32 0x18fc0e281ad0a8a 0x3d402a813281eb 0x10e61d687210152))) (q (q (w 0x212221c2b50625 0x10e435083d7060a 0x1bc24b809d065a 0xb5415781890306) (w 0x11ba21cc4951082 0x17fc2848545863a 0x6b433f85bf0cc2 0x1bc20f84390392)) (q (w 0x1c8432641c98c3a 0x82c26a80bd0ca6 0x151c35f851f0bde 0x19ac0af850b0362) (w 0x72431486430cc6 0x125c0ee861d00de 0xa6c1e484370a06 0x6340cb825f04b6))))) (q (q (q (q (w 0x210415784c9078e 0x27416a81f30306 0xa2a0e4c497092a 0xc1c1e4c1350542) (w 0x220431244378606 0xbdc17d83c88873 0xeb405484370896 0xf1c43c82650d42)) (q (w 0x2740f981830992 0xabc17c8503092e 0xf2624a884105aa 0x21221bc0bd06e1) (w 0x10c03b811300aa 0x193634d863e8227 0x125404e81130106 0x2143264113892e))) (q (q (w 0xb8c22583070d27 0x97414d81890226 0x125c04e81f30792 0xbe423384c90306) (w 0x210416a82af0392 0x8f41d94113892a 0x8212ec2a90393 0x161c18a805b01a2)) (q (w 0xe5415a836f0b2e 0x240bc86590c96 0x27419682db05ce 0xf2638c861c81a3) (w 0xdbc2cd855d0c4a 0x19643258395056a 0xb5c068857908ce 0x9740e482cb0762)))) (q (q (q (w 0xcb40ee83c70682 0x44c26682191082 0x17b2068c497092a 0x1984327850909aa) (w 0x7261e4851f0cb6 0x119c12ec6250cb2 0x34435083770a0a 0xf1c08984cd0432)) (q (w 0x210424b849503ba 0xddc216801e81a3 0x44e24a878908ca 0xf3422282ff0649) (w 0x125428183770d42 0x7ca1d8c2d11082 0xbfc2f2844b04be 0xb4404e832505c6))) (q (q (w 0x3441d88497092a 0x86412e43cd8226 0x87c0e4425d83ba 0x18a433186150c86) (w 0x8414d805b01ea 0x974266817d0306 0x97c054813b004a 0x7741e3877504b6)) (q (w 0x119c24b809d065a 0xde41bd83ad0a0a 0xc0417e832b092a 0xbfc17a844b031a) (w 0x21041e686a1064a 0x44c06882d10762 0x141423381f30c3a 0x27408980d10762)))))))) (q (q (q (q (q (q (q (w 0x1332012c497092a 0xabc21a86f302fe 0x117c1bb86a105e2 0x125442080250f32) (w 0x117422340258e56 0x1c5428040d185f2 0x6ea07ac4d704e6 0x1eaa089c4670332)) (q (w 0x4ee0db81b50086 0x12d20e4c26510a2 0x6d210fc4970bba 0x2741ed425d88c6) (w 0xf363e682c08763 0x6d230ac407082d 0x11ca350c17f02f2 0xd14430471588aa))) (q (q (w 0x21e623388488f57 0x106a440c187082d 0x12a427b488388ca 0x21e60cb8878910b) (w 0x1132347c4670d1d 0x12743614887832e 0x1c4e16a87128d87 0x210a444c2390541)) (q (w 0x6c0dc484382ce 0x8443d28503002a 0x1b341fb488b842a 0x22361b2872705fa) (w 0xf5a447c17d0999 0xcaa448c2e70216 0xc9a194c3290552 0x1084236432b855a)))) (q (q (q (w 0x102244ac1c51127 0xac0734897891e 0x20fe141883e9133 0x1c5a44dc2810535) (w 0x223427d471788c2 0x117c23b488d89ee 0x227e22f87ba913b 0xaba417c4dd105d)) (q (w 0x1416148a18646 0x19ea451c34f0f6e 0x105a452c2d50596 0xb9c00448a7885a) (w 0x22ae36f86609153 0x134235cc6b90c7d 0xe6c30848ad845e 0x8ac15048af8cbe))) (q (q (w 0x22be457864a9163 0x22ce1c582cd0ef5 0x6d245ac4670a09 0x2540fb48b7808a) (w 0x3b245cc2150422 0x1a9a45dc027018e 0x22dc0dc46a78332 0x13341b18810916f)) (q (w 0x5f40dc436389a2 0xdec33b48118306 0x13c61b284f08cef 0xbc235ec3fd0d79) (w 0x119c36c42f188be 0x1e9e23087a68db3 0x1e7a3eac4610fa9 0x141c368479f895a))))) (q (q (q (q (w 0x213e234884e8da3 0x215a38ac45f0e29 0x143444a4857851a 0x1a9e23386a6912b) (w 0x1d0a2e1c50d0b85 0xc03c47438a0e 0x14243f3407780ee 0x1d0e269874280f3)) (q (w 0x3d23dfc4650f7d 0x141c2f340f58a16 0x1ebe00a87ae8bcf 0x199a174c2f505d1) (w 0xb0c1c847e7856a 0x14d42af8228917b 0x199c210866e8453 0x1114026819c8a6b))) (q (q (w 0xc742ff455f888e 0xf361e6841c917f 0x84a460c09304c5 0x14dc2b248c38192) (w 0x231621084bc8acb 0xec608783b104c5 0xf5a3bec3410ef9 0x1cc0dd48c7821a)) (q (w 0x11243fe844a8377 0x23260f682608ffb 0x7b43f6801b0425 0xe4c16587248037) (w 0x119c22642cb871a 0x1a3c23387029197 0x233e0658212919b 0xa82468c16d0799)))) (q (q (q (w 0x178c36848d382ee 0x13a22f1c50709a6 0x16942f083c10d86 0x1b0e26a86950d06) (w 0x4ea456c82d1159 0x20ac268413b821e 0x2c42a9482b899a 0x81a1cdc2230736)) (q (w 0x162418a455383ca 0xa5a3dac7b511ab 0x59410a456b8ad6 0x150c14b48d78462) (w 0x10c438a4543835a 0x223423b48d983ae 0x19c633881ae91b7 0x1332382c45f0e09))) (q (q (w 0xa0413048dd8952 0x238614084f691bf 0x184e0af80af0c25 0x14020a7c14f0bfd) (w 0xb2c1ea487590ea 0x238e1fe83410e7a 0xb4616482d10d79 0x1af615a806f0629)) (q (w 0x193a472c0bd0411 0x1cc2473c4d505ce 0x12f434f840f093a 0x1cc62ea851f0e46) (w 0x1dba474c14d0c31 0xad435e841305b6 0x6bc14982088827 0x1af42c586c90aba)))))) (q (q (q (q (q (w 0x1dbe0af80bd00de 0x1172475c1e30415 0x7e40ac4307860e 0x23be117821091db) (w 0x192a478c1510c21 0x21c2479c3fd017a 0x142c2bd48718666 0x144428786688af7)) (q (w 0x2040c0807e91eb 0x23e60e8829e91ef 0x177a47dc1ed0931 0x65c41f45df84f2) (w 0x23fe173844c91fb 0x11b2480c47d1171 0xaba271c4bd09c6 0x21ec16049038f9a))) (q (q (w 0x652160c7cd083a 0x3f4289419580e2 0x209e413850090f7 0x12f4273841f0ded) (w 0x126c2ee834a8def 0x24160ad81b48697 0x144a483c1cb0ef1 0x10ac38a49098172)) (q (w 0x243622c83ae9217 0x15ba366c7bb0d99 0x1e2a121c2430492 0xd4c253490d921a) (w 0x10c41d784d0894f 0x4da487c23d08b6 0x136c38749118146 0x244e25484f88e1f)))) (q (q (q (w 0x231248ac1870e29 0x1eec46d49178a1a 0x15ec10081aa91b7 0x142c26b85010d92) (w 0xc0c157491981ea 0x21ea379c4770de6 0x57428b887b81f2 0x242605989089237)) (q (w 0x24760c781910e59 0x122a48fc407078d 0x173c2018487094e 0x100e28b851d0a72) (w 0x18e03480630a31 0x7ca034c18f0355 0x115444e448b813a 0x101c2568902894f))) (q (q (w 0xd84379451d88ca 0x173e30d88768a73 0x228230dc52d0359 0x73c48a46f38642) (w 0x222e45b888a913b 0x1c9a450c18311b9 0x1b4c46e891305aa 0x1c5e19187169207)) (q (w 0x11e228ec4590a39 0x1ec2214c4290646 0xacc20647178e2e 0x24560b288b88f63) (w 0x7a21b1c36308e5 0x14a408141e98a9e 0x66c00445298002 0x14b629681b08a9f))))) (q (q (q (q (w 0xcec081852b0b21 0x6e430e41038116 0x6f402d815b0352 0x9f62b2827c8353) (w 0xd8a295c2b50ac5 0xa2c13243638862 0x65c0dd4563832e 0xd8e0eb83628377)) (q (w 0x3ac3de83690929 0xdcc1ba8395065a 0x1074158801d0026 0x4e1b58407079a) (w 0x7a1e6c407114d 0xf3401286d50986 0x66c134401f880e 0x1b56216841a8acb))) (q (q (w 0x18223dec5090cb5 0x1832304c6170c56 0x6e2306c6170e3e 0x3aa30bc1cd02ca) (w 0x11ba075c029047a 0x57c36345c18b82 0x1b1e22a865a8c57 0x140c21881d908e5)) (q (w 0x229e1ca88228e3f 0xf62490c90f0e3d 0x13ec2b3843f887e 0xa0c08684f904c6) (w 0x11e22b3c83f07de 0x1c4421f49238866 0x43427c891309f6 0x10fe41f83ef0506)))) (q (q (q (w 0x1c4628182e70891 0x140c3e1840911fd 0x3240f687ca907f 0x7643778214924b) (w 0x1042377c5030462 0x64437f44118ce2 0x249e0ee87768ce3 0xaba32bc4d70cad)) (q (w 0x100c32e49298f3e 0x196412a891f04da 0x63c312815f123a 0x1e3a48ec4b70cc2) (w 0x193c26e891d0192 0x13423c7c15b07fa 0x6340d8491d884e 0x1c5e22a87169257))) (q (q (w 0x24461f78911087d 0x24b6014817700f9 0x24b2497c02900f9 0x7b43f68269008a) (w 0x1f7434e492d80a2 0x20b43ff47dd84c6 0x8d401486f50306 0x20b621884d08fff)) (q (w 0x4d2498c0a7055d 0x12ba1f4c3e9014e 0xebc26884cf086a 0x5f445c44af846a) (w 0x2372499c4d10da6 0x84c10a81f702fa 0x24029813501b6 0xfcc11a89330ed2))))))) (q (q (q (q (q (q (w 0x8540bd80e4926b 0x8d449a80a30182 0x12be25787690d6a 0xae232bc4dd0cad) (w 0x1d4418842b9858e 0x81437c81b0858f 0x1d4621584788df3 0x20123e1c2310f85)) (q (w 0x15240d848058462 0x1b8e28186e2926b 0x229c21b4937855e 0x57401b85290116) (w 0x18ac0d781ad0cb2 0x140436485990482 0x2f434a8523028e 0x196401c82c6806f))) (q (q (w 0x2240ae815f0a52 0x7142b788e50cb6 0x51c01b81bd0526 0x140429185890aba) (w 0xffc1db806f0d2a 0x53432f82410c3a 0x196a01bc64b017a 0x1ae4045c5111242)) (q (w 0x1a6c32f8625006e 0x1bb406d883e806f 0x1ffc25984cf075e 0x24028892d07d2) (w 0xffc21f810d0ed2 0x186401b82350de2 0xde32f814d0d36 0xc4432d83170ea1)))) (q (q (q (w 0xa5c01c81bd038a 0x57c13585290cb2 0x2394131808902ba 0x15b42ae81dd028e) (w 0x14042b785230b12 0xedc086806f0d2a 0x189429780bd07fe 0x12dc120861d0a06)) (q (w 0x186432580370a1e 0x13dc3304089829a 0x12f4271844f093a 0x12dc32c86731126) (w 0x41400442c784d6 0xa4441982648967 0xf743e444e384d6 0xfa432e834d0bc6))) (q (q (w 0x1bc40048051125a 0x1b2427182310ed2 0x43403786610a02 0x186404483ff0ace) (w 0x12dc287814d0d36 0x240a01bc61d006e 0x10fc2b34089847a 0xfa642a81eb0cc2)) (q (w 0x197221fc5570415 0xf3628184d3079a 0x4341e689110cc1 0x101c4408012879b) (w 0x134c2ad865d0b32 0x159c2978661040e 0x56c0af8659079a 0x9940ee818d087e))))) (q (q (q (q (w 0x192c30e850304c6 0x1a1a009c625021a 0x82c22685590802 0xf3628181dd04b6) (w 0x51c1a880390205 0x1654291837506e6 0x6340d885470a96 0x1dbc16d83cd04d2)) (q (w 0x1bc120815f056a 0x8f400f4103817a 0x1d7c34e401f8a06 0x20dc2b082f911ce) (w 0x101c00f821f04b6 0x134c32e81030cb2 0x2f400986b70506 0x90432585030c4a))) (q (q (w 0x1bc1ff810d076e 0x187401b814d0c32 0x3043ae80088027 0x134c3e5865d018a) (w 0x4c1f482630d6e 0x53430c83ff021a 0x562009c241006e 0x78c0ef814700c6)) (q (w 0x209c3bb8523031e 0x7e139850b0d2a 0x246a01bc05100fd 0x40e0d7821b031e) (w 0x15ba1e6c57b1232 0xa4c0df88e50e5a 0x1b242ae80fd079a 0x1ae43308501003e)))) (q (q (q (w 0x63c0d643cd817a 0x86c36485c90806 0x15bc28085ed0c56 0x196c0f28511038a) (w 0x12dc489890f0cba 0x1bfa1f4c4fb09be 0x90c0ae8297037e 0x15740a388e501fa)) (q (w 0x14042b785230ada 0x2f4372852f0d2a 0x40c0d642438c4a 0x15b43648147052e) (w 0x71434a85010a46 0x9ac490865b0a22 0xf341f7824307d2 0x2f40a6869b0c32))) (q (q (w 0x2022081c06f0c4a 0x1443888139089e 0x85406287a50d6a 0x6bc0c6815b0422) (w 0x51a121c6c910fa 0x1a5429187770d2e 0xfa62818412879b 0x15ec10c82890485)) (q (w 0x1404318866104e6 0x90e35c86830bc2 0x104e12988250361 0x4e409b80551261) (w 0xfa432c84290fde 0x3c4209818d034e 0x16240378503079a 0x140429286c90d2a)))))) (q (q (q (q (q (w 0x8c40de85ef0b6e 0x196c31886b90512 0x19841398243038a 0x18c41ff810300de) (w 0x1a6c30e864b0026 0x2012121c14d0c32 0x1d040a38395015a 0x13e40d6849d048a)) (q (w 0x1874135828f0522 0x1b2434a85230d36 0x20dc0fb42458a02 0x1e940b082e70cb2) (w 0x85407c80c50182 0x63c0ad83cd0422 0x864112818d0322 0x140c14b81ad035e))) (q (q (w 0x1404364856d0c62 0x242c1f4865882c3 0x8c4209818d034e 0x5840de81c50cb6) (w 0x1b2429285b7048a 0x1a5428085ef0b12 0x12bc1f786e50cbe 0xffc081806f0486)) (q (w 0x187432580130c62 0x51a081c14d0c32 0x92412382910c36 0x15a4126851482c3) (w 0x69e27f82970a86 0x864297890d0da5 0x11543dd892883ef 0x71432d82258dc6)))) (q (q (q (w 0x5840fb81a7037a 0x53434d861907de 0x19742818625017a 0x1bc26b866109b6) (w 0x17fa0b0c4dd0c9e 0x7140e1865b044a 0x23420d3c503037a 0x1a2a0fbc503080e)) (q (w 0x1c8c2af82258802 0x6b41e58547089e 0x124c1ec42438a06 0x8443d282e7089a) (w 0x1042122c503042a 0x90c0c6824502b6 0x90e32c865f0ce6 0x7643dd879f126d))) (q (q (w 0xad4121865b08aa 0x1da435a81f70cb2 0x186425783ef0462 0x5840d3814d0d36) (w 0x193c32e866100de 0x40c26e84db09ae 0x140c32580130c62 0xae418a40138c3a)) (q (w 0x51c48482df0622 0x145c078857d0207 0x9e413d84e30bbe 0x114c0ac416180de) (w 0x127432d80ff09ce 0x15d42678427028e 0x14bc42b821b0406 0x5740b082970432))))) (q (q (q (q (w 0x15b436485e1035e 0x140434185230b12 0xff4327836b0d2a 0x1bc31586590cc2) (w 0x187400986250d72 0x9a409180ea82c3 0x1be405681dd031a 0x57c10482050362)) (q (w 0x1b241d688230cb2 0x3ae30e85010aba 0x1a4c0d3c3210cf9 0x494091802901ce) (w 0x774056818d04d2 0x1a7c10481b10df2 0x90e0a6861900de 0x20ec2a880ff0205))) (q (q (w 0x1bda07fc06f107a 0x5740af80ff0946 0x1864075865f0486 0x17840a682910526) (w 0x1624364855d0ba6 0x1a5428086830a46 0x7140e1865b0bfe 0x1ae43308161037a)) (q (w 0xff4327836b0a06 0x189430e801300de 0x3fe3a4888c81d7 0x124c32f83ad071d) (w 0x9f40fd81f5097a 0x107414b841f0342 0x31c15f82030836 0x98407886bb028e)))) (q (q (q (w 0x6340ad826510a2 0x1b242e981ad035e 0x1a0c32c85230ada 0x140c31586950a02) (w 0x1adc312863100de 0x22c37241038c32 0x137c0a6869b0206 0x1adc38b86588117)) (q (w 0x534121861902be 0x14bc28086c90aba 0x17fc49086e50cbe 0x6f40e281c30cb6) (w 0x189407584df0116 0x22e318861d0026 0x8d42ba84310cb5 0x1d9a075c6e50a22))) (q (q (w 0x152403781af02b6 0x3ac064861d0207 0x1bba0b0c0130116 0x69e0648805034e) (w 0x71432d81c30bfe 0x22c009861d02c2 0x17542df82c68117 0x6bc2b585470cfe)) (q (w 0x105a0b0c40b02be 0x7ee281818702f2 0x21aa101c6bb0fb9 0x140c203824382de) (w 0x11540ec88da848b 0x91432c81610cb6 0x22432f852f0406 0x53434d86190d6e))))))))) (q (q (q (q (q (q (q (q (w 0x18c430e806f0a06 0x197426a866109fe 0xff4327808b09b2 0x3ba044c6250026) (w 0xa40c381f106ce 0xcf425684990e0e 0x1eec33e82af111a 0x115438a86e3094e)) (q (w 0x7140e1865b0bfe 0x2220b0c503037a 0x198432e8161124a 0x18c404584d509b2) (w 0x4c1fe864f0c3a 0x22e1d688228113 0x1dda0b0c52f0af5 0x22c0b0420383ca))) (q (q (w 0x1374312862b0cb2 0x22403786610d72 0x187400983fd0c9e 0x15ec10c83cc8117) (w 0x1bc33084dd04e6 0x18741fe864f0202 0x22435c80130116 0x1ddc05c86708117)) (q (w 0x9cc00f8161904e 0x69c312401f837e 0x196c2ff801f034f 0x198404581c50386) (w 0x40426e861d0d72 0x4c1fe864f0112 0x9bc1368700803f 0xa5c0d680b30172)))) (q (q (q (w 0x148c2b686c9028e 0x189429786950a02 0x17243c781ae8117 0x17b412c86c90a4a) (w 0x247c32e81e50a02 0x1bc31586590116 0xff4327810109ba 0x173a05cc62509be)) (q (w 0x3fc3d34245852a 0x9140ad815f0cb2 0x196c48788850cba 0x140c05c86e50a22) (w 0x197205cc62500de 0x22c1018659123e 0x196a045c6250c56 0x1b9428883ad1006))) (q (q (w 0x1bc05c826b0116 0xff4327810109ba 0x137406481028117 0x22c07583fd0c9e) (w 0x7c00980890c3a 0x51c14881608117 0x137403786950a46 0x1b940d381bf0202)) (q (w 0x196c1fe864f1242 0x22c0e185ff038a 0x18740098089003e 0x7e28182c08027) (w 0x22044c5031091 0x852045c0c50182 0x2e611a80ed02f6 0x3ae1d7823d1059))))) (q (q (q (q (w 0x129c22a82d31119 0x225c44740ff8e2a 0x586281855e8207 0x69e24a848b092d) (w 0x18fa0dfc77505f1 0xcc42b840138026 0x60c0bb84168387 0x91628182370542)) (q (w 0x2ae06480ab1185 0x4a123c5f90c69 0x136c10142498d62 0x9ee0a585fe8407) (w 0x1d8c13ec6191096 0x18ba14ac0130523 0x121c32e42b98cae 0x3444768401080e))) (q (q (w 0x63c0ae85190ade 0x3f407c824b031a 0x17240a381ad035e 0x14042f685230d92) (w 0x140c1ff88f30d2a 0x1424037862b0cb2 0x18c426b86250cb6 0x101c12240fd8cc2)) (q (w 0x193c08082030cba 0x18ac32c80fd07fa 0x196c26b850900de 0xa5431286310cc2) (w 0xa8413581bd0492 0x3f6009861d053a 0x91626d84d70cd9 0x91431d84d30c6d)))) (q (q (q (w 0x92613d8618848b 0x3f6009823701f9 0x17f2125c27f053d 0x92213dc60509aa) (w 0x4c42582370ed6 0x234c10a40fd81fa 0x3f411683ff0192 0x135c35642958026)) (q (w 0x198432c88bf0a12 0x7dc318865b0c96 0xa840eb81771172 0x1bc3b4822d050a) (w 0xa5412483fd1096 0x4c07e861d1096 0x4c07e822d053a 0x216415580aa83ef))) (q (q (w 0x113417c84790cfa 0x226c14d825b01a2 0x5dc0be817b0812 0x230c10a87c303da) (w 0x1dac42585030192 0x8b435840ab845a 0x1c44183804e852b 0xa5400481110336)) (q (w 0x2ac1ff88a90502 0xa743b4822d0de2 0x8b4425807703ee 0x182a009c01301fa) (w 0x187a055c60f09ba 0x1e1a07ec62309ba 0x1f520fbc50306fa 0x754444422d88aa)))))) (q (q (q (q (q (w 0x60c3f688ac852b 0x1ac214dc22b02ee 0x1842fe42c18456 0xb1c0e381ae858f) (w 0xeca163c6530bfa 0x23743698841086a 0x117c22a855e85a7 0xc1e00a873285f3)) (q (w 0xfd2188c2f7009d 0x334004432185fa 0x9fc14c43318196 0xdf634186fc86cf) (w 0x6c00443cb8842 0x110439f83e30456 0x23240f682630092 0x5dc10a43cd8502))) (q (q (w 0x562205c89b07d3 0xe0439c41c18382 0x184301401d803a 0x104e1fe877c8703) (w 0x7da20dc465106d 0x25446041f7885a 0x10a623386a0884f 0x222a226c50d1125)) (q (w 0x136443844878a06 0x125e11989328917 0x1282257c22f1159 0x119c0dd44a18a22) (w 0xcae155832a8377 0x138e3d7801910b9 0x102a28ac1d51161 0x160c221440b8456)))) (q (q (q (w 0x1962294c06108de 0x60c25745438f12 0x152618e8442895f 0xe0630186650702) (w 0x19cc45f85290bfd 0x6f4325865b0a86 0x1e2411585150542 0x7ac00445298582)) (q (w 0x1546269866a8a97 0xf4a1f4c0c907d1 0x137432845578682 0x7540a745598c66) (w 0x14a415083e90c22 0x19721f4c22b0c3a 0xfa2294c63109b6 0x72c15043e9916a))) (q (q (w 0x15860f588ce8ab7 0x22da2b3c10b0fad 0x1a24399456b82ca 0x152c131457b83da) (w 0x16de05180e48afb 0x10ec27d45cf8052 0x119c0cc88fe8bbf 0x65c0f582688bf3)) (q (w 0x182e1f783d483d7 0x183e31a84dd0ca5 0x22f22e2c4670b89 0x186e1a782ab06b2) (w 0x21820f5c1eb0011 0x73c2b5461b8c36 0x188e0b281b48ad7 0x99402680070b59))))) (q (q (q (q (w 0x13cc366404d8afa 0x10cc01682d889e7 0x26404d849a805b 0x18be1b0877a8afb) (w 0x70a31bc5d707e9 0x1427141c3866e 0x138e1a2849a866f 0x4442d6463b83de)) (q (w 0xe1c1ed4111800e 0xb3616682c2870f 0x1c3a236c82908d9 0x18822aac5530aaa) (w 0x541c845ad8c1a 0x1424334460d8032 0x4041e046578a0e 0xc8619583208ccb))) (q (q (w 0x18aa195c14f0c21 0x23c431f466980de 0x181e0a886068cd7 0xfd2336c9270d85) (w 0x17fa338c2a90556 0x22220aac61102aa 0x57c49a467f83ae 0x1cc0f780088d0f)) (q (w 0x101c181863683df 0xd9439546378f7e 0x19b234dc3f50d2f 0xf74139869f8202) (w 0x18fc35c82410572 0x16be17e85ae8d5b 0x1992356c6ad0c9d 0xc0c3ce46b78be6)))) (q (q (q (w 0x75c14f46c385fa 0x1b8e3bf84728d9b 0x9ac27581d7089e 0xf742f586cf0d9a) (w 0x117c35682410572 0x1bbc33f86de8ddf 0x2543b246df8d5a 0x213423d46ef800a)) (q (w 0xc1418182fd03b6 0x1b7e36f86608de3 0x1a7c37bc2730c7d 0xf7432b82410572) (w 0x9ac39746f98dbe 0xae432b83dd0cda 0x1b7c37c81010482 0x15cc15980348cdb))) (q (q (w 0x128c3df81590ca2 0xa9418d844f08a6 0x162425084eb09d2 0xf742f586950d9e) (w 0x195c12082b904e6 0x193a01ac6550ca6 0x1bdc27442a58cda 0x17ac367872b093a)) (q (w 0xa9412082b907ba 0x142428586428567 0x1b9a159c6df0566 0xa9415984538472) (w 0x53430342a58cc2 0x1bdc35c869e8567 0x181e1d6866a8ae7 0x24240a3805f02ad))))))) (q (q (q (q (q (q (w 0xb7c29b85170a66 0x4043c9827504ee 0x1a542d085230d3e 0xae432786250bd6) (w 0xfa406a828d0482 0x17e08d83b51156 0x1bc04081d10c39 0x148c0a7814700b6)) (q (w 0x40431280af0d2a 0x74614a832a82af 0x74213bc6f10655 0xfe4338805f075a) (w 0x1ab41ee82a506c2 0x15cc01a863c80bf 0xed400989070d86 0x19c412082b907ba))) (q (q (w 0xa941b0805f07ea 0x8540818212806b 0x14240ab4103845e 0x40c32786110cb6) (w 0x18dc22286ad04ee 0xc0c1828035075a 0x19c41fa85f51036 0xae402f850306fe)) (q (w 0x198415283610482 0x1b7447a8642806b 0x40e15e869880bf 0x126a0abc8e90c7d) (w 0x84e1c6885f012a 0x4c13bc0c911ad 0x140c0e987ba851b 0x28c06180e6854b)))) (q (q (q (w 0x14ce22a889e8a13 0x101c18184c107ed 0xcb435b45378f7e 0xf743df84ed0e96) (w 0x20522b9c4dd006a 0x137433246578552 0x18642f9882e8ccb 0x1dec19685f389ba)) (q (w 0xd429b865707ba 0x11c419686648caf 0xac43c882128cdb 0x18441c6838b0192) (w 0x19cc3328151065a 0x1694391866d0cb6 0x15cc32c86950bda 0xf7432b863f0e4e))) (q (q (w 0x193c26e80350482 0x71414b42138dca 0xa9622a82a48717 0xaf4039815b0041) (w 0x664004840f0fbe 0xac3d084490802 0x125418582248043 0x8422784ed08d6)) (q (w 0xb6c152865b0ce6 0x1c8c3328793065a 0xac28485bf0b4a 0x1a0c34a85ed0026) (w 0x15cc0a886590c22 0x193c32f863f09ba 0xabc32686e507ba 0x55c1f983f10a06))))) (q (q (q (q (w 0xd440680350426 0x1f6c23882ae8043 0x1cba0a8c45508be 0x5243084199850a) (w 0x8413e82138c32 0x9f60eb8532844b 0x8411281990069 0x89613e87268043)) (q (w 0x841b086c307ed 0x9f41f9873684fb 0x1dda13ec021006a 0x9c419685c30eb2) (w 0x196c2f9865901ee 0x17c32f863f0c32 0xe541ee853709ba 0x193c010803504fa))) (q (q (w 0x22941e5865884e3 0x1c9c33e8611044e 0xe5432f863f0cb6 0xfcc13e805f0042) (w 0x193c26e803504e2 0x89e361873680bf 0x12542bb84010f61 0x12741a985d30e46)) (q (w 0xcb42e186830bda 0x17cc32c867305d6 0x11f41ee853707ee 0x13741b0839509be) (w 0x89c32d86e10cbe 0x11b2138c0350042 0x8642df84f7089e 0x170c1e58683093a)))) (q (q (q (w 0x1c9c45286590ce6 0x1b8432d8271050a 0x841ca865f044e 0x193c26e803500be) (w 0x17c1d6821280bf 0x17c1d487270042 0x191a010c0350042 0xd636d866f0a1e)) (q (w 0x18fa02fc4b50ea9 0x1dfc23d42718566 0x18040af85f684fb 0x19043438620854b) (w 0x12425942b380de 0x1892175c8c91016 0x131a185c6590cd2 0x5a436a43538cee))) (q (q (w 0xd4c39f43a988d2 0x8dc1b3435383da 0x1dec248872a88db 0x11ee010863088e3) (w 0x12ce18182f70db1 0x5f4038832108f1 0x9740db81670012 0x81a0b3c467039e)) (q (w 0x1894297868b0dd2 0x17b4391851f0cb2 0xd632d865f006a 0xd4103c4d50cc1) (w 0x72c13f81c8806b 0x7740f88167006a 0xd8447d84990802 0xfd41ad83650bae)))))) (q (q (q (q (q (w 0x65c23386370966 0x1cc201ac47b07f2 0xd6c31741678442 0x6f4040864c84bb) (w 0x22ec3044321852e 0x9ac15983210432 0x24078860d04c6 0xcb41a284930782)) (q (w 0x17ac2d083dd0ef6 0xc2a190c6830ad2 0xdf420f8475037a 0x189432f82b30442) (w 0x117c4558321072a 0x11140c6819b040e 0xc0c18282f70892 0x11ec12e83f505fa))) (q (q (w 0xd430e845f0ce2 0x184c10243058c6e 0x18942f6851f0ade 0x16b438c43218c12) (w 0x147c19086410c42 0x77410383218bda 0xfd41ad83650932 0x187418280130d86)) (q (w 0xc1631b88ab006a 0xc141b0c27f0e5d 0x87a182c47b07f2 0x1e5a263c2690882) (w 0xf04130832d0882 0xf7426380f10252 0x13b609f856e84c3 0x1dd427682191175)))) (q (q (q (w 0xcb424983c10896 0x17ac2d083dd0ef6 0xf2432c449383ba 0x17b428f849310ae) (w 0x98430e81dd0642 0x18942f585a10a0a 0x103a130c25d1156 0x10840af818d101e)) (q (w 0x190432286210566 0x17b439182610c86 0xbdc103861d1156 0xfe412e83f50606) (w 0xc1431b867108f6 0xb7c0f44261806a 0xf041e1800b011a 0x9e413180f10d76))) (q (q (w 0x7a60ee847d04d6 0x7a414b81c50cb5 0x15a4330863f0c12 0x17ac34183210b42) (w 0x98400982071156 0xfe401083dd0c3a 0xc1431b803508f6 0xd61fc847b06c2)) (q (w 0x11240cd83310af5 0x110409488c883d3 0xc0c17b81e9098e 0xfe412e83f500be) (w 0x17e0f686370ce2 0x9861ad836511f5 0x23ec02f83850af5 0x11ec01a8261096a))))) (q (q (q (q (w 0x168436785d0806b 0xcb424e86610bd6 0x1ae43bd872b08e2 0x198c0af862880bf) (w 0xf74303805e84f3 0x1dec246872a80bf 0xd4103805e8567 0x17e338863708f6)) (q (w 0xb7e13f85b10615 0xb7a182c7bd0cc1 0x18741828207840e 0x17c45a847b0f32) (w 0x1a5a02fc63707f2 0x19aa16fc3f5074a 0xb7c259830b8026 0x17c01a80210c62))) (q (q (w 0x1a6c0eb85ae8043 0x17d40eb85388643 0x1872190c5030642 0xc1416f84b3040e) (w 0x17c010847b0642 0x8631b803507f2 0x2074066854f0895 0x1cd202fc57b0566)) (q (w 0xd4c22088c90252 0x19c41fc850500be 0x9841fa82f70606 0x17e01a86370042) (w 0x8cc00d85610a9d 0xbdc02f85030892 0x11ec13083f50606 0x863278021006a)))) (q (q (q (w 0x1bc362842102cd 0x196432d815f038a 0x54445a861d0fb2 0xfcc393865f0c4a) (w 0x1b9423d828307e2 0xd631f802102ae 0x72402fc1cd0c99 0x23c2094c283032e)) (q (w 0xd428181290026 0x18fc010815708f6 0xa042de88de806b 0x546140872e8253) (w 0xd6010847b006a 0x1caa0e4c17f1141 0x55c4708303074a 0x8401a84a908f6))) (q (q (w 0x1c9c25484ca840f 0xd60108035040e 0x5c103c07d0c99 0x6c399817f0022) (w 0x202c1758127019a 0xd423d81570506 0xbdc0f440118042 0xd413083f70606)) (q (w 0xf3428241278a06 0xbac066840a83d3 0x11ec14081e9024e 0x4601a80210022) (w 0x443bd825d1145 0xd63c085ba8043 0xcda093c15f087d 0x14409a41e9802a)))))))) (q (q (q (q (q (q (q (w 0xace037831284c3 0xb7e00283e310c1 0x56410d826d052d 0x5740c781910a32) (w 0x15b436481af035a 0xa8e0ea82a282b3 0xbae09a85f501dd 0xbde0a385230d29)) (q (w 0x39c190c5f50109 0xd4e17f87fc866f 0x9cc34185e10941 0x71c2fd43858a16) (w 0xf2620488788783 0x11cc0e7801302a9 0x196c28184310e3e 0x556372863f0a22))) (q (q (w 0x1ae431f85110d8d 0x144431f415582aa 0x55428243cd8cb6 0x82a0aac3cd08be) (w 0x228c1a443cd83ca 0xf8e19983748693 0x1e821fac4551119 0x1e6a1fbc44505ea)) (q (w 0x59424343f983ba 0x204420b440b8466 0xdd200fc503003e 0xdb418a443f8b32) (w 0x17aa1b6c589028e 0x1bc0a3444b90e6 0x51c186837488e3 0x314355430d878a)))) (q (q (q (w 0x540734473804e 0x8c04280830242 0x10ac230847888f7 0x124e231807a88c3) (w 0x992259c0a30269 0x2740fa44c784fe 0x13b60cb87048997 0x1d0227bc5890d29)) (q (w 0xb8c463450b8446 0x154c25c848a8a23 0x169c2ae80bd086e 0xccc2d185c90b2a) (w 0x122e15a85f0886f 0x12e6269849f09c9 0x2332272c4070111 0x5542f545378812))) (q (q (w 0x200400e83a88a73 0x119c0db401d8a6e 0x18e4110862c8a6f 0x9660f282588a9f) (w 0xa820d5c1c50355 0xcea14dc22f0536 0x15861b9837506a2 0x1aa22b9c2f50f8d)) (q (w 0x40a253c4a70306 0x5dc34741038552 0x15de0cb8467036e 0xf22217c42f05b1) (w 0x65c0e68071109e 0xb5c39243c98aee 0xba2074c0e501d2 0x136432742d7808e))))) (q (q (q (q (w 0x221a2d0c65d05d3 0x1d8433545a388ce 0x152c06285a78656 0xad41f1454b841a) (w 0xd4e17a835287c7 0x2472218c4311055 0x1ff420482e50e6e 0x7b40cd870508aa)) (q (w 0x7b4218820d0a96 0x55434a4431841a 0xd761ae834e8b5b 0x152c10781ed0039) (w 0xccc327401d8c3a 0x133c2e3849d0912 0x4cc2d080db0a72 0x192c028865d009a))) (q (q (w 0x193406480130212 0x77414e85a702ae 0x8342a5800303da 0x107200ec01d034a) (w 0xd74267404d8712 0xb943fe420f8fee 0x122600985a686bb 0xa2e14d828b0039)) (q (w 0x74145828102ad 0x2141a983248517 0x6240c1864d00a2 0x9fc141882b086a) (w 0x10c400e825b0516 0x760f6820d0a96 0x55c326810904c1 0xa2e45f865a84c3)))) (q (q (q (w 0xc96281819b01a1 0x188a1a9c22b0911 0x96c24485030396 0x842218c22b053a) (w 0x10c6115843111a6 0x122628187f90021 0x72c0b2822b090d 0xaa422e81608457)) (q (w 0x12ac1bf848f0766 0x12bc3c28215099a 0x222416081770306 0x8ac009843108a6) (w 0x72445c4161845e 0x10c4150837f82ee 0x193a0b0c161045e 0x8ac1a9443189ba))) (q (q (w 0xd4e203857c8457 0xa6a18ec31d0625 0x85214dc8190502 0x5c183401d803a) (w 0x7600e8210860f 0x55a119c16b0466 0xa0c3e844af8c16 0x118e231856a899f)) (q (w 0x12522a5c3fd0aad 0x119430a45578952 0x11a623488468ad7 0x9721b1c23906c5) (w 0x274377425d8556 0xb6155802c813b 0xe120b3c50f02cd 0x65c29b438589ae)))))) (q (q (q (q (q (w 0x149e26985268a1f 0x1eb21e5c50d0795 0x141c25c450d88be 0xb6191802c8973) (w 0xfa2065c0cb05bd 0x8ae16086e10456 0x194216fc3330a4d 0x19242fe86530a92)) (q (w 0x8ac117837e8647 0xdfe115822f0542 0xa6e115829b060a 0x720b0c1610f11) (w 0x8bc458837f02ee 0x135c318401d8456 0x13dc2a4437f8cc2 0xcac1d6864a87d3))) (q (q (w 0x196442a806107d2 0x114c32d86610bfe 0x23bc28a81cb0c3a 0x8ac11782a102ee) (w 0x8ac0b0801d0536 0x1c0c2bb401d8582 0x10ac234416190f2 0x8be19288788457)) (q (w 0x1f214dc4570b1d 0x106c27282d70082 0x162c36481b1031a 0xc5c193806f0626) (w 0x5ec0bb82b108c2 0x10ac2b5867b02b6 0xff4155822b0c3a 0x1e84260845d055a)))) (q (q (q (w 0x8ae28182ad07fa 0xff43d084c108b9 0xc2a160c503055a 0xe3a16bc01d034a) (w 0x121c004820d0032 0x73c0b284630372 0x27419e82d70c3a 0x210415585dd0456)) (q (w 0x9c2106c5030582 0xb5e12f8271826e 0x140c044867504c9 0xc9c36682d6864f) (w 0x10ae28181610026 0xc16180cf071d 0x4c215825b0112 0xb04106885f02c2))) (q (q (w 0xff4281822b013a 0x177442082ab0912 0x27619e849506d2 0x197c11180af0add) (w 0xf409e420d8c22 0x4da01ec119022a 0xe0c3ab41158512 0x6fe28181be8457)) (q (w 0x140c0df8869055d 0x140c12141bf813a 0x8ac24d41bf837e 0x6fe28181bf0457) (w 0x1072115c5030455 0xe0c1a281f302da 0x8ae28181bf0456 0x7ec0b6804d0429))))) (q (q (q (q (w 0x834312404d8a06 0xbec042807482db 0x157c1fb87c11022 0x105c28e81890306) (w 0xff428187cd055e 0x217c0038005013a 0x8ac24a81bf009a 0x5a40ce84e480eb)) (q (w 0x217c00383fd00ea 0x1360df822b009a 0x8ac02681f70f2d 0x2224335404d813a) (w 0x1bc26a868680eb 0x193c32c86610c4a 0x4c0c18074837f 0xcac0e6807483ef))) (q (q (w 0x7ec3ef80ec83f7 0x60c0be8189116e 0x140c26184c503ee 0x72c02f4025804a) (w 0x6262ba807480bf 0x17c0c4823d00e9 0x18f426a86468313 0x7ee0c681be83ef)) (q (w 0x1341fe850301a2 0x940c4861d060a 0x2240fd861c804b 0x12d40d38325045e) (w 0x13404e83fd004a 0x8cc25a4025860a 0xc940c4c7550012 0xa2433a827083f7)))) (q (q (q (w 0x742448503033a 0x18ec0fd80130152 0x140c068809d004a 0x83633a811883f7) (w 0x27424480a904e1 0xa24281863b041a 0x740fd83fd045e 0x940fd8277004a)) (q (w 0x7ee1448270804b 0x6fa0c4c63b0311 0x1874026836302aa 0x2240ce8189031a) (w 0xff40128503013a 0xd140f8849a841b 0x83445581be83e3 0x2240ce818d0312))) (q (q (w 0x18741fe804d013a 0x743ae81fa8113 0x1c05486750912 0x224281809d0026) (w 0xe0c016832a8313 0x274157801306ee 0x140c01283fd0536 0xe3c0bf86a4805b)) (q (w 0xb43cb83a509a2 0xabc2198189019e 0x4c0448003000e 0x140c14d804d013a) (w 0x1d2016c3fd004a 0x2740d384b501d6 0xa6c0168161039e 0x22628183fd004a))))))) (q (q (q (q (q (q (w 0x2411880730655 0x6e4231863b090e 0xb40e7808902ca 0x1e0a012c503004a) (w 0x10c08c402d82ee 0x2a404884e28113 0xc141b188aa8123 0x248a054c50302aa)) (q (w 0x5de28182af0de6 0x55a0c4c377092d 0x19cc41841b98272 0x6fe370865b0cbe) (w 0x209a0e7c54f0c3d 0x241c00941fb89ba 0x88c1488610841b 0x175446281bf0432))) (q (q (w 0x196c32f84dd0bda 0x193c32c86250c62 0x13401283fd0dc2 0x1432026c1a7093a) (w 0x74335422b8536 0x8ac026828d045f 0x13628183fd004a 0x1342ab8189078d)) (q (w 0xddc395404d804a 0x62601284a90aae 0x1c7427c828302ad 0x8ce012804d0912) (w 0xff402681610025 0x4a40ab42438a06 0x1340f883fd004a 0xca416c87f28253)))) (q (q (q (w 0xa0c397866a84ef 0x13401282430252 0x4a094c2330922 0x1cec12d823f0d42) (w 0xc9a119c50309f6 0xaf43f942918336 0xff404e82910d3a 0x13bc026849b0523)) (q (w 0x8fa14dc495004a 0x1cfc06381890e5e 0x125401284ef009a 0x7c4004829b071e) (w 0x4c06742ab809a 0xe3c15580030a7a 0x5e411984ef0536 0x6240f880250912))) (q (q (w 0x4a439f84950936 0x13bc2234189809a 0xc9a119c50304b6 0x226c119825b85ae) (w 0x12541fe80250912 0x27404881890936 0x62602681290486 0x24402683fd04b5)) (q (w 0x9da12dc489013a 0x13ec12d81d703aa 0xe24012809d0912 0x1cfc12180cf001e) (w 0x6240c1804d03e2 0x9411981290936 0x13409484950936 0xff42818160801f))))) (q (q (q (q (w 0xa440264161809a 0x8cc244802509f6 0x13424a849b004a 0x3e094800f071e) (w 0x13424a82330049 0x9600783770936 0x97c397801304e1 0x9402683fd064e)) (q (w 0x2441bb849b0912 0x3c04e81610026 0xcc40f78216801f 0x9628181650c2e) (w 0x1360e685031085 0xed2048c18b0585 0x8fc048838f0e26 0x193c0fd86308123))) (q (q (w 0x244051809f01e2 0x634026815507fa 0x9ac28181cd036a 0x30c335409189f6) (w 0xa1c24784ad0122 0x10f427d878b09ea 0x122428181b5032e 0x241a28025080e)) (q (w 0x7342e2800f009a 0x24606185b6804b 0x134004866b02ae 0x1714012817902f6) (w 0x1aec40f4025839a 0x15433e409d832e 0x19ac014808f0a12 0x12240ab809d0512)))) (q (q (q (w 0x7342e2804d0012 0x19f42844025804a 0xc2c012864c813b 0x12640ee816c804b) (w 0xcf433084e7093a 0x17840eb832b02ee 0x140c1b180a90d06 0x115c2278025003a)) (q (w 0xff413f82b90dc6 0x9ac012850303ae 0x940eb829f0426 0x4a43bf87148253) (w 0x94106802503ae 0x4c48380248253 0x940cc821302c3 0x1d1c19c83c482cb))) (q (q (w 0xe7415b810103c6 0x1a2c03c8631073e 0x5b4339827f0bce 0x75414a829f0cbe) (w 0x1c8c0a48619029e 0x1a542f685bf0b4a 0x184433084d50d06 0x193c31286590cb6)) (q (w 0x5840b280a9080e 0x1004012801d0252 0xff423e836b001e 0x96061809e801f) (w 0xf6a01ec03d026d 0x1baa04fc3d710fe 0x189a054c3130b6a 0x6743fe4129817a)))))) (q (q (q (q (q (w 0x12445a82e308b2 0x91422c87fd07f6 0x18720a4c5a105c6 0x10c4318414f88ce) (w 0xebc0e4807482c3 0x14a40b083eb101a 0xd4207416586fe 0x156407e80b102be)) (q (w 0x7cc04c83d90156 0x6d430e822f03ba 0x100421d843d0b52 0x5f41d982d306b2) (w 0xb542648183085a 0x3c3258503083e 0x1cac3c58459075e 0x14a41bf84a902ca))) (q (q (w 0x11641d7866a806b 0x1e2c11c84a90e56 0x59401a88dd0157 0x14a201ac52906fe) (w 0x2ae1bf81650156 0xabc1ac83d302c1 0x237416982d50876 0x1cac1d783a50156)) (q (w 0x1e2c22c80350952 0xd60b2852906fe 0xdc41b782b50251 0x18e426e86548157) (w 0x117c23a4129806a 0x5de17983e482cb 0x420c4c52306d9 0x3c3d5418b8e42)))) (q (q (q (w 0x1a428b419d800a 0x23aa034c21b1076 0xd043d740b7816e 0x1a7441a41c987fa) (w 0xff400785a083df 0xccc21b866483e3 0x8ce1ac80e683f7 0x17f430182df0c09)) (q (w 0x90e2cc8370847f 0x15ea119c35f0465 0x7b439f834b012e 0x7b60078504812f) (w 0x197a122c5830a89 0x96e31286110736 0x34212fc2831191 0xa82138c19708ce))) (q (q (w 0x1e9441a42778302 0xa4629983f4850f 0xa6e19a80b50619 0xc72155c5910ac1) (w 0x4040a34245848a 0x47c08e86d08583 0x12f4149846e823b 0x80c1dd844a823f)) (q (w 0x135c24f81e50bc6 0xb561e3865c85a7 0x96a16bc8630cb9 0x10e432c865b0842) (w 0x197212dc6e10cbe 0x5440aa42df8936 0x100424182de85c7 0x7540aa42df865a))))) (q (q (q (w 0xc2e196824285f7 0x552186c67f02a9 0x1bc160431d8472 0xa1417d8248864b) (w 0xc1418e829d0542 0x55214ec155061a 0xa7437088ab045a 0x3fe0eb80fe845b)) (q (w 0xa7445586e102aa 0xbec14082f885f7 0x22ac37081a502aa 0x1e341e14281853a) (w 0x13cc32780f704ae 0xb8c31884ff07ba 0x16ec29281d704d6 0x107c20785b90b4a))) (q (w 0x1b8422a845f0e9e 0x100400e862502be 0x186411686590502 0x55414e88ab050a) (w 0x1ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(7,16309280983),(8,133605495619799),(9,14966702233),(13,1094477526137757831),(14,1581239),(15,8523413698179507806374),(16,69521425977625283500105928),(18,64987511238522682488291475),(22,12282372246),(26,16711630971),(27,7674552679528794251400),(30,66498963705999737037684882),(38,122607291736199),(47,1450159),(49,222654258888719),(52,960732746783178471124440047654),(58,16711549080),(59,11678122127),(60,1657393389933232205),(68,981886983751221391),(69,100615582834826),(71,990895282651816076),(72,7932928700348475007112),(75,8966135553199758074039),(78,7933018772341022417032),(79,73148203427459771806204050),(84,36574175471417937675730958),(85,12618608874393092939858),(91,11437373171306787553299),(92,1121515066753228950),(101,1035949974515802259),(104,1135039063466459306),(116,8154379716068944035988),(117,136905372565657),(122,562985691509047338),(123,121508719501359),(126,981886985562972214),(127,139104395731132),(129,999917328266371207),(136,73148203427459771806474379),(137,96218408665227),(138,76170444067907463783071892),(139,316949224343213723158590046230),(142,14020088512500851777563),(143,7627097173532032981500149702983745),(147,31131869222130632009891854),(148,119859250684024),(157,71939166783244619765596315),(164,1089993169373184123),(167,1957934),(168,16980123835),(170,1572993),(171,1573020),(172,8782600290678451883182326737420302),(176,14631256187),(178,1085497268139327664),(179,1042418959786412277015595376678),(182,9150404799263593676850),(187,4021809092317688692764),(196,15827698274045075341326),(197,1094496219915960474),(202,8781492448984833335435),(204,16980123805),(206,1094501167717859475),(211,1099011914909302966),(212,130845172359183),(213,11142342363015744405542),(220,990897483755503756),(221,842269348726972551),(223,113648177709826069652488308),(224,1819516375354712111),(225,34759827421229969580310534),(228,1094495120403849351),(231,9150449853955188408377),(232,16711688344),(244,8929224050653896237191),(245,6899906538516784431238),(246,16309403863),(247,8965959889170763694214),(248,14967038075),(251,1135026965750702144),(253,36574249208860685067837495),(254,127243722429311588778786836),(257,4722884429816101527578),(259,864787895008985224),(262,14966857881),(263,9187568539678109270162),(265,1278104),(271,1135043461848514738),(274,1139543211708522653),(275,139104395960537),(276,2361439976303886696472),(277,1139543212849643738),(278,1892481),(279,1499288),(281,959382729375531144),(287,7505115550092362133623752429551632),(289,1932092624492707862),(290,38689795660241639324131342),(291,8855274904080005603375),(292,1278096),(293,106115422879901),(300,38690127751168515153149978),(301,74962256289190369471160367),(302,1035949974918717653),(303,9335146978823103660189),(304,990897483688345739),(312,1135039062660833455),(315,12953518217),(316,8855473083357954695207),(317,1135026962529476624),(318,1085497266528592048),(320,15167660079),(323,6899870498174692049030),(325,16107307089),(326,122609976402073),(328,1139543210903175344),(330,16711688337),(333,856757880895147300374651813907),(334,2039937),(337,106115489800337),(338,8486322008206566809616),(339,216059672625224),(341,1010262439420710375717817466898),(345,183623811121199),(348,138553096355963),(352,1288079525166628878),(355,91282754799923772919242790),(357,8191349782456284315798),(358,128108541304966),(360,1094495120404390089),(361,316950433453550337362550546487),(362,1139547610090487922),(363,1017933926738837618),(367,97863179329587),(372,14630740083),(373,517514552801962505459857457288),(375,183624683593798),(376,132506319544525),(379,576527824257728526),(386,16913399937),(387,1094477526070321287),(389,1932160244524965910),(392,66800715464475091397607563),(398,16711622785),(400,8154438258465516388488),(401,827016490278295077665666449422),(402,1288079525166833686),(404,16107839632),(405,1245328),(411,547222695745580433061920735368),(415,999917329071677587),(420,599232500440088166436014022856),(425,133606166192275),(430,1090000865954447499),(432,12953542813),(435,869297544769175709),(446,4722915988551617937464),(447,16912957563),(448,827018908129600988872463540271),(450,37783396483980339681173563),(451,67103463630901187894788247),(453,96718788444595699669467183),(468,136904701427887),(472,8191340768108727459987),(480,1360149213027319825),(484,1089990969141878929),(485,4501550551669362327608),(486,11437499272096353927190),(497,12618090917005437362198),(498,3431499767861029175324),(500,38690127742185507301498894),(508,1396214296614469687),(509,1139532766213939354),(513,7504798599357526065962573810253868),(517,1121518915044114607),(520,31435871654537908059422734),(521,1094495120471548039),(522,4722884453457749278807),(525,133606166577322),(531,103366643605651),(532,12416573610),(535,8523368653936024666248),(540,126456051392551),(543,1932092074401251350),(545,1504258906229702670),(549,4722915985803577016370),(550,13577348635934797389872),(553,16711876801),(566,869297544232149145),(568,157233317101590),(569,100615582810247),(573,534852967607865303783185719431),(578,4722915985803577147474),(581,4722915978654939537430),(585,1085498911433506950),(592,7707625171274158225438048069886012),(594,7627107077052457967525339046019156),(595,16980517072),(599,9335052420824927043738),(601,8117274542246364078220),(604,563016481593196636),(611,869297543829495962),(613,133055068422323),(615,1139531114798792861),(630,1139543212044017839),(632,134706416558269),(640,28992077946),(644,7969961800084342595720),(645,38690127778221451213463577),(646,1139543212044271820),(647,102816149790862),(648,8191345281055344517277),(649,213856219643910),(651,26038665260),(652,222652312666118),(653,224851335921670),(655,3449143),(656,3481969),(657,3514655),(658,3547451),(660,16241868923),(661,13208332681419566800943),(662,1292558934397468686),(663,136352328237113),(664,3547423),(665,139104395796656),(666,9298276032309361516649),(668,27918860410),(669,3285347),(673,1818726),(677,1094495670428688586),(678,316946806048744545341571121166),(680,1135039055748030576),(681,11437499272096421175318),(682,34758831188952601950634006),(684,1035947773545898086),(685,12953518255),(686,3547447),(687,1071986468854382766),(688,846853145309220564801958363154),(689,9298023807094151676058),(690,102816283836555),(691,1094495120403964043),(693,133606233923750),(694,3547457),(695,4722915952814201389078),(696,3099395317538511470598),(697,923349533773119624),(698,1121523864993988761),(699,12550791310),(700,9298240007917234913482),(702,133605830647955),(704,1824024375511933004),(707,3481935),(708,3514703),(713,3383639),(714,3449175),(716,3514711),(721,124258371461295),(722,3514715),(725,299616552525258930575983132742),(726,28724166778),(731,6789108968389319221384),(736,4722915984153571360816),(737,4501550553319300980824),(738,96768768483467),(740,3449203),(742,8966117539901095518355),(743,6789108968389319221393),(746,3449209),(751,1139535515060101308),(753,563016481593065532),(754,8191340771957957787802),(756,3383631),(758,28186771578),(759,28455207034),(762,14832836817),(764,124259512213643),(773,9335052420824926757018),(774,999917878961627271),(775,1080983769819603056),(781,599232500440088165882096926854),(789,38690127697123120131727374),(806,1573008),(821,1573016),(825,136354877808745),(828,12482994203),(830,119311441690777),(831,16712081601),(832,13872496542763753201752),(833,27717009530),(834,119311240405195),(835,38690127697123120064577550),(836,100617260687510),(837,13208413754460270772294),(838,139102985822317),(840,11142297321521979711530),(841,936854287421636744),(842,28723642490),(846,1094477525801844870),(849,999917328803635350),(851,129754184671371),(852,139104396050640),(855,93693927983656080322551830),(856,16174817464),(857,8117553798961654112390),(858,120407060603014),(861,102814874558598),(862,1504258906229653551),(863,3481903),(864,1292563332980850710),(868,3547439),(869,1040432131183337622),(871,3416445),(872,14020088512500852293692),(873,1139547611231617208),(875,1071959527463968934),(880,16644964481),(886,8080597228530393317516),(889,132505379938449),(890,792727552393306248),(891,105561505374267),(893,7969930299079227023496),(899,139104597450972),(900,136355885498585),(901,8191345281055680061587),(902,9335169527061367455956),(909,1612416766616289350),(912,1094495120404332698),(913,3449191),(915,139103053611165),(916,130853293105227),(917,16712106200),(921,1094477526070509718),(922,1094477526070542490),(926,999919527894032538),(928,4722915988552423243832),(929,563016481593032760),(930,4722915972607826870298),(931,3357685765020355543046),(934,8523395679382683172999),(935,1085498367919587521),(937,27506272503542194532073478),(939,130857387704518),(941,61057026490673648194666635),(942,1094477526070411403),(944,12953518225),(948,12282175623),(949,106115422945437),(950,139101174210713),(952,16712106073),(953,4722915970408535081015),(955,4722915955013493080090),(956,12953452697),(960,1950088878576943126),(964,1892574),(970,999920078253867213),(972,1974494),(975,1139544312226996437),(976,1071986468854644940),(977,869297544366366874),(978,98416425255046),(980,38689795678274731679236166),(983,999917328870269063),(985,1049457472782409878),(986,4722884446859538513934),(987,73148203422957272563351750),(988,1139543209829179537),(992,133606502359242),(994,8191322758108935299207),(999,1139516821147566234),(1001,8929066404872709161106),(1008,73148203431966121018425546),(1009,27506272508045244403736594),(1010,1540287703315832914),(1011,1135033558256771143),(1012,73148535482366097423524041),(1013,227057742012475),(1015,121510733349021),(1016,8929061901822569136274),(1018,1121523865061171353),(1019,1089990971155439762),(1021,1089974476467519658),(1026,972878135094853777),(1027,129757540073547),(1030,139104933011672),(1033,8191340768109532520602),(1035,93696068076206599713513494),(1037,121510599155912),(1040,9335169527061703000269),(1041,136904701575321),(1043,4722915955013493014554),(1050,102816284008602),(1052,224854087524358),(1058,999920078253801619),(1061,12953264273),(1065,102816619585650),(1067,977399328853729337),(1068,114912589840528),(1069,8191340776356541169818),(1072,8486502191235264069766),(1074,73450582456316567458594962),(1075,1040432681274695830),(1078,8892348568106947690634),(1079,1089973376687194258),(1082,4722915948415617941542),(1083,11437499272096421175334),(1085,213858971246598),(1089,127558852591782),(1096,999920078253432971),(1098,111225640025577860217970735),(1100,7969898747490334834833),(1102,139104395665583),(1108,120410147537030),(1109,16913465473),(1111,136353804386393),(1113,8597218688323234226386),(1114,1818799),(1123,8191345281055143190685),(1124,1094478076094898346),(1125,124258371362986),(1130,235850210787342),(1131,100617059246230),(1132,139104932995265),(1137,1094495120403939478),(1147,114358941237388),(1148,106115489980561),(1150,1139531114798768285),(1152,837770698042949747),(1154,1071953480082866215),(1155,12953444505),(1156,213858702778378),(1162,1089973376754573487),(1163,13872496542763753201720),(1173,1360181098864492558),(1175,792717656788680844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569663,get4 s2569663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2164030892b0891 0x1c1c25686f30bfe 0x103c2dd86c901ee 0x129c3a78533083e) (w 0x22ac22a845f03ae 0x189432c815f0dc2 0x10040aa801d053a 0x3fc11682810812)) (q (w 0x55414e86e11156 0x55418e82a080c3 0x3dc44e86e081ef 0x554030861d0542) (w 0x554030861d0396 0x55433f88ab00c3 0x1972030c061060a 0xa4c1be40f7833a))) (q (q (w 0x16fc212831b08de 0x51a07fc0610d06 0x6d402d815b0d5e 0x556281818d036e) (w 0x17020cec0610715 0x9cc12a41b580c2 0x3ec14d41b78202 0x75e038875a81f7)) (q (w 0x1972116c3410cb9 0x126432e4255892a 0xa06203865c84af 0x197214dc47d0961) (w 0x123432e429d8d3a 0xa5e030829685c7 0xd3a0fac47d03e9 0x12b432e42f988fa)))) (q (q (q (w 0xc1603084be85f7 0x12f2186c0610975 0x11f41a6431d80c2 0xcc61a3865c864f) (w 0x11aa19ac3450cb9 0x184275433980c2 0xd0603084e6867b 0x19721a2c06109d1)) (q (w 0x1c8432e43478956 0xd3623e84088697 0x19721a7c47d0e11 0x1842b743598eba) (w 0xda6399865c86c7 0x1c321b6c0610ee5 0x11f43db436f88fa 0xdf603087a886ef))) (q (q (w 0x1d021c1c0610d05 0x184280438980c2 0xe3e03085ec8717 0x17ba1cdc0610d29) (w 0x184252439d80c2 0xe963cf865c873f 0x1fa21d7c7c10cb9 0x11f43f043b388fa)) (q (w 0xeee0308414876b 0x20821e3c0610fd5 0x173432e43eb88fa 0xfde432865c87eb) (w 0x1fc2203c47d10dd 0x11f4278440988fa 0x10560308484881f 0x197210fc21f0cb9))))) (q (q (q (q (w 0x6c32e44138826 0x105e464865c8037 0x197220ec0610eed 0x238c32e42d185a2) (w 0x10ae03087b4884b 0x1972216c6d30cb9 0x18443a441b8836 0x10de030862a8863)) (q (w 0x1fea223c061104d 0x69c32e444988fa 0x80e0308202834f 0x14a222ec47d1229) (w 0x11f40f4446188fa 0x118e23e861a83d3 0x1972088c47d0221 0x4432e44698afa))) (q (q (w 0x11ae03086868023 0x1972237c54b0cb9 0x1843a2416782ce 0x120e030854c88eb) (w 0x562242c7350cb9 0x11f41a4415980c2 0xf2623e83c88693 0x197212cc06104b1)) (q (w 0x18424544878ad6 0x45e03081168913 0x83a17bc06105ed 0x11f41ae420f88fa) (w 0x122e23e87d286bb 0x112a246c47d0fed 0x1841f4444b80c2 0xc1e183865c87d3)))) (q (q (q (w 0x52204fc47d013d 0x203432e414988fa 0x62e0c5865c891f 0x5b2248c0610a15) (w 0x3c32e416d80c2 0x12562b3865c801f 0x19720f6c1ed0cb9 0xd4c32e425f84be)) (q (w 0x7be0f7865c86a7 0x197223ec47d0995 0x72432e4097812e 0x91603082448393) (w 0xb4a08fc061023d 0x122c0f7406180c2 0x46409c42d3832e 0x1b040a3408f811e))) (q (q (w 0x125e0f283628233 0xd0224cc06b028d 0x127c26986d102ee 0x38e071807e82ef) (w 0x21200ac0150011 0x8dc074449b83aa 0x12960ee825681d3 0x18c212ac32d04a9)) (q (w 0x124c23c44a98aa6 0xac0ec84330106 0x193433587270de6 0x10ce1f88007000a) (w 0x28c099809301d1 0xa143dc832b00ae 0x15e00383f30866 0x1bcc157802b0109)))))) (q (q (q (q (q (w 0x7ec12b409383b6 0x116c17e827c83f7 0x7ec318427d83b6 0x1e94061864b02a2) (w 0xf9c327865f01d2 0x24c052835b06ca 0x16400283dd0426 0x2364003824904fa)) (q (w 0x15c0ab801d0c4a 0x76c3bc821280af 0x39a02cc1570492 0x20c0968051002a) (w 0xac11381d9010a 0x15c326866b0de6 0x1641f883f3055e 0x109200ac059044a))) (q (q (w 0xfdc16b8469012a 0x16624e84a480af 0x1b5a013c02701c9 0xccc22540938a06) (w 0xe2c2b68296814b 0x104025813481d3 0x76e21f839a8083 0x120a0fdc2c1048d)) (q (w 0x55a112c15f0842 0x79431840418082 0x1964312815f0416 0x89e174838f0a3e) (w 0xa140f984b504ad 0x7ce00e8011007a 0xd3411388cb0c39 0x1bc17b427d803a)))) (q (q (q (w 0x18740b481128583 0x7cc174827d0582 0x42c025804301e2 0xe9c1d681090092) (w 0x6b40fd864e8227 0xe2c0c685230d92 0x1dc037804f0736 0x72c35341f38c3a)) (q (w 0xc0c1d5881b03e6 0x1bb414282b9026a 0x19f4029813304fe 0x14c08982eb0936) (w 0x36c07080df0cfa 0x33c06980ad06f6 0xc4a070c01d0006 0x1bc089c39b0b12))) (q (q (w 0x33c06e82768267 0x3ba06ec01d0006 0xc06780dd046e 0x89a06ec0e1003a) (w 0xc45441f38766 0x4b60968890844f 0x1fbc194838705b1 0x35c113812d0272)) (q (w 0x72c00981830546 0x4e2096c0d90532 0xaba113c0530622 0x634132822703e6) (w 0xba41c586c9035a 0x2a20f9c0ad003a 0x1564307812902be 0xac415d811301fa))))) (q (q (q (q (w 0xa2c13282af05b2 0x4e401f80530652 0x1bc09681f30022 0x72c30e80770026) (w 0xa640de82a30306 0x35c06c80e101a6 0xc06780dd014e 0x224415c403f803a)) (q (w 0x57c0fd82c680a7 0x22443128659086e 0xe6c1c585230d92 0x187403780ad003a) (w 0x10ba054c01304fe 0x2a619480a90576 0x10f43ab82b10265 0xb94232804f0612))) (q (q (w 0xa2c19480770c3a 0x1b2419282c680ef 0xe6c1c582470a46 0x1dc32c843702be) (w 0x2a415788910c4a 0x1874009806f00a6 0x9fc14280ad003a 0x35c07080d3120e)) (q (w 0x7400180cf014e 0x37401f812b025e 0x33c06e80d90ec2 0xbda01fc01d0006) (w 0x6cc30e806f0572 0x8dc077817b0302 0x10c07882850246 0x10e08480490216)))) (q (q (q (w 0x4a42ac82250c1d 0xba417b405385ee 0x7431280530836 0x6f430e806f0516) (w 0xa8c14c81cb0532 0x12402180f1046e 0xfc025810b0212 0x7400180cf01c2)) (q (w 0x8dc358403f815a 0x7400180cf007e 0x10e2308496807f 0x9ac14783f904c5) (w 0x7ac08780088097 0x15e2029c1710bf2 0xa0423283af05fe 0x2a6379847680ef))) (q (q (w 0x1412007c00f07fd 0xba400780970882 0x3340b58216812f 0xba40048853012e) (w 0x9ec0a981f6812f 0x6c0bf818500fa 0x97c09286bb060e 0x4141748097082e)) (q (w 0x25e00e8109021a 0x18741b480ad0581 0x1aec00d842902d6 0x198200dc09701e2) (w 0x11940f6409789a6 0x1b40338512819b 0x1b626c80a480cf 0xf1401882ef0ae1))))))) (q (q (q (q (q (q (w 0xe5c3a3842b077e 0x1172018c3330732 0x33e00980a58462 0x34e15985890b59) (w 0x66c232828101a1 0x37606182ca81b3 0x38618b81bd0109 0x1212012c3350049)) (q (w 0x1641b1401b8036 0x1c01f40598712 0x3f611683d4807f 0xe0a087c0230ae5) (w 0x1204121411385d2 0x2c424883630736 0x205c18241298446 0x127412a412b8442))) (q (q (w 0x94a096c6810fca 0x147c2928553051e 0x4be0f2838f0716 0x4ce153858d063d) (w 0x5ae15a88d50735 0x18c410c81010aa9 0xa7c12582a104d6 0x7431280af03aa)) (q (w 0x19ac10986110656 0x634482887682e3 0xa3c1c582590aba 0x4c28181010406) (w 0x193c0b8820d0c7e 0x6061fe800f03e2 0x19340c083c90c61 0x193c0b88013041a)))) (q (q (q (w 0x18920c0c3fd001e 0x193c0b88181051a 0x4c02f83fd001e 0xff4007864f02e2) (w 0x5c6014809c801f 0x10a0c0c5e30cbd 0x3c28241858482 0x10e410441b388ce)) (q (w 0x7942ae821f0502 0x5b41c5822303ba 0x5b6057801d0cbe 0x72e21c87810715) (w 0x6cc30e807502d9 0xa1400e86250c22 0x18c4142837f0532 0x15a03ac3670532))) (q (q (w 0xa141f7846f0bbe 0x15741c5837f02c2 0x61424384390412 0x18c202bc01d0482) (w 0x61c0bc80570496 0x189405780750432 0x6cc30e8611003a 0x15e195821303aa)) (q (w 0x31c01fc03f0011 0x2437a835c80eb 0xbfc17a85e503d2 0x19f402a807d010a) (w 0x2be014800f0756 0x22620b6c90905ed 0x79422541878756 0x1d8411b80568367))))) (q (q (q (q (w 0x145c43d816c83d7 0x6bc0c8818f02ba 0x5761c586c9035a 0x9e0638237004d) (w 0x92402b80c3007d 0x8dc13b403f83d6 0x8dc072416d80ae 0x15c013803f02da)) (q (w 0x8ec03a87b2804f 0x9c05183ad0fea 0xfe0f5824900ae 0x77c251827503f9) (w 0x18c40ae838f043a 0x197c0de85ff00ba 0x189415084df06fe 0x9c050803f003a))) (q (q (w 0x18740f582490ed6 0x15c11b8057120e 0xfe0078788804f 0x9c330876d0491) (w 0x150a013c05703d6 0x15e0078625086e 0x176041830100f9 0x1d600781490199)) (q (w 0x19ac326810f0cf9 0x724209802708de 0x1fbc1d5866a8143 0x9c0ab84130142) (w 0x55c08187ee8143 0x43e013800f0cd6 0xc24227844d0cb1 0x3c3d7888307a2)))) (q (q (q (w 0x196a0b6c019002e 0x220c0b6834d10da 0x16fc00c80170006 0x197c3d783d10706) (w 0x4340508461075a 0x1fc00781bd00e6 0x19f402a8085021e 0x1934335802302ae)) (q (w 0x1540428183004e 0x19ac01181570cfa 0x1442050c0270c9a 0x5b60138157001e) (w 0x4e40b683fb0511 0x3c33e80550142 0x19ac3268157021e 0x5fc04240a1804e))) (q (q (w 0xabc15e86fa821f 0x183403f416d80aa 0x3b4053816d0307 0x31c01180a101ce) (w 0x3c33581570c9a 0x8c0c140a1804e 0x19ac013864d001e 0x9c3354183804e)) (q (w 0x39c053816c8323 0x31c326802301da 0x55c01381830322 0x764042416d804e) (w 0x55c33e80550046 0x60e013816d0c9a 0x1fc00b810f0429 0x5e326815700aa)))))) (q (q (q (q (q (w 0x18fc0d781670a8d 0x59e02d842102be 0x59c0d6c0cd0cb1 0x60c32d80170c4a) (w 0x31c050800f03d2 0x2140de83ad0cbe 0x8c03f80730c3a 0x19340ab867d00aa)) (q (w 0x9c335816d004e 0x286013864c802f 0x9c05080230cd5 0x1740bf80ec8143) (w 0x29c3068103055e 0x19ac05080c701ce 0x9c326800f02ae 0x13d41e982b881cf))) (q (q (w 0x19640de8421036a 0x6415f837900ba 0x197c2fa80a1062e 0x19f417f8685075a) (w 0x39c1d386f30cb6 0x9c00b864d0cd6 0x1f143354019801e 0x18fa02ec00f004e)) (q (w 0xf2c0da80a18526 0x8b415c41038842 0xe5418b81030292 0x196c1d6865f0cfa) (w 0x19ac07383a70de6 0x3c01380170c9a 0xe9c17c80cc8293 0xbfc27a81490cb2)))) (q (q (q (w 0x17400280170bea 0x19ac073867d0032 0x11943ab4167804e 0x11bc24f84150802) (w 0x52432c807502ce 0x17419684f50cc2 0xeb432f85f50032 0xe9c33e82ff0d0a)) (q (w 0x9c00b866b01ce 0xe0c2e9830c8033 0x1d40b78419083e 0xeb432f867d072a) (w 0xb8c013866b01ce 0x170c32c82bf0726 0x127414d846f02c2 0x17d41ca80c70032))) (q (q (w 0x196c34283ad0cbe 0x19ac07383a70de6 0x3c01380170c9a 0x40c03b86588033) (w 0xeb432f8395062e 0x1a1432686f30cb6 0xa0c00b80e7074e 0x9c0ab80190cd6)) (q (w 0x1964246874c80eb 0x193c26a810300ea 0x6446382830cc2 0x31c0ab8317000a) (w 0xeb432f85f5072a 0xe9c379865b0d0a 0x5c326866b01ce 0x1da00cc00f004e))))) (q (q (q (q (w 0x196415f839305f2 0x198432784d50206 0xc5c00284fb118e 0xeb432f8395018e) (w 0x1bcc32d82ff0d0a 0x6432683a7001e 0x55c00b867d0bea 0x1d6013866b01ce)) (q (w 0xcb431281b3039d 0xafc441805d02ea 0x40c1868659083e 0x19842e98743093e) (w 0xd3c23084fd0706 0x6403a808f08de 0x1a1418082ff0cb6 0xe9c33e865f0de6))) (q (q (w 0x39c1ca85f5075a 0xc5c33581570c9a 0xe0138003002e 0x5e01381570d66) (w 0x7e4149815d0c39 0x6341a2804303ae 0x3d42f08141027e 0x9cc0f283c7083a)) (q (w 0x193431881570c7e 0x660018009004e 0x1894021c0c91009 0xfb433e83dd0032) (w 0x5c0c5864d0cd6 0x55c00180090216 0x19f444c4019804e 0x17606180a30fde)))) (q (q (q (w 0x19ac00b83ed0032 0x5e013864d02ae 0xd0c08384af0cc1 0x660138157001e) (w 0x42c33083ef07ad 0x3c00b80190012 0x5e01381570006 0x5c00180191151)) (q (w 0x144144813880eb 0x4541f6805c80ef 0xc17380090146 0x9c32681570cd6) (w 0x5c03a86b509be 0x5e001802702ae 0x1b2418980e1035d 0x1761cd838b0b12))) (q (q (w 0x1d6101828f0309 0xbf418084b305f1 0xa4284408f855a 0x197c03080cc818f) (w 0xbe2030c66b075a 0xb0a047c08f0136 0xfe1648003007e 0x18204dc00f0725)) (q (w 0x6b2030c273004e 0x197c1ca865b0206 0x23c013866b075a 0x1bcc0ab83170136) (w 0x19ac33e83a70c9a 0x6f4103408f804e 0x884135808901d2 0x36c312803d026a)))))))) (q (q (q (q (q (q (q (w 0x23c06f80c90186 0x197c01f8157002e 0x19f418085f5075a 0x24ba047c0270cd6) (w 0x1443358071039a 0x1872038c64d02ae 0xe6c2918071064a 0x18c400180090c9e)) (q (w 0x9c0478391015a 0x1c600b803f001e 0xe42024c0490835 0xfc04780710186) (w 0x18fc013866b001e 0x32c203403f804e 0x88431280c900e3 0x245c013800f0c7e))) (q (q (w 0x5c08985d30322 0x23e32f849f0cb2 0x26e24f86f70681 0xaa415682c306ed) (w 0x23c32d845f0f42 0x113c1a68003001e 0x44c2f086610136 0x9c31880170cbe)) (q (w 0x117c0e9855e811f 0x170c20f865b02ca 0xfc0478395061a 0x113c24f864d069a) (w 0x198432f85e10136 0x5c32c81130ba6 0x22047c0270c62 0x11143d082e5018e)))) (q (q (q (w 0x9c32681570006 0x32e44a863e8137 0x714056807100ad 0x3c31f806f064a) (w 0x148c00b864f0c62 0x119c30e80270736 0xe84153859c80af 0xc6c1e5831d06ae)) (q (w 0xce431f82930632 0x15c04d844f089a 0xd3406a836b0842 0x44c2e985bf0cbe) (w 0x5c0c880270cb2 0xfac28640578cb6 0xdba038c34d002a 0xeac33e872708b2))) (q (q (w 0x23c0388057074e 0x64400b802702ae 0x1c606180f680af 0x196c1e580a10899) (w 0xb94184844f08ae 0x19f432f83830b7e 0x19340288659072a 0x43c076408f804e)) (q (w 0xe4416182cf0137 0x4401f800f011e 0x1c40048051002e 0x15c0ab80030322) (w 0x1872047c0270c9a 0x6f40e6805b086e 0x14406b808500fe 0x286014807e810b))))) (q (q (q (q (w 0x189404281350112 0x24028808f0192 0xfc001864d0cb2 0x5c008802702ae) (w 0x15e0c8805700e2 0x32410c81850c49 0xb3423184d1015a 0xaa40158377013a)) (q (w 0x3c008802104ba 0xeb432681570006 0x15d2010c0270cd6 0x61410c820f1166) (w 0x118c05680c90c4a 0x23e1d68003001e 0xcfc43088990691 0x3c04780c30146))) (q (q (w 0xeb432681570006 0x15c31880270cd6 0xa2401e408f802e 0x3240428624807b) (w 0x1fc0448076810b 0x2141c882c3059e 0x1c40048051007a 0x3c010808f091e)) (q (w 0x19340ab80170006 0x19ac1d686590c62 0x8602b8027007e 0x197c1ca82190711) (w 0x9c030863e807b 0x15e33088670c4a 0x9cc037815d0451 0x178c0de81a304ea)))) (q (q (q (w 0x1ec04087430972 0x127c01e80570c3a 0x31c1ca83ad0cbe 0x193c33080550022) (w 0xc39382af0c62 0x1c06a803f002e 0x3c010833f0186 0x1ec47b403d87ba)) (q (w 0xc10186250d96 0x264318835304d6 0x15409a813d01e2 0xfc0c382af007a) (w 0x8419f80c3000e 0x9c32680a3001e 0x198201ec02702ae 0x5f420440578302))) (q (q (w 0x1894064823509a2 0xf431880570406 0x441d9872707ba 0x55c010800f002e) (w 0x9cc3278101004e 0xecc39386610c62 0x8400780170022 0x9c31f802702ae)) (q (w 0x186013863e80af 0x4f41c680a705f1 0x80c03a826b015a 0x18940308101001e) (w 0xf400480510c62 0x15c32681570006 0x18601380170c9e 0x18401380430c99)))))) (q (q (q (q (q (w 0x4d4020804880c3 0xf400480510042 0x9c32681570006 0x106a020c06100ae) (w 0x35c03f8047008a 0x240288021007e 0x1843268003007a 0x10601381570082)) (q (w 0xfc02080290135 0xc01e800900a2 0x10601381570c9a 0x6e409e808901c5) (w 0x178a024c64d02ae 0x1c9c33080110dee 0xeac01f804907ba 0xeb432f80170c62))) (q (q (w 0xc01e800900a2 0x9c020864d02ae 0x1c9c36886608093 0x1da02bc15707ba) (w 0x1b3c02b830908b2 0x19340ab80510a72 0x11c02280890836 0xabc00b8021007e)) (q (w 0xeb432f83a70756 0x104001803d0012 0x284024826b004e 0x55c326800900a2) (w 0xfc0018027007a 0x2200bc0270cd6 0x58426b8019092a 0x5c23081570c62)))) (q (q (q (w 0xda00bc003004e 0x2401582d1008e 0xd2c39e80dd0fde 0x3c086822d01fa) (w 0x19340ab866b0006 0x4e200cc017004e 0x5c08480510022 0x41405180248043)) (q (w 0x5c0018009053a 0x9601381570cd6 0x55c01281090ac9 0x201bc027002e) (w 0x157429f820b0166 0xe2c0cf8193056e 0x57c21b846b00ba 0x106c30e805b0cb2))) (q (q (w 0x14401781d7009e 0x72a017c64d02ae 0x1a8c37980ad01b2 0xabc2bb807f0c3a) (w 0x77401782e5008e 0x198426a8029006e 0x90400780210506 0x14400c864f0cd6)) (q (w 0xd64312819b0c9a 0x9c0ab80250212 0x441304021802e 0x643358021014e) (w 0x9c0ab8025002e 0x660fa82668023 0x324402802d0641 0xa400b81390032))))) (q (q (q (q (w 0x32401680ae8033 0x9c33581570c9a 0x215c31f40218022 0x197c01083950e86) (w 0x4240038011075a 0x5c14186610cd6 0x42010c02702ae 0x55c08480070916)) (q (w 0x19340218017004e 0x6401080270cd6 0x4243268011000e 0x9c00b866b02ae) (w 0xcda003c0170336 0x4d4014809102fe 0x2408280c30146 0x19ac00b8003000e))) (q (q (w 0x1e013864d02ae 0x14402a81710011 0x19ac0ab864d000e 0x94a001c003004e) (w 0x145c034818f0402 0x86c147815900ce 0xb82003c6c90526 0xffa000c0010afe)) (q (w 0x114c3354011801e 0x5e00788af072a 0xb7a00cc4010e35 0x14ac105802183ba) (w 0x544230402582be 0x197c09484d30cc2 0x192c335801d0c4a 0x1862013c00f002e)))) (q (q (q (w 0xc2c02c402d87de 0xd841bf802f8736 0x5c33582130332 0x3c32580b1004e) (w 0x8bc312865f0446 0x16540958370802f 0x1842013c5d50a3e 0x5e33581d1002e)) (q (w 0x5a01bc6790c9d 0x734049403d819e 0x5c0098173007a 0x19840258176807b) (w 0xe641cb84cf021a 0x154c01381dd0c62 0x189429780bd06c6 0x46c326863f007a))) (q (q (w 0xe0c2f0838f02ae 0xedc325838b0aba 0x9e32f800f07fe 0x4c097805f02a9) (w 0x15741cd8523002e 0x3c32580bd0716 0x1064118016807f 0xe541b682b10751)) (q (w 0x4c01e86250082 0x3c326864b002e 0x23f43184027804e 0xba426984db0cc2) (w 0x5c0098157004e 0x2540bc85ce804f 0x14c41a856305a6 0x143c049813b00e6))))))) (q (q (q (q (q (q (w 0x5c281819709da 0xf3201ec1d30bf2 0x6ec1434041817a 0x168c02988d7079e) (w 0x5a021c5f9002e 0x29400b404581d6 0x4c1ff864d0086 0x3c013834d002e)) (q (w 0x18c447e81568087 0xba426984db0cc2 0x12a2023c0170026 0xbc4022803d0a5e) (w 0x19341a680170026 0x10c31280bd07fe 0xf6007864b004e 0x1894023803f0c7d))) (q (q (w 0x23f4138403f8086 0xd3400b8013007a 0x3c1ff8157004e 0xe2c2ae803f0c62) (w 0x241c00b4027808e 0x9e00b8013004e 0x2a201ec20d002d 0xfe1d2850303a6)) (q (w 0x7a021c3ef09e9 0x5a4013800f0502 0x2200fc0170026 0x5c00981cd0b8a) (w 0x235c3b480c10c9a 0x1892022c0170026 0x115401f4047817a 0x4400b8013004e)))) (q (q (q (w 0x13bc21d81a6807f 0x6a418a4049804e 0x45c2b685e9052e 0x176c2e98047056a) (w 0x197c312852f0ce6 0x12740df863f0cb2 0x9ac16d80490086 0x41c051813707b2)) (q (w 0x24198815707de 0x73402685c50cb6 0x4c281864d007e 0x3c3258011002e) (w 0xfe0138045003e 0x164422381631071 0xe5c19d81550412 0x78c291855d037a))) (q (q (w 0xe2c074802f03b6 0x11c15a83630736 0x1894297837f04e6 0x18fc31886590cbe) (w 0x9c022803f0cc2 0x441db80170026 0xbe00f800f0c96 0x5c00981cd0815)) (q (w 0x3ba01fc02f0c9a 0x8f42e280090146 0xe540e6804d0052 0x11c24481570c9a) (w 0xbc01a803f0cb2 0x3c32580170026 0x1340f7400f803e 0x193428181cd032a))))) (q (q (q (q (w 0x3c0138157021a 0xf400880170026 0x1e62008c8b5001f 0x3c3c44013801e) (w 0x7e28c8540802f 0x8ca013c0110c39 0x117c115402f8046 0x76c0a2816a807b)) (q (w 0x182c1eb832d05b6 0x3c4079861907de 0x1aa201fc00f056a 0x200cc03d0032) (w 0x110c18a82ed0072 0xf617d87068073 0x3ec1f180bb0061 0x162429183bb056a))) (q (q (w 0xc61cd85a50b32 0x197c00b865908c2 0x10e32780030c96 0xad41c787230031) (w 0x6401e86f28033 0x1934001864b002a 0xf0c394833c802b 0x12241cc87528033)) (q (w 0x5ac0a1806b00ca 0xf6001864b078a 0x1f940ed83990fc5 0xf841ef803d0772) (w 0x1694291859901f6 0xc32582b50736 0x11422f8018808b 0x19841398447031a)))) (q (q (q (w 0xe0c2f0864f002a 0xe7a00ac39b0b4a 0xf0c19782dd0b02 0x16941c185d308ea) (w 0x14ec2e585b30736 0x16041dc87e48033 0x16cc00c82ef007a 0xe6c2d285990b12)) (q (w 0x66001864b056a 0x1e4250858101fd 0x16cc00c8273008a 0x196c210868b080a) (w 0xc32582b5002a 0xe0c2f085bf0c9e 0x113200ac38f0e46 0x1a041e584e10526))) (q (q (w 0x196402180148033 0x197c3188161002e 0xe6407f4015806e 0x6201ec0030c96) (w 0x1e41c283e506aa 0xe0c2e985bf007a 0xfc32540198842 0xbb4099403f8006)) (q (w 0x110c0b58399072e 0xc32580190912 0xfc330839b0b12 0x5340a9813f0282) (w 0x6632f8659076e 0x1f425781250521 0xdd402d832d0106 0x148c001864b028e)))))) (q (q (q (q (q (w 0x39201fc00f0b32 0x8c434983d70242 0x5ac312831705b6 0x2b40a180bd0886) (w 0x162401481d9007e 0x19340ab866b0736 0x53401686310032 0x5c32c82b5002a)) (q (w 0xa600780030c96 0x70c23f8319023d 0x51c24c837500ca 0x174c2df80030c96) (w 0xe6c2cc85230706 0xbc004403d807a 0xb6c1da884507a6 0xf4056814302d6))) (q (q (w 0x19340ab866b1122 0x1a2c210814d005a 0x196415a838f0e46 0xbe00780030c96) (w 0xf62c085b30809 0xf4c16d830f0632 0x16242448375065a 0x1c8c345839b0b32)) (q (w 0xc32582b5071e 0xf4096403f801e 0xfc0a184430632 0x196c3458401005e) (w 0x174c32582b50052 0xe6c2cc85890706 0x1964001838f0e46 0x5c31880190cbe)))) (q (q (q (w 0x198400a814d005a 0x1941cc81c28053 0x51c244849906ea 0x201c0b5402f856a) (w 0xbcc227802f0286 0xd3424f85e30682 0xe0c2f080030c96 0x19641cd85990a46)) (q (w 0x146c155402f831a 0x12641ba8065011a 0xf62cc8523028e 0x5ac176803b0001) (w 0x50c05d80b50886 0x192c15a802f007a 0x19641cd85890006 0xa41398447083a))) (q (q (w 0xedc318865f0032 0x1bca000c017002a 0x6622a84a7074a 0x16442c285950ac1) (w 0x50407c88390072 0xc32582b5027e 0x104406284388053 0x5fc30e80ed00de)) (q (w 0x12bc23d81bd039a 0xdcc1ba8395065a 0xad4326866b0046 0x3c001864b0cb2) (w 0x187402f8082805f 0x14c40a3847100b6 0x19ac011802f0b36 0x176434040238c9a))))) (q (q (q (q (w 0xb6c27c8189093a 0xcb425783d30246 0xbe00780030c96 0x148427a844f0195) (w 0x1f942d58597093a 0x201430e8395005e 0x50c0238473116a 0x24326866b015a)) (q (w 0xad40ab83f51122 0xbe00780030c96 0x16fc27a849d023d 0x16142f4844f0baa) (w 0x47a01cc30f06fa 0x14842e983390d1a 0xcb41ba85970b26 0xc5c01c82db07a6))) (q (q (w 0xad4014802f0046 0x19641db80030c96 0x2400586310cbe 0x196c33983f51122) (w 0x55c0a6802d0032 0x4230837f0c9a 0x18fc0078017002a 0x2e00787948003)) (q (w 0x14b200ac2c5055d 0x6608c8147049a 0x5040af86af08d5 0xb04001864b017a) (w 0xe3c28f80110c3a 0x192c05e80170cb2 0x8e00e86250006 0x156c14282370425)))) (q (q (q (w 0x49c30e402d91f2 0x93c12886590022 0x192c05e80170282 0x8c00e86250006) (w 0xb4483832a8023 0x1bc00c402d86fe 0x44016861d0872 0x192c31280bd0046)) (q (w 0x18c400b801d0006 0x6600783d68023 0x1c2a011c00f07b5 0x3c42d402d801e) (w 0xe60078860805f 0x204a01dc00f0761 0x3c305403d801e 0x10e0078110807f))) (q (q (w 0x1ea007c00f013d 0xc3254045834a 0x60088000808f 0x144a003c0b7000d) (w 0x21c00f4049817e 0xcc00681a10326 0x1a4443b82050412 0x100a006c15f086e)) (q (w 0x18cc0f2826f04da 0x7e0e2819d001a 0x12e129818f0805 0x672026c0110c7d) (w 0x145a006c1c5001a 0x2dc0c7820b0092 0x3410d863103ca 0x57c21b86910066))))))))) (q (q (q (q (q (q (w 0x360e28001006a 0x7c147821b0095 0x12dc006863303ca 0x11c26f8001006a) (w 0x9e40038876801b 0x7fc026800d0c6a 0x157436483830ad2 0xe3c2e4838b0a4a)) (q (w 0x11c0008035004e 0xe3c391852a800f 0x100401a8659008e 0x1c00081ff05aa) (w 0x6340684007804e 0x19840a7863f01ea 0x1c008863103ca 0x57c020400d869a))) (q (q (w 0x157402386590c62 0x401a800d0716 0xf940058014801b 0xd041a2845107ba) (w 0x2e1db849d068e 0x107410581630051 0xd44005825703ba 0x2f41b681db065a)) (q (w 0xedc31f82730cb6 0xe2c2ae83830bc2 0xad40ab811b0cc2 0xe8a005c0470cb2) (w 0x146c206859f0846 0x1264010832f00ca 0x3ec1b681db05ee 0x196c05e8037036e)))) (q (q (q (w 0xad4005864f0c7e 0x18c4330866b01aa 0x1c25b80110cb2 0x14942988047001a) (w 0xe6c2d285990716 0x401a838f0e46 0x1812003c0170026 0xc9a005c66707d2)) (q (w 0xfc09b835f0146 0x42c011400d87de 0x76c327832d05ce 0x101c00480ad07c6) (w 0xad40ab80070c4a 0x4432c839b0b32 0x1892004c035008e 0x16da00ac0070ed2))) (q (q (w 0x2448080c102f6 0x19ac11a8157002a 0x400386250022 0xef4011864e8013) (w 0x1984139841d01e2 0x76c1ca832d085a 0x84405681dd0912 0xad43358235042a)) (q (w 0x6ba00ac2db008e 0x5200fc1c500de 0x13435e801f02b6 0x1afc2c380270012) (w 0x443188659073a 0xd40038625008e 0x4c32d80170002 0x2003c19b0003))))) (q (q (q (q (w 0x9fc0004009821a 0x5614180008023 0x200fc2690001 0xda4000402190a6) (w 0xa601680008047 0x2016c7cf0001 0xec0004033884e 0xde0218000806b)) (q (w 0x201dc46d0001 0x131c000403f8892 0x10e3d180008083 0x2024c48b0001) (w 0x6c000404b82a2 0x61b080008037 0x6c413c83c10549 0x25c1ce86bf00de))) (q (q (w 0xe412d864a809b 0xec021803308fa 0x1340ea80050022 0x10c1094011831a) (w 0x12c026884b03ea 0x84a019c027031a 0x13442580330022 0x46025818d004e)) (q (w 0x63401382950099 0x84a008c0110096 0x2a019c84b0082 0xa41c083dd0bc6) (w 0x8fa005c06f0cb6 0x16242e4800b0296 0x2e30c839b071e 0x14d43f381c70489)))) (q (q (q (w 0x2c26985510c0a 0xe4325803300de 0x140ee847d012a 0x104024801f04d6) (w 0x440168027007e 0x1cac21a802e8017 0xa6014840f099a 0xccc24e87710155)) (q (w 0x16242cc832300da 0x1bc01482e90736 0x8e401c864b052a 0x140ee847d012a) (w 0x2c01f8049003e 0x702005c0270022 0x57c235843100c6 0x7e0c6801e8023))) (q (q (w 0x7740f381e10022 0x147c320815f0416 0x9a008c0bd071e 0x77400f40298872) (w 0x44014820b0356 0x1afc3128047017a 0x9c1c7851f073a 0x32008c00b0cb6)) (q (w 0xc0ab866b002a 0xba42698661001b 0x2e009800b0022 0x55a008c02506e9) (w 0x3600680158012 0x186432f811d08e1 0x148c2f082950cc2 0x924269839b0706)))))) (q (q (q (q (w 0x12c02380bd0cc2 0x2c01386250012 0xba4160401f802e 0x189405e801f004b) (w 0x2c0788027008e 0x54012401f802e 0x9c0238625017a 0x7c00b800b01e2)) (q (w 0x2b41ca80b88017 0xc41f183bb0cbe 0x7432c866b0c9e 0x11c174839b0b32) (w 0x114098807e802b 0xf400280350056 0xb6c00c800f006e 0x134c069816b062e))) (q (q (w 0x55c33586610012 0x1bc02382b50006 0x5c32c8027001a 0x54005801d0c9a) (w 0x84a001c00b002e 0x42002c66b0002 0x196a004c5950e46 0x147c004400b8026)) (q (w 0x1bc15a81af0a8e 0x2f40e28027008e 0x18fc21c8625008e 0x2c01380170cb2) (w 0x2e04580048013 0x1c00586890045 0x2400180210036 0x14425800382ae)))) (w 0x9240008002800b 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h84 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1343,Z2488,Z3912⟩,⟨(R Z403 u80 80),Z1530,Z2922,(R Z403 u80 80)⟩,⟨(R u15 Z634 15),(R u98 Z1944 98),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63),(R u15 Z634 15)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2205,Z3668,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z139,Z1401,Z2652,Z4035⟩,⟨Z459,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2977,Z459⟩,⟨Z702,Z2053,Z3335,Z702⟩,⟨(R u18 Z1081 18),(R Z2245 u48 48),Z3735,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1447,(R u117 Z2739 117),Z4073⟩,⟨Z541,(R (R Z1794 u97 97) u103 103),(R Z3096 u59 59),Z541⟩,⟨(R u16 (R u15 Z726 15) 16),Z2102,Z3524,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1186,(R Z2299 u47 47),Z3829,Z1186⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1495 u95 95) u125 125),(R u127 Z2837 127),(R (R Z4140 u48 48) u112 112)⟩,⟨Z601,(R (R Z1877 u33 33) u53 53),Z3194,Z601⟩,⟨Z936,(R u98 Z2154 98),Z3591,Z936⟩,⟨Z1239,Z2337,Z3873,Z1239⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3923⟩,⟨(R u1 Z423 1),(R (R Z1548 u86 86) u90 90),(R Z2935 u59 59),(R u1 Z423 1)⟩,⟨Z652,Z1955,(R u63 Z3266 63),Z652⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2214,Z3686,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1415 u20 20),Z2679,Z4046⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1735 98),Z2992,(R (R Z509 u66 66) u90 90)⟩,⟨Z707,(R (R Z2061 u103 103) u112 112),Z3445,Z707⟩,⟨Z1135,Z2257,Z3745,Z1135⟩⟩,⟨⟨(R u65 Z237 65),Z1457,(R (R u117 Z2750 117) u125 125),Z4114⟩,⟨Z548,(R u98 Z1826 98),Z3117,Z548⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z2111 u97 97),Z3540,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1202,Z2307,Z3837,Z1202⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),(R u127 Z2850 127),Z4163⟩,⟨(R Z614 u80 80),(R (R Z1900 u97 97) u103 103),Z3200,(R Z614 u80 80)⟩,⟨(R u84 Z950 84),(R u98 Z2163 98),Z3614,(R u84 Z950 84)⟩,⟨(R Z1260 u17 17),Z2362,Z3881,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u65 Z440 65),(R u16 Z1620 16),Z2948,(R u65 Z440 65)⟩,⟨Z664,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3273 63),Z664⟩,⟨Z1037,(R Z2221 u123 123),Z3706,Z1037⟩⟩,⟨⟨(R u1 Z205 1),(R u84 Z1428 84),(R u84 Z2691 84),(R (R Z4056 u48 48) u112 112)⟩,⟨Z522,Z1746,(R (R Z3015 u90 90) u114 114),Z522⟩,⟨Z717,Z2067,Z3467,Z717⟩,⟨(R (R Z1155 u31 31) u55 55),Z2269,Z3771,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1467,Z2767,Z4127⟩,⟨(R Z561 u79 79),(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R Z561 u79 79)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u34 Z2119 34),Z3566,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1216,Z2320,Z3854,Z1216⟩⟩,⟨⟨Z329,Z1503,(R Z2906 u128 128),Z329⟩,⟨Z618,(R u34 Z1916 34),Z3222,Z618⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3632,Z960⟩,⟨Z1280,Z2374,Z3885,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,(R Z2644 u123 123),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u65 Z449 65),(R (R Z1653 u80 80) u95 95),(R (R Z2961 u123 123) u125 125),(R u65 Z449 65)⟩,⟨(R Z670 u79 79),(R u39 Z2014 39),Z3325,(R Z670 u79 79)⟩,⟨(R u117 Z1065 117),Z2231,Z3722,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u84 Z1438 84),(R u117 Z2730 117),Z4063⟩,⟨(R u15 Z529 15),(R Z1770 u33 33),Z3087,(R u15 Z529 15)⟩,⟨(R Z721 u80 80),(R Z2088 u33 33),Z3493,(R Z721 u80 80)⟩,⟨(R Z1180 u95 95),Z2281,Z3791,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1473 u31 31),(R u117 Z2787 117),(R (R Z4135 u48 48) u112 112)⟩,⟨Z594,Z1850,(R u63 Z3136 63),Z594⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u98 Z2145 98),Z3577,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u84 Z1227 84),(R Z2327 u125 125),Z3863,(R u84 Z1227 84)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1513,(R Z2910 u128 128),(R (R Z351 u79 79) u103 103)⟩,⟨(R u15 Z630 15),(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),(R u15 Z630 15)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2198,Z3641,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1303 18),(R Z2378 u112 112),Z3902,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1349,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3916⟩,⟨(R Z404 u80 80),Z1536,Z2932,(R Z404 u80 80)⟩,⟨Z643,(R u98 Z1948 98),(R u127 Z3260 127),Z643⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2207,Z3680,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z172,Z1404,Z2653,Z4040⟩,⟨Z486,(R (R Z1658 u80 80) u128 128),Z2978,Z486⟩,⟨Z703,Z2056,Z3337,Z703⟩,⟨(R u18 Z1094 18),(R Z2249 u48 48),Z3737,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1453,(R u117 Z2742 117),Z4075⟩,⟨Z542,(R (R Z1795 u97 97) u103 103),Z3111,Z542⟩,⟨(R u16 (R u15 Z729 15) 16),Z2103,Z3536,(R u16 (R u15 Z729 15) 16)⟩,⟨Z1190,(R Z2300 u47 47),Z3830,Z1190⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1496 u95 95) u125 125),(R u127 Z2841 127),Z4154⟩,⟨Z606,(R u117 Z1886 117),Z3195,Z606⟩,⟨Z937,(R u98 Z2157 98),Z3596,Z937⟩,⟨Z1247,Z2339,Z3874,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1367 u31 31) u59 59),Z2594,Z3924⟩,⟨(R u1 Z424 1),(R (R Z1552 u86 86) u90 90),(R Z2938 u59 59),(R u1 Z424 1)⟩,⟨Z653,(R u39 Z1959 39),(R u63 Z3268 63),Z653⟩,⟨(R u84 Z1021 84),(R Z2217 u123 123),Z3688,(R u84 Z1021 84)⟩⟩,⟨⟨Z185,(R u84 Z1425 84),(R u84 Z2680 84),Z4048⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1736 98),Z2994,(R (R Z510 u66 66) u90 90)⟩,⟨Z714,(R (R Z2062 u103 103) u112 112),Z3449,Z714⟩,⟨(R (R Z1151 u31 31) u55 55),Z2258,Z3756,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1464,(R (R u117 Z2751 117) u125 125),(R (R Z4115 u48 48) u112 112)⟩,⟨Z554,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z554⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z2112 u97 97),Z3542,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u84 Z1213 84),Z2309,Z3847,(R u84 Z1213 84)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1500,(R Z2880 u55 55),Z4164⟩,⟨Z615,Z1905,Z3201,Z615⟩,⟨(R u84 Z951 84),Z2170,Z3617,(R u84 Z951 84)⟩,⟨Z1273,Z2363,Z3882,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R u65 Z443 65),(R u16 Z1623 16),Z2958,(R u65 Z443 65)⟩,⟨(R Z666 u79 79),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3317,(R Z666 u79 79)⟩,⟨(R (R Z1048 u17 17) u53 53),(R Z2222 u123 123),Z3716,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u1 Z206 1),(R u84 Z1429 84),(R u84 Z2692 84),Z4059⟩,⟨(R u15 Z524 15),(R u39 Z1752 39),(R (R Z3016 u90 90) u114 114),(R u15 Z524 15)⟩,⟨(R Z718 u80 80),Z2076,Z3472,(R Z718 u80 80)⟩,⟨(R Z1176 u95 95),(R Z2271 u112 112),Z3773,(R Z1176 u95 95)⟩⟩,⟨⟨Z282,(R Z1469 u31 31),Z2768,Z4129⟩,⟨(R Z564 u79 79),(R u98 Z1837 98),(R u63 Z3125 63),(R Z564 u79 79)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u34 Z2125 34),Z3572,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1218,(R Z2323 u125 125),Z3858,Z1218⟩⟩,⟨⟨Z332,Z1504,(R Z2907 u128 128),Z332⟩,⟨(R u15 Z621 15),(R u34 Z1922 34),Z3223,(R u15 Z621 15)⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3633,Z961⟩,⟨(R (R Z1282 u81 81) u90 90),Z2375,Z3886,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1395,(R Z2645 u123 123),Z4019⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R u65 Z450 65)⟩,⟨Z671,(R u39 Z2017 39),Z3327,Z671⟩,⟨(R u117 Z1069 117),Z2233,Z3724,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1439,(R u117 Z2732 117),Z4064⟩,⟨(R u15 Z530 15),Z1780,(R Z3092 u59 59),(R u15 Z530 15)⟩,⟨Z722,(R Z2089 u33 33),Z3495,Z722⟩,⟨(R Z1181 u95 95),Z2283,Z3792,(R Z1181 u95 95)⟩⟩,⟨⟨Z300,Z1478,Z2793,(R (R Z4137 u48 48) u112 112)⟩,⟨Z595,Z1852,(R u63 Z3137 63),Z595⟩,⟨Z917,(R u98 Z2148 98),Z3578,Z917⟩,⟨Z1228,(R Z2328 u125 125),Z3864,Z1228⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1515,(R Z2911 u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z631 15),(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R u15 Z631 15)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2200,Z3649,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1306 18),(R Z2379 u112 112),Z3903,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3917⟩,⟨(R Z405 u80 80),Z1542,(R Z2933 u59 59),(R Z405 u80 80)⟩,⟨Z650,(R u98 Z1949 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z650⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2209,Z3683,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1407,Z2664,(R (R Z4041 u48 48) u112 112)⟩,⟨Z489,(R u34 Z1719 34),(R Z2990 u50 50),Z489⟩,⟨Z705,(R (R Z2058 u103 103) u112 112),Z3339,Z705⟩,⟨Z1129,Z2252,Z3739,Z1129⟩⟩,⟨⟨(R u65 Z232 65),Z1455,(R (R u117 Z2747 117) u125 125),Z4077⟩,⟨Z546,Z1799,Z3112,Z546⟩,⟨(R u15 Z735 15),Z2106,Z3538,(R u15 Z735 15)⟩,⟨Z1191,(R Z2302 u47 47),Z3832,Z1191⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1497 u95 95) u125 125),(R u127 (R u117 Z2843 117) 127),Z4156⟩,⟨(R Z612 u80 80),(R u117 Z1888 117),Z3198,(R Z612 u80 80)⟩,⟨(R u84 Z948 84),(R u98 Z2160 98),Z3602,(R u84 Z948 84)⟩,⟨Z1248,(R Z2351 u48 48),Z3875,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1370,(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨(R u1 Z426 1),Z1606,Z2946,(R u1 Z426 1)⟩,⟨Z654,(R u39 Z1971 39),(R u63 Z3269 63),Z654⟩,⟨Z1023,(R Z2219 u123 123),Z3690,Z1023⟩⟩,⟨⟨(R u84 Z186 84),Z1426,(R u84 Z2682 84),Z4050⟩,⟨Z512,(R u98 Z1739 98),Z2997,Z512⟩,⟨Z715,Z2064,Z3464,Z715⟩,⟨(R (R Z1153 u31 31) u55 55),Z2259,Z3763,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1465,(R (R u117 Z2752 117) u125 125),Z4120⟩,⟨Z558,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z558⟩,⟨(R u16 (R u15 Z780 15) 16),(R Z2114 u97 97),Z3543,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u84 Z1214 84),Z2313,Z3848,(R u84 Z1214 84)⟩⟩,⟨⟨(R u39 Z319 39),Z1501,(R Z2881 u55 55),Z4166⟩,⟨(R Z616 u80 80),(R u34 Z1906 34),Z3220,(R Z616 u80 80)⟩,⟨(R u84 Z952 84),Z2185,Z3619,(R u84 Z952 84)⟩,⟨Z1274,Z2364,Z3883,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1392 u95 95) u123 123),(R Z2641 u123 123),Z3936⟩,⟨(R u65 Z446 65),(R u16 Z1625 16),(R (R Z2959 u123 123) u125 125),(R u65 Z446 65)⟩,⟨(R Z667 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3318,(R Z667 u79 79)⟩,⟨Z1063,Z2223,Z3719,Z1063⟩⟩,⟨⟨(R u1 Z207 1),Z1430,(R u84 Z2693 84),Z4061⟩,⟨(R u15 Z525 15),(R u39 Z1763 39),(R (R Z3017 u90 90) u114 114),(R u15 Z525 15)⟩,⟨(R Z719 u80 80),Z2077,Z3488,(R Z719 u80 80)⟩,⟨(R Z1177 u95 95),(R Z2275 u112 112),Z3787,(R Z1177 u95 95)⟩⟩,⟨⟨Z288,(R Z1470 u31 31),(R u117 Z2781 117),Z4131⟩,⟨Z565,(R u98 Z1839 98),(R u63 Z3127 63),Z565⟩,⟨(R u16 Z794 16),(R u34 Z2128 34),Z3574,(R u16 Z794 16)⟩,⟨(R u84 Z1225 84),(R Z2325 u125 125),Z3860,(R u84 Z1225 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1507,Z2908,(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z622 15),(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),(R u15 Z622 15)⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3635,Z963⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2376 u112 112),Z3900,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1398,(R Z2646 u123 123),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u65 Z452 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2965,(R u65 Z452 65)⟩,⟨(R u16 Z674 16),(R u39 Z2021 39),Z3328,(R u16 Z674 16)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2239,Z3726,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1440 84),(R u117 Z2733 117),Z4069⟩,⟨(R u15 Z531 15),Z1781,(R Z3093 u59 59),(R u15 Z531 15)⟩,⟨(R Z723 u80 80),Z2093,Z3496,(R Z723 u80 80)⟩,⟨Z1182,Z2294,Z3823,Z1182⟩⟩,⟨⟨(R u15 Z308 15),Z1479,(R (R Z2805 u86 86) u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨Z599,(R u39 Z1854 39),(R u63 Z3140 63),Z599⟩,⟨Z934,(R u98 Z2151 98),Z3579,Z934⟩,⟨Z1235,Z2329,Z3866,Z1235⟩⟩,⟨⟨(R Z400 u80 80),Z1525,Z2912,(R Z400 u80 80)⟩,⟨(R u15 Z632 15),(R u98 Z1942 98),(R Z3228 u125 125),(R u15 Z632 15)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2201,Z3651,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1311,(R u127 Z2420 127),Z3908,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),(R u117 Z2525 117),Z3918⟩,⟨(R u1 Z420 1),(R (R Z1547 u86 86) u90 90),(R Z2934 u59 59),(R u1 Z420 1)⟩,⟨Z651,(R u98 Z1950 98),(R u63 Z3265 63),Z651⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2211,Z3684,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1413,Z2678,Z4044⟩,⟨Z498,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2991 u50 50),Z498⟩,⟨Z706,(R (R Z2059 u103 103) u112 112),Z3341,Z706⟩,⟨Z1130,Z2253,Z3741,Z1130⟩⟩,⟨⟨(R u65 Z233 65),Z1456,(R (R u117 Z2748 117) u125 125),Z4078⟩,⟨Z547,(R u34 Z1800 34),Z3113,Z547⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2109,Z3539,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1192,Z2303,Z3835,Z1192⟩⟩,⟨⟨(R u39 Z316 39),(R Z1498 u125 125),(R u127 (R u117 Z2847 117) 127),Z4157⟩,⟨(R Z613 u80 80),(R u117 Z1898 117),Z3199,(R Z613 u80 80)⟩,⟨(R u84 Z949 84),(R u98 Z2161 98),Z3613,(R u84 Z949 84)⟩,⟨Z1251,Z2361,Z3880,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1381,(R (R Z2616 u55 55) u59 59),Z3930⟩,⟨(R u65 Z437 65),(R u16 Z1618 16),Z2947,(R u65 Z437 65)⟩,⟨Z663,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3271 63),Z663⟩,⟨Z1025,(R Z2220 u123 123),Z3697,Z1025⟩⟩,⟨⟨Z194,Z1427,(R u84 Z2683 84),Z4055⟩,⟨(R u15 Z518 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3003,(R u15 Z518 15)⟩,⟨Z716,Z2065,Z3465,Z716⟩,⟨(R (R Z1154 u31 31) u55 55),Z2265,Z3765,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1466,Z2753,(R (R Z4124 u48 48) u112 112)⟩,⟨(R Z559 u79 79),(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R Z559 u79 79)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z2115 u97 97),Z3560,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u84 Z1215 84),Z2317,Z3849,(R u84 Z1215 84)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1502,(R Z2884 u55 55),Z4167⟩,⟨(R Z617 u80 80),(R u34 Z1910 34),Z3221,(R Z617 u80 80)⟩,⟨(R u84 Z953 84),(R (R Z2191 u47 47) u59 59),Z3620,(R u84 Z953 84)⟩,⟨Z1277,Z2365,Z3884,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1393 u95 95) u123 123),(R Z2642 u123 123),Z3938⟩,⟨(R u65 Z447 65),(R Z1628 u31 31),(R (R Z2960 u123 123) u125 125),(R u65 Z447 65)⟩,⟨(R Z668 u79 79),Z2011,Z3321,(R Z668 u79 79)⟩,⟨(R u117 Z1064 117),Z2226,Z3721,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z211 1),(R u84 Z1437 84),(R u117 Z2729 117),Z4062⟩,⟨Z528,(R u39 Z1765 39),Z3071,Z528⟩,⟨(R Z720 u80 80),Z2080,Z3489,(R Z720 u80 80)⟩,⟨(R Z1179 u95 95),Z2276,Z3789,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1471 u31 31),(R u117 Z2782 117),Z4132⟩,⟨Z593,(R u98 Z1840 98),(R u63 Z3128 63),Z593⟩,⟨(R (R u16 Z803 16) u48 48),(R u34 Z2131 34),Z3575,(R (R u16 Z803 16) u48 48)⟩,⟨(R u84 Z1226 84),(R Z2326 u125 125),Z3861,(R u84 Z1226 84)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1509,(R Z2909 u128 128),(R (R Z350 u79 79) u103 103)⟩,⟨Z628,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z628⟩,⟨(R u84 (R u82 Z997 82) 84),Z2197,Z3639,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2377 u112 112),Z3901,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1400,Z2647,Z4034⟩,⟨Z455,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2966,Z455⟩,⟨(R u16 Z675 16),(R Z2037 u48 48),Z3333,(R u16 Z675 16)⟩,⟨(R u18 Z1077 18),Z2243,Z3732,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1443 u90 90),(R u117 Z2736 117),(R (R Z4070 u48 48) u112 112)⟩,⟨Z532,Z1792,(R Z3094 u59 59),Z532⟩,⟨(R u16 (R u15 Z725 15) 16),Z2094,Z3521,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1184,(R Z2297 u47 47),Z3826,Z1184⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1490,(R u127 (R u117 Z2834 117) 127),(R (R Z4139 u48 48) u112 112)⟩,⟨Z600,(R u39 Z1867 39),Z3177,Z600⟩,⟨Z935,(R u98 Z2152 98),Z3582,Z935⟩,⟨Z1236,Z2335,Z3868,Z1236⟩⟩,⟨⟨(R Z401 u80 80),Z1529,Z2920,(R Z401 u80 80)⟩,⟨(R u15 Z633 15),(R u98 Z1943 98),(R u63 Z3232 63),(R u15 Z633 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2203,Z3665,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1341,(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3909 u48 48) u112 112),Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
