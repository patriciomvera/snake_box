import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2253604 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 868387) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1335331) (lf 7315628109) (lf 16443416757)) (node (node (lf 17043571204103) (lf 868442) (lf 17043571204103) (lf 17043571204103)) (lf 95669055742114) (lf 6241820755) (lf 3440943)) (node (lf 7748434236364146507923) (lf 7717937171) (lf 12765570287955624935450) (lf 3408231)) (node (lf 6107144219) (lf 1745097) (lf 66527500755017) (lf 95667712540696))) (node (node (node (lf 10134560903) (lf 126455514972206) (lf 10134560903) (lf 10134560903)) (lf 1482925) (lf 12322848423588720623686) (lf 1941693)) (node (node (lf 87420906365063) (lf 16108003440) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 1761367) (lf 3506491)) (node (lf 30238650343447) (lf 170427993702438) (lf 6376087639) (lf 3285391)) (node (lf 103914386186381) (lf 98531217821732469624815622) (lf 58830516477995) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 127005338443943) (lf 53331750395921) (lf 3449251)) (node (lf 26940249612303) (lf 96768768688294) (lf 118211594469526) (lf 3244363)) (node (lf 87421443301511) (lf 1384601) (lf 106390194929469984315408416) (lf 3449251)) (node (lf 10551960965571011592206) (lf 7047094345) (lf 62129722695761) (lf 10940039198))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 1450153) (lf 50033618231379) (lf 3359007)) (node (lf 1204243) (lf 11879686289) (lf 136903762043093) (lf 3539287)) (node (lf 48929945346057) (lf 1548469) (lf 57731273482311) (lf 95667175669776)) (node (lf 53328528793617) (lf 58829174317131) (lf 1085497268139327664) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 933923) (lf 1204363) (lf 1204363)) (lf 811043) (lf 13758980237) (lf 13872528070710125199448)) (node (node (lf 43432789811215) (lf 827488) (lf 43432789811215) (lf 43432789811215)) (lf 3288703019) (lf 7852499029) (lf 3309873)) (node (lf 86321931657363) (lf 98968060313746) (lf 53332555817037) (lf 3539303)) (node (lf 50029859659787) (lf 1876181) (lf 108807751488355205353373736) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 114912858267791) (lf 25636634718)) (node (node (lf 113811198713999) (lf 16644874360) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 3350935)) (node (lf 47832447000599) (lf 12282290327) (lf 6376054815) (lf 3539313)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 1630361895557480490) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 1876035) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 101553901283135817486237712) (lf 3383707)) (node (lf 82209907429036952849055752) (lf 1450033) (lf 53332287348809) (lf 3457359)) (node (lf 118209782161559) (lf 1116992775226982552) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 87421577519247) (lf 14027399367) (lf 13577380161132188991568) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 14362083414) (lf 86321394720907) (lf 86321394720907)) (lf 1908905) (lf 63228026216531) (lf 3490079)) (node (lf 5570224147) (lf 16174686377) (lf 136903762043033) (lf 3490139)) (node (lf 10268893333) (lf 12685058205) (lf 1612345298024710182) (lf 9664413712)) (node (lf 53328528744465) (lf 58829174300683) (lf 63228563054643) (lf 13825761358)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 1859747) (lf 15906611405) (lf 136905641238745)) (node (node (lf 43433863536651) (lf 16107044960) (lf 43433863536651) (lf 43433863536651)) (lf 7315267629) (lf 16443416787) (lf 3424567)) (node (lf 117108525703317) (lf 7852236853) (lf 12839352759550854397980) (lf 3391851)) (node (lf 87421711769747) (lf 56630151028807) (lf 136904835915945) (lf 15369175064))) (node (node (node (lf 13745036271623) (lf 12214550582) (lf 13745036271623) (lf 13745036271623)) (lf 30239724199943) (lf 113813011087502) (lf 3162371)) (node (node (lf 96217938911367) (lf 136354877866086) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 119311441748167) (lf 3227973)) (node (lf 30238650327047) (lf 1499305) (lf 70925010313297) (lf 3539315)) (node (lf 1302559) (lf 963883583378350214) (lf 13429720636300764741676) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 8486322024707295297670) (lf 114912858284177) (lf 3244303)) (node (lf 114910844559501) (lf 62125695639569) (lf 66526426882073) (lf 3162451)) (node (lf 100615985488007) (lf 172627352502298) (lf 860261) (lf 3441023)) (node (lf 87971601760398) (lf 14564335817) (lf 132507057856721) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 14362165334) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 102157552558725185994768402) (lf 3309861)) (node (lf 12013707411) (lf 1466419) (lf 977398781112287384) (lf 3440993)) (node (lf 10268876937) (lf 1450145) (lf 127558852821158) (lf 9664544784)) (node (lf 88521357598865) (lf 113813212455051) (lf 1666395090623021106) (lf 1335386)))) (node (node (node (node (lf 2617434119) (lf 11677679662) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 1695823) (lf 136905574121688)) (node (node (lf 81605370651179753903570950) (lf 15436914790) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12684992683) (lf 14564368533) (lf 3359035)) (node (lf 1237015) (lf 2007221) (lf 6510338139) (lf 3178861)) (node (lf 1286173) (lf 56630151012359) (lf 9150634525732254580904) (lf 10201481240))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 88858040197222780681601030) (lf 62128917192783) (lf 3260675)) (node (node (lf 6420178585566483398790) (lf 16107061360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524510375) (lf 118761685926086) (lf 3162439)) (node (lf 84022336846697872777953286) (lf 16711606425) (lf 106389051217826615441096736) (lf 3342709)) (node (lf 17044242358287) (lf 5436416071) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 13825253454) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 1080978823360118984) (lf 3277079)) (node (lf 7674638247921714299016) (lf 11879702697) (lf 66526963769417) (lf 3359063)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 1908965) (lf 83572547584016)) (node (lf 18144022470673) (lf 14564270217) (lf 132506990739664) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 786522) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827026554891) (lf 14228807826) (lf 3309863)) (node (lf 14161207443) (lf 63225475784723) (lf 51133398212635) (lf 3162467)) (node (lf 2080612379) (lf 680003) (lf 1908841) (lf 85772107743256)) (node (lf 10805813401) (lf 5436448843) (lf 13724904574675183108148) (lf 1335397))))) (node (node (node (node (node (lf 1138823) (lf 1335402) (lf 1138823) (lf 1138823)) (lf 319523) (lf 14027432139) (lf 1117027413064843444)) (node (node (lf 25839664226311) (lf 16107044954) (lf 25839664226311) (lf 25839664226311)) (lf 94569476931722) (lf 7852433491) (lf 3457327)) (node (lf 1220629) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3424615)) (node (lf 2080595987) (lf 1876169) (lf 66527500754985) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 11677810734) (lf 13355786375) (lf 13355786375)) (lf 1876141) (lf 12322848423588720623630) (lf 1810621)) (node (node (lf 113809185431687) (lf 933989) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 48934106587207) (lf 3522875)) (node (lf 47830836387863) (lf 170427993702422) (lf 6376087631) (lf 3375473)) (node (lf 121506572230797) (lf 118211393167559) (lf 1630362445917470794) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 62128917192777) (lf 3482023)) (node (lf 44533509398543) (lf 96768768688270) (lf 1777753) (lf 3342667)) (node (lf 100615985504407) (lf 2039977) (lf 1859683) (lf 3539321)) (node (lf 88521357615255) (lf 5436416009) (lf 62129722695729) (lf 95668115193886))) (node (node (node (lf 15944059559947) (lf 13825359950) (lf 15944059559947) (lf 15944059559947)) (lf 11879653513) (lf 63227757764691) (lf 3408159)) (node (lf 1812111379) (lf 16174686381) (lf 119311441764505) (lf 3359067)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 18143888220177) (lf 58829979623499) (lf 64329148555347) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 1335410) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 14832771277) (lf 1693423836756607080)) (node (node (lf 43433863553039) (lf 1876064) (lf 43433863553039) (lf 43433863553039)) (lf 4094009387) (lf 6241820693) (lf 3309875)) (node (lf 99516339626131) (lf 1482805) (lf 53332555816989) (lf 3211625)) (node (lf 6107160603) (lf 125358554317000) (lf 136905372803303) (lf 10201284632))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 30239724216359) (lf 114363102478534) (lf 8658034801)) (node (node (lf 96217938911371) (lf 15435907174) (lf 96217938911371) (lf 96217938911371)) (lf 1433647) (lf 12617996333166656897046) (lf 3547567)) (node (lf 30238650327059) (lf 100617260679318) (lf 6375989279) (lf 3391859)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 15435874371) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 132505178595533) (lf 3490059)) (node (lf 97316511015053) (lf 26941189365777) (lf 66526963769431) (lf 3490127)) (node (lf 100615985488019) (lf 4094058523) (lf 15302680738) (lf 3359103)) (node (lf 720663361889681550) (lf 14564270279) (lf 13577380161132188991536) (lf 117658348077086))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 50033618214931) (lf 3522847)) (node (lf 3422773267) (lf 132503030800529) (lf 136903762026649) (lf 3244381)) (node (lf 10805780631) (lf 12684992669) (lf 128108608643239) (lf 9664462864)) (node (lf 88521357631641) (lf 58829979607051) (lf 1666395641519816786) (lf 14362001443)))) (node (node (node (node (lf 1543626759) (lf 11677491246) (lf 1543626759) (lf 1543626759)) (lf 434217) (lf 14832738445) (lf 16712114409)) (node (node (lf 25840603750407) (lf 933984) (lf 25840603750407) (lf 25840603750407)) (lf 4094009357) (lf 14295916693) (lf 3473719)) (node (lf 117110136348821) (lf 1482931) (lf 14832803997) (lf 3457387)) (node (lf 87421711769739) (lf 56630687899719) (lf 136905372803273) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 12214599734) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 1712209) (lf 3187075)) (node (node (lf 113810124955783) (lf 16107044970) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417102) (lf 119311441748119) (lf 3260741)) (node (lf 47830836371463) (lf 1499289) (lf 53332555735073) (lf 3178869)) (node (lf 18144022454295) (lf 1035941177416278150) (lf 13429734148748914294828) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 132505178595473) (lf 3457297)) (node (lf 114910844690577) (lf 11216124826914660876304) (lf 66526963769429) (lf 3277139)) (node (lf 118208171532423) (lf 172627352436762) (lf 893029) (lf 3473791)) (node (lf 87421510402190) (lf 15638077641) (lf 132507057856689) (lf 15369224222))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 7181017131) (lf 102158438002440724053245970) (lf 3326245)) (node (lf 14161191059) (lf 3691421747) (lf 1117012018828214424) (lf 3490145)) (node (lf 14563942553) (lf 12617908384) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 10805829785) (lf 113263389532298) (lf 2007157) (lf 786467)))) (node (node (node (node (lf 4764917767) (lf 11677728814) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 44535523139655) (lf 2007277)) (node (node (lf 81605370723237347941498886) (lf 868453) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218155) (lf 14832803989) (lf 3391803)) (node (lf 17044108140563) (lf 16443154581) (lf 6510338135) (lf 3244397)) (node (lf 33537319477275) (lf 56630687883271) (lf 9150666052578913616040) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 12214681654) (lf 900812294115631238) (lf 900812294115631238)) (lf 88859811084653856798556166) (lf 53331750412305) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 136355548954736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524477583) (lf 972895731106496662) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 1482905) (lf 106390194929471084095537184) (lf 3252619)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 15906480301) (lf 10469916700))) (node (node (node (lf 13624270987) (lf 15369617486) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 941365585509941392) (lf 3375385)) (node (lf 7674638256168252850316) (lf 11879702673) (lf 53332287234073) (lf 3408215)) (node (lf 7896026205551422750854) (lf 4094009373) (lf 1941733) (lf 85771570872336)) (node (lf 53328528793629) (lf 15638012041) (lf 132506990739632) (lf 10604134430))) (node (node (node (lf 1171471) (lf 827482) (lf 1171471) (lf 1171471)) (lf 7181000715) (lf 14363025554) (lf 3309867)) (node (lf 12013756563) (lf 3691405331) (lf 50033349713947) (lf 3309923)) (node (lf 50029859676187) (lf 811075) (lf 66528037642343) (lf 86871619387416)) (node (lf 10805813393) (lf 6241755211) (lf 13724918087123332661300) (lf 1876131))))) (node (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 352291) (lf 14832738507) (lf 2039929)) (node (node (lf 43431850270727) (lf 933978) (lf 43431850270727) (lf 43431850270727)) (lf 95668988559498) (lf 6241853525) (lf 3506479)) (node (lf 15944596496403) (lf 100617462112403) (lf 1810525) (lf 3457383)) (node (lf 50029859659795) (lf 1745101) (lf 66528037642281) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 1876149) (lf 12322848423588720590862) (lf 134156258083004)) (node (node (lf 96217938927759) (lf 1876082) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 48934106488855) (lf 3178813)) (node (lf 30238247673863) (lf 170427993604118) (lf 6376087583) (lf 3457393)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 1630362445917470762) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 737347) (lf 5033287691) (lf 5033287691)) (lf 127005875364007) (lf 53331750363153) (lf 3514795)) (node (lf 82209907429036952849072140) (lf 96768768655502) (lf 53332287348821) (lf 3359055)) (node (lf 118208171548823) (lf 2039961) (lf 63229100089443) (lf 3187075)) (node (lf 88521357615247) (lf 7047159881) (lf 62129722499121) (lf 100066161770526))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 15637815465) (lf 63228026200147) (lf 3440927)) (node (lf 1812127763) (lf 132503030833297) (lf 136903762043081) (lf 3391835)) (node (lf 10330573015638421454868) (lf 1548461) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 53328528777241) (lf 58829979639883) (lf 64329148555315) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 1400995) (lf 15906513101) (lf 1693423836756607064)) (node (node (lf 25840603750411) (lf 15435874400) (lf 25840603750411) (lf 25840603750411)) (lf 7315234859) (lf 14564368595) (lf 3359031)) (node (lf 117108525670547) (lf 4094074931) (lf 53332555767837) (lf 3309929)) (node (lf 6107127827) (lf 1630279) (lf 132506789404873) (lf 10201333784))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 56628003282983) (lf 114363102478478) (lf 8658034785)) (node (node (lf 113810124955787) (lf 131956831289446) (lf 113810124955787) (lf 113810124955787)) (lf 26941189349391) (lf 12617996333166656798742) (lf 3178821)) (node (lf 47830836371475) (lf 1499317) (lf 53332555800657) (lf 3424627)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 62129722712141) (lf 10469720092))) (node (node (node (lf 80396297311661228071944203) (lf 16107044931) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8486285992611741450374) (lf 114912858316945) (lf 3326221)) (node (lf 114909770817679) (lf 62125695688745) (lf 53332287348761) (lf 3539279)) (node (lf 118208171532435) (lf 3422904347) (lf 1876069) (lf 3383707)) (node (lf 87971601793174) (lf 15638012103) (lf 13577380161132188794928) (lf 10603937822))) (node (node (node (lf 95118293049483) (lf 15369683030) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 63227757748243) (lf 3178789)) (node (lf 5570256915) (lf 16174686353) (lf 136903761928345) (lf 3318163)) (node (lf 10268893321) (lf 1548465) (lf 128108608413863) (lf 15369109520)) (node (lf 88521357631633) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 14362632278)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 15906480269) (lf 16712114393)) (node (node (lf 43432789794823) (lf 16643981408) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 14832836821) (lf 3506487)) (node (lf 954862087250813074) (lf 1548469) (lf 14832738461) (lf 3506539)) (node (lf 85772310036618) (lf 56630687948871) (lf 136905372803241) (lf 10201415704))) (node (node (node (lf 84122371432583) (lf 12214640694) (lf 84122371432583) (lf 84122371432583)) (lf 56628003266567) (lf 53331750412365) (lf 3195139)) (node (node (lf 113811198697607) (lf 933994) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 119311441649815) (lf 3293509)) (node (lf 47832447049751) (lf 2039991) (lf 70925010313249) (lf 3277173)) (node (lf 18144022454287) (lf 1035945575462789254) (lf 16175177933) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 13825163342) (lf 13624254603) (lf 13624254603)) (lf 3288670247) (lf 132505178579089) (lf 3490065)) (node (lf 6493974569610265067656) (lf 11879702701) (lf 53332287332377) (lf 3293523)) (node (lf 118209782210711) (lf 172626681348122) (lf 958565) (lf 3506559)) (node (lf 1318945) (lf 14027399305) (lf 132507057660081) (lf 126454441230366))) (node (node (node (lf 918820095555379338) (lf 14362230870) (lf 918820095555379338) (lf 918820095555379338)) (lf 3154468875) (lf 118211795902611) (lf 3162407)) (node (lf 10403111059) (lf 63225610018867) (lf 51133398278219) (lf 3514795)) (node (lf 7969714099905612644488) (lf 581699) (lf 127558852591782) (lf 9664610320)) (node (lf 10805829777) (lf 13691871370) (lf 66528306159701) (lf 1335392)))) (node (node (node (node (lf 4765048839) (lf 11677769774) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 44535523139599) (lf 2007261)) (node (node (lf 87420906365067) (lf 1876074) (lf 87420906365067) (lf 87420906365067)) (lf 12685025453) (lf 16443416725) (lf 3440955)) (node (lf 30238247673875) (lf 1499191) (lf 6510338127) (lf 3309933)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 59930565173323) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 88859811120682653817520134) (lf 62127843434513) (lf 3326211)) (node (node (lf 7600842263877932630150) (lf 16643981426) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218744414351) (lf 118761685926038) (lf 3342663)) (node (lf 87421443301523) (lf 2039989) (lf 106390194929471084095471648) (lf 3375481)) (node (lf 10551960966121102983182) (lf 7047028807) (lf 1080994217999302828) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 1384615) (lf 1080978823225868432) (lf 3490073)) (node (lf 7674638256168252850312) (lf 16174686383) (lf 66526963769369) (lf 3424599)) (node (lf 1253401) (lf 1423171020843745308) (lf 2007269) (lf 86871082516496)) (node (lf 18144022437905) (lf 1663051) (lf 132506990543024) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 1876058) (lf 17043571204107) (lf 17043571204107)) (lf 90068884478223274941366282) (lf 1744981) (lf 3359023)) (node (lf 14161240211) (lf 7717969971) (lf 12765570287955625001034) (lf 3342691)) (node (lf 1946378259) (lf 11953940565911115726914) (lf 62129454243913) (lf 10200834072)) (node (lf 10805780625) (lf 7315497035) (lf 16712114389) (lf 15435874339))))) (node (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 417827) (lf 15906480331) (lf 66528306077785)) (node (node (lf 25840603766799) (lf 16643981402) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 7852466261) (lf 3522863)) (node (lf 46731190542357) (lf 100067639189666) (lf 53332555817045) (lf 3506535)) (node (lf 2080595979) (lf 1876173) (lf 108807751456828358694338600) (lf 113259898847256))) (node (node (node (lf 11208351879) (lf 11677876270) (lf 11208351879) (lf 11208351879)) (lf 1026919682631073954) (lf 12322848423038629232654) (lf 1056863)) (node (node (lf 113810124972175) (lf 16643981413) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 47834326425623) (lf 3309885)) (node (lf 47830433718279) (lf 1396146124410372118) (lf 6376054863) (lf 3482023)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1630362445917274154) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 786499) (lf 2885902347) (lf 2885902347)) (lf 127005338427527) (lf 62128917192721) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 96218677297294) (lf 66526426882133) (lf 3408207)) (node (lf 118207768879239) (lf 16711491737) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 88521357582479) (lf 7047028745) (lf 62129454063665) (lf 10603749406))) (node (node (node (lf 9887797121271134814221) (lf 14362034262) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1384585) (lf 63227623530515) (lf 3473695)) (node (lf 3422740499) (lf 11879653521) (lf 119311441666201) (lf 3440987)) (node (lf 10330573015638421454856) (lf 1548445) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 53328528777233) (lf 50033081278475) (lf 64329148424243) (lf 1335363)))) (node (node (node (node (lf 89070240874630) (lf 16644333688) (lf 89070240874630) (lf 89070240874630)) (lf 1466531) (lf 14027432077) (lf 1693423836756508760)) (node (node (lf 43432789794827) (lf 868448) (lf 43432789794827) (lf 43432789794827)) (lf 4094042157) (lf 14832804051) (lf 3408183)) (node (lf 99516339658901) (lf 7852171315) (lf 53332555702301) (lf 3359083)) (node (lf 6107127819) (lf 47834058006599) (lf 132506789404841) (lf 10201374744))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 114363102445710) (lf 8657969249)) (node (node (lf 113811198697611) (lf 15435972710) (lf 113811198697611) (lf 113811198697611)) (lf 25841409253391) (lf 12617996332616565440534) (lf 3195205)) (node (lf 47832446984211) (lf 16711606453) (lf 53332555800609) (lf 3473779)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 62129722712109) (lf 10469769244))) (node (node (node (lf 9597722763) (lf 933955) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 132505178595529) (lf 3211535)) (node (lf 114910844559503) (lf 62125695688721) (lf 66526426882121) (lf 3211601)) (node (lf 118209782145171) (lf 172627352502314) (lf 827491) (lf 3408255)) (node (lf 87971601793166) (lf 13490512009) (lf 13577380161131920359472) (lf 10603986974))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 3154485291) (lf 63228026183699) (lf 3195173)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 1117012018962530504) (lf 3375457)) (node (lf 14563877015) (lf 1548449) (lf 127558852821190) (lf 126453501706256)) (node (lf 10805829789) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 737315)))) (node (node (node (node (lf 4764852231) (lf 117659421818926) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 8707854109071898132620) (lf 16712016089)) (node (node (lf 43433863667727) (lf 15435874405) (lf 43433863667727) (lf 43433863667727)) (lf 11879686315) (lf 16443449557) (lf 3522871)) (node (lf 954862087519273109) (lf 1482901) (lf 121510263619740) (lf 3539307)) (node (lf 86871821664394) (lf 47834057990151) (lf 8855486620552901755048) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 53331750412361) (lf 3227907)) (node (node (lf 113811198828687) (lf 16643981418) (lf 113811198828687) (lf 113811198828687)) (lf 1360112928808026126) (lf 118211661586583) (lf 3342661)) (node (lf 47832446984199) (lf 16711606441) (lf 106390194929471084095537232) (lf 3309941)) (node (lf 18144022421519) (lf 1646665) (lf 16175177901) (lf 10469851164))) (node (node (node (lf 10403045515) (lf 13825212494) (lf 10403045515) (lf 10403045515)) (lf 7046766631) (lf 132505178546321) (lf 3162391)) (node (lf 7674566190327676371080) (lf 132503030849709) (lf 66526426865689) (lf 3342675)) (node (lf 6715326495144419672198) (lf 1548349) (lf 1876195) (lf 3539327)) (node (lf 18144022470681) (lf 15638143177) (lf 132506789224625) (lf 10604068894))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 7181033515) (lf 117661972979858) (lf 3211559)) (node (lf 12013723795) (lf 7717953587) (lf 51133398278171) (lf 3539297)) (node (lf 1269787) (lf 614467) (lf 127008761233574) (lf 136349106503696)) (node (lf 88521223381137) (lf 1679437) (lf 66528306159669) (lf 1876003)))) (node (node (node (node (lf 9597689991) (lf 15369355310) (lf 9597689991) (lf 9597689991)) (lf 1876137) (lf 44535523106831) (lf 1941725)) (node (node (lf 113809185431691) (lf 16107044965) (lf 113809185431691) (lf 113809185431691)) (lf 11879686285) (lf 9003002018649834406036) (lf 3473723)) (node (lf 17044108140551) (lf 30239992635415) (lf 6510338079) (lf 3342701)) (node (lf 51131384569869) (lf 98531217785703672605851654) (lf 59930565173291) (lf 10469269532))) (node (node (node (lf 1138699) (lf 12214747190) (lf 1138699) (lf 1138699)) (lf 100617059377319) (lf 62128917192781) (lf 3350935)) (node (lf 1187857) (lf 792729753094504590) (lf 118761685827734) (lf 3162443)) (node (lf 118207768879251) (lf 16711590041) (lf 106390194929471083827036192) (lf 3424633)) (node (lf 10551960966121102950414) (lf 5973352521) (lf 1974385) (lf 10603487262))) (node (node (node (lf 13624369291) (lf 13825294414) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 1728595) (lf 3522841)) (node (lf 7674638256168252833928) (lf 132503030849681) (lf 66526426767385) (lf 3490135)) (node (lf 48930482233367) (lf 12685058205) (lf 1892455) (lf 10939924496)) (node (lf 53328528793625) (lf 50033081294923) (lf 132506722107568) (lf 11677319203))) (node (node (node (lf 43431850270731) (lf 15435874394) (lf 43431850270731) (lf 43431850270731)) (lf 96218878664843) (lf 5973385299) (lf 3408175)) (node (lf 14161436819) (lf 63225610002451) (lf 12765570287955625000986) (lf 3359079)) (node (lf 1946378251) (lf 1679561) (lf 62129454243881) (lf 10939990040)) (node (lf 725166411895472272) (lf 6241787981) (lf 16712114357) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe3b582cf1035 0x230621c851d0841 0x10b2461c3d10715 0x1d3437f48c58866) (w 0x19863a68660918f 0x1c0c464c7410d01 0x22342bd88949197 0x233e26e8792919b)) (q (w 0x22ec44884dd0f2d 0x234e0c581ba91a3 0x233e45888cf1119 0xe2a46ac7410e7d) (w 0x1d3433e48d789ce 0x1cfc3a086f08cfb 0x15ec304473f8a7e 0x236e0c5887e91b3))) (q (q (w 0x6fc46ec6610ddd 0x19243a5862891bf 0x238e3a6873c91c3 0x1d2a472c74d0ddd) (w 0x18a437788e78e9a 0x1a62475c53f11d3 0x1dba34cc6ef0e9a 0x1d72476c8ad088e)) (q (w 0x19c2477c7d9088e 0xdf410a86b50dda 0x23ce321870491e3 0x239c39e48f58ad2) (w 0x23de46c862911cf 0x166a471c8e30d19 0x9421748f984be 0x23f620188c291f7)))) (q (q (q (w 0x1d3439148ff885e 0x19aa481c74b1203 0x1cec38d49058c8e 0x16c61be85b10d62) (w 0xac232ac6f50ca9 0x142c3dc49078466 0x1d5431449099106 0x18a432387569217)) (q (w 0x1c9c333466b8cd6 0xe34217490d8d06 0x111c0f4853e921f 0x146428d88669223) (w 0x21a429088789227 0x62c0de49139226 0x23fe47f8430922b 0x245e28c851f0f99))) (q (q (w 0x245c43c85250f9d 0x246613b82b2922f 0xea443f491b8f86 0x5540e9491d90ce) (w 0xf342b68598923f 0x112c1f8842a9243 0xf241e884be9247 0x1bfe48086fe924b)) (q (w 0xf241d9844b0715 0x77c09081be924f 0x24ae1b381aa9253 0x74247ec48d11f9) (w 0x5140e6492d828a 0x20ba497c7c3102e 0x24c60e68143028a 0x20b2499c0b7039d))))) (q (q (q (q (w 0x1bca49ac811016e 0x1c9c36449378dea 0x1b2e37a86ca8d93 0x190434849398d0a) (w 0x24f646e853c9277 0x1bbc371c74d0dc5 0x1a6e3a4869a927f 0x1fc400749418cc6)) (q (w 0x250e3fa800e8fe3 0x18a24a2c3a90855 0x138c46b47518ea2 0x206405b885491af) (w 0x1fc40568854928f 0x252e32186829293 0x25364a180ad10ad 0x253e42b80b71035))) (q (q (w 0x21f23fdc7fb001d 0x1a324a8c88b0a32 0x191434a49538e9a 0x1b763a086dc92ab) (w 0x256625689578cca 0x199236cc74d0db1 0x191c394495b9276 0x3d40ad47298b9e)) (q (w 0x1f963f2800e92bb 0x1a0c4afc7270ea5 0x258615a86838c52 0xad44b1c6470d0d) (w 0x259e13f82c292cb 0xd944b4c2d506e5 0x20bc265884092d7 0x1b64377496d9066)))) (q (q (q (w 0x19a6322866892df 0x191632286f30a79 0xb0a379c2d5044d 0x1fb41134971816e) (w 0x1ab41be47ed90da 0x25ce1b2837290db 0x18fe10a863f0ce5 0x732339c0ab039d)) (q (w 0xb643794975827a 0x250c28c87f08de7 0x19f633e86ee92ef 0x25e6105820f0655) (w 0x74a4bdc0ab03a5 0x1a6c347497d816e 0x1bbc3a686c492ff 0x260e3a486e49303))) (q (q (w 0x261e27f89858db6 0x1f62333c6c90ccd 0x1f3c3ea862f0b16 0x1f3c31687dc9313) (w 0x18ac31788949317 0x20cc3168840931b 0x89c3798972931f 0x1fd63fa888b1036)) (q (w 0xdca464c8c90d21 0x26461b2897385c6 0x10bc215805b0171 0x25664ac81be9327) (w 0x2656457846910fd 0x3a4cbc57b0acd 0x25e400749998fc2 0x1fa63f4800e92f3)))))) (q (q (q (q (q (w 0x223a4cdc5450fad 0x5ec43c499d8a8a 0x18b4458499f8f5e 0x11d425e49a1911a) (w 0x82c12649a389c6 0x176c1e98598849b 0x5e43da49a58bba 0x1bd43aa49a78faa)) (q (w 0x26a633581be8eab 0x2634448862d1175 0xf44201845c9357 0x1c921e8c42f0862) (w 0x132c41447258c86 0xe1422e49ad902e 0x1d3438749af8702 0xeb4217470f8e7a))) (q (q (w 0x86c11083488e9b 0x1cb63a0872c9363 0x7324d9c5ab0bb5 0x21fa4dac14503d6) (w 0x1a3a4dbc8310466 0x26ee39589b98e92 0x3a4dec73d0c1d 0xada4dfc153029a)) (q (w 0x148c43c49c19192 0x1d1431849c390ae 0x854000866d138b 0x9c61388279138f) (w 0x183213cc5f50c19 0x1d2439549c989ba 0x273613b82b69397 0x26ee2f689bb064d)))) (q (q (q (w 0x18c631986310001 0x73a1e4c3c90769 0x13742a0463383de 0x274634d8700939f) (w 0x10b2471c8e30c1d 0xa0a1e4c4310792 0x1d2433f4297852e 0x274e13b88288cff)) (q (w 0x270c28c851d10a9 0x2756227838a9387 0xada4ebc2fd06a9 0x191c35149d98466) (w 0x1a8e08c81d28c8f 0x7424edc2330ad1 0x190c34949dd8166 0x27862bd860e93bf))) (q (q (w 0x17c2362c9010d89 0x3e40e6490185fa 0x279624b860293c7 0x12ee46b813f0975) (w 0x1daa395c67f0e55 0x1c9c38949e7810e 0x16a44f4c69f0e27 0xa6414e82c293d7)) (q (w 0x27b612d82c2853b 0x275a4efc9df0e09 0xd424e8c56913a2 0x9dc2d349ef85fa) (w 0x27ce3a4871093e3 0xb9c06a49f58d1e 0x17562ea85bc93ef 0x1c424fcc647069d))))) (q (q (q (q (w 0x14644a4467f8cfe 0x270c20c80b3129a 0x252611983208e23 0x27ee446851910fd) (w 0x223c4fec5191101 0x1ab43a286d093ff 0x1afe3a286be8da3 0x280605980b71331)) (q (w 0x2782501c2c90b99 0x8a41924a058c4e 0x1c0e3a08702940f 0x10c23a0c8cb0ad1) (w 0x12541c54a098752 0x102c49284bd1417 0x283e05b842c941b 0x12fa395c72b0be1))) (q (q (w 0x167c2e548fd91fa 0x1662508c2b10aca 0x284e2ec85dd04ca 0x1b9250ac3ab0981) (w 0xbc419549b99372 0x1d0e4b28742942f 0x25962b389df0649 0x1c8c34087051421)) (q (w 0x1a4c32486410c86 0x15ec192868d0d22 0x165a320c2330c4e 0x159a321c61904d2) (w 0x192631385cf0dfe 0x10c2348c7130b4d 0x1d0c50246ff816e 0x1ca434347438466)))) (q (q (q (w 0x1ca612e824c8d0f 0x286607d8a118656 0xdca3bfc77f001d 0x27143564a1b862a) (w 0xc4356c37d0002 0x59c08381050066 0x271a019c1e302ca 0x692082c2f305f6)) (q (w 0x1d0a083c06d06c6 0x9841a449c5859e 0x2740e74a1d86e6 0x22043208886943f) (w 0x288640c887f1106 0x288e43381810f55 0x1862512c4470a7d 0x21c3b14a2784d2))) (q (q (w 0x237429d4a299022 0x48c0dd4a2b8376 0xcb43794a2d8a52 0x198e3a486628de7) (w 0x1d2631488e70c19 0x1d3a473c8e90a75 0x18a427e88e99306 0x13fc4dc8322945f)) (q (w 0x1ab24dcc46905fa 0x6fa518c3df07ce 0x17c2519c32312b6 0x127a51ac5a9069a) (w 0x176a51bc4b7096a 0xf3c01e4a3985d2 0x14fa51dc2670046 0x1b9251ec4ad12de))))))) (q (q (q (q (q (q (w 0x140446986638cc6 0x118435646e58316 0x15e42ef446b88d6 0x3c13f8226947f) (w 0x14fa520c2470482 0x5e40dd4a4391ba 0x137439f860e948b 0x7c01e473f8af6)) (q (w 0x130200fc0df01b6 0x27b41634a478752 0x10bc013899293db 0x17c02b842c9327) (w 0x13fc49f853a9493 0x18f435486c29497 0x742361c00107da 0x7c40e54a4d83e2))) (q (q (w 0x255436f41cb813a 0x256c19149558646 0x6ea528c1bb149f 0x10e42e44a439486) (w 0x1f0c0c987a294a7 0x14fa52ac1df03ca 0x77c3c04a57886e 0x18a43aa86de94b3)) (q (w 0x18a252dc4ad0eab 0x1adc1be474f8e9e 0x18a44af87048d6f 0x1c16412857b0ac6) (w 0x1862346c8e50d19 0x239429b495f8ba2 0x1bd436f474b8e96 0x239609a8a5a8dbf)))) (q (q (q (w 0xd5452dc6470ead 0x7343e14a5d8c52 0x1a5e355869694bf 0x298631483230eae) (w 0xb425e4a638252 0xa42154a658972 0xb42184a67885a 0x29ae34b832694d3)) (q (w 0x29b653283b30971 0x1f0a537c1a90f45 0x29ce3b08a7183c2 0x18a253ac1350375) (w 0x1bb439b49039206 0x29de1be85f90d6a 0x15c253cc57b0ac5 0x15c253dc59104ba))) (q (q (w 0xdf2121c5910486 0xbc1d846b18d62 0x15da53ec56f0ae2 0x186247cc56f11f2) (w 0x29643e14a7f8b16 0x3c4df813f14b3 0x62c1aa47e18fc2 0x2a060c58500937f)) (q (w 0x12e4260814909e5 0x1ad635a837c9507 0x158c2b482570b11 0x1d2e3a58628950b) (w 0x1d82368c6d106f9 0x2a260f08a8785da 0x18a2374c6f50dd1 0x23dc4124a5b94b6))))) (q (q (q (q (w 0x1c16382882091ef 0x206a47bc8f71041 0xd42545c8190a32 0x4d44084a5b94b6) (w 0x18a447484fe951b 0x2a3e1ca842091d3 0x12e2548c3951181 0x15c0e84a938752)) (q (w 0x2240de4a95839a 0x2a661c68424952f 0x92a184c20f0611 0x82c128424b8416) (w 0x180e2ae860284a3 0xa022a5c2110a95 0x8341414281841a 0x93e105824e8507))) (q (q (w 0xc1a490c5591241 0x8341424307841e 0x16f62ad85bc850b 0x166a2cbc5590b2d) (w 0x15642cc459b8ab2 0x1c4638889168b33 0x2792500c0ad1401 0x83414b49e58aba)) (q (w 0x9f6102827c852f 0x17e246cc62b11b1 0xdd41d045f98aaa 0xfbe1bb83ee8743) (w 0x161a1f6c37707d9 0x15442c445878aa2 0x17ee2aa85fa8b13 0x8e2181c2070605)))) (q (q (q (w 0x154c2d942398406 0x11c61bc84708b67 0x8f2239c37908e5 0x80c11d423d8406) (w 0xe7e1ba839e8477 0x15221cec3750739 0x8242a345498412 0x24a628f89288a8f)) (q (w 0x262a4d1c13f1345 0x18b44e449899312 0x17562ad85d49393 0x2442469c52511a5) (w 0x18bc51249118c5e 0x1bce00686f2944b 0x1b0a520c20d1481 0x81413846c386ee))) (q (q (w 0x28f628d8a3c84e3 0x11aa518c3771461 0x147c521446b86f2 0x292e28c8a4a9487) (w 0x239fc62d0e7d 0x18f4000463b8c76 0x18d631a80008c7b 0x231bc6370001)) (q (w 0x192c02640018c72 0x18e63368214809b 0x852325c66f0429 0x1abc1be42158ce2) (w 0xdf6359837c8cdb 0x18a2337c7570c51 0x1c9c32946298ea6 0x197637a865c8ca7)))))) (q (q (q (q (q (w 0x197a026c6f50099 0x1d1437c465f8d56 0x1aae3a286b88ce3 0x19d232bc7450cad) (w 0x1d1c31a46758e8a 0x192e3a3864a8c6b 0x18da336c7470cd9 0x1cec35846378e76)) (q (w 0x639080008d5f 0x1b521bec72106f9 0x1bb431d46b18dda 0x1ace37686b48c77) (w 0x18f2326c6a90c99 0x82c007463d8d52 0x86610c800e8417 0x3a108c211001d))) (q (q (w 0x83400742018402 0x83e107800e841b 0x3a10bc217001d 0x1fe400746a98fce) (w 0x1ae63e0800e8d6b 0x3a36ac7ff001d 0x201c00746ed9016 0x1be63d0800e8deb)) (q (w 0x3a390c80f001d 0x1d7c00747279006 0x1e0038226801f 0x89a005c00b044d) (w 0xdec2a4400d801a 0x151e1bd8546844f 0x151a113c54f044d 0x155c2a545478a9e)))) (q (q (q (w 0x152e12f89208a93 0x29d22eac40d0ba9 0x1494372473b8a52 0x1d1629488e48dcb) (w 0x109a3a3c5211371 0x1b2428184af0372 0x1d4431489830dba 0xf9454747538e9e)) (q (w 0x1d7e4c186c68eaf 0x1e860058007041d 0x23c2208c4110bb9 0x28423e0c5810b06) (w 0x29a23f3c00501f2 0x16d450947f987ea 0x109c33381bc8fff 0x201e0de87c29007))) (q (q (w 0x10ac405c05b07e9 0x1c4c314480f885e 0xe5c1c786ac91cb 0x73c02781a69243) (w 0xd8c1b949b98326 0xf944a2881494d3 0x1c4cc4a7587ba 0xb8c547c00b001a)) (q (w 0x207c1b983410676 0x2a7611485749537 0x140a54fc0050329 0x5ec5164aa182ee) (w 0x242c33481ba945b 0xb241ab83729547 0x14042378a30954b 0x13f2553c52309fe))))) (q (q (q (q (w 0xe342104aa98ebe 0xcf41a18a8e9557 0x16ac5014aad903e 0x294617e8a509407) (w 0x12e2557c1bb0f85 0x2ac622f84f51556 0x12aa559c119097d 0x9c1054ab58252)) (q (w 0x2ae6359870c956f 0x266255dc6b30e39 0x2840e84abd80b6 0x12b403d890e957f) (w 0x2b060bb81a8921f 0xe7a561c469102d 0x12f2562c63d0d7a 0x3fc3f34ac788be))) (q (q (w 0x2b2639686e68fcf 0x1302019c65f0065 0x1aec1d04acb8052 0x77c1998780959b) (w 0x168c14685b2959f 0x207c5474ad18b52 0x1b463688472951f 0x11c569c0e50c79)) (q (w 0x11e1f285a70a06 0xe3c1cb85090d6e 0x27cc25484ab09fa 0x1d443a786dd1306) (w 0xe2c411847d07ca 0x207440f85ab0b6a 0x28ba56ac7df1026 0x5c1d04a2f87ca)))) (q (q (q (w 0x10e421188c10743 0x1d2e21c874a95af 0x2b442f1c5e30e91 0x28bc23286af0e36) (w 0x2b663a789f307ca 0x10cc21d8a870bb9 0x168a56dc537150f 0x16ac41183e50a8a)) (q (w 0x5c31e86bc95bb 0x108c56b846f0082 0x10e427e85011182 0x2b860a284bc95bf) (w 0x2b8e28985150715 0x1f0a572c5430be1 0x108c29e8ae1036a 0x1b2c49b845f0a02))) (q (q (w 0x1d3c4858a2f1306 0x15842e44ae787ca 0x1c8c2d18ad71182 0x242c47089f30d96) (w 0x18fc38f45618e9e 0x2b562348ad495d3 0x1ab251aca350a05 0x9ec51a846508de)) (q (w 0xe442e485a90b5a 0x23e4410857b0a8a 0x2304211838d002e 0x207440f88250872) (w 0xf9441487df1026 0x6ac027899895d7 0x1e8c0868a65039e 0x60424f88170f86)))))))) (q (q (q (q (q (q (q (w 0x117c23481770316 0x260c1f28a2f0a02 0x1aec1d04aed8e9e 0x14b433684230842) (w 0x96c2ef4aef89b2 0x10842c784330ae2 0x12e4089838d151e 0x2b042814113893e)) (q (w 0x2b5224fc45f0926 0x127c0898817135a 0x2084576850b0f46 0x16d42db8add0716) (w 0x207c30d86210c3e 0x18a43928aeb07ca 0x260c4f9890b0d96 0x15243a8872d0e9e))) (q (q (w 0x1e02089c8271046 0x62c4978adb09ba 0x28bc280846902ee 0x24dc3a7898307ca) (w 0x151451a4ac19216 0xf942968aef1562 0x2ac625085070a12 0x12e41c68a870841)) (q (w 0x127e1b3849e95ab 0x62c23c89e30f85 0x117c2818177093e 0x1d3c4c183e515aa) (w 0x1e8c282890b0d96 0x20644138ac10a16 0x62c08c8a5e893f 0x11a428184ab02ee)))) (q (q (q (w 0x127a4f1c817135a 0x18a43928aeb0226 0x1cb44f9890b0d96 0x1d3c4c189e30a92) (w 0xf9441487510dba 0x44e40c88271046 0x127e0bb818114dd 0x126424f85e30a05)) (q (w 0x187c2da85a30716 0x208c40f85ab0c42 0x209c3a789f31306 0x10d456c449f8986) (w 0x18922f1c537086e 0x17624f1c49706ce 0x18240d78579081e 0x18942f989e50636))) (q (q (w 0x278c1c583670986 0x178c282850b0f46 0x16fc08984c3093e 0x1b2c49b872515d6) (w 0x1cb446a898313e6 0x1d443a7890b0c52 0x209c411854907ca 0x206c409881d103e)) (q (w 0x44e40c88151052 0x7e43c0449f8832 0x14fc28584dd0f46 0x12e24f1c1d50a7a) (w 0x2b061c68a6f88be 0x130c21c8ae71045 0x1d2c4d684dd0f02 0x11bc51a4ad59052))))) (q (q (q (q (w 0x15142d480430c7a 0x23042118aef0732 0x1f7c265882307ca 0x1d4439686e90d96) (w 0x142435b874f13e6 0x127c1db8813103a 0x10e4485893713c6 0x2b6656a85071052)) (q (w 0x85256dc36706e5 0x15942e785f704aa 0x16bc2bd854511b2 0x1c0c21c856115ae) (w 0x18a4392875111aa 0x140c0208ad28ac3 0x5c2b084690956 0x208c1f288c10846))) (q (q (w 0x1acc35b86bb15b2 0x2b5428485070cda 0x24dc4f1849f076e 0x242c36586df0dd2) (w 0x1f7c409881d0872 0x3e423c43b79052 0x2a9a24fc4bf0972 0x5ec55181bd0026)) (q (w 0x7dc0f887a30f86 0x75429e843b0ec2 0x15ba2b0c7df103a 0x2b424f1c3a70b1a) (w 0x44c4f188210a8a 0x15243a789f3104a 0x1abc38d83e50832 0x15844118ae7086a)))) (q (q (q (w 0x136426984dd0f02 0x204c40e84c3135a 0x24dc3748669076e 0x208a2b0c8291216) (w 0x242c49b85610bc6 0xedc4148813103a 0x178e0a4824a8ac3 0xd9c553c2ed06e5)) (q (w 0x7943b087a315a7 0x208a56ac1d503d2 0x1ba439689f31562 0x242c3a8874f0d96) (w 0x15844148813103a 0x1d82558c9ad0986 0x75429f843b03f6 0x152441089e30226))) (q (q (w 0x242c49b841915ba 0x2b661b38a9a95af 0xf3424f4add83aa 0x44c1c084e70bb2) (w 0x10cc21d876103ee 0x2b7620c8add0a7e 0x14fa573c2ed0bb9 0x1e0456a8a87950e)) (q (w 0x242c49b8ad715ba 0x16ac023882295af 0x15ba023c7df1026 0x2a1a56ec58d0a92) (w 0x11c56e811303aa 0xe341c788210d6e 0x12ac2548395072e 0x27cc56b881708d2)))))) (q (q (q (q (q (w 0x1d3c36f86e9126e 0x1064409881d1216 0x142c3d185070a12 0x2ac41db88250ac2) (w 0x44e19d8a8e808f 0xede2ee83d30bb5 0xe8621183a10841 0x109a2b0c2ed0bbd)) (q (w 0x2a1e1cb84ad0026 0x1082023c047104d 0x18f2558c3ff07f6 0x109421080450026) (w 0xfce20383f295af 0x144256ec35f151d 0x2a288c6af0dd6 0x51c52c46eb86be))) (q (q (w 0x2aba3f0c7e102a6 0x12fa52cc119028a 0xfec2d14aeb871a 0x11c40c4aed8802) (w 0x15dc1e68570808f 0x2bc61d784be95df 0x2bce0a3813f1331 0x12a257ac1331461)) (q (w 0xe9c24f4af7872a 0x199c21143a78702 0x11e023881a8ccf 0x2bc257cc2c91365) (w 0x7a43b04afb82a6 0x73c3f08781013a 0x205c3e181cd125e 0x1914485492f83aa)))) (q (q (q (w 0x161e55c85868c8b 0x92a57ec07b039d 0x2bfe2b8856f005e 0x2c0619583130611) (w 0x2a62581c1510492 0x2c160e984bf00f6 0xe2a583c5930715 0x29f2584c4e509c2)) (q (w 0xe2a53ec56f0796 0x230a275c4ed09d6 0x161a276c4950816 0x17341e2858784b2) (w 0xe3446048c38b92 0x2c2e22f84fb0972 0x18f2586ca7b151d 0x140c35b8041031a))) (q (q (w 0x2c3e00b8469071e 0x2c461b4836b151d 0x2c4431285fd093d 0x142c3d18b0f102e) (w 0x204c40e85050a0e 0x2c3e1c688270fbe 0x1d2c23483bb15bd 0x16ac2d68b0f145e)) (q (w 0x10e446085c90846 0x157c2c58591104a 0xf9402387df1026 0x238439185791036) (w 0x208c48586e90d96 0x18f256fc8271032 0x1adc51a827b08de 0x204c40e85090a0e))))) (q (q (q (q (w 0x28ba589c5a90fbe 0xe4440b8b1314de 0x158c1c683950732 0x27cc56f88210a8a) (w 0x1d3c37487030e5a 0xf94413890b0ea2 0x15e440d88191046 0x140458584fc95bf)) (q (w 0x2c362db8b0c9617 0x17342e483bd0b0d 0x2c3441284391182 0x1814409881d0b56) (w 0x10cc55545878abe 0x15ca555c5d90ade 0x108c1c68b0f04ba 0x2aac41284391182))) (q (q (w 0x142430c85ff0b0e 0xcd440845738a0e 0x18642f985ed05fa 0x1cb42b988210a8a) (w 0x1d4439186cb0dd2 0x152441388e11216 0x206c40c882307ca 0x20922b9cadf008e)) (q (w 0x161c5858aab9556 0x205c1d3838b07ee 0x1b2c374846908ca 0x23844858a2f0e46) (w 0xf942a48827103e 0x15cc40d88191046 0x2b7c30c85ff0bfa 0xd342f64587808e)))) (q (q (q (w 0x14042d486190be6 0x1d3c374872d13e6 0x20842a2890b0ea2 0x11c56f85730b0e) (w 0x206441183e5104e 0x4640aa8aae8ae7 0x28be1f288228b0f 0x1e8c557cb110c49)) (q (w 0x1724282850b0b56 0x209439184390e96 0x18442c5859111c2 0x15cc26188190af2) (w 0x16ec5554adf808e 0x90c1c68a8f1182 0x207c584832f0ade 0x1b2c56f8573008e))) (q (q (w 0x106453e42439216 0x2aae2a48adf0ae6 0x108441284330bbd 0x2bfc1c6825b1182) (w 0x2aac121856f0ae2 0x2b7c2a4890b0d96 0x90e40d8819145e 0x14ec3a58ad51049)) (q (w 0x28be2348af69183 0x238437788c11035 0x28bc40b84e90f02 0x90c410890b0dbe) (w 0x15cc41388190986 0xe445894047808e 0xe462a283e50732 0x15a421b80151625))))))) (q (q (q (q (q (q (w 0x11c1c88421084e 0x27cc41183e50a8a 0x1b2c37487030e5a 0x208448587510e9e) (w 0x209c40c881b0486 0x90e0bb81cc808f 0x2bfa1c8c755145d 0x4840dd439994f6)) (q (w 0x29c0f681ce8ae7 0x6043e187a30eab 0x15ba460c1770316 0x1f840e84a7b8752) (w 0x24bc3b08a55014e 0x7540ef81e90f86 0x295605381ce925f 0x239c497c4a1125d))) (q (q (w 0x11c40a84e90f02 0x297a555c4c31036 0x13fc08c81770366 0x1b7c37481d50956) (w 0x297e234890b11ce 0x209c40d8aab102e 0x28044034aab8986 0x2aac40c480780f6)) (q (w 0x2b7e2a485769557 0x208457bc5450ac5 0x10ac4a28b0b871a 0x2bde1c68af6961b) (w 0x117c5498b0b0971 0xeac47d84be9617 0x2c3e2fe864291f7 0x2c341ee8b0b09f9)))) (q (q (q (w 0x2a3c143863e9617 0x20442be83370d6e 0x176417b82fd104a 0x1f7c409881d0c36) (w 0x11941fb85ff0af2 0x17ac2f6838b04ae 0x15141c683a30ad2 0x17cc2fe8821093e)) (q (w 0x2c2c2bc861914f6 0x205440f88230a92 0x1c0c48586e9008e 0xcde41387510e5a) (w 0x2042586c381161d 0xd143c04237846e 0x1bbc29e8815125e 0x11c19b843311c2))) (q (q (w 0x266219bc81b1556 0xfb2587c0a3013e 0x20421f6c86d0d7e 0x39431881370672) (w 0x204c215838d095e 0x1afe02388150fbe 0x18c42bc839b0ac5 0x17c42f980eb0c32)) (q (w 0x17ea075c5450bd6 0xe6e2f585f1061e 0x29fc22785fd0715 0x167446188250896) (w 0x10cc07588210736 0x21b41be87350d7e 0x207440f882307c6 0x11c40a87df1026))))) (q (q (q (q (w 0x1c8c26284c90c0a 0x1cb438186df11c2 0x297c26687810ea2 0x13f427f804907ba) (w 0x209c234890b0dd2 0x2aac40d8337102e 0x3ae2668ab48093 0x18f219bc3390731)) (q (w 0x17c4408803f05fe 0x117c0a487e10d7a 0x7425c84bf073a 0x158c2b2838d0776) (w 0xe6640b87df1026 0x10ba024c0491031 0xea44a288fb157a 0x12a400d839e8b3b))) (q (q (w 0x3e425f439f8956 0x167654983a90b3a 0x1af61c083a3093d 0x1e0235fc0590859) (w 0x130c26e84bf15e6 0x23ee46a860e9187 0x2a0c22f84fd0dce 0x9c1fa824b070a)) (q (w 0x29d426183d700b6 0x20a42ce8945085e 0x97c2bc88230092 0x152453d83a90aee) (w 0x1b9e40c8047102a 0x206c29b88fb0de1 0x12421985791052 0x20542a48a7b0dce)))) (q (q (q (w 0xc2f146e7808e 0x137446184bf0f02 0x15dc12f86e70986 0x20a440d83a914f6) (w 0x11c40a85490092 0x1b9e52f88188bc7 0x178c4d68827102e 0xe722f1c0491036)) (q (w 0x1594336801d0d76 0x15ec221843f0bea 0x2074412870511ee 0x1c0c41080471026) (w 0x117c26048c38ea2 0xf7402d84fd0fc2 0x1e8a3f0c42b085e 0x79c54d82e915ba))) (q (q (w 0x1f0c21680a70ec2 0x168c1508a8907ba 0x284c2bc85ab0bbe 0x1f841c683a30ac6) (w 0x1e040ea8821103e 0x14dc46187e1925e 0x1514023881511ce 0x242c37488e10dde)) (q (w 0x1d3c4f987510e06 0x230e25088291042 0x2054412857b1615 0x1c0c48586e9008e) (w 0x206441388210ea2 0x296425e48f78986 0x17ac2d1845f09f6 0x2c2c50986070b56)))))) (q (q (q (q (q (w 0x1af43c088f70fc2 0x206446184c309ba 0x15140238815103e 0x1c0c48586e90cd2) (w 0x1d3c4f987510e5a 0x1f8641388291042 0x117c3b08ae114e1 0x181c41285eb08a6)) (q (w 0x13743c083990af6 0x10cc29b853d0986 0x11c40a84a10fc2 0x1c0c47086ef0a8a) (w 0x20a441087510e5a 0x27844124399904e 0x1f8641088e10e7a 0xe6440b89ad0dcd))) (q (q (w 0x1aea1ccc8271046 0x178c1cc46bb8cda 0x2a3a024c0491036 0x145a1ccc36506c2) (w 0x8bc2b245e38702 0x4d40df422f8b06 0x230e013824a8dcf 0xce649783390f01)) (q (w 0x140247bc4051415 0x2a3247dc90b0dd2 0x4640e887c3159e 0x24543e149e183aa) (w 0x29c622589d494bf 0xea44a2880b085d 0xdfc1c284ee9017 0x29d602f81ce89df)))) (q (q (q (w 0xe8c4074a898862 0x2a6e0f78372951b 0x7540f38ad90f45 0x44a555cad50f02) (w 0x1acc39b411385c2 0x2af62c58a7a956b 0x1832567c3ad0861 0x9ec2d44ad58e7a)) (q (w 0x29c03d8a5e95b3 0x10cc3b0842f14bf 0x1bbc334853f144a 0x11c40a88e11216) (w 0x123423c4add904a 0x94585ca4715e7 0x1674217805b1332 0x2a4a02dc3a9128a))) (q (q (w 0x16761d484bf01f2 0xea440d8add1031 0x2b7640b8047102a 0x6b412580f31505) (w 0x16c2048027070a 0x97c4a2842f1016 0xea42a4856f0aee 0x124424b8a929507)) (q (w 0x112c2e8838b0c4a 0x278c12f8b111506 0x15242bb856f157a 0x1e8c282881f15ba) (w 0x206c02488190a16 0x205c02388150752 0x3f407a8a46892f 0x2a0e20183f493c7))))) (q (q (q (q (w 0x2414403843100be 0x16c219853f0dee 0xea424b817713c6 0x11c40a88171036) (w 0x159400e8562892f 0x13d42d18b130b82 0x20842a287e10736 0x272c4f9890b0dd2)) (q (w 0x1cdc3a887030e9e 0x207441284430d66 0x206c28485071026 0x1bbc29f88230092) (w 0x18f23f0c81b11c2 0x158c38f846f003a 0x16cc51a827b0aca 0x16a42ec828d0af2))) (q (q (w 0x203c1ee85b50b46 0x14243ef88130856 0x208c2a285bf1032 0x28dc0c881008e3f) (w 0x4342f982f10172 0x17ac2f8800908ea 0x13d405f842d100e 0xe2c22483dd09f2)) (q (w 0x16ac2da86cf0b46 0x15e41e085d90cda 0xe341d183ab0ac6 0x1c0c29f84330e3e) (w 0x19a437489f31396 0x242c3a787510dde 0x16fc411854511c2 0x207c24b88210fc2)))) (q (q (q (w 0x141c2848813103a 0x142c3d18817104e 0x124282881b1032 0x92a178c047102a) (w 0x12fc12f802b0652 0x130c1d485770ade 0x2c4c2c382368893 0x117c27a84f7097a)) (q (w 0xf1430c85f30bd6 0x158c2b488290af2 0x130c024881b0e0a 0x242c37486690a8a) (w 0x1c0c3a789cb13e6 0xe6a24bc8210ea2 0x742b2857b14de 0x1acc3558737073a))) (q (q (w 0x125c1c683bb10da 0x1424409881d104a 0x205c40d80490a0e 0x272c2a284c3008e) (w 0x20843a887030e9e 0x289c4af8aae892f 0x20458945878bfa 0x29643e184f9037e)) (q (w 0x1e0425f8119028a 0x161c41484d909ba 0x112c22787610716 0x141440f871f08a6) (w 0x130c40c850b0f46 0x2b42040c8230a8a 0x2a1430385eb09ea 0xf14359870d0e3a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc040838d0ac6 0x27cc4e58703092e 0x1d3c3a886690dd2 0x112441085451216) (w 0x205c17888230a92 0x11c40a8813103a 0x206441385070a12 0x23e2040c81b0092)) (q (w 0xe7a178c56f07ae 0x110c224c86d0d56 0x242c37786df0a7e 0x204c40e882511c2) (w 0xcbc1254497808e 0x176412d82a1151e 0x1bc429f84330bbe 0xe341d684a90dba))) (q (q (w 0xeb62c5856f0ae2 0x163c2da85f3155d 0xef42b7880f0c12 0x23542548449071a) (w 0x207437786f10db2 0x161e40a855f1026 0xc6c3718aa10359 0x18942f9860315aa)) (q (w 0x16d41ee84091622 0x203c215858f070a 0x20a42a488190ade 0xf7452f842c8b47) (w 0x2c42303c8c10a06 0x163e2ec86250b1e 0x64403b810d0359 0x24543e18a01015a)))) (q (q (q (w 0xc40b1410d80f6 0x40c0888781024e 0xfc0d6818d0c7a 0xfd402f80550a06) (w 0xe2c086842d07ba 0x163c2db85b50c42 0x181c3b084450d6e 0x197c4c18ad50be6)) (q (w 0x1b8436d86d9120a 0x168c1c683a50952 0x207440f85870a7e 0x1e8c28287df1026) (w 0x125c1d688290a16 0x12428485070abe 0x209c40c84690a92 0x11c40a881b0102))) (q (q (w 0x11241de860e821b 0x1bc436c88d50952 0x2074219853f0dde 0xeb4414855f1026) (w 0x157c24b810d102a 0x1242838509008e 0x209c04084691036 0x18f2086c5491032)) (q (w 0x39c35b8b1307d6 0x12a42f8801b0726 0x1ba44f989cb0956 0x1514485874f0dbe) (w 0x2074411810d1042 0x141c28487df1026 0x204234881b0092 0x1892086c819104e))))) (q (q (q (q (w 0x1c8c2e485ab0c26 0x124282882511c2 0x152419b858b0af2 0x142c3d183471622) (w 0xe6a093c81b0092 0x208c2a2874f1396 0x1e0439b81271042 0x26b426484cd0d66)) (q (w 0x11a4086852d0996 0x142428380810942 0x206c409881d1032 0x92a040c8270092) (w 0x2ad41cd410d84b6 0x58e203842a824f 0xcde5878a0114e5 0x27841c9c4690955))) (q (q (w 0x206402d8337102e 0x2b0c281405b904e 0x10b421783dd0752 0x9840898780875b) (w 0x1f0c1b381df06e6 0x23041d68113814e 0x6440d443ad83aa 0x1e043e1810906ce)) (q (w 0xeb43b081e903c2 0x242c36f86e900b6 0x1e8c29781d50a0a 0x209c40c80490a16) (w 0x11c40a881b0102 0x6bc034819680b7 0x1e0408883670352 0xeb60ea81b103be)))) (q (q (q (w 0x64c4cc83f5159d 0xcdc1d687c30eaa 0x205c4f084ac866f 0x1126218838d0752) (w 0xfd422480cf15b5 0x11441c583370012 0x33e0ea881f089a 0x180c54782a10c49)) (q (w 0xdcc1a2833b0682 0x26bc0f4878106ce 0x242c36f80cf0ec2 0x16c282852f03aa) (w 0x12440c850b0f46 0x11c40a881b0102 0x2c4c19c823680b7 0x11a4414857d102e))) (q (q (w 0x140c38285630ad2 0x10b421783dd071a 0x1c0c48586e9104a 0x1d3c4f987510e5a) (w 0x230441088230a8a 0x205440d80810092 0x75408940cf808e 0x64c3fc89988227)) (q (w 0xeb43e1875503a2 0x268c3c0423783aa 0xfd421883b5125e 0xe2c11b80050012) (w 0x44c067844d08a2 0x1e8c4138081103e 0x141440d88190a16 0x16c02388150092)))))) (q (q (q (q (q (w 0x35c1318b10819f 0x292403481ab01b6 0x98e23484a8846f 0xb24414857b0b9d) (w 0x1e041b38373068a 0x1c8c067876103d2 0x75402d882111c2 0x142c3d180810a66)) (q (w 0x209440d80491032 0x189418d81ae80b7 0xb941758b11151e 0xfd42da84090bba) (w 0x754089842d046e 0x142c3d1805b08a6 0x205402485051032 0x1d8440d8081008e))) (q (q (w 0x206c040805b1556 0x1260a581cc808f 0x176202dc35f0349 0x16dc55640818c2e) (w 0x18b44148081019f 0x2ab2040c62f104a 0x33c2ee811385c6 0x20943168829046f)) (q (w 0x17fc312431b8c5e 0x28e41718399151e 0x207c27686170bb6 0x4843724337819e) (w 0x102c22d81f50f86 0x189440887810a0a 0x7543098335068a 0x175c2ca839906e6)))) (q (q (q (w 0x208c1f280cf07a6 0x44c2ed4339902a 0x20a418d80cf0672 0x206c31788250c5a) (w 0xce649f85388637 0x28ca18dc31b1031 0x2aa43ab43ad8242 0x191c1a9440987ca)) (q (w 0xc6e18d80468893 0x18b441483370101 0x1892040c62f104a 0x33e0678a270732) (w 0xe3419189df0ac5 0xcde50684b90232 0x205c1ccc1290e8d 0x20443c082fd066e))) (q (q (w 0xcd41a285450302 0x186441388230af2 0x123c3d18505103e 0x29fc41080cf0a26) (w 0x112c227838b0bfa 0x20a44128081046e 0x11c40f862d0c5e 0x11e40d831b1032)) (q (w 0x1762040c63b0e6d 0x29c0e842378c22 0xcde0c084fe8637 0x113601580f90415) (w 0x12fa228c1910fc9 0xb6c16244979532 0x161e28588328a5f 0xeac25f848d11fd))))) (q (q (q (q (w 0x64c228458f942a 0x168e0f3883288a3 0x114c21645c98f4a 0x60c0c3863c8c0f) (w 0x3400587e48c23 0x10ec3b1465f906e 0x9c15d810c8d9f 0x1b662858a4a821b)) (q (w 0xb1232fc0070cbd 0xb1a2b5c56b0bae 0x261a36dc9ed049e 0xb1a371c26308d2) (w 0xa0a14bc2c5052e 0x48c4ac46e58536 0xb7e16f82c48e0b 0x12a2386c0b7085d))) (q (q (w 0x108a38fc503130a 0x20dc32f47619302 0x1f140ef88328cbf 0x1f7e1708a688f87) (w 0xd8c3f0c35f0cbd 0x9ac1ed801e8ff3 0x97c127401f81be 0x24d405286ce84d7)) (q (w 0x29c41643db9022 0x6a415180768d9f 0xd0432f4807834e 0x14940de48138676) (w 0x1244301481582f6 0x207e0f3879c903b 0x12fa410c35706a5 0x15a2226c4b9089a)))) (q (q (q (w 0xb5c4d2482393be 0x185c2cc48258436 0x189c34382b49053 0x245c05b89c28d0f) (w 0x24be57984be9183 0x83a49ac1531285 0xac14b40f781ee 0x86c141420f8006)) (q (w 0x256614b86db049e 0x10ba4afc6db00ba 0x261e37f89859506 0x5cc1c2833509e5) (w 0x176c14d800c9333 0xb7419682c31347 0x231c39e8a051122 0x152c44985450ad2))) (q (q (w 0x222c4cc8b09112a 0xe8c1c682291182 0x244c4e183a913f6 0x3f425e84c3047e) (w 0xeac1d4820b12be 0x74c48989c3130e 0x223c460891703a2 0x1741b882c2918f)) (q (w 0x7440e988c7135b 0xa5a463c8c1122e 0x231c4efc2c700ba 0x231e460891703a6) (w 0x1bfc4f0c8fd085d 0xb12500c3ab142a 0xb1c02e81cf06e2 0x83c489814d1286))))))) (q (q (q (q (q (q (w 0x28364608917118e 0x18ca51ac2fd1125 0x5344a186338326 0x231c1078913122e) (w 0x26bc24f4a379182 0xb741d4842f07a2 0x275c13682c30db6 0xbf4193868f0d36)) (q (w 0x83c08c81f51126 0x55441988c11386 0x8a44898917118e 0x28dc3d78181141a) (w 0xea436d43d190f2 0x73c02f805d0dfe 0x5344a183d113af 0x244c463820f02aa))) (q (q (w 0x83e48b88c11386 0x130425e83cb0765 0x83410582c687a3 0x2dc0a98a009183) (w 0x25644cc83f4918f 0x1bcc16149598746 0x256425e46f38db6 0x1fc44f180fd0982)) (q (w 0x2dc0e981d100be 0x21f428d8867118e 0x245c4e1820f0a32 0xcb44d1845c92b3) (w 0x2664584859903ea 0xe8c195823f0572 0x3ec07e84bd0de6 0x1bfc1d487f103a6)))) (q (q (q (w 0x231c0e88959141e 0x146443e851b10ce 0x245c4e180b7041e 0x256437f83a912be) (w 0x2dc0e9887d118e 0x146443389171386 0x74c4d6820f0a36 0x245c4e180b703a2)) (q (w 0xea403086da8573 0x221222ec42f085a 0x208c19346f385fa 0x247444282fd0a8a) (w 0x18444086ff071a 0xdc416282c30452 0x5544188119016e 0x231c15c814d0fe2))) (q (q (w 0x146443e851b10ce 0x275c48b89c3041e 0xae40aa814d0fe2 0x2dc43e8867118e) (w 0x83c28d85191386 0x2b4544420f922e 0x54c0a687f08573 0x7344f187108dff)) (q (w 0x245c15c86ff03a2 0x208e48989c30752 0x15bc2bb825f0495 0x1c440598a188497) (w 0x25660aa81d1039a 0x244c4e1820f122e 0x2714441495f9046 0x98413488870bbe))))) (q (q (q (q (w 0x143435649998686 0x1e2c1fb812500c6 0x2c2419280c50a82 0x24ec32a893709d2) (w 0x15f43408685110e 0xb3c34382b50e86 0x1fbc43d8627088e 0x130c0f38233108a)) (q (w 0x24ec37983208a83 0xb2441485de8d0f 0x220c3438681056a 0x10a426189990a82) (w 0x1eb426084bd0746 0x1da40e6819101fa 0x1c4405386ff01c2 0x254448b807b015a))) (q (q (w 0x8cc43c89131386 0x208c4fd820f1032 0x22022a0c95f1062 0x252c4ec868784ee) (w 0x74408c83250d26 0x20841b946f38466 0xac2156c2c9055a 0x1a6c37982ad0d0e)) (q (w 0xc94349868f1296 0x74408c88190466 0x20c42a081cf02ee 0x245c41189fb12be) (w 0xab44ec4541841e 0x1a6c44782770562 0xc94349868f1296 0x5344a681cf02ee)))) (q (q (q (w 0x270c20c891302a6 0x146440d8233122e 0x2242156c20f0a82 0xb2445f85790bbe) (w 0x252c47982b50ace 0x223a343c20f1036 0x28d419346f384ee 0xe3421486870d26)) (q (w 0x1c4405380fd0982 0xab40e881cd00f6 0x8cc48b89131386 0x83c2a085191036) (w 0x1a4c51a8320855b 0x13041c684290d0e 0x1ec38880a701fa 0xab408c81d1039a))) (q (q (w 0x206c48989c30466 0x245c10785410a32 0x5344f181cc855b 0x1bfe0a981d08d0f) (w 0xae434387111286 0x244c4e189170752 0x2562343c5410a32 0x1a1c48989c3041e)) (q (w 0xab44194743922e 0x146434389fb0e86 0x123425f42ad8a82 0x7321d5c3ab142a) (w 0x5343bf4541829a 0xea42bb46878f12 0x20861d4824a8e87 0x8cc13b854513a1)))))) (q (q (q (q (q (w 0x146440c88811047 0x1ca45804829841e 0xea441488310e53 0x1284218838d123a) (w 0x25dc28c805f02ee 0x245c10782ad0386 0xb3c0fa87689053 0x1464414888492b3)) (q (w 0x245c0fa88be9053 0x20ca4afc20f055a 0x5dc44987291046 0x206c48b82ad0386) (w 0x8b44e34999841e 0x266444749a3846a 0x28244fd8431071a 0x20a64bb805f1052))) (q (q (w 0x206c4fd88231125 0x5dc419888f041e 0x13041c6820f1422 0x266615689170386) (w 0x20c44fe88231109 0xe344cc85191032 0x3f44fd8a110982 0x83c41489e301f6)) (q (w 0xab448b81c302ee 0xeac00284789033 0x70c40c83ab942a 0x9c20e1c2ad122e) (w 0x20e15882b50106 0x9c61ba86bb0739 0xdd641985191061 0xe7648b81c3123e)))) (q (q (q (w 0x225235dc9cb0bdd 0x2882320c95f0c82 0x245c320851912b2 0x157c2df82ad041e) (w 0x12cc58684788c83 0xbfc4b180829033 0x26ec2bf870905ea 0xe342f986490ad2)) (q (w 0x16fc35e84b90c86 0x20e2a282330abe 0xbd625a84e111fd 0x16fc44288190105) (w 0x211443d81190abe 0x211c041889285ff 0xbfc32485190aa2 0x53440c82330232))) (q (q (w 0x2c3424f838d122e 0x20e4a8855f0b7e 0x20a17fc9630561 0x1da2041c39d118a) (w 0x20a2bfc76b0a32 0x2c3435e838b07e2 0x157c2df864105ea 0x7d42bf82cf12a2)) (q (w 0xab448b839d0232 0x25dc1078a8b13fe 0x20e48b814d02a6 0x74a17ac2fd0641) (w 0x20e0e189170106 0x155c2ac8a7b1131 0x19062a4824a873b 0x245c0e1891f02a6))))) (q (q (q (q (w 0x20c4fd820f0752 0x20661078a8a8c93 0x10bc32488fd148d 0xe744fd83a91412) (w 0x278452340838106 0x220a324c3a91412 0x2212411c8910a32 0x74a414c8930a32)) (q (w 0x2752462c9170386 0x10b247ec42f1246 0xe8c493838b07e2 0x20a21d1c8fd0752) (w 0x1c2434b832705fa 0xea44fd82330ace 0x70c48f8375071a 0x245c46281191032))) (q (q (w 0x15144f543f18af2 0xbf44fd8357069e 0x20a413b824b0c4a 0x124424789ff0a92) (w 0x10bc25c83dd0ba2 0xdd410783f10862 0xe8c40c81c3123e 0x23140a9814d12ee)) (q (w 0x25440418823122e 0x221c28c889487e3 0x23f62a288288acf 0x9dc21883dd0b51) (w 0x27ec2a28569071a 0x20642a4882914f6 0xea42ba492393fe 0x8a411989fb0aeb)))) (q (q (q (w 0x152441049279032 0x1c4c479892292b3 0x46449383250d26 0x247c462837507e2) (w 0x248a1f8c9170386 0x1c4c39e860f0af2 0xc94349895311e6 0x46440c86270466)) (q (w 0xe8c27085670986 0x70c48f837512a2 0x245c0a9814d12ee 0x20c41188c507e2) (w 0x20c4ac89fa8107 0x54c0e1891f041e 0x12fa041c917118a 0x151a0e1c3d7079a))) (q (q (w 0x27cc38043a38466 0x20e04189c287e3 0x231639480271601 0x15da491c4c315d5) (w 0x2532493c0270052 0x20a4acc447087a 0x111c45c47118e22 0x25de27984bc92bf)) (q (w 0x83c50880ff066a 0x20c4e180b3038e 0xab448b81f30e22 0x8cc3a089d89333) (w 0x1d044cc83748e83 0x1014205842b071a 0x20c4e1807b0716 0x26b64fd881912a2)))))))) (q (q (q (q (q (q (q (w 0x26b423a84950979 0x245c04181c70e22 0x249454649ad855a 0x270c4d689bb86fe) (w 0xab448b8083038e 0x26b64ff881904ee 0x208c2d2870f1409 0x166431285df0b56)) (q (w 0x27ec1b8833106de 0x27942b382ad0986 0x26ec4ff89511612 0x3fc25e83050852) (w 0x83c4e180b31422 0xe343a083750e22 0x71c03d881913f6 0xc1615689170106))) (q (q (w 0xdd418283851331 0x206403d838d0e82 0x71c4e189bb13f6 0xc1615689170106) (w 0xdd44ec82fd0e55 0x130422f80ff1422 0x83c4d68829060a 0x2cc15681c700f6)) (q (w 0x1c4448b80831386 0x27fc40c827713f6 0xc164ff89fb11fa 0x270c18283a915bd) (w 0x83c18e8640860b 0x245c4e180b30752 0x26ec27945678106 0x159c1ba8173066a)))) (q (q (q (w 0x82c523859d091a 0x71c05980ad060a 0x245c04189c3055a 0x15a42a289fe86eb) (w 0xe3441489fb0452 0x94450880ff0982 0xc14105820f06ea 0x245c0e380b3015a)) (q (w 0x159e04189c3055a 0xad416785df1045 0x10a42b3870912c6 0x97c12d80ff0982) (w 0xdd4128824d1422 0x1ec10788190afe 0xc141058229014e 0x71c4e180b3015a))) (q (q (w 0x20e15689170106 0x83e001800902b1 0x2232041c0831225 0x162c2b8425b8466) (w 0xc162198a3e855b 0x285a1bac0b30e99 0xf341da45678452 0x1906154800a8aff)) (q (w 0x18e0318065138d 0x1d72032c5450bd9 0x1d92387c08b012e 0x1c3e38787c9010e) (w 0x26a2388c43d0b9d 0x96c419472b812e 0x10e43b0853e84b7 0x252402347418c5e))))) (q (q (q (q (w 0x206621c84228ec3 0x19ba411c62f14a5 0xb6c3ba482993f2 0x2c00386ec91fb) (w 0xb540034913914a 0x2c40e8491785b2 0x82c16049498282 0x25460058007041a)) (q (w 0xb0c1608057156d 0x26b62348a4a9333 0x11e24a8c00d12a1 0x2c35c49bb891e) (w 0x1f4c00687d3000e 0x2ac05882189387 0x9fc058820c8433 0xb5e16b82c1058a))) (q (q (w 0xb024e2caef0761 0x2afa4e3c26104ba 0xb4410a41f183e2 0x271456f42d18d66) (w 0xde01b8174938b 0x20924e8c0fb0655 0x2c40e949d58b6e 0x10ec223886093af)) (q (w 0x1e8c0f2878093b3 0x278624684f28f47 0x27ae3de84dd0ef1 0x27e644384dd0f15) (w 0x1cfa4fdc1c30b31 0x1458149fd888e 0x27f60f489fc93ff 0x1082500c6fd044d)))) (q (q (q (w 0xf942114a0587ca 0x15060c88540941b 0x73c4f6805d0505 0x28560aa897893db) (w 0x286619e8343000d 0x55404e80a112f1 0x28d605e81d29443 0x11e44bb40f781ee)) (q (w 0x20e24bbc37f070a 0x103c03c4a378a8a 0x11aa207c0d501ba 0x1da1efc3e707be) (w 0x104e0d281a90826 0x28fe49382470589 0x2926012802b0589 0x1ae2529c38508b5))) (q (q (w 0x14f252cc09f0146 0x1641414a5f8872 0x86c4e38a69858a 0x108a4e3c26104ba) (w 0x148c1f2890b0d96 0x29ce39685f094df 0x29fe1a1833d1385 0x17fe2ff83150c49)) (q (w 0x1f32541c45303fd 0xf942804a8987ca 0x115e22b838a9517 0x185c13483d70b35) (w 0x2a3613b85a487af 0x10b22c8c5910ae1 0x237429c4a998152 0x1334313850b145a)))))) (q (q (q (q (q (w 0x2b8c1b586248c4f 0x151447a862886d7 0x23d60c088fa91bb 0x23ee001802f0899) (w 0x1e321e9c3d30b35 0x2252516c4cb09a2 0x2a86516879b099a 0x2aa643484dd0f11)) (q (w 0x122555c4dd0ef5 0x21da4e8c14b13a2 0x12f2557caa11552 0xf345364ab581fa) (w 0x13343ca4ab78972 0x13344494abd911e 0x1641604ac38f32 0x1176057845c959f))) (q (q (w 0x270a567cacf0589 0xb12568c2e905c6 0x1c9a56ac26504be 0x227450c800b001a) (w 0xea56ec343067a 0xb8c32f403b879e 0x10e441642e985d2 0xb9c32f4af3907a)) (q (w 0x23431e4b0385c2 0x5043f24b0f8d6e 0xa842ea4b11827a 0x26ee07e89ba8bab) (w 0x2aa2409c3331025 0x29c52c4a2d945a 0x50e0a18b1094b3 0x1e82540c5251501)))) (q (q (q (w 0x14841c947a1801a 0x7c60a081f08727 0x1d5a4eac22313a9 0x14ac54b47578a46) (w 0x24562928914952f 0x1b9a517c523145d 0x18b44e746e78a52 0x297e3178a5e939f)) (q (w 0x2c32368c3790da1 0xddc1f64aa98712 0xe46291839086ef 0x189a1f6c00308b9) (w 0x88c1b5445d83ae 0x189e2938a8686d7 0x1c7a3a5c62f0e95 0x80c4d1471f8a42))) (q (q (w 0x1f062a887c09347 0x1d4a294c5290e09 0x146c07547058a56 0x98e290826281d7) (w 0x2062272c4e50d79 0x147452f451b8a3a 0x1d0628e87408d7b 0x1d2a3a9c2231049)) (q (w 0x1484371474b8a3a 0x44e16e81128dc7 0x261a204c5270811 0xa6c2de4819816e) (w 0x18dc328809a904b 0x194602f83f48137 0x2b6a4c3c0251595 0x6442094a5f85b6))))) (q (q (q (q (w 0x42e004835f0216 0x104e28581811359 0x2a7a4d6c5450ac9 0x15b41354a878006) (w 0x24dc29d456d805e 0x1d6c21d87a8953f 0xb0456786e49597 0xcc419689508dcb)) (q (w 0xcc41968a8e95b7 0x15642ad85da961b 0x2c4e31085da9623 0x12fa58ac4290aed) (w 0x8fc4d243b38766 0x29a4160423f848a 0x1260c8804894d3 0x166a58bc05d1331))) (q (q (w 0x73a2cdc57115de 0xd943f64b198326 0x2c7628587689637 0x2302042c085018d) (w 0x215a063c14b02a2 0x1ae258fc76b087a 0x22f2590c0b5015e 0x2302591c8af0af6)) (q (w 0xb6448b800b001a 0x34390491785aa 0x22a4592c0070016 0x21e41c98868964f) (w 0x124425e4b299126 0x199e1f286669657 0x2cb6162854b085d 0xaa22f5c4690bd5)))) (q (q (q (w 0x34108407580ea 0x2cbe2ab80070016 0x10ba598c00d0415 0x47c31e4b33805e) (w 0x13041e58a0a966b 0xb3c3ae4a0b897a 0x2ce61ca87c8966f 0x1a1a59dc2fd0645)) (q (w 0x2cb2343c4a102a6 0x343bf4b2d816e 0x1e4400387910016 0x2c0038726967b) (w 0x83259fc89d001a 0x1fa25a0c00d000e 0x216c006800b000e 0x2d1624182709687))) (q (q (w 0x8cc2b283f11519 0x2d1e0bc87ac87e3 0x2bfa5a4c1bd122a 0x151443f4b4b8b16) (w 0x215c1f28878969b 0x2d1e0c58b46969f 0x16ac4a883f1019d 0x174c2bc83350cbe)) (q (w 0x1b542a286170c26 0x3400386ed0b16 0x16dc59f855b0016 0xc82067c343067a) (w 0xfc61198a8d13ea 0x9dc54689e906a9 0x1be40c08951155a 0xbf40678ae30fe2))))))) (q (q (q (q (q (w 0x164c2c586d50a8a 0xcd432f85ab0ba6 0x3400386ed167e 0xd0c2db855b0016) (w 0x44c16040cf867a 0x1c106820b151e 0x156c2db800d0016 0xfc2089c343067a)) (q (w 0x1b54106c2fd0a8a 0x33c08982ab15fe 0x340038b3f0dda 0x16dc32f8b2f0016) (w 0xcd419e855b0b56 0x120c55c40cf8686 0xef412c858907fa 0x15a42d485f10bda))) (q (q (w 0x9dc10682b10aca 0x1c4c479894b0a8a 0xc8434789cb0d26 0x2b74089c23305fa) (w 0x1aa436a83f19226 0x197c30285bf0d6a 0x162619e8343066a 0x197c30285bf07e1)) (q (w 0x226419e8343066a 0x1624003854d1092 0x22622c4c343067a 0x2c2a6884907e2) (w 0x197c30285bf0b12 0xfc619e8343066a 0x22644528113167d 0xfc4006854d1092)))) (q (q (q (w 0xcf432f86050b7e 0xaac5a583350686 0xcf41a18b2f066a 0xb74588895087e3) (w 0xd0c19e83f1151e 0x116c05b81fe87e3 0x93c1b582c5019a 0x93c567454d800a)) (q (w 0xe644374589842e 0x604247858914ca 0x20e428287b50a2e 0x22bc3c9836b10fe) (w 0x1b7c07587ae8b27 0x2cec3a386950302 0xb02354c12908d2 0x15941aa822904da))) (q (q (w 0x1a4c34788f30d36 0x48416b87ca8e8f 0x1d1c19083230452 0xbf44388a230a8a) (w 0x133449b853885af 0x1aa459d88790d2a 0xb5e04182d70252 0x604266833909fd)) (q (w 0x1e94417883308d2 0xb5e04182d71062 0x60427f8ac90be1 0x1e2423482fd0a8a) (w 0x1e2c3c187950ef2 0x1f6a16bc08305ae 0x21d4322845d13ae 0x224c3dd88850f32))))) (q (q (q (q (w 0x6542478a6505ae 0xc524836b0716 0x88c04185930b12 0x10cc2ed8579076e) (w 0x15342ee840b0a0a 0x11c205837303aa 0x184c2c586170c4a 0xcd42ed83b70bba)) (q (w 0xb8c0418343068a 0xb5e06783f106ca 0x218a03ac28500e9 0x4843c442858116) (w 0x11743224339826a 0x1eec442879910ea 0x44a22ec0831126 0x21c4437884310d6))) (q (q (w 0x1e4c3c781128a9b 0x21fa2c4c7850f2a 0x2204422887b0226 0x15362a685890d52) (w 0x20bc41684690811 0x153441d88311072 0x102422e87da8813 0x114c28b848f14da)) (q (w 0x10cc28285bf03f6 0x2592204c1d50816 0x20fc457845d8466 0x136c55d85b28b13) (w 0x140429c85a507c6 0x1c04374893713e6 0x15140c085630e0e 0x20d43d288330f06)))) (q (q (q (w 0x117441d88311056 0x25fc1aa45938106 0x1ed417e81810646 0x16242c9883910fe) (w 0x12e408c838d0b13 0x22ac2a68277097a 0x20ea2a6c839115e 0x162422e859384ee)) (q (w 0x19440ac81d288bb 0x12f225cc4310972 0xe341da845d0232 0xc00480ad0972) (w 0xa1c22d81ff00ea 0x75421985050556 0x102c28b848f08fa 0xed40fa8408876b))) (q (w 0x145c23e848f0a9a 0x10cc20581d506d6 0xdcc2bc858b0c2e 0x18742ed83b70bba) (w 0xcd430285bf0a0a 0xd941718287068a 0xb5e16b80cf07e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,70427603630808318149271692),(25,589385676642052962122825025625747024388106),(27,65289410570967669760229511),(29,896308694488260742),(35,11677712430),(36,824246703410618515),(38,129660024460957366941220875),(45,6678442016945235722380),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(58,4787153802823830214726680507973770),(64,13761568335255637671942),(65,95),(66,673463562802440916150167601159),(77,1582191371073917348503010435743750),(99,6752296548333794738314),(103,16712081645),(117,12618009843415447429145),(123,510085402036187522577743298694),(130,2028404385074964498368057458114566),(131,6383294111765882896523),(133,54710239738186688332193936),(134,100067437764751),(137,2434173912501107104704029318897711),(147,61479228978961233119319965065135325250),(161,716156463526002742),(177,1067467474789310662),(225,128107534688406),(229,5866758253904959512715),(248,87421443252359),(256,80273610948643),(261,91819019944070),(262,4243237584543737634863),(263,963870386017198219),(264,124804368777350),(266,14905419600110310195234),(267,95117554827398),(268,815247750492995727),(275,194621209362531),(279,13208413748962376736809),(283,9187582063123053093072),(284,10846928735012546469894),(285,10847144907794660253702),(286,10847144912192706764806),(287,614091105974070521880817033383),(289,87971601760283),(293,8523413684433464967302),(294,1035923583082487942),(295,1035927981128999046),(296,1035927981531652230),(301,1035927976296177703),(305,12618090910408166268998),(309,1049465169229701254),(312,247614002861602096447494873094),(316,13872528070710057959509),(318,10994736874783114616842),(320,11678351531),(321,11544125578),(322,927804198555361295),(331,96218408665226),(334,103915594293390),(342,1121528813870399654),(348,932353985255563403),(360,153824246902122092289668271055942927532049),(363,16712081629),(367,1085463728604979342),(372,1085467577835462710),(376,74962256293719262833090758),(378,170432020275238),(383,1950085030084952102),(385,11289920813158069854226),(386,132502963167313),(387,12215287987),(388,12081062034),(397,932333094467453073),(411,12765570287955625000989),(412,963853886832238615),(437,1099008064873668765),(442,1040445877024710791),(443,262473514573395310948597170186),(446,14794739153262386675778),(456,38689869442725882091987023),(457,12618090910408166268950),(460,34760011924705549868023833),(461,112443752355270242096283730),(462,125908511481958),(463,6937391252185562137352696987500616),(464,6775131975356348764950071230414920),(465,13060772240176380764199),(467,127008090284233),(469,118211392749703),(470,28411786127989469291421710),(473,69521204589668203077222534),(475,132506990485680),(484,8486466158039661658246),(488,8486470663288824971398),(489,1117024664621293736),(491,16108036313),(493,55011991501149145550733358),(495,2028466291749516073564784185065478),(502,7933036814229268979851),(503,12175328519691929477130),(504,16712081580),(505,130305953980554),(519,435806883542358030672054009992),(520,1085489020191482032),(521,316947410253449497213042688029),(548,238048294289434),(550,972895730300936330),(552,6715331001493094449206),(555,8892357580805304320145),(565,2028466291749516060052333485178886),(568,12470404365078758055954),(569,12470512451469814947858),(587,827009236169668756929677746190),(591,118761685942470),(605,68916704763853643288092819),(626,136903627759817),(629,1121521666105114777),(630,125359158403281),(631,136354006221005),(648,247616118703174372530829410332),(653,12322934001327489499150),(660,26599578080260235488075790),(663,96218408689806),(672,968361891486474387),(675,194620672491619),(676,227),(677,136355079839911),(688,132506722107537),(691,100615380688935),(693,72846377854976078946623630),(694,128106460790951),(697,86441664338047417159204889),(698,1044962121573064870),(703,1049465171377447046),(707,819706265579470877),(711,8412683685340961161351),(712,1121523315976249510),(713,100059182391339),(715,1080992019110232232),(716,1117020816129196200),(717,9150666051479267508390),(718,1040450275608486035),(721,819684821210210321),(728,269902968788159846498022473772),(729,1639371844329504812),(734,131957301805228),(740,819740897712545809),(746,15906513073),(753,121509726724252),(757,13651113095330339184727),(764,1675403390463148084),(765,1675405039931916340),(767,136905037152437),(769,136355885252788),(771,1085481323206942862),(776,15089733908563597942790),(787,103375480398456633684475911),(788,28455207006),(792,14351864145614343323654),(793,87421711663243),(794,14499438098204019736582),(795,14647012050793696149510),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,4787213223945863495938016134922379),(801,75264635363109006095352008),(802,4722803383716721328160),(803,3547451),(804,8523422700980246069390),(805,14499591230488700059682),(806,3350797),(808,13691871387),(809,3481873),(810,3514641),(811,3186967),(814,3514649),(815,819754099772031030),(816,3383583),(817,2842911),(819,86744375583969815250460686),(820,3514655),(821,19261292638),(822,14499591248083033849922),(823,28992077918),(824,3187043),(825,788217906391629963),(826,3186983),(830,2892079),(831,2973999),(833,20335034462),(835,7932816107608877383704),(838,2892087),(840,1914089222441615402),(843,3547447),(844,2892091),(845,3416379),(849,87421510336535),(853,3187015),(854,2028448957264014187361744988487686),(855,14647165200672710262850),(856,3318099),(857,14942313105852063088706),(858,80273610948709),(859,15052993570294320398402),(860,711649014735487006),(861,1878064824006098994),(862,12987016787981905813536),(863,936862535503929483),(865,262466865186225991416331452422),(866,3023183),(868,3481935),(869,3514703),(871,6715330994895218917430),(872,282280555275775397087943393298),(874,1035908187906162790),(876,316941969865886788396133883930),(877,8486322025257252274310),(878,3449175),(879,3514711),(881,34760011924706101771681818),(882,130303940485286),(883,10551929453568162258958),(884,3514715),(885,8412566572510404124811),(886,80273610948722),(889,6442836011),(890,1080944184179867760),(892,702641815480746012),(895,968361891486351495),(897,3449191),(898,316940156329556390618482655263),(902,936862535235526815),(903,927828394320977935),(904,111225898279992691517685777),(905,3481963),(911,27506309415048039130251290),(912,1116972981198831736),(914,3481969),(915,80273610948714),(916,8486326528305781686406),(917,38689094571364202219560982),(918,3449203),(925,10551929453568162258970),(927,299615645461932319830211559449),(928,34155733468823776722681870),(929,1040455773166624934),(930,4722762847470307696671),(932,576527280542302296),(933,508960090381549647),(934,1040445877024571527),(935,27918336094),(936,28186771550),(937,9150670557827942441133),(938,932332544577454225),(939,100949254004974105169363023),(943,2842959),(944,11437765008666241982514),(959,684627416971264024),(976,1026919683100868776),(977,6420169582762187407393),(992,2454431560583041301546289728946210),(993,819741997224173593),(1007,95118494507153),(1008,6973689009563667505206),(1010,819735405792378934),(1011,1035943925054292115),(1012,927821796849270862),(1014,963869287847886934),(1016,80273610948698),(1018,810740302641627182),(1020,851280396406726710),(1021,125903880405126),(1023,74962293182703809416765640),(1025,232756606401022273084432007182),(1027,544755278406032920444406988938),(1029,1040449725382910156),(1031,114363102494918),(1033,11543978038),(1034,10551947455322220896270),(1036,932353986262196362),(1038,136355885244596),(1039,5829873742162616893457),(1040,69823804979453883109982342),(1041,13577312604388730871887),(1042,131957301805227),(1044,576512433376870442),(1078,14315123807345938333762),(1119,783705507583754289),(1120,788210208669253766),(1121,819750800968704143),(1122,8486326528305781686415),(1123,8412683685342639022215),(1124,2548015),(1125,2941231),(1126,1117019159009239136),(1127,1117019161626460249),(1128,1117024659184681049),(1129,1288079523354763286),(1130,3449209),(1131,1026940026482163865),(1132,13872496542763753201752),(1133,126450682552347),(1134,38689869460746878073749542),(1135,13023824671998182866958),(1136,27717009502),(1137,1400689860977426520),(1138,24361566302),(1139,4722803383716721393696),(1140,4722789871818260496410),(1141,4722803383716452892704),(1142,8855473062466563088465),(1143,8855148803293056737310),(1144,2028448957264014187371642338213922),(1145,3481959),(1146,4722789871818260430877),(1147,1026942225639629000),(1148,74962256293719262832951494),(1149,118761685573767),(1150,97318524043280),(1151,8412692695292820635790),(1152,1666395090623021111),(1153,24764219486),(1154,3547423),(1155,11142297321521979711530),(1156,1080949679992873053),(1157,28723642462),(1158,2482463),(1159,846813858651195502013163159567),(1160,106389641527148872540037137),(1161,810742502202163314),(1162,1288079523354763278),(1163,1026919682966675598),(1164,1360145914559586318),(1165,91280319559469721832374286),(1166,932354531118497878),(1167,968374535870169230),(1168,16617114724944771795730637837180223498),(1169,118207567044679),(1170,118211527385238),(1171,127008760782983),(1172,10551974489564368805902),(1173,990879889489084556),(1174,968361891486441614),(1175,968389931650171026),(1176,5903674260600472125494),(1177,932341340871843994),(1178,7932816107058786025568),(1179,3514721),(1180,2744623),(1181,3449143),(1182,86745150360733360006496288),(1183,2892123),(1184,2580767),(1185,80273610948704),(1186,1040449725382910154),(1187,716150961873731630),(1188,788217906391621767),(1189,3481903),(1190,5866722219609308266574),(1191,716150962276384814),(1192,8412526042313250930856),(1193,3383607),(1194,188569935560726),(1195,2810143),(1196,48060188423039454460649489),(1197,2547999),(1198,7896026205551691227270),(1199,1080926589241925649),(1200,4722789847626051534862),(1201,3547439),(1203,792729753295634571),(1204,103365838479520),(1205,11745468576),(1206,1117010367546597430),(1207,2892119),(1208,932341891634380959),(1209,132503769030816),(1210,720663361889706131),(1211,9150553447189965881490),(1212,824241204979908742),(1213,788217356300238987),(1214,932341340804694166),(1216,2892111),(1217,3416411),(1218,932356736584630410),(1219,118211594018951),(1220,1049425583253798942),(1221,136350046101534),(1222,16644055153),(1223,136351656714294),(1224,16174653600),(1225,62871780463815627778539664),(1226,126450683011155),(1227,13208413754460270542886),(1228,792729753094414482),(1229,711631969956159518),(1230,63228831621216),(1231,85768349671451),(1232,136354877939814),(1233,2089335797133173826439968242941962),(1234,74962293209726508034556072),(1235,1035914786183626779),(1236,4722789838828884639758),(1237,16644964481),(1238,13208386729564038815782),(1239,131955691233424),(1240,136351657074840),(1241,132506721845357),(1242,968361341596418201),(1243,1035927975893524519),(1244,8117288055794293702795),(1245,14832787611),(1246,1855553423341846616),(1247,1414180314129186847),(1248,1400645325454360590),(1249,810742502202261534),(1250,8523413693231168536710),(1251,1433769),(1252,1693419988130209817),(1253,3416435),(1254,1360145914492403726),(1255,106389936675052951844421657),(1256,824250002012627091),(1257,1116988373153439787),(1258,1117025214175502509),(1260,1080977166776803345),(1261,13208332681418425950255),(1262,932333094467453063),(1263,96218408771726),(1264,1117012018761105560),(1265,1040449725315375251),(1266,136355885293748),(1267,648571126053855247),(1269,9150287705671201398812),(1270,6457135137853722058894),(1271,1414193508939915290),(1272,1630362445917274159),(1273,3416427),(1275,6235720152578331345032),(1276,1116976276981891161),(1277,9150634525731381903510),(1278,36574175471427285135073297),(1279,127005875232903),(1280,224308023312483),(1281,13577871088677286715472),(1282,100949253964441708053258310),(1283,170435509936150),(1284,1040449725315760270),(1285,8412710711340798935190),(1286,100949253964441708053258254),(1287,936862535503962271),(1288,8486326530506415587462),(1289,74962293209726508034818248),(1290,7932924197847889428614),(1291,100616455241779),(1292,136904499888263),(1293,12148146336),(1294,9150431837357522288792),(1295,720663361889640587),(1296,7932924197847889485967),(1297,117658213859355),(1298,106389641527148872540094481),(1299,136905573990569),(1300,6715398548333900587023),(1301,2596388618048186536226288233037846),(1302,117657945710681),(1303,103367400792108542938767439),(1304,2028466290842674116885172300431366),(1305,28411786127989469291397134),(1306,510083890325488161882828259462),(1307,8486321992267675230262),(1308,132506990739625),(1309,13355909257),(1310,316941969755201819257287737366),(1311,1040455770549117063),(1312,69823878608786598065922194),(1313,316941969755170267668999782422),(1314,10551960966121103007766),(1315,1040449725517127830),(1316,96768768532615),(1317,316941969902793790644325449754),(1318,716156463458951310),(1319,157783609982998),(1320,34760085549522019940515862),(1321,959381633421082768),(1322,932333094467485841),(1323,871548476862227118711013711904),(1324,932325396946477086),(1325,576512433376870426),(1326,576512432705716250),(1327,96218006134929),(1328,576512433041326102),(1329,4722789869067065245721),(1330,118761685926023),(1331,114363102478471),(1332,96768768704678),(1333,1950088878576943126),(1335,4722848418062922276878),(1336,1085492868750647503),(1337,1896078671618916402),(1338,914318695957905547),(1339,289712427268365160154757873716),(1340,13208413754460270772294),(1341,1044962122311327951),(1342,8560329705974532849870),(1343,136900741677086),(1344,1558296054712582175),(1345,72845492303137862524829848),(1346,7302553858654636807934968194465862),(1347,10470252679),(1348,711627570298839070),(1349,104576031423286146071388186),(1350,1630362445917470767),(1351,810743601982406702),(1352,100949475365906288218857546),(1353,1040450275608510671),(1354,87971601760395),(1355,10551893412126692425745),(1356,936862535503962257),(1357,103365905473693),(1358,127558852591655),(1359,129662016957052695708631072),(1360,136349643120727),(1361,4722789838828884672534),(1362,10737918001),(1363,132503768924305),(1364,1121528264047395029),(1365,5829855740962542395422),(1367,136353804386393),(1368,12322848430735546228806),(1369,118761685827607),(1370,972895727415115923),(1371,8597218685024632193230),(1374,83569997979735),(1375,720663361621205127),(1376,118761684885575),(1377,83570534850647),(1378,2068998919981883390543564107759622),(1379,118761685434451),(1381,7600761199081552486428),(1382,14462706768234112671750),(1383,96768768655499),(1384,1085466478122352670),(1385,132501889851537),(1386,128104850071694),(1387,67963555842068352477073370509482319890),(1388,1630361895557480459),(1389,1026921332167008428),(1390,16711516266),(1391,15503769766),(1392,972895731106177177),(1393,125359158263965),(1394,1666456664415027250),(1395,132506990542993),(1396,13466573562360965169186),(1397,118761685434439),(1398,1630361895557636173),(1399,127008761258150),(1400,1040450275608019079),(1401,8855364996965891448886),(1402,136128068501605072126751667825461470355474),(1403,13208765036330985783399),(1404,132506721296433),(1405,1040450275608092807),(1406,87971601793039),(1407,8560329705972183711912),(1408,100616455241874),(1409,819754100107386934),(1410,6774859662702258768415708425093199),(1411,9187564044325960188108),(1412,1121521666105204940),(1413,8523373161384344993938),(1414,100616992292910),(1415,136126905203972540194209550650157849239558),(1416,16175112368),(1417,132506721951920),(1418,8523413690482456576143),(1419,792729752087707787),(1420,720663362090942603),(1421,963874236187082838),(1422,648571678896660496),(1423,927820695659610193),(1424,7637740263321761865758),(1425,1117019159076413545),(1426,9150611980242568675448),(1427,1116991675178483832),(1428,1540348726748053526),(1429,1103500670391722134),(1430,74961997935707891241967775),(1431,124806650757288),(1432,68915413320611904489603206),(1433,936862533154881671),(1434,1012654900665982928595003260938),(1435,5829819707764255350814),(1436,7600770183740147687454),(1437,170432020275222),(1438,810742502202212376),(1439,98967590600810),(1440,8412526040113959207050),(1441,927840490828922958),(1442,2373289537630070148210128476233734),(1443,10469236763),(1444,10552240223382927564814),(1446,1035891143395270746),(1447,113256879095883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253604,get4 s2253604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c31286130bb5 0x33c1f882e306ca 0x79c285853c819f 0x18b448586f9126e) (w 0x3c3f88721035e 0x1274041894300ee 0x2c0068007070a 0x10cc2ae83190c06)) (q (w 0x18941b882ed05c6 0x33c51c85db0bb2 0xed6316864485af 0xfc642081131161) (w 0x229c592832d15fe 0x16fc45e8851116e 0x263c47244098a92 0x1514041820d151a))) (q (q (w 0x18b426e88e688bb 0x233c4d088e68973 0x1e6228bc083111a 0x153604188930972) (w 0x117444784b90f29 0x145e04185170a9a 0x2cfc489845d0da9 0xcec005800d000e)) (q (w 0x10242a48aff0a2e 0x250a28bc083008e 0x2c00680070972 0x145c199832d167a) (w 0x12e604180470812 0x1be44a1850b0fe1 0x2c00680070a2f 0x1edc22e87b48a9b)))) (q (q (q (w 0x184e28585898f76 0x221443f820d1061 0x83444646a99102 0x184c44788931066) (w 0x15341968aff0d52 0x153604180470a92 0x2c00680071285 0x78c3c6833b0c27)) (q (w 0x3a354c76b0f5e 0x3400386f903ce 0x7943ac47018016 0x2bfc2c4870783ce) (w 0x1aa4380833b065a 0x11c2a4854d0972 0x14403b45898106 0x2392354c1af0352))) (q (q (w 0x15144a18a8d0c5a 0x244c10585710daa 0x2c0068007167e 0x10242c486a9062e) (w 0xbb416e8083008e 0x156c2a4826106e2 0x18b447545898b56 0x2cf44a184dd0e8f)) (q (w 0x20c005800d000e 0x224c22e888c91cb 0x8343c1445d911e 0x13744b2c7950f32) (w 0x2bfc22e8747119e 0x15340fc88e5065a 0x7542a484b90812 0x210225cc083008e))))) (q (q (q (q (w 0x214445b88a70226 0x233c4b284dd117a 0x22dc45383f08a9b 0x15343a388bd10a2) (w 0xcc412e857108ba 0x16fc02384b90682 0xfc604181d50a92 0x7bc3ee818b0ae5)) (q (w 0x24dc29c850b0f7a 0xbf419086950cd2 0x22f4443879b1082 0x20c0ea874703aa) (w 0xbd434b866e88bb 0x13743cc87830973 0x2814432454d8c5a 0x15ce2b78a7b071a))) (q (q (w 0x1b242b988fb049d 0x22dc42082f50d26 0x2abc2a688bd110e 0x20c2a4845d0986) (w 0x2d3c210445d8452 0x15bc53d838d10ae 0x2abc47d824f0843 0x10822a6c0830986)) (q (w 0xa0c16144218106 0x21a22b9c003004e 0x15bc210838d04c6 0x1b7c2a68573049e) (w 0xbd434986950d92 0x223c44988791066 0x2544114833b08ba 0xfc456d89c70dca)))) (q (q (q (w 0xfc62d5855b0a92 0x10860c0818b0f39 0x20ba22ec573049d 0xce619c87830246) (w 0x153611981210f25 0x259641d8a0d1059 0x177c1b9843307e1 0xb5c2db85b50b12)) (q (w 0xdb458942d7819e 0x7740ef876a86db 0x21e41da888687e3 0x243448a45898106) (w 0x23943bb490d8566 0x162448680870eda 0x14140678ad107e2 0x2cf421982ed0592))) (q (q (w 0x16261718b3f04ee 0x22c472c00b001d 0xf2422d8b430706 0x54419481550ae2) (w 0x73c0e886510296 0x14da1c1c40b00f6 0x184a1e4c4dd0c5a 0x19f415946139116)) (q (w 0x18b404183830a6e 0x184c219850509ba 0x2cf413b8589164e 0xccc1968b0d167e) (w 0xb2451c8549019e 0xb8c16e82ed06e2 0xb5c30f85d90bb6 0x1c36a438386da)))))) (q (q (q (q (q (w 0x162644c800b001a 0x18a44a582b10466 0x9dc04186130c5a 0x197c59f8a8f164e) (w 0x1e4c11982f48cfb 0x24dc1e487990f06 0x18b4337890b0d2e 0xf2604180470812)) (q (w 0x8cc15888c905e9 0x20cc447888d04ee 0xf2440d84099126 0x2bfc33e82250676) (w 0xb7417184330706 0x28e42ed85d90592 0xdb416b85050c3e 0x244a16bc549019e))) (q (q (w 0x24e4211436d801a 0x21c48643838566 0xbfe17f866e8793 0x200a2ecc4530bbd) (w 0x7d41b9467d8a56 0x232613086129007 0x1862486c6df1651 0x1902489c55d0ab2)) (q (w 0x22aa320c059009e 0x1094211839507ca 0x25fe16d83729273 0x10924ebc2e106e5) (w 0xce452849e9872a 0x21c0de49f5905e 0x20c4704a0d8316 0x295e26c8a5694a3)))) (q (q (q (w 0xac415980150479 0x29b600c823a8563 0x2a3e2b88ad50b35 0xac24bac19112e9) (w 0x1d32158c6390cea 0x62c23840a38146 0x2ab605281ce8e9b 0x16c255cc18b10cd)) (q (w 0x142c1da45b18802 0x2b2638985a49577 0x287a589c0af0585 0x9042c84a1f8326) (w 0x1126224866e8483 0x1fb22c8c5791365 0xd043f649b386c6 0x7e419d837306c6))) (q (q (w 0xb6416a87ec964b 0x26ca592cb250676 0x2c943c449b386be 0x2d2e0ed81df0f56) (w 0x1fb40ee833b0f11 0xb6416d82d50ece 0x2d46098863083bb 0xb025a9c34b14c1)) (q (w 0x142c19b4b558452 0x2d6624185fa96af 0x9b448a807b0585 0x62c4858a5d0cd2) (w 0x2d76041874e96b7 0x2d7e41782fd10e9 0x1d225b0c0830cdd 0x29725b1c083155e))))) (q (q (q (q (w 0x288c1a84b65831e 0x296a5b3c87505fa 0x20c52d4a239446 0x28943468b3a96d3) (w 0x2c9419c8aaf10ea 0x1d9c16e8873105e 0x21a404181dd05b6 0x2aee55d88668d1b)) (q (w 0x1eaa5b5c35b0c71 0x77443b868d1576 0x1d9c43484470106 0x1f2c16e887305b6) (w 0x1aa420a81ae83bb 0x7bc18c83170c4a 0x79c55d468d86c2 0x21dc34686a98f56))) (q (q (w 0x1d9c43484470106 0x1a5c59d88748d1b 0x273c0e886f70232 0x42c3c4821903d2) (w 0x1d9c22381ef164a 0x79c1da410b8a0a 0x111c04185050f56 0x273e43488730ece)) (q (w 0x111c346810b0d51 0xb643f6808310d2 0x21cc16d876705aa 0x20bc0ee887705ba) (w 0x21d455c89f48217 0x219c17e8b5a83bb 0x42c4178b4b10ea 0x21dc434862d0106)))) (q (q (q (w 0x15e447182f48d53 0x1b9416b88750452 0x1a34557862510e6 0x286c40181f30632) (w 0x21a4316822106c2 0x142c54f468d90ee 0x7945b388670d42 0x1eac1a08789155e)) (q (w 0xd5c1b283670fda 0x21dc434862d0106 0x42c35487cb0d1a 0x271c1a448e3905e) (w 0x1a34471837303e6 0x42c41786a90f96 0x15e416b89ce8d1b 0x14ec37888d50c1e))) (q (q (w 0x7540f781f3155e 0x1f2c31183731006 0x20c434862d0d52 0x1a34282810b10ee) (w 0xb5419e87ec8217 0xd140ee462385b2 0x21a404187cb1696 0x142c32241dd8216)) (q (w 0xd941a187ec8d1b 0xb4406446a986c2 0x1354287819f06b2 0x288c0b0865309b6) (w 0x298431488eb0c8a 0x18bc3f5886b1086 0x33c43984470f56 0x1e24143887505fa))))))) (q (q (q (q (q (q (w 0x7cc19e87670fda 0x200c1a181d503de 0x21a40ee86a906e6 0x42c311882f0106) (w 0x42e17685d88193 0xc9a0b0c22b0641 0x2d420cfc2b70372 0x8ac08241dd8256)) (q (w 0xb4613782750462 0x151a2ecc2771051 0x21c2311c6390ce2 0x17c2329c2fd0bb2) (w 0x151c354c5ed16b2 0x18e431f86710e72 0x20bc32988748de3 0x194e04180c9102e))) (q (q (w 0x11c431d827516c9 0x17b42f885f501d2 0x1ac6358874f1396 0x1f2a39cc18f10cd) (w 0x5dc08c81b903a6 0xadc192882980f6 0x1a5c438827706a6 0x1d3c337869b12c6)) (q (w 0xd8458d48e38466 0x151c2fb85ec939f 0x29824fac6fb042a 0x8c44fa863b01ca) (w 0x58413a826f05ea 0xbf44f785d9069e 0x1a6c4e5869710ea 0x210c471874f0cde)))) (q (q (q (w 0x205c41787eb10d6 0x21dc31680830192 0xd9c40148e390d2 0x21cc317865293df) (w 0x194e43488e3019e 0x238e049808d0c75 0x288e43b862d0971 0x33c439862f0971)) (q (w 0x20bc11988751446 0x21a404180c9102e 0x21a451188748973 0x4ea511c82f0106) (w 0x17bc4e484d30e9a 0x196431c83110e92 0x4318828f0dae 0x20a407289190c7a))) (q (q (w 0x1fac43588431676 0x1a5c4b1874f1396 0x18b43a888d50cde 0x2974438873905fa) (w 0x4ee43a82fd0c5a 0x17bc37e85f70c7d 0x27d435880e90a8e 0x18ec530874f1396)) (q (w 0x9dc13a826f13ea 0x8ac43a82fd0276 0x1d3c4e58a230462 0x21ac42188770c5a) (w 0x32440b882f0fd6 0x12e432988690106 0x19bc34b83208277 0xd1419c46598c5e))))) (q (q (q (q (w 0xb3c3b388030f96 0x2d4c41482b30592 0x21cc1ab882f14ba 0x2d7c3378963019e) (w 0x18f40748b3a8d63 0x17b42f785470dfa 0x9d413786f10622 0x8c411586b104ee)) (q (w 0x1a5c5af88750cb2 0x210c3a7866f1396 0x20c41787eb10d6 0x205c25c86050ca6) (w 0x33c439862f0192 0x1f2a064c8690276 0x9dc158413b8672 0x177c2dc8b068973))) (q (q (w 0x115422b45478bba 0xd3a22bc54708ab 0x15142f8454784ee 0x183c24385f88ca7) (w 0x2ba42d944878c16 0x6bc24e86028bf3 0x1ac604b89148cb3 0x1fb2378c3e513e1)) (q (w 0xcb419889b313ae 0x273c4eb46fd8192 0x32419683310fda 0x1d3646f853e8e73) (w 0x205e09a8a4f0e75 0x28f2414c0530359 0x20be1c784c9086e 0x27643b284390ee5)))) (q (q (q (w 0x237e0bd8a2a8ecb 0x21524d9c0891351 0xbac2ef49cf8876 0x1dea2cac4530b2a) (w 0x276625083390252 0x2d024f8c097037d 0x240c2e74a238016 0x28ae2db85dc9207)) (q (w 0x2c3a4b0c23312c1 0x11bc23f83f90126 0x241427f8501102a 0x19bc4738983077e) (w 0x5ec285874f0c8a 0x11be1c6826282f7 0x28f63b184471079 0x12aa46fc50b11bd))) (q (q (w 0x239c55186df09ee 0x22941b64a4f9216 0xfce03083f286db 0x19f604b83e50cf9) (w 0x182254fc18b1545 0x20c2304c5550aa2 0x140255cc867026a 0x1d3c322898307f2)) (q (w 0x344724abb8a12 0x140cb48e5800e 0xda40d441978006 0x274c45b4ae9821e) (w 0x27064e0832693a7 0x5d252dc2fd14b5 0x15a2583c4950936 0x3437c4b0f872a)))))) (q (q (q (q (q (w 0x72a58dc00b000e 0x3437a41cb8326 0x17c2592c00b000e 0x23c25a0c2fd08d2) (w 0x2d2e402889f109a 0x18ea5a8c6f10fad 0x11aa5a9c18d031e 0x118c3564b59886a)) (q (w 0x26fe13b89be96b7 0x13fa5afc2a50bb5 0x2d9623483930366 0x22da5b3c2331359) (w 0x2dbe4598b6d819e 0x20525b8c4cb0e91 0x1d6a40ac50b127a 0x2c9a49ec1db03c2))) (q (q (w 0x1f625b9c36506c2 0x241415a81bd166e 0x7f41b94b3792c6 0x2dde13b88b296eb) (w 0x207e49e881f0eb9 0x1ebc3e78179152d 0x24f60ea81f903e6 0x291240ac4391029)) (q (w 0x7643d74b7983b6 0x2dee0f08a0c83b3 0x293e2668123149d 0x3400580070fe1) (w 0x1d641708b3c96fb 0x1ef25bfc1e103be 0x1de25c0c88711be 0x1e725c1c1df03b6)))) (q (q (q (w 0x2e165c1877b03ca 0x2192592c8a11649 0x20525c3c78709ba 0x62c4434815812e) (w 0x2df643e8b7c9713 0x2e2e4fc86b1170d 0x10ec3bb84dd0eb1 0x2e3629d853d170e)) (q (w 0x1d9a5c7c2e11005 0x23923c4c78903d2 0x7a43ad4b918eda 0x2c6a383c7070ef2) (w 0x2e3a5c9cb3d03ca 0x17f408a4b9586ca 0xb841768b24972f 0x2e1c21c88d09733))) (q (q (w 0x1dea5cdc53b0a7a 0x1d625cec1e103d2 0x2e7e5ce875d03be 0x2e863c381e50f51) (w 0x2e8e3cb81e50f71 0x2e4c59e81e50f65 0x8f612a823c9727 0x6940d5849b0229)) (q (w 0xb841718764822b 0x26a436e890e974b 0x23ac487c4330ea2 0xd8c1af8b7c974f) (w 0x2eae0fd8aa69753 0x218c1c9895711a5 0x13340ef872b10aa 0x77c5d349578246))))) (q (q (q (q (w 0x255e4ab8123099a 0x1bf25d3c43911d5 0xdc40d746fd83f6 0x2eb61b1806d0552) (w 0x202c4a284070bb9 0x12fa5d7c45305da 0x1b40d64bb185e2 0x7ec3ef406d86c6)) (q (w 0x2eb402e806c8fbf 0x28ec1ec84be975b 0x62c3b443d9807a 0x28ee0df81bb010e) (w 0x1baa5d9c38509e5 0x10ec3ba46eb86c6 0x9dc17f4bb590c6 0x12345384bb790e2))) (q (q (w 0xea41ce8993097e 0x1d024c9c55f148e 0xe745d84741812e 0xe9c47c4bb18752) (w 0x157c1d4839d05e2 0x2c04124897885e3 0x2ec62af8bb091f3 0x2c044628b330e51)) (q (w 0x2c0401787289667 0x10e43a647298fce 0x1d364398853012e 0xea45498491093d) (w 0x1f9e1d484be8923 0x1e863d080071421 0x2cc21e4c3c90eed 0x26f2580c00b000e)))) (q (q (q (w 0x114c43249bd91c2 0x241450686b10eee 0x1774219853f0dee 0x2c9c44385b705c6) (w 0x2ebc4c94b31819e 0x26f459849938e86 0xcc416b8579065a 0x4645514b3183be)) (q (w 0xe3433e4baf8316 0x2ebc4c984bf170e 0x130c15589f90316 0x152406788b7155e) (w 0x2a14560839a8cfb 0x19b41be870b0e6a 0x1c0c2d485a507fa 0x1d3c3a889f31396))) (q (q (w 0x22f433e88cf0a8a 0x130c2df82ab13a6 0x22dc4538851155e 0x135426d84dd019e) (w 0x19b60ef815d1662 0x215233ec3e50e81 0x6fc0dd80970316 0xadc11e82b28e17)) (q (w 0x1bdc31d89630cf2 0x10e43a0853f07d2 0x46c08f8277012e 0x21cc3a6887110a6) (w 0x8f60ef87eb1086 0x19e637b8177166d 0x7fc387853f00da 0x19ac51d406d8eca)))))))) (q (q (q (q (q (q (q (w 0x1ed446f887e8def 0x221c40a87bc8e83 0x13ca3a6c8651176 0x1fae25e84c10796) (w 0x23fa40ac57b1379 0xca42cd48438752 0x19b42a483350662 0x12c41eb856e8653)) (q (w 0x1ec3358b4887af 0x1b406cc7df01b2 0x189415382a106e6 0x124c247800b06ca) (w 0x25dc23c84590712 0x19f459f406d91f2 0x19ae5a18b7d164a 0x16ec312850511cd))) (q (q (w 0x88c03684750716 0xe9c40e866b06ca 0xf64114832d07ae 0x152419a859b0492) (w 0x19e40d6406d8662 0x1d940ff870f0a7e 0xa9c150837301b2 0x126424a84590c4a)) (q (w 0x1fac1e589e5070a 0xd9403684bd0982 0x8a412483d90cd6 0xcd419685490b36) (w 0x57418e823d0662 0x157c336895703be 0x171c4de406d8652 0x21cc43b8bb711d6)))) (q (q (q (w 0xcc42cd8bb10452 0x77c194806d066a 0x1b6336854912ae 0x25c4fc86671715) (w 0x2e1c45b8439170e 0x77c0ae833511a2 0xbc455740d989ba 0x152403680d9066a)) (q (w 0x2c92036c66d02ba 0x217206ccb43174e 0x24244de80970af6 0x1d943ef874d1692) (w 0x242c47588e70cd2 0xcb419a833101b2 0x464365849683ff 0x25c39584391216))) (q (q (w 0x130c4688aaf170e 0x77c0ae81ff066a 0x9c20ffc06d0cda 0x158c3d582350a1a) (w 0x1d9c2e086fd0aca 0x1c0c223843f151a 0x239c2a2844313e6 0x21c43a7875111d6)) (q (w 0x21ac43a886f10e6 0x26a40498610847b 0x117c25e81191546 0x1acc35b87370736) (w 0x272c54685a907fa 0x22dc3a7854513e6 0x214440688a713a6 0x92655788cf117a))))) (q (q (q (q (w 0xca64f28b2b0c05 0x1d021d3c1fb0351 0x239c5c08909102a 0xe9e1b383a68797) (w 0x1bdc0bb81030796 0x242c32e8aa302ca 0x40e0ef88e70a0a 0x10b40d6807b1691)) (q (w 0x28441fa80fb01e2 0x1400485bb054e 0x18942ad8b330f42 0x5ec3d940f18a0a) (w 0x2df430487f71092 0xd945b987a106da 0x46419480f106ce 0x19a439e84330206))) (q (q (w 0x242c47088eb11ce 0x106415581df047a 0x3c619a8331065a 0x135426d84dd0491) (w 0x7fc19a80f10986 0x77c0ae82ab00da 0x1f32036c66d12ae 0x40e3ce80f18a16)) (q (w 0x2e145ce87df0eb9 0x16dc2c287d8835b 0xffc3598625042a 0x14fc47383c10a0a) (w 0x24dc3e887bf0f8e 0xd940d682871216 0x1d244e185f30bee 0xcb41988279137a)))) (q (q (q (w 0x5743ed88e10e7a 0x1b419a87dd09ba 0x1db419d88e480db 0xa8417741ad83c2) (w 0x8f62bd890283ff 0x1f7c3ac8b7b0f15 0x19a41968331167a 0xccc036877b1216)) (q (w 0x1e640bd878a8493 0x2e0c3c2877d0f1e 0x1b412487790ef6 0x291446987ac80db) (w 0x1b6199806c82f7 0x3a124c7b31635 0xa9e219844714ce 0xf2e3cb84cd10e5))) (q (q (w 0xf5e3ad84470f71 0x1eaa1eccabd10e1 0x29d222cc779099a 0x54455f4495813a) (w 0x28840aa81d0892f 0x2e8c3a58ba08933 0x2b4324450d91ce 0xb8c5af83728b77)) (q (w 0x2f44f189788b8f 0x9344e8466780ae 0xf5401e424d800a 0x1bd201ec0d501b6) (w 0xf5636a8721102a 0x23e42ce80fd1469 0x19ae0aa84bd13fe 0x742336c36312e5)))))) (q (q (q (q (q (w 0x9360aa824d118a 0x19e63bb808b10c9 0x74a142c2850ee9 0x1014328467d815a) (w 0x194605b8b20880b 0x2762343c1450d0d 0xb9c5cc46f7863a 0x149e29389e88dfb)) (q (w 0x2d5a3a0c5231409 0x147c5bc45198a32 0x1d360f68a1e8a3f 0x269228ec51d14ad) (w 0x154c2d847679622 0xb4610382d08b63 0x24e22fcc5530bf1 0x81c08247a18a42))) (q (q (w 0x115e1118456820b 0x27b2295c52b0e55 0x14845b2472b8436 0x1eae0f9892c8a43) (w 0x2a2a28ec62d0a39 0x149450645238a46 0xb9617284568a4b 0x294a22bc43b0845)) (q (w 0xa449747c78702 0x142c3ad47f7930e 0xa6c511480d8ed2 0xf5c2238b1c903b) (w 0xf5e47388eb1212 0x92236cc1810db1 0x2df43f6836d0826 0xf5c47584331456)))) (q (q (q (w 0x754198832d06e2 0x7cc55781f503de 0x1964312441380da 0xbbc0ff829f0cb3) (w 0x14141eb836706e6 0xd52424c2ab11ce 0x27cc54681770bca 0x23ac2e081cf0c8e)) (q (w 0x9dc053866f0e9e 0x2cfc06c8b71137a 0x2e545928b2706da 0x170655788490e72) (w 0x1d941538a670de9 0x141420285370866 0x64c47086ef0cb2 0xbbc0ff829f022a))) (q (q (w 0x1c1c1b3804906e6 0x82c2cd83d4854f 0x2e545c980490e9a 0x2abc2e082a7092e) (w 0x1524198832d0666 0x82e209806d0556 0xa9e0bb8afd1231 0x26f4177c57905ad)) (q (w 0xcb41988b2707ab 0x26441058333155e 0x82e19a84130416 0x7d40f781d507ad) (w 0x291c07b440580da 0xc2400480fb01fe 0x146449f8b9a81ef 0x1ca41d489f90a16))))) (q (q (q (q (w 0x27ac25f84bd08be 0x7540aa84050986 0x1b410581f303de 0xcc44fd40fb8556) (w 0x55407d830985ae 0x19aa202c20b00da 0x5542dd8a4713c2 0x12fc4f084c08827)) (q (w 0xcb407b832b0a96 0x101416b89ff0386 0x82c0aa82ab01f6 0xcd403681f303ea) (w 0x3ee198824c81ef 0xccc3f583890019 0x199c07e8b950662 0xcb407d89ff11f2))) (q (q (w 0x5540e681d100ae 0x9360ff837281f7 0x82c07b833501f5 0x15c207bc2ab00da) (w 0x152413b82ff0452 0x26f42bc88cd111e 0x7d41558891117e 0x3dc0f98aa1112a)) (q (w 0x7cc550889507aa 0x1f52105c0f710d2 0x3dc3e743d59672 0x7e44cf420b8416) (w 0x26a40de81230f1a 0x1016485866903aa 0x2abc3c681231651 0x1014043876b03fa)))) (q (q (q (w 0x3dc434890b0dbe 0x2912105c3350416 0x1d344a144058246 0x16ee1ca887e892f) (w 0x252c2c2857b0971 0x18a44de888f0bee 0x184c557828716c6 0x1fcc44488931122)) (q (w 0xccc1b982c9112a 0xcb418e80f70662 0xd9430944b98416 0xcb407b83310972) (w 0x264419886128973 0x82c19680f70972 0x23344de420b866a 0x60443f44b9945a))) (q (q (w 0x9142cd45c18f6a 0x1f6420287b88bcb 0x7643e746598f2e 0x1f520ecc81f0ed6) (w 0x21bc3c987b5080a 0x196632c88728ccf 0x1e6c3de84050fb9 0x48c487440590ee)) (q (w 0x19ae1b189688247 0x7d4394c8bf1121 0x159400e82709093 0x1eba462ca7910df) (w 0xe3455941d783ae 0x16b411688f091bf 0x23964f587ae8b5b 0x23e626e84470eb1))))))) (q (q (q (q (q (q (w 0x279a481c4c3158d 0x223c3e7891905c2 0x243e4b182c90c26 0x2a342b285f70b59) (w 0x151430584d709be 0x223c14388cd102a 0x222442387f30f1a 0x2244449888d112a)) (q (w 0x23543a789f30c26 0xccc19887510e06 0x135e02380f7065a 0xf5c44884b91129) (w 0xccc0fa8aaf03de 0x134440a43d783aa 0x1fb45928b270b12 0xcc41eb896b167a))) (q (q (w 0xf5e26b832d0666 0x2cf4475812301b1 0x3664e187ed0c26 0x1fb459384cb0c25) (w 0x101440a86668247 0x28943b744058cb2 0x242c49b84b9102a 0x11045a544b9955e)) (q (w 0x160c13c85f711d6 0x22e444887730b02 0x2d8c4de84b9115a 0x12e6557875111aa) (w 0x22ec44a8a250eed 0xa1c20281fb0972 0x19a40ea8aaf01b2 0xccc198890b126e)))) (q (q (q (w 0x162206cc3d7065a 0xcb41988b27102a 0x2c9426b80d912d6 0xcb426b896b0662) (w 0x25ac196812301b2 0x36626b80d90662 0x2312091c8151119 0x15ec46c85450bea)) (q (w 0xf5e2c4836d167e 0x17d43fe884b11e1 0x20542c28b230bee 0xf5c14389bd0e92) (w 0x23ac1ff84390886 0x2354304812311ce 0x221a091c7510e06 0x1ddc0fd87bd0a16))) (q (q (w 0x75444a88e7144a 0x48a1ebc90b126e 0xf5c19884a1065a 0x1f02091c0d903aa) (w 0x26f43a482790bee 0xcb45924279850e 0x23ac39e83ff04f2 0x22e444888e111ce)) (q (w 0x201442688bb115a 0x48e0ea83310246 0x162459388151649 0x48c196896b0662) (w 0x2bdc3ca412389ae 0x5540f984bf0f32 0x464575856284f3 0x1e643ca8a450a8a))))) (q (q (q (q (w 0xf5e26188e50ef6 0x2bb408c89b304e1 0xe3400e83b5097e 0x158c2b288f90eb2) (w 0x1e3c1eb854503f6 0xccc3bd87990f2a 0x130c250857b04f2 0x136426984dd03aa)) (q (w 0x1d3c4f9890b0cd2 0x21fa00ec7510e06 0x7e447687b50d1a 0x48c00e88cf03fa) (w 0x21e200ec0d903aa 0x4640aa87cf11a6 0x158c1c684bf04f3 0x242c3a886690e06))) (q (q (w 0x223c46688930a8a 0x48c261801d111a 0xdf200ec0d903aa 0xe6c32287350a1e) (w 0x117c22384d509b6 0x12f43bb87bd0f36 0x5540fa81ef03e6 0x229c42881d50986)) (q (w 0x15a21cdc74f1396 0x117c1c685f10ace 0x27e21dac4bd097e 0xed408c814911a6) (w 0x272c381839b0fba 0x242c3a787510cd2 0x22f445b88950a8a 0x130c06c801d1162)))) (q (q (q (w 0x148a00ec1d50246 0x60428586bd127e 0x52619988d081b3 0x2c9c26e83331679) (w 0xcb44b583310fea 0xaac0918149003a 0x8a414b401d89ae 0x10845a387cc8247)) (q (w 0x75413c83088293 0x74105890b0cd2 0x184a184c04701ee 0xcc41cdc32d1322) (w 0x11c07b801d0612 0xed619889508613 0xb744ea8b1115b5 0x246200ec01d0612))) (q (q (w 0x7d4424876b0116 0x25c48a88788613 0x258c18483d78f9e 0x215c485866f0cd2) (w 0x3dc0ea854905e2 0x3dc105888f008e 0xdca184c01d008e 0x184c1b2866f121e)) (q (w 0x3ec07b832d0662 0x3ee18480470416 0x1792184c36513ad 0x7407d85490662) (w 0x140c2f38a5c81f7 0x1ebc5a781810c16 0x7d40f781f30826 0xb5c2c685590af2)))))) (q (q (q (q (q (w 0x1ba444782770416 0x1d4446a88791216 0x11c07b88951126 0x215a202c01d01f6) (w 0x10143e789930d62 0x21e4337890504f2 0x11c10580f70a92 0xe6c0ea801d01f6)) (q (w 0x3ec198804701ee 0x3fc3e387ea8417 0x10a41d8814f0656 0xa410b8333019a) (w 0x2b3c16289911456 0x91419689510aee 0x15642c6820b05ba 0x3ec16b83310a92))) (q (q (w 0x784512401d803a 0x3fe21c852681f7 0x1d020a7c0a51499 0x2a7c42a420b8872) (w 0xcae055891e84f3 0x11e41c0848d0765 0x81c10485f08737 0xec603086be840f)) (q (w 0xf421d9c4690ca5 0x1ffc1c5439b8736 0xe1c2038a12880b 0xe1e407842b06fe) (w 0x10161c2844b0809 0x1da2063c1c7018d 0x11b45ad4413939e 0x123605a82968853)))) (q (q (q (w 0x230225cc0050fed 0x259c00544d7816e 0x8a456744df922e 0x113410887428a4f) (w 0x2cea2b2c3a90b3a 0x1bdc09d45678232 0x16060a98abe8277 0x27722cec145029d)) (q (w 0x8bc10a45ad8282 0x194e2c58a7c8bcb 0x10c232cc22905e9 0x9bc082466787ea) (w 0x9425f466f84ea 0x2243b440298052 0x9e40418a9f1352 0x62c27f42798106))) (q (q (w 0xfc43e746bf8106 0x148a1f8cb9f0f1a 0x1a0c15b46638cc6 0x1042341c0830466) (w 0x2eac3b144118816 0xd141f847358ff2 0x1d663a687268e9f 0x1262321c9130c85)) (q (w 0x10e444140498092 0x27e4473449990aa 0x2bfa3e0c08310f2 0x1fae2ab821f0ab2) (w 0x1fde084813f02e9 0x1f622f1c37f0bc5 0xd523ffc7c90872 0x18b443248499282))))) (q (q (q (q (w 0x18b4593484b90ae 0x18b4447484d8c26 0x20c023827713a6 0x221c31688789183) (w 0x7544bf83f0918b 0x23660fd897e919b 0x6f2470caa707e1 0x15da331c0830cc6)) (q (w 0xd22123c3af048e 0x8cc41e43af83f2 0x5a40d248f1915a 0x23a604188e891f3) (w 0x6ea487ca890fad 0x20c0df41bb8106 0x12a604184a8837f 0x14ea29fc0830a7d))) (q (q (w 0x20c0de453b8106 0x70604181c0837b 0x1402488c0831221 0x20c27f45018106) (w 0x13f604184fc89ff 0x14e229ec0830a79 0x20c29b45398106 0x12b604184ac8a6f)) (q (w 0x12aa257c083095d 0x20c28144ab8106 0x108e04184228a07 0x109a212c0830849) (w 0x20c4d444278106 0x24e60418a32925f 0x2892473c08311cd 0x20c39f493f8106)))) (q (q (q (w 0x25060418a608e7f 0x1d224abc08314c5 0x20c3a847498106 0x242e041890a8ea3) (w 0xe82314c0830c51 0x20c56b43a18106 0x25a60418a5c92cf 0x2ac24b9c0831545)) (q (w 0x20c58249778106 0x11e041804692f3 0x23aa1cfc083073d 0x20c3b048eb8106) (w 0x23d604188f48ec3 0x237219bc083066d 0x20c4fe48dd8106 0x191604186449327))) (q (q (w 0xe0a4b2c08312c9 0x20c5a443838106 0x1d1e0418746933f 0x1a322ecc0830bb1) (w 0x20c17f468d8106 0x2586041896085ff 0x11224d2c0831575 0x20c5c644498106)) (q (w 0x26ce0418b9a9353 0xeb24e7c083149d 0x20c52d43ad8106 0x3de04180f693a3) (w 0x2052036c08300d9 0x20c22b48158106 0x5ee041817a88af 0x26f24ebc0831475))))))))) (q (q (q (q (q (q (q (q (w 0x20c38549bd8106 0x1436041850c8e17 0x2e9a00ec0830039 0x20c11e49d98106) (w 0x27860418a9e847b 0x3ea4f3c08313e1 0x1ba448540838106 0x18bc06788b881f7)) (q (w 0x27b6161804693d3 0x1f124f8c6df0959 0x12aa09dc3390276 0x8cc4e0433992aa) (w 0x9e013824e92ab 0x1e861f287a110e1 0x12e20dfc089037d 0x237c21244b9804a))) (q (q (w 0x270603481a691bf 0x27ee26a84db0d6d 0x7440a9814d0dd9 0x22d24fec1ef1632) (w 0x17324ffc42307ca 0x1bbc391853d0802 0x142429e4401887e 0x70c2cb443f886a)) (q (w 0x165e0bc81bc8387 0x1ab2502c11b0c79 0x1ab2076c48101da 0x1bb2071c48b01c6) (w 0x7c4245c1cd0322 0x27437641cb8396 0x24dc29b40a18142 0x18b42658a0d9216)))) (q (q (q (w 0x284e1a288bc9423 0x14144954a1f9422 0x1e640a28875143e 0x2b402781e9176a) (w 0x1d3458c81930eea 0x4f4376492b83aa 0x2b7c45741418282 0x2a9c45e88b9102a)) (q (w 0x14d45ca83671432 0x7a43ba81d5114a 0x27f443a8ac30f32 0x6bc06880a28a6b) (w 0x287440a8317115e 0x2e5450c8373117a 0x218c55388b9114a 0x2a9c45c862f0e96))) (q (q (w 0x28e4fe88751586 0xd7c0d089f706d9 0x294437741a186c6 0x35c2198a0c86bf) (w 0x28c45c81a30c5e 0x2b0c29a81a1154e 0xac010802d10ea 0x1bb40e789fd02a2)) (q (w 0x7a43ba81d50142 0x28e49581410f32 0xd9c0d280cb1005 0x28c07780f5039e) (w 0x5043cc81e90eea 0x22f2051c1d51256 0x36c1a284331422 0x36e19d836c81af))))) (q (q (q (q (w 0x35c077c2e105ce 0x73c44280510a16 0x5140a0809d10ea 0x7940f387990eea) (w 0x28e0ea80a30f76 0x22bc06bc2330649 0x70404b88631412 0x242c5b086690d2e)) (q (w 0x464036883f12ba 0x1b631781770fb6 0x23f40a8c16d01a9 0x1b445c416d8eea) (w 0x5b4413815105da 0xc034805700be 0x352034c7750f32 0xd0406d406d81de))) (q (q (w 0x84036806f01df 0x3d403486ed004a 0x863dd87750f32 0x23e202dc10f00b5) (w 0x84077806f06c6 0x76c3cc87750f76 0x28c3ed81df03c2 0x284443a402183aa)) (q (w 0x10cc205838b124a 0x126c0b888bd01be 0x6ac0d283450a0a 0x2294170806f06c6) (w 0x76c3ba87bb01de 0x7540e687db03c2 0x1f7c07740698042 0x7840ed87750f76)))) (q (q (q (w 0x258c48c88b480db 0x18b445c8b61059e 0xd1407788bd0cda 0x1bb43ba80b1104e) (w 0x15c03d81910396 0x2e54077406f83a2 0x1bc3dd81e70eea 0x754034806d0fb6)) (q (w 0x2840e840698042 0x1dd43dd81cd0322 0x77c0f481e50fb6 0x75401080690f32) (w 0x1a64828b608043 0x84449406d8382 0x1be0048b168043 0x732050c27712d1))) (q (q (w 0x27a445e40a383e6 0x1d7c211410f8c5a 0x5b64c2843082a3 0x23a20b8c1170201) (w 0x5e440b41a188d2 0x11a428141a385fa 0x102e53f87dc8397 0x126e36689050379)) (q (w 0x288a29ac3b10505 0x1c7a1a3c347067e 0xd4a38fc4690302 0xce2146c295051a) (w 0xbf4193433985fa 0xe0e045838286a7 0x108a3afcab70c31 0x17f4172449b8936)))))) (q (q (q (q (q (w 0x6f2172c5b706d6 0x11a425748f9810e 0x24ae001816c924b 0x18a2333c0030ccd) (w 0x1b7c257495d8e4a 0x1e863d08422930b 0x16a235dc6bb16b9 0x7024f4c2050412)) (q (w 0x114c2ee49f7812e 0x1ce60ea873893fb 0x322348c6910c51 0x1ce443487890666) (w 0x1f3406c87d68e73 0x1e743e487cf0fb2 0x283638986288f13 0x9e16180270581))) (q (q (w 0x140250cc4470a79 0x152c1624a1f8a16 0x242a40cc0b71032 0x4342174a218d96) (w 0x28b6053842e944b 0x1f12348c3e50d21 0x28ce419876303c2 0x3a423f80450d59)) (q (w 0x1ba44d283371502 0x242c33481bd0026 0x239c1df817912e6 0x132435b43378c8a) (w 0x28843ab44c5898a 0x14fc4b783928d5b 0x60450f4757899a 0x27c64f8890a92df)))) (q (q (q (w 0xd9c54d4a1f872a 0x28ee22881cc946b 0x12a237fc0b10dfd 0x1114436446b88d6) (w 0x2b1c27f4a458882 0x283650685a889ff 0x98c2568ab90f99 0x1f6c01086e6949b)) (q (w 0x1841614a4f907e 0xfb453d8a090bae 0x2d82529c0ab02aa 0x1143184a5794d6) (w 0x86c2db876694b7 0x298617e896894bb 0x298e02e820f12f9 0x4d4533c64910e9))) (q (q (w 0x2782535c8a50232 0x10e439f4a758242 0x37e0fe80de8e7f 0x2a163ec862f0f9d) (w 0x217c42e83b310a5 0x1e4a429c85510c6 0x2a263ea888d03be 0x24924cec99d1119)) (q (w 0x1944404925872a 0x26542554065910a 0xf2c4484995943e 0x1d9458f88908797) (w 0xc035803c8ecb 0x1e8e3d1881a80d7 0x2c9c586862d01ed 0x206e198832d0c26))))) (q (q (q (q (w 0x24521bbc47f06ed 0xd843094a8b80d2 0x2a86208845a953f 0x2a8e3e7898b01ed) (w 0x18b444389d30791 0x212a1e4c04701ee 0x10f4212484b819e 0xc4938296887b)) (q (w 0x12b214bc245138a 0x7424e2c4cd0252 0x274e05b893301ea 0x7d416d806f1265) (w 0x2ace19a801c9563 0x100e2188403085d 0xc6a4aec95d0b9d 0xe34371431b83ea))) (q (q (w 0xcd44d58ab2956f 0x279428986249567 0x249c05c44f389e6 0x14a6043852893cb) (w 0x2ae63bb879b10ee 0x1e343b5852910d1 0x10c41c68ab90c5a 0x2eb455783f513ca)) (q (w 0x1894301849d0922 0x2b8c2a48367008e 0x28ac1db844b09e6 0x7440d85b714ba) (w 0x7ec0ea83670666 0x11c06781ef1546 0x184a248c2d70ab2 0x124416482e30792)))) (q (q (q (w 0x7ec0ea8331065a 0x11c06781ef1546 0x1dac31687768793 0xf244c8881a8923) (w 0xcb442643c9819e 0x127606783311322 0x13ce55980cf1035 0x1c7c37083e30065)) (q (w 0x2abc08c838d04c6 0xce0e9843110d2 0xfc0288055123e 0x1e3442387f31112) (w 0x174504803287c7 0x1dac1f182a900c2 0x223c3d7878d10f2 0x22243f988471126))) (q (q (w 0x88c1108641007e 0x2abc55b40338436 0xfe504843110ee 0xfc02a80610551) (w 0x1ef444381810a16 0x1904019862d021e 0x27f42258a8300ea 0x29741b28a2b0666)) (q (w 0x86c11182e30b6e 0xf2424e84f30442 0xce55980cf003a 0xcc42b884b01ed) (w 0x72019cab3008e 0xfe559884b019e 0x9142a48b150589 0xcc44a88a5d1456))))))) (q (q (q (q (q (q (w 0xb74588832d066a 0xce5598033007e 0x207201fc4cb0a75 0x7ac4ba40758ab6) (w 0xaa63178a1881ef 0x1aa199c62f0801 0x77c4e7406b8436 0x8f6315823c8793)) (q (w 0x2932076c37901d9 0xde421443e38942 0x10a631588148803 0x1a225c62f13b1) (w 0x1132294c3410676 0x249c1d480031086 0xada315c8210e86 0x1eba320c5a70cfe))) (q (q (w 0x25c24d46e18302 0x1f7c4c4849b8842 0x10cc3e3855f03ea 0x180c1b88a2b14ba) (w 0x13cc1b785b70c4a 0x21e416b8047065a 0x2d3c4d5849d03aa 0x106400e862d111e)) (q (w 0x31c05d44f38066 0x2b3c1948247019a 0x91414b8625058a 0x2ee51589d50b6e) (w 0xb7419683b506de 0x1274445854909e6 0x106400e89ab0c5a 0x33422d40c78066)))) (q (q (q (w 0x10441db85dd058a 0xcc20c82dd047e 0x26ac16b8559093a 0x1f3a066c61f003a) (w 0x116c1b581f50936 0x28ac20883b70866 0x11c196861306e2 0x187c30e8331019a)) (q (w 0x21e444780c7169e 0x7540198419112a 0x31e00e89ab093a 0x25bc3ee81ef0f79) (w 0x1b1c48289830d62 0x198a11fc1d50d9a 0x7d40fd87dd0842 0x115c21187770a62))) (q (q (w 0x91e1f2862d03aa 0x25c33c81f50fb9 0x18b420c823f048e 0x2ec4a8423f87ca) (w 0xb740668b73065a 0x2dbc11f80470662 0x1564063862d110e 0x26ac16b849d0a92)) (q (w 0xcc20c801d131a 0xce2dc85dc803b 0x1e8421285bb10cd 0xb5414e83728177) (w 0x3360a88500818f 0x720a8c04f0229 0x75c3c6401d866a 0x48441841d7970a))))) (q (q (q (q (w 0x4844a042478f16 0x19aa14bc7cf0f1a 0xa5c419429d83f2 0xcb623f86d0852f) (w 0x6f2198c50b066d 0xd7c4d943358cd2 0x108c28d8b1e866f 0xdbe46b87f686bf)) (q (w 0xfc21dac3950951 0x10cc1ba44218676 0x116e00e80c888af 0x12ac41c81290f25) (w 0x134450f449b876a 0x1f3a24ec7cb0276 0x12743bd44a9970a 0x8de11b8624893b))) (q (q (w 0x108a07dc0fb0a45 0x151453c44d187ca 0x9dc22444f3872a 0x199449d8b3a8a37) (w 0x741b38a1c8a63 0xdf61fb837c8b73 0x1da22ddc18b1061 0x22b230ec7710d22)) (q (w 0x22e444188b30766 0x16845a0466390e6 0x19e643785628b43 0x23ac565850b0825) (w 0x7d4565441391ce 0xeec35b46c783de 0x1e8651b883a8e3f 0x1f3a3fbc4cb11d5)))) (q (q (q (w 0x24aa40ac833102e 0x2dc16386db005e 0x206e13b8906805f 0x1e0a40ec6cb084d) (w 0x219e00e8843868a 0x21a65b482d10891 0x21be21d81e911d5 0x21ec45185eb10d5)) (q (w 0x1f5a2a7c5550a9e 0x17ae3ea87cd0766 0x21ae3b980870fb1 0x21de48588eb1219) (w 0x34606980d10349 0xe1a069c6df0955 0x1204239490d94e2 0x1b0c37485030a02))) (q (q (w 0x11ce31789a51216 0x166a240c62d16dd 0xce2495c57104d2 0x294c1e9433988d2) (w 0x29ec41083ed15aa 0x51405143d382a6 0x1a1c0f4800e92eb 0xab24c4c14d02a6)) (q (w 0x2892156cb01165e 0xea453d87430bae 0x230c015858e931b 0xe2a4d9c7431042) (w 0x48446944038806 0x230c4bd8216939f 0x18aa461c1c5124e 0xe742014927873a)))))) (q (q (q (q (q (w 0x7d403544038752 0x7bc543406b813a 0x27560a981d103a6 0x93a4ecc1ef0a81) (w 0xb6c05282c504ba 0x1c4212ec005003a 0xc404246c58d8a 0x298c1e9867c8063)) (q (w 0x25c440c856b00de 0x3ec42b4085816e 0x21459640fb911e 0x1d342a086ec810b) (w 0x2ac37643d38b02 0x43c449456b8162 0x69618b81a48cfb 0xacc15a82d11281))) (q (q (w 0xc92388cb6112c6 0x20661b9835710d2 0x2d8434b87110592 0x2d8434b88188e23) (w 0x27964b787ba9033 0x3bc28d83630d86 0x1ba4404837306ae 0x11cc45c46c39216)) (q (w 0x20fc16482ed1036 0x202400086d3003a 0x7f445786c3109e 0x4d4095879914d6) (w 0x258c03d8013011a 0x2a2c4b98a75134a 0x7441f802116c2 0x19f4413818b10c6)))) (q (q (q (w 0x11ce44287db1126 0x1dd40f080690a49 0x221441387db08e6 0x1c42034c8930cfa) (w 0x1eec21781ef00f6 0x142c219838d09ee 0xfc3a389f10956 0x213c06788bd0996)) (q (w 0x8400e883f1146 0x11ce48589370dbe 0x2b0c361c4cb1425 0x3ba509c893127e) (w 0x4a43cc81f31322 0x11ce00e883f08e6 0x8cc3a38457115d 0xc9445e8ac302b2))) (q (q (w 0xb9c1b6833d01de 0x4640bb80f51032 0x29c18481d1039e 0x22e4509877503ea) (w 0x2d8449b869708e6 0x209c451884f1216 0x19f4442801d107e 0x218c03480211126)) (q (w 0xe3454e41598942 0x115e09489c5064a 0x9d413b83bf06ed 0x239c4d288e911ea) (w 0x22bc28586830c8a 0x5dc07b89e30f76 0x1ec05681cd0dda 0x7cc3d585ad028a))))) (q (q (q (q (w 0x8400e883f1146 0xbec368447390c6 0x284473847f0da3 0x1a3428c8441088a) (w 0x1eec3ba81810a16 0x20fc45181ef03ea 0x110648586e9003a 0x14644d286d10141)) (q (w 0x242c37488a30302 0x6bc5cb836a8da3 0xaa414f82a10a0a 0x19b41b188b906e6) (w 0x150419e877506da 0xd0c36887bb07a6 0x136c26a88bd09ca 0x21d400e883f09ba))) (q (q (w 0x110448589370f32 0x22ba1b5c8850042 0xb2445c8907131a 0xd9c3ba83731222) (w 0x239c28587bb07a6 0x9dc2a4844106d6 0x2d8449b8963116a 0x8400e883f1216)) (q (w 0x21d4239879910c6 0x2cc4ea436b910a 0x1a40ac836a8883 0x1a6449867d104e) (w 0x146447384370659 0x1ba4451850b0d1a 0x5664858937087e 0xf4c5da828513fd)))) (q (q (q (w 0x242c365841903de 0x3a40fa8710850b 0x14640ac841d176a 0x60428588f50d1a) (w 0x213c01082850f76 0x106400e883f1146 0x56643a890b0dd2 0x19a444280210d61)) (q (w 0x19f441380691216 0x108c0c78b58850b 0xf7c48586cb0e22 0xe5c285841f0d8e) (w 0x3ac47388eb105e 0x1e645618129138a 0x20fc451884f1012 0x242c36f8419003a))) (q (q (w 0x3ba196c89302b2 0xdae20c8bb50612 0x7cc1b586c311d5 0x1f6c0ac8021065a) (w 0x19f44498069050a 0x1782034c827110a 0x7e15282a3003e 0x1ada0acc12113cd)) (q (w 0x239c4758507086e 0x242c49b843f13f6 0x25cc0748502850b 0xa8e48586e9030a) (w 0x36a0a0c1410915 0x1a40f9834112d6 0x25cc1a58322865b 0xd2e5b086970242)))))))) (q (q (q (q (q (q (q (w 0x224c3dd84470d19 0x2e3c44281ef0eea 0xd0c19e836d12d6 0xdae010835700d2) (w 0x5041cbc1930ce5 0x50603481eb1292 0x89a1e9c2dd00d1 0x16942b9824f0abe)) (q (w 0x1a42d585b70dca 0x1914449441f916a 0x177431284330a0a 0x17cc3998671083e) (w 0xb5c2bc860b090e 0x18a4389875111aa 0x271c06788bd003a 0xd5c18683d300d2))) (q (q (w 0x29a21e9c44912d2 0xf4a20fc21b04be 0x161410a43d38cfa 0xa342ff86b3117a) (w 0x173c2e683c50b56 0xccc3238505090a 0x2d8447586450e46 0x224c087844714a2)) (q (w 0x22e4451884f1012 0xc2c47e82c907a6 0x1a416c82d506da 0x1f6c19887ba8667) (w 0xd5c1b9832d03f2 0x213c4048449110a 0xcb644983331146 0xdac3ba89931179)))) (q (q (q (w 0xd5c1a587db1006 0x20fc19687990892 0x22e44578333003a 0xcb633e889307a6) (w 0xcce39d801d107d 0x1a447e82dd12bd 0x254151863c8697 0x1b241f284d1011e)) (q (w 0x1b243a0871f0c52 0x1840b6436b8c52 0x5344bc43c58862 0x218c561819110ea) (w 0x1f6c4b881410ad6 0x1a4161807b1516 0x10fe261810f0042 0xccc196811914cd))) (q (q (w 0x62c4f0826d00f6 0x1b24452843f1516 0x23ac48586690c52 0x84322850b0f76) (w 0x20241b58863021e 0x23ac24288a3109e 0x43c01086450a12 0x2aa424f4333916a)) (q (w 0xe841c6855f06d7 0x93a239c3e50e82 0xcb44e38177123e 0x2dc1e282c50752) (w 0x9b42398863118e 0x22f443686ab087e 0x2b0c26e84db10ea 0xccc3ed81410f32))))) (q (q (q (q (w 0x142428587bb116a 0x1a445288a3109e 0x121426186290d92 0x8408788eb0c8a) (w 0x28144fd432d8b7e 0xcb619688848667 0x9b43ed818b07a5 0x142c3dd843f0282)) (q (w 0x22f426e8799110a 0x191447586290d92 0xcb445c810f0042 0x50619688b9019e) (w 0x1e6416a82d901b5 0x23ac03488bd09ba 0x36e0a08021021e 0xdb42e685ab0bfd))) (q (q (w 0xb7416a82d91172 0x1414528872300d2 0xb24010810f0c8a 0x2212010c0db0282) (w 0xf741b687df13ca 0x2a419e842d0686 0x10e422388630eea 0x260c03480cf1172)) (q (w 0x84219810f16ba 0x1e6426e89bc81b7 0x43c2db836d0676 0x15e42ee80db117a) (w 0x84219834b0bbe 0x8443184391172 0xcb649487988283 0x22e42ef82690281)))) (q (q (q (w 0xd2c21988630872 0x4640a741418042 0x1d144f887990fb6 0xea443a84cb08ae) (w 0x177c45c8997115e 0x10bc114838d0a96 0x24ec03480a9058a 0x43c3a887030dba)) (q (w 0x7441f834b0866 0x50401080db117a 0xb142b6842e86db 0x159420388d687a7) (w 0x10fe2b6826b0856 0x10fc160829b01dd 0x2d405785dd114a 0x1a400e85df07a6))) (q (q (w 0x1ec5278875065a 0x177c59687db07a6 0xdb43ba84471172 0x7441f80db0282) (w 0x19a401084330696 0x8608780691216 0x224a034c3d30bbd 0x1b1421e40218042)) (q (w 0x36e0a881ce816b 0x1abc17c84670be1 0x17e438c871b0c62 0xa4412c85c30b66) (w 0xbfc1de8045002e 0x2d844b189ad056e 0x2d744e5862911e6 0x3be2a28a0d07fa)))))) (q (q (q (q (q (w 0x6fa087ca210e81 0x21b20a0c08911be 0x1dfa0a8c5070a12 0x9663a685810a82) (w 0xbe628484350a6d 0x18bc3cd80cf0f2d 0xb9c5bf432d8c5a 0xd2e0ea83730632)) (q (w 0x1e0c01082fd1281 0xb6c4cc436d803a 0x74408c836c87a7 0x1e34196877f013a) (w 0xf943ca436d8b02 0x142c19688f5087b 0x74405387870ef2 0x7545c2836d029a))) (q (q (w 0x3321b6c78b0f1a 0x1dec04b8439087a 0x9d40828320819b 0x258434182cd0512) (w 0x4c452387930a9a 0x1e3c3c2806d0232 0x1e4a144cb610d2e 0x1ec0db8a0901ae)) (q (w 0x1ba428083dd0512 0x23a4485869708be 0xcb400e878316c2 0x1e1c3c5818b0f1a) (w 0x1e2c0c5878d019a 0x94c33740cd8ef6 0x4c459e8b690892 0x2a9c40c8a1b06ae)))) (q (q (q (w 0x3343cb866d05da 0x1e34196878f0f0a 0x1e2c0c5801d0f06 0x7541b682590ef6) (w 0x9641b388cc819b 0x94e3c081d506da 0xdcc3cb8a030c49 0x14cc1b38aa70696)) (q (w 0x1c8c12980cd0a0a 0x1dec3c6832d14a2 0x3360ea836d04b2 0x20b2129c32d0f19) (w 0x2192144c7630112 0x1f3a044c7770112 0x20ca196c7dd0e8e 0xe0a1a5c83d0c5e))) (q (q (w 0x224442b88bf169e 0x11c3b2888f0ed6 0x220c31788788707 0x10fe316853e887b) (w 0x115e49f880d0a75 0x1bca233c9570f19 0x23040678b770c5e 0x18bc2404473808e)) (q (w 0x121e09480c88903 0x11ca240c481111d 0xbb424844738556 0x241c4658b668917) (w 0x2d1c424899e89ab 0x191c0cf83548a97 0xb5a2a6c9630d2e 0x7642a545658ab2))))) (q (q (q (q (w 0x86c1d789908a97 0xebe067801d0442 0x108419d83ad04a5 0x15ae134884c8843) (w 0xbf42a583af0842 0x744c782d70042 0x21c210c0cf1316 0x33c4c584730922)) (q (w 0x15ce29881ba8a97 0x7ec1298b470242 0x2a9c01081d503fa 0x262c00e898f06c2) (w 0x16dc2b580cf0a96 0x152c176810b13fa 0xb5a2a5c84b019e 0x113c1c3456b84d2))) (q (q (w 0x212c16b8599079a 0x1b8a227c0cf0ad6 0xcec2858181155e 0x18942e98a9b0f7a) (w 0x33c44388950632 0x28aa2e1c01d0192 0xe342e1884d05c6 0x33c5b983750496)) (q (w 0x15944d982d70042 0x18041a445c3803a 0x17441b9862503e6 0xb5c2e185d714e2) (w 0x33c5b98565003a 0x152c155844f0a92 0x2432227c56b1096 0xe062cc8381079a)))) (q (q (q (w 0x7cc4c8833b1099 0x4a419c43cd819e 0x263c1298aaf0673 0x21322e1c01d0192) (w 0x170a2ebc36506c2 0x842a483811366 0x18b41e682d710f2 0x15942a5856b089e)) (q (w 0x33c42582ab003a 0x8341c08af8889f 0x1204316888b0812 0x2684425801d131e) (w 0x229c089420d819e 0x20844d0820d10a2 0x12042df82ab0882 0x74067898f1096))) (q (q (w 0x170c46241138a92 0x841e680cf0226 0x2d9c2bc810a8227 0x153404387090922) (w 0x263c17e823312aa 0x1ba435f420d803a 0x26fc06486a108d2 0xaac3f588c51366)) (q (w 0x141400e898f05fa 0xff45a24381819e 0x17b42f88551077a 0x2d9c2b485a50b52) (w 0x4c438487170e62 0x1514106854d026a 0xbf41c089a10466 0x212c00e80cf131e))))))) (q (q (q (w 0x113c24084730a92 0x8406781131316 0x83630f844e8227 0x44c10682691471) (w 0x262c40184908227 0x1692106c0970116 0x8cc2a282b70cfe 0x120423989a10042)) (q (w 0x9a6067801d131e 0x1b2c213838d0aed 0x169c32087150452 0x11cc2a488c507ca) (w 0x9a406784810226 0x22c245820c84d3 0x4344ea85c2841b 0x10842bb824b079a))) (w 0x23141f28427071a 0x841768481003a 0x86c0cf0a92 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,183),(15,596749970051835241733584781457),(16,114),(19,8486322025807343861928),(20,118761685377159),(23,8486434619096563007647),(24,673463562802440916150704545799),(25,1085481873164337325),(27,65289410570967669760229511),(29,896308694488260742),(30,435805674616520401644369838214),(31,106390195037559124419862560),(35,1425454),(36,7932924198398517813393),(38,129660024460957366941220875),(45,6678442016945235763340),(49,16616688715103144019930474951534026758),(50,1666395640714444850),(52,72845455409661261185933454),(53,6494033124102673408139),(54,576477796478664718),(55,96768768565387),(58,130304208887976),(64,13761568335255637671942),(65,12987016787981636984849),(66,41210956506996753523431941510786179224),(68,9150512881256066441231),(77,1582191371073917348503010435743750),(80,576519579531337754),(81,87421510426774),(90,316946806048740053836638593038),(93,12323460986805389221902),(99,96218878574734),(100,14362787926),(102,968357492499423256),(103,2040049),(104,63173310847859545213141137),(105,1932092624492707862),(107,1396172513025056790),(108,34156102444244244965359645),(109,3813538712263556332951467646402699),(111,7674638252319962136712),(113,16617236399593237087901235419493253126),(117,12618009843415447429145),(118,2028471242300489109506482273075206),(119,1427404240707645428194422476832271544059478050),(120,711622073679855645),(123,87421711753363),(125,7600635071903371583514),(127,100949475365906288218857486),(129,711654509541826590),(130,247607957162471252242194317318),(131,6383294111765882896523),(133,132506722099345),(134,55500157456716517283893363710764597262),(135,4722848418062922276934),(137,132499808829487),(138,465519862336850895076083253388),(145,96216798019623),(147,61479228978961233119319965065135325250),(157,963870386419859479),(160,6775032974612055878588697816588305),(161,716156463526002742),(164,10604478491),(167,788217356233130129),(168,117269494288334069109948482),(172,86441110935733452277014553),(176,1396146124410445865),(177,1067467474789310662),(182,113812742193290),(184,4300390825198883615787042833875091),(189,1288115257482666006),(203,10604470407),(207,6288294709540321106910483858055195),(208,4722884447410435317786),(209,4243142980359495606301),(210,6936791011218813042828),(214,51990009038567735256424479),(221,1288047087694594070),(222,1288047087694594062),(223,10551893412126692392977),(224,1288046537603203086),(225,8855486620552029077654),(229,12765664862997775466522),(235,711654513232322591),(236,86871888756769),(238,117570471175457090184601610),(248,87421443252359),(255,8855504605810728960144),(256,80273610948643),(259,203417369329699),(261,100949475383920686996774982),(262,74962292993498190583291919),(263,963870386017198219),(264,124804368777350),(266,14905419600110310195234),(267,95117554827398),(268,815247750492995727),(275,194621209362531),(279,13208413748962376736809),(283,75264524664624667032158396),(284,10846928735012546469894),(285,10847144907794660253702),(286,544997684231667760),(287,614066923509530014683861999663),(288,1121523315976298665),(289,87971601760283),(291,819738701105192983),(292,810742502202245148),(293,8523413684433464967302),(294,72544293780341087542706320),(295,1035927981128999046),(296,1035927981531652230),(297,10201604120),(300,64985666478548567813398552),(301,1035927976296177703),(302,1035924132234158225),(305,12618090910408166268998),(308,1085438435944423438),(309,1049465169229701254),(312,247614002861602096447494873094),(316,7600707147085568532502),(318,10994736874783114616842),(320,11678351531),(321,11544125578),(322,8275540061166663158907882950623257),(324,7600878292668978028559),(326,172630640795674),(331,6715326495142875758642),(334,96218878550169),(337,4722776351119813894163),(339,91279803055139257592438811),(340,12987016787981905428497),(342,75264524642111064458494120),(344,411078048925814595148352666896638757109794),(348,932353985255563403),(360,30225580708309479234822183),(363,1974504),(367,1085463728604979342),(370,9187564026180326891665),(372,1085467577835462710),(375,1974377),(376,9150666051479267893455),(378,170432020275238),(380,106390194929469434559586381),(383,576487143736950822),(385,11289920813158069854226),(386,132502963167313),(387,12215287987),(388,11611144337),(397,113810125013137),(404,1117027412192166038),(405,7932924206644854997131),(406,9150296677684942733342),(408,2596396046595079620652669866336285),(409,136129065463146919049809389030130734678022),(410,1932061834408574990),(411,614090802635468669987398058016),(412,4243161012903638130713),(419,1121521663084945561),(421,131953610203190),(425,1396179110094749718),(431,100952906644960378473758734),(437,9187559539076260094150),(438,7932802596809591758872),(439,564565645203929936007949082760),(442,1040445877024710791),(443,2150183032896596138257680794451978),(446,14795212040019890470978),(449,8855364992570999177258),(451,9150670554527931424966),(456,38689869442725882091987023),(457,12618090910408166268950),(459,788217906391654539),(460,34760011924705549868023833),(461,8486470661086043586694),(462,125908511481958),(463,846849518089030855946956030024),(464,827042477460455760500823244872),(465,13060772240176380764199),(467,990878240020267153),(469,118211392749703),(470,2029367045683685826574),(471,16174653597),(472,114363102224523),(473,111829881547431942942285874),(474,12618036865563303231567),(475,132506990485680),(482,113812742430862),(484,4722803382067117940761),(485,1080981568514555993),(486,1085459879844585601),(488,8486470663288824971398),(489,788223403681267857),(490,8486430102296889712670),(491,10552249231684848181280),(492,117657945587801),(493,55011991501149145550733358),(495,2028466291749516073564784185065478),(497,103369872903525593663594566),(502,7933036814229268979851),(503,12175328519691929477130),(504,86871620321313),(505,130305953980587),(512,2332724718724998253256490438705158),(513,69823399137573463825432678),(514,74962293182703809349656776),(517,94568604172318),(519,435806883542358030672054009992),(520,132505983885488),(521,62265435742893121473282080),(527,128104917229737),(529,1504246261309063182),(530,1504246261309030414),(531,1504245711217672206),(532,66528037625944),(542,16107184218),(543,12987052816778656350240),(544,118211392823431),(548,70372771053594),(549,508960090113040416),(550,972895730300936330),(552,6715331001493094449206),(554,1085492868750647441),(555,871556941077111500176368533536),(556,7895909108658951888924),(557,1753174),(558,69519950035413761051132071),(563,5608386711942404169778),(565,465522895143708307142464802077541291606022),(567,12618469225971206258775),(568,12470404365078758055954),(569,8657428523),(576,1056874),(579,963870379506606103),(582,932341341274325127),(586,914318695957930123),(587,5866771760855215292512),(588,1080977166776877137),(589,846820506821127387566534443087),(590,4340886313113935610648314830774302),(591,118761685942470),(596,711654513232322590),(597,1540279456911474710),(598,1540279456911376406),(599,1540278906820018198),(604,14429577351),(605,68916704763853643288092819),(610,123314123386405015691821122),(616,12322906976431257542670),(618,284758551638698822890219233322),(619,7637740263871517638790),(623,8412526041763025109131),(626,136903627759817),(629,1121521666105114777),(630,125359158403281),(631,136354006221005),(633,886401642377635721902182555727),(638,1558296054712647754),(639,104580053358461655569883162),(640,1558296054712582170),(641,1558295504352788506),(646,594273484292761453870071906392),(648,247616118703174372530829410332),(651,702641815480746077),(652,1558298803491717149),(653,576519580202426394),(654,12987052816778052313120),(655,1288082821822521366),(656,7018560508610361091499881717309471),(657,12765628834750780792858),(658,10551947463568625229841),(659,96768768434215),(660,125355869544583),(661,4722722293080878473238),(663,96218408689806),(664,157787636555798),(666,114363102232747),(667,12987084341976316444752),(668,12986944727638820388896),(669,12987084341976316444704),(670,12987084341976316379168),(671,12987084341976047943712),(672,968361891486474387),(675,1414189110893363247),(676,227),(679,24832032869),(688,132506722107537),(690,1974501),(691,170434436685879),(693,1974441),(694,128106460790951),(697,4242998852526968881174),(698,1044962121573064870),(703,1049465171377447046),(704,968361891486376071),(707,819706265579470877),(708,1035926881885814886),(711,8412683685340961161351),(712,132502963200105),(713,100059182391339),(714,1121528812259319953),(715,1288047087694618638),(716,1117020816129196200),(717,9150666051479267508390),(718,968370137823649937),(720,916110389636508431187848912939),(721,819684821210210321),(726,932333094467477639),(728,32947139713123221101887532),(729,1639371844329504812),(732,1116991674373087384),(733,100059182260251),(734,131957301805228),(736,126454307012635),(737,9150548914451736584283),(739,132506721820832),(740,819740897712545809),(746,15906513073),(747,136352126795905),(748,576519580202450991),(753,14832705692),(754,67133275189388981916361330632406958114),(757,111834124528259073936080926),(765,1675405039931916340),(769,136355885252788),(771,1085481323206942862),(772,1693423836756484184),(776,15089733908563597942790),(777,98967590600800),(782,5313238813359584133136),(785,262474119626695491017844785186),(787,103375480398456633684475911),(788,3473536),(789,571997215260460432665081200814),(792,14351864145614343323654),(793,87421711663243),(794,14499438098204019736582),(795,14647012050793696149510),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(801,9187577558973267247304),(802,576514084792041504),(803,3547451),(804,8523422700980246069390),(805,14499591230488700059682),(806,3350797),(808,932341339932188702),(809,75264524642109967430238414),(810,3514641),(811,3186967),(812,170435510427703),(814,3514649),(815,819754099772031030),(816,3383583),(817,13651671604913836523570),(819,932357286340444295),(820,3514655),(821,96218878574749),(822,132502762291357),(824,3187043),(825,788217906391629963),(826,3186983),(828,59485062437019639940397353020015870024),(833,4722830383870988599310),(835,968361341193633816),(838,4722803382066648186909),(840,4722852930459380867114),(843,3547447),(844,2892091),(845,3416379),(849,87421510336535),(852,112443752355270242096021554),(853,3187015),(854,38689574294820702671994959),(856,10551947481161817915423),(857,14942313105852063088706),(858,80273610948709),(859,15052993570294320398402),(860,711649014735487006),(861,576524531696025650),(862,12987016787981905813536),(868,3481935),(869,3514703),(871,6715330994895218917430),(874,1035908187906162790),(876,38689205305894383349137437),(877,8486322025257252274310),(878,3449175),(879,3514711),(880,85768350162971),(882,130303940485286),(883,10551929453568162258958),(884,3514715),(885,1026924630164873355),(888,13355929156955451023407),(890,1080944184179867760),(891,711652309847171095),(892,702641815480746012),(894,98967925956720),(895,968370137890807943),(896,564555065922452715531917860897),(897,3449191),(898,316940156329556390618482655263),(899,702645114417979425),(901,10552465377525772836886),(902,936862535235526815),(903,927828394320977935),(904,3245502479459905033489213183672334),(905,3481963),(912,1116972981198831736),(914,3481969),(915,80273610948714),(916,1080959577744998449),(917,788222854261104782),(918,3449203),(922,8892150391029698576400),(924,14362001441),(925,10551929453568162258970),(927,36574175471427284128497689),(928,12322906976431257542726),(929,1040455773166624934),(930,4722762847470307696671),(932,70376865300568),(933,508960090381549647),(934,87421711687819),(935,136899802038305),(936,3440768),(937,9150670557827942441133),(938,932332544577454225),(939,2596433184796258276661797782233110),(940,5866771760855215292522),(943,75264635318065312367788238),(944,1396211548909133874),(946,131955220938833),(947,9150670557827942449320),(959,684627416971264024),(964,8855364983775710937118),(976,1035927977571672118),(977,783712107270357025),(981,118208171548814),(992,9150269678078216847392),(993,819741997224173593),(995,117112015798416),(1007,11611119761),(1008,6973689009563667505206),(1010,819735405792378934),(1011,1040450275608486038),(1012,927821796849270862),(1014,963869287847886934),(1016,80273610948698),(1018,810740302641627182),(1019,4722911471756710117408),(1020,851280396406726710),(1021,125903880405126),(1023,8855364983771751915550),(1025,103365905473681),(1027,544755278406032920444406988938),(1029,1040449725382910156),(1030,702640713217318928),(1031,114363102494918),(1033,11543978038),(1034,55011954395986316006522906),(1035,3209981194294905790490),(1037,11142315362309238030383),(1038,1932087675817869326),(1039,711654512695975969),(1040,69823804979453883109982342),(1041,13577312604388730871887),(1042,131957301805227),(1044,66497856824778177679360139),(1057,136901411913752),(1061,132504976629838),(1062,1116991675178483841),(1065,13651626560120932646962),(1075,16710549528),(1076,316942875637788180050570698778),(1077,8855148803294063091727),(1078,14315123807345938333762),(1079,4722803380417313579025),(1083,7895782972683872108566),(1119,783705507583754289),(1121,314458461417654990012810790051927154638991),(1122,16644055130),(1123,8412683685342639022215),(1124,98967926177888),(1126,846772947817529377),(1127,1117019161626460249),(1128,1117024659184681049),(1129,1288079523354763286),(1130,3449209),(1131,1026940026482163865),(1132,103365838348433),(1133,126450682552347),(1134,4722884455657577693222),(1136,8892177408229484199969),(1137,122406174417886809864421391),(1138,1116978479696125980),(1139,576514084792107040),(1140,576511335945879578),(1141,576514084523606048),(1142,8855473062466563088465),(1143,8855148803293056737310),(1144,8855473083357954695207),(1145,3481959),(1146,576511335945814045),(1147,1026942225639629000),(1148,10551749296938616569873),(1149,118761685573767),(1151,8412692695292820635790),(1152,1666395090623021111),(1153,118207567044691),(1154,3547423),(1156,1080949679992873053),(1157,3506304),(1159,86866720808990),(1161,16711983320),(1162,1288079523354763278),(1163,1026919682966675598),(1164,1360145914559586318),(1165,91280319559469721832374286),(1166,932354531118497878),(1168,16617114724944771795730637837180223498),(1169,118207567044679),(1170,103367400792108542871592982),(1171,571996610391708742179544744038),(1172,10551974489564368805902),(1173,1117024664487215270),(1174,968361891486441614),(1175,576478346570022926),(1176,5903674260600472125494),(1177,932341340871843994),(1178,7932816107058786025568),(1179,3514721),(1180,2029367045683685801998),(1181,3449143),(1182,10552262773820952797201),(1183,12987016787981636993041),(1184,70372435574806),(1185,80273610948704),(1186,1040449725382910154),(1187,716150961873731630),(1188,788217906391621767),(1189,3481903),(1190,5866722219609308266574),(1191,716150962276384814),(1192,8412526042313250930856),(1193,3383607),(1195,576508584750628889),(1196,48060188423039454460649489),(1197,2547999),(1198,576522881690370096),(1200,4722830383871055749134),(1201,3547439),(1202,100952906816085069752877070),(1203,8296332496021207130562548075782162),(1204,70372099964954),(1205,11745468576),(1206,1117010367546597430),(1207,1558298803491651613),(1208,932341891634380959),(1209,576478346570055702),(1210,118208171557017),(1211,1504253408134668358),(1212,827009236169709322316370542671),(1213,788217356300238987),(1214,932341340804694166),(1215,103365838373009),(1216,2892111),(1217,3416411),(1218,1932092074401251350),(1219,118211594018951),(1220,64985629549024475609833505),(1221,136350046101534),(1222,72846304045475188767637681),(1223,136351656714294),(1224,16174653600),(1226,103371643655833837485285398),(1227,13208413754460270542886),(1229,711631969956159518),(1230,126451555524704),(1231,1288115257482665998),(1232,136354877939814),(1233,2089335797133173826439968242941962),(1234,4722803382066446860314),(1235,1035914786183626779),(1236,7140022261010161706786314215194656),(1237,16644964481),(1238,13208386729564038815782),(1239,131955691233424),(1240,136351657074840),(1241,571997215260460429914624344232),(1242,968361341596418201),(1243,1035927975893524519),(1244,8117288055794293702795),(1245,14832787611),(1246,70376865202264),(1247,11585037213480861949983),(1248,66496823744058005491163275),(1249,810742502202261534),(1250,12618009843414642122777),(1251,1433769),(1252,1693419988130209817),(1253,3416435),(1254,1360145914492403726),(1255,10551947467966671740953),(1256,576523978249003034),(1257,932341340871843987),(1258,118208171458695),(1259,10552186154348875866134),(1260,118208171581587),(1261,13208332681418425950255),(1262,932333094467453063),(1263,96218408771726),(1264,576510782230224918),(1265,1040449725315375251),(1268,199018785882147),(1269,9150287705671201398812),(1270,96768432914478),(1271,96767694839953),(1272,576509136654090262),(1273,3416427),(1274,549957784193497929607120731413282958934050),(1275,10551893420373029634070),(1276,1116976276981891161),(1278,1085497266461343889),(1280,224308023312483),(1283,170435509936150),(1284,1040449725315760270),(1285,8412710711340798935190),(1286,576519582752784426),(1287,936862535503962271),(1288,544988887400505424),(1290,7932924197847889428614),(1291,100616455241779),(1293,12148146336),(1297,1026919682631098536),(1299,136905573990569),(1300,6715398548333900587023),(1302,936862535235395729),(1303,103367400792108542938767439),(1304,2028466290842674116885172300431366),(1305,819742003264143393),(1306,11812462749),(1309,55012028466727876987764790),(1310,8855256889684113629238),(1311,1040455770549117063),(1312,69823878608786598065922194),(1313,316941969755170267668999782422),(1314,117269494288329120636485649),(1315,1040449725517127830),(1316,96768768532615),(1317,316941969902793790644325449754),(1320,3383424),(1322,932333094467485841),(1323,576490992228941846),(1324,932325396946477086),(1325,117570803266390011985125382),(1327,96218006134929),(1328,576523977913352218),(1330,118761685926023),(1332,96768768704678),(1334,10847144907794660253719),(1335,4722848418062922276878),(1336,1085492868750647503),(1337,1896078671618916402),(1339,289712427268365160154757873716),(1340,13208413754460270772294),(1342,8560329705974532849870),(1343,136900741677086),(1344,1558296054712582175),(1346,131951999590430),(1348,1035914785915191329),(1349,576510782230224910),(1350,1630362445917470767),(1351,74962256293718159898493070),(1352,100949475365906288218857546),(1353,1040450275608510671),(1354,87971601760395),(1355,10551893412126692425745),(1356,936862535503962257),(1357,103365905473693),(1359,103915392925792),(1360,72845935034027572639170704),(1362,10737918001),(1363,132503768924305),(1364,1121528264047395029),(1365,5829855740962542395422),(1366,788217906391629969),(1367,136353804386393),(1368,932341340804620427),(1370,972895727415115923),(1378,2068998919981883390543564107759622),(1380,1914089222441812010),(1381,7600761199081552486428),(1382,14462706768234112671750),(1383,96768768655499),(1384,1085466478122352670),(1385,132501889851537),(1386,128104850071694),(1388,1630361895557480459),(1390,16711516266),(1392,972895731106177177),(1393,125359158263965),(1394,1666456664415027250),(1395,132506990542993),(1396,8117382631936224346265),(1398,1630361895557636173),(1399,127008761258150),(1400,1040450275608019079),(1401,8855364996965891448886),(1402,136128068501605072126751667825461470355474),(1405,1040450275608092807),(1407,8560329705972183711912),(1409,819754100107386934),(1411,8154420235271450837128),(1412,1121521666105204940),(1413,8523373161384344993938),(1415,13208332681419566997542),(1416,16175112368),(1417,932341891634380939),(1420,720663362090942603),(1426,1080962878159519856),(1434,1012654900665982928595003260938),(1437,170432020275222),(1439,98967590600810),(1441,927840490828922958),(1443,10469236763),(1446,1035891143395270746),(1447,113256879095883),(1448,109413616332690025366282270),(1449,14942272563556993163270),(1450,96768768688167),(1454,3408000),(1456,3539072),(1459,108203104088588605979025455),(1460,70372771119130),(1461,117269494126181939113377821),(1462,16174219370),(1463,8053981290),(1466,103365905424529),(1467,131948911910955),(1470,98967590600794),(1474,711654513232846881),(1475,9150512885652569923662),(1476,136347495161883),(1479,103365704147089),(1480,810742502202146832),(1482,11611136145),(1489,8855139800492855271457),(1490,927838841628008529),(1492,103915124400218),(1493,132503768899729),(1497,1117012018358452376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4344d082ef09a9 0x744c784810556 0xb2415986850d96 0x44c106802108e6) (w 0x436067856b0bae 0xf5c1aa8a9b0dc1 0x134436689050c8e 0x10cc0ea823f05fa)) (q (w 0x263c2ee8373118a 0x33c2eb820d003a 0x9a42d5810d0042 0x12042b585d7041a) (w 0x43608980cf08e6 0x44e3dc862f0f5d 0xd2c340893b0645 0x11cc159801d021a))) (q (q (w 0x2c943178612841b 0x1dac317886a847f 0x8fa134ca85010e 0x22b215bc2e105ce) (w 0x21821c0c88d0c5e 0x60421e43d78c5e 0x1ec08c820c8813 0x2a140f781cf039a)) (q (w 0x1024089843d0316 0x8417e82c902ee 0x744134420d821a 0xcf419182b70232) (w 0x8417e807b06e2 0x252c49d82b3021a 0x8341aa869f0d3a 0x84164847305fa)))) (q (q (q (w 0x48429889ce841b 0x13fc3178908856f 0x2bfc4d986170706 0xbd408c82330702) (w 0x1a74374893b1676 0x44c20483550d42 0xadc54281ef03ea 0x842a482fd087a)) (q (w 0x75423982ab003a 0x8fc111834504a6 0xdc6086833d0686 0x1a3c34d840906a9) (w 0xe0e09482fd1676 0x10860f781130042 0x24e408981fb04d1 0x2a1401082fd0706))) (q (q (w 0xdc406481290842 0xdcc0ea834504a6 0x434239801d041a 0x836086801d0696) (w 0xd940868343047d 0x4344d5820d06c2 0xd6417b8350821b 0x9a619e823e841b)) (q (w 0x9a21a8c2ed13f9 0x2143e342698686 0x10444c5838b1006 0xc641298625056e) (w 0x2c4400e898f0676 0x16642ee837303aa 0x842b585db076e 0x11c4d582dd118a))))) (q (q (q (q (w 0x2a843124085821a 0x205c06483290fce 0x7f40b9898b0292 0xd241d7816b079a) (w 0x8417e808512a2 0x17741db856b0b32 0x2c4400e898f0bb6 0x26ac16e837303aa)) (q (w 0x170a042c10d008e 0x71410c810108ea 0x169c13682c3038e 0x1a4c425871307ca) (w 0xe2c17a880f1316 0x2314114856d056e 0x1b94010858d0ba2 0x75400e898f05ae))) (q (q (w 0xb74588848106e6 0xc5c18985b50b56 0x16dc426833b04a6 0x26ac0868047010a) (w 0x7422e86e48433 0xb7410c810d008e 0x2142db810d008e 0x43402389c71356)) (q (w 0x11c16a8268810b 0x86604280cf021a 0x7406782b70695 0x2141a282530042) (w 0x10f410c837303aa 0x8fa10cc085019e 0xd0c19e8a9b05aa 0x253a15bc10d008e)))) (q (q (q (w 0xafc0e2897907ae 0x46409482290192 0x1a5c3648b3b05ea 0x741a587310e5e) (w 0x11c4b881f304a6 0x40410b42bf821a 0xb0c05581c5038e 0x151422f8381147e)) (q (w 0x45c15f85ed0bde 0x8842f985fd0c2a 0x25c43b2896b03e6 0x2e54086804705aa) (w 0x74067834b05fa 0x1a5c5aa82f48157 0xb5400e834b0e62 0x214067810d008e))) (q (q (w 0x138425881708203 0x15bc0e281c71186 0xb0401382c314fa 0x88406782b70c2e) (w 0xd0c4b8896b03e6 0x11c16a8085003a 0x16840e54117821a 0x32421e86e90706)) (q (w 0x71c17a84bf0d2a 0xb0416182290ada 0x44c240834b0812 0x25ac0f98253056e) (w 0x33c10c8a850202 0x11c16a801d0c32 0x2ac08b8085021a 0x12040108549060e)))))) (q (q (q (q (q (w 0x8645428221056e 0x2ae042801d019e 0x1d942808539169d 0x1a8450786e9126e) (w 0x10f42f1835511ee 0x1894204850509da 0x44c24084c30c2a 0x2a145ca8223056e)) (q (w 0x9b44b581d50432 0xd0c03a802105fa 0xd2c110810d008e 0x40600e8085019e) (w 0x142c05b8b4f0a05 0x12f427f82c508be 0x2cec17a81190452 0x1a8434e86e91276))) (q (q (w 0x3242048355087a 0xadc08984810842 0x25ac0f9825305aa 0x864542810d008e) (w 0x214067834b05fa 0x9b40108101003a 0x21406782690156 0xb7416c823e810b)) (q (w 0xd841b2810d008e 0x107c16b40ab810a 0x43402389ab0bae 0x9a2055c0ab010a) (w 0x2141b280ab019e 0x25c19a890a810b 0x7a43bf40ab810a 0x4360d689c28203)))) (q (q (q (w 0x295a089c08512b9 0x21453082fd055e 0x5c655587dc822f 0x14fa0e2c54915fd) (w 0x21429d4219810a 0x94e042860c847f 0x1732134c0850c1d 0x2142e542af810a)) (q (w 0xafe042853c856f 0x173a183c0850a6d 0x2144974313810a 0xd2e04288e6866b) (w 0x255a1b8c0851281 0x2145214381810a 0xf360428a4a8707 0x1c121ebc0850e89))) (q (q (w 0x2145284409810a 0x10f604287488843 0x1d42227c08516c1 0x2145ae445d810a) (w 0x11d6042890a88e7 0x25a2240c0850c51 0x2144b9448b810a 0xe4604283908923)) (q (w 0x23d2258c08511d5 0x21453744d1810a 0x13fe04288dc89ab 0x2da2298c0850c89) (w 0x2142ec4537810a 0x14ee042868c8a73 0x182217fc08505fd 0x2144b0453d810a))))) (q (q (q (q (w 0x14ae042852a8a7f 0x11222a5c0851349 0x2144d44449810a 0xf2604283c88a9b) (w 0x1b622b4c08513a1 0x2144de456b810a 0x1436042850c8adb 0x1a0a2c6c08513c1)) (q (w 0x2143e04599810a 0x16a604288e88b43 0x68213cc08504f1 0x21453041a1810a) (w 0x172e04287568b87 0x1a422e6c0851419 0x21419845cf810a 0x175e04286ac8663))) (q (q (w 0x265201fc085007d 0x21403645d9810a 0x177e04289f080db 0x18722f0c0850d75) (w 0x21420945e3810a 0xcde04283368827 0x28224ec0850939 0x21414b40a1810a)) (q (w 0x17e60428a8a852f 0x21a228dc0850a35 0x21407d45fd810a 0xa16042828481f7) (w 0x21ba2ffc0850e21 0x21443b4601810a 0xa8e04282a28c13 0x1fda05ac0850169)))) (q (q (q (w 0x214077460b810a 0x43e042810e81df 0x115a17cc08505f1 0x2142334457810a) (w 0x119e05b8648810b 0x2d3c1af86c90901 0x2c44ea460d90ae 0x18560f783968c1f)) (q (w 0x1f9230ec93b08b9 0x187417a4629942a 0x18b617e83708c3b 0x20b2317c05d1051) (w 0x191650486418b9e 0xb1441685d507d9 0x874322824f0b9e 0xfb641d80030b56))) (q (q (w 0xfb406485870341 0xfb641887a50302 0x161e24085451591 0x16922eac85d10be) (w 0x120438985cf169a 0x9b42ea826d0b56 0xcbc09d45cf8b56 0x289c4bd834700ea)) (q (w 0x2204492861b0232 0xa0c02e82810ab6 0x1022197c45b0536 0x133c263812d15ea) (w 0xcbc4bd88b70fae 0x11a449284c30232 0x116c1ca88810722 0x17414088011136))))))) (q (q (q (q (q (q (w 0x11d436f829b0506 0x170c00e883a865f 0x20ea1a3c7d70316 0x4641a3832b1676) (w 0x1a5c19788810736 0xc004805d089e 0x173c45582830502 0xa6c13685ab0baa)) (q (w 0xcbe13685c28657 0x10ec1aa8699057d 0x223c2f181810a16 0x18540ea81f50f6e) (w 0x170a1a3c8810ce6 0xbf41a387d70316 0x16ac140801d1076 0x220442f829b04da))) (q (q (w 0xd1e14d828300ba 0xc5c317861d07d9 0xa0402c83f304da 0x290430f86210536) (w 0x74004855b0452 0xe4614d82810656 0xe4437285d30ae1 0xcac14d82810a92)) (q (w 0xfb632088308723 0x1524120833d00e9 0x1d614d82810656 0x113c34b82f507d9) (w 0x1d45478229048a 0x152413685ab0722 0xa0402c83470656 0x8414d82830536)))) (q (q (q (w 0xec42e882d680eb 0x90603a829b0506 0x904412840d0a69 0xaba03ac29b00ea) (w 0x9063ec87cf11de 0x1f543eb899b1519 0x151c18885e0848b 0xa06227864705ee)) (q (w 0xa6e010862d1061 0xa6a195c119003a 0x128c25285f1142e 0x130c1c684bf08b6) (w 0x21fc2a2842914f2 0x220c44085491256 0x11cc4e5848111e6 0xa6e1958021110e))) (q (q (w 0xbd4195c01d1061 0x113c34b829b0452 0x74c3e6429b8042 0x5dc08c807b0372) (w 0x7d412387cc8373 0xb3c1b98769068a 0xd5c0dc89190592 0x191c4b180a10a8e)) (q (w 0x2a6c3e642cf889e 0x18d41ac81870f5a 0x3842e1834f0c96 0xa6410b826d0cee) (w 0xb0451f823b050e 0xb2412a8a69159e 0x21ec3f788450a92 0x84227864705fa))))) (q (q (q (q (w 0x85e02382290abe 0x251c05280b50ed1 0x126443c40b583a6 0x1f340d986e7123a) (w 0x24140bb81b9016a 0x11c1c68119089e 0x220c24087250626 0x3a404085fa816b)) (q (w 0x17b42f884830622 0x170c2b4859f04f6 0xb3c10b82b7016a 0x642b885770af2) (w 0x152417a83230452 0x220c44087ef108a 0xbf418e829b0c0a 0x1204392844f0d2e))) (q (q (w 0x157c01084731396 0x206132841e8033 0x70c2b184a708b5 0x116a05ac1190af2) (w 0x117c1c684a70982 0xdf436941b98232 0x70e22d84711612 0x70c09483450f15)) (q (w 0x18640dc85630afa 0x3a402389c7016a 0x120c17a8323136e 0x151403285f10be6) (w 0x23cc4e5801910fe 0x113c24084730d2e 0x21f4010831d05fa 0x220c440887b108a)))) (q (q (q (w 0x120200cc32b0536 0x1b7c23a40b59296 0x6e612180a081d3 0x183c18d825d0735) (w 0x7540f784568387 0x4640e18b9112d6 0x8417e83710ec2 0x24ec23a89370986)) (q (w 0x160424b41c388ba 0x1edc0ed87d6842f 0x1741e980468477 0x5340bb81950142) (w 0x6e2121c1d1039e 0x29437c8047029a 0x1edc17e8243013a 0x16041b681e50f4a))) (q (q (w 0x7540108b850e0e 0x2b2c08741b9803a 0x11c05b814f0f52 0x843d682fd0142) (w 0x1c02121c0a302ee 0x11c4b583410676 0x843b682fd0142 0xbf4050425d83aa)) (q (w 0x9740a7804704cb 0x28c0bb824303ce 0x148c36742438042 0x11d40f386e90ec6) (w 0x90c41887a50a16 0x65407e84c1071a 0x514051817700ae 0x6e60dc801d0f56)))))) (q (q (q (q (q (w 0x1f140dc81a108b5 0x843d281db0a16 0x161415841b99062 0x164c14089630487) (w 0x11c227856d0852 0xba4143829d107a 0x20d4010833b1026 0x71212ec2c90fc6)) (q (w 0x10a42b688390af2 0x1cd43b1883d11b2 0x11a412e878303d2 0x20c4010845b12da) (w 0xd9c1b982611082 0x16043f241c583aa 0x1f143b185410e9a 0x9760ea81df03d2))) (q (q (w 0xc4c11e82f70485 0x164c05089630e4a 0x11c2278481088e 0xa1c14e883d0ec6) (w 0x204c42082e91606 0x843c188670676 0x90e16487e3106a 0x1d8c581833d0389)) (q (w 0xdcc12181e904ba 0x6e60ea81b906ce 0x1d340f881431475 0x90e0c081a0838b) (w 0xd2c12ec50b1061 0x36400c429b8986 0xade1bf8bb28563 0x1e9441981e50535)))) (q (q (q (w 0xb3e5ca88128537 0x76c0f387c50ec6 0x1084377825d047e 0x130c419829b0f06) (w 0x3a41c9425d8f4a 0xa6e02281ca81d3 0x20c427385210191 0x1ba40ef878315c6)) (q (w 0x141423a834b0dbe 0x20cc12e84c3106e 0xadc2de42e98f8a 0xb5c1b982a11026) (w 0x15b42f985790c4a 0xa862618367087a 0xba6174884104ba 0x10cc22585dd1079))) (q (q (w 0xcae26188330962 0xd1e3d281e51065 0x3221a7c83715c6 0x344508845115f6) (w 0x141441b843309da 0x20b41d28a2c81a3 0x10a441c80d10e96 0xcf418b884109ba)) (q (w 0xdcc5538b03107a 0x1f143b187a506ce 0x7540ef81e903ca 0x1e0c419834f0a0a) (w 0xb3c2d1876281a3 0x76c419434f81a2 0xdf41a787c486fb 0x139c5788450869f))))) (q (q (q (q (w 0x3244988839028a 0x20f42238a11047a 0x2a6c42089910592 0x1f141b383451026) (w 0x34428281d503c2 0x1e94419883715c6 0xb2448c423d869e 0xe4e3ef88128723)) (q (w 0xd3c3d2823d0ec6 0xb3c3e240d181a2 0x8f61c987a506fa 0xb3e11e83470f05) (w 0x6bc1a3c4150b79 0x2c0c18c83170c4a 0xd9c5ca8803154e 0x1f0c16780d103aa))) (q (q (w 0x28cc11ec23d0f06 0x6ac0bb81b8859f 0x1e0c409829f1076 0xd9c54d883303d2) (w 0x8f43b180d103aa 0x8f43b185c9059e 0x6e60ea899081a3 0x173211ec0e90041)) (q (w 0x2cec01042cf844e 0xdf623485e0869f 0x180c1c584110c49 0x16dc1db82230442) (w 0x1f740d187bc8727 0x1f3423483cc8347 0x52440a88170996 0x40a1d2c31d05fa)))) (q (q (q (w 0x5241d28815102e 0xc7406481a305fa 0x189424783928207 0x5ac0818329097a) (w 0x841a4817303e6 0x33c1b282e31322 0x16dc10d8221063a 0x82081c3af0372)) (q (w 0x1b8443c416b8c5a 0xc8c536832082e7 0x20c42fc87c48347 0xcec1a0800c8443) (w 0x2b4c1f88565063b 0x1eca1a4c1d50372 0xe4e44587d303b6 0x11541c5803901bd))) (q (q (w 0xbb4208403985da 0xe4c18e81d681bf 0x2e121d2c3490372 0xe4c1d287cf063a) (w 0x2a18ec3490372 0x1ae41a4c33b0682 0x1f3c5c283a58a52 0xebe0dc8393063a)) (q (w 0xec64a181db0df1 0xe45838025081d 0xd2403c83b1006a 0x37c0dc83af03ae) (w 0x7540ec839305da 0x7840074035863a 0x2a9c29480399286 0xd41b3831d03aa)))))))) (q (q (q (q (q (q (q (w 0x1e60dc83490372 0x75401a836711c1 0xe9203cc079006b 0xc7403c80350372) (w 0x99444e40358aca 0x25fc0c58021008e 0x7841b3876d10fa 0x75444587d30726)) (q (w 0x99203cc01d01a2 0xc7659f80df8316 0xc7419d80df0f29 0x25fc0d688cc863b) (w 0x74068831d008e 0x7541b3837304c2 0x37c023431d83be 0xc743ef896b0ee2))) (q (q (w 0x7406881d503c2 0x17c422f8a0a81bf 0x1f542f585450e72 0xdc4114811915de) (w 0xbf434b872d0642 0x1f5c227845d0716 0x8400c854901be 0x1e400e80d1006a)) (q (w 0x270a01ac5150a26 0x132c21440df8682 0xe2e08b806c863b 0xd9c0c588cd008e) (w 0x75a1c9c1b110f2 0x77c1c941d78362 0x75c00e80d10242 0xe4c01a878c8727)))) (q (q (q (w 0x7321c9c1b103ae 0x6841b881770232 0x7406882fd0f16 0x18b21d2c1d50ef6) (w 0xe9400e80d10252 0xe9628283930e72 0xbf41b881191415 0x14543a685810ff6)) (q (w 0xebe28989d908f2 0x7441d8c9891285 0xec21dbc1d513aa 0x14541db8a0b130e) (w 0xebc28989d908f2 0x7541d2801d01a2 0x1e440f4876c8763 0x69406d43cd9116))) (q (q (w 0xec40c98b19009e 0x7544ec83af079a 0x740688367074a 0xe9401a87ce874b) (w 0x53449a43a58726 0xe660c08398875f 0xec600e837101a1 0xd5c0af8aa70a19)) (q (w 0x2943d185370bfe 0x74417e817700f6 0x7540a6831b039a 0x57e0f287a70f62) (w 0xec206ac26701a9 0x2740e8811905fa 0x7542c0815f0df2 0x57e0f2801d01a2))))) (q (q (q (q (w 0x57c39c84590671 0x34428281e50f5a 0xe4c1d284a9003a 0x1ce41cc887882bf) (w 0x1ebc00e80d10a0a 0x3ea133c3a502be 0xebc18d81cd02ee 0x99444740fb90f2)) (q (w 0x7406887a30673 0xe6416d82c28733 0x2740e7817700ba 0x7540af826701f6) (w 0xe4c1d284a90a0a 0x1ce4121878a81f7 0x141407d877906da 0x78c3d740fb874a))) (q (q (w 0x3ec383876b0f1a 0x90c43c40fb874a 0x57e3d785050e72 0xd0419d83390fe9) (w 0x57c0a280a302ee 0x7406880fb03aa 0x2e440f3824882bf 0x1a5c2b380a284cf)) (q (w 0x79c3b84393889e 0x5dc17e80a10f6e 0x99c4b580470726 0x3440af83410676) (w 0x3ec0ea81d9003a 0x8ac16682b482bf 0x6de0db81dd0c72 0xc4417a83a30bd9)))) (q (q (q (w 0x9d431d81b70df6 0x2842b485c304de 0x18b4098812b0366 0x11744b186970e5a) (w 0x12c20d9c2fd089e 0x130c06881b78866 0x118c28842679066 0x20d441c849b145e)) (q (w 0x20f42a486531056 0x130c20c8439086e 0xffc419825d0332 0x20dc58480c909d6) (w 0x64237880e84df 0x2c240648267019e 0x1b74137882d106e 0x20cc1a584b108ba))) (q (q (w 0xe7a137c0d10986 0x202c06482cd88d2 0x28f21c9c55f105a 0x18ac15d80a90bba) (w 0x25143a18403080e 0x20dc41682cd0192 0xe141bf84330abe 0x1d8c2da8ae68577)) (q (w 0xaec21c843b107a 0x20ac41a81510d56 0x10cc22e86dd0a92 0x130c419834b0962) (w 0x122412942bb81a2 0x21b43558392873f 0x1b741ff839f0a22 0x1174258826711aa)))))) (q (q (q (q (q (w 0x20ac41a84c30696 0x20cc12e819901a2 0x98c41843939082 0xe4c1dc880b0192) (w 0x12c4133826f0dba 0x344261882d08ba 0x7bc15043939066 0x21041a5850504ba)) (q (w 0x344261883304de 0x149400a8238873f 0xe34110858309fe 0x1e8441d83870cf2) (w 0x20b41c986751072 0x10ec2228a45107a 0x1e0c3b183c9088e 0x20d415081f903f6))) (q (q (w 0x99c258825d1056 0xd2c28485070a0a 0x11d4334845d0e06 0x20c4419826f1082) (w 0xe7c3e280d10986 0x14dc18885fa8473 0x99e180818d0bde 0x4e4318808d1229)) (q (w 0x21b439b865704ce 0x141c00d83b90d66 0xd2c074846904c6 0x117439686dd0962) (w 0x57441884750cd2 0x32427784f10c0a 0x20ac3f188350986 0xe141bf883301a2)))) (q (q (q (w 0x4e611c881107ee 0x9740fb81c505d1 0x10120aec239056e 0x111441e882d0576) (w 0x5743b184470876 0x20dc06884c30962 0x71611c837f1066 0x141c39684f5024d)) (q (w 0xd2c22e85cd088a 0x20ac41a87a10962 0x2592093c83b01a2 0x10ec04582191302) (w 0x49c2af8927105a 0x204406885490b26 0x49e30283f7070a 0xda432f82eb0655))) (q (q (w 0x20f417285b5046e 0xdfc41980d10872 0x10cc11c825d0a2a 0x8dc2ca87e084cf) (w 0x14541bf82e50b6a 0xaec3d085cc846f 0x8e41ee883b0b26 0x164c2c3426f9022)) (q (w 0x105c41c85ab1076 0x20f4221826f128a 0x10cc133882d046e 0x130c093876300e2) (w 0x145409c8831038a 0x20cc11c881104ba 0x20cc06884c30962 0x21b452d81ca80e3))))) (q (q (q (q (w 0x62c1dc801b025a 0xf8c07485f90a0e 0x12c436e89831062 0x3241a5845d08e6) (w 0x20ac3f188350986 0x8e41fb883301a2 0x173441d401b8f8a 0x1141aa85030bd2)) (q (w 0x260c34d818b0086 0x49e06885f908e6 0x18c41428a450135 0x47c08d81270c7a) (w 0x12c42fc858d0a0e 0x20ac3f188350696 0xaac41984c301a2 0x13a43c187c500e2))) (q (q (w 0xa2200dc8310036 0x12c4219815d085a 0x20c43e285f900f6 0x344261801b1066) (w 0x291415186308137 0x57404d876307ba 0x163409385070026 0xd2c25888310bf2)) (q (w 0x20d426187c50036 0x20cc068882b0fc6 0x7ac4a484508037 0x26e27782b7136a) (w 0x20b40f686010ec5 0x2c40a988c703a2 0x1e0c41988370986 0x1c400d809b09d2)))) (q (q (q (w 0x1c32058c25d0472 0xf6c41681d3096a 0x1d8c25886010866 0x20cc06884c303da) (w 0x26c27487830556 0x2c4228823900e2 0x18a204dc25d0036 0x2c404d83970a82)) (q (w 0x26e038801b04ba 0xf6c0a1845103a5 0x7ac25883971292 0x344261809b09e2) (w 0xe141bf883304ba 0x1c400d82ab0472 0x1e2c28582428037 0xd2a038c7790f1a))) (q (q (w 0x1cb422e409b81f6 0x49e2b587b88163 0x14c13f805b0015 0x226432c857080a7) (w 0xbf434b872d0766 0x84227845d113a 0x155c3f682d70032 0x7411188370ab2)) (q (w 0x82a02dc21f044a 0xe742b7885b071a 0x4e62ac85571132 0x244c1c68a791151) (w 0x70a0a1c389093e 0xd2c1838079088e 0x156c2ae86250a0a 0x157c21086ef106e))))))) (q (q (q (q (q (q (w 0x4e42a281430986 0x6444e84810d92 0x89400e845d0e06 0x156416b88a1043e) (w 0x1eca02dc05b0042 0xd5c1b385690302 0xb5c00c802100b6 0x222c00e88370ab2)) (q (w 0x1e607c847a80b7 0x69a09cc05f0861 0x11d202ac05500be 0x7dc4e04143930a) (w 0x12dc03c415d82f6 0x9401686668387 0x11dc1c2801d02b6 0xe141fa41c581f2))) (q (q (w 0xe435c41d388ee 0x7ae1e282c68073 0x117c010899b1201 0x1f143ea845d0e5a) (w 0xcfc26f41f7803a 0x82e02d854905e2 0xf14105898d1625 0x97c0ab88210ca2)) (q (w 0x1d0c2b7844d0056 0x7407c81f70a92 0x7de0e284b70966 0x263405783c51625) (w 0x1b6a105c5491042 0x82c12880af078a 0x2084128420b889a 0x87c16d8b12843f)))) (q (q (q (w 0x26bc04f843100c2 0x1134015880f0416 0x127c1c28549003a 0x1860e284b3096e) (w 0x275a04fc0af03d5 0x13c218415d82ba 0x70202ac1a700aa 0x34402a8b47022e)) (q (w 0x4e202ac15d03aa 0x11d4334805500ae 0xc0ab809f008e 0x124c07c81f70232) (w 0x12cc25b849f091e 0x15600e81c500c2 0x151422e82fd14e5 0x10c204fc7270daa))) (q (q (w 0x27c3f24025804a 0x117c02a83f5004a 0x12dc24f838501f2 0x71403087430966) (w 0x96010801d0a92 0x9407c815508f5 0x3e410781d280ab 0x604281406180aa)) (q (w 0x127a04fc8790f5e 0x45e03084b3096e 0x239209cc4fd0b41 0x27c25889f90a16) (w 0x10bc21980cf0272 0x203a04fc4750dd2 0x7d40f7809f135e 0xfd4056805f039e))))) (q (q (q (q (w 0xf7422f8117070a 0x17e03084b7004a 0x9402f814508f5 0x12bc064405f81f2) (w 0x117c08c838d096e 0x201c28b853080c3 0x2b40e3894d0866 0x10c421580a70392)) (q (w 0x54c1c28493091e 0x17c0e1847b08f2 0x17e01280f90832 0x10c41ee85030fe1) (w 0x3e422f81770392 0x2734393409f804a 0x18404f81cf00f6 0x113c36f86e912c6))) (q (q (w 0x34411981d508ea 0x135c023805500be 0x50a030c02501f2 0x117c08c824b071a) (w 0x18436a88210192 0x3e4108802509ae 0xb40b6406180aa 0xb601280610166)) (q (w 0x15410784b70571 0x94016805f03aa 0xb40a28078805b 0xcec0054025804a) (w 0x18ca016c05b0fbe 0xd040294055815a 0x7454986db00ba 0x2bc01281f90006)))) (q (q (q (w 0x138c47f405380b6 0x2bc029805b096a 0x17e119835280a7 0x20e443f818b0715) (w 0x16343e240618faa 0x18402f80d11062 0x8400e845d1276 0x14c02381191526)) (q (w 0xc0ad802502ae 0xc0ab816f003a 0x16c3754053803a 0x7e4083834880bf) (w 0x16c00e800302ae 0x74001815702d2 0x1f14068833480c3 0x27e08c816a80f3))) (q (q (w 0x1e600e811900f2 0x16c16182d50691 0x11c3878078815b 0x15c02e8053015a) (w 0x74001815700c2 0xc0ab8341005a 0xa744a84003803a 0xb8c019402d80b6)) (q (w 0x14e02d88d68067 0x32030c05b0975 0x16c005400d80b6 0x1e02d80068017) (w 0x163a03cc05b15c5 0x16c32440ad80b6 0x2ce02d8a70815f 0x245a07cc05b12a1)))))) (q (q (q (q (q (w 0x16c505410780b6 0x4e602d8a22822f 0x137a0aac05b0809 0x16c315415780b6) (w 0x57602d852882b7 0x119a0b4c05b0559 0x16c1b7416d80b6 0x16e02d834882df)) (q (w 0x3240e781f30109 0x99417e874302ee 0x22c42b80210a92 0x8a412d82b300f6) (w 0x9dc22782ff12c6 0xb7417680470ed6 0x74419888f0592 0x18c41ac8b6a810b))) (q (q (w 0xbf40bf817d0a72 0x5f6115823104ca 0x222442387f30042 0x5fe023801d1066) (w 0x69e1ab81770a35 0x5fc0e0c2f50041 0x20cc22e893b111e 0x28d43d7417f803a)) (q (w 0x271c07c417f82fe 0x40c41941c39436 0x1a8c50341c5803a 0xa0c0378acf00b2) (w 0x1be11481c080b3 0x117449d80590582 0x5fc00e8833038a 0x1ec3064085810a)))) (q (q (q (w 0x7d44b882c302ff 0x1bc41941c5911e 0x5fc16241c7803a 0x24ec0fa81c702ff) (w 0x3220e3c89108ba 0xc9408c812902da 0x71c05b82c50452 0x117449d81f30f1a)) (q (w 0x121a0e3c01d1066 0x93c1928a49015a 0x2b605b82c50452 0xc9400281950d45) (w 0x5fc11482bd049e 0x71413f81c7015a 0x7d40f9878d03de 0x74419845d1276))) (q (q (w 0x86c44780851122 0x5fe5a7835e815b 0x25c4161885700f6 0x1b2c49d80ad00b2) (w 0x20cc0fa847508ba 0x223c0428891003a 0x1ec052817e80b3 0x215c44784750d96)) (q (w 0xb0c0638282815b 0x24ec03789de818f 0x1be00e883308ba 0x1bc44880b70159) (w 0x2b4448406f810a 0x73c0378933010a 0x19644ef406f80de 0xdc422e86a31276))))) (q (q (q (q (w 0x74419802105fa 0x1fc06240ad816e 0x95c10a80630c76 0xabc17a811d0b5e) (w 0xc2c01080311676 0x184c32a893b0e46 0x11d422e84210226 0x1d9416482d905aa)) (q (w 0x215c04280591122 0x1ebc3c6876b015a 0x7540f781f303ea 0x222442387f300de) (w 0xc600e8833111e 0x7441982fd0041 0x74018833b052e 0x1644b5861280b3))) (q (q (w 0x163443c4059938e 0x20cc064813500c7 0x1640ea87cf003a 0x754031406f8062) (w 0xd6c2f286a880c7 0xbf41068569133a 0x8444688890fe6 0x2bc0ee863b0e66)) (q (w 0x5e42cb807b00fa 0x7e40fe87af0ed6 0x4c409581210f1a 0x1cb432380630232) (w 0x117422786690e06 0x20cc42387f308ea 0x1643e781d5003a 0x1daa037c06f0062)))) (q (q (q (w 0x4843c681fd127a 0x20cc23a80630cd2 0x1f3c0378857003a 0x12b2018c0590062) (w 0x14041ef841b026e 0x1b7c29984370b52 0x172a02cc4750dd2 0x18e3bd87cb0276)) (q (w 0xa74037c33b01bd 0x2a4c01287e680ff 0xd0419d802c804b 0xde41bd8900805b) (w 0x20aa056c0210162 0x6f2056c0ad003a 0x2cd2047c08f0312 0x1242058c0ad0236))) (q (q (w 0x3163c687cf0242 0x26e28281710135 0x12aa024c1ed0091 0x141c53b40df81da) (w 0x1262089c0ad0a12 0x4ee1a584b10a16 0xdf20bfc9091121 0x2b120c4c30d0622)) (q (w 0x13240208185002e 0x3a419a84910286 0x1ff20a1c0ad08d2 0x7161018209161e) (w 0x1f720e3c4cb087d 0x133410c41c98c16 0x23c0ee815083a7 0x12c41a58669086e))))))))) (q (q (q (q (q (q (q (q (w 0x43a0f5c0ad08ea 0x2b429681510776 0x18d421b8acc83ef 0x1b2c0988423084e) (w 0x80e0568475066a 0x6ea104c0ad1241 0xbc2105c32312b6 0x189210fc02509d2)) (q (w 0x2d448c42238b56 0x22441e58600816b 0xcec59242258f2e 0x4f405142378682) (w 0x28c0c8817e8147 0x79c18d877282ff 0xdda11cc8910f72 0xd2c0258277088a))) (q (q (w 0x16642d485310a96 0x1ec05b804709a2 0x227c18d87ab0ee6 0x5dc44188ad0832) (w 0x8e4448817f0f72 0x28c4f1813d0322 0x12e00e883d10e6 0x220c02581a10041)) (q (w 0x12e0bf80a302ee 0x11d437485231165 0x5fc05181771106 0x8fa025c04b10c2) (w 0x49a051c9091746 0x21cc23488910796 0x1e5c3b981e31106 0x2b92093c7b90096)))) (q (q (q (w 0x5fe523882108be 0x11c0bf88f105e9 0x113c34b82fd000a 0x5fe41e84731396) (w 0x5b40bb832f0db5 0x20f40bf897d016e 0x16010801d000a 0x1418d81270041)) (q (w 0x6440f781cc800b 0x19c41674005800a 0x22cc31c810507d6 0x8c411582b30596) (w 0xc9417982d10466 0x227c4028b3b0646 0x113c34b8963107a 0x73c023807b015a))) (q (q (w 0x1d540f7877313a6 0x46407a814b1106 0xf2c05140f5800a 0x12c07a81279122) (w 0x140a684210dde 0x112414a85b2800b 0x1acc0c786f10e3a 0xe3c10488b316ee)) (q (w 0x3ac4e282f908c2 0x227c40288910796 0x108437788610f2e 0x120438984750dbe) (w 0x2ab402380ad10e6 0x220c0c8800501c2 0x1dca075c04b0a82 0x12c2a080eb044a))))) (q (q (q (q (w 0x3ae0f7800510c2 0x3ae075801d1079 0x49c05189030a31 0x3d63dc88831122) (w 0x49e44883cb0275 0x11d437786e901e9 0x2e8c093814d0842 0x1407587b91122)) (q (w 0xf0408940058096 0x94c134823f061e 0x199433088d50dde 0x12e0dd83830416) (w 0x2075c0ad0c6d 0x2b431d4001815a 0x49e056863c81eb 0x1ada09dc0ad10d9))) (q (q (w 0x2b4318414b815a 0x5fe056863482db 0x18420c8c0ad12cd 0x2b44d141a1815a) (w 0x82605688e28377 0x4120eec0ad03b9 0x2b42d84105815a 0x8ae0568b52844b)) (q (w 0x1312071c0ad01c5 0x2b41984239815a 0x92e05685fc8487 0x17fa128c0ad0509) (w 0x2b4077425d815a 0x546056815081df 0x6ca12fc0ad0665 0x2b40be41b3815a)))) (q (q (q (w 0x5f600e87f8815b 0x12a2001c0090005 0x76c12141d783ae 0x36e00480da8487) (w 0x282133cb0b0049 0x9943b8426f8602 0x19a40de88f91452 0x4ea13fc04708ea)) (q (w 0x248c4cb413b82da 0x25dc11c42838852 0x4be09784a50322 0xdc423a85e701a5) (w 0x3b2069c129087a 0x10400b83b907fe 0x24a439d81d30696 0x19a421086ef03be))) (q (q (w 0x11d436f81290956 0xa161f48ad881db 0xf0c008850901c5 0x59c0b2823f0432) (w 0x10434a865d126e 0x77c1d683230416 0x7a43c940118242 0x40400740e38ede)) (q (w 0x5960b686388203 0x74426b802b0919 0xb2015c0b713a6 0xd04086402d85ba) (w 0xfc40ea866d0676 0xe5440e8474821b 0xa5617e883c8417 0x98613083191385)))))) (q (q (q (q (q (w 0x11423284d90275 0x146411f82bf07f2 0x1ba449b81bd1502 0xc82022c50b0cd2) (w 0xd5413682c10452 0x4ee17e86950d42 0x1f8c41a812704a1 0x14ac0ac811f0236)) (q (w 0x46e23a8669011e 0x10d421183fb0a61 0x5b208fc4750d96 0xcd42488095030a) (w 0x11d4334808f0162 0x2c611282ae812b 0x1fa0acc4e700f1 0xb6c16a881f035a))) (q (q (w 0x5b60ea834106e6 0x6163cd81df0fb9 0x18942d58b510f99 0x120421e87130be6) (w 0x3ec466804703be 0x5c40108b8506ce 0x77c3e481df030a 0x1dc5d585bc835b)) (q (w 0x26e40d78625082a 0x16e44d883170632 0x740ea80fb06ce 0x3ee01081ad00ef) (w 0x170c145827502c9 0x2940bb80470ad2 0x47412b81d1039a 0x2cec17a8119024a)))) (q (q (q (w 0x10f42b686970bee 0x1e7c3d887bd089e 0x8407d870713d6 0x3440f281d5035a) (w 0x1a5c06b40fb803a 0x11c504844f0f6a 0x53437c8ab1092a 0x29c2c0831b0232)) (q (w 0x7940ea81d70e0e 0x29e07d801d01a2 0x277204fc09f0635 0x15404f800f1312) (w 0x3440f481d50a82 0x26c1d3400f803a 0x291c4f1802101e6 0x42c3ec84291512))) (q (q (w 0x5c41f8856d0af2 0x29c007818503be 0x42c3ec405581f6 0x27e2b684290af2) (w 0x15452c80af0faa 0x6140ef817107e2 0x15607d80a7001e 0x2a2419282290ae9)) (q (w 0x15b404f86970af2 0xfc402a8119089e 0x3c0c281df02e2 0x7406880fb014e) (w 0xfc43ef8a7e801f 0x32c08a4055970a 0xcf40e783671536 0x284393409f8a82))))) (q (q (q (q (w 0x236417e8047014f 0x27c0bb83670042 0x7406885410e9a 0x27e00781d50b02) (w 0xd0c19e83090491 0x27c0f281d5001e 0x74458c8988813f 0xd9c06d40cb83aa)) (q (w 0xcf425c810100ae 0x1c1c065854101f7 0x1540ea800f013e 0x342007c1df001e) (w 0x33202ac01d0366 0x1e5204fc3f1001e 0xdb438340cd84ca 0x150407d80768203))) (q (q (w 0x4040ea82590196 0x3e010809f001e 0x36a03bc541042d 0x73c1d7804f034a) (w 0xeda027c367039a 0x15040c989430972 0x13c00781d500ee 0x82027c00f03aa)) (q (w 0xb6c00781730732 0x1dac0ea821d007a 0x3c3c687af03c6 0x2e544648802813f) (w 0x73c0288581013e 0x78c3b581d5013a 0x3c3c6804f0f5e 0xb9c1708a9e813f)))) (q (q (q (w 0x32c06a803c8197 0x2740e78051013e 0x1ebc0f1876b0b02 0x754007878d009e) (w 0x11c19c8020807b 0xf41d781d1014a 0x1ebc0f1876b02e6 0x7406881d5009e)) (q (w 0x5aa01ec00f0f1a 0x1e3401e87cf0242 0x3e00e80d1001e 0x2dd4007403d8682) (w 0x154010404f86ce 0x1c00686b50402 0xcec37e89c30016 0x11c170803d001e))) (q (q (w 0x184a01ec04f05b6 0xc2412489c303b6 0x3c0ea803d0682 0xa0c08c8324807b) (w 0xcec01e404f8466 0xcec007403d801e 0x4fc001803880ab 0x27601e81d9001e)) (q (w 0x18204fc937060d 0x34039816f0076 0x65c01c80fd0682 0x7540d481af00a2) (w 0x15401e81d9001e 0xee01e81d906ce 0xde2738147006d 0x1e427383cf097d))))))) (q (q (q (q (q (q (w 0xec01e81d9001e 0x5640ba4051813a 0x3c0ea809d00a2 0x14601d803d03b2) (w 0xec028803700f1 0xf40ec800f03aa 0x1c0058038806f 0x42402a81b90682)) (q (w 0xf40ec800f006e 0xe61a2800e800f 0x21c01dc0b5111d 0x1dac0188047117e) (w 0x1c448803d0f9e 0xd4301862480a3 0x7541b9834103fe 0x1c01b811100aa))) (q (q (w 0xd9c028816d0072 0x1e007803d03b2 0x1b5429f8aa50ad1 0x11c00e82111042) (w 0x361a0800c806f 0x15c03d85ad006d 0xde4ba8177125a 0x3401b815d0179)) (q (w 0xde4ba892d00ae 0xdcc19481ff0c49 0x86c1b28991068a 0x45a01bc145006e) (w 0xdc4dd815f0a2a 0x5144ba801d01a2 0x75400780070676 0x135439340378042)))) (q (q (q (w 0xb45be823712b2 0x25ac1a08b9100f6 0x65405b87e90676 0xdc4b58949001a) (w 0xcec4ba892d00ae 0xde0ea800f000e 0x3401082fd014d 0x53c2c08b95008e)) (q (w 0x74068833b006e 0x7544968057028a 0x3c003897502ee 0x362618024800f) (w 0x1f92007c2650041 0x1504024811902d6 0xde3a681ed0b02 0x134224829300cd))) (q (q (w 0x1934093827507ce 0x47c1288125023a 0x134c058403988ea 0x10e435e824b0516) (w 0xad448c82b30896 0x108439182c90dfa 0x24dc28e844f12c6 0xcec39089ef08ea)) (q (w 0x97401c8259068a 0x1f9405f8199000e 0x1d3410086b50092 0x11c0f685810a82) (w 0x1ec05287e90fe2 0x7340e8831b02ee 0x16042a0874d006e 0xde0f6807703da))))) (q (q (q (q (w 0xe2a01cc9230849 0x33413287d70242 0xb845ba403d808e 0xd9c1a0833b167e) (w 0x4a411e88808093 0xf6439c801d1076 0x1260248795000e 0x14144b5824d0c49)) (q (w 0x17cc4598447060e 0x132c12983630cda 0xd0419d88b7167e 0x1e5449b873d068a) (w 0x1dc40f484750842 0x1c39c81d50092 0x136184805a8093 0x79c3b881e50f2a))) (q (q (w 0x14602487b703aa 0x5dc23a8059013d 0x4f418d81cd10be 0x20040f880510e4e) (w 0x7441d87391136 0x1e54440850b000e 0x8ec0f3877103ca 0x14602487b703aa)) (q (w 0x1442658345116d 0x1243db81e50f2a 0x14c4024c0070e72 0x132028c8810a16) (w 0x4dc438404d83e6 0x11c518825d15c2 0x7440a7885f00f6 0x1c9c070813d0636)))) (q (q (q (w 0x146422f847f009a 0xefc23a86e912de 0x20ec44d880100a2 0x60426181f1003a) (w 0x1363db81f31102 0x1560f880f70eb1 0x1edc285834b009a 0x136024888100aa)) (q (w 0x20ec19d8103167d 0x111c4598341003a 0x1343b880490962 0x15c07e8726809b) (w 0x24b457089750052 0xd1445b84cb10e2 0xa602684c303e6 0x299409f80030e4d))) (q (q (w 0x58413e4003897a 0x77407a86390cf6 0x15a4106804306b6 0x5e4098812b0b86) (w 0x13617e851f0b2e 0x11c0b0804f0c45 0xa1c4c8896b1166 0x17842f88b3f0bee)) (q (w 0xc22f83410676 0xbf402687b703f2 0x20ec024889b1002 0x241401487d7003a) (w 0x22dc22786470d2e 0x1c0c23989cb068a 0x114440400388ba 0x4ec2b981310256)))))) (q (q (q (q (q (w 0xb7401687b702f2 0x20ec024889b1002 0x22dc01487d7003a 0x1b041f7404d868a) (w 0x61c101813101d6 0x25c29581eb0306 0x11c0ad885f0156 0x12444d8801009a)) (q (w 0xa43eb801d1076 0x138c26185490942 0x157c001805307ee 0x87c225885e809b) (w 0x1342a480491166 0x2cfa026c0030986 0x7f417683411436 0x10cc21d80330ee2))) (q (q (w 0x554024885f0962 0x139c02984c3068a 0x22ca019c04d0006 0x13445580330852) (w 0xc2618345116e 0x62c40b40038042 0x124440802105fa 0x7441d800310e2)) (q (w 0xc9a001c0290fae 0xcd434b807b0246 0x33c4594029889e 0xc142b640338896) (w 0x24a43eb404d8962 0x14e07683d6809f 0x22cc024804d16dd 0x1dc422388b305ba)))) (q (q (q (w 0x142c3db836711b2 0x2204024834b0962 0x1ec05b804e80ab 0xc3ca801d1076) (w 0x1f5c16a8a9a809f 0xcf404a8343167e 0x14c43db815106ce 0x217c21c825100a2)) (q (w 0x2204024889b1002 0x2db445988b709b6 0x154001879509ba 0x23ec1a1824e80af) (w 0xcf40834059803a 0x19a40278059058a 0x22dc02b802508ea 0x15426183d909ba))) (q (q (w 0x56a027c0030f2a 0x7401284e10a92 0x8cc0e04055809e 0x113c34b883b1156) (w 0x7402a804f008e 0x1dc42238b6e80ab 0x1f5c4e2838d145a 0x12c402986df0866)) (q (w 0x12444d880108ea 0x21c430287951076 0xc02a83d9003a 0x1241ec803280a7) (w 0xce029885f0006 0x36a02ac06b0ee1 0x15e0f7805f0326 0x14421d8ba500a9))))) (q (q (q (q (w 0x1f5c10d80570f6e 0x1e5400e88810236 0x124029885f0006 0x15656e804f008e) (w 0xb8c0fa801f171d 0x10ec4598b3f0ee2 0x14435e83430866 0x1f5c21086ef0a16)) (q (w 0x1e5400e88810236 0x124029885f0006 0x7e19e804f008e 0x10ec30081530071) (w 0x27643b887270116 0x15400f87b7006e 0x46c36587d7067a 0x217c440803308ea))) (q (q (w 0x1e5400e804900a6 0x7e02780470006 0xc00f81ef0b71 0x62c17e804a8067) (w 0xcc3eb81210022 0x20ec024889b1002 0x7c45b84dd003a 0x22043db80030f2a)) (q (w 0x20ec4a9834e8023 0x18b40894033803a 0x8fc4e48269078e 0x196c377873d02ce) (w 0x12444d88810066 0x22dc26e801d1076 0xc2c0018795003e 0x180442f40118022)))) (q (q (q (w 0x1dc40c987270882 0x276401b81ef039a 0x4a409088710fae 0x20ec3db80110232) (w 0x7c45b84dd003a 0xd2a008c0030f2a 0x137402488810a16 0x1e54008801f116e)) (q (w 0x5c27f40038006 0xffc06f4011802a 0x1b7c1dc80170082 0x177c24883350696) (w 0x21ec304887908ea 0x54200ac0e90fde 0x98c1dc82cd0d56 0x11d41a584b10dbe))) (q (q (w 0x7e0c58878802f 0x8e40968133024d 0xce00b81430a96 0xde42e844b1159) (w 0x11cc4e582950cc5 0x12622184b08073 0xf840c8857d0295 0x10e42b1846d08c6)) (q (w 0xe541da85d91522 0x11d436f86cb038a 0x12e2a2845d0e06 0x16ec019829b0bf1) (w 0x81c23a86e91066 0xce23484731396 0x4d439d8143003d 0x272c2a782070066)))))))) (q (q (q (q (q (w 0x11a423a84730cd2 0xc2407c40338192 0x13e1a082db1436 0x175a028c29901f1) (w 0x22ec45888b70872 0x1dda029c865110e 0x19a43ee8865037e 0x109202ac4750c16)) (q (w 0x12943ee88650112 0x154258860b0d96 0x14f4453405588ea 0x1e94121883080af) (w 0x140202cc8350fc6 0x20ca02dc531083a 0x130c0a0405980b2 0x36006845a80bf))) (q (q (w 0x18618182090d15 0x17a033c3dd1531 0x11d425889050d96 0x208a02fc43b089e) (w 0xc9a035c5510aa6 0xa442d24073869a 0x142c02d407784e6 0x2d0a02dc4750dd2)) (q (w 0x1e659f8b7d021e 0x1da446c83431751 0x2fc02388d302f6 0x11d433482790e16) (w 0x2260188046810f 0x1a94083830b06b9 0xc40ee82c300b6 0x11c102826d0516)))) (q (q (q (w 0x1ac42e1856900f6 0x19a40c585f9011e 0x33c00c805b88ea 0x23c1a28786811f) (w 0x21e01080870242 0x84c4fa82650345 0x216442b824306ba 0x1a9433b805b10ca)) (q (w 0x10c0ee817f01ea 0x170c2b482050516 0x24ec2af818b0bf2 0x4ac17e845d0e5a) (w 0x7f402740438262 0x134c2fa8252809f 0x2ac08f81a10296 0x1da40278047012e))) (q (q (w 0x2154123851d00be 0x221c3f7887b10f2 0x4d4098845b0086 0x1cf4377801d0c5a) (w 0x10e04380210842 0xd9c14488d9008d 0x20c402c85f90156 0x10c00e85bb105a)) (q (w 0x1e7c016877c8087 0x5f446c404f900a 0x150c016821e80b7 0xbf42fc85f1048e) (w 0x1ec523845f003a 0x11743968119015e 0x1ec23a8669133e 0x4d422d8119015e))))) (q (q (q (q (w 0xe9c05c405f8086 0x7c1a5850500be 0x3cc33481bd133e 0xeac23a800913c6) (w 0x291c26181b104ce 0x116c057807b004a 0x260218119026a 0x130c21781b7003d)) (q (w 0x5202fc0250752 0x116c248801f0996 0x124403d8b8900be 0x260048043066a) (w 0x13a403d8915048d 0x4d422d8025015e 0x10c00e8b3b0232 0x117449d84750cd2))) (q (q (w 0xcc41840098012 0x9420c855f003a 0x2400e80430036 0x49c50040098042) (w 0x27cc13b89e90b9a 0xc447401588e6 0xce0168b468007 0x344021c1350c59)) (q (w 0x17e0038739003a 0x10c39c40098012 0x82043c0d1000e 0x89c03b40098012) (w 0x27f40b1880e811f 0x3d4353409588a6 0x23407382f706ba 0x26fc28d828d0126)))) (q (q (q (w 0x8842c381990b1a 0x1f8c02c88310b76 0x191c13b81b11072 0x2400e805f089e) (w 0x25e4db819e80bf 0x17c17e8265137e 0x113c49d89630c8e 0x9dc004801d08ba)) (q (w 0x17e02380210006 0x7e419d810706e5 0x20c03e825f0f06 0x4c1b388d90ec6) (w 0x16342a586ef00f6 0x6c421080590442 0x1f8c41a805f0062 0x742dd8831107a))) (w 0xfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,106),(2,131952066846832),(3,1761313),(4,1892383),(5,98967590600843),(6,127007485272150),(7,58827563458586),(8,517972787932028935),(10,282282671486210477256328953862),(11,2332729674414680884921992781348896),(12,1966170),(13,119309226369078),(14,183),(15,6442704923),(16,114),(18,127008090284239),(19,8486322025807343861928),(20,52895596157229839673450518),(21,932341340871843978),(22,132502896484505),(23,8486434619096563007647),(24,1433696),(25,1085463727731630107),(26,995382389604360225),(27,72544035606949261717733408),(28,8855473100954838917232),(29,52779779743758),(30,6420178589962650181658),(31,12987052816778924843040),(33,63227757518879),(34,39187862002565851698234414048136619002776208424966),(35,1425454),(36,508960090112991264),(37,38217637635727542732733532853708185679),(38,8892123343589384847392),(39,788191509790031896),(40,6973680004563905896616),(41,74962256289203561463291991),(42,614080524995078468723175718944),(43,206724829847640),(44,100066027552799),(45,788222304303849526),(47,1425439),(48,2312328408058450683973249662074895),(49,35560540677029360042707556189195206686),(50,1666395640714444850),(51,936862533691777099),(52,72845455409661261185933454),(53,1657386792058101839),(54,17044175241230),(55,94568604442654),(56,702645112471740440),(57,11437229047321477734422),(58,1941675),(59,1630361895557275693),(60,7600869300870536888390),(62,131945019473951),(63,788216806745776158),(64,15637799081),(66,16174538848),(67,100063275917343),(68,786478),(71,109420847483397314911281197),(74,1085481322938761361),(75,422000318004209421485831016242936434384923),(77,74961554988639900180160542),(80,58827227914266),(81,106394327265887860229415000),(85,355810211233259546),(86,284758551490908693119778439197),(89,132505379938511),(93,12323460986805389221902),(98,5829855727215828008986),(99,792729752423219338),(103,2040049),(104,12214255649),(105,4464630028179209642009),(107,1396172513025056790),(108,34156102444244244965359645),(113,8486186900221437157409),(119,19109863487005265641663488428377161762),(120,711622073679855645),(127,100949475365906288218857486),(129,16174653495),(130,30225174861921610354475014),(133,132506722099345),(134,8892042298590455668769),(151,454633859523945113938808465196839636058135),(156,98967590625448),(157,15791205656844778790938),(164,10604478491),(165,1837523629186318408),(171,810744151469572235),(180,9187564043223227007144),(182,6936763988521268289569),(184,9150296712870456139806),(191,1769933346462318598),(196,517963990765641781),(208,1841990941372801030),(211,103914251575343),(221,255045873156951779398740230154),(222,1288047087694594062),(225,96768768704672),(226,1612415116274950179),(227,12987052816778589241376),(228,74959230424131299029811230),(229,12765664862997775466522),(233,12986944724889504055321),(236,86871888756769),(238,14351814606019314769930),(251,960673812940915499691307376719),(261,463918595677175822),(263,963870386017198219),(266,14905419600110310195234),(268,1585320401054597152),(273,134155184078957),(275,194621209362531),(277,1824007879146037254),(279,13208413748962376736809),(287,1585320401323098144),(288,111230030553349177867632670),(289,3689785713935826280477),(290,109416272889029816995930142),(291,819738701105192983),(301,1035927976296177703),(304,1103479227028848670),(306,517972784711065626),(309,1049465169229701254),(311,517972784174022675),(312,247614002861602096447494873094),(319,55012544907984848780779546),(320,517972786523054127),(322,1630361895557521419),(324,7600878292668978028559),(326,172630640795674),(334,96218878550169),(339,91279803055139257592438811),(340,12987016787981905428497),(344,72539718622976900585488413),(351,1585320401323032608),(367,1085463728604979342),(375,1974377),(376,9150666051479267893455),(378,170432020275238),(380,12986944727089064566861),(383,26391433527334),(393,1657386792259289136),(398,544997684231807063),(406,9150296677684942733342),(410,17594266599438),(411,74962256181087482048905248),(419,131957301543053),(421,53332488683552),(424,132506990534801),(437,9187559539076260094150),(440,3691397142),(442,1040445877024710791),(446,522480784801194034),(448,47832447205401),(456,1360184401425981454),(461,8486470661086043586694),(464,827042477460455760500823244872),(488,8486470663288824971398),(490,8486430102296889712670),(512,2332724718724998253256490438705158),(517,94568604172318),(521,7600761199081552543776),(528,413),(530,1504246261309030414),(532,66528037625944),(549,508960090113040416),(551,432),(552,6715331001493094449206),(555,106391228158818840012849184),(556,7895909108658951888924),(557,1753174),(558,420),(565,465522895143708307142464802077541291606022),(568,12470404365078758055954),(569,416),(570,428),(581,3355787290),(584,17594266632214),(590,529893348768790964247219265566),(591,118761685942470),(600,53332220182560),(626,136903627759817),(633,886401642377635721902182555727),(639,517972787932479526),(653,58827899002906),(654,12987052816778052313120),(659,96768768434215),(663,96218408689806),(664,53332488618016),(668,58827899027503),(669,436899197002973213),(675,1414189110893363247),(676,227),(678,871584748658467005220858331168),(679,24832032869),(688,132506722107537),(691,170434436685879),(692,63225945579546),(694,8121024600),(703,1049465171377447046),(707,517973337956999210),(708,1035926881885814886),(712,132502963200105),(713,100059182391339),(716,463901001343385614),(717,9150666051479267508390),(718,968370137823649937),(733,100059182260251),(736,126454307012635),(737,63225609928730),(739,132506721820832),(742,58830449360938),(747,3948067152569081397327),(752,63779392602162),(768,436897547668365329),(771,1085481323206942862),(775,118209245339783),(787,103375480398456633684475911),(790,7717969942),(799,15089887040847405711394),(801,9187577558973267247304),(803,3547451),(812,170435510427703),(820,3514655),(821,96218878574749),(828,59485062437019639940397353020015870024),(835,968361341193633816),(843,3547447),(852,112443752355270242096021554),(853,3187015),(862,12987016787981905813536),(869,3514703),(874,1035908187906162790),(878,3449175),(884,3514715),(890,1080944184179867760),(891,711652309847171095),(895,968370137890807943),(897,3449191),(903,927828394320977935),(912,1116972981198831736),(916,1080959577744998449),(917,788222854261104782),(918,3449203),(924,14362001441),(925,10551929453568162258970),(927,36574175471427284128497689),(928,12322906976431257542726),(929,1040455773166624934),(935,136899802038305),(937,9150670557827942441133),(943,75264635318065312367788238),(946,131955220938833),(947,9150670557827942449320),(964,8855364983775710937118),(976,1035927977571672118),(1023,8855364983771751915550),(1030,702640713217318928),(1033,11543978038),(1037,11142315362309238030383),(1040,69823804979453883109982342),(1041,13577312604388730871887),(1057,136901411913752),(1065,13651626560120932646962),(1127,1117019161626460249),(1128,1117024659184681049),(1133,126450682552347),(1138,1116978479696125980),(1142,8855473062466563088465),(1143,8855148803293056737310),(1148,10551749296938616569873),(1149,118761685573767),(1156,1080949679992873053),(1159,86866720808990),(1165,91280319559469721832374286),(1177,932341340871843994),(1179,3514721),(1181,3449143),(1183,12987016787981636993041),(1201,3547439),(1202,100952906816085069752877070),(1205,11745468576),(1206,1117010367546597430),(1207,1558298803491651613),(1215,103365838373009),(1224,16174653600),(1229,711631969956159518),(1230,126451555524704),(1235,1035914786183626779),(1238,13208386729564038815782),(1249,810742502202261534),(1250,12618009843414642122777),(1251,1433769),(1254,1360145914492403726),(1261,13208332681418425950255),(1263,96218408771726),(1269,9150287705671201398812),(1270,96768432914478),(1273,3416427),(1275,10551893420373029634070),(1276,1116976276981891161),(1283,170435509936150),(1287,936862535503962271),(1293,12148146336),(1322,932333094467485841),(1327,96218006134929),(1332,96768768704678),(1343,136900741677086),(1350,1630362445917470767),(1354,87971601760395),(1355,10551893412126692425745),(1363,132503768924305),(1364,1121528264047395029),(1367,136353804386393),(1370,972895727415115923),(1384,1085466478122352670),(1386,128104850071694),(1396,8117382631936224346265),(1398,1630361895557636173),(1401,8855364996965891448886),(1437,170432020275222),(1441,927840490828922958),(1459,108203104088588605979025455),(1466,103365905424529),(1475,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x17c42f6848308e1 0x660c580188107 0xa7404ec3410b11 0x1e4c12187b50676) (w 0x27e44b87fd10fe 0x1aa41ae80450105 0xc4435287330da6 0x17b40ee80010aaa)) (q (w 0x1514145820504f6 0x1cb42b482fd0b86 0x11d4334873b08ba 0x8424881310256) (w 0x642488121013e 0xc4001800900fa 0x10c010400180be 0x4003873901a2))) (q (q (w 0x13640244001803a 0x8cc03985988033 0x1c39c8135036a 0x269c01687928087) (w 0x68436b80830a8a 0x4d40988121009e 0xbf400485bf0362 0xb60c1818b02f2)) (q (w 0xb40148527064d 0xb7422e893b0e5a 0xa6000800305fa 0x1ec161826d0915) (w 0xa409d8669037a 0xa600082dd05fa 0x9c2016c01d0b75 0x11f41fe83bd094a)))) (q (q (q (w 0x173427f89ad0962 0x8a421980b30b0e 0xb0c162806904da 0x2a5c03d80130512) (w 0x1c0c0168491037a 0x1d8c23a845d0cd2 0xa441c88350f42 0xb740018009003a)) (q (w 0xcc12340298002 0xa40104033803a 0x23ec30b87668053 0x1d42ed826b15aa) (w 0x116c03d82c3058a 0x12443348135037a 0x2416e801d08ea 0x1264e3805a808b))) (q (q (w 0x24ec03d8a0705bd 0x62c019845d066a 0x7402c4033808a 0x401480330092) (w 0xbf40c580968053 0x24ec13b801d04ca 0x24227896308ba 0x20b2019c0470042)) (q (w 0xb4055827f06a2 0x11c13b85870b56 0x7400480331072 0xb6019802c808b) (w 0x39c18680610379 0x28428d84910cd2 0x1f8c022802d08ea 0xc01480470066))))) (q (q (q (q (w 0x7c014c001003a 0x1dac1648b74803f 0x146c47c881b06ae 0x314023866912c6) (w 0xc0188475089e 0x223400e88330362 0x7e00f80090052 0x9a014c01d010e)) (q (w 0xdcc50d89c700a2 0x754004801d05ba 0x34402188da804f 0x2400e845d1276) (w 0x21741ee8606805b 0x23406b80150ede 0x27dc17d807b0126 0x24ec01680a100da))) (q (q (w 0x11c23a845d0cd2 0x240008003004e 0x3440038739026a 0xa400f81e1003a) (w 0x11c49d80d68003 0x1ce409a803108ba 0x223400e80d1000e 0x6004801f0002)) (q (w 0x2604c817f0c9d 0xb6c06340138026 0x394009401f8152 0x166406b80138082) (w 0x52452f804704ee 0x2fc22786970faa 0x43eb87bf0832 0x116a013c17714aa)))) (q (q (q (w 0xa62a481890e86 0x13e454685c50a61 0x8540148015044e 0x1bec344828f05a6) (w 0x8c418f822b0a8e 0x246c4e682550452 0x191c4b184190026 0x1f4423989f3089e)) (q (w 0x157c00087d70f7e 0x4e023818f031a 0x41417e86fb011d 0x95411883710456) (w 0x113c4b1891b139a 0x1efc3e8847313e6 0x56023818f0002 0x5400482310649))) (q (q (w 0x63c52f80470026 0x157c3e68149031a 0x113c34b87d7004e 0x1f3c3df8419017e) (w 0x26000817714aa 0x25fc4e3831502ad 0x4e02380a9003e 0x24009800f0005)) (q (w 0xd2c01f800c8013 0x5c2006c475126e 0x29fc4e184b10676 0xb7416a82d911de) (w 0x15a4023835706e6 0x159c0e6400f84ca 0x88a00ac26502ee 0x29fc13082410136)))))) (q (q (q (q (q (w 0xd9c1b982c905ba 0x11c335807f0f9e 0x3bc4ed401f8002 0x9142a28233004f) (w 0x27cc22e87030faa 0x9dc3df87d108e6 0x169c2f982228053 0x141427b84f90bc2)) (q (w 0x1f72016c47313e6 0x14c400688ef019e 0xd5c13b8029005a 0x113c32382fd0a8e) (w 0x3c0a4801f0002 0x1f343e784210e46 0x1662007c0030002 0x7e13b881b0186))) (q (q (w 0x26004800f0041 0x744007c1190c59 0x732019c0b7005b 0x54001403f956a) (w 0x113c34b8033008e 0xaa004c0210012 0xbe499802f00ba 0xb240e781a706e5)) (q (w 0x258c4e682ff00f6 0xd52019c277089e 0x191c17b828109f6 0x8ac1374041889e) (w 0x210a021c2150376 0x116c00b896d099a 0x20d420c801b004a 0x6e2af801d1066)))) (q (q (q (w 0x10c03b82a70519 0x191c4f983eb0082 0x1734116823512c6 0x161c019844f08e6) (w 0x20e43f188350f42 0x11c2c98021003a 0x1f144188003005e 0xce004801d0002)) (q (w 0x74019801b1061 0x1d92004c0210012 0x6e19b85310b3a 0x722019c0a50a5d) (w 0xcf40b440418ffe 0x10e1a1858b0b8e 0x1334022c3450ef5 0x17dc2d7863e8093))) (q (q (w 0x17b424288230296 0x15ec00c822f15da 0xbf44cd844b0d7a 0x1f243ea87d90fba) (w 0x11d449b87d10f7e 0x1cb438184210e46 0x13e23989f308ba 0x142428380190cf1)) (q (w 0x218443285450af6 0x1c0c42e885910aa 0x1cfc343405188ba 0x1661cd86d50e42) (w 0x130c02c814d007d 0x4027860f0896 0xfc00286f4807f 0xfe000804f0c1e))))) (q (q (q (q (w 0xfc02cc00f1529 0x54023801b00a2 0x13c22786970942 0xda00dc0010006) (w 0xbf426588530096 0x116c01c854f00a6 0x1cb4001801d0036 0x100200dc00908ba)) (q (w 0x116c07f84c90022 0x17c42f9845f0ebe 0x130c1428aed0bda 0xbf422586bd1336) (w 0x1efc3e487d50fb2 0x11d449b86cb0fa2 0x11cc4f9845d0e5a 0x117c00783d08023))) (q (q (w 0x151402385f10dfe 0x1a5c42e82fd002a 0x4422e872d089e 0xe3403c400f8002) (w 0x2aa419e896b093e 0x112c21c84c30686 0x1402c86f4806f 0x5402386ff006e)) (q (w 0x442278697001e 0x400480030036 0x1cb417e8852800b 0x4bc59d400f88ba) (w 0x112c21c806b0d7a 0x1a5c23a89370d96 0xe42108723089e 0x1422d800f038a)))) (q (q (q (w 0x2422e8703003a 0x9dc0138a8c800b 0x22344ce804704b6 0x7444487f30062) (w 0x27cc22e87030006 0x44027401b88e6 0x16002801a8023 0x7dc00dc6ab0741)) (q (w 0x11d436587cd121e 0x1af400c80278fa2 0x1f643ff87dd0896 0x157c23a89370f92) (w 0x2042cd40378942 0xbd402382290ae2 0x113c34b8549002a 0x140008037007f))) (q (q (w 0xa01bc0090006 0x422d8041007e 0xde0028009006e 0x1f3401383bb0e81) (w 0x1f643ff844b0d7a 0x1b2c00180010f92 0x1062af8475126e 0xc4c164896b14d1)) (q (w 0x277c0e7404b90c2 0x1d94025842500f6 0x15dc0198579071a 0xbd402382290ae2) (w 0x1b2c2a48003002a 0x1c8c227869708ea 0x12422540338842 0xcc3e487d90082))))))) (q (q (q (q (q (q (w 0x140048001006e 0xc400a8046800b 0x113c34b80050f9e 0x70a002c0030002) (w 0x106023803785ba 0x2a9c1b9870f0721 0xdc023854706ae 0x113c08189630c8e)) (q (w 0xb02024c00305fa 0xb7401b83730532 0x5417a80470452 0x124001844f0d2e) (w 0x272002c0050012 0x22c01d40378676 0xee02387290ed6 0x1f3a002c0050041))) (q (q (w 0x116a024c001010a 0x5dc22881cb02a6 0x1e9403d81cf03a2 0x20c406c83e512ca) (w 0x20b423a86cb0dd2 0x20f400180010f8a 0x12e00e883315e6 0x1e0c3b184dd0c01)) (q (w 0x1e941b38813154e 0x1ba441883e512de 0x33c4c8884108ea 0xc41688330096) (w 0x8400e8009000a 0x2622b80a2800b 0x12e22d84cd00e1 0x13e2618025119d)))) (q (q (q (w 0x1f544cd857b0cf1 0x143c261845b004a 0xaa449f81c7090a 0x7e43ae88ef0f3a) (w 0x24dc3e8841903fa 0x6422e870308ea 0x1f5200cc0010fb2 0xe04214845b05e2)) (q (w 0x1f7400c877b02e2 0x417e87d90a92 0xf421980668033 0x1e740a4853b12de) (w 0x11d437481fd03f6 0x17b201ec0010f9a 0x190c3ea85f31336 0x117439684e5004a))) (q (q (w 0x130c3ce81f900c6 0x1d74477893f0a76 0x1f6400e87cd007a 0x6423a893705fa) (w 0x6600280010f9e 0x9941ee8a0f008d 0x14ec0c0896f0866 0x11d437489f913d6)) (q (w 0x1ed4476853a807b 0x17cc2f6854510fe 0x1cb427280250c86 0xf417e804b08ba) (w 0x11d449b80090986 0x7bc0fa81f30006 0xbfa004c0050032 0x11c3948277015a))))) (q (q (q (q (w 0x22243f987af0062 0x640fa81ef0012 0x1e22004c0050006 0x4004800503f2) (w 0x133426d80268033 0x442af80190ef6 0x14c43e487d90896 0x400487cf0ffe)) (q (w 0xac446840118006 0x7bc0f989eb170e 0x7d43b284b10006 0x6600480050022) (w 0x7bc3d4853b10a9 0x1400881f50eca 0xe341b540258012 0x130c3d684590e82))) (q (q (w 0x17cc22f875e8097 0x1514032845b0be2 0x3643c5887f03a6 0x24dc36582fd0096) (w 0x130c22e872d08ea 0x136c00d404b8962 0x1de41f281f703a6 0x11d449b86cb0f5a)) (q (w 0x157c15884b10a62 0x7bc0f9806b0096 0x1d9421087230006 0x24002801103ea) (w 0x7bc48480250032 0x440fa87650a62 0x215a00cc009000a 0x7d400c80310076)))) (q (q (q (w 0x8400280090022 0xb7432c8a688013 0x1a5c01480470023 0x840008103089e) (w 0x1a200cc0090006 0x6e00e82dd016e 0x11c132801f0b81 0x86440684330036)) (q (w 0x24dc4b1803d047e 0x7cc0018475089e 0x1400c81ef03ea 0x660108009019e) (w 0x2d9c2c382c90b21 0x1f3200fc2771036 0x1d743ce843b0a76 0x1f2400281fd03f2))) (q (q (w 0x1582012c0010032 0x15b4219875d0af2 0x1dec0b8832d0c02 0x40c067840b004a) (w 0x6400087c90012 0x1a5c0818010804b 0x1ed2008c009089e 0x99429c801f033a)) (q (w 0x7bc0018011008e 0x1174381844f12c6 0xbf423a89370a9a 0x7cc0fa8009019e) (w 0x4600c8005004a 0x1d6c47286010f51 0x4401040198ef2 0x5c4177856c8023)))))) (q (q (q (q (q (w 0x40c20581f9019e 0x7e0048001000a 0x420580f10019 0x15401382be801b) (w 0x157c3ae843b065a 0x963e48475126e 0xbb40fe81710099 0x343e4851d004a)) (q (w 0xc0028475126e 0x40c20580cf0022 0x400f879d0012 0x7e0278aae801b) (w 0x116c0ce80170f59 0x11c41082650a72 0x12c421983750036 0x106400f80570696))) (q (q (w 0x15242af8003003a 0x33c17e84210e7a 0x8400281f303de 0x460048011001a) (w 0x153428589f90825 0x11d449b80110032 0x7bc0fa81f3019e 0x124004800d000a)) (q (w 0x25ac01b40098012 0x4616d8046801b 0x11a00bc0a5008d 0x1cac02340198ea6) (w 0x7e4b580468037 0x11a012c97f008d 0xac023402782da 0xbe01780468057)))) (q (q (q (w 0x1ce2006c00d008d 0xc743ec4031800e 0x2401887d50f9e 0x76201bc0010fba) (w 0x1f3c0ea8013021a 0xa9400c403b8002 0x1f3c0ea8041004e 0x8c2bf40198002)) (q (w 0x114c04a810b01ba 0xb2403d80c10eba 0xec119881b139a 0x1f5c3ea800703aa) (w 0x24000844f12c6 0x2442354023806e 0x82c3138019086e 0xf9424e82f90bae))) (q (q (w 0x1f3401187c907aa 0x743ee84cb006e 0x1f3c3e887bf000e 0x108437787d70faa) (w 0x11d4365845d0dba 0x6600080090062 0x4e0ea80130e9d 0x1f5c00980290041)) (q (w 0x4e00080190012 0x4c1ea89c50089 0xc422e86dd0f9e 0x4e00c80010012) (w 0x2d0a006c00d01c5 0x2a00cc343067a 0x7454a820f0676 0x27b2005c00703aa))))) (q (q (q (q (w 0x6c09c8011002e 0x7c012801706c2 0x360ea800c8023 0x7401c84f3001d) (w 0x34010845d0e06 0xc400380530022 0x7401780890006 0x240ea801f0082)) (q (w 0x1ec016400d8026 0x6401c84390176 0x7c020800d0042 0x11d43658089000e) (w 0x240ea8013005e 0x1a5c00a4007803a 0x1c006c021089e 0x240ea80130006))) (q (q (w 0x1bdc00f806e800f 0x75401082fd06e2 0x3e00480010062 0x8400f8041007d) (w 0x1c007800303aa 0xac01940118012 0x3c010801f0016 0x1c00880430686)) (q (w 0xd1a003c00903aa 0x18941b98ad1053e 0xd42f98ae90356 0x66c3ce87cd06fa) (w 0x14e40bb877b06ae 0x75417e826501a6 0x1f3c3ee84cb0006 0x400380210062)))) (q (q (w 0xd1437b400b8012 0x8401882fd06e2 0xa005c00b0012 0x754003800b001a) (w 0x33c42040038012 0xd2c22384dd107a 0x142c00e80d10a76 0x7bc3d288331062)) (q (w 0x7cc3c181f50ec6 0x43e280d1000a 0x1d0006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h55 h59 h92 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2253604 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4007 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z830,(R u34 Z1922 34),(R u126 Z3010 126)⟩,⟨⟨Z305,(R (R Z4128 u109 109) u117 117),Z305,Z305⟩,(R (R Z1071 u93 93) u117 117),(R u34 Z2122 34),Z3539⟩,⟨Z455,(R u29 Z1254 29),(R Z2300 u61 61),Z3786⟩,⟨(R u29 Z628 29),(R u98 Z1736 98),Z2655,Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z910 82),(R Z1979 u55 55),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,(R u82 Z1115 82),Z2170,Z3595⟩,⟨Z518,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3823⟩,⟨Z705,Z1770,Z2719,Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,Z950,Z2026,Z3333⟩,⟨Z361,(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z543,(R u96 (R u92 Z1437 92) 96),Z2461,Z3861⟩,⟨(R Z750 u31 31),(R u34 Z1811 34),Z2871,Z3962⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u92 (R u82 Z1007 82) 92),Z2065,Z3460⟩,⟨Z406,(R u96 Z1222 96),Z2252,Z3724⟩,⟨Z574,(R u126 (R u96 Z1539 96) 126),Z2597,Z3900⟩,⟨Z786,Z1855,(R Z2911 u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4011 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R Z3092 u59 59)⟩,⟨⟨Z309,(R Z4133 u112 112),Z309,Z309⟩,(R u18 Z1077 18),(R u34 Z2134 34),Z3550⟩,⟨Z486,(R (R Z1286 u93 93) u121 121),Z2331,Z3792⟩,⟨Z633,(R u98 Z1742 98),Z2673,Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,Z917,Z1991,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z336,Z4150,Z336,Z336⟩,Z1126,(R Z2191 u59 59),Z3613⟩,⟨Z522,(R u92 Z1375 92),(R u63 Z2401 63),Z3832⟩,⟨Z720,Z1789,(R (R Z2726 u55 55) u61 61),Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4088,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,Z2034,Z3341⟩,⟨Z379,Z1182,Z2228,Z3684⟩,⟨Z548,(R u92 Z1444 92),Z2512,Z3875⟩,⟨Z761,(R u98 Z1826 98),(R Z2880 u55 55),Z3969⟩⟩,⟨⟨⟨Z275,(R Z4115 u112 112),Z275,Z275⟩,(R u92 (R u82 Z1011 82) 92),Z2076,Z3465⟩,⟨(R u1 Z421 1),(R u96 Z1226 96),Z2259,Z3739⟩,⟨(R u92 Z594 92),(R u126 Z1545 126),(R (R Z2620 u55 55) u59 59),(R Z3908 u109 109)⟩,⟨Z795,Z1868,Z2932,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),Z3111⟩,⟨⟨Z316,(R Z4137 u112 112),Z316,Z316⟩,(R u18 Z1089 18),(R u98 Z2151 98),Z3575⟩,⟨Z498,(R u18 Z1306 18),(R Z2354 u62 62),Z3803⟩,⟨Z645,Z1752,Z2682,Z3933⟩⟩,⟨⟨⟨Z146,(R Z4040 u109 109),Z146,Z146⟩,Z934,(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),Z2198,Z3635⟩,⟨Z529,(R u96 (R u92 Z1425 92) 96),Z2449,Z3841⟩,⟨Z724,(R Z1794 u97 97),(R Z2778 u62 62),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z969,Z2044,Z3385⟩,⟨Z395,Z1201,Z2233,Z3697⟩,⟨Z555,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),Z2897,Z3973⟩⟩,⟨⟨⟨Z288,(R Z4119 u117 117),Z288,Z288⟩,Z1027,Z2086,Z3495⟩,⟨(R u65 Z440 65),Z1235,(R Z2271 u112 112),Z3760⟩,⟨(R u92 Z605 92),(R u96 (R u92 Z1649 92) 96),(R (R Z2642 u119 119) u123 123),(R Z3913 u117 117)⟩,⟨Z808,Z1882,(R (R Z2938 u59 59) u61 61),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4024 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),Z1958,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z322,Z4142,Z322,Z322⟩,(R u82 Z1107 82),(R u98 Z2158 98),Z3589⟩,⟨Z512,(R u92 (R u82 Z1329 82) 92),(R u63 Z2385 63),Z3810⟩,⟨Z671,Z1765,Z2697,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z938,Z2019,Z3323⟩,⟨⟨Z347,(R Z4162 u121 121),Z347,Z347⟩,Z1156,(R (R Z2217 u111 111) u123 123),Z3642⟩,⟨Z533,(R u92 Z1430 92),Z2457,Z3849⟩,⟨Z735,(R u34 Z1800 34),Z2795,Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4106,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),(R Z2058 u112 112),Z3427⟩,⟨Z402,(R u96 Z1213 96),Z2240,Z3716⟩,⟨Z562,(R u29 Z1506 29),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨Z779,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4124 u109 109) u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1039,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3505⟩,⟨(R u65 Z447 65),Z1245,Z2285,Z3765⟩,⟨(R u29 Z621 29),(R u34 (R u1 Z1668 1) 34),Z2647,Z3918⟩,⟨(R u96 Z815 96),(R u34 Z1906 34),(R Z2990 u62 62),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R Z3015 u121 121)⟩,⟨⟨Z306,(R Z4129 u109 109),Z306,Z306⟩,(R (R Z1074 u93 93) u117 117),(R u34 Z2125 34),Z3540⟩,⟨Z459,Z1259,(R Z2302 u61 61),Z3787⟩,⟨(R u29 Z630 29),(R u98 Z1737 98),Z2656,Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4029 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z912 82),(R Z1982 u55 55),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z333,(R Z4147 u121 121),Z333,Z333⟩,(R u82 Z1119 82),Z2172,Z3596⟩,⟨Z519,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3826⟩,⟨Z706,Z1777,(R (R Z2721 u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,Z2028,Z3335⟩,⟨Z363,(R (R Z1179 u95 95) u119 119),Z2223,Z3670⟩,⟨Z544,(R u96 (R u92 Z1438 92) 96),Z2488,Z3864⟩,⟨Z751,(R u34 Z1812 34),Z2872,Z3963⟩⟩,⟨⟨⟨Z249,(R Z4111 u121 121),Z249,Z249⟩,(R u82 Z1008 82),Z2067,Z3462⟩,⟨(R u1 Z411 1),(R u96 Z1223 96),Z2253,Z3733⟩,⟨Z587,(R u96 Z1540 96),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨Z788,Z1860,Z2920,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z310,(R Z4134 u112 112),Z310,Z310⟩,(R u18 Z1081 18),(R u34 Z2135 34),Z3560⟩,⟨Z491,Z1288,Z2333,Z3794⟩,⟨(R u29 Z634 29),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63)⟩,⟨⟨Z340,(R Z4153 u117 117),Z340,Z340⟩,Z1129,(R Z2193 u59 59),Z3620⟩,⟨Z524,(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),Z3835⟩,⟨Z721,Z1790,Z2753,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4091,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,Z2040,Z3368⟩,⟨Z382,Z1185,Z2229,Z3686⟩,⟨Z550,(R u29 Z1453 29),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3880⟩,⟨(R Z771 u95 95),(R u98 Z1827 98),(R Z2881 u55 55),Z3970⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,(R u82 Z1012 82),Z2077,Z3467⟩,⟨(R u1 Z423 1),Z1227,Z2265,Z3745⟩,⟨(R u92 Z597 92),(R u126 Z1546 126),Z2624,(R Z3909 u112 112)⟩,⟨Z804,Z1872,(R (R Z2933 u59 59) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4020,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z891 18),(R u98 Z1949 98),(R u92 Z3112 92)⟩,⟨⟨Z317,(R (R Z4138 u112 112) u121 121),Z317,Z317⟩,(R u18 Z1093 18),(R u98 Z2152 98),Z3577⟩,⟨Z504,(R u92 (R u82 Z1316 82) 92),(R u126 Z2374 126),Z3806⟩,⟨Z646,Z1754,Z2690,Z3934⟩⟩,⟨⟨⟨Z159,(R Z4041 u112 112),Z159,Z159⟩,Z935,Z2011,Z3318⟩,⟨⟨Z344,(R Z4158 u117 117),Z344,Z344⟩,(R (R Z1153 u31 31) u55 55),Z2200,Z3637⟩,⟨Z530,(R u96 (R u92 Z1426 92) 96),Z2450,Z3842⟩,⟨Z725,(R Z1795 u97 97),(R Z2779 u62 62),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,Z2047,Z3395⟩,⟨Z399,(R Z1208 u32 32),Z2235,Z3703⟩,⟨Z556,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),Z2898,Z3974⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,(R u29 Z1032 29),Z2088,Z3496⟩,⟨(R u65 Z441 65),(R u29 Z1236 29),(R Z2275 u112 112),Z3762⟩,⟨(R u92 Z610 92),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2644 u123 123),Z3914⟩,⟨(R u96 Z809 96),(R (R Z1901 u97 97) u117 117),Z2965,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),Z1959,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z323,(R Z4143 u117 117),Z323,Z323⟩,(R u82 Z1109 82),(R u98 Z2161 98),Z3591⟩,⟨Z513,(R u82 Z1334 82),(R u63 Z2388 63),Z3813⟩,⟨Z674,Z1766,Z2699,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4045 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z940,Z2020,Z3325⟩,⟨⟨Z348,Z4163,Z348,Z348⟩,Z1161,(R Z2218 u111 111),Z3644⟩,⟨Z534,(R u96 (R u92 Z1432 92) 96),Z2458,Z3854⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),(R u126 Z2799 126),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4107,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R Z2059 u112 112),Z3432⟩,⟨Z403,(R u96 Z1216 96),Z2241,Z3718⟩,⟨Z564,(R u29 Z1508 29),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z781,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z300,(R Z4125 u109 109),Z300,Z300⟩,(R u29 Z1043 29),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3524⟩,⟨(R u65 Z449 65),(R u29 Z1247 29),Z2294,Z3773⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),Z2652,Z3919⟩,⟨(R u96 Z817 96),(R u34 Z1910 34),(R Z2991 u62 62),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3071⟩,⟨⟨Z307,(R (R Z4130 u109 109) u121 121),Z307,Z307⟩,(R (R Z1075 u93 93) u117 117),(R u34 Z2128 34),Z3542⟩,⟨Z460,Z1264,Z2329,Z3789⟩,⟨Z631,(R u98 Z1739 98),Z2665,Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z914 82),(R Z1983 u55 55),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z334,(R Z4148 u121 121),Z334,Z334⟩,(R u82 Z1120 82),Z2179,Z3598⟩,⟨Z520,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3829⟩,⟨Z718,Z1778,(R (R Z2722 u55 55) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4083 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z961,Z2029,Z3337⟩,⟨Z377,(R (R Z1180 u95 95) u119 119),Z2224,Z3680⟩,⟨Z545,(R u96 (R u92 Z1439 92) 96),Z2499,Z3866⟩,⟨Z752,(R u34 Z1813 34),Z2875,Z3964⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,(R u82 Z1009 82),Z2070,Z3463⟩,⟨(R u1 Z417 1),Z1224,Z2257,Z3735⟩,⟨(R Z588 u28 28),(R u126 (R u96 Z1541 96) 126),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z790,Z1866,Z2921,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z314,(R Z4135 u112 112),Z314,Z314⟩,(R u18 Z1083 18),(R u98 Z2145 98),Z3572⟩,⟨Z492,(R u18 Z1293 18),Z2342,Z3799⟩,⟨(R u29 Z637 29),Z1746,Z2679,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z924,(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63)⟩,⟨⟨Z341,Z4154,Z341,Z341⟩,Z1132,(R Z2195 u59 59),Z3632⟩,⟨Z525,(R u96 (R u92 Z1421 92) 96),Z2446,Z3837⟩,⟨Z722,Z1791,Z2756,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z218,Z4095,Z218,Z218⟩,Z966,Z2041,Z3380⟩,⟨Z388,Z1189,Z2230,Z3688⟩,⟨Z551,(R u29 Z1464 29),Z2541,Z3881⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R Z2883 u55 55),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z281,Z4117,Z281,Z281⟩,Z1023,Z2080,Z3488⟩,⟨(R u1 Z424 1),(R u96 Z1228 96),Z2269,Z3756⟩,⟨(R u92 Z599 92),(R u96 (R u92 Z1643 92) 96),Z2630,Z3911⟩,⟨Z805,Z1875,(R (R Z2934 u59 59) u61 61),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R u92 Z3113 92)⟩,⟨⟨Z318,(R Z4139 u112 112),Z318,Z318⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3578⟩,⟨(R Z509 u66 66),(R u92 (R u82 Z1325 82) 92),(R u126 Z2375 126),Z3808⟩,⟨(R (R Z669 u93 93) u109 109),Z1763,Z2691,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z936,Z2013,Z3319⟩,⟨⟨Z345,(R (R Z4159 u117 117) u121 121),Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),Z2205,Z3639⟩,⟨Z531,(R u96 (R u92 Z1427 92) 96),Z2451,Z3847⟩,⟨Z726,(R Z1796 u97 97),(R u126 Z2793 126),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4104 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z971 18),Z2053,Z3397⟩,⟨Z400,(R u96 Z1210 96),Z2236,Z3704⟩,⟨Z557,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨Z777,(R u98 Z1838 98),Z2901,Z3975⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4121 u121 121),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u29 Z1037 29),Z2094,Z3498⟩,⟨(R u65 Z443 65),Z1239,Z2281,Z3763⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3915 u121 121)⟩,⟨(R u96 Z811 96),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2968,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),Z1962,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z328,(R Z4144 u117 117),Z328,Z328⟩,(R u82 Z1113 82),(R u98 Z2163 98),Z3593⟩,⟨Z515,Z1341,(R u63 Z2390 63),Z3816⟩,⟨Z681,Z1768,Z2706,Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z941,Z2021,Z3327⟩,⟨⟨Z349,(R Z4165 u121 121),Z349,Z349⟩,Z1167,(R (R Z2219 u111 111) u123 123),Z3651⟩,⟨Z539,(R u96 (R u92 Z1433 92) 96),Z2459,Z3858⟩,⟨(R Z748 u31 31),(R u34 Z1802 34),(R Z2802 u117 117),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u92 (R u82 Z998 82) 92),(R Z2063 u112 112),Z3437⟩,⟨Z404,(R u96 Z1217 96),Z2242,Z3719⟩,⟨Z565,(R (R Z1526 u32 32) u62 62),(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨Z782,Z1852,(R (R Z2909 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨Z302,(R Z4126 u109 109),Z302,Z302⟩,Z1046,Z2117,Z3536⟩,⟨(R u65 Z450 65),(R u29 Z1248 29),(R Z2297 u61 61),Z3774⟩,⟨(R u29 Z624 29),(R u34 (R Z1729 u2 2) 34),Z2653,Z3920⟩,⟨(R u96 Z820 96),(R u34 Z1911 34),(R u126 Z3003 126),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3085⟩,⟨⟨Z308,(R Z4131 u109 109),Z308,Z308⟩,Z1076,(R u34 Z2131 34),Z3543⟩,⟨Z472,(R (R Z1283 u93 93) u121 121),Z2330,Z3791⟩,⟨(R u29 Z632 29),(R u98 Z1740 98),Z2671,Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),(R u63 Z3235 63)⟩,⟨⟨Z335,Z4149,Z335,Z335⟩,(R u82 Z1121 82),Z2185,Z3603⟩,⟨Z521,(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3830⟩,⟨Z719,Z1780,(R (R Z2724 u55 55) u61 61),Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4085 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z962,Z2031,Z3339⟩,⟨Z378,(R (R Z1181 u95 95) u119 119),Z2226,Z3682⟩,⟨Z547,(R u92 Z1440 92),Z2511,Z3868⟩,⟨Z755,(R u34 Z1815 34),Z2878,Z3967⟩⟩,⟨⟨⟨(R Z273 u2 2),(R Z4114 u109 109),(R Z273 u2 2),(R Z273 u2 2)⟩,(R u92 (R u82 Z1010 82) 92),Z2074,Z3464⟩,⟨(R u1 Z420 1),(R u96 Z1225 96),Z2258,Z3737⟩,⟨(R Z590 u28 28),(R u126 (R u96 Z1542 96) 126),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z792,Z1867,Z2922,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z315,(R (R Z4136 u112 112) u117 117),Z315,Z315⟩,(R u18 Z1087 18),(R u98 Z2148 98),Z3574⟩,⟨Z497,(R u18 Z1297 18),Z2344,Z3801⟩,⟨(R u29 Z638 29),Z1751,Z2680,Z3932⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨⟨Z342,(R Z4155 u121 121),Z342,Z342⟩,Z1141,(R Z2196 u59 59),Z3633⟩,⟨Z528,(R u92 Z1424 92),Z2448,Z3839⟩,⟨Z723,Z1792,Z2757,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4097 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,Z2043,Z3384⟩,⟨Z389,Z1192,Z2231,Z3690⟩,⟨Z554,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),(R Z2884 u55 55),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R u29 Z1025 29),Z2083,Z3489⟩,⟨(R u65 Z434 65),Z1231,(R Z2270 u112 112),Z3758⟩,⟨(R u92 Z601 92),(R u96 (R u92 Z1644 92) 96),(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u96 Z806 96),Z1877,(R (R Z2935 u59 59) u61 61),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4023,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z902 82),Z1955,(R u92 Z3117 92)⟩,⟨⟨Z320,Z4141,Z320,Z320⟩,(R u82 Z1103 82),(R u98 Z2157 98),Z3579⟩,⟨(R Z511 u66 66),(R u92 (R u82 Z1328 82) 92),(R (R Z2377 u109 109) u112 112),Z3809⟩,⟨(R (R Z670 u93 93) u109 109),Z1764,Z2696,Z3936⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,Z937,Z2016,Z3321⟩,⟨⟨Z346,(R Z4160 u117 117),Z346,Z346⟩,(R (R Z1155 u31 31) u55 55),Z2211,Z3641⟩,⟨Z532,(R u92 Z1429 92),Z2456,Z3848⟩,⟨Z729,Z1799,(R u126 Z2794 126),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4105 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z974 18),Z2056,Z3422⟩,⟨Z401,Z1212,Z2239,Z3706⟩,⟨Z559,Z1500,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨Z778,(R u98 Z1839 98),Z2904,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1038 29),(R (R Z2112 u97 97) u109 109),Z3500⟩,⟨(R u65 Z446 65),(R u29 Z1242 29),Z2283,Z3764⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨Z814,Z1905,Z2969,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z909 82),Z1965,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z330,Z4145,Z330,Z330⟩,(R u82 Z1114 82),Z2166,Z3594⟩,⟨Z517,Z1355,(R u63 Z2392 63),Z3817⟩,⟨Z691,Z1769,Z2707,Z3941⟩⟩,⟨⟨⟨Z194,(R Z4047 u121 121),Z194,Z194⟩,Z948,Z2025,Z3328⟩,⟨Z353,(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨Z542,(R u92 Z1436 92),Z2460,Z3860⟩,⟨(R Z749 u31 31),(R u34 Z1810 34),Z2859,Z3961⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4109 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),Z2064,Z3439⟩,⟨Z405,Z1218,Z2243,Z3722⟩,⟨Z572,(R u96 Z1538 96),Z2594,Z3899⟩,⟨Z784,Z1854,(R (R Z2910 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z304,(R Z4127 u109 109),Z304,Z304⟩,Z1052,(R u34 Z2119 34),Z3538⟩,⟨(R u65 Z452 65),Z1251,(R Z2299 u61 61),Z3784⟩,⟨(R u29 Z626 29),(R u98 Z1735 98),Z2654,Z3921⟩,⟨(R Z825 u112 112),(R u34 Z1916 34),(R u126 Z3004 126),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
