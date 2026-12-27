import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476105 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 14564270279) (lf 925799)) (node (node (lf 25840603750407) (lf 12482887738) (lf 25840603750407) (lf 25840603750407)) (lf 3288719375) (lf 133605361361107) (lf 1693419988130267224)) (node (node (lf 100615985488007) (lf 138553901154406) (lf 100615985488007) (lf 100615985488007)) (lf 9002857885867424759956) (lf 1008925627905638600) (lf 3244331)) (node (lf 122606218076311) (lf 139100906021045) (lf 1585320401323032608) (lf 3309933))) (node (node (node (lf 4765048839) (lf 15369224222) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 1679437) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072136) (lf 126456722931776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 7852433429) (lf 139104664527037)) (node (lf 32437673615379) (lf 66524279136309) (lf 122610245066955) (lf 3506491)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 1089997568963535010) (lf 3187075))) (node (node (node (lf 109962438189190) (lf 14631067738) (lf 109962438189190) (lf 109962438189190)) (lf 10994466657705893576714) (lf 15906480269) (lf 68727597867123)) (node (node (lf 3422740499) (lf 16912449614) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 1540278906820018198) (lf 3350935)) (node (lf 102815008776331) (lf 864792845495992488) (lf 68725987057741) (lf 3342663)) (node (lf 123705863954577) (lf 630857) (lf 127008828350631) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 11677859886) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 123709085556881) (lf 9298276040563618513076)) (node (node (lf 29139004497941) (lf 15033213024) (lf 29139004497941) (lf 29139004497941)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3391773)) (node (lf 121508719763613) (lf 103366643761306) (lf 139103322218653) (lf 3244381)) (node (lf 1466531) (lf 127008023060679) (lf 15906660555) (lf 14630469656)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 15638077641) (lf 843823)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 963870386419851410) (lf 136355683172466) (lf 963870386419851410) (lf 963870386419851410)) (lf 1396146674501730326) (lf 1117015867454554312) (lf 3162419)) (node (lf 999887088878043278) (lf 106115557138589) (lf 123710025212065) (lf 3391859))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 7046766601) (lf 6241787981) (lf 135806129692883)) (node (node (lf 114908697043081) (lf 639043) (lf 114908697043081) (lf 114908697043081)) (lf 97318524526737) (lf 14295916693) (lf 139104597409980)) (node (lf 85232590957988797898440714) (lf 66524279136297) (lf 999920078253867162) (lf 3408193)) (node (lf 53328528777241) (lf 106115557171377) (lf 958565) (lf 3416479))) (node (node (node (lf 5033287691) (lf 917539) (lf 5033287691) (lf 5033287691)) (lf 12550774955) (lf 5436465167) (lf 68727597867061)) (node (node (lf 10134659219) (lf 14362214486) (lf 10134659219) (lf 10134659219)) (lf 100617462112403) (lf 122610110881991) (lf 3547567)) (node (lf 120409073868939) (lf 1116998273120764072) (lf 123709890977997) (lf 3359055)) (node (lf 123708011454621) (lf 1876169) (lf 1108012517094375590) (lf 9664593936))) (node (node (node (lf 95117487743115) (lf 12214452278) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 123159329734800) (lf 16712130803)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 53332287348761) (lf 3408159)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 8265136760400524181660) (lf 3440993)) (node (lf 1384611) (lf 126457260597382) (lf 15839543498) (lf 917528)))) (node (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 8560262142083443769480) (lf 7584194609)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 1089988771796639890) (lf 1121531563521802424)) (node (lf 31337759285257) (lf 135802102669491) (lf 1558296054712647706) (lf 3359031)) (node (lf 18144022470681) (lf 139101174472861) (lf 1013431976714764496) (lf 3309941))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 14832738507) (lf 135805995344051)) (node (node (lf 7674638256168252850316) (lf 14630469710) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 16443482325) (lf 2015454)) (node (lf 120407194837147) (lf 66524816023577) (lf 1810525) (lf 3547567)) (node (lf 35736342700049) (lf 106115490054320) (lf 2007269) (lf 9663873040))) (node (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (lf 11745452171) (lf 12322785372643846045710) (lf 139104933028083)) (node (node (lf 10403111059) (lf 123159932829786) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 122609976631447) (lf 3522833)) (node (lf 8043618171440365453450) (lf 1414163272303001626) (lf 121510733455517) (lf 3424599)) (node (lf 1008911880453062800) (lf 125358554317000) (lf 108807456308923179341512744) (lf 10603446296))) (node (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 63227757764691) (lf 16577880295)) (node (node (lf 47832447000599) (lf 917605) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 66526963769369) (lf 3178789)) (node (lf 10551681742394114621454) (lf 68723570860061) (lf 15101321375) (lf 3539297)) (node (lf 1482921) (lf 5973286983) (lf 15168258218) (lf 86871887822876)))) (node (node (node (node (lf 1543626759) (lf 10603839518) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 12175202411205714526218) (lf 13577312604388730732592)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737416622097) (lf 7852433491) (lf 1711436585663037500)) (node (lf 1269787) (lf 1107986675685277846) (lf 122610379350219) (lf 3522871)) (node (lf 18144022437905) (lf 9298023808194401697964) (lf 1013430876934635680) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 639011) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 15906513101) (lf 1108019665060905138)) (node (node (lf 1543675923) (lf 15435874382) (lf 1543675923) (lf 1543675923)) (lf 864788446912512144) (lf 1761367) (lf 3227907)) (node (lf 120407060603019) (lf 136902151184567) (lf 53332555816989) (lf 3260741)) (node (lf 88521357631633) (lf 581699) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 11677581358) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 62128917192783) (lf 139104664576181)) (node (node (lf 14161240211) (lf 14630649946) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 9076770979996205891734) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 139103322218709) (lf 3391835)) (node (lf 417827) (lf 43435608825863) (lf 128108608430249) (lf 12482723864))) (node (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 63228026183699) (lf 16577781943)) (node (node (lf 47832446984199) (lf 16643981413) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 136904298930391) (lf 3326245)) (node (lf 1288046537603203086) (lf 106115557187757) (lf 1008928926708973726) (lf 3211625)) (node (lf 1876149) (lf 5436416009) (lf 16980484269) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 15638012103) (lf 925775)) (node (node (lf 43432789794823) (lf 117660227125306) (lf 43432789794823) (lf 43432789794823)) (lf 3154468879) (lf 120410819158163) (lf 1693419988130267192)) (node (node (lf 118208171532423) (lf 16241279088) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 1117015867454570708) (lf 3326251)) (node (lf 122606218076303) (lf 103916399599773) (lf 1585320401054597152) (lf 3285391))) (node (node (node (lf 9597689991) (lf 126454441230366) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 6241755211) (lf 1666395641519685682)) (node (node (lf 82209907429036952849055752) (lf 12885819456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446929) (lf 14564368595) (lf 139104664395965)) (node (lf 32437673615371) (lf 35737953558553) (lf 122610245066907) (lf 3522875)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 827491) (lf 3219847))) (node (node (node (lf 1006739467) (lf 15033172003) (lf 1006739467) (lf 1006739467)) (lf 102816082665643) (lf 5436465227) (lf 66528306159701)) (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 122610110882003) (lf 3449251)) (node (lf 120407194820747) (lf 1116998273120780468) (lf 68725987057693) (lf 3375433)) (node (lf 123708011454623) (lf 11953940565911115726914) (lf 1108013067185963206) (lf 119856431841296))) (node (node (node (lf 15944059559947) (lf 138550143057966) (lf 15944059559947) (lf 15944059559947)) (lf 7315365933) (lf 123709085524113) (lf 9150688575524852891828)) (node (node (lf 46731190542357) (lf 15369764960) (lf 46731190542357) (lf 46731190542357)) (lf 7852171315) (lf 48934106603545) (lf 3490077)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 139103053717661) (lf 3318163)) (node (lf 1859747) (lf 118210990497927) (lf 15906660523) (lf 15033171992)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 14027399305) (lf 647215)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 963870385950048390) (lf 138554706460786) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146124410372118) (lf 1794139) (lf 3277107)) (node (lf 999887088878010510) (lf 139101174472885) (lf 123710025179345) (lf 3424627))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 5436448781) (lf 135806129692851)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 14832836821) (lf 139104597278908)) (node (lf 87421711769747) (lf 66524279136281) (lf 999920078253801626) (lf 3440961)) (node (lf 35736342732817) (lf 106115557171361) (lf 1876195) (lf 3506557))) (node (node (node (lf 2885902347) (lf 1335408) (lf 2885902347) (lf 2885902347)) (lf 11611234443) (lf 5302214727) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 133055269191766) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 122610110881943) (lf 3383707)) (node (lf 8043492070650799079562) (lf 1531963) (lf 139103322218715) (lf 3342675)) (node (lf 123708011454609) (lf 1745101) (lf 1908841) (lf 136349106503696))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 123159329702032) (lf 16712130791)) (node (node (lf 17044108140563) (lf 136354475212896) (lf 17044108140563) (lf 17044108140563)) (lf 7852171285) (lf 48934106505241) (lf 3440927)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 9298154428528259072156) (lf 3473761)) (node (lf 1417379) (lf 126458200121478) (lf 15839543466) (lf 16241279000)))) (node (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 1663051) (lf 7584161873)) (node (node (lf 96217938911371) (lf 136351925076026) (lf 96217938911371) (lf 96217938911371)) (lf 96218677297294) (lf 1089990970819895442) (lf 1121531562716496056)) (node (lf 48932092911641) (lf 100617327796375) (lf 1558296054712582170) (lf 3408183)) (node (lf 18144022470673) (lf 139100905971869) (lf 1013431976714764448) (lf 3342709))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 15906480331) (lf 133605898215603)) (node (node (lf 7674638256168252850312) (lf 15033172046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 14832803989) (lf 3162371)) (node (lf 102814874558611) (lf 106115288719541) (lf 53332555817045) (lf 3178821)) (node (lf 53328528744465) (lf 106115490054304) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 12550758539) (lf 53331750412365) (lf 136905641320661)) (node (node (lf 12013723795) (lf 14630559834) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 122609976533143) (lf 3178773)) (node (lf 8043618172539877081226) (lf 1414163272302936090) (lf 139103053766861) (lf 3490135)) (node (lf 1335331) (lf 1630279) (lf 108807751456828358694338600) (lf 1335320))) (node (node (node (lf 918828892453707914) (lf 15369420854) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 63228026216531) (lf 16577880279)) (node (node (lf 47832446984211) (lf 1876080) (lf 47832446984211) (lf 47832446984211)) (lf 16443154611) (lf 123709622509781) (lf 3195173)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 14967070935) (lf 3309923)) (node (lf 1876137) (lf 7047028807) (lf 68726792233005) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 14698520779) (lf 1990771)) (node (node (lf 783713206245908618) (lf 119859653066816) (lf 783713206245908618) (lf 783713206245908618)) (lf 62126769446959) (lf 6241853525) (lf 1711436585662906428)) (node (lf 32437673631771) (lf 1107986675685179542) (lf 121510733439179) (lf 3359035)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 1859683) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 1335374) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 14027432077) (lf 1099011914909499570)) (node (node (lf 1812111379) (lf 917582) (lf 1812111379) (lf 1812111379)) (lf 864788446778294416) (lf 1540279456911474758) (lf 3285391)) (node (lf 120409073885339) (lf 136901614297257) (lf 68725718605901) (lf 3293509)) (node (lf 106113677910173) (lf 614467) (lf 128108608643239) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 123156980039726) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 53331750412305) (lf 134706483601589)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 9076798002144061472918) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 123709890928797) (lf 3440987)) (node (lf 811043) (lf 56630687948871) (lf 136904835670185) (lf 12885426200))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 102158438020455122562727954) (lf 16577650871)) (node (node (lf 100615985488019) (lf 16644874360) (lf 100615985488019) (lf 100615985488019)) (lf 12685058197) (lf 136903762043081) (lf 3211559)) (node (lf 88521357615247) (lf 106115557187741) (lf 1843297) (lf 3309929)) (node (lf 1026919682631073954) (lf 7047028745) (lf 15906480301) (lf 105563585773596))))) (node (node (node (node (node (lf 1204359) (lf 15369207836) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 13490512009) (lf 925743)) (node (node (lf 43433863667727) (lf 119859250413626) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 133604958691475) (lf 1693419988130136120)) (node (node (lf 118209782145159) (lf 16643981424) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3178801)) (node (lf 720663361889681550) (lf 139100906021037) (lf 123710025212121) (lf 3457393))) (node (node (node (lf 11208302727) (lf 10604118046) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 7315497035) (lf 1666395090623021106)) (node (node (lf 114908697059469) (lf 136352327729216) (lf 114908697059469) (lf 114908697059469)) (lf 91882494582086001678942224) (lf 14832804051) (lf 139104127525053)) (node (lf 50029859659787) (lf 66524816023607) (lf 122610245001371) (lf 3350935)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 860261) (lf 3375485))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 11745468587) (lf 5436465223) (lf 66528306159669)) (node (node (lf 3422773267) (lf 123159664394326) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3482023)) (node (lf 120409073901723) (lf 1116994424628740264) (lf 105181121531399715324264476) (lf 3162443)) (node (lf 106113677893777) (lf 1679561) (lf 1108013067185963174) (lf 123154966773776))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 123159329734856) (lf 9298262528114529304756)) (node (node (lf 10182981059645553156114) (lf 126458870415456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094107701) (lf 53332287348809) (lf 3522845)) (node (lf 8117288054694580748428) (lf 1548349) (lf 139103053652125) (lf 3375457)) (node (lf 434217) (lf 127008023044231) (lf 15906463915) (lf 1875992)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 15638143177) (lf 7584194665)) (node (node (lf 87420906365063) (lf 126456320278586) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 133605361344659) (lf 1121531563521933528)) (node (node (lf 963870386419851398) (lf 138555109113976) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107957927) (lf 51133398278171) (lf 3309875)) (node (lf 999886538786652302) (lf 106115557073053) (lf 123710025179297) (lf 3506547))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 7315496973) (lf 134706483716275)) (node (node (lf 7674566190327676371080) (lf 917571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 16443449557) (lf 139104060407996)) (node (lf 87421711769739) (lf 35737953542169) (lf 990912328639266970) (lf 3506497)) (node (lf 53328528777233) (lf 106115557105825) (lf 1908965) (lf 3539325))) (node (node (node (lf 5033385995) (lf 16241279011) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 5302214671) (lf 112434676543674628493180980)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 119311441649815) (lf 3244303)) (node (lf 8043618172539944263826) (lf 33539064487979) (lf 123709890977949) (lf 3359063)) (node (lf 864779649745649808) (lf 1876173) (lf 66528037642343) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 1728595) (lf 16712130775)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 66526426882073) (lf 3490079)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 15101321435) (lf 3490145)) (node (lf 1482915) (lf 1646665) (lf 15839346858) (lf 16643981336)))) (node (node (node (node (lf 2617319431) (lf 102265185058846) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 50033081294923) (lf 7584161841)) (node (node (lf 96217938911367) (lf 138550948364346) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 1089990970954113170) (lf 2072701)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 1558295504352788506) (lf 3424567)) (node (lf 35736342749213) (lf 139100905906333) (lf 1013431976714698912) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 13758980237) (lf 1108019665061036242)) (node (node (lf 7674638256168252833928) (lf 827470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 16443416725) (lf 3187075)) (node (lf 120407060603027) (lf 136901614297269) (lf 53332555817037) (lf 3195205)) (node (lf 53330676293657) (lf 106115489988768) (lf 7047274567) (lf 86871082516496))) (node (node (node (lf 13624254603) (lf 100067235512366) (lf 13624254603) (lf 13624254603)) (lf 6862972516324592599178) (lf 53331750412361) (lf 136905641320629)) (node (node (lf 14161207443) (lf 15369715802) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 9076798002144061571270) (lf 3277077)) (node (lf 1286173) (lf 1414162721943142426) (lf 121510733389981) (lf 3539287)) (node (lf 319523) (lf 47834058006599) (lf 136904835915977) (lf 11677319192))) (node (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 50033618214931) (lf 16577880247)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 12685090997) (lf 136903762043093) (lf 3227941)) (node (lf 1288047087694594062) (lf 68723839311901) (lf 14967070879) (lf 3342691)) (node (lf 1482925) (lf 5973352521) (lf 13429734148748914294828) (lf 95667980976156)))) (node (node (node (node (lf 4764852231) (lf 119857371365406) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 14698504331) (lf 64329148424243)) (node (node (lf 783713206245908614) (lf 123158187999296) (lf 783713206245908614) (lf 783713206245908614)) (lf 62125695688721) (lf 7852466261) (lf 1711436585126035516)) (node (lf 50029859676187) (lf 1107986125593821334) (lf 121510733439131) (lf 3391803)) (node (lf 53328528793625) (lf 9298023808193998979228) (lf 13060754226330580041762) (lf 3506553))) (node (node (node (lf 110512261111943) (lf 14362632278) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 15906611405) (lf 1108019114164240562)) (node (node (lf 3422724115) (lf 16241279054) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 1540279456911474710) (lf 3293443)) (node (lf 102815008776339) (lf 136902151184565) (lf 68725718605853) (lf 3342661)) (node (lf 123705863954589) (lf 680003) (lf 128108608413863) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (lf 8929061901273753084066) (lf 9076798001593970114710) (lf 3244315)) (node (lf 121506840682651) (lf 103366643826858) (lf 139103322218701) (lf 3490139)) (node (lf 1368227) (lf 47834057990151) (lf 1049465172316979368) (lf 639000))) (node (node (node (lf 25840603750411) (lf 138550679928886) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 120410953392339) (lf 2039929)) (node (node (lf 118208171532435) (lf 16913309820) (lf 118208171532435) (lf 118208171532435)) (lf 16443220149) (lf 136904298930389) (lf 3309863)) (node (lf 122606352326807) (lf 139101174472891) (lf 1585320401323098192) (lf 3342697)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 139104127393965) (lf 10469621788))))) (node (node (node (node (node (lf 1335431) (lf 10469900316) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 14564335817) (lf 843855)) (node (node (lf 81605370723237347941498886) (lf 123157785346106) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 133605361377491) (lf 1693419987324829752)) (node (node (lf 963857191810515078) (lf 16912449648) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396146674501828630) (lf 1117015867454570696) (lf 3211569)) (node (lf 999887088878043286) (lf 139100906021021) (lf 123710025212113) (lf 3359091))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 5167996941) (lf 135806129692899)) (node (node (lf 114908697059465) (lf 138551351017536) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783085) (lf 16443416787) (lf 139104597410012)) (node (lf 50031738740763) (lf 31339772715033) (lf 999920078253867210) (lf 3375425)) (node (lf 35736342732825) (lf 1441187618644951072) (lf 893029) (lf 3391869))) (node (node (node (lf 2885804043) (lf 15436374118) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 44535523106831) (lf 68727597867093)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 102816619602099) (lf 119311441748119) (lf 3514795)) (node (lf 120409073868947) (lf 1116998273120780456) (lf 123709890978005) (lf 3342667)) (node (lf 123705863938193) (lf 1745097) (lf 1108013067185733798) (lf 15369109520))) (node (node (node (lf 86321394720907) (lf 105565330604086) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 114912656949392) (lf 9298276040562678857908)) (node (node (lf 116560313360530) (lf 15033303136) (lf 116560313360530) (lf 116560313360530)) (lf 7852204085) (lf 66526963769431) (lf 3359007)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 9298167940976811344076) (lf 3408225)) (node (lf 10773348927599370633250) (lf 117661167575174) (lf 15235375275) (lf 15435874328)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 14564270217) (lf 7584194641)) (node (node (lf 96216999387271) (lf 12483166266) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 981902380739747986) (lf 1121531563521933496)) (node (lf 31338296188951) (lf 101717107957911) (lf 1558296054712647754) (lf 3326259)) (node (lf 1318945) (lf 139101174472877) (lf 123710025113761) (lf 3539315))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 14027432139) (lf 134706483585203)) (node (node (lf 7674638247921714299016) (lf 14362001486) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 14564368533) (lf 2023647)) (node (lf 102815008792731) (lf 35737953443865) (lf 999919527894007962) (lf 3522881)) (node (lf 53330676293661) (lf 106115288670369) (lf 1941733) (lf 3383707))) (node (node (node (lf 5033517067) (lf 16241680498) (lf 5033517067) (lf 5033517067)) (lf 12550791339) (lf 5302181903) (lf 112434676557187076642734132)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 122609976631495) (lf 3375377)) (node (lf 8043618172539944263818) (lf 1414163272303001642) (lf 139103053766869) (lf 3408215)) (node (lf 1008894837821505680) (lf 1876181) (lf 62129454243913) (lf 10469212184))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 50033618231379) (lf 16712130743)) (node (node (lf 47830836387863) (lf 15436914790) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 66526963769417) (lf 3522847)) (node (lf 1302559) (lf 68723570860077) (lf 15101321431) (lf 3514795)) (node (lf 1417385) (lf 5436416071) (lf 129757540335786) (lf 16912449560)))) (node (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 50033081278475) (lf 7583965233)) (node (node (lf 711647915559436422) (lf 12885540928) (lf 711647915559436422) (lf 711647915559436422)) (lf 35737416622125) (lf 5973385299) (lf 1711436585663037532)) (node (lf 84628054252200188107210760) (lf 1107986675685277862) (lf 122610379350227) (lf 3506487)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 1335363) (lf 13745036271623) (lf 13745036271623)) (lf 15637815465) (lf 14832771277) (lf 1108019665061036210)) (node (node (lf 1204243) (lf 1876046) (lf 1204243) (lf 1204243)) (lf 864788446912544912) (lf 9003002018649834406036) (lf 3195139)) (node (lf 102814874558603) (lf 106115288719529) (lf 68725987057755) (lf 3227973)) (node (lf 53330676293649) (lf 106115221553312) (lf 6912794663) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 105564793733166) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 62127843434569) (lf 139104664576213)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 9076798002144061571222) (lf 3375385)) (node (lf 51129237069845) (lf 103916399648939) (lf 139103053766813) (lf 3359067)) (node (lf 352291) (lf 56630151028807) (lf 136904835915945) (lf 12214255640))) (node (node (node (lf 25840603766799) (lf 12214730806) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 63227757748243) (lf 16577781975)) (node (node (lf 47832447049751) (lf 16242221170) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 123709622509769) (lf 3260709)) (node (lf 1288047087694561294) (lf 106115557187765) (lf 14967038111) (lf 3178857)) (node (lf 1876141) (lf 7047094345) (lf 16980484301) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 123155906297886) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 119860459298954) (lf 1666395641519816786)) (node (node (lf 1187857) (lf 15369502784) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 6241820693) (lf 139104664527069)) (node (lf 50031738724379) (lf 1515577) (lf 121510733373595) (lf 3440955)) (node (lf 35736342749201) (lf 1581121) (lf 16309346531) (lf 3539321))) (node (node (node (lf 110512261177481) (lf 14630469667) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 14832738445) (lf 2007157)) (node (node (lf 1812127763) (lf 16643981390) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 1540279456911376406) (lf 3326211)) (node (lf 120407194820755) (lf 136902151184553) (lf 68725987057749) (lf 3211591)) (node (lf 106113677910161) (lf 811075) (lf 135805190037671) (lf 9664315408))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 62128917192721) (lf 139104933028021)) (node (node (lf 15944596496403) (lf 138553095848026) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 1777753) (lf 3375389)) (node (lf 121506572230797) (lf 103366643826842) (lf 123709890863261) (lf 3539291)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 1117020815994978472) (lf 14362001432))) (node (node (node (lf 43432789794827) (lf 105565599039546) (lf 43432789794827) (lf 43432789794827)) (lf 3288719403) (lf 133605092925651) (lf 66528305946681)) (node (node (lf 118209782145171) (lf 15435956326) (lf 118209782145171) (lf 118209782145171)) (lf 16443154581) (lf 136904298930377) (lf 3326247)) (node (lf 122606352326799) (lf 103916399665309) (lf 1585320401323098144) (lf 3244397)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 1135037413527748780) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa763e2829d10b5 0x243e30086031171 0xf42488c3310fd1 0x181442f4913880e) (w 0x1824430485f91fe 0x1b9a42fc85f0c02 0x245e39389158f5e 0x1ebc393491982e6)) (q (w 0x239c27887e89237 0x49c0b9491d920a 0x1cbe364872e923f 0x1bb41d386c70e59) (w 0x248e08c835e9243 0x1cac492c79b0f31 0x24a62cf85c2924f 0x1e64495c79b0ed1))) (q (q (w 0x24b634285830f33 0x1d92497c1a30b05 0x24ce0bb8931922a 0x1a1249ac7af0f2d) (w 0x1ebc3b249378662 0x1c6e3d7871a9273 0x8b418c493b8eca 0x24d4388493d863a)) (q (w 0x24fe27887de926b 0x177a4a0c31f0631 0x10bc48949438462 0x251e363879c928b) (w 0xa4a377c6c90ddd 0x13b43f14949849e 0x253614d83a69297 0x253e46c8539100d)))) (q (q (q (w 0x201a4a8c0f7123d 0xdac400495386d6 0x93c40a49558746 0x6cc2c149579022) (w 0x49c0ba495988be 0x68c0cf87c492b7 0x78416c800e92bb 0x25860e0818a92bf)) (q (w 0x1bc4384c7a10e11 0xc124b1c1e70586 0xbe43334965864a 0x96012804092cf) (w 0x25a6147805b0bd9 0x5da491c3651245 0xb6a4b5c19d01da 0x1c6c393496d85da))) (q (q (w 0xe8c4b8c34f12df 0x62a4b9c1a306da 0x5da4bac5710386 0x152c45349778dd6) (w 0x25124bcc89b113a 0x14a42c985950946 0x1cda4bdc56d0a56 0x1cde1e187610f2a)) (q (w 0x18e23b0c20f0b89 0x245c0bb497d8ca2 0x1ea43b3497f874a 0x19dc35849818f4e) (w 0x218c049800e9307 0x1b2c3d2486390a6 0x26163b7876c8d97 0x1b0c38a49878e5a))))) (q (q (q (q (w 0x1b2e36586e68d87 0x1ca2373c9310b01 0xe944c4c7a70f52 0x26363d787569317) (w 0x1b1c390498f8eca 0x1c763d4871c9323 0x26443ae49938dd2 0x2106420800e9323)) (q (w 0x3a4cac853001d 0x21140074835906a 0x20ce419800e908b 0xf424cbc6c10e79) (w 0xed24ccc55d0ab2 0xe3c356899b84e6 0x267e107828c933b 0x2686243867309a9))) (q (q (w 0x5324d1c9870749 0x1c420a6c14f0012 0x251c342414f8f5e 0x26964938684928f) (w 0xc244d3c14f0e4d 0x26ae33d83189353 0x1c5a4d6c2bd06a1 0x1bb418489af8d8e)) (q (w 0x16bc2d886a69363 0x26d63cd87509367 0x26e625f89b78dd6 0x1e5c4ddc7af0e99) (w 0x26fe36186ea937b 0x270637689af0615 0x20bc00749c3857e 0x251e4a38752905f)))) (q (q (q (w 0xe3c4e2c2a70769 0x2726107831c938f 0x1d924e5c55307a1 0x1ea43d349cd9376) (w 0x1b1e36386ec8f4f 0x1d32376c23103f5 0xa9c0fd474d9236 0x27464dc8170939f)) (q (w 0x1bdc16286bb0e15 0x231c41e81fa8d77 0x1c2e39983c28def 0x20f62d785b10d51) (w 0x214e47e885303f5 0x231e41286031031 0x228c4e9c603112d 0x79c36086f893ab))) (q (q (w 0x1be633a86b08d83 0x1a424ebc0930311 0x15bc35849d98ca2 0x273e15589ce93b7) (w 0xde41d8826706b9 0x16c432a86ec93bb 0x1bb60ee86910d26 0x21024efc5b10c6d)) (q (w 0x27860a28141027a 0x6324f1c24f0519 0x279e0a089e58126 0x1c4a4f4c24f0bd9) (w 0x27ae18583510e3a 0x17aa4f6c6510c6d 0x1ebc3a449ef8b3e 0x27c63d487588e93)))))) (q (q (q (q (q (w 0x194434649f38e9e 0x1e6c4bb49f58cd2 0x78418b47158e2a 0xbbc18b497783ba) (w 0x27e64dc817693ef 0x25dc10789f7139d 0x273e10785c692ef 0x20624fbc20f0525)) (q (w 0x20324fdc8230c0e 0x22424fec36d06d6 0x225a4ffc80906d6 0x5da500c8570c16) (w 0x20ac0074a039242 0x281630388a09057 0x20ec0074a07912e 0x16ac2d886349077))) (q (q (w 0x85e0ee82169413 0x282e1bb82c706b9 0x28362d685b10d1d 0x2342362c6c50f09) (w 0x1e1640188ed0a7a 0x283e13482770bd9 0x28462d784390bfd 0xd0e1a381f10685)) (q (w 0xd1e0f781f50689 0x1e2a509c299074d 0x1ebc3c3478b8f36 0x1a6c4c483a28f0f) (w 0x1ebe4c4869a8f37 0x1e2450ac7a90e25 0x286615e835c942f 0xd7a50dc2f50735)))) (q (q (q (w 0xd4250ec2ed05ea 0x1aca50fc3a312de 0x43788a218f42 0x190c34246f183ce) (w 0x288e27886848c87 0x1e22512c641104d 0x285c18547898f52 0x28965128828942f)) (q (w 0x2513c2bd0629 0x188a359c6b50d66 0x24d434346b58c82 0xc943f64a298612) (w 0x25bc1a94a2b8646 0x28be1918864945b 0x1c8a518c1450a51 0x190434d46c98d92))) (q (q (w 0x288e1958a228e47 0x28ce0f185ab0b41 0x17c251ac71b0f49 0x17c251bc05d00be) (w 0xa4a51cc05900b6 0xa3a51dc1fd047e 0xcac3ee4a3d849e 0x18fc1b286aa947f)) (q (w 0x290e19288169483 0x291633586690b41 0xc1a2a7c54f1395 0x14a24e5c3a3134e) (w 0xbf43534a47828e 0x9bc1474a498d5a 0x8ac1474a4b84d2 0x293e15f8350949b))))) (q (q (q (q (w 0x1d12528c4b10d59 0x70c0c347458f42 0x294e32088c08f43 0x2d252ac5cb0d0d) (w 0xdf43554a57881e 0x296e19588a494b3 0x137426b840107d1 0x297e2a483d094bb)) (q (w 0xf42530c3710ff5 0x7d415d4a638956 0x13cc27b83d094cb 0x10bc1ff83d094cf) (w 0xf42534c59109b6 0x28543ac4a6b89fe 0x29b60f78348942b 0x1a3434982f90cc9))) (q (q (w 0x151e2a38a5e94df 0x1904538c4ed0d09 0xae40f782b694e7 0x1a4411d85dc856f) (w 0x8dc34942b98d1a 0x29de128829294eb 0x266e50882771335 0xc6453cc22d042d)) (q (w 0x1f4e3e9800e94f7 0x29f61db82f50769 0x29fe0f881f5056a 0xf0c0008a210e65) (w 0x1a8c17e86668e67 0xdf41bd856a9443 0x7a60f4800e8ad7 0xecc540c2330689)))) (q (q (q (w 0x16c45374a83876a 0x2240c44a858d1a 0x165c21b85928113 0x2a1e1e283cb0a0a) (w 0x2a260c480d112e9 0x164a545c2d506c5 0x1ffa546c595080e 0xf42547c8c3023e)) (q (w 0xf9a01fc1f3007e 0x268c2bf4a918802 0x2a4e22f85829347 0x2a5616a86750639) (w 0x154e2a9841b0a55 0x276254bc4b10c69 0x152c35549d98cd2 0x176c27d868c9533))) (q (q (w 0x1a3411d86909537 0x1aee35d81e6953b 0x2a7e0b989310afd 0x2a8629784310a51) (w 0x18f2551c0ef02e5 0xb2418c4aa585aa 0x2aa63d486e8954f 0x67c1a8899302e9)) (q (w 0x11842ca4aab86da 0x19dc2d04aad8396 0x285418345a18ce6 0x285623982bf0a22) (w 0x2abe20483ff0b8d 0x2a8c558c99306a5 0x9dc3534ab38236 0x1c5638a8306956b))))))) (q (q (q (q (q (q (w 0xe8a55bc3750745 0x71c23349a5934a 0xf2c1e385910b26 0x172c31f86809573) (w 0x2af62f383629577 0x9e01384050081 0x101625f89cd0b05 0x1cca3accaa90eb1)) (q (w 0x1a3a237c47508de 0x13f45354aa98cd6 0xbcc17e835c94d7 0x2b064988582957f) (w 0x2b0e03c845b02ea 0x1f3a562c11b02e5 0x102563c7b10326 0x8e05a80b10046))) (q (q (w 0x15fa526ca4d0525 0x1d1a4c7c511131e 0x420c86bf0e4a 0x2b2e16a86369593) (w 0x2182566c1310311 0x2b3e42c88618c06 0xc1c4d7c9af0ea5 0x2b4e1b2836095a3)) (q (w 0x5cc56ac9bf060d 0x1d44495857e95af 0x12f44db81768ea3 0x2b0656081729257) (w 0x3dc4dcc9b902e5 0x2b6e1c883b295b3 0xf0a26cc3e909b1 0xf2c20f473d8e7a)))) (q (q (q (w 0x2b7e33986b095bb 0x1a72388c9390e21 0x260434b49399312 0x1d4e3b7875295c3) (w 0x5ca571c3e909a9 0x1cbc55b4ae59262 0x1cc438c4ae78ee2 0x135401884d68e33)) (q (w 0x2bae1b8835095d3 0x1db43b787ab0d39 0x2bb638c830a8edb 0x5d2571cae915c5) (w 0x1a4a574c5811262 0x13e42c84aef8676 0xc64017821695e3 0x3dc0b94217862e))) (q (q (w 0x1cec3b1879095e7 0x12f2326c3c30c9a 0x35418c4791936a 0x1724018831c95eb) (w 0x2be6116869295ef 0x18da57dc5d70b8a 0xf9a57ec6550596 0xf9a57fc41f0006)) (q (w 0x170c580c5c50066 0x170c4a185c89607 0x2c1632886a69287 0x149e20d85490a4d) (w 0x1a6a583c2310bb9 0xb2c31c4b098c7e 0x49c2894b0b8caa 0x2c3e4e6857c961b))))) (q (q (q (q (w 0x199a39dc73b0785 0x2c4631a863d05e6 0x1bfe1e189970dfd 0x1d724cbc7990d01) (w 0x246c3ab475d8ede 0x246e07b83068eaf 0x107a573cae70afd 0x2c4e2f585e900c2)) (q (w 0xec258ac9270745 0x12ac2cb4b1786ca 0xdec1af4b198b2a 0x2c764cc86a69637) (w 0x1ac258fc56d0d61 0x15c0c54b218ce2 0xcc44d24b23830e 0x2c9e03c8174964b))) (q (q (w 0x2ca618c802f062d 0x1a42595c05f083d 0x8bc0124b2d8672 0xb860f082e0804b) (w 0x198a10ac1dd0429 0x16c433246638b62 0xb7e0f082de8ccb 0x86212ac1df04a9)) (q (w 0x16c4330421983ba 0xb760f082dc8cc3 0x259a16dc1e105b5 0x16c433349678b62) (w 0x17762d685dc8ccf 0x17fa2efc5ad0bbd 0x7844b645ff8b5e 0x273e33c89ce92db)))) (q (q (q (w 0x2a92522c1e31489 0x12c45104aa58cea 0x16860f185a09443 0x902578c56f15e1) (w 0x16942e8424183ae 0x10661dd84188ba3 0x193a2e9c5a50ba5 0x16a4325464f8b52)) (q (w 0xb160ec82c48c97 0x17d2161c1d90585 0xef423d45f58b4e 0x7fe0ea81fe88f7) (w 0x16721dcc3b907bd 0x19b454d41db83b6 0x16760498a7687bf 0x2bea376c6690dd9))) (q (q (w 0x7644b14a9b8cd6 0x25de1d4897692c7 0x2b2255cc55b1571 0xef42374ac98776) (w 0x11be35e8000877b 0x235ec6bf0001 0x1ae400046b78d6e 0x1ae637981e68003)) (q (w 0xf0a0f3c6f503cd 0x1ce41e146bf8e6a 0xff63a183fc8787 0x1b62370c7a90dc1) (w 0x1dbc37146d98ede 0x1b4639886d08dc7 0x1b9236dc7310db5 0x1e8c35b46e58e62)))))) (q (q (q (q (q (w 0x1ae63d186b88d6f 0x235fc7a30d7d 0x1e540f340018f2a 0xf0e3c183c283cf) (w 0x1cea237c76308dd 0x1c9438146f38ec6 0x1c0e392870e8deb 0x3a35ec7250d79)) (q (w 0x7b400741dd83ba 0x78e0f1800e83db 0x3a0e9c1d3001d 0x78400741df83be) (w 0x7ae0f5800e83c3 0x3a387c837001d 0x211c0074725901e 0x1cd6427800e8e63))) (q (q (w 0x3a39cc84b001d 0x2144007473b8fe6 0x3e3db800e8e87 0x7ea003c00703f5) (w 0x340fd400b8016 0x168c1df81da801b 0x7ee2d88a2083b7 0x2aca1dfc67912ed)) (q (w 0x68456147638322 0x7841f2848e8edf 0x47c575478381b6 0x2c00381e08f2b) (w 0x1ea60938aa28f47 0xc723dbc36b0745 0x1740a547f394f2 0x11bc386480f86be)))) (q (q (q (w 0x1a144de84bc8e1b 0x211e08e8af2906f 0x18f2425c4a5152d 0x78a253c637094e) (w 0xed2427c10101f6 0x1b2c34e4851871a 0x25de06a848e8d97 0x39a510c0db091d)) (q (w 0x5940b480c905f6 0x1af43ba4a79830e 0x11840e38594952f 0x249c3434ab38abe) (w 0x1c4154927874e 0x18e2561c00b001a 0x2bee15e8aeb88da 0x2a8a0a8c00502a1))) (q (q (w 0x3ec18c4b2f823a 0x16ec18b4b3185ae 0xaf44a04b338d1e 0x1bac27687909283) (w 0x2c5e18f8b168f23 0x144259ac3e509b9 0x20da59bc78d0eba 0x19ac358483781e2)) (q (w 0x2cee3ac85109673 0x2b5a0b8c9b702e1 0x262c34d4b3d857e 0x6ac320853d06ea) (w 0x2cfe13685fe9317 0x3bc3c84b418be2 0x2d0e07884bc8f23 0x20da5a2c02b03b9))))) (q (q (q (q (w 0x66449548378656 0x187a5a3c4ed01de 0x3bc25e4b498f12 0xe8c52086849697) (w 0x1d544dd872f0f2e 0x2d3e33c86b0969b 0x2d462fa86f30f01 0x1de635c87790ba1)) (q (w 0x1eba54bca9703b5 0x62a3d7cab70a7a 0x1e44e8408d811a 0x66455149d187b6) (w 0x2d562128ac896a7 0x14425abc3650765 0x1ac25acc11d0a7a 0xbf43314b5b8b12))) (q (q (w 0x5a406580e696bb 0xb426e4b5f82da 0x1a9c5ae86ac96c3 0x2b0e42e8ac296bb) (w 0x1ac25b1c4450af9 0x15941e84b658aee 0x3542494b678ac6 0x17d25b4c4db09aa)) (q (w 0xf842e1477f8efe 0x19c42cf8b1096d7 0x2dbe2cf85e896db 0x19cc32b847f0c69) (w 0x2dce32c863696e3 0x1ac25bac1c50769 0x2de633b8b778ae6 0x15fa59ac1051669)))) (q (q (q (w 0x2df634d8b7b9302 0x2dfe1d189870afd 0x7fa5c0c2f30cc5 0x100c2e24b838dfa) (w 0xdf41b04b858b92 0x2e2634f8634970f 0x167c5b784311625 0x19dc1f284da9717)) (q (w 0x2e3e17782de971b 0xd825c8c36306c2 0x2e561298b93826e 0x149c29580d90921) (w 0x15b41e585490836 0x24a633889288a93 0x17c42f482490bfd 0xde41248360972f))) (q (q (w 0x19dc1f08b689733 0x27c45ac4b9b878e 0xb5418b4b9d8dd2 0x15d43584b9f8cea) (w 0x15542a883d09743 0x17c421e8b3e8aa3 0x1c0412045558bd2 0xce41d8470183ce)) (q (w 0x1db63b68580967f 0x17142e180330429 0xc6c17682e09747 0x137c3484ba5863a) (w 0x2ea618f83a6974f 0x13d627d84f507a1 0x2dae33585d516d5 0x2c0a5d5c1051719)))))))) (q (q (q (q (q (q (q (w 0x244a5d6c5c30802 0x1ab221bc4ab086e 0xf42489c5f9141e 0xdb41d14baf8bee) (w 0x2ece1b683a49763 0x2ed62fc83850d59 0xb7a5dbc6fb03fd 0x2ee61ae836101ae)) (q (w 0x2eee0ce80ef0809 0x29be1e3840914dd 0x19925dec3350d21 0xe543564bbf85fa) (w 0x175c5774bc18bf2 0x10c45784aef8cd6 0xdb44d14bc3885e 0x2f1e0188a90978b))) (q (q (w 0x2ef633486551779 0xb545e4c24906b9 0x2f36246863c9797 0x14025e7c0ed02e5) (w 0xf2c2804bd1878a 0xb541af4bd3878a 0x1aa41c3856897ab 0x18da5ebc651160a)) (q (w 0xec2510c6351442 0xb5410b4bd986f2 0x2dae2cf8b6a97b7 0xee25eec2370bb9) (w 0x1af456487410782 0x144400f804d017e 0x7e25e84bb0a1e 0x1c1a026c26d04a9)))) (q (q (q (w 0x106205fc2a50d72 0x1aa2383c70b0e8a 0x13a45a147418bf2 0x2d0e2a8852a8e8b) (w 0x2f7e1e885f716b9 0xe9a00fc473003d 0x15fa30ac6870c2a 0xf1c2b447998f32)) (q (w 0xa7c15086c097c3 0xa8630e8306853f 0xeca5f1c0f702ed 0x10c45314be58672) (w 0x2fa6329863497cf 0xeca5f5c6891441 0x259e333896705fa 0xd8a5f6c1bb0769))) (q (q (w 0x263400f4bef85b2 0x7e2bf87651376 0x160a5f8c5d50d19 0x120c2944bf389ce) (w 0xdb415f89ca8907 0x2fd625184929397 0x160a5fbc22b0b8d 0x1d4c3c64997932e)) (q (w 0x2fee23984bc97f3 0x269225dc4730975 0x257c1af49a58c82 0x3bc239892a97fb) (w 0x300607d818697ff 0x2f7a601c6690d61 0x197c3484bdf9332 0x301e32f86aa980b))))) (q (q (q (q (w 0x165c2ca84ff1331 0x302e2fb86a69813 0x1aaa606c0ed0e29 0x2d243a74c0f8cb2) (w 0x28560788a149693 0x2efa608c33f0d25 0x304e34883b30962 0x1a3c60ac4ad0cc9)) (q (w 0x306633786b0982f 0x1a4a60dc11f0a21 0x167c4a14c1d8cde 0xbc06a81dc983f) (w 0x2f1629b8bc49843 0x20ba611c24d06c1 0x150c5734c258256 0x21ec27687d695cf))) (q (q (w 0x30a6198887a984f 0x17c2615c24f06c5 0xabc1484c2d8b3e 0x30960968c24985f) (w 0xd8a49cc9391765 0xcc45bf4c3184a6 0x48c35e4b7f89e2 0xb9c34d4c338242)) (q (w 0x2eca173c3730746 0xf42516c36d145a 0xe8a61ac55f0ab6 0x14ba61bc367065a) (w 0xbbc1b14c39828a 0x2c4174c3b86c2 0x24ca61ec873001a 0x24ce2c180ef00f2)))) (q (q (q (w 0x21a461fc60310ed 0x310e29c898e9883 0x21a261ec0071879 0x128c31a4c4580f2) (w 0x23c1484c47895a 0x312e093876e9893 0xd82626c0ef0fad 0x314608c8c4f849e)) (q (w 0x123a629c59f188d 0x8641494c558946 0xbbc3554c57949a 0x314e3388c5298b3) (w 0x2c3e29b8b0f0975 0x27e252fc4ab14bd 0x8142e249f981de 0x4bc0de818898b7))) (q (q (w 0x128c4bb4c5d8ae2 0x317e167835c92ef 0x17c42f58433083d 0x140c1e3850698c3) (w 0x141e4398c3c8a07 0xeca428c2b110a1 0x8d401348738712 0x249a013c0ad0162)) (q (w 0x5b22e6c29b0b9a 0x1ab2065c1690196 0x86261ec26f04e6 0x167c5a04c638462) (w 0x6fc1db4b4196de 0x319e102828c98cb 0x31a61b080d706b9 0x1c2635c0090215)))))) (q (q (q (q (q (w 0x31b60b2816704ea 0x1fc2637c11d02e9 0x153c2944c71835a 0x31d615f862098e7) (w 0x17242e581fd1451 0x12ac2944c778b86 0xbbc1ce4c7987a2 0x26a64d483a698f7)) (q (w 0x78226dcbf509b5 0xbcc16d4bf581a6 0x2e4263ec63d0c6a 0x2a8463c4c7f849a) (w 0x3206107831a98f3 0x320e0ef81dd0525 0x8524d4c3231351 0x8562e185c90462))) (q (q (w 0x26aa642c1b50fc1 0x1342f447f38fe6 0x3f40c3404d8be2 0xafc1b188809357) (w 0x10342e34c87857a 0x1f7c07e87d29913 0x32361f083d09917 0x1aac354843d0ad1)) (q (w 0x324615f8622991f 0x188a649ca0d11f5 0xafc1824c958f12 0xbd41d58340860b) (w 0x2efa64bc691153a 0x9dc2ff4bbf8d46 0xac01685c89933 0x135c1f08c789937)))) (q (q (q (w 0xc6354c7989ba 0x24de276893698d7 0xc6c18b810117e9 0x12462528490993b) (w 0x6222fec5fd0d59 0x1943784c9f825a 0x1944565406380c6 0x17bc1ab82da80cb)) (q (w 0x1a9c354843105de 0x148435845ef8bee 0x1ac428b86aa9943 0x25b465085f106ae) (w 0x13d42068a210d1e 0x18d406d85ef07a2 0x19a462386510c6e 0x1aa41be83408bdf))) (q (q (w 0x7cc2d78c9305b6 0x36c33e85ef03f2 0x194433486370c6a 0x17e41c286a88bdf) (w 0x25b417685ad0f46 0x17bc3488a9d0d1a 0x194431b863501b6 0x10cc2f845ef8cd2)) (q (w 0x130c51044338bd6 0x15b42804ca38d62 0x311c35884c31442 0x3296334840d0c6a) (w 0x1ef2653c0f70979 0x32a644e88170342 0x2e5a58fc669163d 0x121c58f8bd11942))))) (q (q (q (q (w 0x1a3c4b68c470bde 0x18dc31a80db194a 0x311c31a8ca30cd2 0x46c3fe4b1f8cd2) (w 0x201a5e8c8811032 0x328e44788250236 0xd82652c5430afd 0x9dc2f88b2b9656)) (q (w 0x10cc1e884810bd6 0x2a7417687a30492 0x18dc06d869112da 0x18d458f868d0b5a) (w 0x3dc38a44818cd2 0x18d46508a209957 0x32842438b2a9943 0x17ac13b8481078e))) (q (q (w 0x25b412484330be2 0x2a7434882ed0f46 0x36c58f868d0b5a 0x120633486370c6a) (w 0x10cc2f58c9906c1 0x225c042881692db 0x2c0038734963f 0xa9c003473591ee)) (q (w 0xa9c3d14b2b8556 0x1c4194c998556 0xd8a650c88b0016 0x2540c54145828a) (w 0x77c0ee828c995b 0x1e32657c00b000e 0x15c5a24cb1930a 0x263a5a2c28f051a)))) (q (q (q (w 0x346504cb388e6 0x32d60a083609943 0x32ba65bcc691689 0x32dc1b04caf801a) (w 0x1c0058724996f 0x32e6410800d1042 0x1c005800d1069 0x1e643424cbb913e)) (q (w 0x4f40a088348f33 0x32fe5c283e6997b 0xd72660c59f0b91 0x8b41464cc385ea) (w 0xf4c2e44cc58466 0x33261c28bb8998f 0x198a665c4a5091d 0x914149466394a2))) (q (q (w 0x33362fc85ea94a3 0x292c1b04ccf848a 0xbb46614cd18486 0x198633186609987) (w 0x198e22d845f1175 0x334e29b85391019 0x335646e84f10fc1 0x3a4d5c12b1355)) (q (w 0x335e04a80910126 0x336633d820d0639 0x334c400854311bd 0x294e52988bc99a7) (w 0x2fea66dc6510d51 0x10ec03947518ea2 0xeca66ec0ab0166 0x10541de4cdf86ee))))))) (q (q (q (q (q (q (w 0x93c66143bd882e 0x33861278c60882b 0x338e1bb8cc30765 0x2baa672c24f0be1) (w 0x16b45814aeb8c7e 0x1e12673c5ab0792 0x93c662478599a6 0x33a619f83b699a7)) (q (w 0x10561bb84150765 0x18ec339851d1995 0x15bc2474ceb8c6e 0x8441484ced8ada) (w 0x80c6244cef9936 0x118423183d08407 0xa4017829099e3 0xc5c67acbf519e7))) (q (q (w 0x2c1a67bc6af0636 0x33e63478691081a 0x12b41e38b070d25 0x14aa256ccf90cca) (w 0x11aa09cc41d0272 0xd7a234c469078a 0xbcc17e8abf00ba 0x9b4139828c88d7)) (q (w 0x33f622c858099f7 0xa3267fc37d0761 0x6d43e84d018b76 0x341619d8c1c9a07) (w 0xfa2683c13b0a51 0xfa62498b69000a 0x1f42684c3930d55 0x24a2685c7f10352)))) (q (q (q (w 0x1712686c40d0802 0x8dc1484d0f8bae 0x15cc63c4d118b8a 0xf9c002848e98f3) (w 0x20de27688369a27 0x1a4a68ac31b05b5 0x345e2ea8b85061a 0x2f6268cc5d507a1)) (q (w 0xce418b4d1b8672 0x347e20485de9a3b 0x252a690c3391839 0x13a4475494b89ce) (w 0x2312691c94b0fda 0xcdc1db493f927e 0xf2c2334d258556 0x24fc4664d27878e))) (q (q (w 0x13a44574d299a46 0xbcc18b4d2b8fba 0xa9c1c783b09a5b 0x16602c828c9a5f) (w 0xc6c18b80d305c1 0xe341c48cb885c3 0x25a612889689a63 0x32e202cc0590521)) (q (w 0x1f42699c33f067a 0x2fe43124d3581e2 0xa425fcc47317f6 0x18f269bc2370462) (w 0x6445e74d398cd2 0x4f4166835e9a77 0x34fe09e81dc9a7b 0xf3c2d685010d19))))) (q (q (q (q (w 0x1d1a6a0c3c90b62 0x6dc40f46f58dea 0x141a3a3c95d0f6a 0x25ea4aec2b10566) (w 0x299c2cb4d438a9a 0xaf431f83009a8b 0x5641a8869b01ba 0xdc4370871d0f4e)) (q (w 0x21ae626886a81bb 0x291252fc4f714bd 0x16ac2d04a458b56 0x131e26389768b43) (w 0x2c1a4bbc4b1177d 0x15cc4d04b078b5a 0x218630588609343 0x24fa3a3c7471951))) (q (q (w 0x19a44f6493f9296 0x27b63378b0a9297 0x2b32585c6791669 0x19d40324acd8aea) (w 0x1e8e00687a280cb 0x3362596c66f1659 0x19d45ed4b35820a 0x2cbe0c88b2e977f)) (q (w 0x2eea504ca091621 0xeec3834b1189d2 0x1c1e33d87f28777 0x307a3f9ca0d19f1) (w 0xc04e4bbb8ce2 0x14086409b8136 0x15b4293409d8212 0x43633a8b308213)))) (q (q (q (w 0x2dfa293c00918fd 0x15bc5344b31836a 0x4366808694d3 0x16fc3188a32810f) (w 0x2dfe3158b808d9b 0x18da5c0c88b1941 0x2d825edc4a70cce 0xdd43cd4b618052)) (q (w 0x12ec3208946983f 0x2a262b88a88928f 0x24a4338859f1601 0x14e408f8cb29603) (w 0x5460018150989b 0x318a63fc3470761 0xec2631c0330b7a 0x1f32650c3330716))) (q (q (w 0x1ff2654c8c108b6 0xec2659c7b308b6 0x33e66578cd98666 0x2a9a012c3c50049) (w 0x10bc20f4aa781f6 0x35262d78b129a8f 0x35362d58d4b879a 0x2b0e19b83331585)) (q (w 0x353e337820f0fe5 0x354607d82d70639 0x354e3378d4f0635 0x2d126aac1a90ff5) (w 0x2e142ef4d5780ba 0x15c43d04d598b8a 0x2a9e553800c8f43 0x6126adc093193d)))))) (q (q (q (q (q (w 0x3576049828f00ba 0x17ac2f4806104a9 0x2b6e0dd8ada84ab 0x21ca25ac4b501cd) (w 0x4046414d5f8376 0x11744594d6181f6 0x2444b0445d8f8a 0x358e0d987d092c3)) (q (w 0xeca640c6791901 0xdc43914d319a62 0x17ac21985fe9acb 0x35a60068c829acf) (w 0xa9c1558b2b0016 0x2c00687429ad7 0x17226b6c8fb000e 0x2fec4624cbf997e))) (q (q (w 0x23a64748d6f91a2 0xa326b8c24f196d 0x15c04b4d73848a 0xde41bb8cae9aeb) (w 0x35e6068835e9aef 0x2e7a6bdc55f14cd 0x23f25dfcbbf0456 0x35f647d88f70c82)) (q (w 0x1d0c4ca86410e69 0x35f4003800b001a 0x2c00681e2932b 0x1e8a6bec5ab000e) (w 0x340ee4d7f858e 0x2f626c1c00b1b03 0x19044814bd9854e 0xa141d84d85920e)))) (q (q (q (w 0xec26c3c3771416 0x362e19f8d898556 0x31a41b0805f0295 0x37c07080629b1b) (w 0x1602031c15b02b2 0x19d431c40df88be 0x364604782929b1f 0x364e15882b31afd)) (q (w 0xc626cac2d506b9 0x365e16a8b9f005e 0x207a6ccc6610d51 0x10045314d9b8afe) (w 0x2fea26ec4d709ba 0xa418d4a6389da 0x101c349402b8056 0xb1c3324d9d8812))) (q (q (w 0x8341494d9f85aa 0x368e53a828c9b43 0x25226d2c0d10631 0x9cc2f54da79472) (w 0x83c18b4da99ace 0x298a6d6c6791b57 0x8246bf4daf9376 0x36c633c83190636)) (q (w 0x1a6a6d9c209197d 0x1c8a575c51115d6 0x34824c0c57f1302 0xaac6334d21982e) (w 0x36de30088229b6b 0x2dda6dcc1471689 0x30543494b778ce6 0xcfc33585d71552))))) (q (q (q (q (w 0x36f61278db49b77 0xcac27680f11451 0x36fe15f83069453 0x37066618cc51af9) (w 0x370e19a833b1af9 0x322a5d0c6711741 0x1f72645c4b90206 0x343e94dc58c06)) (q (w 0x1f9400387e50016 0x2ad655a86aa8fa7 0x31a2677c6af19dd 0x1c0ef4dc78486) (w 0x15cc4584dc9801a 0x2c003883a9b97 0xc5a6e6c8b7001a 0x46c40042c98592))) (q (q (w 0x37463c586ea9b9f 0x374e33486510d1d 0xd726e7c1271b9d 0xdf43544dd586fa) (w 0x3dc07687de9baf 0x3400388448fbf 0x6943f14dd98016 0x1ec26edc7c51006)) (q (w 0x1c20d6c1ad0352 0x37760b6816700a6 0x1fc25e7c127179d 0x1fe26efc11f024e) (w 0x3bc4414de1823a 0x21aa6f1c7d9102a 0x6743e2486b8fbe 0x2c0074de58332)))) (q (q (q (w 0x37a6278857c9bcf 0x1cc26ecc8e31bb1 0x23bc005800d000e 0x37b61c583b29bd7) (w 0x14a239ac00d0e69 0x15cc2438aa109ba 0x37c607b83089bdf 0xed26f9c11b1a75)) (q (w 0xb3c5b94df5837e 0x33361248ccc9bef 0xe926fcc029030d 0x66c3f14dfb8536) (w 0xc8c0cd83a29bfb 0x380622085fe9bff 0x36aa608c5d71821 0x182c4594dab8d5e))) (q (q (w 0x772702c85b1c07 0xbc17e846b1af2 0x1abc17c83170632 0x1dc501402f85e6) (w 0x11cc64840778532 0x192c38187928533 0x2e9a161c2e30586 0x192e34d857f0c7e)) (q (w 0x1c0e2d885ad0d19 0x208a5d3c00905b5 0xed2648c7e70336 0xc341464e07855e) (w 0xb546c74e0986ba 0x382e15883b49b1f 0x2c2536c1f514d9 0x5a2706c27904e6))))))))) (q (q (q (q (q (q (q (q (w 0x70c0c44e0f8a62 0x1e042fa4e118ae2 0x14fe29f86f28beb 0x14fa3c0c41d0be1) (w 0x186c170453f8a82 0x87610e81fe9c27 0x38562e28d371ab1 0x1b0240dc86b1035)) (q (w 0xf42190c3290642 0x2440c446c1970a 0x3866128828e9c2f 0x14dc2c04e1b9472) (w 0x387e64d8cbe9c3b 0x343a044c12d0111 0x38862cf8d0f840a 0x23220f3c1e70efd))) (q (q (w 0x16623bfc8af0c06 0x33c2711c4df0a62 0x156e2cb85930ab6 0x123a296c1190a59) (w 0xc2a712c63d094e 0x27c45754e2783fa 0x1d41484aeb8f4e 0x38ae5258a1a9c53)) (q (w 0x38b61a9899302f1 0x38be32a833d0d21 0x357a22fc45f1c39 0xfd43994e1d867a) (w 0x10c25080b90032 0x15fc2c0869b0856 0x56c0ac817502e6 0x1b8c36389850f4a)))) (q (q (q (w 0x150c1a887210e36 0x2dd2021c3710236 0x126432743f5855e 0x193e2b685288857) (w 0x293a371c6510d55 0x36fa5bac7270e36 0xcf41d94935926a 0x38ce29b869a9c63)) (q (w 0x18921a3c3471435 0x1e4c0ed86210856 0x1e4e2cf85ee8857 0x10aa50dc0db05b5) (w 0x195c360442b8eea 0x33aa360c6710b3e 0x164a675c63b01b2 0x167c65f4e359332))) (q (q (w 0x2bf63378afc9c6f 0x38e613382730bd9 0x320418b805919e9 0xbcc2564cf5841e) (w 0xbd43544e3b8fe6 0x16467b4e3d85f2 0x374c2068bdc99ef 0x10345b34bdd93b2)) (q (w 0x38fe4ec8dd30dc6 0x19e42cf82cb16e5 0x1b062fb86c096e7 0x390617782f5062d) (w 0xb82721c08512b5 0x118c4cc4e458402 0x392602d8e389c8f 0xb1235ac4730d69))))) (q (q (q (q (w 0x14dc46e470d8e1a 0x11cc3114e4b921a 0x2e4e1268b929c9b 0x1c00581dd0639) (w 0x393e3578d7f001a 0x1604273845b117d 0x1b740944e518afe 0x9b41b040018002)) (q (w 0x1abc325412984ee 0x24543b286e90f4e 0x764062870c8c97 0x3dc56a8af28dbb) (w 0x17ee2fd85ec8e1b 0x394e303859f1201 0x12026c8c24f1b21 0x2002317c62f0c66))) (q (q (w 0x1012319c7f10aea 0x13961ea84e508aa 0x389a72ac2490bf5 0x1f2a713c6eb0d86) (w 0x3946728857f09ce 0x395e4058cb317e5 0x150c4868ca917e5 0x1f22654ce511cae)) (q (w 0x394633187bf08b2 0x22e2235c46b0015 0x23ba304c60b0c12 0x16b445b8b030c0e) (w 0x2a7a72bc5ab0792 0x175c2e34a9f823a 0x5840ae835e9cb3 0x39762eb885e9cb7)))) (q (q (q (w 0x1a3c255840d0a01 0xaa41474e5f8d22 0x182c30288ba9cc3 0x1fa2732cacf1cc7) (w 0x30a43eb4e678c0a 0x296c3ed4c299456 0x21ac69a4a5b9456 0x116c3e14d358972)) (q (w 0x39ae04281769cd3 0x8041484e6d81de 0x1abc5944e6f855a 0x37260058dc89653) (w 0x2882738c6af0e05 0x2c0a54e738ca2 0xbc3544e75801a 0x14e454f402f8702))) (q (q (w 0x39de4db8be2953f 0xc5a39ac8f70e69 0x1c00588f783ba 0xf3c2b489b29cf3) (w 0xdd44834e7b879a 0x15c0a54e7d900e 0x201c08e88d89cff 0x1e8c6e483629d03)) (q (w 0x372473a83629d07 0xd4c13f83a49ceb 0x1ba448a871d0e4e 0xd4e10482e084ff) (w 0x256c14082831459 0x9fe1b6812704fe 0xa062d485a50d01 0x1d52141c9a71be1)))))) (q (q (q (q (q (w 0x91c1b045a995da 0x28b60358168848f 0x2bb600180050295 0x4a609482490bd5) (w 0x91a73ac7a31ce9 0x346f342478706 0x1abc4be4de7800e 0xe041c28e829d0b)) (q (w 0x3a1e17987a29d07 0x3a26001800502a5 0x28b2745c65d0d21 0x15942fe4a2d872a) (w 0x1e8c73c45fd872a 0x78447b4e798d5e 0x17e41ca8cda91ef 0x1abc2cf8db29d1b))) (q (q (w 0x367e6cf86909b67 0x9242fc841f0bd9 0x17122fec5730bfa 0x1716357823b045a) (w 0x3a3e40c85751161 0x1a1a70fc6af1c3d 0x32e2748c32509ce 0x3182749c38306fe)) (q (w 0x10dc0b24e959afa 0x37240058e94886f 0xc9445f4e958aea 0x3439d4e9790d2) (w 0x2e0274cc00b000e 0x1ce21cac3950726 0x3a6e0058007001a 0x189274ec1af0ff9)))) (q (q (q (w 0x59274fc2bf08e6 0x952750c39904ea 0x18da751c5eb04d2 0x286e35786351436) (w 0xc2a752c2770bd5 0xf145dd4ea7857a 0x331e0fe8cc69d53 0x5d2755c2671b91)) (q (w 0x347124ead8236 0xe2c6be4eaf8f46 0x6843d94eb1871e 0x1e8c7124eb3832e) (w 0x15dc3578eae9d6b 0xbf431b4eb78aea 0x3ada75cc6af05de 0x15cc37b4eb79afa))) (q (q (w 0x3473c46f79cea 0x3acc63887b49cf3 0x3ace115831a98e3 0x372275dc603111d) (w 0x352e6be8c611a96 0x3af66b3862d06c5 0x382a0c9c1931005 0x397c3554e0b86f2)) (q (w 0x1fa40da88a29d7f 0x68c0ce87da9d83 0x340e0d18d029d87 0x3ad60068d7d1d69) (w 0x3400580071081 0x6740cb87ce9d8b 0x23cc74d4d0b9a16 0x1f7427888be9d37))))) (q (q (q (q (w 0x3b1646a8ec49d8f 0x37d2764c3351809 0x37246ea4df58562 0xec40be8eb29d97) (w 0x3ace19b86af0766 0x379a766c3d30b8d 0x6cc3d94de78f8e 0x37d20d6c1ad0f9e)) (q (w 0x9b45b74ecf871e 0x14dc4604ed1985a 0x1fbc278890c9da7 0x372e6e588ae9dab) (w 0x15ec694857319a9 0x1f745e88aa299ab 0x1ff42a188c09daf 0x3b6e1588e9a9db3))) (q (q (w 0x3b7615981c519d1 0x8ac11b8b9f1a41 0x24725cfc33703e2 0x15fc2c08ec708b2) (w 0x6846b14edf8af6 0x1ed40ce87b09ac7 0x180c74d4d639ac6 0x1ff2771cdcd1dc3)) (q (w 0x201a772c7dd0352 0x180c773c7e90352 0x4bc1b04ee59dca 0x5a425980e69dd3) (w 0x324c3d144b382c6 0x3bb63d1894a9dd7 0x276462385db0a01 0x26dc48f4c479ba6)))) (q (q (q (w 0x19e442f4eef97f6 0xde45e54ef18d62 0x225409388de9de7 0x21460e288509deb) (w 0x3bde07f810503c5 0xd4e0f8867906a5 0x1c1e3d180070e0d 0x360600580071b01)) (q (w 0x19444ec84c70c69 0x1d061c787409df3 0xec23f9c6510fe5 0x85e18b82170456) (w 0xe3c2fc86610e81 0xc6c1158d7e9df7 0xdf441e8cff0632 0x1c1e19b87069dfb))) (q (q (w 0x133601884cd1521 0xeca15ac2730569 0x247c4004eff871a 0x201474c4f01958a) (w 0x1fa427488c89d33 0x1f6427488829e07 0x1f3c27487fe9e0b 0x23dc1098c9c9e0f)) (q (w 0x1cc630087309e13 0x2ac058840b0081 0x2ae13c8e008083 0x3042058c66f1a39) (w 0xc0c69a440b8cd6 0x91e09b82469823 0xe5268ec2b31db5 0x19ac7104395870e))))))) (q (q (q (q (q (q (w 0x11ae2d8846a9a6b 0x222700c1f51df5 0x34c6bc40898372 0x36ee0f88dba9af3) (w 0x17f26f7c6731bdd 0xf2453745fd848e 0x29be2d38b508793 0x1b020f3c5a703cd)) (q (w 0x67c03b46c18b62 0x2d463348ef880ef 0x31e23f9c6690fe5 0x65c0214c798cee) (w 0x348619c8d208087 0x38ea256ca0d0959 0x6940314e21941a 0x167c338863480c7))) (q (q (w 0x365e33a8d969c77 0x2a22565c6751595 0x15c44b04a898386 0x1d8633c876092c3) (w 0xf2267ac67919e9 0xccc6c343c9880e 0x2a7e0cb8a9e880f 0x2e7a573c1af15cd)) (q (w 0x3ec0ef4b9f8cde 0x19e47844d878202 0x23246c28a709db7 0x136a77cc7e9120a) (w 0x1eca26dcb61005a 0x372277dc7c30a72 0x1e8c765426d84da 0x310e08f8c429d97)))) (q (q (q (w 0x3c263dd81b30fb1 0x3bf26f6c3331bd9 0xdf441e867b0e0e 0x3c2e36483508e0f) (w 0x2c6a786c6071165 0x152c5104b1b8276 0x3c460778ac49e1f 0xd72789c3710ec5)) (q (w 0x2c6428243118622 0x141654384670b2e 0x1f8258cc3791be9 0x37d640e87c30332) (w 0x1f4278ac1990f65 0x6444034ac7958e 0x6445624f17904a 0x2b1c0c88f149e33))) (q (q (w 0x340ee80b09e2b 0x2e7c77580070016 0x19bc506867d06ee 0x34825cfc26f0672) (w 0x348633781f1046e 0x8e2cb8a570045 0x32fa52bc2771acd 0x1c005800d03ba)) (q (w 0x26ca78ecd7d1e37 0x3c3e2d883cf1e1e 0x5c2786cf0d11c9 0xb4c0f04171823a) (w 0x19e41078d589e3f 0x220c27388869e43 0x23fc30388ba9107 0x3c965a78f23921e))))) (q (q (q (q (w 0x201a793c0d3020d 0x3ca63f488251e22 0x2302795ccf5159d 0x207a796c9010c0e) (w 0x64e63887c50326 0x31c64648f29111d 0x2712794c5370afd 0x3c5c3f449c5871a)) (q (w 0x70c14e88e69e5f 0x644401429d837e 0x3cce29b88d69e63 0x306a79ac245051d) (w 0x1c6c4c6835115f6 0x39160f88e449e6f 0x23026f5c6011bd5 0x2b3a79cc9070c06))) (q (q (w 0xcdc1a94f3b8c0a 0xdc408d835086a7 0x1fac0c888089e7b 0x3d0630188b29e7f) (w 0x3592439c33310e5 0x1e8c31b4d658a7a 0x1d043548d7d0b5e 0x1fc40d287b49e87)) (q (w 0x32e2563cf15158e 0xac43e98e990322 0x8fc1a74f15958e 0x3b5c40c4f4586ca) (w 0x232427388e69e8f 0x5c45314f49920a 0x3d2e19b8cae82e3 0x2a4a441c8831125)))) (q (q (q (w 0xa141ae41a18342 0x90c6e44f4d862e 0x3d466bf8f4c9e9f 0x1fa270cc08b1c31) (w 0x77c6b34f5381de 0xa3c13580409eab 0x3b0c681881684d7 0x3b0e0d987bc9a07)) (q (w 0x3d5e43f81b50fb1 0x2a527acc6010fcd 0x29ee16a867514f6 0x38ca398c7310e71) (w 0x1d425bdc53716f6 0xb4c0ef4f5b8a72 0x1cea7aec36106be 0x1f6a39dc13d025e))) (q (q (w 0x9443c04f5f9d86 0x3d8623f86388f03 0x3d8e12782d306c5 0x1da439789250c29) (w 0x184c49346158ee2 0x184e30a85830c2e 0x23dc0f481ed0691 0x249e2ab85288c2b)) (q (w 0x2f327b2c3871eb9 0x22c25e6c67505ae 0x2dea7b3c8d70c0e 0x181c4404f6986da) (w 0x10c420f488d911a 0x3db6100828c9ed7 0x2bd2611cc231eb9 0xbcc62c4af581b6)))))) (q (q (q (q (q (w 0x3d761b8898098b3 0x3dbe06b80d90c79 0x6de0db81b50f61 0xd427b8c84b0acd) (w 0x1cb439083a31282 0x3dce0cd87dc9283 0xa4414982331e9d 0x136e00284da9e9f)) (q (w 0x2c761e285f71639 0x3d827bac24d06c5 0x4fc24146578cae 0x3d862448a468907) (w 0x20643fe8f3d1101 0x206e608881a9eef 0x1ec27bccd8d0be1 0x40c04641ab8356))) (q (q (w 0x299c2438108811b 0x42627989b317be 0x1f72243c1a70fc9 0x6c43d94f7b89da) (w 0x6ac3e74f7d834e 0x1f240d887e88357 0x3d560f58f549eff 0x7a60ee81e91ab1)) (q (w 0x3e061ba86410f35 0x1ca7aac1e31ea9 0x3e0e05680b304e2 0x1b8a4d0cc8d1341) (w 0x164a646c651192e 0x50439c4c978386 0xd1c1da4f85827a 0xcac3f44347876e)))) (q (q (q (w 0x3e2651c81889f0f 0x219a0d5cf7d0355 0x180c4034f7d94b6 0x3e3630189069f17) (w 0x1d647c7c1270a21 0xdb45984f91923e 0x1f8c6f2881e9663 0xe247184d639ac6)) (q (w 0x3e4e0ce87e89bcb 0x3e5640e81951001 0x1fec3ed8191102d 0x3e660cd87ce9f2f) (w 0xe9a642cc851135 0xcac63b47578eae 0x276e33989da9f37 0x22fc7cec3310fb9))) (q (q (w 0x256c3ac8b0c9f3f 0x37fc07689189f43 0x35262d58d489bff 0x159e1e283c70acd) (w 0x6dc3f181b10f89 0x167c21e8f70836f 0x1b9c5934f719716 0x66c3d846e788b6)) (q (w 0x3e9623185969f47 0xb6a7b8cf711e45 0x276c7b84fa78916 0x180c45849db8ce6) (w 0x1c0c15c4f7191b2 0x18dc19e8fa68573 0x19cc59686910c6a 0xcfc53a8ce89f4f))))) (q (q (q (q (w 0x3e660ca8f9894eb 0x23627d4c2ab19d1 0x207a7d5c8b108b2 0x207a721c8d11c86) (w 0x37f6681889d1bfa 0x15a24d8c9b102e5 0x2e2c2cf843d16e2 0x3ebe30188e69f5b)) (q (w 0x3ece2b78fb19166 0xf145f04fb595be 0x3c2e785877097c3 0x23627dbcfad1e45) (w 0x3e3c7b84fb98c06 0x11b476f8765131a 0x2e2c463869f1c76 0x3ed456f85770a62))) (q (q (w 0x24a27ddcf2313b6 0xa6c1d04fbd87fe 0x15dc6818fb48537 0x2272681cfbb15be) (w 0xae27afc1b71ebe 0x19cc3288be11f5a 0x17547914fb58ade 0x2b7c7da8b671f77)) (q (w 0x340c32887030d1a 0x3e927dac9db0ce6 0x16c47a14fa58396 0x3eda7dfc1f903e6) (w 0x3ede56f89db0ade 0x3f060c78e071ac5 0x11b45c44edf9dbe 0x3c8c7c78b8b0b3e)))) (q (q (q (w 0x3b7c3b2898d118e 0x276c33985311f62 0x276c1c885770ade 0x3ed47db8f711cca) (w 0x377c1a84b8995be 0xcf43a08d7c9dbf 0x19444ec8a9d1f4e 0xd2c3398fb51712)) (q (w 0x3a7444b4b8993b6 0x3e9e5f085089d3b 0x3c8a4a9c9531145 0x30a41d34fb59a1a) (w 0x2b7c2c28fa69f87 0x2d9a7d3cb890956 0x3e9c1c88fbf1f6a 0x340c5c489db0ce6))) (q (q (w 0x3a7422c8ec09a07 0x144222cc57f0afa 0x1b246ef8edf15f6 0x3a763b2898d0ee2) (w 0xff27d3c11f1e6d 0x1cf422b83d70b9e 0xe941d1829f0222 0x56407080e311ce)) (q (w 0x69c79b87270dbe 0x200c472889d023e 0x22ac42188b30fc6 0x13e426f867311c2) (w 0x3a72070c3650ca2 0x19cc070845916ca 0x3861b2865109be 0x1ec050803700c5)))))))) (q (q (q (q (q (q (q (w 0x6fc14e87c508ba 0x22ac47083b7031e 0xde47388b31086 0x27c476f8afb1f1d) (w 0x64472186e90e3a 0x22cc5678037103e 0x3e9c36f86cf023e 0x3b471640379006)) (q (w 0x207c437823f00ea 0x15dc67b85ed1a6e 0x2f743f980370d62 0x47c10d833f1ba6) (w 0x19cc3f188031bb2 0x15fa01bc6510e82 0x1ac42bb8d0b1d3a 0x19cc070838b006e))) (q (q (w 0xd9432884f909be 0x108421e84311ece 0x14c47d68569191e 0x276c32884f90956) (w 0x2d9a01bcb891a06 0x13ec01b85651a92 0xde4ed8b891a06 0x3e643e881a70fe1)) (q (w 0x6443ee40639f2e 0x47469d407b8ffa 0x202c413887b0143 0x2d6440c40e18fda) (w 0x2e4c5fe40e38ffa 0xa761088c488223 0xa7e10981051529 0x2f5402e813303bd)))) (q (q (q (w 0x3d5c443405d9b2a 0xff61028e5887af 0x10861f282110b91 0x257c09981df06b9) (w 0x172088cb930222 0x91c005429f853e 0xa541b28cb6848f 0x10c44f444578746)) (q (w 0x3b43f44459887a 0xecc53f8a808b9f 0x12ac57146cf876a 0x12c46c746df894a) (w 0x180c451473d894a 0x22ae75d88809087 0x7042cb48e1806e 0x15bc4c1459788c6))) (q (q (w 0x2a064ed8fad14ff 0xe9a243c4871009 0x5d46cd445788ae 0x1c9c3968915130a) (w 0x104403a84df1f86 0x8d423487470526 0x1e8c156822b046e 0xf8c14a8119059e)) (q (w 0x44465b836106ba 0x352a088c387049e 0x167c4948df70bb2 0x399211ac67307c2) (w 0x158429885fd0222 0x2b7c41e8b670aee 0x276c7db88e1070e 0x17f411a8a068223))))) (q (q (q (q (w 0x20f45b38111172a 0x23847db838715be 0x203c6ea411193b6 0x35e426c423586fa) (w 0x8d42848aed0916 0xdf4339865706be 0xacc1588e74846b 0x10f423280ae89b3)) (q (w 0x52c02985ed00ae 0x2f841be8b871b1a 0x18b42f18dd6815f 0x10c421e85e88297) (w 0x2ba284cb710ad2 0x3d0c26c8cff0472 0x2a0c316814b039e 0x19cc11a82cf05b2))) (q (q (w 0x2f842bb837d107a 0x444540856f0a12 0x2be56f89db11c2 0x32dc16782ab0f45) (w 0xdf441e824f1baa 0x37dc2f18e3c846b 0x396c1d98a8305b3 0xd226cc37d1baa)) (q (w 0x130c26884110462 0x52c589869f0c6a 0x7145c384690136 0x2a0c1f1803d02ba) (w 0x1364167895f0f46 0x15942bb856f0ce6 0xdf45ca883d16ce 0x2b7c05785fd046a)))) (q (q (q (w 0xf64ed88e10222 0x3bb204dc23317b9 0x130c74240af9afa 0x17b437b8357153a) (w 0x1a941c083850862 0x19cc25c8c8f0ad2 0x4462bb856f0ca2 0x2f8408884ab0571)) (q (w 0x17bc2d58adf0ade 0x194447086731502 0x35f2088c9db007a 0x17bc2fc85e31986) (w 0x2d9c3288e3f07be 0x15845eb8387107a 0xf408885650ac6 0x206201ec9db11c2))) (q (q (w 0x25fa088c8971406 0xe145e5414b86ca 0x2a541038a7a87c7 0xbc12986f71dee) (w 0x10f421884590bda 0x39ec2848fad0ad2 0xf41f1873d0972 0xbe2bb856f13b6)) (q (w 0x2a5410382d90691 0x1746ca81051b2e 0x238456f802f070e 0x81e01e89db0ce6) (w 0x1746f681050e0d 0x1ac40178e5b053e 0xdf46ea8ef3049e 0x19cc10388e105aa)))))) (q (q (q (q (q (w 0x2e02017c03d13b6 0x2d9c27a83df177a 0x222c32885651d1a 0x283c4f6839680bb) (w 0x12ac5f384c3191e 0x15bc5f08fad0572 0x19cc445805d15be 0xbc328803d006e)) (q (w 0x131c18c405d93b6 0x363c1f18dc313b2 0x1944339806505aa 0x2d444b48ef680cb) (w 0x2b3c5c08d530556 0x336c731838b071e 0xce459684f5087a 0x1944032888b00ba))) (q (q (w 0xdc4ed803d005e 0x2b8c36f83e8805f 0x294c45f4037805e 0x359451a8794807b) (w 0x30d46bd8b9a80bb 0xd4451a872280cb 0x11342218ae8840f 0x5d42248580853f)) (q (w 0x1d7c4c686ef0eca 0x77a14fc29f0a26 0x19ec18e8b3501fe 0xc7c15e8a1e85b3) (w 0xd261078c81063a 0x393c6bf8cc30631 0x804662831a87bf 0xa414943df87be)))) (q (q (q (w 0xf8e169831303c2 0xda1f4c0291b41 0xa3c56740378a8e 0x11a62b88c1888b3) (w 0x12ae435881b1025 0x3aba261c37113d5 0x13463348a210caa 0x38ba26cc9b70981)) (q (w 0x3c4c44045098cd2 0x23043fe88190fba 0x17be4c88c1a8bb3 0x17f6357858d0d21) (w 0x195e19f833d195d 0x2304458847301c5 0x247c6f040e3915e 0x1e40bb46df82e6))) (q (q (w 0x1c1e1278f788def 0x192014c02909b5 0xbe41a040658a9a 0x1cf64c3858289b7) (w 0x1d1e4ad89171761 0x1a42407c2951e55 0x35ca40dc3351a5a 0x37ec407486b8552)) (q (w 0xa9c6b9480f874a 0x238613c816a9117 0x41a4b4c2331c89 0x1cca4dbc0030012) (w 0x284a24fc49f0176 0x2ec0b947338e7a 0x22f205dc0eb022a 0x2b2075c9030c06))))) (q (q (q (q (w 0x504618415f82be 0x276e21c85ec8e7b 0x59250fc0091aad 0x29320b2c067025a) (w 0x29ee5678a35849e 0x363a540cbfb1135 0x3441b14adf88da 0xfa40834ae385a6)) (q (w 0x2bee33c85c895d3 0x35fc1468e490525 0x29c259ac24d0626 0x26f65318641137a) (w 0x2a5a8c6710b91 0x29361268cd1149a 0x2bea56fc63f15bd 0x2e4c3834b65841e))) (q (q (w 0x1c1e2b6857119c2 0x2bde357821315ed 0x26d41858cc70981 0x23925b8c6af0d86) (w 0x1abc1e983db0b8e 0x2e2608d870c970f 0x26bc25f4b93857e 0x2f5e23985149797)) (q (w 0x1a445f3c2f50d55 0x1a425fec6af0cbe 0x3066357865f1c7a 0x35a23acc7590a29) (w 0x1fa2618c00b000e 0x330c5dc4c498646 0x2fc63358bf0991f 0x1512663c2bf111d)))) (q (q (q (w 0x211a275c4eb0e6e 0x2b3a2a2c11d0eb2 0x3c443347378526 0x141f348478fb6) (w 0x30a66148f7c9a07 0x39ca696c19b1cd9 0xafc1854d498cd2 0x7042cb8e349aaf)) (q (w 0x15840de85929acb 0x3636004841e9ad3 0xaf408c8b370c45 0x2cde3368b688c47) (w 0x120e1e8854f0905 0x153e78086df1109 0x1b7e2f4842f1625 0x26a25b4c66f1d91))) (q (q (w 0x1a426c7c0ed0336 0x15c46b24d959986 0x365e0cd8dfe9acb 0x366e19d820119ed) (w 0x21642e3829d07cd 0x8b41198e631e46 0x349c1e386af0476 0x173445c4da18ade)) (q (w 0x66c27685c7159e 0x29c3ee83e70522 0xedc11e88970072 0x399201cc819115e) (w 0x1abc01c80a7855a 0xf1c2b888bb0b1e 0x36842b788bf1a4e 0x21a4141894c8073))))))) (q (q (q (q (q (q (w 0x243c1028209159e 0x8ac1db88971ee6 0x15c401c881903fa 0x15bc45788bb0b1e) (w 0x3e7444b40399b42 0x22fc2c780a7076e 0xe66d08d270072 0x8dc1db8f9f112d)) (q (w 0x29e2c78da10072 0x1bac4928f7b0d0d 0x33dc03a886917c6 0x29c73188590522) (w 0x8dc1db88971ee6 0x368401c85cb0462 0x15c440c88af0b1e 0x115a01cc56f117e))) (q (q (w 0x1c9c44080a7849e 0x37c44d8814f024e 0x83c4348e9701ee 0x2e9211ec1fd1e46) (w 0x83c4e78aaf1a06 0x22bc07480f710d2 0x2c0c1ff85c28507 0xf9c01689488b9b)) (q (w 0x2ee24a6c5c107fe 0x338e6718dcd06f2 0x338c44b8f730479 0x93c4a685c7139e) (w 0x2064457856d1162 0x398c42c858f0ae2 0x15bc68f85cd0b3e 0x285a11ecf230d5e)))) (q (q (q (w 0x7f44348e9f057e 0x253645e85c7139e 0x2e943c48e9f10d1 0x130400280310e9e) (w 0xf4c2e083ff07ce 0x8f44408283129a 0x166c2cf88bd08e6 0x22c43578d1f0b9a)) (q (w 0x15c440c88af0ada 0x398c42c8f230ade 0x1bbc5a987dc847b 0x11cc01e861f0f1e) (w 0x220445e8bdf024e 0x1b7c4f48b6f0b36 0x1efc2338439085e 0xe41028cf1155e))) (q (q (w 0x398c7918859047a 0x15b445888b70d5e 0x15bc2b88819115e 0x83c6f888688073) (w 0x72c1db423d83fa 0x156434f8a208507 0x15bc2b686af1716 0x3bc3ee45c18b3e)) (q (w 0x285e74b8896929b 0x1f745a5c4ed1695 0x3ae4102800a99c7 0x1c1c02d8da71496) (w 0x15b42cf8c2d18c2 0xe1c1ae4707849e 0x26f4460891b057a 0x298c3aa87190656))))) (q (q (q (q (w 0xabc44b4d0381de 0x5dc5a3819b0f7e 0x27dc1078075051a 0x2cbc3fe8d0310d2) (w 0x3bc53187550dde 0x1c1c45e87dd08e6 0x15b445888b7049e 0x22fc2b88819115e)) (q (w 0x398c42c8f230ade 0x3e3c0c78e229a07 0x1d4c3ae817317f6 0x368623981270d8e) (w 0x8fc2cd8e1f0525 0xc2c1aa862503fa 0x368438b87210f1a 0x22c40938473057e))) (q (q (w 0x15bc45780f70ada 0x34426f0c5711032 0x34463578d591c3e 0x22bc45f8a3f0479) (w 0x37de2b888190ade 0x37ee25e8e231f1d 0x241aa823f18c1 0x11b431e8c7d057a)) (q (w 0x1c740b9818f1bf6 0x1c4c36387530eba 0x167c6888df70e2e 0x21a407b8de1117a) (w 0xe42b788af0d5e 0x49c73188591e46 0x15c440c8d031102 0x37326fbc56d1162)))) (q (q (q (w 0x244c72085e3198a 0x14c420986ab0d4e 0x37ee0938f8f0a2a 0x37ec3ad89b519c5) (w 0x18fc01e82bd1b56 0x36843c6861f0c4a 0x15c440c88bf0d5e 0x22f4239859b041e)) (q (w 0x22c42b788af0b3e 0x83c688894d0ada 0x216468188811bee 0x22bc01c8e631e46) (w 0xe62b888190ade 0x108c20c86f50481 0x3e3c28a825b009e 0x1b243ae835506a2))) (q (q (w 0x49c312878f0f1a 0xa4c1f480968483 0x370c122886b136e 0x1066357831d1b56) (w 0xaf420c82bf10d1 0x11cc40c859b0482 0x106613e88af117a 0x162c36f8bfd1421)) (q (w 0x37244348de10b0e 0x140188267174a 0x172465f82930522 0x1abc20c8d0f1c3e) (w 0xe445888b70ae2 0x15bc45e88810ada 0xfc421183ba8833 0x14541aa80470936)))))) (q (q (q (q (q (w 0x5e465384c11f1e 0x1b1c3a9875d0e3a 0xafc18587170e26 0x7f4107886901ee) (w 0x220409388b50832 0x22f423985711032 0x15b4458856f115e 0x1a3c27f85dc8777)) (q (w 0x243a1f8c6af0d22 0xeee73288bb0776 0x3c8a20cc6510e81 0x9a42f5449b8b3e) (w 0xa9c73246f584ee 0x126c37a83b48e83 0x14f457546f58e82 0x1ba415e88c106e2))) (q (q (w 0x2bcc3868c8d0ffa 0x63c2c4858d0392 0x1abc19c88690dea 0x49c01c856f115e) (w 0x22c42b888191102 0x1bd61dd831f0ada 0xd94671c6e31181 0x1f72681c3a31762)) (q (w 0x15843fe4d0f9546 0x2ec4681836b1182 0x343c48a87270746 0x33ec4f74d03863e) (w 0x3c8c0fe8859048a 0x1bac3618df11cc6 0x343e1228e6099f7 0x1bd444b8f731a05)))) (q (q (q (w 0x49c01c856f115e 0x22c42b888191102 0x340a37ac3bb0ada 0xcf46e64d038336) (w 0x1f746818897067e 0xe42b788af0dea 0x15c440c8881024e 0x1bd61dd856d1162)) (q (w 0xa0a681cd6b0521 0x32341cd42838566 0xedc2c4858d0392 0x1abc1558d8b1b36) (w 0xeec01c8dcd1cca 0x167c5104c8d8dea 0x195428483f109fa 0x15bc2b686af03e2))) (q (q (w 0xfc637a83bb0072 0x2baa284c1c91dfd 0x1c747bb82bd069a 0x14f440c8881024e) (w 0x1ba476b434d8ffa 0x14242ec834d00f6 0xfc464684191182 0x15bc45788b10d5e)) (q (w 0x15b401c85711032 0x22ea1a6c6f50776 0x1c9c40743f1921e 0x365c5518869122a) (w 0xdb43ee84198336 0x22bc45d86511182 0x206444081270ade 0xeec2b688b10ae2))))) (q (q (q (q (w 0xfc41a688970dea 0xdb467145098072 0x16143ee841906ca 0x1abc1f885090d22) (w 0xe42b788af1176 0x15c440c8881024e 0x1bd41dd856d1162 0x2a8a1a6c34d112e)) (q (w 0x1d046e643bb8336 0xecc1da833f067a 0x2cbc3fe81c906f6 0x15bc457856d1162) (w 0xd3401c85711032 0x25345fd44198fba 0x3334332450989be 0x2c0c2e283c71b9a))) (q (q (w 0x3b322ecc2f90d5e 0x1d4c42c84c1047a 0x1e3c3c68e630e32 0x18fc2ec859b0c3e) (w 0x22bc45e831f0d5e 0x30ac08c83ba847b 0x398c15e889710b2 0x1e2431285d98832)) (q (w 0x1d543a7859b0dde 0x8f43468509175a 0x22f423987dd01de 0x22bc2b688b10d5e) (w 0xe42b888190ade 0x2c0211ec3f1069a 0xe41f8856f09fe 0x167c1f846f5847a)))) (q (q (q (w 0xeea4a6c23d101f 0x1cbc37783a31246 0x10641a049238336 0x15bc457830319f6) (w 0x373418f85711032 0x19541f8894d0b8a 0xe435786f50d1a 0x3640944419847a)) (q (w 0x21a416a8aa51c4a 0x25342e28dcd0832 0x8f437a868d0caa 0xe42b7856d0d5e) (w 0x142211ec3f1069a 0x22f220cc4731692 0x18fc2cd84191602 0x1a4c34784ff175a))) (q (q (w 0x22c435783f1047a 0x20642b788af0ada 0x243a11ec0390ae2 0x13f45f543f18bae) (w 0x10662b7856d0d5e 0x9241278e5d09a1 0x194c2b788b70ada 0x1bd620c86af0d22)) (q (w 0x1bd44b68a3718c1 0x10644ec834d0ada 0x106601c823d101e 0x1a442c28c0b14d5) (w 0xfc46e646f58d5e 0x22dc66686f50cbe 0x203e1278e6487e3 0x10ca487c34d0bd6)))))))))) (q (q (q (q (q (q (w 0x4a24a6c34d101e 0x2e5c2ff841f146e 0x15b41f8890f129a 0x22ec01c834d047a) (w 0x1bbc2ec8bf88253 0x14243ee875501de 0x2064357869109be 0x22c41a680390ae2)) (q (w 0x22bc20c88bd0ada 0xfc6094859b0ade 0x37341238add1c71 0x93c55f828d0cca) (w 0x398c3ae885901c6 0xfc431f861f0f1a 0x11cc1a688b70ae2 0x22c42b788af117a))) (q (q (w 0xe42eb859b0ada 0x8f420c8a330b76 0x2ed46e640e38252 0x38c37a89990cbe) (w 0x4a451985d50bae 0xd3401c88b70832 0x203c66140e3847a 0x66c14a81108253)) (q (w 0x1f7403a828d01de 0xce44fb820f112e 0x1512088c31f1032 0x1ff444b8413032a) (w 0x2ee41c18379141e 0x22f4239811110d2 0x398c79188590e0e 0x22dc0948dcd0492)))) (q (q (q (w 0x15bc457856d1162 0x8ec1a685711032 0xe611e803901c6 0x38e2b081c91339) (w 0x18e2094c6af1a2d 0x8f635782fd05de 0x3622123c2451d49 0x8d45dc434d866e)) (q (w 0xdf45da824f157e 0x3d441d8423594b2 0xfc65ec86af069a 0x1bda20cc1f906ee) (w 0x1ecc284c7cf01de 0x1a4a2ecc18f0396 0x2b3a37ac31b178e 0x10da42cca13014e))) (q (q (w 0xa9c65b4437814a 0x3ca2487c24306f2 0x136c349494d95c2 0x148c24744db8d1a) (w 0xd7c31e84a701b2 0x35c2167c2cf1d72 0xb7a291c27704e6 0x106c4f442df81b6)) (q (w 0x147c7b545f78bee 0x1de611387788a3f 0x129428e80d9091d 0x2d1409e80968a3b) (w 0x32ba4b6c28f143e 0xa624cec38306fe 0x3dc6538dbf0cfe 0x1e2c4da875f0e32))))) (q (q (q (q (w 0x226a56ec4730eb6 0x8cc755495592aa 0x160a570c3b50766 0x27345fd4aeb89d2) (w 0x1bc24e6c4e90b06 0x894009825f05d2 0x45c1d380bb022a 0x167c630422582ee)) (q (w 0x42627b810885d3 0x272227bcf9311cd 0x6543db46f18cf2 0x2d261078f229393) (w 0x2e5e09981370e71 0x3a6a5e3cc811e45 0xbd41468cc504de 0x2f1c1268b4917d7))) (q (q (w 0xa4c02b8c229817 0x2d241268c0b0006 0xc54188831c9817 0x33dc4878f4a8623) (w 0xb1c1698c991e4a 0xd82611c8f31692 0x1c9c48a8b270232 0xa345f58295074e)) (q (w 0x20940cf88bb063e 0x3d3c04787c9012a 0x23cc5e382c71692 0x228c60582d30e72) (w 0xc42047c24f1846 0x2d24047831517d6 0x8941d1408f849e 0x1ce47c28f74844b)))) (q (q (q (w 0x40604780fb0202 0x164149808b0575 0xc5648c83a28623 0xa4c1f480570e71) (w 0x24641d24beb811e 0xa541bb88a3032a 0x23cc5258b451862 0x201c08c882506ca)) (q (w 0x83439c8b9700ae 0x4041b18beb0402 0x4060478ae301d2 0x228c412819f12fd) (w 0xa5464c80930f92 0xa341f180750116 0x40416383130526 0x2b8c07488f306ca))) (q (q (w 0x15c1f14101811e 0xd841f1c3130526 0x23e047810106ba 0x23a080c19b0fd1) (w 0x305c60e408f849e 0x3fc08287389233 0x25fe239879081ff 0x22144aa8f951135)) (q (w 0x2364093888e92ab 0xd7c0fd852895c7 0x19a4357862b0c52 0x155c54c81ce83f7) (w 0x12f2314c6a50d3e 0x24944da86850c3a 0x3b43868d3b0dd6 0x2e7c1db462b89da)))))) (q (q (q (q (q (w 0x28254cc33917ca 0x264c79e4b9d973a 0x2e7e15f8df31327 0x10625f5cd7719f1) (w 0xde470444198666 0x302e5ec82a70486 0x12fc4d7c9af1b7d 0x13b4611c0f1182f)) (q (w 0x375c2f18dd4991b 0x2732313c6270c62 0x221c3ec889101e2 0x125c23d4631910a) (w 0x12fa23dc4bf0982 0x1440394497889e 0x5aa64cc0b3016a 0x2ae42324cb78952))) (q (q (w 0x2ae60de8a8c88cb 0x6ec56d8a1d15c1 0x3336097838706c2 0x338e3558abf1771) (w 0x338267cc3871dd1 0xab40458c671466 0x39fa67dca35049e 0x66c6064d1781ae)) (q (w 0x16c6a34d898646 0x32d61298cb49b43 0x2b3a0afc15d02bd 0x13645f14de1849e) (w 0x19bc48c4df381ee 0xf1c2068d9e9233 0xb5433789190bba 0xc4c4a4440d858e)))) (q (q (q (w 0xc3c3378f1f0056 0x246650886de8057 0x23164628bf911a1 0x26261d289891c65) (w 0x1ec2015c02b1cc9 0x2a0444c4d9f89d2 0x276e21789da9503 0x239a518c5751461)) (q (w 0x16747324df79e06 0x28ca6fdc02b0626 0x2cd46d384d307fa 0xac18982d50d62) (w 0x41c187866f141a 0xb4c6fd802b0006 0x39f41d2402b959e 0x13f4745430f9146))) (q (q (w 0xae731802a89fb 0x1176728845d11cd 0x1a600180690081 0xcec18d8db11c41) (w 0xb1c16a866f0f46 0x19bc6a04b358056 0x369e6058e649a83 0x2fd401885c710bd)) (q (w 0x364c0e78b950d5e 0xec477e822b046e 0xd3475983370766 0x1abc1be883d0f46) (w 0x23ba6c9cda7058e 0x23c2d58f210c02 0x398c56783f10556 0x35f46b343f18762))))) (q (q (q (q (w 0x36c41558f6c9b63 0xfc41ab8e65058e 0x17aa1f8cd931b4e 0x398c5618db1849e) (w 0xcdc3d18d7d0b5e 0xb1e6d382c707e2 0x19f419c8c931669 0x1abc6d38d93058e)) (q (w 0x10641008e78858f 0x94c6bc81ec87e3 0x324c73c8a0b06ee 0x106619c86af0cfa) (w 0x2ca420c820910bd 0x324c4ee83f10632 0xb1c05886af0cfa 0x398c41544198672))) (q (q (w 0x27741f88e649057 0xfc616386af062e 0x379a505c0d11ec5 0x23540cb88f308be) (w 0x287c0a48821055e 0x77412683630282 0x1c8c3d589851416 0xd941bd88050a86)) (q (w 0x2ca43578319062e 0x7e42d58acb0e6a 0x375c47e81f313ba 0x398c42e85b10b5e) (w 0x3d341d8445f91f6 0x238c731885d08be 0x106416386af07e2 0x23bc30088f287e3)))) (q (q (q (w 0x16b47318ac30ec2 0x10661f885ab03ee 0x2fac6e483a906b9 0x117e19b83331816) (w 0x2f222d6ce631585 0x106422f85ad06f2 0x17aa163c3f1058e 0xc5c6d582851466)) (q (w 0x196471e8ca105e6 0x39e21f8c6a90d5e 0x2ddc01744199a5e 0xc7c31f8798805f) (w 0x271c75b44198832 0x34a420c818f1f82 0x14c41f88661005e 0x20f41a686a90d5a))) (q (w 0x18d428b8a2087e3 0x33da20cc6af1096 0xcde1558201066e 0xea665783a91cf1) (w 0xea422fc60311e5 0xea445b838f0716 0xfc41c7838b066e 0x7e3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,156546838408199490898281799097936335093792),(17,557140120736047996191108112524),(18,13758685321),(19,7674741838959682371724),(20,74357867130350348140667015),(21,1121499123834839191),(23,16309264599),(27,4990042283833455952005137478377672),(28,15101321294),(30,1135043461780512846),(31,954875282531164297),(32,53198934889708114599313542),(33,2535548817783202240660741470543901),(38,1017924578943811722),(44,96768768655499),(46,37783396492986988307562525),(49,105563720744993),(50,599232802892935527474352808093),(52,53199119393185895252344971),(59,2398328957001978265617),(61,85767141728287),(67,1582191371073917348503010435743750),(68,999886538987937931),(70,8191322730618527293575),(71,102816619552880),(77,9335174031210347634857),(78,117659959279767),(80,10551947467966604615705),(83,11806758476516061282336),(85,16913375373),(87,76473745663674068514472104),(88,1121502422369714342),(93,708186330525489717430808944659),(95,2271877479334687806636249575604240),(101,8117414157133615882380),(110,69289822828910869351608530264234631194),(111,12987016787981905428497),(112,86447346507248549999083611),(113,1139534413736288413),(117,1982578),(127,968374535333167216),(128,61577013501983),(132,76473708689116732373803223),(134,1094475876803010707),(136,5050891975526987234980849873772622),(148,616563963369134864528970277043),(156,999920078253432971),(162,986391134678106271),(165,57124143269711187126960142),(166,981886983952629915),(167,3383607),(168,981886983818403975),(175,66800826086393288456257672),(178,66496823753066854013345931),(184,20106906138682654987015912187284865038),(201,1008893188419747873),(208,12987016787981636984849),(213,85771571175457),(214,85771571437601),(219,123154966519841),(233,80273610948643),(237,23757373539),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(243,33853944681719847509622818),(244,74962477654647042466726022),(245,95117554827398),(246,99515601338502),(253,9113795087926585417882),(255,10847144907794660253702),(257,792729753027223687),(259,309521584070553912365539541018),(266,74357461319984127709397126),(267,609136019684324926777099436206),(268,1035927981128999046),(270,10847144909444330348550),(274,239478555724302879372056982676053456799775627191435274),(282,9335043399330477555887),(286,1094497319091937461),(288,2332719768173730046861926101008415),(291,124257498947757),(298,1062973769357050028),(309,435807790716392139002450395270),(310,1067478468093370536),(319,37782289463144991374442527),(320,206716307021912),(321,1013416031379857553),(332,111829918476942290041921591),(333,11806425149670160793647),(334,1040428282691068039),(335,29319845736435318991872026),(336,93696068076206599713513494),(346,1067450430144184464),(347,105564995960976),(348,9187586568371545243848),(353,36272091640008663909163026),(354,11289920815357093109778),(355,1008928925031030967),(356,9076626847213997572243),(359,74357904041855642781573301),(364,64986515114354248252702858),(365,837769598330101906),(366,1089973376620331187),(367,1089987120515678387),(368,74357866968202067710476454),(371,114859759342597481028821024),(372,1094501717675163786),(386,11437499272096421175334),(391,96723363592960381469196320),(392,58034896476640604400697483),(394,19647258430245742634549270),(400,123617129618052973334986786),(411,1004408832058056873),(417,136352328261814),(419,623996740321928747607938826396),(420,40878446560143557045033308636093612058),(422,869298094457872553),(425,8929264569304701395113),(458,1139514620849135674),(468,4624941569227746626185997793460392),(476,12027736546106405347334),(477,10551929459065653248025),(478,2028466291749516073564784185065478),(479,69823878667341090608521391),(481,14794739153262386675778),(484,9298280544713001541833),(491,1008911882129981473),(495,4990037330560739407750472299528342),(497,56524034381555443589931159),(500,824254950485975175),(504,42041865988655076711563098405456519265),(506,869298093920854161),(510,9187586561222571843753),(514,29319698144468883111936022),(515,7121285486199667286183),(517,1121523315305357481),(518,623997043918447217419348238504),(522,869297544567840928),(524,9003105606939493245142),(528,9076838540038265757831),(533,1010270902270517682980363075634),(537,15168282794),(539,4624926718781908451817054773846159),(555,96720965439677298989531168),(556,96768432914478),(558,15033565265),(559,1876047),(562,67103352941433395009355933),(564,136904298651807),(565,1103484724587069579),(567,14942159955973048975366),(573,846853145309220564801958363154),(576,1121530463943147702),(577,626466576841461222170959274131),(579,125904550895649),(584,1089992620221554834),(587,12617969311018599497743),(589,1990883),(591,16617236399593237087901235419493253126),(595,1108019114164265138),(597,117659959279639),(598,623997044508990751046393823399),(601,56826155070416369027793036),(602,134702255218834),(605,12618090910408166268998),(609,309502843506551433487194472470),(611,119861331779735),(614,14564253847),(616,5050921699085469258634026959601832),(620,1292580927314640918),(621,75264709114048804917002408),(622,609135416291474911569611686038),(626,3579060206902842753046),(629,168796671290074395025922142542957067337753),(634,1121521666105204940),(635,123152818774047),(638,9335174032859279827128),(641,136354476007638),(642,74961702850856956573515920),(643,819754099772031030),(644,708148853788291758570403495953),(654,121510397894811),(655,121509659238538),(657,130304678682797),(659,8929066404873044705419),(662,990912328639266843),(671,122408351372412926619615298),(674,225331384312115152915699851293),(675,1026944424931451080),(676,1089994819580379341),(679,86446239720617418101612566),(680,1026942225773822109),(681,1139532766213939354),(682,138553633513674),(685,68917073752784907527233681),(691,1135030266232520905),(693,66801195268999683409158331),(715,8302034751047320461457),(718,96218408804491),(720,16577749207),(724,1544764912113598486),(736,9335147003015178477789),(738,1040455773703315625),(742,9076843046387410714833),(743,61576342396951),(744,13282160193960348811304),(745,13282196222757367775272),(748,5801326277998667512979586556354588),(750,128108541313192),(751,136355079848104),(759,11621863147636018077725),(762,1819515829424324652),(763,1139531116006826159),(765,112713499254954),(766,9187577550726460014753),(767,138554371571884),(772,1884207),(777,36574175444400737622622240),(778,74962477478983017499279494),(785,54105149440898290397438034),(787,9335165024010891698363),(788,76473302842732158605574288),(789,20106906128769766346185588702034739225),(791,1121529912039489715),(792,4908897787114623842608251532664864),(793,1004388484850630684),(801,13872496542212319518776),(805,5821668117791996939387748397580320),(806,2515308503280075497729613917339700),(807,1013430877135978650),(811,75264044855604722401665196),(817,6510223377),(818,1135041812513849524),(819,1135043461982617780),(857,14351864145614343323654),(858,111830250545370408986271794),(859,14499438098204019736582),(860,14499591230488700059682),(861,2312442300355490579888528234397714),(862,15089733908562725388294),(863,14499591248083033849922),(864,9335156016812308357286),(865,3449143),(866,3481969),(867,3514655),(868,3547451),(869,1292601819780579388),(870,135804921208999),(871,74960522106096257900740752),(872,3547409),(876,3514649),(877,3547417),(878,282270278373146871828672757766),(879,129757540466897),(880,3416349),(881,1139547611231649980),(882,3547421),(883,29319845682366284873023505),(886,9187573042176412975271),(887,3547423),(888,1040432131183337622),(889,14942313105852063088706),(890,616568497062278806529254023334),(891,10551893412126692392977),(892,16309272759),(895,10884029409635961733186),(896,247603725590029681966163705866),(897,136905708314840),(899,73450766964295201241653423),(900,3186995),(901,14315123807345938333762),(902,26296202859679909463449626),(903,80273610948675),(904,2892087),(906,16926990841650492131688462),(908,3547447),(909,3383611),(910,3416379),(913,14020088512500852293692),(914,711649014735487006),(919,3547457),(920,126453636219014),(921,240186966941167111731060932625),(922,1089970077414260850),(923,93469629595694),(924,80273610948720),(925,6899798441129537486876),(926,102816283877515),(928,12953460909),(929,1116972981198831736),(930,12618009843415447429145),(931,309512515282083774287235506190),(932,3383631),(934,2810177),(936,284755528881373903497283764246),(937,3514711),(939,1562784808583954464),(940,1292583126337929242),(942,3514715),(944,1044962122311065775),(945,26296350451642499535708185),(950,37782916796576829731733536),(951,3579064710499651502097),(956,2271889873848535090615370587144226),(959,1753174),(960,124259512213643),(961,69823509818040105039192202),(962,1135030266030686301),(963,3383667),(964,3416435),(965,3449203),(968,10588976081698453446681),(969,1139547611231740086),(970,11585118278274758623261),(972,36574286124867380446691360),(973,37783211921949166198521888),(976,1013416029702013078),(977,1026919683100868776),(979,3416445),(980,86441553801713006451875865),(983,309520072027714081350872203293),(987,11806208973589243494429),(1001,98967590600728),(1007,117651435413527),(1017,9335174031210347692199),(1031,1532075),(1037,9187586552975228051622),(1045,95667310641286),(1047,819735405792378934),(1049,837749804301860922),(1050,864771402066083904),(1051,4464634531228745654297),(1053,80273610948686),(1054,16980418748),(1056,981864992377716826),(1057,12885549120),(1058,1008886590141939808),(1059,864791189852258327),(1061,1108019114164330709),(1063,1022417731398590602),(1064,106114483200145),(1065,1135006073687965820),(1068,11806758416042317578257),(1071,1884334),(1072,1425487),(1073,76168193357941247314985006),(1077,96218878623889),(1081,869295345544462493),(1089,9150593984536695742522),(1093,106114617548966),(1094,15436562490),(1109,1523770),(1122,4543799557756877142689200296312854),(1123,1294366),(1136,71636972226331059042861204),(1140,846824135148410040490903928854),(1147,9076626847211648532614),(1159,106115422871725),(1160,66527970205753),(1161,139102986518701),(1162,3383583),(1163,2629919),(1164,1135031365542748332),(1165,11437373169657520209951),(1166,136354475147353),(1167,10551947470165694996502),(1168,1292568830941724704),(1169,1072112597870639041122626953241),(1170,3449209),(1171,9335052420824926757018),(1172,133606233923782),(1173,26599578134303431016497166),(1174,36574286124865180886564896),(1175,12986944725439260139551),(1176,2892063),(1177,1967611635298214669523208527618065),(1178,13909362977973501091862),(1179,13872496542762008059929),(1180,309517654212968340240143351840),(1181,2892091),(1182,1107986125593845910),(1183,123159664599129),(1184,8681480432176133911903036615426074),(1185,74962477654648147347570886),(1186,1026940026280878283),(1187,309521584070549424160954171448),(1188,102816082608270),(1189,1139547611231699122),(1190,309520072655047512639608127520),(1191,981870488190722141),(1192,86441553801713007995387935),(1193,864776897878794299),(1194,792347518684199853932508037176),(1195,770202401591640094),(1196,12987016787981636935697),(1197,10551947470165694996494),(1198,7121262966551994310710),(1199,1094477525801844870),(1200,1013406134097330321),(1201,282280554095039643588122443794),(1202,11437526296992653131814),(1203,9298276040561604960416),(1204,74357866968201517551968425),(1205,10551974489564368805902),(1206,56523776109121263360934022),(1207,2629947),(1208,1445688469694595114),(1209,309514328670813196232205615135),(1210,1013416029701980302),(1211,134706416558269),(1212,8154325639884241059904),(1213,8412728728488691105946),(1214,9335174032860487762098),(1215,86744892187379471762055193),(1216,309521584070576447957808676896),(1217,15503966423),(1218,3514721),(1219,2892097),(1220,309520072249192106574746091552),(1221,309521584070549411513952870417),(1222,3383643),(1223,29319845736440270149648410),(1224,2842939),(1225,10588994080701652656157),(1226,76171477310752275358351477),(1227,36574286156395326617550880),(1228,1139536065151606984),(1229,1135037412252590240),(1230,68915745429563624255717533),(1231,1040432131049119914),(1232,601708682971479263127449272524),(1233,29319845722916825407553568),(1234,309521584070535900715876286496),(1235,2629943),(1236,19647073926779507122053142),(1237,8191322730618527391891),(1238,1414228693312036890),(1239,12654984380961251581974),(1240,16926990787607296603275286),(1241,16980418780),(1242,3449175),(1243,117658348609675),(1244,26599578080260235488083990),(1245,3383639),(1246,309521584070549423609117614102),(1247,2547999),(1248,1292563332980850710),(1249,10588949044705714552854),(1250,869290946961080477),(1251,1139516820342284448),(1252,11806208973589243486237),(1253,309519768837001462063827255318),(1254,284755528844462396549617623062),(1255,1044962120432017583),(1256,2089306092920087586909012038434833),(1257,12885827648),(1258,1572928),(1259,8191142586633432547467),(1260,1139547611231617208),(1261,14027432106),(1263,1108019114365698226),(1264,842260551895662682),(1265,102816149790886),(1266,8191142586083341156491),(1267,8191196638075298168971),(1268,129755929600175),(1269,18136064257745605194104854),(1270,1121529911972389045),(1271,133606502359210),(1272,3416411),(1273,2842967),(1274,1139547611231748312),(1275,1040432130981970062),(1276,26599578080260235488075790),(1277,15436333086),(1278,1134992872366907451),(1279,8929061886975671803965),(1280,12886327360),(1281,19647110820264355939139598),(1282,126456722743360),(1283,15436611648),(1284,76171477328801312108347602),(1286,136905708314808),(1287,13557538989),(1288,138554371612844),(1289,11806208971939372072977),(1290,2332704912893443004169322554933273),(1291,1116998272918601785),(1292,103366643761203),(1293,73753441132048326315131060),(1294,102816753819802),(1295,96768768565387),(1296,74357941011906633402073300),(1297,13872496542762679066649),(1298,9298275992726473170974),(1299,828762947891413043),(1300,4464580488031405129753),(1301,136343804387383),(1302,76472675437228434505547921),(1303,6863008486290155315225),(1304,990912328639144095),(1305,16242229475),(1306,102816082632846),(1307,15167873163),(1308,15167774859),(1309,96216797241383),(1310,102816149790862),(1311,66525688438839),(1312,139102985822269),(1313,7084261359569871495198),(1314,16712130787),(1315,8191345281055680061587),(1316,139104060407989),(1317,103915594293390),(1318,68915671611061580860604555),(1319,11585073225236054728730),(1320,96218878623886),(1321,1135040155125456974),(1322,1693481561116835896),(1323,1135037413393408170),(1324,1139544860908855483),(1325,136352327213111),(1326,74357424408490929508499590),(1327,8412728729038447386839),(1328,7084252354570109820987),(1329,103367622207080622914215958),(1330,864790646137094288),(1331,1026944424662982860),(1332,4990037331166419951307432337694870),(1333,1121521666642092236),(1334,136352328261805),(1335,33853944717761840547381292),(1336,13872496542762007986201),(1337,113643639274792352479641625),(1338,9187586552975899041952),(1339,96218408665227),(1340,549711876184927797274760921228),(1341,102815679758382),(1342,106115020226720),(1343,15503990999),(1344,846816881224440323224990384150),(1345,9150454358654328406176),(1346,76171514222288910174322900),(1347,9150598492536249622688),(1348,1013416029701955726),(1349,1094477526070542490),(1350,1013431976714641568),(1351,8043744272225300602907),(1352,119311374540934),(1353,12987016787981636993041),(1354,1094477526070509718),(1355,30831261152755906758393862),(1356,9298280515572252205216),(1357,1121523315976634537),(1358,1121531563521802409),(1359,3579078226246335963158),(1360,999919527894032538),(1361,10551929440923711389721),(1362,1094498968359362743),(1363,609135414889351201539526746259),(1364,1121530463204991160),(1365,309504657042854804172140847118),(1366,8302034753246612430993),(1367,1108012515953549478),(1368,1292566082363932698),(1369,1013431975707648145),(1370,139104597278893),(1371,11806479192865420607517),(1372,8302034753246343717021),(1373,1693488165703065688),(1374,1022428728394137754),(1375,134702725243050),(1376,29319698112917294823981078),(1378,10551803340134145040406),(1379,86871888756769),(1380,23576857725373137717116934),(1381,1099011914909311159),(1382,986376289995956366),(1383,1425454),(1384,1544765462205054998),(1385,102815746965565),(1386,1292563883072307222),(1387,16926990841650492131721238),(1388,26599578080272879938953242),(1389,1139516820946149533),(1390,859166961513258265664530341919),(1391,1094477526070108243),(1392,8412584595705812050080),(1393,981886980864598043),(1394,1589788262728417302),(1395,4612122915974116999197),(1396,64684283645937042425307282),(1397,12986944724889504055321),(1398,981871590655615111),(1399,1121523315305275561),(1400,1121520017039089872),(1401,10551929453568162258970),(1402,1108001519159402643),(1403,8523413698177427456135),(1404,9187586561773535568039),(1405,1040455772025577638),(1406,1121529913046130869),(1407,8043744298621432561863),(1408,1094502268303753416),(1409,9076843046387410714824),(1410,1139547611231781084),(1411,128108541313191),(1412,1711502556964552764),(1413,8523395679382683443335),(1414,12765561280205473407007),(1415,309519770017737215563648335942),(1416,3579060207452397232153),(1417,129757540466892),(1418,1697892797673570336),(1419,106114683740217),(1420,869297544030838929),(1421,986394433817034909),(1422,1139544861445988557),(1423,864777994169081871),(1424,16309346526),(1425,999887088878010507),(1426,36574286084320138514137113),(1427,10551893412126692425745),(1428,1004403884255756423),(1429,8412584591307564245127),(1430,1121530462130938039),(1431,10551947485558790660121),(1432,37783396411922745173434393),(1433,616568497505077240885111349426),(1435,616567287767542334172327215302),(1436,16711999710),(1437,1292583676697788442),(1438,284744042757759830836367278102),(1439,1121502422705299632),(1440,1135040712263958730),(1441,68916963058801972490772634),(1442,792729753094414482),(1443,36573216146123571549315086),(1444,12282355879),(1445,12618117929806504124441),(1446,849303339624973870246088081440),(1447,15503966391),(1448,1094501718212264102),(1449,10551929440373620023313),(1450,32946106614362808659296262),(1451,106115221422141),(1452,12765709898993713274909),(1453,135255031521441),(1454,9335169527061367455956),(1455,66498742345067554189582476),(1456,9076798001593969664135),(1457,12986944727638820380743),(1458,1040455772025577647),(1459,1139536064882999453),(1460,1139547609419407541),(1461,1121529913381937353),(1462,76171477315283916290687186),(1463,133606502359242),(1464,8539466439748039542110470267093014),(1465,1139544311891157173),(1466,11843327642267988451354),(1468,15503941847),(1469,37783211944481459865616416),(1470,37783211944482009621430304),(1471,1117028513717321907),(1472,837768498281513018),(1473,14905428604010761609222),(1474,1108012517094400166),(1475,574471886302310373981977960519),(1476,215419400557778545337688121373),(1477,1094504467327066330),(1478,8523395679932774531207),(1479,1089975025887764626),(1480,8929066404872709161106),(1481,284752505349182113926925770781),(1482,103366643654795),(1483,842259452384034928),(1484,106115422855322),(1485,73148535482366097423524041),(1486,37782289539703984942719001),(1487,37783174879836731571675161),(1488,133606166716575),(1489,74357498236005666428141736),(1490,74357866968201516813566098),(1491,837769598330101899),(1492,1441253589946597408),(1493,8523395679932774801543),(1494,9076843046387410739414),(1495,1139541013155184840),(1496,11806479192865622130720),(1497,11806479192865622065184),(1498,139102986395821),(1499,14462706746241732370438),(1500,8929070911221921120426),(1501,9150679562278284099782),(1502,1121529912375042229),(1503,73450729886136926427553966),(1504,139102986281117),(1505,1121520016703463627),(1506,309514329630174497402702397472),(1507,101167352111254),(1509,1400667868462891030),(1510,1094498968963309715),(1511,86441553675610017862246425),(1512,837756402579128347),(1513,123159866687693),(1514,1094478076094898330),(1515,12765664862997775466522),(1516,869297544769167533),(1517,76171477328801312108085426),(1518,9335174031210347692209),(1519,76473708765682324488224968),(1520,1008927827197239452),(1521,10551929453568162258958),(1522,1121502422705299616),(1523,1139544860908789941),(1524,9187586567821520969938),(1526,869298093987979421),(1527,1094477525197996179),(1528,1121530463137759433),(1529,12987052816778589241376),(1530,98416425255046),(1531,9076843046385531363497),(1532,34760233285634986286137366),(1533,12618090910408166268950),(1534,9335174020214560587957),(1535,284753715345052483775252078606),(1536,8191178615430451511443),(1537,16712098014),(1538,9335174032858675609781),(1539,1139547609687883957),(1540,76473745596118427655340192),(1542,16926990841650492131713038),(1543,1139544311153000629),(1544,86867257516055),(1545,5111783788617652192057254613549216),(1546,1135041812513890484),(1547,284752808613717738307371589654),(1548,9335174027361587495093),(1549,12765561280206010277917),(1550,1121523865061097655),(1551,37783211921949165929889821),(1552,116009685147786),(1553,284752808613717738307371589657),(1554,6715331001493094449206),(1555,1116992769119412278),(1556,136352328237113),(1557,102816284008602),(1558,133606166577322),(1559,869290946491195534),(1560,8412526041763293757582),(1561,123615100291544634567647238),(1562,1026944424931295389),(1563,11806208973589042167833),(1564,8191340772507713495199),(1565,102816485294234),(1566,139102986313901),(1567,12214460470),(1568,1490998),(1569,29319808829438023770046493),(1570,819684821075894287),(1571,5132066198221340778491746876588201),(1572,61577013698615),(1573,29319808829436374502596625),(1574,284755528844466903999347687453),(1575,103366643802266),(1576,103366643802139),(1577,133606166700245),(1578,981904030141407378),(1579,8486322025257252274310),(1580,139102986346675),(1581,9076843046387410395305),(1582,1013412731167154318),(1583,1094478076094881962),(1584,124259445063818),(1585,128106460790951),(1586,869295894964723857),(1587,1040428282691272873),(1588,103366643761299),(1589,117659959222411),(1590,544755278406032920444406988938),(1591,10551947455322220896270),(1592,86446092146665936258990112),(1593,76472970805842434749694106),(1594,13651113095330338922551),(1595,4990044759108075033841701747089430),(1596,69823878784448976383066262),(1597,9298023808193931870364),(1598,74357904041848494076903570),(1599,9150454358654328373421),(1600,1040432681274695830),(1601,788210208669253766),(1602,981890278393331745),(1603,6272586602631016144947),(1604,9076838535089524097190),(1605,968361341193633816),(1606,299616249334424700353090347033),(1607,8929070911222122463402),(1608,1035914782559445025),(1609,135255299653752),(1610,1878064824006098994),(1611,8302034753247350628511),(1612,515044718053547161499015979144),(1613,1108012517093924999),(1614,9076626847212990881930),(1615,8191075032089131860107),(1616,1139516820879220912),(1617,837756402579406875),(1618,12987070831177165439005),(1619,12617969311018801094687),(1620,871585959133831136440144814112),(1621,26296202859679909463449614),(1622,8191142586633432514695),(1623,8412526042313250930856),(1624,3039585),(1625,702640713217220636),(1626,103366643671179),(1627,66498779342142890883367052),(1628,810742502202261534),(1629,864790096045736000),(1630,7084391984856363483200),(1631,9076838540038198575238),(1632,1108019114499686566),(1633,102816753819818),(1634,101716571013289),(1635,837732760126152755),(1636,76473487157030168680571050),(1637,995415378779332754),(1638,9335079428127496331421),(1639,139103388950701),(1640,842269349196808334),(1641,102816753770665),(1642,1117015309644677209),(1643,788217355763310608),(1644,869298094457921712),(1645,1139547611231781052),(1646,435806883542358030672054009992),(1647,869297544769216672),(1648,1017933375103950986),(1649,76473487305652255388516522),(1650,124258371461295),(1651,135255434240214),(1652,1121502421899878560),(1653,9003105606939358675099),(1654,1013432525933666450),(1655,8523413698176957669511),(1656,1026944424327389329),(1657,96768768532615),(1658,1040432681274704047),(1659,8228076619823022727334),(1660,1139513521471742109),(1661,8929206019210272383121),(1662,12987016787981905813536),(1663,1139516821147680944),(1664,8597223194668955984042),(1665,8412584591307429953678),(1666,1121523865061089449),(1667,8191345281055680061597),(1668,1139544860908757149),(1669,86871888371745),(1670,133606166700233),(1671,96218878451854),(1672,74961924229805188339589286),(1673,8043744303020015943879),(1674,609122721168231740982466625682),(1675,8043586647342552670351),(1676,9187528014429429596364),(1677,9187347846252058771629),(1678,869293696008462448),(1679,136355079921832),(1680,76171514204247570341306537),(1681,136354474958935),(1682,869295345141883040),(1683,14295900304),(1684,136354475982937),(1685,117654254461006),(1686,86441406191734919298015257),(1687,1139516820946280621),(1688,58337459954917691727519774),(1689,9187347845151808798750),(1690,1121529913381609641),(1691,128104850071694),(1692,1121529913046352050),(1693,10551785325185745502233),(1694,846779546430857363),(1695,6899834472126720589958),(1696,1121522216330772663),(1697,8412728727934975844506),(1698,68917073752784360993030304),(1699,119860794843274),(1700,76473745663672971553325268),(1701,981883686357368970),(1702,1876186),(1703,9187577528183787217063),(1704,9076892559591005741203),(1705,9187577528183787217046),(1706,7084252339176946802713),(1707,11437499272096353927190),(1708,9150693073077031731366),(1709,8191142586633432572043),(1710,6494042131852153766027),(1711,869295895300268189),(1712,6752296548333794738314),(1713,123155906691105),(1714,9335079445721628532881),(1715,138553633112234),(1716,9335065933273478979741),(1717,8412584591307564245134),(1718,1116991675178483832),(1719,846818694760842776950768074774),(1720,103366643810479),(1721,96768768712870),(1722,711653962940539014),(1723,68915893012529460567990440),(1724,103366643605651),(1725,8412728729038313152669),(1726,124806650757288),(1727,8412557571359201657000),(1728,1026919682631073959),(1729,8412526040113757872262),(1730,1135040155125457008),(1731,824252750724522122),(1732,2398324455051618361358),(1733,1121502422705234089),(1734,119860459298963),(1735,2398324453952576544793),(1736,842269348726972551),(1738,75264709168092000109895850),(1739,2398346975798534291481),(1740,9335169527061367193780),(1741,9187482952041386860713),(1742,1121531561172869304),(1743,648571678628700176),(1744,119860794843279),(1745,616568496471847874986648084646),(1746,9076626847213796155539),(1748,138553633153194),(1749,8523400165938068603055),(1750,1040432681274720431),(1751,124826055505240290765250582),(1752,129757540212911),(1753,73450766941771153106346118),(1754,1040437628540108969),(1755,126454441320478),(1756,8080516174183870578843),(1757,9298280542513239957673),(1758,1040437629345456297),(1759,11437499272096421175318),(1760,8375664084311025746090),(1761,1121521114201645228),(1762,925720),(1763,846779546028318867),(1764,1026919682631098536),(1765,122601586999374),(1766,98967590600782),(1767,981870484633411611),(1768,3039519),(1769,1139547611231748280),(1770,1139516821147631786),(1772,1008905284121591904),(1773,1008892088102420513),(1774,544755279439118145865691332752),(1775,711654509138894875),(1776,12550758446),(1777,963872585442344983),(1778,1121502422235349149),(1779,810742502202146832),(1780,12987052816778924785689),(1781,1035926881885814897),(1782,1139516820879220896),(1783,8966144560948835467414),(1784,11437373169657520111647),(1785,26297162157928485549760526),(1786,981871589849776161),(1787,123159664525401),(1788,8191075032088930541703),(1790,123158188507169),(1792,1139547061408506029),(1793,15033172015),(1794,15033811040),(1795,869298093920878737),(1797,869297544030847121),(1798,8744693534779314937998),(1799,6936696433977169379421),(1800,1013416029702013070),(1801,74355800923858063028699251),(1802,74962477654647044413112462),(1803,8191142586633432547473),(1804,96768768483467),(1805,124256626532491),(1806,1121502422235340957),(1807,8523413698179507732623),(1810,74357904041852894002430098),(1811,1292624905967648790),(1812,96768768655375),(1813,76169300342752747478810766),(1814,18136064199188363872485390),(1816,1121502422705283232),(1817,14020088509750865256508),(1819,9076892585982506090630),(1820,13557440685),(1821,134156727935186),(1824,1107989424464371878),(1827,9335079445721964486801),(1829,9298276025712023183453),(1830,13651113095329869389874),(1832,9664471121),(1833,1135040711994867791),(1834,112713499369645),(1835,16510656726),(1838,136904835449001),(1839,75264709168096400438378680),(1841,47),(1842,174),(1843,385048),(1844,8043428987816060264527),(1845,10551893420373096783894),(1847,824254950418817166),(1848,136904567415000),(1850,564566551271195428713596698780),(1851,12654858277971051143182),(1852,68916999794653686249390248),(1853,1139536614840287388),(1854,1134992875521056829),(1856,981870488190181403),(1857,9335079425928473149594),(1858,9335174031209878143154),(1859,1103507265045233832),(1860,981886983952621703),(1863,122601586933790),(1864,113643491624268673533354039),(1865,6973711525362110013470),(1866,8412719699296049758367),(1868,810742502202245148),(1869,98967590600816),(1871,111829881506892948957519927),(1872,41875144472763757057525538908229812372),(1873,1062973769558474926),(1875,1396214294466838550),(1876,9150679562278284140742),(1877,1026919682966642856),(1878,10551803340134145040398),(1880,1139535513248047272),(1882,609139949984645883962880000168),(1883,73450656261288018413158559),(1886,76171366634795281019125914),(1887,626472924587570515498925260984),(1888,105560633253921),(1889,7084198295981418356761),(1890,981883686357368922),(1891,136345952133198),(1893,76472970675220451356410024),(1895,1139516820207952017),(1896,133606166577325),(1897,1134960438653182030),(1898,1135043453861503065),(1900,1134992874514653262),(1901,8523224525001234464906),(1902,1121502421430018193),(1903,94906506713487256108621874),(1904,98967590600783),(1905,12081004712),(1906,10469777441),(1907,85769423953953),(1909,74355727118865170120900728),(1911,284753715345052498618726211606),(1912,14899667118),(1914,9298140900131283918875),(1915,1022435325195247754),(1916,113648325319814054893453368),(1917,8043483056850581823504),(1921,117655261159513),(1922,963872581348958266),(1923,963856088674541596),(1924,837748702038147105),(1925,1589803657770450970),(1926,15436873824),(1927,76473634983210179100418262),(1928,86441406101644783734988825),(1930,58337312421501896743944225),(1931,711654510547968025),(1932,10551803339584254976022),(1933,609136323207223068872374845608),(1934,74357461329000122922926248),(1935,842273747645841542),(1936,9150625516330956480680),(1937,230),(1938,1818807),(1939,963868737152409734),(1940,12987070831177367224352),(1942,16913318012),(1943,86871888494625),(1944,8264843959342521901081),(1945,8486484127351483146333),(1946,96768768712846),(1948,2064508),(1949,1425521),(1951,1089956879381307423),(1952,15033311328),(1954,1414234198319259698),(1955,86445059002895914815307808),(1956,1117015867252408409),(1961,61578489880599),(1962,138548264124550),(1964,15435964440),(1965,284755528844466903997535723542),(1966,2535600816706162261670368614023197),(1967,123158188392481),(1968,8191345281056015605907),(1970,76471457997153916479946886),(1972,309520072249192119219465445408),(1973,121510666264714),(1975,1108019114163789971),(1976,1785946),(1977,42885315829791),(1981,66526426882126),(1983,79172353925153),(1984,309521584070553915114117136413),(1985,515044717463179285298995609736),(1986,842260551895662704),(1987,66527970140215),(1988,8338928208405595373707),(1989,10469629980),(1990,16912449615),(1991,12765561280206010277919),(1992,27808651527885493341773846),(1997,4990044759108075033841701679734806),(2000,27808651491856696322809870),(2001,648554082684100624),(2002,8302034751047320739985),(2004,1121502421832769696),(2005,119853277724753),(2007,15033172047),(2008,1835104),(2009,14967038048),(2012,14630469711),(2013,16712016073),(2014,1094502268303712457),(2016,8265010643115799986209),(2017,11807033199941621514272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476105,get4 s2476105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c1c583370751 0x356439843a98b5e 0x340058d7d03ba 0x15e228bc6af000e) (w 0x328415781050c52 0xfc46f6831b02fa 0xccc357831718b2 0x1bbc0bb88c68b5b)) (q (w 0x1d472885810ee2 0x63c2d688f714ee 0x3a41648ca1055e 0x14c46f6831b02fa) (w 0xccc357831718b2 0x18a63a888d88b5b 0xd3428b8b490b59 0x17e41f883a90b5e))) (q (q (w 0x180c45f434d87e2 0xd361a683a9920a 0x335478889311949 0x65c2b988cd0fda) (w 0xfc646e8575104e 0x21cc69289c51ad9 0x335422d89328a2f 0x63c0e287cb0fda)) (q (w 0x23341f8880b0a2e 0x15d42b98827117e 0x1b9c45f43f191ba 0x6ec3e58827024e) (w 0x14dc28b818f038a 0x2434163889307e2 0x18741614517869a 0x310c5be80c70932)))) (q (q (q (w 0x22fa063c3710a6e 0x243429b8827053e 0xb1c449880b023e 0x12642bb8d288933) (w 0x32940638f0a8933 0x24341b883030932 0xb1c449880b023e 0x31c0d487ec818f)) (q (w 0x24341f885171016 0x31e1a682c71126 0x2447038e2b18c9 0x63c0d68d0b055e) (w 0x27143018dcc87e3 0x3a6c0c78d2510e6 0x34941f88873138a 0x37aa1f8cacf031e))) (q (q (w 0x35f474d84999e42 0x2b3c6928873138a 0x49c3738dcc8a2f 0x37322d6cde71972) (w 0xabc330ccaf08be 0x395c74a45ad8b5a 0x14dc35785ad0aee 0x16b619b8b8110a6)) (q (w 0x2022373c577115d 0x1cc615e82cb0f2a 0x23041658e531c49 0x20a42398aa71216) (w 0x142c3578f111886 0x20a23d5c4b903f2 0x1eac4068d5f0f52 0x15fc3b886ef0666))))) (q (q (q (q (w 0x2304093829e8f53 0x1ea446785771052 0x2f1a3d4c7ef1daa 0x1bbc199891f01d2) (w 0x231c3d5c57f0ee2 0x49c14f8ec6901b 0x31c40684f10fa2 0x37411e88ca901b)) (q (w 0xdc43b3846d1302 0x2a3c3ff857f131e 0x20342bb8d5f127e 0x376199850b018e) (w 0x1cc211ecdab1e45 0x357c11e82bd0d6a 0x1b243c388c70666 0x15fc3d587710eca))) (q (q (w 0xcdc3d480dd09ce 0xd3406383f10b5a 0x230206ec2c7159e 0x20a43e681270ede) (w 0x145c6af81c51daa 0x142c06e85370f0a 0xd341f885ad0666 0xb1c45582c7159e)) (q (w 0xa9c5a48d7281bb 0x8f61078d72838b 0xfc656781c501b9 0x359a28bc20f14ed) (w 0x3364519834d050a 0xbcc17782cb1aa6 0x1abc18d83191902 0x16b61998fb1038a)))) (q (q (q (w 0x265c52986031b09 0x3ec40638d291ca2 0xd5445540c78b96 0x4642c187710d92) (w 0xf2c038816b1ca2 0x397c2ea84df0a02 0x178c35480c7165a 0xc411f89cf15f6)) (q (w 0xb1c08389b715d2 0x7e41df8fb1038a 0xbc417982bd0592 0x5f40e78dab0596) (w 0x33d4157818f0b5a 0xccc791820f0d5e 0x159c028816a818f 0xd342ef851700ae))) (q (q (w 0x4144e7881b03da 0x31c2b984d30996 0xb2415782f1039e 0x83c67a8dab077e) (w 0x1abc2d6817d1e46 0xccc0fc81f11f62 0xecc1df8f22818f 0x7e419980c7076e)) (q (w 0xce46a08e78818f 0x35f424c80c7038a 0x7140638d251d36 0xce46498e78820b) (w 0x15cc76280dd0cfa 0x9f43578d25020a 0x3760638fb1038a 0xce464983371cf1)))))) (q (q (q (q (q (w 0x3b12082c6af0cfa 0x15cc08283f1066e 0x31c7d881c504fa 0x39e41d78cae820b) (w 0x71435783371cae 0x31e08280dd018e 0x26e115809b05c1 0x372206ec0c71cc9)) (q (w 0x2942082c22d143a 0x7161078cbf1936 0xb1e0e582af076d 0x13a4164c0f1097d) (w 0x90c32b83b085c3 0x2a62178c28f1aee 0x1a4a19bcbe506fa 0x8046bf434d94d6))) (q (q (w 0xefe18d831917b2 0x3e421f8c9931589 0x3a41f8449981de 0x19bc058831b057a) (w 0x39041d940b18672 0x187471943338666 0x27c43d383511f1e 0x256c09386e90e3a)) (q (w 0xe406e44cb8a6e 0x348420644d39e4a 0xce459f8217177e 0x8342038d82842f) (w 0xefc01583170402 0x19bc19c8a0d17b2 0xae015831a8403 0x277a1dfcf731031)))) (q (q (q (w 0x2a2c13481051afa 0xbd411682d50cea 0x19d418c831d17aa 0x24841dd410585aa) (w 0x10360fa8cc8880f 0x15fa28bc2111709 0xac18b45ad89ce 0x11f4639402b8cde)) (q (w 0x35e40c646b5878e 0x9b62d7826c8e63 0x1cea3d4c2f91505 0x19ac1fe473b8282) (w 0x108633b842087fb 0x10623d5c5731ec1 0x6447884419805e 0x20862bb8982901b))) (q (q (w 0x5922cbc5710b2d 0x15c455c41658372 0x21762ba8c3890a7 0x2c72439c5ab1e1d) (w 0x3c5403143cd879a 0x206e337881a9197 0x36c2167c6af059d 0x7bc03445238a46)) (q (w 0xf3e1e786b480d3 0xf7a35acf2f18e1 0x75c38043df8d5e 0x1c062b78d4483af) (w 0x32322d2c5a50ef1 0xd6c1f147798656 0x71633c81c486b7 0x29320b8c0ef02e1))))) (q (q (q (q (w 0xf1c23243e38282 0x233e3348c4688cb 0x1bd2135c1ef04d5 0x15c46b446f58cde) (w 0xf3e2b983ce91df 0x4220b8c19102e1 0x24c1f1410989f2 0x120e2ba848287c7)) (q (w 0x9aa232c3cb08c9 0x15bc01b426b8552 0xd2633c8348806f 0x23ce000804517c5) (w 0x18ea47dc085159d 0x12f20fdc63d03f6 0x19a44be463b969a 0x1474313863891fb))) (q (q (w 0xdf41af8a5919d6 0x189e27387988a3b 0x242e1c283811af9 0x16b2409ca431025) (w 0xa54714490d930e 0x37606e8f249267 0x25f606e856d1e49 0x260606e81c3118d)) (q (w 0x15bc0e485d90ffd 0x2b3a2ecc18f18de 0x1ffe03a80851e6a 0x134c4c3c6031209) (w 0x265e30184d29327 0x201c46481711205 0x7244be88d90fd2 0x374792856f1302)))) (q (q (q (w 0x24a20b8c9971326 0xf4c47f8e3b1576 0x27e44e8846d124a 0x13b40778b470dd6) (w 0x3a043f487c90bb2 0x72c0e4818f11b2 0x264c4cb81711192 0x15bc4c0897d09a6)) (q (w 0x303a0b8cf2501ba 0x113c4dc45d98716 0x15bc3e084ed01de 0x1ec43e5818f1e4a) (w 0x1f0c0e487b3023a 0x2604269817100f2 0x37606e81cb12fa 0x5c61538a4b0769))) (q (q (w 0x1c3d181070639 0x3b2a003c00d1b02 0x2a3e0c37d107a 0x12ca005cd4b1a9a) (w 0x46470744b380a2 0x134a41ec5150a1e 0x222c770497d8c16 0x3494791820f0666)) (q (w 0x374269897d159e 0x26a06ecf250d5e 0x7c406e83390cde 0x175c6e983528137) (w 0xc5a1a9c0dd0672 0x19f46498eeb1b02 0x222e06e866f0672 0x222c04dc3530135))))))) (q (q (q (q (q (q (w 0x37419c83b71bda 0xbf46a788609303 0x19bc269888b0666 0x2f9419c83b704de) (w 0x181c47f433381ba 0x25f64be8ace9327 0x2182199c3331a4a 0x20940588997841e)) (q (w 0x134c403888f120e 0x7240e1818f01ba 0x33d2058cf230666 0x180c05849d1852a) (w 0x180c3e440b189a6 0x2c44cb802a93bb 0x277e26980dd0672 0x346c59f83771115))) (q (q (w 0x80410b4a0b81ba 0x277c05880dd0cde 0x34142c686f88403 0xddc50584ad0462) (w 0xac4ef8201075a 0x19bc19c83330162 0x2d6c35640b181ba 0x8ac10781cb056a)) (q (w 0x19bc015833706fa 0x3c8c05880dd0672 0x197c2fe8b388403 0x25f469789811116) (w 0x37419c82010136 0x222a04dcf230162 0x328467f838f06a6 0x2c4791809b167e)))) (q (q (q (w 0x1ac204dc0dd0672 0x26c06e866f018e 0x2cea04dc4d310c2 0x3cc43f140b188e6) (w 0x47414f40c79a16 0x2c122843281bb 0x2dac2cf8d3507a2 0x194c32a85731a9a)) (q (w 0x85e51c8a348403 0x36a4115cc590f45 0x28e44f7828f04e6 0x2d440f0820504a2) (w 0x122c26786370842 0x35340178e3b0b3e 0x3382199c6730ae6 0xccc7914217842e))) (q (q (w 0x359a19bc60b159e 0x2db424581ed04a2 0x35340fa865b0cb2 0xce62cf84210ae6) (w 0x1fa40ce832b1819 0x21dc267863d057a 0x34dc67b85c900ea 0x316c10285c5046e)) (q (w 0x2b3c2bb88c70ce6 0x2f6a1a9c6030c16 0x148c66782e9174e 0x167c0058f21048a) (w 0xeb41a988e6875b 0x3c8c2cf8339120a 0x15bc2b98673066e 0xcde3058acf0c06))))) (q (q (q (q (w 0xcdc79182010665 0x2c4a100c60b159e 0x28241e583378bfe 0x9146e4848b1a6a) (w 0x15cc33982e91076 0x167c2108201116e 0x36a414743539e46 0xd4c12884219472)) (q (w 0x1f721a9cf230b3e 0xd9411f8e2d01da 0x1ab44f7807510d2 0x34dc11b8cf5024e) (w 0x316c2e288810d82 0x333c0058217040a 0x231c017867306a6 0x15cc10088b10aee))) (q (q (w 0xbe79183330b3e 0xccc01786550671 0x21b2017ce651e46 0xd82100c7e101da) (w 0x5b2199cc61146e 0x5360a9814d00a6 0x224a19ccea102cd 0x22021a9c7d90662)) (q (w 0x12b640c88b1024e 0x17a2174c24505d1 0x54a21ac441086a 0x10846304441946e) (w 0x3dbc02b81528843 0x140048096899f 0xce619c80e709a7 0x1e8a27bc4f71049)))) (q (q (q (w 0x252c3718b0504ee 0x17f640988268b8b 0x21dc45183251209 0x204e4288d628f47) (w 0x222e37182771609 0x80a4a5c3251761 0x1c9c0534203855a 0xff4264869292fb)) (q (w 0x209404288ba9303 0x1fe41ba889493bf 0x1964684437593fa 0x5360a6816693fb) (w 0x14ba504ced31161 0x24e2248c52b0922 0x9b42f8493986da 0x26441aa45f18bd2))) (q (q (w 0x282e23982bf0a2a 0x16d62da85b71451 0x28cc31282bd0de1 0x17c2506c61b0b36) (w 0x1202514c59f1536 0x17c451cc65515fa 0xc4612883109487 0x29363e88331104d)) (q (w 0x294615482ad1971 0x207c6fe837b1a15 0x32e44ab8cc494a7 0x9f41bb8379058e) (w 0x319c4fd4a8b8696 0x29441a5827d12ae 0x2a2c031837f1d26 0x8446db495794a6)))))) (q (q (q (q (q (w 0x4cc39288251b22 0x29464ab8c4f172a 0x255c5288e0700c5 0x11946784957831e) (w 0x1196559870114ce 0x264660d8991149d 0x20da02ec2bf00b9 0x6443f24a5188e6)) (q (w 0x22c0394a53900a 0x33c411c80b3016a 0xb1c4e3838b0fa6 0x15642b08e07055e) (w 0x7dc68c408b8aba 0x3c8c61e855d0ab2 0x9cc66d80ea816b 0x2e4c40e423984de))) (q (q (w 0x19ac7914a8b90da 0x136a54cc693151f 0x2a3e0f780b5151e 0x1f3c46584990fe1) (w 0x7d4400847308d2 0x152c2b0853103de 0x2b3a24cca8f187a 0x1ad430286030222)) (q (w 0x1d7c79186ef08d2 0x158429884731836 0x20723e7cc1d0696 0x1c9c48a8469101a) (w 0x1f8444d81a70f6e 0x307418f84990f9e 0x2d41338741151e 0x126661e854b0472)))) (q (q (q (w 0x11a444d84071039 0x226c1b081a70232 0x99c14a88850fc2 0x26c1378c3d0a96) (w 0x101e05a8c1d063e 0x46408e83611029 0x393450c887e8e83 0x1d6c397878b074e)) (q (w 0x232c3a085110ebe 0xa54203847308d2 0x14c413381ef03ea 0x30f4354863f0ac2) (w 0xc7c04d826f04e6 0x188a203c0b5183a 0x20041b0835d08e6 0x14c413384070ff2))) (q (q (w 0x1aa431f854b0ac2 0x101e1378273187a 0x1442311c40d0ff1 0x1d0608e81950eae) (w 0x9cc66d82670819 0x2ce4791475784de 0x14c43a088150ae2 0xa9c79d888e8e83)) (q (w 0x1d5c14a874110fe 0x9cc66d862308e6 0x9bc1338c3d0ac2 0xc7c54c4623880e) (w 0x221205ac0b50c46 0x126420380b5081a 0x9cc66d82670472 0x1dfc61e854b04de))))) (q (q (q (q (w 0x26641f08f22816b 0x336c05a856f166e 0x1564137827303ee 0x1ff205acc3d0a96) (w 0x8e62b081f79f16 0x28747418eab06c1 0x46408e8ddf0ff2 0x345c1ae42678466)) (q (w 0x16c7b5440786c2 0x4746ef87f880b7 0x188e44f89988933 0x1d062b088051331) (w 0x1d5e6e784991109 0xe3c1da80b51505 0x1f5205ac09b03ea 0x2b1c03d80850116))) (q (q (w 0x26d40b981791696 0x14443af875b0dde 0x26c255877f0a62 0x15bc2b08589118e) (w 0xf541de408b8ae2 0x2b644f883dd0a26 0x1fac57984ed0dd2 0x22f447a884d10f2)) (q (w 0x14c404584731e7e 0x1584463809b0efe 0x3821dec5710ade 0x14c41de89090162) (w 0x99c19e809b0efe 0x231c0fc838b0766 0x15842c48a7d0ade 0x6447c840b18ae2)))) (q (q (q (w 0x202c3f6889301c3 0x1474236808b0f9f 0x1abc13380b10c72 0x158446384ab0a62) (w 0xbb453e81f90ae2 0xe2c1d9833d05f2 0x22e04d856f0b12 0x147423687910a9d)) (q (w 0x18aa058c77f0c72 0x2a2c442835f0232 0x1f840c880b111b6 0x22c400886d11ba) (w 0xc7c19e82ed05f2 0x1dfc357838b0766 0x1624463809b0956 0x15c42b7856d0ac2))) (q (q (w 0x236c15e80b08117 0xcac4428a8b1712 0x2a0c46e86a30ad6 0x3b143f08a750322) (w 0x12ac3bf880110da 0xcac48d42678136 0x1c743618edf10ca 0x2c437486eb057a)) (q (w 0x2c604d877f0a9e 0xace159803f1931 0x2c41afc6030fd1 0x261c563809b0956) (w 0x1a8c2b580390566 0x3ad453a8a8306ca 0x22c133809b10e6 0x161405a8587118e)))))))) (q (q (q (q (q (q (q (w 0x15842ac855d0b12 0x1abc2b8856f0ada 0x242423987ce8163 0x2a0c2b58499077a) (w 0x1dfc29881f314ea 0x22c133809b0956 0x16242c280b5118e 0x15b42b085590aba)) (q (w 0x2c435785710ade 0x2e0423980e08567 0x1f043e98e990e6a 0x22c13380b10566) (w 0x1dfc25580b5118e 0x15bc2b886af0136 0x15642b085310ada 0x22e2c285890aba))) (q (q (w 0x1f72058cb3b02e5 0x38607780b586be 0x2c2133c56d1ee1 0x1fa448180ef08e6) (w 0xe408e86031192 0x18c298856f0472 0x99c2b085710116 0x2662045c571118e)) (q (w 0x194454e42398baa 0x3c8c2e0808a84cf 0x2ca405b88f68117 0x9644db82bd12c6) (w 0x1d8c4a083a51dbe 0x23e446e880b06d6 0x1b1c3578c2906a6 0x245439386e90e3a)))) (q (q (q (w 0x18c3ab877f1546 0xcbc1968323063e 0x23d44b142b38662 0x41c61080b71d0a) (w 0x26dc15e8b29062e 0x25041d28edf04b2 0x1b1c357836b0ec6 0x245439386e90e3a)) (q (w 0x1772083c77f1546 0x390427f82310b76 0x27646e98d49072e 0x22441a9c88b0dc6) (w 0x13f4045856d0ade 0xd4c40443bd8d5e 0x1d5c04583bd020e 0xcbc196832300c6))) (q (q (w 0x15bc2b682b309fa 0x41e18f86af0ae2 0x25041cb84c713d9 0xdac44586e313b2) (w 0xef4083880111b6 0xc7c19182b31882 0x2a8c363808b0d5e 0x15b43ab856f0efe)) (q (w 0x224a083c57100c6 0x18fc538880b1392 0xd944ff86ab0dc6 0x249404581070746) (w 0x2a8c48a87270dd6 0x15b43ab856f0efe 0xe2083c57100c6 0x11cc28a84c10896))))) (q (q (q (q (w 0xe944e8886c8567 0xc7c1918acf11ae 0x2554305860706d6 0xacc4588801110a) (w 0x1ba44f880ef020e 0x245439386eb136a 0x1d5c2b7877f1546 0x41e2b880630ada)) (q (w 0x1ba44f880ef0565 0x1dfc55186eb136a 0x41c4ea43538ade 0x21422c4107816a) (w 0x814360436b80ea 0xef63058f23159e 0x41c22cc571118d 0x26c1398c7e820f))) (q (q (w 0xe2139c08b0d5a 0x9cc75a86ad077a 0x15bc2b686af0ca2 0x22c08385d91366) (w 0xef61558e6484e7 0x95424cc2051a21 0x1a8475a8f230b3e 0x26cc3288273071e)) (q (w 0x1764357856d0ade 0x286a12ac08b020e 0x99a139c09b0b3e 0x22c4d986af14d6) (w 0x9541398f22898f 0x95604581070bb2 0x1c746df8b17149d 0x9ce37586c30dd2)))) (q (q (q (w 0x9cc4368a6310f5 0x13f637589b50136 0x22443fc819106a5 0x11643ab87d9110a) (w 0x14762b882550ada 0x33a42c6840b1e45 0x13f430186b48ad7 0x15b43ab877f0ad6)) (q (w 0x15bc2b8809b0956 0x15ae301890289fb 0x14742b584fd06bd 0x95422c81070072) (w 0x2a27ec107077a 0x137c613891317fa 0x26d428a84bd0826 0x11cc37486eb13e2))) (q (q (w 0x21e443687f7165e 0x290414c45858fae 0x16263c4871d149e 0x2b3a2c6c6e90ad6) (w 0x2b1c03a8085185e 0x153e3ab854f02f2 0x23742fc865f0015 0xd9419586ad0d56)) (q (w 0x1f8446d8a4f1b7e 0x1dfc04585850b1a 0x1c7427e82550eae 0x153c37586c30dd2) (w 0x15bc04d84ab0072 0x15c42b6810708b2 0x104c4898b808b1b 0x224c26f854517fa)))))) (q (q (q (q (q (w 0x6445318bfb08e6 0x221444887f910ca 0x1bac4da858d0fb2 0x11643bf808b0a9e) (w 0x12ac27e856d04aa 0x15bc2b881070136 0x1c4c185454f8072 0x22c2b582bf0b12)) (q (w 0x9542b684590eae 0x41c04d84ab0efe 0x7f401c856f0ae2 0x3c622b5c51d0a9e) (w 0x20043f088db1386 0x95422c856d0ad6 0x15c4083809b0956 0x14742a781fd0ade))) (q (q (w 0x95427e84ab0b0a 0x41c04d84590eae 0x15bc3bf808b0ada 0xacc7b841078ae2) (w 0x15bc3bf856d01d6 0x1bac4da86e913e2 0x12b43018ae284ab 0x9562b6857104aa)) (q (w 0xe4c35582ff02cd 0x71c7378a2d1d8a 0x5dc56787c300ea 0x226c0cd8d2d0dee) (w 0x12b4093886d0136 0x1dfc045856d0232 0xace08385710ade 0x5340b38da510cd)))) (q (q (q (w 0x1aac17c82ff0766 0x26c28344fd8726 0x26cc11584fd1976 0x1ef47378ace89fb) (w 0x141e03a8867163e 0xe441da895d0f71 0x13f40f885070136 0x5e45a9818f1782)) (q (w 0x95415983bb02e6 0x1dfc045856d0d5e 0x95608385710ade 0xc640a680d102cd) (w 0xe4c35582f905fe 0x5364d987d30456 0x5345168e8904d5 0x2143d88acf1cde))) (q (q (w 0x5e40c7819f00ea 0x1f6c3f08127123e 0x112c260414d8136 0x27c44da85150567) (w 0x11cc0a686e90dd6 0x1f843eb87eb024e 0x22c35782550fba 0x1dfc2b681070ae2)) (q (w 0x15bc3bf80e10ade 0x2a0a070c571118e 0x24f20a6c09b0722 0xf3426342558d5e) (w 0x26cc4458651015e 0x167c24c42ff8116 0xbfc7318f23159e 0x15bc045810713fa))))) (q (q (q (q (w 0xbfc5e08eb485ff 0x1abc07082ff93fa 0x22c4d9856d0ade 0x1abc17f40e1820e) (w 0x41c04589b30ada 0x66c45142ff8ade 0x36fc2c487128633 0xf363f087eb024e)) (q (w 0x49c227877911b9 0x240c15f870d181a 0xc662b686030632 0x12b445e819b06a5) (w 0xf3418c88b1112e 0x304417f8a5b0116 0x15b4070856f0efe 0xbfe2b888c70ae2))) (q (q (w 0x7241d987a90d55 0x41c04582ff0722 0x2a17fc0e10606 0xed41d98233067a) (w 0x15b407183910392 0x3c8c2f18e1e81c7 0x398c5678cc50522 0xc0c1a0822d0466)) (q (w 0x19744d98bae8633 0xd4e04586ad05fe 0xf363f083231135 0xd4c1e28fbb0699) (w 0x26cc35786ad0632 0x38c070856f0116 0xc6617f865f020e 0x228c3f48ae31b2d)))) (q (q (q (w 0x15c401c88c70c06 0xc641a9c3650ada 0x41c17f80e301c2 0xc641a986aa8633) (w 0x41c17f80e30116 0xd72070c8ab01c2 0x39d41158dc9072a 0x3c8a071c34b1366)) (q (w 0x112c6f941078bae 0x28d40ca854500ea 0xe041c380e3100e 0x11cc43b88a319c6) (w 0x240c0478235049e 0x2b3c46388c911b2 0x15c401c86030c16 0x15b4070808b0ade))) (q (q (w 0x145768b9081c7 0x237449b87e08457 0x218211ac8c31136 0xe44d98f230e0e) (w 0x38e07180e10116 0x6564128195100d 0xbfe1ae862d0665 0x22c0708bb501c5)) (q (w 0x3865338b9a8117 0x2f9a071c3bf112d 0x1114497431985f2 0x1d9437589b5097e) (w 0x27cc60d4333922a 0x337a1a9c47317f6 0xa8425e4395867a 0x2ba150c9bb029e))))))) (q (q (q (q (q (q (w 0x2764133870305ea 0x167c7b740af8dc6 0x12660d38802877f 0x3302263c3f9093d) (w 0x257c61544fd8ce2 0x2be44580ae8a0f 0x209228ec37718bd 0x151645187c9033e)) (q (w 0x153e2398add1f1d 0x15ae6298d0d07a1 0x19c07382fb02d1 0x37e456642fb8012) (w 0x14522c2c1310aea 0x216228ac473024e 0xeec3f445898e5e 0x2a8a1ddc82515c6))) (q (q (w 0x16363f788291dea 0x389406c80d50209 0x170616a8675154a 0x313a2ecc93f1649) (w 0x2992315cc2b18f6 0x84470a467583e2 0x295c2f546b59936 0x1b8e2918d668d83)) (q (w 0x185e30886170ed9 0x40c64581b3001d 0xe34006400f81fa 0x133426d438d8712) (w 0x15c40c445c38b86 0x70470b4703837a 0x1cd61658e248383 0x5423abc5771355)))) (q (q (q (w 0x40c0c5818d0376 0x6ec3ab41038aee 0x25d404d810a8ec7 0x71c232476d9512) (w 0x1b8e12786e288cb 0x3b469d832b15a9 0x164c5568a6a8f23 0x1f3e7188ae08f53)) (q (w 0x1cca3ebc2f702c5 0x1cce0da833109e2 0x1fae1ed84e7097d 0x16fc6358a3713c9) (w 0x26c3588c571306 0x24c128859d0006 0x202619583088fdb 0x93c6618abf0d1d))) (q (q (w 0x13b4164480d8d5e 0x21361278abe8593 0x21ce61582ef189d 0x35c243cc2ed0de1) (w 0x4bc627488b870e 0x1e43a3489186fe 0x230e11b8bf6917b 0x11ea465c2111b21)) (q (w 0xaf4615447b8e96 0x194c678474b8232 0x23d604d89d491b7 0x62247bc1990ded) (w 0x23cc0b944b38966 0x29fc7ac87e891e7 0x2bc11c89f49207 0x24263618dbe8473))))) (q (q (q (q (w 0x35e23eace670fa9 0x13f4075491386fe 0x4b409581de89fb 0x24f617d8164926f) (w 0x4b40b284af05f5 0x21446f287d282cb 0xdf46b842fb9dba 0x24fe62287b88fa7)) (q (w 0x25563e58079117d 0xa9c3e0824f0a39 0x339228ec7d30556 0xdf46278a370a3e) (w 0x22c2bc451f94b2 0x5240a086cd0d62 0xd74627805714ee 0x73a366c37d049e))) (q (q (w 0x25240bd822b0a96 0x28cc36681e10422 0x5741ae8c690a3e 0x26c52c8c4f049e) (w 0x1054157851d06fa 0x1f0442682ab0f82 0x93c647415d8556 0xdf404d815d0762)) (q (w 0x90c206415d8a3a 0x57604d851d02ba 0x1b3a0bdc4731929 0x3c443b41cf8136) (w 0x574732422b8fd2 0x2a4c77d857e82bb 0x1f8c07888e886fb 0x15fc1be894e882b)))) (q (q (q (w 0xdf63a98985082a 0x239c115894f0c51 0x147e59080ea8a3b 0x240a2d8c5b11d0d) (w 0x26c541462981da 0x8e67880228d9b 0xd1a367c54b0c9d 0x18f407543478136)) (q (w 0x1f4e13981728c7b 0x1ea2474cd3901d5 0x22c0e58c091c8e 0x258e2cf8da892bb) (w 0x26424bac59f0bb9 0x3aa4c8c11f06e2 0x37440bc49ab9716 0x26de07b81271d3e))) (q (q (w 0x3aa4e1c4010b8d 0x27045f148fd91fa 0x27263c98bdc9383 0x270e33585d51385) (w 0x1dfa314c6290fbd 0x1f7e26f84f917f6 0x13d633684f51809 0x3aa4e8c14313ad)) (q (w 0x2fbc07549d99806 0x7bc68f85cc93e7 0x173658983371c1a 0x1bbc4dd849717c5) (w 0x125e07b87710eca 0x22024facc2b159d 0x182c46088b104fe 0x3ad41658af693fb)))))) (q (q (q (q (q (w 0x71471b8e1f1a6e 0x27f4567820f0ec2 0xbc35780630b82 0x15b46a6808b13aa) (w 0x1d86791859f118e 0x389463e862f0d69 0x167c01786af000a 0x28841e3894293ff)) (q (w 0x167c6a683ad05e6 0x1abc71b8c63040a 0x91421043ad805e 0xeb424085b11287) (w 0x1abc71b82050b3e 0x9b42104a19805e 0xf1c5898a2105e6 0x167c50c8b01078a))) (q (q (w 0xbc3578e37040a 0x2c041e283368843 0x167c2b6808b005e 0x353475483369433) (w 0x28646318a2d8b3e 0x389400482e909a2 0x38dc1028421094e 0x1abc4fe8acf13fe)) (q (w 0x15b46a6808b005e 0x1c1c73244218b3e 0x1d84210856d1a9a 0x275403188c71e46) (w 0x17142eb8bac8843 0x194420c89b3015e 0x2f8a057c02f0d5e 0x3dc03a8e1f1c4e)))) (q (q (q (w 0x5c46748d808833 0x34c2268cd031ad6 0x3b7417d819d1a66 0x63c6858d631026) (w 0x137c25e42fb8af6 0x28a446d82b88b8b 0x1d862318e710d5e 0x204e15682a91861)) (q (w 0x1021ddc3bb1145 0x194c54e82b912c6 0x1541e8800300c2 0x11843b08d471b42) (w 0x22c2b686af08c6 0x1d862c58e710b1e 0x9ec0b4824b02a5 0x1d8469340cb8196))) (q (q (w 0x54c4ba8a2082a7 0x1abc3468a9d0812 0x54e2c5856f0ada 0x283c06583b50841) (w 0x10bc21d8e551c72 0x161c2b685710872 0xde421040cb8b1e 0x92417f85710706)) (q (w 0x3ef479141698ada 0x39a065c0cb08ce 0x10ec6ee80710012 0x252473242ff96be) (w 0x236e116857109a6 0x31b41ac8a110bd9 0x161c045856d1a8e 0x4dc75e49638b1e))))) (q (q (q (q (w 0x258a4bac08b04a6 0xe644ba88db01ce 0x1084045858705fe 0x3ad42b8858f14ea) (w 0x32c2b6856f0d5e 0x54c329868b0ec2 0x3992073c58b1ce2 0x351c073843913d2)) (q (w 0x108417f839912ea 0x1a2c0658eb514ea 0x15b435781530ca6 0x161c2b8808b0ade) (w 0x1d842c58e710b1e 0x15bc3578f1c8197 0x54e1228e6481cf 0x119c21780e70bf6))) (q (q (w 0x2a14332823b0572 0x1abc1e4858b1ce2 0xd0217fc0cb0116 0x15bc2b886af000e) (w 0xbfe69382fe800f 0x1f3a1ccc38316bd 0x2e7c3fe45fb84d2 0x23043ee88691102)) (q (w 0x15b400546659032 0x2b3c6d084d08ec3 0x163c2b6860b141e 0x134601c858b1ce2) (w 0x1a66a38da100d1 0x1d8415884d10769 0x1abc2c5858f14ea 0xaa473242b185fe)))) (q (q (q (w 0x28cc11e8e6489a3 0xd0426880690be2 0x32c2c7856d03de 0x2182034c2b105fe) (w 0x28cc2e383e7053a 0x8cc19b856f0d5e 0x1a4003823b045a 0xbfc23080390562)) (q (w 0x15b435780cb0792 0x1e2c58e710116 0x2a406c803503c5 0x16ec2dc8067014a) (w 0x18dc31c816d02ce 0x161c2b886af0842 0x2e7440340358b1e 0x241c3f488d910ee))) (q (q (w 0x59c3018067904a 0x12dc236849501b2 0xe415c803519e2 0x163c2c3808b0ada) (w 0xbdc176833d1ce2 0x15bc19a809d05ea 0xbe434684090ae2 0xd62c586af000e)) (q (w 0x228c46c8747111d 0x1d43018825120e 0x2b3c2dd824f0522 0x2b1c731891913b6) (w 0x119c15c843b02da 0x22c2b680390cea 0x7d418f858f0b0e 0x15c417a82f7067a))))))))) (q (q (q (q (q (q (q (q (w 0x1c17c868d0812 0x1e01a858b0d5e 0x36740158997160d 0x1abc2c580070d26) (w 0x148c48c40358072 0xe4045856d10c2 0x36845078bb880d3 0x21344a4824f0016)) (q (w 0x175c2dd88610ada 0x1a4c01a80691466 0x1abc2c580070d22 0x9840f340358072) (w 0x1a641d28c37065e 0x1e9c393853b0746 0x1ba448a80b106da 0x223c077819b08e6))) (q (q (w 0x236442483bb15c6 0x231c48388a30fd2 0x15bc01a877f0c06 0x1a4431f85710116) (w 0xe4357858b000e 0x3b8201ac56d01d6 0x29d41d9826f05fa 0x1a442c78035076e)) (q (w 0xe4357858b000e 0xecc1378eb4806b 0x15bc2b683b714ea 0xd432a8e710b1e) (w 0x1abc2c580070d22 0x9c41378b5e80d3 0x1bc0358466813b 0x133c678833880df)))) (q (q (q (w 0x2184146828f0b76 0x1bc5af839904d2 0x15b42ee8eb5013a 0x163c2c3808b0ade) (w 0xe46ce86931ce2 0x1c34886530caa 0x1a421086af0b16 0x1a4c0838571006a)) (q (w 0x1e357858b000e 0xc7c3d18cf51e45 0x1f244fe88bd159e 0x228c46c888f0a8a) (w 0x1ed201ac825120e 0x67c3e840699f46 0x1e8a034c0690362 0xaf4791831f1b5a))) (q (q (w 0xd45558747056e 0x180c4838ae3111e 0x3ee44ee8079033e 0x22c003856d0072) (w 0x231c01c88430ae2 0x126c51040358ae2 0x259c2b7856d0d5e 0x22c2c78007006a)) (q (w 0x166c03c89b680df 0x236444787c910ee 0x1dfc2b686030dbe 0x266c01c809b0ade) (w 0x3ac045858f006a 0x349c2b888c700de 0x26d41598bd6806b 0x1be37486eb13e2))))) (q (q (q (q (w 0x1fa204ec9dd0f7d 0x2742b7877f168e 0x296301809d00f2 0x11cc07587071e45) (w 0x395c3bf8035014a 0x182c567856f0d5e 0xd60038603120a 0x7d450782491771)) (q (w 0xd42b68fb8814b 0x29c201ac03908b2 0x1d543cf8b4b15be 0x26f407582d51246) (w 0x3aa054c0ef0662 0x24544be40cb8e0e 0x2b3c4a1891881b3 0xe4045856d0c16))) (q (q (w 0x1d4c5a587e8820f 0x3614239861f0f1a 0x232446c890501d6 0x41c2cd86030936) (w 0x15b4003803908b2 0x38ea003c08b0ade 0x1012083cb6d0cb6 0xccc0bb844f0892)) (q (w 0x3aa0b6c0ef09d2 0x3c43ee419f93de 0x28e2138c6e7047b 0x28243cc42b18b3e) (w 0x3b643cc42b3807a 0x19cc07542b9807a 0xcce33480ea85ff 0x3aa165c2cb01d5)))) (q (q (q (w 0x195407542d185a2 0xe6632c80ea8673 0x3aa1e4c63701d5 0x18e407544098c6a) (w 0x12de2cf80ea892b 0x3aa267c95f01d5 0x186c24944d18c5a 0x14ee32880ea8927)) (q (w 0x3aa23fc47f01d5 0x12340754485890a 0x122e24580ea891b 0x3aa2a2c67101d5) (w 0x186c16e42d585aa 0x161e32980ea85bb 0x3aa16bc2d701d5 0x186c519458b8dda))) (q (q (w 0x167e30d8a848b1f 0x3aa2dcc6f901d5 0x27b407545dd952a 0x18b65b680ea8c3f) (w 0x3aa31ac61b16b9 0x43407546379252 0x18e642580ea821b 0x3aa253c4a701d5)) (q (w 0x2884075465196de 0x19565de80ea8ca7 0x2f7a2a4c61b0a91 0x2eec07546598c36) (w 0x19a630d8c128cb7 0x3aa338c61b1749 0x2d0407544818902 0x149e30d85268ce7)))))) (q (q (q (q (q (w 0x3aa373c61b12ed 0x2c0407546ed97b6 0x1c1e30d8d848df3 0x3aa3a3c61b1329) (w 0x186c6cc47619596 0x212e30d8dba8f9f 0x3aa45ecc7d01d5 0x186c60a48db9bde)) (q (w 0x24a65b980ea9247 0x3aa4afcafd01d5 0x1e4c07549639c4a 0x259e61680ea8f27) (w 0x3aa4bacd3501d5 0x36cc07549779436 0x265676880ea92fb 0x3be24cbceb701d5))) (q (q (w 0x186c700499b8c36 0x26de71d80ea9367 0x3aa467c8cf01d5 0x2f3407547f38fe6) (w 0xa630d802893b7 0x2e3a4f6cf6f01d5 0x268407549ef8c36 0x18be31780ea9343)) (q (w 0x25a201ec61b0079 0x3ad407549698c36 0x284630d8bb8941f 0x33ea167c2cf01d5) (w 0x186c6714a198c36 0x18c630d86309437 0x2e42082c10501d5 0x7ec0754a218c36)))) (q (q (q (w 0x103630d840c83f7 0x1242519cbe901d5 0xba407544918c36 0x28a651480ea85d3) (w 0x3aa070c61b01c1 0x99c0754a399472 0xbe01780ea84cf 0x3aa520ca4301d5)) (q (w 0xefc07547358e6a 0x15ae2b580ea877f 0x3aa521cba101d5 0x186c16f45078a0e) (w 0x17062e080ea85bf 0x19252bcd5101d5 0x38dc07540658c36 0x8e611c80ea94b3))) (q (q (w 0xdf220ac61b0829 0x2724075437d8c36 0x27fe4ff80ea9393 0x3aa1d6c3ad01d5) (w 0x10840754a2d945a 0x2be05780ea8843 0x3aa0b4c16901d5 0x186c052449b8936)) (q (w 0x41e08380ea814b 0xaca075c2b101d5 0x186c15c42b18c36 0x164c01a85988567) (w 0x96612c83a4806b 0x1abc17c85b1062d 0x221a15cc1f503e2 0x1c6c4c2834f1952))))) (q (q (q (q (w 0xdd41d187270e5a 0x6dc1e2856718da 0x15c40bf877f07ce 0xbe611f84d31042) (w 0x3b0a30dc953111d 0x6ec6ad4821836a 0x78c6ea86e294b7 0x93c09e814103c2)) (q (w 0x36f42c7850694cb 0x243c2d58d7d07c6 0x1b8c1278a651876 0x16ae4c18f228a0f) (w 0xc947c04a658aee 0x4fc2448c7894ef 0x17be2f7879494ff 0x2a0e393814f1b7d))) (q (q (w 0x2112542c1b50169 0x25fc5514a89811a 0xf9410585c692ff 0xf1427c86588417) (w 0x10ec53c4a8b8796 0x10dc636443b87a2 0xf2c27984af18d6 0x165438181870876)) (q (w 0x15c4098854d10a6 0x2441484437837a 0xe221dc205055a 0x11b420444af8c06) (w 0x156e0e3855a8e07 0x21d2429c6e31745 0x180442a86e3096e 0x1b8a42ac8770c0a)))) (q (q (q (w 0x2c543414875896e 0x17cc34e4683864a 0x1cfc35f86b906de 0x8841f980210772) (w 0xe447e088108443 0x32221b7c8250c0a 0x3f0479d43b98802 0x15846fe88e70722)) (q (w 0x153c40543f382de 0x1f82200c8010ff2 0x10040c887d906a6 0x118c7d28c0909be) (w 0x18a40458ac7031e 0x1dfc063809b1882 0x26640b7806302ba 0x5bc063854b0a62))) (q (q (w 0x100467887008803 0x31c2ac855d14a6 0x31e0b7818f158e 0x399c063819d07e5) (w 0x37f41c88fc1159e 0x31e0b780c70ac2 0xafc5fd831f15a1 0x223c46c8df715b6)) (q (w 0x1f0a1f9c15d104a 0x26146b78bfb12b2 0x3c2444344018ea6 0x34a419e8dd88be7) (w 0x36fc38b840109d2 0xecc119831f0be6 0x2b3c4e28e07076a 0xe440c783f30c0a))))))) (q (q (q (q (q (q (w 0x26c62080f102ba 0x155c05a86bf8efe 0x3b0239fc0c70ac2 0x3ec2408c8970c06) (w 0x22724acc561150a 0x158439f89591022 0x22404688348e7f 0x227441085770eae)) (q (w 0x15840c78dfd016a 0x23441548118e7e 0x15dc1c88e070112 0xa1c630408d8ec6) (w 0x3c42241cf839e 0x63c081818b001f 0x19b40e748218aee 0x3a0e7c3910b42))) (q (q (w 0x20840e784dd16c2 0x15dc2b28561199a 0x1d8c249839117da 0x1cfc04685570ac6) (w 0x6cc3e3400f831e 0x12ca0e7c8e30fca 0x4b464f80510fae 0x2b6c04681cf001e)) (q (w 0x15840c785770ec6 0x31c1b783910e7e 0x356c430400f8ac2 0x1d5c2bb8a8880a3) (w 0x6d42bb818f00a2 0x20440db81b51166 0x1cfc0078dfd016a 0x6d424c400f8ac2)))) (q (q (q (w 0x1446aa889c80a3 0x2d3c4504051816a 0x2802046c8970c0e 0x27c418385110e96) (w 0x1d543a7887f0e32 0x211c6148a8106a6 0x1dfc239808d1882 0x165c26f8a6b14ce)) (q (w 0x188c4bc81a50f7a 0x1a5444f87fb0fb6 0x22c2bd80630a62 0x3c028854b0aba) (w 0x2446358f82811b 0x1fd20dbce6512c2 0x73e04887fd0c16 0x3e0c05680530311))) (q (q (w 0x73c0d387d480a7 0x22c0c780530122 0x121c6b2840f19e2 0x26640d5805100c6) (w 0x15642ae808d090e 0x6da029c00f00a2 0x3594678840f14ce 0x3c0c7808d9332)) (q (w 0x15742ac80530136 0x28540898352815b 0x16aa0d5c11f01e2 0x2e040d5877f0116) (w 0x7cc3f288050f82 0x3104007853103f2 0x2b40298ecf0136 0x2b446a808c815b))))) (q (q (q (q (w 0x14c04d800f031e 0x2362ae854b0ab2 0x1f0c40081a50fc1 0x5740d587ba815b) (w 0x69404d8c410efe 0x3860708f22836f 0x6943e38999036e 0x157404580530a62)) (q (w 0x6de007854b015a 0x152c2ae808b01c1 0x6dc3a0800f100a 0x1a8c2ea8aa881c3) (w 0xc7c19583b31016 0x137c31f8bf0839f 0x298c5fd8e4d1016 0x1c5c38987530f12))) (q (q (w 0xafc79181cf1b7e 0x1dfc0ae80f10ff2 0x63c0db874101c2 0x2b4029809b1882) (w 0x2d4007854b011a 0x3b92029c0c7118e 0x3e0298fb1001e 0x291a029c1ad1bb5)) (q (w 0x33c31e408d8d4a 0x31e17782dc815b 0x7a067c5fb1b91 0x22c441c80e19152) (w 0x34aa0d6c51d0c06 0x1dfc0d68f030c06 0x16cc0dbcfb1035b 0x1e140c785770136)))) (q (q (q (w 0x73e2b885750376 0x7ce32f838b1d7d 0x15dc335833d039e 0x175c77141f98ae2) (w 0xb7672f868f156a 0x1aa4136828f1cc9 0xb741d783ab067e 0x35f40a9827a85bb)) (q (w 0x1a7c2b48b03087e 0x17e46be415397c2 0x1ab4136828f1746 0xeac345833f02a6) (w 0xb7432e809b075e 0xec46b582b482a7 0x3ac478d426d8d42 0x1abc13686ad071e))) (q (q (w 0x166c3c68c7484db 0x31045d6837d0c62 0x1dfc20585d709be 0x381213dc45d0136) (w 0x1b9c1d88d6b035a 0x54c13d826d0a62 0x16cc0fc82dd0c7e 0x6fc0c7809b0d5e)) (q (w 0x15c42ba8e7b02fe 0x54e2bb815d0376 0x1ff44588c4d1165 0x7e628e88ab0c06) (w 0x15d40c7809b0efe 0x15c4694815d0376 0x6da0a9c1530aee 0x15dc04d81b78f0a)))))) (q (q (q (q (q (w 0x9b62d985710aea 0x9b20a9c153039d 0x3a52029c57100a6 0x73e0a9884b072a) (w 0x23ac136c641106d 0x6ac4438b19039e 0x200c47687e308e6 0x15dc3bf88e311a2)) (q (w 0x14c2ba85710f0a 0x6ae772809b1882 0x6b213dc2b3117d 0x1e142bb809b0b66) (w 0x6ae0d585750ae2 0x221a0e7cb19039d 0x9b447581cf1322 0x200c47687e308e6))) (q (q (w 0x6ac47188d110de 0x15dc04d877f00a6 0x14e2ba85710f0a 0x308c0d5cdc50455) (w 0xf4c4558c41182e 0xedc18f823b0b8e 0x36f410282ab1a52 0x1dfc0a986af1096)) (q (w 0x73e2b885770136 0x1d4c2008bfb11b1 0x2d40788dbf0e2e 0x34a418f88ab1882) (w 0x38746af8891055e 0x27140e7800b14fa 0x26c3bf815300a6 0x39942ba85710aee)))) (q (q (q (w 0x2c4e38ace80a7 0x100438b41cf9cc6 0x7e407883f31b7e 0x2b3c15788ab1882) (w 0xc64694800f1cc6 0xe2c1d9831f067a 0x57404d877f14fa 0x73e19f81ce8567)) (q (w 0xad62ba8adb029a 0x2b3c611843b0be5 0x398c62081f907a6 0x34a4116823b0b8e) (w 0x1dfc18f81cf068a 0xad4357815d0136 0x15d42bb85710566 0x54c02980b502de))) (q (q (w 0xe3c1de800a839f 0xacc0e783b3076e 0x54c2b8857502de 0x14e05a857700a6) (w 0x21bc44380f11b7d 0x1d945b184ba82a7 0x73e3ad898d136a 0x143c221844b161d)) (q (w 0x32ba0e7c473039e 0x7a0fcc20f1ae6 0x93c633401f89ce 0x73a15ac2330567) (w 0x50429342dd8a6e 0x3e40798a9686df 0x1d4c3c584c11d3e 0x1c8438f84170896))))) (q (q (q (q (w 0xafc23983551416 0x3e66588e9e81e7 0xdf64478c43100d 0x31045fd82bf0b51) (w 0x1c3c079438f89be 0x3ce419883b03a6 0x74e04a82110525 0xe560fb8c431f61)) (q (w 0x3ec478385390359 0x6b63bf8473072a 0x6b41cacfb91d1d 0x3d7c2d981ad9156) (w 0x3d6c7348e8e8757 0x16243e143af9966 0x27343b8889b079a 0xebe07883af0b06))) (q (q (w 0x1f1419185890ea9 0x3d7c44e886f082a 0xebc62043bd8efe 0xebe3bf8f5f077a) (w 0xebc2748f411bed 0x5bc3bf83ab016a 0x15c402985750aee 0xebe69588b28757)) (q (w 0xeba1f9cd9f0f89 0x7e2200cdf70c06 0xc720fcc6af19ce 0x267c02c82ed1b0e) (w 0xc76357820f19ea 0x273c1cb87cf05f1 0x8ec15a82bd019a 0x32bc12a86150bc6)))) (q (q (q (w 0x2540c18e1f063a 0xa446b9831f1b0e 0x83c67a899f00b2 0x1abc2bb8ce70aea) (w 0x239a0c1c05311ea 0x11741d487c90e66 0x60c56788f50c0a 0x60e1d58571016a)) (q (w 0x2b3c107881b03f1 0x15dc0c18aef1cc6 0x15dc3bf41838756 0x15dc18e81f884ab) (w 0x2834239839485f3 0x267c02c8d111b0e 0x15d42bb816f041e 0x160c3b28787159e))) (q (q (w 0x15c40298f5f08ba 0x2b3a18ec5711f62 0x398c18e8aef05f2 0x15c42bb82550802) (w 0x8144ce8c4e863b 0x1abc673812f13c6 0x6aa0c1c5770306 0x1da44dd8b710e8a)) (q (w 0x31042c182bf0eca 0x136c2dd845d1156 0x6ae7af86af040a 0x22ac62080f90b05) (w 0xa4470f859b08ba 0x1dfc7af84730356 0x6ae388858281f3 0x1f0c078845b1b7e)))))))) (q (q (q (q (q (q (w 0x3a3c3f083cd110a 0x5bc0c180f910da 0x1dfc2b88f5f0aea 0x3e6029831d0aee) (w 0xebc0c1c6031e05 0x8d407882a0872f 0x1d94614877f10da 0x273211ac769124a)) (q (w 0x116c2c182350456 0x18ea11ac77f0c06 0x1f343a883ab8a62 0x1ef423982dd01e2) (w 0x8d43e187cb0f72 0x8d6614877f06be 0x3c400f83ab0561 0x1f7443488bf08e6))) (q (q (w 0x22c441c88a9112e 0xe5c07c8c29046a 0x15c47af85750b66 0x14c18e85770efe) (w 0xef438c8152803f 0x227419184150eaa 0x3e63f1877f10de 0x22cc07c86031bed)) (q (w 0x15c40298575003e 0x284a00fc577063a 0x9c41918bfb0e9a 0x225c3ee88690f7e) (w 0x380c1cb860b1162 0xc743bf801f159e 0x14c7af85750aee 0x2164442401f8ae2)))) (q (q (q (w 0x2a041e687c31b7e 0x1c6439780f1139a 0x160c3b289bb0ee2 0x310407c80b502a7) (w 0x14c7af85750efe 0x15dc00f845d09be 0xcec17c42358ae2 0x140c11a8e6519ea)) (q (w 0x7e2b88577003e 0x7c029827d056d 0x15dc2b88400846b 0x1cbc5d48c8084e3) (w 0x1dc4074822b056f 0x1fa44518583139a 0x21a217cc8e711b2 0x54c3b880e9056e))) (q (q (w 0x225c3ee8583139a 0xbe430188b11166 0x15dc2ba845d04aa 0xa542b880531ebe) (w 0x9c411a8acf003e 0x111425d87c2803f 0x26ec4c2858308b6 0x54e1d387270e5a)) (q (w 0x8d646581e319c1 0x15d41b783811a7a 0x1abc2bb8ce71026 0x6b212ac01f0122) (w 0x15d40b7818f0372 0x6b2138c5710aee 0xec0af41ad80a2 0x178c5248b67155e))))) (q (q (q (q (w 0x7b410881d30d6a 0x2443578ce71026 0x7c0d6812b025a 0x15d42bb857100a6) (w 0x74a01dc16f0b66 0x2d9a0afc1e30bc6 0x57c6308285170a 0xec32f8c070d52)) (q (w 0x6b41c9812d0256 0x5bc12a8271030a 0x14c2b885750b66 0x1abc2bb8ce71026) (w 0x172201dc01f0122 0xcdc142806d004e 0xaa43578da91232 0x1c7c0788908804f))) (q (q (w 0x57e15f8355016a 0xf3438f878b1d3d 0x310415f815f06aa 0x166c0f181d3047e) (w 0x15dc3bf80530aea 0x4b409588ab004e 0x6e40c28119025e 0xec00f80910aea)) (q (w 0x57c02881b682bf 0x15c42ba85b30076 0x6b201dc57700a6 0x15dc2ba816f147a) (w 0x21020afc0910ae2 0x4bc0958c2501e6 0x6e40c28d5d0232 0x8fc2bb877f0aea)))) (q (q (q (w 0xa740af8091051e 0x7c02985b30076 0x337401280728077 0xa74148826b0082) (w 0x204c43981ac804b 0x15d42d9816f004a 0x1abc67380530ae2 0x5f400f843b0122)) (q (w 0x15dc01d8c6b0302 0xafc5fc839480e7 0x3ce3bf84df1882 0x26146428fab0b05) (w 0xafc38b88c517f2 0x34a46148c411b7e 0x237a097c8ab0efe 0x226c64283cd1396))) (q (q (w 0x2fe427480b482bf 0x3ec462082bf02be 0x178c079812f1832 0x22ac3bf816f0b36) (w 0x57e2bb85710aea 0xe4c0d6cb67180d 0x57c6888027170a 0x14c2ba82931122)) (q (w 0x1cc01d817d01d2 0x1abc2bb8ce71026 0x136a0dbc01f0122 0x17542cd80f381e6) (w 0x197c3558b6718c2 0x9563578ce70726 0x1abc2cd85bb01e5 0x31ac0748255004e)))))) (q (q (q (q (q (w 0xa143578ce71026 0x4bc2cd8c60804f 0xa1461d88ab004e 0x15c40b78813036e) (w 0x1abc67380530aea 0x3a400f843b0122 0xec635818102fa 0xc02013c0730aee)) (q (w 0x17a41c981670d3e 0x604074815f0b9a 0x1b420f80d30192 0x372448985750082) (w 0x1cc3578ce70876 0x5f414e826b0216 0x7c0488027051e 0xd0c2bb803b18d6))) (q (q (w 0x17540d640f380a6 0x3cc19b85c30726 0x3724036891302be 0xa3c085826b0082) (w 0x5f40398027053a 0x24421d803b01d2 0x15dc67380530aea 0x3994013c01f0d5e)) (q (w 0x10672588ea8077 0xcec19a8dc31e35 0x358443c405399ce 0xa4c6188251193a) (w 0x83c048843b10d6 0x7c357857719ce 0x2d3c00fce650076 0x1ce00f86b080db)))) (q (q (q (w 0x4f4634828b0e61 0x4f461d8d8081e7 0x93c6d881dd0b5e 0xdbc10282110b7e) (w 0x2346d8410b80da 0x11cc7b8408d842e 0x4be39387870c4a 0x21744ea83250742)) (q (w 0x16c1e5863482bf 0x1b3c0e8405b883e 0x166c0af85e100b6 0x36c0c382bb011a) (w 0x30ac1b282bd17ea 0xa541b7813d18d2 0xea4048824f19f2 0x78c0a28ce080b7))) (q (q (w 0x25240e9805b03c2 0xdbc00f89e3049e 0x42c0368c410cd6 0x23619283a280b7) (w 0x1cc0ae805b0efd 0x31ac4f3405b959e 0xddc6be86e28217 0x74c7aa41458556)) (q (w 0x514127894901e6 0x26c00f810b00b6 0x254283410b947a 0x335a085c05b0216) (w 0x278439d88631316 0x31a41d48145997a 0x57e04a866b06c2 0x32fc0f1813d189d))))) (q (w 0x278c14a828702be 0x24c04a810b00b6 0xac40a9884282bf 0x34a4614852901f2) (w 0x61c0c781bd02c2 0x28841ce82df01a6 0x1dfc14a8c3b06c6 0x1f3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,15101321425),(5,119858848432296),(6,1026919682631073939),(7,139103052914721),(15,127008559587443),(17,4624946529753464478608754077737100),(18,4685672426234067756599084359729290),(19,8523400164838019948659),(20,74357129242571347149774963),(21,1121499123901980838),(23,14967038066),(26,1013430876934242448),(27,609136020975763665466160767176),(28,15101321294),(29,1040454121684197491),(30,1135043453391888462),(31,954875282531164297),(32,9298276029017134923869),(33,2535548817783202240660741470543901),(38,1017924578943811722),(40,123158188490785),(41,75264709109544105308250284),(44,96768768655499),(45,626467483240533895180473753646),(46,37783396492986988307603485),(49,105563720744993),(50,571997215223598474663392682099),(51,76170370235879779440918610),(52,86871082803233),(54,127005875232883),(55,710612342524821478048868286486),(57,135255433666675),(59,2398328957001978265617),(61,85767141728287),(67,1582191371073917348503010435743750),(68,999886538987937931),(69,16980386015),(70,11806461178467179749408),(71,102816619552880),(77,1581239),(78,1179664),(80,10551947467966604615705),(82,909829941281267827),(83,11806758476516061282336),(84,3793263719720637203357147699863577),(85,16913375373),(86,9076815995647420424306),(87,76473745609629776360145010),(88,27808651527870649867649046),(90,24),(93,708186330525489717430808944659),(95,2271877479334687806636249575604240),(99,851282596369686643),(101,69823878811474970650468466),(103,75264044855601973286994080),(108,10589273367651230875680),(110,29319845736435318991872029),(111,12987016787981905428497),(112,19109721485375914416294164928947044384),(113,105563720106017),(115,69823878811474970180681896),(117,136904701288562),(121,67102319806652982781796499),(124,12656157500255759212748316681400485080918060195106512364839027),(127,968374535333167216),(128,61577013501983),(129,65894390138245978464043143),(130,842273745968218226),(131,76171477261239070286585970),(132,9335065932174169153751),(133,4685766515117920677603400385191982),(134,828762947421626482),(136,5050891975526987234980849873772622),(148,616563963369134864528970277043),(151,11843791543268794884146),(156,999920078253432971),(162,23020791914061070446086321773422462521447496941614),(165,57124143269711187126960142),(166,9335169500119573987485),(167,3383607),(168,981886983818403975),(174,139102583791803),(175,314456467697390434697816121817053235404846),(178,66498926686395956645208203),(180,9039918028641935925362),(182,29319661214943689786515481),(184,869290946961080462),(189,15385107038258567241778),(193,117654254461007),(201,1008893188419747873),(202,711654510548230177),(207,129757875617906),(208,12987016787981636984849),(213,1400672816332406816),(224,8302034728504513478801),(226,8523413693229625106605),(231,309519770017741720812610314319),(233,1040427732599824519),(235,30225064158939170161885194),(237,23757373539),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(243,33853944681719847509622818),(244,74962477654647042466726022),(245,95117554827398),(246,99515601338502),(249,626472924587480438007410393269),(251,1277980),(252,571995703660319923827241246888),(253,68312389427989571186147442),(255,10847144907794660253702),(256,981884780364947479),(257,96218610016391),(259,309521584070553912365539541018),(261,9076843046386672148615),(266,74357461319984127709397126),(267,1017933375103951017),(268,1035927981128999046),(270,10847144909444330348550),(272,284361177711570094190534982157241524557111771856691234),(274,239478555724302879372056982676053456799775627191435274),(277,100063075033111),(282,69823509705430319588581514),(284,626472924587511970903531126898),(286,47833990750231),(288,2332719768173730046861926101008415),(291,124257498947757),(300,11806208974138261200928),(307,9335174032858675486834),(309,6457139636504540332166),(310,37783396492984790827851801),(313,710635919714376543991970873366),(317,5111781285532056648456095901614112),(319,37782289463144991374442527),(320,206716307021912),(321,1013416031379857553),(332,111829918476942290041921591),(333,11806425149670160793647),(334,1040428282691068039),(335,29319845736435318991872026),(336,1022573837773095336522956595222),(345,1040434330072375465),(346,1040434330676355241),(348,1103504516534673574),(353,36272091640008663909163026),(354,11289920815357093109778),(355,1013416031379906705),(356,12618117929805699014681),(357,100617462112370),(359,8338932741693915963506),(360,99517816004722),(362,102816619585650),(363,100617327632498),(364,64986515114354248252702858),(365,837769598330101906),(366,37783175050993312446734415),(368,12618009843414642122777),(371,114859759342597481028821024),(372,8523377642991458009202),(376,616563055457122893113695993998),(381,1121502420691329057),(383,16577650802),(386,11437499272096421175334),(391,96723363592960381469196320),(392,7084337948808533295243),(394,19647258430245742634549270),(396,139102986379445),(400,123617129618052973334986786),(409,16712130674),(412,136905640812658),(419,76171477090079192420450460),(420,4685689757393953241241532473016346),(422,75264709114055404201541816),(425,284754017687192385712879280150),(429,6899906540717217112215),(431,647192),(437,792726998207422479),(442,1135009371148263485),(446,460560846853634004508767567904),(454,8412584596254762442899),(455,537320987417808517285672173590),(460,139104664068210),(468,2031736),(470,41210794242765746707116170845707354226),(476,1108012516490420390),(477,86446239747655516996632663),(479,1108012512329228402),(481,14794739153262386675778),(484,1108019663919792242),(487,1139531116678127770),(491,1008911882129981473),(495,564568062428483459448483168406),(497,8412557569709665673355),(500,824254950485975175),(504,37781108803955435071840278),(505,1008885487341592592),(506,869298093920854161),(510,1121523314097250473),(512,15034138713),(514,29319698144468883111936022),(515,65893393987035604224016527),(516,1108019663920054386),(517,1121523315305357481),(518,9334894774494520754291),(524,38386042755045811436402874698680238111),(528,8302039241449922592882),(533,1010270902270517682980363075634),(537,15168282794),(538,15168282765),(539,68917073739274659877347485),(541,1040427732532715665),(544,8338910208300669952146),(555,96720965439677298989531168),(556,15101321246),(558,15033565265),(559,1876047),(562,8412728729587934273681),(564,136904298651807),(565,1103484724587069579),(567,14942159955973048975366),(573,1010262439420710375717817466898),(575,118211795902578),(576,1121530462801936498),(577,76472970792323388858949779),(578,117112149532786),(581,118211661160562),(582,120410684416114),(584,67103463626397585247453299),(586,1108019662846050418),(587,106690950599804599530684447),(589,1859698),(591,16617236399593237087901235419493253126),(595,1108009767442727026),(597,117659959279639),(598,981886983951990811),(599,15101321329),(602,134702255218834),(603,15504007282),(605,12618090910408166268998),(609,309502843506551433487194472470),(611,136128400686889749762659555718424179056646),(613,2535585955985303143781221217329166),(614,14564253847),(615,842271545871089778),(616,134705409581170),(617,86871284777103),(620,1292580927314640918),(626,3579060206902842753046),(629,168796671290074395025922142542957067337753),(634,76473745596112928889045173),(635,123155906428961),(638,127006881923186),(642,74961702850856956573515920),(644,708148853788291758570403495953),(650,104576326557677776622018591),(651,9076838540037326233735),(654,4543799548086983295356200840519712),(655,15503966322),(657,124257364730029),(659,6899902034917157068915),(662,990912328639266843),(669,139104933027954),(671,122408351372412926619615298),(674,16577781874),(675,1026944424931451080),(676,1013430327044579443),(679,299616249518986732075724759071),(680,1026942225773822109),(681,1139532766213939354),(682,138553633513674),(685,8412728729588001382545),(691,1135030266232520905),(693,1040456872812445810),(706,986376289995956359),(707,136905641074802),(709,9187451427393482580082),(710,708177872841491411418101768224),(711,15436898419),(718,96218408804491),(719,76171514222283411542409331),(722,277330306866150144393750085666),(725,1818839),(726,12987052816778924843040),(728,134702188298408),(730,4464575984432851640345),(732,14899667058),(736,8338910223695779127410),(738,1540350375411466262),(743,61576342396951),(744,13282160193960348811304),(745,13282196222757367775272),(748,554661819595834264948295598105),(750,842273746773524594),(751,136355079848104),(759,37782326473739374294351901),(760,124258371403944),(762,1819515829424324652),(763,1139531116006826159),(766,9150449851754554531870),(767,138554371571884),(772,1884207),(777,36574175444400737622622240),(779,37783101264017565484982304),(781,864793393506418749),(783,1121511768218574962),(787,36574286124867380379582496),(788,123698749366295),(789,76169411027715291604025498),(790,76171477261239070421041266),(791,1121512317907263602),(793,1004388484850630684),(795,127558852591730),(796,1108009767979884658),(797,42041297796418856933272514776873041942),(798,1108009767241400434),(801,13872496542212319518776),(805,5821668117791996939387748397580320),(806,2515308503280075497729613917339700),(807,1013430877135978650),(808,129757875880050),(809,74357940935341041421811826),(810,1121515066753458290),(811,75264044855604722401665196),(812,76473708702630279565082739),(813,9150625517431609147506),(816,810744701695393960),(817,6510223377),(818,76169189644259062029639758),(819,1135043461982617780),(820,5111783788616877406275515687633011),(824,74355800919345115539062899),(825,1135034113382236274),(826,105565264421008),(833,36574286156377732552253472),(857,14351864145614343323654),(858,9150693073077031788679),(859,14499438098204019736582),(860,14499591230488700059682),(861,2312442300355490579888528234397714),(862,15089733908562725388294),(863,42041379166255724235683385800036433945),(864,138553633251498),(865,3449143),(866,3481969),(867,3514655),(868,3547451),(869,1292601819780579388),(870,1116998823077904544),(871,1139534415481421978),(872,3547409),(876,3514649),(877,3547417),(878,282270278373146871828672757766),(879,129757540466897),(880,3416349),(881,138553633235119),(882,3547421),(883,134705007009907),(886,76171477328791963172225138),(887,3547423),(888,1040432131183337622),(889,14942313105852063088706),(890,75264192524140601371189414),(891,10551893412126692392977),(892,1044962121505898610),(895,10884029409635961733186),(896,8412728725739174199456),(897,1108019663919267923),(899,1134973634403524720),(900,3186995),(901,14315123807345938333762),(902,26296202859679909463449626),(906,16926990841650492131688462),(908,3547447),(909,3383611),(910,3416379),(913,14020088512500852293692),(914,711649014735487006),(919,3547457),(922,609134811680959608873823649906),(923,93469629595694),(924,80273610948720),(925,842260551895662620),(926,102816283877515),(929,1116972981198831736),(930,12618009843415447429145),(931,76171477031524700146016371),(932,3383631),(936,284755528881373903497283764246),(937,3514711),(940,1292583126337929242),(942,3514715),(944,1099002566443196530),(945,968380033428332691),(950,8301998709603099066502),(951,3579064710499651502097),(956,36574249186331140179812377),(959,1753174),(960,124259512213643),(961,69823509818040105039192202),(962,1135030266030686301),(963,3383667),(964,3416435),(968,36572035410387666330664985),(969,1139547610426032242),(970,11585118278274758623261),(972,36574286124867380446691360),(973,37783211921949166198521888),(976,1013416029702013078),(977,1116998272918880313),(979,3416445),(980,616563056637872164008528969873),(981,990912328974688403),(983,309520072027714081350872203293),(987,11806208973589243494429),(1001,3914940843157395123115444261830678),(1007,103372345069028722682322966),(1013,103367622153040725921095702),(1014,999905231893684363),(1017,9335174024060434964594),(1023,792728647474864143),(1028,11437526291493953937430),(1030,9187523506429003997359),(1031,1532075),(1033,8412526042863006523534),(1037,1121515066753458342),(1047,819735405792378934),(1050,864771402066083904),(1053,80273610948686),(1054,856711332602670283501880361034),(1061,9298280536463375671411),(1062,134702725243055),(1063,1022417731398590602),(1064,106114483200145),(1065,623996137298067664215922360488),(1066,1135009922649309238),(1068,11806758416042317578257),(1071,1884334),(1072,1425487),(1082,1135034112241164402),(1084,8523229028602338467990),(1089,9150593984536695742522),(1093,1139513521874526365),(1094,15436562490),(1109,1523770),(1118,74357276780479199505956978),(1121,1108012515215155369),(1123,1294366),(1125,1040434330005020807),(1127,626472923849610675058424225906),(1133,8412701704137785655410),(1136,71636972226331059042861204),(1140,1121520566123511922),(1143,1139534415279677597),(1145,26125345419253054536899987026500122338348176130054),(1146,1499200),(1147,10551893411576533925905),(1149,95662813470735),(1150,1139547609016713330),(1153,15101255704),(1157,1139535512979595432),(1158,11843354684208932642848),(1159,106115422871725),(1160,66527970205753),(1162,3383583),(1163,2629919),(1165,11437373169657520209951),(1166,136354475147353),(1167,10551947470165694996502),(1168,1292568830941724704),(1169,1135041810835865715),(1170,3449209),(1171,9335052420824926757018),(1172,1139537711600148594),(1173,26599578134303431016497166),(1174,36574286124865180886564896),(1175,12986944725439260139551),(1176,2892063),(1177,96218407903247),(1178,13909362977973501091862),(1179,770202957992124550),(1180,37782916774043986778521632),(1181,2892091),(1182,544757696257681158551681245323),(1183,819734300642762767),(1184,8681480432176133911903036615426074),(1185,1135031365542469805),(1186,1026940026280878283),(1187,309521584070549424160954171448),(1188,102816082608270),(1189,96718677800160054364004384),(1190,309520072655047512639608127520),(1191,981870488190722141),(1192,86441553801713007995387935),(1193,864776897878794299),(1194,1116971880478400527),(1195,6899870500373311791134),(1197,10551947470165694996494),(1198,9335174022963675013265),(1199,1121520564311597170),(1200,1013406134097330321),(1201,74357276816523389419274354),(1202,11437526296992653131814),(1203,127007150391410),(1204,74355800919351164530925683),(1205,10551974489564368805902),(1206,56523776109121263360934022),(1207,2629947),(1208,1445688469694595114),(1209,309514328670813196232205615135),(1210,1121523312553697394),(1211,73752813929218680074698866),(1213,8412728728488691105946),(1214,69823694294472646213025906),(1215,299616249482075199291347124249),(1216,5050929127934815280489588638212265),(1217,15503966423),(1218,3514721),(1219,16643981391),(1220,309520072249192106574746091552),(1222,3383643),(1223,29319845736440270149648410),(1225,15435956303),(1226,127007150415986),(1227,68916999776633239620542578),(1228,1139536065151606984),(1229,113648325319798655086886968),(1230,68915745429563624255717533),(1231,1040432131049119914),(1232,571997215002210520882378014834),(1233,29319845722916825407553568),(1234,309521584070535900715876286496),(1235,2629943),(1236,19647073926779507122053142),(1237,1062976520485290098),(1238,1414228693312036890),(1239,12654984380961251581974),(1240,16926990787607296603275286),(1241,1139547058120007795),(1242,3449175),(1243,134155922456690),(1244,26599578080260235488083990),(1245,3383639),(1246,309521584070549423609117614102),(1247,2547999),(1248,215418191410521430734661664782),(1249,1121523315372531878),(1250,869290946961080477),(1252,9335173998771533389938),(1253,309519768837001462063827255318),(1254,284755528844462396549617623062),(1256,8191340753263441207435),(1257,12885827648),(1258,1572928),(1259,8191142586633432547467),(1260,16711925874),(1261,1017933924591100018),(1262,9664323600),(1263,86868935172111),(1265,102816149790886),(1266,8191142586083341156491),(1268,129755929600175),(1269,18136064257745605194104854),(1270,1108009763550158962),(1271,851280397144834163),(1272,3416411),(1273,842266599142613106),(1274,102816283836462),(1275,1040432130981970062),(1276,26599578080260235488075790),(1277,15436333086),(1278,76170370253843043344187423),(1279,571995703807907388315243962482),(1280,12886327360),(1281,19647110820264355939139598),(1282,126456722743360),(1283,15436611648),(1284,1135026959375114318),(1286,111834013960417611940257874),(1287,609135416143869414538539761778),(1288,6936818044912748806259),(1289,11806208971939372072977),(1290,2332704912893443004169322554933273),(1291,1116998272918601785),(1292,8043622685486292803699),(1293,76472675504797274000932979),(1294,102816753819802),(1295,96768768565387),(1296,6899902032168378056819),(1297,13872496542762679066649),(1298,9298275992726473170974),(1299,828762947891413043),(1300,9187518998982092554354),(1301,136343804387383),(1302,76171477261233571923066994),(1303,6863008486290155315225),(1304,990912328639144095),(1305,9187586558474799693938),(1306,102816082632846),(1307,15167873163),(1308,136904365744242),(1309,96216797241383),(1310,102816149790862),(1311,66525688438839),(1312,1121520565586559090),(1313,127008291151986),(1314,16712130787),(1315,8191345281055680061587),(1317,103915594293390),(1318,1116979573369020446),(1319,11585073225236054728730),(1320,36574286205931623916429337),(1322,1693481561116835896),(1323,9076622334267044814962),(1324,9076838533437907320946),(1325,8191223659673062449291),(1326,74357424408490929508499590),(1327,8412728729038447386839),(1328,7084252354570109820987),(1329,103367622207080622914215958),(1330,1761439),(1331,1026944424662982860),(1332,4990037331166419951307432337694870),(1334,136352328261805),(1335,33853944717761840547381292),(1336,13872496542762007986201),(1337,113643639274792352479641625),(1338,9187586552975899041952),(1339,309521584070553915114050027549),(1341,102815679758382),(1342,106115020226720),(1343,69823878784448972960481427),(1345,11843327641718031310870),(1347,9150598492536249622688),(1349,76472970819352134455763059),(1350,1013431976714641568),(1352,119311374540934),(1357,1121523315976634537),(1358,1121531563521802409),(1359,3579078226246335963158),(1360,999919527894032538),(1361,10551929440923711389721),(1364,1121530463204991160),(1367,1108012515953549478),(1368,1292566082363932698),(1371,11806479192865420607517),(1374,1022428728394137754),(1376,29319698112917294823981078),(1378,10551803340134145040406),(1379,86871888756769),(1380,23576857725373137717116934),(1383,1425454),(1385,102815746965565),(1387,16926990841650492131721238),(1388,26599578080272879938953242),(1389,1139516820946149533),(1393,981886980864598043),(1394,1589788262728417302),(1395,4612122915974116999197),(1397,12986944724889504055321),(1398,981871590655615111),(1400,1121520017039089872),(1401,10551929453568162258970),(1402,1108001519159402643),(1404,9187586561773535568039),(1407,8043744298621432561863),(1409,9076843046387410714824),(1412,1711502556964552764),(1413,8523395679382683443335),(1414,12765561280205473407007),(1416,3579060207452397232153),(1417,129757540466892),(1421,986394433817034909),(1425,999887088878010507),(1427,10551893412126692425745),(1429,8412584591307564245127),(1432,37783396411922745173434393),(1433,616568497505077240885111349426),(1436,16711999710),(1438,284744042757759830836367278102),(1441,68916963058801972490772634),(1442,792729753094414482),(1447,15503966391),(1450,32946106614362808659296262),(1451,106115221422141),(1452,12765709898993713274909),(1458,1040455772025577647),(1460,1139547609419407541),(1466,11843327642267988451354),(1468,15503941847),(1469,37783211944481459865616416),(1471,1117028513717321907),(1473,14905428604010761609222),(1474,1108012517094400166),(1475,574471886302310373981977960519),(1478,8523395679932774531207),(1481,284752505349182113926925770781),(1483,842259452384034928),(1484,106115422855322),(1487,37783174879836731571675161),(1493,8523395679932774801543),(1494,9076843046387410739414),(1496,11806479192865622130720),(1497,11806479192865622065184),(1499,14462706746241732370438),(1504,139102986281117),(1505,1121520016703463627),(1506,309514329630174497402702397472),(1509,1400667868462891030),(1511,86441553675610017862246425),(1512,837756402579128347),(1513,123159866687693),(1515,12765664862997775466522),(1521,10551929453568162258958),(1529,12987052816778589241376),(1530,98416425255046),(1532,34760233285634986286137366),(1533,12618090910408166268950),(1535,284753715345052483775252078606),(1536,8191178615430451511443),(1538,9335174032858675609781),(1539,1139547609687883957),(1542,16926990841650492131713038),(1550,1121523865061097655),(1551,37783211921949165929889821),(1552,116009685147786),(1553,284752808613717738307371589657),(1556,136352328237113),(1559,869290946491195534),(1560,8412526041763293757582),(1561,123615100291544634567647238),(1562,1026944424931295389),(1565,102816485294234),(1566,139102986313901),(1567,12214460470),(1568,1490998),(1569,29319808829438023770046493),(1572,61577013698615),(1573,29319808829436374502596625),(1575,103366643802266),(1576,103366643802139),(1578,981904030141407378),(1582,1013412731167154318),(1584,124259445063818),(1587,1040428282691272873),(1589,117659959222411),(1590,544755278406032920444406988938),(1595,4990044759108075033841701747089430),(1596,69823878784448976383066262),(1600,1040432681274695830),(1601,788210208669253766),(1602,981890278393331745),(1603,6272586602631016144947),(1608,1035914782559445025),(1611,8302034753247350628511),(1617,837756402579406875),(1618,12987070831177165439005),(1619,12617969311018801094687),(1621,26296202859679909463449614),(1622,8191142586633432514695),(1626,103366643671179),(1627,66498779342142890883367052),(1629,864790096045736000),(1631,9076838540038198575238),(1633,102816753819818),(1635,837732760126152755),(1637,995415378779332754),(1639,139103388950701),(1640,842269349196808334),(1641,102816753770665),(1642,1117015309644677209),(1648,1017933375103950986),(1651,135255434240214),(1654,1013432525933666450),(1655,8523413698176957669511),(1657,96768768532615),(1658,1040432681274704047),(1662,12987016787981905813536),(1664,8597223194668955984042),(1667,8191345281055680061597),(1671,96218878451854),(1672,74961924229805188339589286),(1673,8043744303020015943879),(1674,609122721168231740982466625682),(1678,869293696008462448),(1681,136354474958935),(1684,136354475982937),(1685,117654254461006),(1691,128104850071694),(1695,6899834472126720589958),(1697,8412728727934975844506),(1701,981883686357368970),(1707,11437499272096353927190),(1708,9150693073077031731366),(1709,8191142586633432572043),(1717,8412584591307564245134),(1718,1116991675178483832),(1720,103366643810479),(1721,96768768712870),(1722,711653962940539014),(1723,68915893012529460567990440),(1725,8412728729038313152669),(1726,124806650757288),(1727,8412557571359201657000),(1728,1026919682631073959),(1732,2398324455051618361358),(1733,1121502422705234089),(1734,119860459298963),(1735,2398324453952576544793),(1736,842269348726972551),(1738,75264709168092000109895850),(1739,2398346975798534291481),(1741,9187482952041386860713),(1742,1121531561172869304),(1745,616568496471847874986648084646),(1750,1040432681274720431),(1751,124826055505240290765250582),(1754,1040437628540108969),(1756,8080516174183870578843),(1758,1040437629345456297),(1759,11437499272096421175318),(1760,8375664084311025746090),(1762,925720),(1763,846779546028318867),(1764,1026919682631098536),(1765,122601586999374),(1766,98967590600782),(1776,12550758446),(1777,963872585442344983),(1780,12987052816778924785689),(1784,11437373169657520111647),(1786,981871589849776161),(1787,123159664525401),(1790,123158188507169),(1793,15033172015),(1794,15033811040),(1795,869298093920878737),(1797,869297544030847121),(1800,1013416029702013070),(1801,74355800923858063028699251),(1803,8191142586633432547473),(1804,96768768483467),(1805,124256626532491),(1820,13557440685),(1824,1107989424464371878),(1830,13651113095329869389874),(1832,9664471121),(1838,136904835449001),(1839,75264709168096400438378680),(1841,47),(1842,174),(1845,10551893420373096783894),(1851,12654858277971051143182),(1852,68916999794653686249390248),(1854,1134992875521056829),(1856,981870488190181403),(1864,113643491624268673533354039),(1868,810742502202245148),(1869,98967590600816),(1873,1062973769558474926),(1875,1396214294466838550),(1877,1026919682966642856),(1878,10551803340134145040398),(1880,1139535513248047272),(1887,626472924587570515498925260984),(1888,105560633253921),(1891,136345952133198),(1901,8523224525001234464906),(1902,1121502421430018193),(1905,12081004712),(1907,85769423953953),(1911,284753715345052498618726211606),(1912,14899667118),(1915,1022435325195247754),(1921,117655261159513),(1922,963872581348958266),(1926,15436873824),(1931,711654510547968025),(1935,842273747645841542),(1936,9150625516330956480680),(1937,230),(1938,1818807),(1939,963868737152409734),(1940,12987070831177367224352),(1942,16913318012),(1943,86871888494625),(1945,8486484127351483146333),(1948,2064508),(1954,1414234198319259698),(1955,86445059002895914815307808),(1956,1117015867252408409),(1961,61578489880599),(1962,138548264124550),(1966,2535600816706162261670368614023197),(1967,123158188392481),(1970,76471457997153916479946886),(1972,309520072249192119219465445408),(1973,121510666264714),(1976,1785946),(1981,66526426882126),(1983,79172353925153),(1986,842260551895662704),(1987,66527970140215),(1988,8338928208405595373707),(1990,16912449615),(1992,27808651527885493341773846),(1997,4990044759108075033841701679734806),(2000,27808651491856696322809870),(2002,8302034751047320739985),(2004,1121502421832769696),(2005,119853277724753),(2007,15033172047),(2008,1835104),(2009,14967038048),(2017,11807033199941621514272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476105 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea407c813d0289 0xa5403986790cd6 0x42c02d801f051a 0x93c0af8091012a) (w 0x3e62df86e280e7 0x18aa0a2c2891ae1 0x339c0a2899d12da 0x814145828901f2)) (q (w 0x16c04a809100e6 0x74c69f40738216 0x93c4a4873d0c56 0xd640e98c8281f3) (w 0x3e20a2c13d0282 0x1f9207cc37f05de 0x1d1c6b68c310bb2 0xe7462e8a351976))) (q (q (w 0x5140c4818f01f2 0x77207cc01f06ca 0x252465a80f303a6 0x1cc07c80f3849e) (w 0x16e00f805b0216 0x3e61e385d50b3d 0x3cc6c081451875 0x7c1278949146a)) (q (w 0x1cc02d866b19ce 0x24dc01240f3959e 0x10ec14e8e19051e 0x229a012c2af0122) (w 0x232085c37514c2 0x15346834145921a 0x139c30941538ada 0xdec1da415f864a)))) (q (q (q (w 0x5f622f88b682c3 0x60648f81270eb1 0x42e085837510fd 0x11920d6c51b1995) (w 0x5f41e841b782fa 0x9560be894483bb 0x25ea138c17d1331 0x5f4533428782fa)) (q (w 0xa2e0be8a688513 0x32158c17d0c59 0x5f42a8400d82fa 0xb7e0be8658856f) (w 0x31e2177c17d0cb5 0x5f459542f982fa 0xc760be8d6a8603 0x35da19bc17d1afd))) (q (q (w 0x5f446d434382fa 0xd8e0be8dc886b3 0x265a1b7c17d1cf1 0x5f45a1437582fa) (w 0xe560be89a08703 0x35ea1cbc17d0a8d 0x5f461a43a182fa 0xebe0be83de8757)) (q (w 0x283a1dac17d1861 0x5f432b43bd82fa 0xde0be8036879b 0x120a1e8c17d07c5) (w 0x5f44ce43df82fa 0x32e0be80ca87c7 0x350a207c17d0e01 0x5f4755441582fa))))) (q (q (q (q (w 0xbc60be82f0882f 0xd3221fc17d1b01 0x5f42b5434d82fa 0xe360be838c8887) (w 0x8e222fc17d0f51 0x5f44ae423982fa 0x39e0be80e688cb 0x204a032c17d00c9)) (q (w 0x5f4011448382fa 0x41e0be81068047 0x29fa243c17d09e9 0x5f4545449382fa) (w 0x10de0be84368933 0x297a259c17d0ab5 0x5f406744db82fa 0x5f60788808819f))) (q (q (w 0x10a408a84c7022d 0x13764c1815c898f 0x22a21f1c3e31ae1 0x147a27ac8ad0c06) (w 0xbc28f45038116 0x146e298857c8a0f 0x1bbc1d3893302ed 0x1d450145478e5e)) (q (w 0x57444e4551852a 0x5a416d455991da 0xbba16dc2f30b62 0x258c16d8653078e) (w 0x12dc2a286b1005e 0x13f410986370462 0xb6c4b142ef800a 0x10bc5e184310b22)))) (q (q (q (w 0x29042c3868903ba 0x151417784810baa 0x1431b8231096e 0xeb216dc4fd0426) (w 0x12dc45e89630c5e 0x3ac51642ef8a8a 0xbbc00482e90016 0x141c28f808b0196)) (q (w 0x8c425b8545042a 0x32e16d84fd0c6e 0xb5c4f680ad02d5 0x17940ef84351d46) (w 0x134630841f1ed6 0x32da026c02f0b82 0x5aa056cced035a 0x175433341ad896a))) (q (q (w 0x10240d686390756 0x15403086c1015a 0x2451b87350be2 0x15c40458421009a) (w 0x8c425b8545005e 0x83c04d82db0c6e 0x13628f84fd0196 0x16c41a685f90561)) (q (w 0x2e140cf8209061a 0x12dc2a2843303ba 0x22c34f859080ab 0xac454d8852815b) (w 0x123c02a88bd015a 0x107c329800912c6 0x7741ff840307c2 0x110c4b3819f0a8a)))))) (q (q (q (q (q (w 0x15602684b70866 0x11042dc816b0841 0x1d84055809b08d2 0x1b04242862f0952) (w 0x67c51985870472 0x18e425384330886 0x2ae25b854500aa 0x17fc0f785df0df1)) (q (w 0x259c23f8afe815b 0x1541e3804d0866 0x214c45e40cb896e 0x135c6ac85df0626) (w 0x17fc05681ef005e 0xf1c2198443033e 0x12dc2a28055094e 0x259c6c680cb0156))) (q (q (w 0x1ac202ac4b70866 0x151402a80ab8116 0x2b62628d1280ab 0xac457886890df1) (w 0x12dc2a280ad0812 0x3452056c503009a 0x1401980310d16 0xf9c37c81690c7a)) (q (w 0x16441de86531a26 0x151451c8a9b15e2 0xc6056804d096e 0x1bb41f2848b03d9) (w 0xc415887831a26 0x1b7c58989ab078a 0x140c02684b70a8a 0xce02a865100c2)))) (q (q (q (w 0x12dc01983cb1625 0x140c1e586728067 0x18602a80330bca 0xac4689802f0b21) (w 0x10f421c80ad0062 0xcc281804d03ba 0xf14339403180c2 0x15401985e50a06)) (q (w 0x1af423d40318062 0x1fc04181d5018a 0x246c07b8bd1089e 0x231c5798be31be2) (w 0x1384161403389ea 0x150c60f8ac50182 0x21bc3fb8043194a 0x21c4416887d10ca))) (q (q (w 0x261427a88c70066 0x1cb448a814f1376 0x275403183a30e4e 0x229a019c77f0216) (w 0x1d14794846d11fa 0xafc017889909d2 0x26d43b2830b057a 0x1bac48a8c290d86)) (q (w 0x219c0768bcf1362 0x5bc6fe889d0fb6 0x21fc44d88f5024e 0xdac61d8482809b) (w 0x15bc0db405580ea 0x1fe017857880c3 0x223a056c92102e9 0xd6c56940c1811e))))) (q (q (q (q (w 0x1c9c18b831b074a 0x5d40568915063e 0x25241468075052a 0x19e410788f5049e) (w 0x1a1432285a4818b 0x106c0ee40cb8d0e 0x84c1dc847d0702 0x5a633d8bab1616)) (q (w 0x20ec3928c8311f5 0x30ec1da41ad80ea 0x84e1278a3519a2 0x231a10acf871209) (w 0x67c0488807173e 0x9dc1348a4b10a2 0x381c1e689070fd2 0x1f2415782c708ca))) (q (q (w 0x8c604d8f2310ee 0x8c611881cb0f91 0x3dc03c827302f1 0x180c57188770462) (w 0xe401888c70efe 0x26c2b685710ade 0x32118cf230696 0x386414e8c830712)) (q (w 0x1d43ff83f51dba 0x1bdc0bb8ca30f92 0xa320bbc60302e6 0xc7c0fe83b11e8a) (w 0x1c743618dbf0616 0xd2c0bb86e90dd6 0x26c3018877057e 0x180c2e788768473)))) (q (q (q (w 0x3a9c47442738136 0x17c452c852103fa 0x3ac01786c319de 0x1bac24d807f12ea) (w 0xbec13981770472 0x26c30188e710ee 0x231c1188f230696 0x8c615e841882ef)) (q (w 0x148412288e9051e 0xbc2f88dcd0efe 0x126c03f897501d6 0x270211cc8691e46) (w 0x35cc14781fd00ea 0x212c6e64273848a 0xf341d883890722 0x49c1398dca8563))) (q (q (w 0xafc3e98bd10562 0x3c8c0bb88690472 0x5de357834b0136 0x2b3a11ccab102e5) (w 0x180473188d712ea 0x2eb454d427391b2 0x15c440e42b1896e 0x1f84642819b11a2)) (q (w 0x3ea473242c39136 0x66440b42db831e 0x1a603487db0f7a 0x2b3c2b8860b01c5) (w 0x6d442b42e985b6 0xba405a8e6310b6 0x161c28042e985b6 0x8b4059868f1b3a))))))) (q (q (q (q (q (q (w 0x24469b8291045e 0x1abc6fe8f5f055a 0x3242059c18f005e 0x2a441fe8a050c0e) (w 0x15c403480e30406 0xba416d802f0166 0x10444ba83ea8167 0xeac101803f0bb6)) (q (w 0x10842cc80690abe 0x63c0178571000e 0xfe3578a9d0b0e 0x24469b8af90521) (w 0xfc6fe8f5f055a 0x1abc16d82e90166 0x82437a85c6807f 0x2ce2eb86af0676))) (q (q (w 0x217a101c0311e45 0x80c13e8bd30886 0x102c42f4209805e 0xa32104c27d0412) (w 0x397c56786a70bc6 0x233c3c987f31392 0xcfc04d86af0a76 0x49c11c422f805e)) (q (w 0xe6c0dd807e85b7 0x362c7d481ef03e2 0x824101822f159e 0x28d40bf807e8377) (w 0x8245678fa90376 0x110c791417f8406 0x1abc13381bb97a6 0x6ea104c203005e)))) (q (q (q (w 0x39720ddc02f0406 0xcec60e82371b36 0x25d4480422f8376 0x241c3028acf0c02) (w 0xe9c51787d884cf 0x3ca43b8872f178a 0xba44ba88a085d3 0x1e9c56786970c22)) (q (w 0x3ca43b386010c0a 0x25d447242e98a6e 0xbbe7018acf0c02 0x2622174c26705d2) (w 0x13a43ed836d0c2e 0xbbc3bf85371e0a 0xba6017826705d2 0x239c4518f69111d))) (q (q (w 0xbc13382e91bee 0xba629b894c84cf 0x1abc54e863f04cd 0x180443a890084cf) (w 0xbbe4838605159e 0x99a179c4b71535 0x8240dd822f05de 0x9cc01f820302fe)) (q (w 0x11d40ec86ba85df 0x3c41918745060e 0xbcc50341d986e6 0x1c644dd885503b2) (w 0x169c13187710eca 0x13a41748f2916f6 0x1abc54e863f0436 0x7661a5802f0efe))))) (q (q (q (q (w 0x18143f38875159d 0x99c0ec87e90c02 0x5fc10481bb045e 0x9cc177803f0406) (w 0x93c2c58da283b3 0x2b3c0f786af19a6 0x99c0ec88e70c0a 0x5fc10481bb045e)) (q (w 0xfe139803f0406 0x13d429a85330c99 0x148c10b83bc82ff 0x6ee01782cf0d5e) (w 0x1eda0ecc1310829 0x6c45094209834e 0x22ec00f89928363 0x41c1cc89b6842f))) (q (q (w 0x3ac4a18374820f 0x15d401f8793096e 0x17ac4708032845f 0x914123831f019a) (w 0x16c434984cf03d6 0x77447485d50a2e 0x146429085250b0e 0x28a424087810836)) (q (w 0xbc3578793096e 0x98e28486328067 0x1e437b8ead1bc5 0x142c7a38263118e) (w 0x15b40c985730efe 0x2bac7d742638aea 0x116c7d742678efe 0x99e48a876504ce)))) (q (q (q (w 0x1f8c22d81830b05 0x98c48a876504ce 0x15d42b685730326 0x1f747288aea8307) (w 0x15cc3bf81831166 0x1d942b685750326 0x26e20c1c263122a 0x150c7ae4263888a)) (q (w 0x2b04131877e84cf 0x1ed43d9811b01de 0x1efc1f987b10f76 0x15d40c981830f8a) (w 0x60e2b9877f0ada 0x1bac4da844505c1 0x160c24b88c68327 0x338451b852684c7))) (q (q (w 0x182c167cacf04e7 0x46410942e98b1e 0xbbe5f18af300ea 0x14c42a585ad11cd) (w 0x30ec1c18d4a85e7 0x2e5c50c83610a4e 0x260c12788cb0ae6 0x94c39c430d811e)) (q (w 0x92450842539442 0x16ec55442498706 0x28d44a48dc108d6 0x182c2c780a5159e) (w 0x1ce451b805f00ae 0xabc451405784a6 0x39f4365817480bf 0x2964838825032a)))))) (q (q (q (q (q (w 0xb9c0f3c42d03cd 0x2124052825382b6 0x1ba43d386e11cfa 0x201c4838ab70446) (w 0x5d448a8727061e 0x294130839f104a 0x5d448a8727061e 0x17d2052c825073e)) (q (w 0x1094024826508de 0x56c34e80c30032 0x1e9c0b98b590a26 0x1ca448a898d0dc2) (w 0x98627a853d0e4e 0x2d6428980c316a9 0x1e9412940c38a7a 0x30c3af898d0dca))) (q (q (w 0x109c56440c38a7a 0x56c0ac85130172 0x1eb43d286e5131a 0x2e629e80c30d3a) (w 0x56c17381e70d39 0x5cc37486e10f4e 0x214040807d0172 0xa5451e8acf052e)) (q (w 0x98455b830f0446 0x39f429e80a500ea 0x20941cf8849120e 0xefa03ec8d9100e) (w 0x1bc456740818a8a 0x228c30d8d96810b 0x1ac415781828173 0x1e44482866b0fa6)))) (q (q (q (w 0x209478b80ed0172 0x2e644782bf100e 0x4d409f81190fd2 0x3c8a061c877028e) (w 0x1bc406140818102 0x399479180d701a2 0x6743cc40818102 0x136c48288e70656)) (q (w 0x30e29884df09f6 0x3cbc0ce854d11cd 0xe547914159904a 0x18fc25881dd0186) (w 0x34c41287e9092a 0x2a8417f835901fa 0x56e24680810a52 0xaf43d38b090929))) (q (q (w 0x3dc56283f10dd2 0x16dc110418386e2 0x24940be84bf0d0e 0x192438c89bb0f4e) (w 0x1d9c3b484970c8e 0x16b431387710eca 0x23c442481590656 0x13d441280f70a62)) (q (w 0x14a449389070fd2 0x2414447848d0102 0x56c7a488e71192 0x2b1449885ac82b3) (w 0x239c0ac88071e5e 0x123404085290a62 0x209407b8905111e 0x3c8a0acc15b1192))))) (q (q (q (q (w 0x3cbc48381830a8a 0x14c42a686cf100e 0x241a0c1c825111e 0x60c0ac41e7924e) (w 0x232424680810a52 0x290c791415982b6 0x5664ec887702b2 0x5660ac849b13b5)) (q (w 0x142678abd03f5 0x204246852f02b2 0x126c0fd41598012 0x2040048005099e) (w 0x126c31e415b891a 0x60e0ac86af091a 0x14640b582790bd5 0x3a6c5208247048a))) (q (q (w 0x201c7328f2312ea 0x134429d89070086 0x239c04088f11092 0x5642ba88250ada) (w 0xb4415e815b111e 0x10e27a8183019a 0x1234021849b0811 0x1742021c1590d5e)) (q (w 0xc841ea83290efa 0x95c25f86850d02 0x53c74d87530f2e 0x2b3c18582050e2e) (w 0x32fc31f8e6303fa 0x181c47f849b12ee 0x3dc02189051e92 0xaf416b82d110ee)))) (q (q (q (w 0x23c442480050306 0x232445d856d0d5e 0x5642ba88250ae6 0x3ac40b3404382b6) (w 0x63c79785311146 0x2f8c2be892f040a 0x398c2278445159e 0x1c1c2e58c770b8e)) (q (w 0x1a1434388ff07a6 0x26143cb87eb097e 0x1c5c0a786c70ea6 0x24147a482151236) (w 0x33415e80430102 0x15b447388bb0d5e 0x23242ba882501ee 0x111c57540cd8ae6))) (q (q (w 0x1fa417d896b05c2 0x26143a986c7104a 0x10ac4b9888e82b3 0x79410c85b30426) (w 0x8fc38282a50436 0xdac35986bd0522 0x11403a8083159e 0x1bdc1d1829504be)) (q (w 0xe9c3868cab1cd6 0x212405b80050346 0x239c45d80430102 0x1b1c07b83030ada) (w 0x1c9c38987890e2e 0x15d4412891b029e 0x2de27a85731192 0x1c5c05b81591145)))))))) (q (q (q (q (q (q (q (w 0x15b447388bb1236 0x15cc4648575104a 0xbc406340b78cfa 0x1d41578d370762) (w 0xc0c37b8be30f92 0x1bfc0ff40c781ee 0xf741ed84710852 0x329c2bf8583043e)) (q (w 0x26d43b2830b097e 0x31c37589150d86 0x3dc15e88f109ca 0x31e27a827d063e) (w 0x5662ba856d09ed 0x31e46480c710c1 0x5640638c491145 0xc7c348868f09be))) (q (q (w 0xaf402180cd016e 0x239c2b988bb0d5e 0x2de2ba88250ada 0x68c464816d0fd1) (w 0x26c45180c791ce 0x22ec41280b710ee 0x2de2b9856d0aea 0x37a44cd86cf11cd)) (q (w 0x1c5c0a789850f2e 0xcac3bc8307088a 0x14a42988b39120a 0x232445d888f1e46) (w 0x20443b822b0fd2 0x232402180db057a 0x2dc79240cd816e 0xbe479140cd819a)))) (q (q (q (w 0x36c002800917ea 0x33604080cd02b3 0x239a0adcd8f0fd1 0x209479781a302a6) (w 0x5620b3c18f030e 0x36f42c741598102 0x17fc4078e650bd6 0xb340218b991d36)) (q (w 0x5ae04080db1542 0x29dc0c1cb391209 0x241c43b8531100e 0x20920d1c58f1146) (w 0x54c1248073018e 0x84c371858f0346 0x3994451816704fa 0xb4c1668a470086))) (q (q (w 0x3340ac816b1176 0x245fa80db016e 0x2412039c081000a 0x5142f586b1148a) (w 0x313c12783650d4a 0x239c45181af1cca 0x249c367815d100e 0x21dc523853100e6)) (q (w 0x2dc04080db05a6 0x1ce0ac88c9019a 0x241205bc60b13e9 0xc7c18a40cd8e0e) (w 0x83c07480d3062e 0x12c43368b7e828b 0x15cc3d582f914ba 0x36c002800917ea))))) (q (q (q (q (w 0x2046278e6482a7 0x22ec04080b682b3 0x1e402a87c882cf 0x18842cd841880ab) (w 0x1ba479187890426 0x398c567805517c6 0x13dc46488251176 0x21dc294864f1462)) (q (w 0xd5c31f86e702a6 0xaf406d80731e3e 0x24002815902ce 0x21202ac0430102) (w 0x3622039cf231cc6 0x71c45187c900f2 0xafc45d84150392 0x2e4791408590ee))) (q (q (w 0x214651860b159e 0x20479288770fd2 0x10c02a888f1176 0x11244b54085904a) (w 0x26c43b82630326 0x31c6fb819d1146 0x232441288bb0fd2 0x39dc25f415391ce)) (q (w 0x98c0acc4450892 0x146c294416781ee 0x12f425f846d088a 0x216042815282d7) (w 0x30a05ccca30171 0xf8426a84fb019a 0x21dc05c8927056e 0x14a417c80ff0fd2)))) (q (q (q (w 0x3c8c7318677159e 0x20400480850912 0x21641280550086 0x54a05cc6af01f1) (w 0x21604285730ada 0x3a411584931191 0x2472061cf23010a 0x97c1f680cb037a)) (q (w 0x24147e183df0746 0x272c4838b390aa6 0x15d40408849031e 0x21445d86071e46) (w 0x1c9c10488070f2e 0x10c0618dbf029e 0x15444788770646 0x3544e581e68197))) (q (q (w 0x32c70b81871efe 0x53c3938209100e 0x20419180c31b7e 0x15d402a888f0086) (w 0x21dc0428e63159e 0x3e654187b68197 0x32e45180cb0fd1 0x64e04285751e49)) (q (w 0x239c6fb816b1191 0x22ec04087a10926 0x36fc38b89850ea6 0xcac02a888f0186) (w 0x32c59c89050fd2 0x10c04285751e46 0xbca065c19310ee 0x14a4464899b001e)))))) (q (q (q (q (q (w 0x1e5c06580d501fa 0x36fc38b814f130a 0x2043f480c30656 0x21dc02a888f0086) (w 0x3c8c0c98b39120a 0x295a007c0850aea 0x3c0c2024043841e 0x3e6c48240559192)) (q (w 0x15428f83d3045e 0x12dc43b85450fd2 0x1f2202ac8c90456 0x3b9c0d9838d1c0e) (w 0x81402a818f1d82 0x141c4738df7197e 0x3c0028031096e 0x1562a280430fd2))) (q (q (w 0x1c6419c817d1209 0xb8416887550792 0x10ec46481fd076a 0x141c65f80911a1e) (w 0x22ec24d845d088a 0x10c43b87e9000a 0x10e2bd80550a8a 0x3c021803111cd)) (q (w 0x22ea018ce651e46 0x1afc4838537039e 0x1fa40b788d91d82 0x10e781857b1192) (w 0x8aa02ac1b91c2d 0x15422e89cd00da 0x1fa47318f23159e 0x10c46482170af6)))) (q (q (q (w 0x4ac00788d90062 0x1b619181b08087 0x2a1c483856118d9 0x1fa4464867d04da) (w 0x3c8c0c380c90306 0x6f460088770012 0x10c473812b0ae2 0x232400788d908e6)) (q (w 0x70473240818062 0x239c2b88081010b 0x212021c12b0086 0x258473240818ae2) (w 0x1ca040c08101a2 0x1474074808585a6 0x253c773875106fa 0x11cc04088e71bee))) (q (q (w 0x3c46c80311192 0x74460040818086 0xdf428e813d0136 0x11cc4738df7042e) (w 0x69400788d91192 0x30e40387e90f92 0x47c79183490131 0x634042888f0c36)) (q (w 0x1404d80fb1146 0x69400788d90012 0x15c440387e90f92 0xc402180810186) (w 0x26619180f8810b 0x14c43a985c50069 0x11cc6df8a150e2e 0x14442988c968193))))) (q (q (q (q (w 0x1c843a9875d0fbe 0xecc4828365149e 0x70c064831f0656 0x69408f80991146) (w 0x11cc43b85710f92 0x34c05b88ba8133 0x8ac04c888f0f42 0x201c04080c3010a)) (q (w 0x1fa401888c90086 0x2412064c00f11b2 0x1b459c87271b5e 0x4ba036cacf10be) (w 0x2dc42c859b057a 0x69400488bb19c2 0x324451806d0646 0x8ac4038099111e))) (q (q (w 0x30c2b8808510ee 0x232404087c90086 0x3c46c87e90062 0xc0c078809880db) (w 0x2140398876810b 0x34406b8f85111e 0x201c04080c300da 0x236400288c90086)) (q (w 0x299401887e9001e 0x23448b8be28087 0x206007820280db 0x22ea042c1011049) (w 0x2b8c0db87c9164e 0x1b1c0078043104a 0x2407f867b1282 0x2094571809b1146)))) (q (q (q (w 0x266447800f0086 0x2b8c4a086c70775 0xdb40078043104a 0x30e04d88a3111e) (w 0x19bc482897f0fd1 0x26446480810186 0x2364021882515c6 0x228c447836d001e)) (q (w 0x9640eb40c98136 0x13c197832d0e4e 0xc540c087e9122a 0x324074817305b6) (w 0x23c404c88c908e6 0x2b8c1b6827f0102 0x228c4478043104a 0x13e00788d90136))) (q (q (w 0x232479181450185 0x2b3c02786af0ade 0x223c571836d04fe 0x3c021882511b2) (w 0xe2027c09b1146 0x23c7784099816e 0x13c09982d30132 0x140998f64809f)) (q (w 0x19ec055408f8012 0x13aa04cc04f120e 0x26d421184bd09c6 0x3bc3758f910302) (w 0x236447884730776 0x13d43f4888f104a 0x2ac04c88c88157 0x5542bd8043001e))))))) (q (q (q (q (q (q (w 0x241c047809b0102 0x26c4518101009e 0xa62027c043104a 0x84c567408f8f12) (w 0x10c30584d30133 0xafc4f4888e8157 0x1e43058c0d159e 0xcac12a84391176)) (q (w 0x13cc1d089050b2a 0x15bc0cc84f90512 0xd40328f228187 0x21dc040856f0186) (w 0x20943f487c9009e 0x2ac45d40658086 0x3e44058888f0232 0x13c43b86290a62))) (q (q (w 0x20943f487c90332 0x19446484730086 0x2ae00788d90102 0x137c5ff80791175) (w 0x19446480ab006a 0x3c46c87c90332 0x10c41287e90102 0x398c1778ace806b)) (q (w 0x2a8c5718065904a 0x287468e40ab904a 0x2b8c1bd81610766 0x10c412800f0232) (w 0x2f5c22688ba8187 0x66c45180c302f2 0x1d3c37789f10156 0x18a426f8bfb0eaa)))) (q (q (q (w 0x21dc01a8043104a 0x236404087e9009e 0x2e42c740ab801e 0x3dac1368555120a) (w 0x22c2cc89070756 0x11cc05584b3000e 0x20400788d90012 0xd43f4804f10ee)) (q (w 0x2ac03088c88157 0x2b8c59e4035806a 0x23dc45d40ab911e 0x2b3c06c8043104a) (w 0x1f2419180ab00ee 0x63c0e488a3038e 0x13c43b8629006a 0x3c02188250102))) (q (q (w 0x112c45d40358fd2 0x11cc027cbd70982 0x26d437489f111b2 0xd474081730dd6) (w 0x1de0218825001e 0x1dc464856f0b55 0x18a402180351e5e 0x1f203bc043104a)) (q (w 0x65400788251d02 0x1f6021809b1146 0xd2418f8af514b9 0x277c1308acf1762) (w 0x3a044248005014a 0x39f40218195104a 0x241c29e809b1146 0x3fc403800f11b2))))) (q (q (q (q (w 0x1f4447867b0012 0x1dc43b80350ade 0x11cc7a980b080fb 0x241c29e807d1192) (w 0x2094740880711b2 0x26c4518195001e 0x10c01a807710ee 0x10c7a9882480fb)) (q (w 0x27c44da804e8103 0x2040b986e90dd6 0x209474088d908e6 0x26c4518195001e) (w 0x10c01a807710ee 0x103c2ae8594806b 0x1264144404f8116 0x20601a88c900fa))) (q (q (w 0x3fc26b80db00e5 0xd4464867b0012 0x1f4045807710ee 0xd600782030102) (w 0xf0a039c4f508dd 0x13d4379407d89ea 0x29627a870a8103 0x1ada058c4f50d65)) (q (w 0x13d461940c389ea 0x32e27a8a6e8193 0x2068c4f50a7d 0x13d436e400189ea) (w 0x35e27a849e81a7 0x21a06cc4f50449 0x13d4479408789ea 0x3ee27a84c681b7)))) (q (q (q (w 0x325a07fc08b1519 0xccc51941018ae2 0x42626d81088257 0x296206ec19701b9) (w 0x6740b6412f8a8a 0x58600f822e828b 0x25f20b5c1f50491 0x19bc029402f805e)) (q (w 0x16e532805a80a7 0x5b607b84d915e5 0x3ea0c1c54d158d 0x2c405241938656) (w 0x29618386430582 0x187c19a8af518a9 0x15b410141978caa 0x69630580388347))) (q (q (w 0x2b3c01c86030181 0x22fa0d2c34b034a 0x22bc45887dd0152 0x26c5008e6b1182) (w 0xc7c51340a984fa 0x1c7439383a306a2 0x6be0ba86e9122a 0xd420d8c63f0e05)) (q (w 0x228a025c34f0096 0x26a43f44085810a 0x27944eb80e9031e 0xee43b88a30076) (w 0x6540dbcb750749 0x223c451861b1946 0x228c0ad8824832b 0xee43b82950076)))))) (q (q (q (q (q (w 0x1fa419180ed0155 0x12fc00b80da82b7 0x1b1c3a981170176 0x3b448d87170db2) (w 0x2ec0098000802f 0x35a000c045022e 0x160c1fc80130a6a 0x261408b81150afe)) (q (w 0x2b5c02287170db2 0x3b40ce8c0d060e 0x4c09280fa808b 0x5cc4b5857f0b06) (w 0x1b643638985022e 0x263a009c0ed033a 0xb1409285350c3a 0x1b5438480b100fa))) (q (q (w 0x2f425080e50da6 0x45c08a83fb002a 0x34a03ec2e3033a 0x6c29a83f7014a) (w 0x25ac2bf8583024a 0x1b6c48a877102e6 0xc24171807d0dae 0x1e7438b8a230d0e)) (q (w 0x67407680450026 0x28fc45f401389e2 0x1f604887be808b 0x41a052c1b30139) (w 0x62406a8161004e 0xa7449b8835030a 0x29f450388f51c32 0x23fa013c091051e)))) (q (q (q (w 0x91433040bb840a 0x63c14780270176 0x181c0528091036a 0x180c02f88070c06) (w 0x9e05281b50352 0xd1205dc2111e45 0xedc53e822d079a 0x26c15780bb04d6)) (q (w 0x29401388970122 0x17a013c1b5031e 0x24414882af13a6 0x2940d987be814b) (w 0x2944ee81b5004e 0x231c0da81b3004e 0x1ce2013ce65033a 0x2d2052c83b0c06))) (q (q (w 0x9c49640bb804e 0x1fa4473832b0e0e 0x1de205ec877120a 0x22ec05e888f088a) (w 0x24d434240bd8cfa 0x2f4301803d1102 0x2f6078832b0cfa 0x33601e86030199)) (q (w 0x21a2069ccc710ed 0x1fc15e82bf05b2 0x3562b785770ae6 0x121a06bc577118d) (w 0x36e1c98c070aca 0x33d412882ed05b1 0x132072c99f041e 0xec445581fd06da))))) (q (q (q (q (w 0xbf442685c716f6 0x137c264863f1246 0x1a5406b86930d1e 0x15bc2bb857300fe) (w 0xa7c44b404d8d5e 0x22ac083c36d024e 0x2b3c1b283b11ae2 0x16ec4f141859cc6)) (q (w 0x2f3c3ee41a984e6 0x22ac093829f10d2 0x1340c2864b0352 0x1fc7318acf19ea) (w 0x35c2b785770ae6 0x1362b98f711e46 0x241c403888b15c5 0x61630180dd053e))) (q (q (w 0x284455888b0ff9 0x1dc437787dd179e 0x35c26f8c410afe 0x15cc7b88e63159e) (w 0x9146808cce8143 0x301434985d71b9a 0x1abc0c288c10142 0x2b3c67a804d01ae)) (q (w 0x3c8c2b98f711cc6 0x1f7406a8d88809b 0x61403a8869112e 0x334c12882911156) (w 0x3c8c19d8c67040a 0x15cc7b880d7009a 0x2b5a050ce63159e 0x1f7415f818581da)))) (q (q (q (w 0x49c14f81b390d2 0xcd417a8d711156 0x7067318acf063e 0x2b3c1e680a10015) (w 0x1347b881c11cc6 0x15dc2b9807f01ae 0x3e8445540a18ade 0x17e42f68413081a)) (q (w 0x267c14780751e72 0x35c79180a1048a 0x3dc42b7857700fe 0x2867318acf0ae6) (w 0xa7c40383e315c5 0x2b20e7c60301ba 0x1ff444b8617023a 0x35c40b5890f06ca))) (q (q (w 0x746122828f00ea 0x22ac4ad89bf0609 0x73c45d886903a2 0x267c14781fd00ea) (w 0x3dc40f78245051a 0x132a0e8ce63159e 0xa444558075020e 0xf34005820519a6)) (q (w 0x2b3c0e080a103a2 0xc7c7918e631ee2 0x15dc2b9807f009a 0x352026c0d70ade) (w 0x1c741aa80d30c06 0x366c03a895b0dd2 0x81411f82510522 0x15bc2bb807f18ce))))))))) (q (q (q (q (q (q (q (q (w 0x3dc445581271e46 0x36a050c0d70ae6 0x28243fe80d58632 0x253a06dc5310ae6) (w 0x36c301890701aa 0x3dc429c85370a62 0x93c05040d58ae6 0x3c8c06a800b18ce)) (q (w 0x3cca050c04d0ae6 0x36e5048f2d0c0e 0x3dc429b8f8d1411 0x41c5e081f6820f) (w 0x2b3c0508f710a72 0x15cc02685311cc6 0x8cc11b8980809b 0x30f400540a18d5e))) (q (q (w 0x15cc29880d5020e 0x3c8c7318acf0142 0x144c62888aa81ab 0x16043b2898d161a) (w 0xaa471c8e510826 0x7067318acf04de 0x1f742bf80ed15c9 0x1a4414f84df1882)) (q (w 0xd746618119066e 0x1abc426824f189e 0x3dc406a81c10016 0x2b3c050857301ae) (w 0x7460268f231cc6 0x186405182290ba5 0x1ddc1e08425084e 0x21c0588ac90cc6)))) (q (q (q (w 0x144400c804908f2 0x1b140ba8173161a 0x1dac37786d1131a 0x22ec09387710eca) (w 0xc7c0d940199072 0x24e44608c0516d2 0x183c26f82af112e 0x642c0857f08ba)) (q (w 0x1abc093829f1176 0x3c8c2d982950cfa 0x225a00cce63159e 0x46426f829f1346) (w 0x30ec1b283770d22 0x213412781d11986 0x70400580191156 0x3dc456780a101aa))) (q (q (w 0x1fc3578f231cc6 0x35c2b785770ae6 0x15bc7d8804d052a 0x13619581848033) (w 0xd52050c8791901 0xafc051c9651476 0x5d403a8955127e 0x2c648a814f0e36)) (q (w 0x180c3e4891d0edd 0x61602687dc81ab 0x35445f8869190e 0xc120d9cf71024e) (w 0x285c43483a7134e 0xabc01d8603112e 0xa146308a370366 0x1fc3578d5903fa))))) (q (q (q (q (w 0xee0f88f23052a 0x3d41aa8047010d 0x90456b871b08f2 0xe9c05682bf0e4e) (w 0x20e444b8a1710d2 0x56c02f4047824e 0xabc023860310ee 0xa541a5807f013e)) (q (w 0xec2cd8f7104fa 0x15bc06b80191f66 0x61201dc5770ae6 0x22fc4348047857e) (w 0x1fc01d80d500bf 0x3ecc00c856f0aee 0x35c2b98f71024e 0xaac153800a8077))) (q (q (w 0x2c439383a6813f 0x2b2058c897142e 0x1f2445187a300f2 0x2a058c0b10c06) (w 0x27c05882ad0552 0x15bc2bb807f0076 0x3dc409382950032 0x2b201dc0d70ae6)) (q (w 0x105c18f89f700ea 0x83c4b482951c26 0x2841888ef6813f 0x3c8447a809f03ea) (w 0xec04d8969041e 0x1abc7918f71024e 0x15bc2bb857300fe 0xee1a5801901ae)))) (q (q (q (w 0x3992026c2bf0099 0x184c45d403b8076 0x22fc3ee8ec70662 0x3ecc04d8897013f) (w 0x312c05f40b18032 0x23c4424836706d2 0x6bc0568f71123a 0x86c11d820b17ea)) (q (w 0xa441b182d900ea 0x39418f8a6d04a2 0x33d44cf820f11ea 0x1abc05886031e46) (w 0x3ecc01d8e6504fa 0x15cc2b780d70032 0x49c7b8403b8136 0xee2b980d70076))) (q (q (w 0x303418384490355 0x8043f08cd50656 0x21b415f886d11ba 0x2b61a58127095a) (w 0x2c6527896f0119 0x180c05fc04d0fd1 0x35c00c803b015a 0x15cc2b7857700fe)) (q (w 0x180c43b89051f66 0x2b402f80190076 0x15dc2b9807f0076 0x3ecc00c80d70ade) (w 0x5d403a8a3c8077 0xec44080d70d8e 0xd0c0468896815b 0x6445f8d7106ca)))))) (q (q (q (q (q (w 0x2b4396803b1102 0x3561598f22815b 0x2b601d8881015a 0x372c08e83e30ff9) (w 0xb62072c0d50972 0x83c121824d066e 0x386c67040f5933e 0x21a407a811d8b1e)) (q (w 0x1fc06a80e5015a 0x35c2b785770ae6 0x2b6732803b1102 0x39630581cf159d) (w 0x200444d8a7711bd 0x242c3c280e510da 0xea41f182730686 0x182c56780d51ae2))) (q (q (w 0x3ecc00c80d701ea 0x2b43058acf01aa 0x15cc2b7857700fe 0x15dc2b9807f023a) (w 0x2b43058acf0ade 0x27ba056c03b1156 0x84c627830d09a6 0x1fc7918807016e)) (q (w 0xec455856f0aee 0x2b3c06e86030ae6 0x35c14f81190c16 0x182c56780c11f66) (w 0x52a05bc03b0c06 0xebc03a8c4f01d2 0x31412789490232 0x398c0e08acf041e)))) (q (q (q (w 0xa5404d88971e46 0x3ecc01d80ad1156 0x4a056c0b701ae 0x3b1c02280ed153e) (w 0x22fc05688690fba 0x35c05b88b51072 0x3dc401d8fb30032 0xe1c50d40138ae6)) (q (w 0x41c4a780c1049e 0x1fc301860b159e 0xec455856f0aee 0x4c29885731f66) (w 0x286c08c80c48033 0x2b3c791824f189e 0x28243fe83871cc6 0x14c47b885390032))) (q (q (w 0x3ecc01d88ab0026 0x15bc2bb857300fe 0x49c43f401381ae 0x67405a40199136) (w 0x1f4201dc0131f66 0x4c7d9803b004e 0xc640a640138aee 0x2b648187e28077)) (q (w 0x4c33b80290a0d 0x13542de828c816f 0xdc25884a50d1a 0x19b4011845f1f4a) (w 0x7bc134827509f2 0xabc009839b068e 0x1841638e0705ea 0x3a6411689e28047))))) (q (q (q (q (w 0x8c4ab8e0b0322 0xabc53280bb015a 0xb1c0c78e0705ea 0x9c42c9402380c2) (w 0x13c23084630512 0x8e0c780130046 0x2ec05681990139 0x3ec453288c70046)) (q (w 0x1a2011ce650176 0x8c6fe806300c2 0xa4c11984168047 0x9c70140378522) (w 0x186096893c809f 0x38a04ec0770e71 0x299401140ad8c06 0x180c01a80a48047))) (q (q (w 0x2f8c00d830a806b 0x31607b8915029e 0xec206ac98515d5 0x35e4878343079a) (w 0x2bac222844913f1 0x4c3bf40dd892e 0x3b64878ace81cb 0x3a8a07ac243159d)) (q (w 0x1c9c4c6883d04ee 0x2b3c25b88e70536 0x4b60098400823b 0x49c0c0844b02d9) (w 0x52e46e88bf08e6 0x2d20a6c4ed0751 0x3940b6c3a909da 0x2b8c0378aa28303)))) (q (q (q (w 0xe423980ef0c06 0x1be2b68f710ada 0x3940968459034a 0x93c4268d94830b) (w 0x19a0cece650d5e 0x15b42eb800b02d6 0x35a0b5c5710116 0xad41a08d7d054e)) (q (w 0x11cc0b586931606 0xba45678f710172 0x4c35786030c16 0x15c4463806f033a) (w 0x60407281850ada 0xe426f812d0116 0x223a037c0b5025a 0x2e62988ae3142a))) (q (q (w 0x3dc405c83791421 0x310419e80cf0016 0x228c04d8a750cd2 0x44c0a688c70336) (w 0x15c4045856d0d5e 0x63c2cc80130efe 0x12bc26f800700de 0x4b425787e9025a)) (q (w 0x1c0d1812c800f 0x2e0098578800f 0x1cbc37786db01b1 0x2bac56087710246) (w 0x2e61b689a480df 0x33e06d8b311e59 0x36e005801f1e45 0x229445f8145104d))))))) (q (q (q (q (q (q (w 0x4b630981528227 0x15d408980130662 0x26c00380e501b6 0x1a1c2e58b86829b) (w 0x151c3aa879f097e 0xcc43058acf041e 0x23ac4598f0d01de 0x15d447a814d103e)) (q (w 0x53600380e501b6 0x6644d801912fd 0x22fa0b5c9af17f5 0x60643d882701ba) (w 0x6040c2c32b1881 0x5343bf80db0aea 0x22020d5c0070026 0x15fa0d7c86501ba))) (q (q (w 0x261400e8aeb01f6 0x1c5c38a81230db2 0xafc02688b51072 0x310406e8c231b7e) (w 0x15d40c084ab035e 0x4c0a6877f01b6 0x60207dc1ab000e 0x1dfc06d8575025a)) (q (w 0x6ac0038013029a 0x2c6c15e8016825b 0x225c0ae827b02aa 0x4b462080dd1072) (w 0x1dfc00380fb0696 0x36c2858013029a 0x35438b40178356 0x3566118dbf088a)))) (q (q (q (w 0x36c2ba8017118d 0xafc2278714802f 0x29c2ac40fb9846 0x2454492872714e6) (w 0x3ec44382ef0dd6 0x22cc195860b159e 0x5c40f88eb10de 0x1dfc06d85750956)) (q (w 0x5e0098007029a 0x5c06dc0271f61 0x17e4125819e802f 0x24a4097802f087e) (w 0x1fa001c0030026 0x1ad4052402f802e 0x126c7318003159e 0x184c35780311e46))) (q (q (w 0x2cc2001c0070662 0xc644088c11412 0x344203fc0cf1119 0x33e1078013096e) (w 0xc43058acf00fe 0x33c56740318006 0x2b3c106873a80ff 0x213c30485dd020a)) (q (w 0x2b9c16a873d096e 0xc42e080031e72 0xea401788f50662 0xe00b80070026) (w 0x22ea017c1131199 0xcc430980e5028a 0x15d447a88c7005e 0x26c00380130006))))) (q (q (q (q (w 0x3c340678e048007 0x3c32001c003002e 0x23d40da804f00fe 0x31da001c0170006) (w 0x540c9402f896e 0x1d9408b83090afe 0x26ec09186db0e32 0xb8456c8b110eaa)) (q (w 0xbe357802e802b 0x5fa018c0030309 0xa0453882eb07f2 0x45408b857f1e52) (w 0x26ec36d87650f2e 0x3c417084050eaa 0xf4c0178f2280ff 0x4c3bf80f100fe))) (q (q (w 0xea40188c411ee2 0xc60018017000e 0x182c25b81bb159d 0x27fc0fe812e80ff) (w 0x182c38c8acf02fa 0xf4c16488b30eaa 0x1dfc0788f0d005e 0x33e437832b0026)) (q (w 0x33c786807f1165 0x5c003803111d6 0x16d445c40318006 0xbe19583d3005e) (w 0x45400081570afd 0x26ec37786db0eca 0x2b644fc80150eaa 0x20e4017832b05c2)))) (q (q (q (w 0x60462080dd116a 0x1dfc00b8007118e 0xc42ba84ab0a16 0x9c7d880030026) (w 0x6440b40019f62 0xcc447a8c288007 0x2fec53988de802b 0x221200bc7550f3e)) (q (w 0x16341b68019937a 0x2062001c0030746 0x15b4009860b0152 0x23d2017c5710116) (w 0xc0178acf014e 0x5400b872f0dde 0x15c407283a90116 0x26c00380010ada))) (q (q (w 0x1cbc05388148007 0x182c3cf836d159e 0x205c5268a73134a 0xc07788291032) (w 0x22c1d48c410136 0x1c00080e50ae2 0x1632001c0010346 0x1c646df80650032)) (q (w 0x12bc19580170dde 0x15c4045856d0752 0x4072800301e2 0x42b68203000e) (w 0x425789048007 0x229c0cd8828802f 0x5600a89bc8033 0x2b3c3c38a0d16c9)))))) (q (q (q (q (q (w 0x208c305879707a6 0x43c0778a73128e 0x181c00c801501d2 0x26c16180e308e6) (w 0x1dfc2b8808b000e 0x5c000856d0026 0x3345288f70802b 0x15b400b80151882)) (q (w 0x4c3bf80010116 0x42b680030406 0xa0c1c480e68003 0xe42881c90766) (w 0x43ee800106bd 0x567938dac8003 0xce44af82cb1665 0x4c357805306de))) (q (q (w 0x6609481dc802f 0xbe00986af032d 0x4c35785d70561 0x5600a80a08063) (w 0x2802029c16f0015 0x302032cacf13fa 0x1940038f711dde 0x3bc029808b095e)) (q (w 0x14a032c0130efe 0x196032807f8406 0xc8c551812501b1 0x222439786ef0db6) (w 0x1d54432887f1062 0x29e0778bfb1dde 0x1b64363872701b1 0x2b5c38b814f0246)))) (q (q (q (w 0x221419182bf1b7e 0x20fc469889b10da 0x19403f80ef014e 0x19600380130efe) (w 0x29e03281a500a5 0x1dc33a8d9100ad 0x20340d485bb0072 0x12bc620824f04e6)) (q (w 0x28d452583b480af 0x3dc45088bff00ea 0x194003824f00ae 0x14c00980a70efe) (w 0xb3a029ce650002 0x29c029858f0c12 0x8e2029c07f00ca 0x8fc2f3836d0a5a))) (q (q (w 0x180c1f484a31102 0x3ce44e1850116ca 0x54c00a8e5f1d7e 0xae4720881b099a) (w 0x23d410780a1066a 0x15b40b780010d5e 0x7404340158026 0x308c09181210cc6)) (q (w 0x3624191870d00de 0x22d441c88971166 0x31044558603057e 0x1dfc077816f02a6) (w 0x15b4003801500af 0x4c3bf80ef00a6 0x154401b401584fa 0x2cc70981f9063e))))) (q (q (q (q (w 0x4c35788f5041e 0x1c13e801500ae 0x3bc029856d0002 0x5673280130efe) (w 0x93c4f485251875 0xaa01bc1f50bfe 0x115a015c20f0222 0x21a419182ef122e)) (q (w 0x93c45788970056 0x400981530c06 0x14c00a856d02de 0x200acf231cca) (w 0xca015c01501d6 0x110c095863d0032 0x12dc2f8841b0a42 0x142c33e86af0062))) (q (q (w 0x39940b780010ada 0x3c8c00a80530056 0x5400f88c6802b 0x12dc05740199e46) (w 0x6c434d402b8002 0x3992019c6af0a1e 0xfc00b8013038a 0x44638575096e)) (q (w 0x398c0b08ace80a7 0x4463805300af 0xca00ac019002a 0x3c8a00cc98d0f4e) (w 0x10c40ee4015802a 0xce35785670c72 0x1a4476d858700c1 0x14e00086af021a)))) (q (q (q (w 0x6639380190e51 0x43402981651db5 0x14344d6863c80a7 0x1c9c00c846d0e36) (w 0x14c18f829b023a 0xf5c567836d0066 0x26542e081c50826 0x23d400986af096e)) (q (w 0xbc01588ed00d6 0xfc00b88e70586 0x40c78f5f00a2 0x5447a81b50ae2) (w 0x15b42ba8dfc802f 0x5840278ace8033 0x46fe801f002e 0x231a00bc0150032))) (q (q (w 0x15c425788a30336 0x281a00bc015002e 0x3c342b889fb0336 0x5600a8017004e) (w 0x4c357833d03e5 0xc9c5db40178002 0x15c00540198186 0x2e00a809b0002)) (q (w 0x31418380190615 0x1d9409181210e32 0x39445758ac10ee2 0x199415f838907ea) (w 0x2b3c04d8c411156 0x67200cc8b31072 0x180c00c803717a6 0x231c7318153159e)))))))) (q (q (q (q (q (w 0x1dfc0008007002e 0x2c2ba84ab0b66 0x5e00a809b0026 0x22ac56782ab02ed) (w 0x212c0ae88c71cc6 0x26c00984ab0002 0x5dc06b88808033 0x54c5678603054e)) (q (w 0x6477188c71cc6 0x15d42558001002e 0x5404d80130016 0xa3c118863c802f) (w 0x2b3c2908245054e 0x126c7318c41132a 0x231c07580311dc6 0x1abc0058575002e))) (q (q (w 0x5404d877f0002 0x1f22005cf230026 0x2ffc5678079058e 0x1c01c8f711cc6) (w 0x116400980150efe 0x1e005856d095e 0x398c43b80ed0155 0x1c18f833d01ce)) (q (w 0x15b4000884b08b2 0x15c425584af0116 0x5404d80130016 0x2c2b682031e46) (w 0x39a005c0db000f 0x20044288003067a 0x46fa881d0322 0x15c42b68007002a)))) (q (q (q (w 0xecc1c480668007 0x63c00a809b067a 0x15c4045856d000e 0x21443e440178002) (w 0x66400b80e700ce 0xc23984af08b2 0x1dfc00380011096 0x15b400980150136)) (q (w 0x3c8c00585710116 0x2d4005856d0406 0x7fc03986fc8003 0x1e0af88d88007) (w 0x2252005c0f71aad 0x2214440888305ba 0x184c41240138efe 0x5640b88270bfa))) (q (q (w 0x224a00bc0f71ddd 0x22fa00cc0f70296 0x23e200fccfd0b5a 0x45a740278502) (w 0x21a44a588c08057 0xbe44b8881117e 0x19dc018c0010d61 0xde000851e8067)) (q (w 0x17c301815b10ed 0x3dc401588ab024e 0xe40b780848073 0xe40b780ac807f) (w 0x19fc0474039807e 0x5c4a8870d0dd2 0xdc01c89d4802f 0x114c2a085808073))))) (q (q (w 0x1744068877a807f 0x1e6c34184ef044e 0x1142027c641134a 0x344041845507b2) (w 0x18940ed877300e6 0x14a4295846d0826 0x32a028c0010a62 0x160424e825d08aa)) (q (w 0x1444d1869b1272 0x1e9c4c2834f007e 0x48438d87490f0e 0x1ca439681190246) (w 0xafc5d981b70e4e 0x3f86da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,252553672137058329290067755014),(3,539778430713542864487787716640),(5,93695994163116321102151711),(6,98967590600851),(7,14698045552),(9,5111781306087596138159010994724922),(10,614076294640216583453972627486),(11,20106906138682655983248190103999471642),(12,5030577379782221039558510847983647),(15,106394622220108017693286432),(17,1761313),(18,69822587314175193117843601),(19,206724829847640),(20,74357129242571347149774963),(21,1892535),(23,792357796619728951528634564640),(24,246),(25,1892567),(26,123704320245839),(27,1892466),(28,9150625511933514039327),(29,76473708666583888547807389),(30,1135043453391888462),(31,1342559640409099816607482492377425691443616852261189451807),(32,9298276029017134923869),(33,10671513712),(34,136344676802615),(35,299616249002333765229783277594),(37,1414163272303001611),(38,299616248301339463385859964953),(39,11419330893280690195792429581101360963097230450720),(42,8191142586083542515857),(44,96768768655499),(45,614088081851501869255638278190),(46,37783396492986988307603485),(49,105563720744993),(52,105563720646689),(54,299607786041985620508739362830),(57,1823976541990764550),(61,85767141728287),(62,788217355561451536),(64,1824012830304206920),(66,105563720384545),(67,193132550029904561722414415878),(68,999886538987937931),(70,11806461178467179749408),(76,102814673125422),(77,1581239),(78,8301656403592872853559),(79,1116946039136854048),(81,52178486814857015110190098567072727066),(82,9799024774),(86,105563720392737),(88,299616248522722925113529073690),(90,24),(91,1040451375119589511),(92,309521584070535900715809177632),(93,794657),(94,41875225587544773174228842652251906073),(95,299616250256712362242032787482),(97,1769933346462318598),(99,8265105176920089698335),(100,15089702383366206349318),(102,138555109056627),(105,837769593967476787),(106,156546007458148055864755836975851614969878),(111,12987016787981905428497),(112,19109721485375914416294164928947044384),(118,106115422855214),(121,69823362131476081516896302),(122,102815948431406),(124,284745856257174233466464870422),(125,156544512056350575145378800630730953269270),(127,1139534415548457120),(128,1013430876934512799),(129,65894390138245978464043143),(131,138553095626845),(132,1139534415481479383),(133,1135012671697158205),(156,999920078253432971),(167,3383607),(168,981886983818403975),(172,217903744039531901117022855190),(175,36574175444400187866800160),(179,391218372112324635200472743967),(180,571995401613476577743111143559),(181,284753715345052498620337020950),(182,16643727447),(184,869290946961080462),(189,15385107038258567241778),(193,8302030249094074728481),(202,475425195966071857881410887728),(208,12987016787981636984849),(214,711649014735486991),(233,1040427732599824519),(235,30225064158939170161885194),(236,1013430323420323997),(237,23757373539),(239,94018043199622),(240,98416089710726),(241,124804368777350),(244,74962477654647042466726022),(245,95117554827398),(246,99515601338502),(251,1277980),(255,10847144907794660253702),(257,15101280370),(259,309521584070553912365539541018),(270,10847144909444330348550),(277,100063075033111),(282,69823509705430319588581514),(286,47833990750231),(307,309521584070576445756839034909),(323,1013430877135569050),(325,609134509523300706304889806998),(332,111829918476942290041921591),(334,1040428282691068039),(336,1022573837773095336522956595222),(367,9335169517713907843187),(384,869293696008708231),(398,869293696008708238),(419,76171477090079192420450460),(425,284754017687192385712879280150),(446,460560846853634004508767567904),(455,537320987417808517285672173590),(459,123709890977992),(468,2031736),(487,1139531116678127770),(488,842272098110136459),(515,65893393987035604224016527),(518,9334894774494520754291),(522,1013430323420307610),(539,8302021240796919095453),(541,1040427732532715665),(543,98967590600871),(558,15033565265),(559,75263934305763911932313745),(584,67103463626397585247453299),(587,106690950599804599530684447),(605,12618090910408166268998),(609,309502843506551433487194472470),(617,86871284777103),(622,1139537714217492667),(642,74961702850856956573515920),(650,104576326557677776622018591),(655,15503966322),(659,6899902034917157068915),(674,16577781874),(676,1013430327044579443),(679,299616249518986732075724759071),(706,986376289995956359),(718,96218408804491),(722,277330306866150144393750085666),(726,12987052816778924843040),(759,37782326473739374294351901),(763,1139531116006826159),(766,9150449851754554531870),(788,123698749366295),(797,42041297796418856933272514776873041942),(807,1013430877135978650),(824,74355800919345115539062899),(826,105565264421008),(833,36574286156377732552253472),(860,14499591230488700059682),(865,3449143),(868,3547451),(870,1116998823077904544),(881,138553633235119),(887,3547423),(902,26296202859679909463449626),(906,16926990841650492131688462),(908,3547447),(909,3383611),(910,3416379),(913,14020088512500852293692),(914,711649014735487006),(919,3547457),(923,93469629595694),(924,80273610948720),(929,1116972981198831736),(937,3514711),(942,3514715),(945,968380033428332691),(950,8301998709603099066502),(956,36574249186331140179812377),(959,1753174),(963,3383667),(964,3416435),(970,11585118278274758623261),(977,1116998272918880313),(979,3416445),(983,309520072027714081350872203293),(1014,999905231893684363),(1047,819735405792378934),(1050,864771402066083904),(1089,9150593984536695742522),(1109,1523770),(1121,1108012515215155369),(1123,1294366),(1125,1040434330005020807),(1143,1139534415279677597),(1146,1499200),(1153,15101255704),(1157,1139535512979595432),(1160,66527970205753),(1162,3383583),(1165,11437373169657520209951),(1166,136354475147353),(1170,3449209),(1171,9335052420824926757018),(1173,26599578134303431016497166),(1174,36574286124865180886564896),(1181,2892091),(1183,819734300642762767),(1188,102816082608270),(1193,864776897878794299),(1200,1013406134097330321),(1202,11437526296992653131814),(1208,1445688469694595114),(1217,15503966423),(1218,3514721),(1219,16643981391),(1239,12654984380961251581974),(1241,1139547058120007795),(1242,3449175),(1244,26599578080260235488083990),(1245,3383639),(1250,869290946961080477),(1253,309519768837001462063827255318),(1254,284755528844462396549617623062),(1256,8191340753263441207435),(1258,1572928),(1259,8191142586633432547467),(1269,18136064257745605194104854),(1272,3416411),(1273,842266599142613106),(1274,102816283836462),(1284,1135026959375114318),(1288,6936818044912748806259),(1291,1116998272918601785),(1295,96768768565387),(1296,6899902032168378056819),(1297,13872496542762679066649),(1298,9298275992726473170974),(1301,136343804387383),(1307,15167873163),(1313,127008291151986),(1319,11585073225236054728730),(1320,36574286205931623916429337),(1322,1693481561116835896),(1325,8191223659673062449291),(1329,103367622207080622914215958),(1330,1761439),(1341,102815679758382),(1342,106115020226720),(1347,9150598492536249622688),(1350,1013431976714641568),(1367,1108012515953549478),(1383,1425454),(1387,16926990841650492131721238),(1389,1139516820946149533),(1398,981871590655615111),(1401,10551929453568162258970),(1425,999887088878010507),(1436,16711999710),(1442,792729753094414482),(1451,106115221422141),(1468,15503941847),(1473,14905428604010761609222),(1478,8523395679932774531207),(1481,284752505349182113926925770781),(1509,1400667868462891030),(1512,837756402579128347),(1521,10551929453568162258958),(1529,12987052816778589241376),(1532,34760233285634986286137366),(1533,12618090910408166268950),(1552,116009685147786),(1556,136352328237113),(1559,869290946491195534),(1565,102816485294234),(1567,12214460470),(1568,1490998),(1569,29319808829438023770046493),(1575,103366643802266),(1587,1040428282691272873),(1589,117659959222411),(1617,837756402579406875),(1619,12617969311018801094687),(1622,8191142586633432514695),(1648,1017933375103950986),(1657,96768768532615),(1681,136354474958935),(1684,136354475982937),(1685,117654254461006),(1709,8191142586633432572043),(1722,711653962940539014),(1726,124806650757288),(1754,1040437628540108969),(1756,8080516174183870578843),(1759,11437499272096421175318),(1760,8375664084311025746090),(1762,925720),(1763,846779546028318867),(1776,12550758446),(1800,1013416029702013070),(1804,96768768483467),(1830,13651113095329869389874),(1832,9664471121),(1841,47),(1842,174),(1864,113643491624268673533354039),(1935,842273747645841542),(1937,230),(1940,12987070831177367224352),(1948,2064508),(1956,1117015867252408409),(1962,138548264124550),(1976,1785946),(1981,66526426882126),(1988,8338928208405595373707),(1990,16912449615),(2002,8302034751047320739985),(2005,119853277724753),(2008,1835104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476105 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4e439c8169018d 0x5bc08c8ca30aae 0x1460008039001e 0x24543938911074d) (w 0x83c33880e902e6 0x19e4028860b159e 0x77a028c039001e 0x19c4146805919e6)) (q (w 0xa543058acf041e 0x19e401c800f00a2 0x171a028c9870c06 0x19dc1f284df14aa) (w 0x246c074877f171a 0x53c49282111b7e 0x1c9c3958739159e 0xe9c2ab81391cc6))) (q (q (w 0x4007816f032a 0x2594731821c80a7 0x76c312878f0e32 0x32403987750dfa) (w 0x4e423687390022 0x48465189270aae 0x21240b781190246 0x2fc008c001001e)) (q (w 0x34c43b87a300a6 0x180c2d989870072 0x14604f88ab00a2 0x241c01f836d009d) (w 0x212447888770f46 0x16cc0158603130e 0x27c02888ab0072 0x272a01fc0371f62)))) (q (q (q (w 0xfc4ea404f81ee 0x1465bc8038807f 0xb7c20e8c21155d 0xf3c295864f0516) (w 0x408485910cee 0x46c0588c4080af 0x15342a581f70216 0x13448140598072)) (q (w 0x15e02b81191882 0x18a402fc9cb1f19 0x18601f8c41064a 0x1e9c341860d0d31) (w 0xf4460872906da 0x18445d8869005e 0xfc455805900ae 0xbe01583a90072))) (q (q (w 0x1c34301801100a5 0x22ac61f8325057e 0x16cc1d4802f0efe 0x1efa008c0390056) (w 0x10541d381c70546 0x1ff40a781190e4e 0xafc5c98dbf0e1a 0x22ec4348a1701ee)) (q (w 0xbc3bf88ab0022 0x4601c803f0056 0x310407b832500bd 0x285c02788c08073) (w 0x22ac008803910d2 0xac1d4802f0efe 0x13b407d4011806e 0x3dc45287db1852))))) (q (q (q (q (w 0x23d4028877f10ce 0xdc008889710fe 0x5bc05680848023 0x7c48240118022) (w 0x1c6c051401f8b5a 0x459c402f829e 0x87c0ea80028073 0x164c7d283968007)) (q (w 0xfe0e48414807b 0xf600081cb0079 0x13e2c18f291f55 0x36fc09080030615) (w 0x2045c14003857e 0x11c41f780210852 0x9c25f85830afe 0x26c62040519256))) (q (q (w 0x2c10f805080a7 0x249436189b50eca 0x2f8c38a86eb122a 0x682028c2bf01ee) (w 0xc0438717130a 0xc2a02bc1210246 0x6e00d801d1796 0x20e445d8057008d)) (q (w 0x14400d816f02ce 0xea407b82bf0b66 0x1dfc0298d231cc6 0x5642c1401d8af6) (w 0x2194441849701ee 0x26c2bd801d1102 0xfc5e8401d8efe 0x22cc3ee804d0232)))) (q (q (q (w 0xfe0b7860b117e 0xd54172825b0d71 0x1bec06181230096 0x754010821f03fe) (w 0x26d4013800b097e 0x11dc38e89250d86 0x24ac38a86e90dd6 0x2e15f80f717c6)) (q (w 0x113c294854d17a1 0x1d4c65384bf08da 0x46409180030e2e 0x3dc15f801b02de) (w 0x113c02240038002 0x3dc00189b915ae 0x1f8a001c00b057e 0x22cc475844f0ef2))) (q (q (w 0xe01f800b0006 0xa005cf7b117d 0x22ac3bf805302da 0xdc4c185b3003a) (w 0x260c3bf40038002 0x7617b83b28037 0x49c15f80170031 0x31040018f710036)) (q (w 0xe45580010136 0xda00bc2031f61 0xe0008b390006 0x75a00cc53d0bdd) (w 0x12410f82e504b6 0x36fc52783550a2a 0x1c6436489f102f2 0x1d543a785a30dde)))))) (q (q (q (q (q (w 0x137c1c78bfb17f2 0xafc011877f01ee 0x3ec200dc1271882 0x9e00180218176) (w 0xf422f84ff072d 0x4d420a403d8002 0x3864052803500f6 0xfe0c782af053a)) (q (w 0x42ca8a8d08cd 0x152401f8183008f 0x2b3c011818f02de 0xfe00180271cc6) (w 0x164c298854f0751 0x63c01f8f710036 0x26c62080230efe 0x400180271cc6))) (q (q (w 0x147c45580011672 0xd1a001cf230002 0x2b6a00dc03d055e 0x3e22013c5310076) (w 0x30ba01ec001146e 0x4591403f8122 0x12e00188c68093 0x124656813f0149)) (q (w 0x47318acf030e 0xc0400680a4809b 0xedc2ce838b0556 0xc2c18f81fd0766) (w 0x398c56782bf1b7e 0x34ac3018f4880a3 0x1174012852880af 0x15c25e858308da)))) (q (q (q (w 0x1d4c4c2801f0a62 0x13407480510e2e 0x1dfc4558e63159e 0x2ce402589831366) (w 0x3a028c0011e46 0x99c3f740599b8a 0x164052858503ee 0x1dfc02b83a9017a)) (q (w 0x15c00089d080af 0x22ac7318acf16f2 0x2ce404d804b00a2 0x1467d880011e46) (w 0x240a1841d0921 0x9c3fe40098002 0x22fc2738c4301c2 0x11cc02186031072))) (q (q (w 0x11744e680b4804f 0x844656803f01d2 0x398c5678f71014a 0x16fc2ce40578002) (w 0x2b3c0138057007a 0xc4638f711cc6 0x22ac3bf86b10b66 0x3ec400089831672)) (q (w 0x40148102804f 0x230402e88be8053 0x10c3b1860303ee 0x4642618f38807b) (w 0x275c07481fd03ee 0x294024859d14b6 0x398c15f8acf007a 0x19dc0148f711156))))) (q (q (q (q (w 0x1447918027118e 0x3e3201ec0010006 0x282402084e7009e 0x33414c401f803e) (w 0x7c3b287871ee2 0x9c01e877f0026 0x37a009cf2300a2 0x1ff403e87951276)) (q (w 0x3f4301818b1182 0x398c56780430ec6 0xcf45ab401f8002 0x46450f831d13d6) (w 0x275c04980e903fa 0x7c05280490b3a 0x398c08382bf159e 0x231c0148f711156))) (q (q (w 0x38200fc0010006 0x10c30188391a56 0x15c63580488053 0x1dfc7b881070052) (w 0x231c009866b003e 0x9c2d980030136 0xe7d88f2300a2 0x4001851f1e45)) (q (w 0xa84511400380a6 0x4e3ee804501e2 0x1fa4115832b01a9 0x1da449280130c06) (w 0x34a41d485830eca 0x22ac59c89830efe 0x6fc22e809b1e46 0x3ec400080030096)))) (q (q (q (w 0xc01b8f228007 0x4e000818a8007 0x62200fc0010319 0x454340278002) (w 0xf600085048053 0x356a020c0010111 0x43f640498002 0x14600084dc809f)) (q (w 0xea000c00100a9 0xee0e18adb0ac2 0x40202ac2af159d 0x15e04d854d086e) (w 0x16670881510ed9 0xa1c02380251cc9 0xcc2a481c30a96 0xd40224025806e))) (q (q (w 0x1c640138dbf012a 0x1c8c10387ad0232 0xea47318acf057e 0x11c2988f3906e2) (w 0x398c0748acf0036 0x15c0fb88ab009a 0xcc2a48009004a 0xd4a00dc0370386)) (q (w 0x37143fe800b01e2 0x11c04e80350a62 0x2b3c0278091012a 0x1644558f711cc6) (w 0xcc3bf803b0052 0x9600d80370386 0x2b3a013c1e303d1 0x254567403b8422))))))) (q (q (q (q (q (q (w 0x1361468ace808b 0x2b3a027c093159d 0xab456740578122 0x1762938ace80b3) (w 0x2b3a02fc301159d 0x2d14567406198ce 0x19e6708ace80cb 0x2b3a035c949159d)) (q (w 0x2584567406f99e6 0x1de6e38ace80e7 0x2b3a03ccdc1159d 0x2714567407b9b72) (w 0x1fe6278ace80fb 0x2b3a040c3d1159d 0x5c456740838bee 0x1260248ace810b))) (q (q (w 0x2b3a043c6e3159d 0x10ec56740899196 0x23e11a8ace8117 0x2b3a048c1d3159d) (w 0x4567405b80b6 0x24e6da8ace8003 0x2b3a01fc03f159d 0x8c3bf402f805e)) (q (w 0x29f4042843e812b 0x22c02a8057007e 0x14c0108002807f 0xc0128f228007) (w 0x9679180390096 0xd940b1801d0d99 0x14c4288869b0232 0x124014804700e2)))) (q (q (q (w 0x1d743d281f700fa 0x11cc3c687870032 0xfc532877f1c9a 0x398c79c80cd1ee2) (w 0x3c8c00181c30036 0x22ac15f80250096 0x15ec52180168033 0x3c8a001cf230006)) (q (w 0xc00c80178072 0xe04d8c410096 0x6e4728891d0b05 0xe9c14a806f0026) (w 0x52009c7270eca 0x56413881f09ce 0x1e468800711b9 0x3c8a00cc11f0161))) (q (q (w 0x8ac150401b8066 0x2fcc0af892d0eca 0x3ec41d4832509ce 0x54098800108ba) (w 0x3c8c008830313aa 0x3a400f401d8006 0x2c407c80450232 0x3c4a988070e72)) (q (w 0x3ec41d4832502be 0x275400a8009003a 0x4418188ab0efe 0x4a007c0031e46) (w 0x40528119005e 0xc947d880570082 0x1692000c0430752 0x12ec748836907aa))))) (q (q (q (q (w 0x26ec492808d074e 0x1d943b486450e5e 0x11745f9892d0ee2 0x57c42488bb0002) (w 0x3ec41d4832509ce 0x1c00a82bf0b66 0x22ac3bf89d5001e 0xc0c79180030022)) (q (w 0x139c0af837c8003 0x11cc0008fb10752 0x1dfc4ea800f000e 0x231a000c01b0006) (w 0x1e79180030022 0x3e2007c1bd03b1 0x4619287fd047a 0x244046823f12e1))) (q (q (w 0x44301803512a6 0x1dfc004800f0752 0x158431d4009857e 0x1f7405c80f11e72) (w 0x298a005c3a90016 0x180c3f4822b135e 0xea47b884730016 0x64403400b8606)) (q (w 0x3dc4008860312a6 0x24515800b0752 0x3c8c00388ab13aa 0x6c3bf80010006) (w 0x1ca004c0210003 0x137c01e816b01d2 0x2e477856101fe 0x2c0668a510169)))) (q (q (q (w 0x2e1d4800f1ee2 0x2c0fb81a70169 0x22ac4ea83a9064a 0x63c00180070012) (w 0x398c00080950046 0x310400b8f23006e 0x40158f228003 0x2001c3770003)) (q (w 0x3784000400786fe 0x2e0a480008013 0x2007c1470001 0x50400040118276) (w 0x5609b80008027 0x200bc13d0001 0x4cc000401986f6 0x761ae80008037))) (q (q (w 0x200fc3870001 0xe14000402181ea 0x961c180008047 0x2014c9f30001) (w 0x19c000402f80ba 0xf60358000806b 0x201fc0770001 0x1ec000404180f2)) (q (w 0x12650880008087 0x2025c07f0001 0x204000405393ea 0x15e53d800080ab) (w 0x202ec0ed0001 0x242c00040678106 0x1be510800080d7 0x2038c40d0001)))))) (q (q (q (q (q (w 0x21c0004073880e 0x1e6044800080ef 0x203dcc3b0001 0x16c000407d811e) (w 0x1fe079800080b7 0x2028c0510001 0x26400040819e3e 0x219c57988168003)) (q (w 0x20e39786ef074a 0xfa01aca370069 0x202011c00d0046 0x40298045009e) (w 0x11633a839c807f 0x13e0ba8af3127d 0x946be805900d1 0x1642694007800e))) (q (q (w 0x4791802300c2 0x8e004806f00f6 0x134012c5bf0061 0x12c006803184de) (w 0x8c03b806f00f6 0x182006cf230012 0x1404b800d00b2 0x3c8c000802f00de)) (q (w 0x679180370012 0x20a451287af0fe1 0x3640b85fd103a 0x7b47aa801f0091) (w 0x20d2011c01b002a 0x1441b2877f00da 0x9c7aa801d0cee 0x6b4417872503c2)))) (q (q (q (w 0x3c0048f230e86 0x2272005c0010016 0x2fcc437881f00da 0x734023400f88ba) (w 0x20c3b8800f0a96 0x12433b83650efe 0x19c15d86751186 0x4408c805100e2)) (q (w 0x1e40008043052a 0x1cdc01683a900ea 0x2c79180090076 0x114001805e801f) (w 0x334310402d84de 0x1dfc02786e90f12 0xb400e82bd118e 0x3c03b859b0066))) (q (q (w 0x44021800b00f2 0x2400081191e46 0x1646ba80568017 0x9401e400f80c2) (w 0xd4035802d80e6 0x2400780230016 0x35f2017cf230002 0x2752001c05d0006)) (q (w 0x24543938c41011a 0x1cdc03a83a902ea 0xd94001800d004a 0x8c00580350232) (w 0x3c8c0008009001e 0x3c8c011802d005e 0x400580350012 0x7c33a8048801b))))) (q (q (q (w 0x1b44ea400f80a2 0xd9400c8c41118e 0x3dc4066817a8033 0xaf446381750dd2) (w 0x1dfc0078019003a 0x1cdc03a83a9016e 0x1e401d8aed00ca 0x3c8c005800d000a)) (q (w 0x1600480010232 0x1dc02080030765 0x3c8c028809300ba 0x1c0244003831e) (w 0xd4032807d0cea 0x3c8c008801b002a 0x400180630006 0x3c8c01b80050012))) (q (q (w 0x3c8c01c8f230056 0xe02d80368003 0x160008f230042 0x1c403b80310091) (w 0x40028a6500fe 0x15401340079e46 0x24400385450052 0x160008f23000a)) (q (w 0x3c8c00281f50005 0x2440f540058002 0x5c0098f230042 0x1400180078002) (w 0x3c8c01c80011e46 0x1fc003803e8007 0x3c8c001800114ca 0x7318f23006e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2476105 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R u98 Z1827 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z317,(R Z4053 u103 103),Z317,Z317⟩,(R u55 Z1139 55),Z2096,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z555,Z4157,Z555,Z555⟩,Z1337,(R Z2271 u76 76),Z3521⟩,⟨Z763,Z1533,(R (R Z2459 u47 47) u64 64),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z378,Z4073,Z378,Z378⟩,Z1200,(R u34 Z2137 34),Z3221⟩,⟨Z630,Z1398,Z2313,Z3595⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),(R Z2538 u97 97),Z3866⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3998,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1046 u53 53),(R u98 Z1950 98),Z2966⟩,⟨⟨(R u1 Z420 1),(R Z4113 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R (R Z2196 u47 47) u59 59),Z3328⟩,⟨Z658,(R Z1441 u76 76),Z2343,Z3651⟩,⟨Z812,(R u34 Z1719 34),Z2636,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4030 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z2052,Z3013⟩,⟨⟨Z471,Z4133,Z471,Z471⟩,Z1286,Z2224,Z3452⟩,⟨Z713,(R (R Z1497 u95 95) u125 125),Z2371,Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R u117 Z2732 117),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u98 Z1837 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,Z1161,Z2103,Z3111⟩,⟨⟨(R Z561 u76 76),Z4165,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1366 u31 31) u59 59),(R Z2275 u76 76),Z3553⟩,⟨(R Z774 u95 95),Z1538,Z2465,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3980,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z986 18),(R u34 Z1916 34),Z2941⟩,⟨⟨Z392,(R Z4079 u103 103),Z392,Z392⟩,Z1211,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z643,Z1403,(R Z2325 u125 125),Z3615⟩,⟨Z790,Z1643,(R u34 (R u18 Z2561 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4009 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u117 Z1058 117),(R u55 Z1968 55),Z2978⟩,⟨⟨(R u65 Z434 65),(R Z4120 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1264,Z2201,Z3339⟩,⟨Z664,(R Z1446 u76 76),Z2357,Z3680⟩,⟨Z819,(R u98 Z1737 98),(R Z2646 u119 119),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z276,(R Z4038 u103 103),Z276,Z276⟩,(R u82 Z1107 82),(R (R Z2061 u103 103) u120 120),(R u127 Z3045 127)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u18 Z1305 18),Z2230,Z3462⟩,⟨Z721,Z1502,Z2377,Z3760⟩,⟨(R u82 Z901 82),(R (R Z1795 u97 97) u103 103),(R (R (R u117 Z2747 117) u119 119) u125 125),(R (R Z3936 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3963,Z88,Z88⟩,Z962,Z1850,(R u55 Z2863 55)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),(R Z3120 u128 128)⟩,⟨Z579,Z1371,(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨Z778,Z1542,(R Z2482 u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2953⟩,⟨⟨Z403,(R Z4104 u103 103),Z403,Z403⟩,Z1222,(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z648,Z1413,Z2329,Z3620⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1065 117),(R Z1980 u47 47),Z2992⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,Z2209,Z3399⟩,⟨Z669,(R (R Z1470 u31 31) u61 61),Z2362,Z3719⟩,⟨(R Z829 u76 76),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2067,(R u127 Z3055 127)⟩,⟨⟨Z522,(R Z4145 u120 120),Z522,Z522⟩,(R u82 Z1322 82),Z2242,Z3488⟩,⟨(R Z746 u47 47),Z1510,(R u127 Z2418 127),Z3764⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3969 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R Z1875 u53 53),(R Z2885 u64 64)⟩,⟨⟨(R Z349 u103 103),Z4068,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1190,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z618,(R Z1390 u95 95),Z2304,Z3579⟩,⟨Z782,Z1548,(R Z2487 u128 128),Z3860⟩⟩,⟨⟨⟨Z173,(R Z3993 u103 103),Z173,Z173⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R Z2961 u125 125)⟩,⟨⟨(R u1 Z408 1),(R Z4108 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1233 u120 120),Z2170,Z3321⟩,⟨Z653,Z1427,Z2333,Z3637⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),Z2623,Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4022 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2019,Z2998⟩,⟨⟨(R u65 Z450 65),(R Z4129 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,Z2220,Z3437⟩,⟨Z694,Z1481,Z2367,Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),Z1753,Z2683,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z309,Z4047,Z309,Z309⟩,(R u82 Z1121 82),Z2083,(R u127 Z3062 127)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,(R u82 Z1329 82),Z2255,Z3496⟩,⟨(R (R Z750 u31 31) u47 47),Z1528,(R Z2430 u103 103),Z3794⟩,⟨(R u82 Z914 82),(R u34 Z1812 34),(R u117 Z2788 117),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,(R u98 Z1828 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z318,Z4054,Z318,Z318⟩,(R u55 Z1145 55),Z2097,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z556,(R Z4162 u120 120),Z556,Z556⟩,Z1341,(R Z2272 u76 76),Z3525⟩,⟨Z765,Z1534,(R (R Z2460 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3975,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z379,(R Z4075 u120 120),Z379,Z379⟩,Z1202,(R u98 Z2145 98),Z3222⟩,⟨Z632,Z1400,Z2315,Z3596⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3999,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1051,(R u55 Z1961 55),Z2968⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,Z2197,Z3333⟩,⟨Z659,(R Z1443 u76 76),Z2345,Z3652⟩,⟨Z813,(R u34 (R Z1729 u2 2) 34),(R Z2641 u119 119),Z3908⟩⟩,⟨⟨⟨Z249,Z4033,Z249,Z249⟩,(R u18 Z1094 18),Z2055,Z3015⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R u18 Z1297 18),Z2227,Z3456⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),Z2374,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,(R u117 Z2733 117),(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,(R u98 Z1838 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,Z1167,Z2106,Z3112⟩,⟨⟨(R Z562 u76 76),Z4166,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3559⟩,⟨(R Z775 u95 95),Z1539,Z2466,Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u34 Z1918 34),Z2942⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,Z1213,(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z645,Z1404,(R Z2326 u125 125),Z3616⟩,⟨Z791,Z1644,(R u98 (R u82 Z2577 82) 98),Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4010 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u117 Z1059 117),(R u55 Z1970 55),Z2989⟩,⟨⟨(R u65 Z437 65),Z4121,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2203,Z3341⟩,⟨Z666,Z1447,Z2358,Z3706⟩,⟨Z823,(R u98 Z1739 98),Z2647,Z3916⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,(R u82 Z1108 82),(R (R Z2062 u103 103) u120 120),(R u127 Z3049 127)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R u18 Z1308 18),Z2232,Z3463⟩,⟨Z722,Z1503,Z2380,Z3761⟩,⟨(R u82 Z902 82),(R (R Z1798 u97 97) u103 103),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,Z1852,(R u55 Z2865 55)⟩,⟨⟨Z340,Z4063,Z340,Z340⟩,(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),(R Z3122 u128 128)⟩,⟨Z584,Z1381,(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨Z779,Z1545,(R Z2484 u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2958⟩,⟨⟨Z404,(R Z4105 u103 103),Z404,Z404⟩,Z1225,(R u98 Z2161 98),Z3317⟩,⟨Z650,Z1421,Z2330,Z3632⟩,⟨Z795,(R (R Z1655 u95 95) u128 128),Z2594,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1069 117),Z2013,Z2994⟩,⟨⟨(R u65 Z446 65),Z4125,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,Z2214,Z3412⟩,⟨Z670,(R (R Z1471 u31 31) u61 61),Z2363,Z3722⟩,⟨Z830,Z1746,Z2671,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4043,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2076,(R u127 Z3056 127)⟩,⟨⟨Z528,(R Z4146 u120 120),Z528,Z528⟩,(R u82 Z1323 82),Z2250,Z3489⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,(R u127 Z2420 127),Z3773⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2773,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3970,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u117 Z1886 117),Z2912⟩,⟨⟨(R Z350 u103 103),Z4069,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1191,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z621,(R Z1392 u95 95),Z2307,Z3589⟩,⟨Z783,Z1551,Z2488,Z3861⟩⟩,⟨⟨⟨Z174,(R Z3994 u103 103),Z174,Z174⟩,(R u82 Z1011 82),(R u98 Z1944 98),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z411 1),(R (R Z4110 u103 103) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1234 u120 120),(R (R Z2191 u47 47) u59 59),Z3324⟩,⟨Z654,Z1429,Z2337,Z3639⟩,⟨Z806,(R u34 (R u1 Z1666 1) 34),Z2624,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4025,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2020,Z3001⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,Z2221,Z3439⟩,⟨Z695,Z1490,Z2368,Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,Z2693,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,Z1126,Z2089,(R u127 Z3063 127)⟩,⟨⟨Z550,Z4150,Z550,Z550⟩,(R u82 Z1331 82),Z2257,Z3500⟩,⟨Z752,Z1529,Z2435,Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),(R u117 Z2789 117),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u98 Z1829 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z320,Z4055,Z320,Z320⟩,Z1156,Z2100,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z558,(R Z4163 u120 120),Z558,Z558⟩,(R (R Z1363 u31 31) u59 59),(R Z2273 u76 76),Z3545⟩,⟨(R Z771 u95 95),Z1535,Z2462,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3977 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z383,Z4077,Z383,Z383⟩,Z1205,(R u98 Z2148 98),Z3223⟩,⟨Z633,Z1401,Z2317,Z3613⟩,⟨Z788,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u117 Z1053 117),(R u55 Z1964 55),Z2969⟩,⟨⟨(R u1 Z423 1),Z4115,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,Z2198,Z3335⟩,⟨Z660,(R Z1444 u76 76),Z2355,Z3661⟩,⟨Z817,(R u98 Z1735 98),(R Z2642 u119 119),Z3909⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,(R u18 Z1095 18),(R (R Z2058 u103 103) u120 120),Z3016⟩,⟨⟨(R Z484 u2 2),Z4135,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1299 18),Z2228,Z3458⟩,⟨Z719,Z1500,Z2375,Z3758⟩,⟨(R u18 Z891 18),Z1792,(R u117 Z2736 117),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u98 Z1839 98),(R u55 Z2860 55)⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),Z2109,(R Z3118 u128 128)⟩,⟨⟨(R Z563 u76 76),Z4167,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1369,Z2283,Z3560⟩,⟨(R Z776 u95 95),Z1540,Z2468,Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2947⟩,⟨⟨Z401,(R Z4095 u120 120),Z401,Z401⟩,Z1214,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z646,Z1406,(R Z2327 u125 125),Z3618⟩,⟨Z792,Z1646,(R u98 (R u82 Z2583 82) 98),Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4011,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u55 Z1974 55),Z2990⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,Z2205,Z3385⟩,⟨Z667,Z1452,Z2359,Z3716⟩,⟨(R Z824 u76 76),(R u98 Z1740 98),Z2652,Z3917⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,(R u82 Z1109 82),Z2064,(R u127 Z3050 127)⟩,⟨⟨Z518,Z4140,Z518,Z518⟩,(R u82 Z1316 82),Z2233,Z3465⟩,⟨Z723,Z1504,(R u127 Z2411 127),Z3762⟩,⟨(R u82 Z903 82),Z1799,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3965,(R u1 Z91 1),(R u1 Z91 1)⟩,Z964,Z1854,(R u55 Z2866 55)⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,Z1182,(R Z2116 u97 97),Z3177⟩,⟨Z588,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨Z780,Z1546,(R Z2485 u128 128),Z3854⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,(R u82 Z1008 82),(R u98 Z1938 98),(R Z2959 u125 125)⟩,⟨⟨Z405,(R Z4106 u103 103),Z405,Z405⟩,(R Z1231 u120 120),(R u98 Z2163 98),Z3318⟩,⟨Z651,Z1424,Z2331,Z3633⟩,⟨Z796,(R (R Z1656 u95 95) u128 128),(R u55 Z2600 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4017,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,Z2016,Z2995⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,Z2217,Z3417⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2364,Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2681,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z300,Z4044,Z300,Z300⟩,(R u82 Z1119 82),Z2077,(R u127 Z3057 127)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R u82 Z1325 82),Z2252,Z3491⟩,⟨(R (R Z748 u31 31) u47 47),Z1516,(R u127 Z2424 127),Z3774⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R Z2776 u53 53),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3971,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u117 Z1898 117),Z2922⟩,⟨⟨(R Z351 u103 103),Z4070,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1192,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z622,(R Z1393 u95 95),Z2309,Z3591⟩,⟨Z784,Z1552,(R Z2511 u53 53),Z3863⟩⟩,⟨⟨⟨Z177,Z3996,Z177,Z177⟩,Z1021,(R u98 Z1948 98),(R Z2964 u125 125)⟩,⟨⟨(R u1 Z414 1),(R Z4111 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3325⟩,⟨Z656,Z1433,Z2339,Z3641⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),Z2630,Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2021,Z3003⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,Z1283,Z2222,Z3445⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2369,Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,(R Z2696 u120 120),(R (R Z3928 u76 76) u103 103)⟩⟩,⟨⟨⟨Z314,Z4049,Z314,Z314⟩,Z1129,Z2091,Z3071⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,(R u82 Z1332 82),Z2261,Z3505⟩,⟨Z757,Z1530,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z917,Z1824,Z2799,(R Z3949 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3957 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R u98 Z1836 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z323,Z4056,Z323,Z323⟩,Z1158,Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z560 u76 76),(R Z4164 u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1364 u31 31) u59 59),(R Z2274 u76 76),Z3546⟩,⟨(R Z773 u95 95),Z1536,Z2463,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u34 Z1912 34),Z2940⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,Z1210,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z634,Z1402,(R Z2323 u125 125),Z3614⟩,⟨Z789,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4006,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z1965,Z2977⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1262,Z2200,Z3337⟩,⟨Z663,(R Z1445 u76 76),Z2356,Z3670⟩,⟨Z818,(R u98 Z1736 98),(R Z2645 u119 119),Z3911⟩⟩,⟨⟨⟨Z275,Z4035,Z275,Z275⟩,(R u82 Z1103 82),(R (R Z2060 u103 103) u120 120),Z3017⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4137 u120 120),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1303 18),Z2229,Z3460⟩,⟨Z720,Z1501,Z2376,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u97 97) u103 103),(R u117 Z2745 117),(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u98 Z1840 98),(R u55 Z2862 55)⟩,⟨⟨Z332,(R Z4061 u120 120),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),(R Z3119 u128 128)⟩,⟨Z571,Z1370,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z777,Z1541,Z2470,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u98 Z1932 98),Z2948⟩,⟨⟨Z402,(R Z4103 u103 103),Z402,Z402⟩,Z1216,(R u98 Z2158 98),(R u127 Z3258 127)⟩,⟨Z647,Z1411,(R Z2328 u125 125),Z3619⟩,⟨Z793,Z1649,(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4012,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1064 117),(R u55 Z1977 55),Z2991⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,Z2207,Z3392⟩,⟨Z668,(R (R Z1469 u31 31) u61 61),Z2361,Z3718⟩,⟨(R Z825 u76 76),(R u98 Z1742 98),Z2653,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z293,Z4041,Z293,Z293⟩,(R u82 Z1113 82),Z2065,(R u127 Z3051 127)⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,(R u82 Z1319 82),Z2240,Z3467⟩,⟨Z724,Z1509,(R u127 Z2414 127),Z3763⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R u117 Z2751 117) u125 125),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3966,(R u1 Z92 1),(R u1 Z92 1)⟩,Z966,Z1867,(R u55 Z2869 55)⟩,⟨⟨(R Z348 u103 103),(R Z4067 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1184,(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z590,(R Z1389 u95 95),Z2303,Z3578⟩,⟨Z781,Z1547,(R Z2486 u128 128),Z3858⟩⟩,⟨⟨⟨Z146,Z3991,Z146,Z146⟩,(R u82 Z1009 82),(R u98 Z1942 98),(R Z2960 u125 125)⟩,⟨⟨Z406,(R Z4107 u103 103),Z406,Z406⟩,(R Z1232 u120 120),Z2166,Z3319⟩,⟨Z652,Z1425,Z2332,Z3635⟩,⟨Z797,(R (R Z1657 u95 95) u128 128),(R u55 Z2613 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4019,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z2017,Z2997⟩,⟨⟨(R u65 Z449 65),Z4127,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,Z2219,Z3432⟩,⟨Z678,Z1478,Z2365,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,Z2682,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z308,(R Z4046 u120 120),Z308,Z308⟩,(R u82 Z1120 82),Z2080,(R u127 Z3061 127)⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,(R u82 Z1328 82),Z2254,Z3493⟩,⟨(R (R Z749 u31 31) u47 47),Z1527,(R u127 Z2427 127),Z3793⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R u117 Z2787 117),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3972,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,Z1197,(R u34 Z2135 34),Z3220⟩,⟨Z628,Z1394,Z2311,Z3593⟩,⟨Z785,Z1606,(R u117 Z2525 117),Z3864⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,Z1023,(R u98 Z1949 98),Z2965⟩,⟨⟨(R u1 Z417 1),(R Z4112 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,(R (R Z2195 u47 47) u59 59),Z3327⟩,⟨Z657,Z1438,Z2341,Z3644⟩,⟨Z811,(R u34 (R u1 Z1669 1) 34),Z2635,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z2031,Z3004⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,Z1285,Z2223,Z3451⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),Z2370,Z3741⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,(R Z2699 u120 120),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z315,Z4050,Z315,Z315⟩,(R u55 Z1133 55),Z2093,Z3087⟩,⟨⟨Z554,(R Z4154 u120 120),Z554,Z554⟩,(R u82 Z1334 82),Z2266,Z3506⟩,⟨Z759,Z1532,(R (R Z2458 u47 47) u64 64),Z3813⟩,⟨Z940,(R u98 Z1826 98),(R Z2805 u120 120),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
