import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128653330300956) (lf 90119) (lf 90119)) (lf 1384611) (lf 630851) (lf 8389501035)) (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 3020251149) (lf 6241755149) (lf 1711436585662906428)) (node (lf 954862087519273109) (lf 133602945163411) (lf 14967054547) (lf 3309863)) (node (lf 15944730714125) (lf 1414163272303001642) (lf 139103053717661) (lf 3408241))) (node (node (node (lf 1543577607) (lf 133051511095326) (lf 1543577607) (lf 1543577607)) (lf 12282306727) (lf 1026937276964864194) (lf 1657384043480219696)) (node (node (lf 113810124955787) (lf 128655746220096) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 999913480378695822) (lf 2105537)) (node (lf 10671546503) (lf 12685058227) (lf 53332287332377) (lf 3375425)) (node (lf 17044242358287) (lf 35738222026781) (lf 1843297) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 15033720928) (lf 22541129293831) (lf 22541129293831)) (lf 11879653543) (lf 14564270279) (lf 68727329415253)) (node (node (lf 10035389090457605750792) (lf 16913031292) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450033) (lf 1008921229322158224) (lf 3383707)) (node (lf 17044376608787) (lf 3691307031) (lf 1558296054712647706) (lf 3162451)) (node (lf 12953313433) (lf 139100906021037) (lf 860261) (lf 15369109520))) (node (node (node (lf 10403045515) (lf 128654538260526) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 129206375243915) (lf 16443580633)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 5973385299) (lf 3391773)) (node (lf 120407060603027) (lf 12416639157) (lf 68725718605853) (lf 3514795)) (node (lf 1008911880251703440) (lf 175926222979120) (lf 1621353596925313064) (lf 133051108442136)))) (node (node (node (node (lf 9518817198302440800262) (lf 95668115193886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 696397) (lf 139104127639757)) (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 4094009357) (lf 15906480331) (lf 139104664395965)) (node (lf 30238650343447) (lf 8929061900174174208146) (lf 14967054487) (lf 3457327)) (node (lf 10478164998020038606860) (lf 103916399648939) (lf 9298167940976811344028) (lf 3539313))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 11745419399) (lf 13490512007) (lf 7852679219)) (node (node (lf 113811198697607) (lf 1687747) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417126) (lf 53331750395921) (lf 3195139)) (node (lf 1253401) (lf 12416622741) (lf 14564368537) (lf 3522881)) (node (lf 157232243359758) (lf 68723839311925) (lf 193520556802128) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 16241680498) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 15638143177) (lf 16443662549)) (node (node (lf 11879456911) (lf 1876174) (lf 11879456911) (lf 11879456911)) (lf 4362477615) (lf 12470512450370236071954) (lf 3244301)) (node (lf 50031738724379) (lf 101717107859607) (lf 121510733373595) (lf 3359067)) (node (lf 15101075615) (lf 139101174472877) (lf 1908965) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 129207314768011) (lf 17248886969)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 864788446778294416) (lf 5973385237) (lf 3408159)) (node (lf 102815008776339) (lf 101717107875993) (lf 68725987057693) (lf 3178857)) (node (lf 417827) (lf 12953526449) (lf 1630362445917470794) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 1876149) (lf 1679555) (lf 1135037413930598572)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 15906611405) (lf 1153060608667254972)) (node (lf 100615985504407) (lf 7852171315) (lf 14161600663) (lf 3309875)) (node (lf 103914386186381) (lf 846779546229620890) (lf 1843423) (lf 3252619))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 1630343) (lf 134706483716275)) (node (node (lf 7600842263877932630150) (lf 15033983072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524510375) (lf 123709085573325) (lf 3285391)) (node (lf 10330573028832560988180) (lf 9002857885867424759956) (lf 1777865) (lf 3227973)) (node (lf 14966579355) (lf 95509714816837451367415836) (lf 17248821469) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 105564793733166) (lf 2885787659) (lf 2885787659)) (lf 15637749897) (lf 58829979607051) (lf 16980549845)) (node (node (lf 14027202705) (lf 123159932829786) (lf 14027202705) (lf 14027202705)) (lf 4362477609) (lf 133605361361107) (lf 3178773)) (node (lf 50029859659787) (lf 828762948696850582) (lf 999920078253801626) (lf 3539291)) (node (lf 12953297041) (lf 7084401006900703232156) (lf 15638225063) (lf 102264782405656))) (node (node (node (lf 42333143965709) (lf 119858981978166) (lf 42333143965709) (lf 42333143965709)) (lf 129204361715851) (lf 8634058124478159274122) (lf 140753864818872)) (node (lf 14161240211) (lf 92487031301390908245950482) (lf 14564368595) (lf 3178789)) (node (lf 120409073901723) (lf 12953526453) (lf 121510733455517) (lf 3359083)) (node (lf 1466531) (lf 614467) (lf 130307900334283) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 1876169) (lf 202317388120144)) (node (node (lf 96217938927759) (lf 119859653066816) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 113813078204559) (lf 2105597)) (node (lf 100615985488019) (lf 4094074901) (lf 118761350283414) (lf 3506491)) (node (lf 14832607389) (lf 102816283967642) (lf 14967070879) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1687587) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 7047159881) (lf 134156727894194)) (node (node (lf 1187857) (lf 15705071722) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 123709085573265) (lf 3416479)) (node (lf 14563877013) (lf 3825655847) (lf 15101272217) (lf 3162443)) (node (lf 10671595665) (lf 139101174472891) (lf 13060808269526108487714) (lf 9664225296))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 58827026571307) (lf 129206509478091) (lf 25099649078)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 16309182611) (lf 3277079)) (node (lf 87421711769747) (lf 35737953558553) (lf 53332555817045) (lf 3408225)) (node (lf 15101075601) (lf 1441187618913452080) (lf 15571108006) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 128655075131446) (lf 112710479093899) (lf 112710479093899)) (lf 8633913990596238000266) (lf 6241787981) (lf 2072701)) (node (lf 10182836931263069331474) (lf 133603213615283) (lf 16443449557) (lf 3309861)) (node (lf 8043492070650799079562) (lf 12953526425) (lf 139103322218709) (lf 3539307)) (node (lf 434221) (lf 1663171) (lf 129758144315562) (lf 119857237147676))))) (node (node (node (node (node (lf 155655) (lf 133051376877596) (lf 155655) (lf 155655)) (lf 1417379) (lf 696387) (lf 8389501005)) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 7315496973) (lf 1711436585126035516)) (node (lf 1237015) (lf 133603213598867) (lf 14564352199) (lf 3162411)) (node (lf 33537050976269) (lf 1414163272303001626) (lf 139103053652125) (lf 3457393))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 11342766215) (lf 13893181639) (lf 1990771)) (node (node (lf 113811198697611) (lf 133053792796736) (lf 113811198697611) (lf 113811198697611)) (lf 8707709976289488486540) (lf 999912930287337614) (lf 17248821441)) (node (lf 12282224791) (lf 12148170901) (lf 53332287234073) (lf 3408193)) (node (lf 1288046537603203086) (lf 68723839311931) (lf 53332555800657) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 1335397) (lf 40133315338247) (lf 40133315338247)) (lf 12416524455) (lf 15638012103) (lf 68727329415221)) (node (node (lf 10035389090457605734408) (lf 14631419994) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416622125) (lf 1008921229187940496) (lf 3178761)) (node (lf 17044376608779) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3424597)) (node (lf 15100797081) (lf 139100906021021) (lf 893029) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 96218878664843) (lf 129207314800843) (lf 16443580601)) (node (node (lf 5570453523) (lf 138553498501216) (lf 5570453523) (lf 5570453523)) (lf 797232803100295312) (lf 7852433491) (lf 3490077)) (node (lf 102814874558603) (lf 106115288719529) (lf 68725987057749) (lf 3539297)) (node (lf 1008911880117485712) (lf 1441187618913452080) (lf 1908937) (lf 138548666662936)))) (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 827469) (lf 139104127639725)) (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 13758980237) (lf 1153060609204256988)) (node (lf 10256632912558071889926) (lf 3825639475) (lf 14564253847) (lf 3506479)) (node (lf 10537361557) (lf 103916399648923) (lf 9298167940976811278492) (lf 3277173))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 12282290311) (lf 1695943) (lf 64329148424243)) (node (node (lf 113811198828687) (lf 14630469699) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417102) (lf 6510223433) (lf 3227907)) (node (lf 48929945346057) (lf 16443187381) (lf 15101272265) (lf 3547567)) (node (lf 157232243326990) (lf 35738221912093) (lf 193520556769360) (lf 83572547584016))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 15638012041) (lf 16443662517)) (node (node (lf 14026940559) (lf 15705161834) (lf 14026940559) (lf 14026940559)) (lf 3288719377) (lf 14698586323) (lf 3457297)) (node (lf 32437673615379) (lf 100617327796375) (lf 120410684874907) (lf 3391835)) (node (lf 10537345169) (lf 139101174472861) (lf 1941733) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 8043708269824413548682) (lf 17248755897)) (node (node (lf 12013723795) (lf 138554169589866) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 6241820693) (lf 3473695)) (node (lf 120407194820755) (lf 12416639145) (lf 105181121517887267174711324) (lf 3211625)) (node (lf 811043) (lf 17248559281) (lf 1630362445917470762) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 1745091) (lf 1067481769849749676)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 11611234445) (lf 15906480269) (lf 9445872510601273245884)) (node (lf 10671562903) (lf 4094107701) (lf 14966907031) (lf 3506487)) (node (lf 121508719730843) (lf 103366643826858) (lf 15101321423) (lf 3277175))) (node (node (node (lf 13355835527) (lf 548899) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 5973352521) (lf 134706483585203)) (node (node (lf 7600842271574581174410) (lf 1597541) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96218744414351) (lf 114912858316945) (lf 3293443)) (node (lf 10330573028832560988168) (lf 1499191) (lf 14564270233) (lf 3260741)) (node (lf 87421577519247) (lf 106115557187765) (lf 17248821457) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 12175256454401242972170) (lf 16980549813)) (node (node (lf 7674638247921714299016) (lf 14630559834) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362477585) (lf 133604958691475) (lf 3227925)) (node (lf 50031738740763) (lf 101167352037526) (lf 990912328639266970) (lf 3244381)) (node (lf 15101075613) (lf 9298010295745849426076) (lf 15637995687) (lf 105563317338136))) (node (node (node (lf 9887797121270329483274) (lf 123157516910646) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129205167022219) (lf 1679437) (lf 140753864687800)) (node (lf 14161436819) (lf 102816619602099) (lf 14832804051) (lf 3195173)) (node (lf 120409073868947) (lf 12416622745) (lf 139103053766861) (lf 3391851)) (node (lf 1859747) (lf 680003) (lf 129207851638955) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 10604027934) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 1745101) (lf 202317388120112)) (node (node (lf 113810124972175) (lf 123158187999296) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 999913480378728646) (lf 17249050849)) (node (lf 10671546515) (lf 7852236853) (lf 122060287819926) (lf 3522875)) (node (lf 121508719730837) (lf 1548349) (lf 1827023) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 1687715) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 5973286921) (lf 134156727763122)) (node (node (lf 26939175837705) (lf 16241279043) (lf 26939175837705) (lf 26939175837705)) (lf 96768768688270) (lf 1008921229322191048) (lf 3482023)) (node (lf 14564139161) (lf 3825655831) (lf 14564270233) (lf 3244363)) (node (lf 12953313437) (lf 103916399665309) (lf 16309379299) (lf 13825605648))) (node (node (node (lf 9597722763) (lf 123156980039726) (lf 9597722763) (lf 9597722763)) (lf 58827831894059) (lf 113813212455051) (lf 17248985321)) (node (node (lf 5570207763) (lf 138553095848026) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 133605361344659) (lf 3490073)) (node (lf 87421711769739) (lf 35737953542169) (lf 53332555817037) (lf 3440993)) (node (lf 1008893188419813520) (lf 1441187618913452080) (lf 15570878630) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695749628042) (lf 7315529805) (lf 68726792364093)) (node (lf 10182981046451145187346) (lf 133602810945683) (lf 14564368533) (lf 3326245)) (node (lf 8043618171440365453450) (lf 12416524441) (lf 123709890928797) (lf 3244397)) (node (lf 827437) (lf 1728707) (lf 1062978719843958954) (lf 123155772080156))))) (node (node (node (node (node (lf 286727) (lf 138548935098396) (lf 286727) (lf 286727)) (lf 1482915) (lf 630857) (lf 8389500973)) (node (node (lf 17043571204103) (lf 13825949754) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 14027432139) (lf 139104664527069)) (node (lf 17044108140563) (lf 6863008549520194945170) (lf 14564352151) (lf 3359023)) (node (lf 51129237020685) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 13893181639) (lf 7852679267)) (node (node (lf 96217938911367) (lf 138551351017536) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 1712209) (lf 3162371)) (node (lf 12282159239) (lf 16443154611) (lf 1549287205720621080) (lf 3473729)) (node (lf 1288046537603203086) (lf 68723570860085) (lf 1585320401323098192) (lf 3506557))) (node (node (node (lf 9740205152083657170950) (lf 15704809578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11342766217) (lf 14564335817) (lf 13724904574675183108148)) (node (node (lf 9731956877) (lf 15034073184) (lf 9731956877) (lf 9731956877)) (lf 35737416622121) (lf 1728595) (lf 3326217)) (node (lf 32437673631771) (lf 101717107957927) (lf 1558295504352788506) (lf 3178841)) (node (lf 12953313425) (lf 139101174472885) (lf 958565) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 129204361732267) (lf 120410416439435) (lf 16443449529)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 864788446912544912) (lf 6241853525) (lf 3522845)) (node (lf 120407060603019) (lf 106115288719513) (lf 53332555767837) (lf 3309923)) (node (lf 319523) (lf 106115557171377) (lf 1908905) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 11953940565911115726914) (lf 130307900154029)) (node (node (lf 87420906365067) (lf 128655343566906) (lf 87420906365067) (lf 87420906365067)) (lf 7315234829) (lf 14832771277) (lf 1153060609204256956)) (node (lf 100615582834835) (lf 4094074931) (lf 14967005383) (lf 3522863)) (node (lf 14832345243) (lf 103916399583387) (lf 9298167940976408625308) (lf 3309941))) (node (node (node (lf 13355786375) (lf 12482723875) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 13893165191) (lf 7718199347)) (node (node (lf 6420178585566483398790) (lf 14631329882) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899384334) (lf 53331750363153) (lf 3252619)) (node (lf 48932092846103) (lf 12685058197) (lf 1843417) (lf 3178821)) (node (lf 10671579287) (lf 68723839311917) (lf 123710025212121) (lf 85771570872336))) (node (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (lf 12416524425) (lf 1663051) (lf 139104664576213)) (node (node (lf 11879456905) (lf 16242032754) (lf 11879456905) (lf 11879456905)) (lf 4362477613) (lf 16309199059) (lf 3490065)) (node (lf 50029859659795) (lf 101167352135846) (lf 999920078253867210) (lf 3473755)) (node (lf 12953297049) (lf 139100905971869) (lf 2007269) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082649227) (lf 8634004080183119200394) (lf 15638143161)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 7852433429) (lf 3490079)) (node (lf 102815008776331) (lf 12416639129) (lf 123709890977997) (lf 3309929)) (node (lf 1368227) (lf 1153027620096901296) (lf 1630362445917274154) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 13825720350) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 1679561) (lf 1135037413527748780)) (node (node (lf 96216999387271) (lf 13087801408) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 8707854109071898132620) (lf 2105567)) (node (lf 10268893319) (lf 3825639445) (lf 122060287918278) (lf 3359035)) (node (lf 12684861589) (lf 103366643826842) (lf 1827035) (lf 3309943))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 2751782921) (lf 7047094345) (lf 133605898215603)) (node (node (lf 7600842271574581174406) (lf 1876163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 792729753094504590) (lf 123709085573321) (lf 3326211)) (node (lf 10268893321) (lf 3825655859) (lf 1777817) (lf 3293509)) (node (lf 999886538786652302) (lf 106115557187757) (lf 9445746397716005191888) (lf 102264245534736))) (node (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 12175328511995280900106) (lf 9298262528114529304756)) (node (node (lf 1204243) (lf 15369715802) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 16309248211) (lf 3277077)) (node (lf 85232590831888008332066826) (lf 100617260679318) (lf 999919527894007962) (lf 3318163)) (node (lf 12953264273) (lf 9298023808193998979228) (lf 15235342503) (lf 10201096216))) (node (node (node (lf 9887797121271134789642) (lf 12214640694) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 6862972516324592599178) (lf 5436448843) (lf 134155989614776)) (node (lf 7748434236364146507923) (lf 100617462112403) (lf 16443416787) (lf 3227941)) (node (lf 120409073868939) (lf 106115288604825) (lf 121510733389981) (lf 3457387)) (node (lf 368681) (lf 811075) (lf 129758144512202) (lf 13087506460)))) (node (node (node (node (lf 873787397950750854) (lf 15369224222) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745435815) (lf 1876173) (lf 202317387923504)) (node (node (lf 113811198713999) (lf 12885729344) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 936862535504150670) (lf 17249050817)) (node (lf 12282159251) (lf 7852171285) (lf 122059885166742) (lf 3277117)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 1826975) (lf 3219847))) (node (node (node (lf 1122313) (lf 14630469667) (lf 1122313) (lf 1122313)) (lf 7046897705) (lf 7047028745) (lf 133605831098546)) (node (node (lf 44531361882121) (lf 16241942642) (lf 44531361882121) (lf 44531361882121)) (lf 96768768655502) (lf 941365585509941392) (lf 3514795)) (node (lf 7969822186296669536392) (lf 3691405351) (lf 1794139) (lf 3293515)) (node (lf 15100797085) (lf 139100906021045) (lf 8929278099347788546210) (lf 119856431841296))) (node (node (node (lf 10403029131) (lf 11677769774) (lf 10403029131) (lf 10403029131)) (lf 90067113590792198824411146) (lf 129207314784459) (lf 17248985305)) (node (node (lf 1812127763) (lf 15369764960) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 8929206032956583854226) (lf 3162395)) (node (lf 102815008792731) (lf 35737953443865) (lf 68725987057755) (lf 3473761)) (node (lf 1008911880251736216) (lf 175926223011896) (lf 15168225446) (lf 10201374744))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 5436448781) (lf 1711436585663037532)) (node (lf 10182981059645284720658) (lf 102816619585683) (lf 16443482325) (lf 3162407)) (node (lf 8043618172539877081226) (lf 7084382990303170461848) (lf 139103322218701) (lf 3285391)) (node (lf 827445) (lf 1859779) (lf 129207784521898) (lf 10469810204))))) (node (node (node (node (node (lf 548871) (lf 10940039198) (lf 548871) (lf 548871)) (lf 1417385) (lf 696393) (lf 110016824868412175078228012)) (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 3288702989) (lf 14832738507) (lf 139104664527037)) (node (lf 17044108140551) (lf 8929043885775664726162) (lf 14967054535) (lf 3408175)) (node (lf 10478164998020038606868) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3506545))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 12282355879) (lf 1646791) (lf 7852679251)) (node (node (lf 113810124955783) (lf 1687619) (lf 113810124955783) (lf 113810124955783)) (lf 26941189349391) (lf 6510223437) (lf 3187075)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 1777877) (lf 3506497)) (node (lf 157232243359766) (lf 68723570860061) (lf 193520556802136) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 16241279011) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749927) (lf 15638077641) (lf 16980549875)) (node (node (lf 9731956873) (lf 1687653) (lf 9731956873) (lf 9731956873)) (lf 35737416622097) (lf 63228026183699) (lf 3178765)) (node (lf 50029859676187) (lf 101717107957911) (lf 121510733439179) (lf 3211609)) (node (lf 15100797073) (lf 106115557073053) (lf 1876195) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 129206509461643) (lf 17248887001)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 864788446912512144) (lf 7852466261) (lf 3359007)) (node (lf 120409073885339) (lf 12953526455) (lf 68725987057741) (lf 3342691)) (node (lf 352291) (lf 17248559293) (lf 1925227) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 1646787) (lf 139104127393965)) (node (node (lf 96216999387275) (lf 133053390143546) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 15906513101) (lf 1153060609204125884)) (node (lf 10268893331) (lf 3557187605) (lf 14967005335) (lf 3162419)) (node (lf 121506572230805) (lf 102816351084699) (lf 15101321435) (lf 3162487))) (node (node (node (lf 10134610055) (lf 12483584058) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 13893165191) (lf 134706483716307)) (node (node (lf 7600770206283894702214) (lf 15033172035) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360112928808026126) (lf 6510223377) (lf 3260675)) (node (lf 48932092846101) (lf 16443220149) (lf 15101272217) (lf 3195205)) (node (lf 10671579279) (lf 68723839311901) (lf 15101305049) (lf 86871082516496))) (node (node (node (lf 1812045835) (lf 102266258800686) (lf 1812045835) (lf 1812045835)) (lf 15637881001) (lf 58829979623499) (lf 139104664576181)) (node (node (lf 114910844559497) (lf 16913121404) (lf 114910844559497) (lf 114910844559497)) (lf 3288702993) (lf 14295916691) (lf 3522833)) (node (lf 32437673615371) (lf 101167352135830) (lf 999920078253867162) (lf 3490139)) (node (lf 15100780697) (lf 139100905906333) (lf 15638225095) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 13825916982) (lf 1155085) (lf 1155085)) (lf 129205167055019) (lf 8634058123378647646346) (lf 140753864818904)) (node (lf 12013756563) (lf 63225878437907) (lf 102762974726248130400632852) (lf 3522847)) (node (lf 120407194820747) (lf 106115288703129) (lf 139103053766869) (lf 3342697)) (node (lf 1400995) (lf 1597507) (lf 1630361895557480490) (lf 102265050841116)))) (node (node (node (node (lf 1597579) (lf 119857371365406) (lf 1597579) (lf 1597579)) (lf 10846928731713944436742) (lf 1745097) (lf 7315529777)) (node (node (lf 113809185431687) (lf 13825998912) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 114912858267791) (lf 2097374)) (node (lf 12282175639) (lf 7852204085) (lf 122060287918230) (lf 3391803)) (node (lf 12684861581) (lf 103366643761306) (lf 14967070927) (lf 3342711))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 5436416009) (lf 134156727894226)) (node (node (lf 7600842271574514024582) (lf 15704342595) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96768768688294) (lf 114912858284177) (lf 3350935)) (node (lf 12416393367) (lf 31339772698647) (lf 15101272265) (lf 3342661)) (node (lf 10671595673) (lf 106115557187741) (lf 1859683) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 13825851438) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 120410416455883) (lf 942135)) (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 14698569875) (lf 3211543)) (node (lf 85232590957988797898440714) (lf 1515577) (lf 1810525) (lf 3375457)) (node (lf 15101075609) (lf 1581121) (lf 15571108038) (lf 13825671192))) (node (node (node (lf 112709673787531) (lf 15369420854) (lf 112709673787531) (lf 112709673787531)) (lf 8633859947400709554314) (lf 5167996941) (lf 140753059381432)) (node (lf 1220629) (lf 133602945179827) (lf 14832836821) (lf 3260709)) (node (lf 6862900449933387776138) (lf 12953526441) (lf 139103053766813) (lf 3506539)) (node (lf 434217) (lf 1630403) (lf 129758144512170) (lf 13825703964)))) (node (node (node (node (lf 1006706695) (lf 128653464518686) (lf 1006706695) (lf 1006706695)) (lf 100616656707719) (lf 1876181) (lf 202317119488048)) (node (node (lf 96217938911371) (lf 15369502784) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 999913480378728590) (lf 2105569)) (node (lf 100615985488007) (lf 12416622771) (lf 1777753) (lf 3350935)) (node (lf 1302559) (lf 35738222026797) (lf 14966972575) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 14631067738) (lf 13745036271623) (lf 13745036271623)) (lf 7046766601) (lf 14027399367) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 16912449603) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 96218677297294) (lf 1008921229322190992) (lf 3547567)) (node (lf 1269787) (lf 3691405335) (lf 1558296054712647754) (lf 3342667)) (node (lf 10671562897) (lf 103916399599773) (lf 827491) (lf 123154966773776))) (node (node (node (lf 11476770955) (lf 15369355310) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 120410282221707) (lf 17248985273)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 1744981) (lf 3375389)) (node (lf 102814874558611) (lf 106115288719541) (lf 53332555816989) (lf 3490145)) (node (lf 1008911880251736208) (lf 175926223011888) (lf 1908841) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 105565599039546) (lf 112711552868493) (lf 112711552868493)) (lf 4094009387) (lf 7315628109) (lf 1711436585663037500)) (node (lf 954862087250813074) (lf 133603213631667) (lf 16443416725) (lf 3211559)) (node (lf 1286173) (lf 1531963) (lf 123709890863261) (lf 3375473)) (node (lf 10773348927599370633250) (lf 598083) (lf 1941613) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216a477c4d50a29 0x181a478c7bf0596 0xb4c42848f38b86 0xb243db48f58596) (w 0x10823d8c8f50f62 0x10fc24f48f5888a 0x1ea437348f78946 0x1c8247dc72111f3)) (q (w 0x23ec1ef48fd8f52 0x24060a981a691ff 0xe52481c0630159 0x12cc24f490581d2) (w 0x242635f8728920f 0x1af4393490b87c2 0x2222486c6ed07c2 0x16ec2eb490f82a6))) (q (q (w 0x14ce29984209223 0x1d5a489c7a90e09 0x245e0d5891591f2 0x1c5248cc9150b55) (w 0x246e3ab87158f52 0x1be248ec4af0f5d 0x247e0ff87350eaa 0x24640d34921881a)) (q (w 0x1c1647e87049247 0x17d247ec4630a99 0xd3a492c3f907fa 0x13542a6492786ae) (w 0x24ae01784a09253 0x1284496c48511e9 0x12cc25b8420925f 0x24ce24a84209263)))) (q (q (q (w 0x1bba49ac5bb0be9 0x24de0d486ef8d7e 0x181c39887910ef5 0x1d843664607881a) (w 0x1dfa49cc7870d9b 0xb241f0493b9226 0x1c243c286ea927b 0x2506081834e927f)) (q (w 0x16aa4a1c5bb0bed 0x54c0d44945895e 0x24be49784a2928f 0x176a4a4c25b0555) (w 0xc0c00e494b8452 0x1e6c387494d83e2 0x1c3e0ff82f10de2 0xf6a4a7c1230369))) (q (q (w 0x111428d43db8746 0x24fc0d44951887e 0x255608481aa92a7 0x1a324abc31f0609) (w 0x1c824acc291052a 0x25761c0895b8e2a 0x7fa4afc3a307ba 0x1b2437b80750816)) (q (w 0x1b4c36a86ad0d62 0x14001800101f2 0x7340e7889a8817 0x1fdc231880092c3) (w 0x1c2415649638ff2 0x6ac37589658d76 0x7c01180bb12cf 0x75c3f849698042))))) (q (q (q (q (w 0x6044b087fb12d7 0x25be3c886d292db 0x1f6c3e981d30f91 0x25b60c0803f12da) (w 0x1b4403a840901f5 0x25c600180010d8e 0x74e3ed81d30fa5 0x25ac3e4497392c2)) (q (w 0x1d4a4b5c9730ff6 0x25aa4b7c0fb12de 0x25bc2b549738302 0x17624b7c4eb0902) (w 0x25bc2d44975844e 0xfc0c080bd0006 0x102c18e83190cfe 0x25be01f80410302))) (q (q (w 0x3ec27484eb0b49 0x1d436486ad0da6 0xf644b6896f0906 0x1b0439087570f3e) (w 0x8400181ab0dce 0xc5405e80bb003e 0x54c020840b0632 0x25c4353870304ba)) (q (w 0x144b4803f0302 0x102a002c0010502 0x19f4341831b0512 0xc6418e86808503) (w 0xa06140828d0816 0xa2614483190815 0x18ea18cc5350ced 0x23ec0d543d98c8e)))) (q (q (q (w 0x7e407c45a587be 0x3e600186d112e2 0x1ccc20581fb0819 0x1b541c086b1061e) (w 0xc275848101f6 0x25ca0fcc289000e 0x2f405d85a50b52 0x1b9c36087570512)) (q (w 0x1ba435c871703f2 0x55c00f80210356 0x1a9c36e80010006 0x1040c0800501f2) (w 0x2242002c03f0086 0x25aa0abc8a5076e 0x2ec02082890b4a 0xfc0c08021003e))) (q (q (w 0x1b543be873283f3 0x3ee07d840d061f 0x55c1e583c310fd 0x1ab648b85a882af) (w 0x55e0ab819d0aae 0x16a43d087a30eb1 0x3ea358c55d0502 0x1c00185590ab6)) (q (w 0x55c3fe86ad0da3 0x842d281f90d62 0x10c05d806f003e 0xa2409f80f7017a) (w 0x54c01f80410302 0x6f43e54005800a 0x73c40c41578fb6 0x2ac43741f9836e)))))) (q (q (q (q (q (w 0x27c00e46b1909a 0x1b4e426886d1056 0xfc0ab800503f1 0x1d843af4157800a) (w 0x16a448bc72703f3 0x1b444b5c3df12d3 0x73440d880f12db 0x6ec3e9496f836e)) (q (w 0x1af439383df12e3 0x1f2c36885a90ebe 0x2ec0ab896f0fba 0x10414480bd0086) (w 0x3e435386dd02aa 0x6040008003007e 0x25b43fd4157800a 0x1ff40e081c30fe2))) (q (q (w 0x2ec0ab87e50f92 0x10414480bd0086 0x3e435386dd02aa 0x6040008003007e) (w 0x1afc3d34001800a 0xa241ef87290502 0x3e647f81a2800b 0x6940aac9150b51)) (q (w 0x1e843d1872282af 0x13ac24080fa8303 0x25aa07dc0070006 0x1c9c1ef44818512) (w 0x25aa368c75f0d7a 0x206c40c880f01f6 0x55a36ec17f0512 0x3e44b0889d01f6)))) (q (q (q (w 0x840e781cd0dba 0x2f402180bb003e 0x1040bf82890002 0x59400e41cf807e) (w 0x1ea43a446dd82c2 0x102a44ec7570e93 0x1c5a0fdc1fb03fa 0x1b7444341fd8f46)) (q (w 0x72205c883105e 0x58c36ec8ad107e 0x102e205816702be 0x73a41fc7490f3d) (w 0x230400e41cf836e 0x20c400e484b9096 0x22c400e4831912a 0x20bc00e48419082))) (q (q (w 0x55c0e9482f9106 0x2ec00f802101f2 0x3ec1448001017a 0x10c0bf804103f6) (w 0x25c20e9c1cf007e 0x3ec0de87db0902 0x74c3e5817f03f6 0x2f402080430176)) (q (w 0x1bda0dec03f039e 0x3f40ff86d50efa 0x103418780fc839f 0x1c00184ed063a) (w 0x16a440c40fd8b8a 0x10ac24d41a5834a 0x15f42bc842083a7 0x208c0ab88e2861f))))) (q (q (q (q (w 0x15cc22b85508903 0x14ce29485328af3 0x4f22bec227056d 0x230a36ac365022e) (w 0x1a0247fc8590156 0x1c435c80fd0f42 0x161ef80050e46 0x3ee0c281fb01f5)) (q (w 0x1c920c2c6bb0e11 0x60c14441fb92ca 0x229407c88228307 0xf7c0d1880e8513) (w 0x12c625884208e13 0x258600b801b02ed 0x25961fc83fb0a99 0x3f24b6c2eb0705))) (q (q (w 0x1734345407180e2 0x1afc3c440fd8b96 0x1ca6394896f8c3e 0x20ae436882b0039) (w 0xaea4b8c6bf0e19 0x89c1aa497384c6 0x25e62b9842092ef 0x25ee43981571015)) (q (w 0x25f6410815711c1 0x1bb24bfc7a30f41 0x14d433946ed8d7a 0x260e1bc86471303) (w 0x1a024c2c69d0d2d 0x2ac15d407180e2 0x3ec0388280930f 0x1cb420640718306)))) (q (q (q (w 0x172c2e6868c8503 0x1b9c39187089313 0x1e7c3d086c10d72 0x7fc35b86fa8e13) (w 0x103418a891e8d6f 0x247e34d86968df7 0x15424c5c061057d 0x191c339498d88ca)) (q (w 0x26462c88696931f 0x1c2403882890d36 0x10c05d801f0042 0xfc02081830002) (w 0x1b520e1c1c303ae 0xa3c1c942898a6a 0x18e236ac3b507da 0xf414447098b9a))) (q (q (w 0x19c1c9428981ee 0x1d640d24993872a 0x1e8436086b90dce 0x191c24080710f3e) (w 0x1a841bc85350ce6 0x844bd865712fa 0x3ec00080bd003e 0x70c01f80430082)) (q (w 0x18c1cc41a58512 0x120648987568513 0x7040d246c1855a 0x1b9e26b8516834b) (w 0xd524bdc0a11061 0x6d24bec1ed03e2 0x25ec44b4995813e 0xfdc1fd851c92f7))))))) (q (q (q (q (q (q (w 0x266621588c4932f 0xf8c4cdc42b112d 0x16a43af86bd0e4e 0x167409d851b1332) (w 0x6940ef83570226 0x10407d81830386 0x2f40de803f0086 0x6d21f1c0b90176)) (q (w 0x4f24ccc0ab0b3e 0x77c1f181130a6a 0x3dc0de81c3034a 0x18e201ec03d0172) (w 0x1a8c34b41a58c8e 0x1f4c3ed81bd8b22 0x7c01080f902ae 0x3ec00080bd0176))) (q (q (w 0xf402081830086 0x26143f14001807e 0x1d6435c87a100e2 0x2f40e487db0b52) (w 0x1674020804301f6 0xf401f80010f96 0x16a448f87da8043 0x1c9c3f186bd0ebe)) (q (w 0x843e983df000a 0x2ec00087cb0b3a 0x60c02180fb017a 0x601f803d0082) (w 0x1a5a002c1fb07bd 0x89c15e40218b26 0xfe3d1874a807b 0x1282020c5bb0c79)))) (q (q (q (w 0x191c33740438856 0x126c03280ac80e3 0x11942a640bb8942 0x3e611385da817b) (w 0x201207dc227057d 0x223a0abc3a30742 0x17720c1c8030742 0x6aa0e1c3f707fa)) (q (w 0x262c1cb43e3921a 0x215400e459384da 0x25f400e46a3904e 0x20ec00e46b9932e) (w 0x51c46846bd9152 0x173431b483b8ff6 0x9b415d491f8b8e 0x6724c2c0a312fb))) (q (q (w 0xaf24c5c583079e 0xe4a4cec21905b2 0x19c24cfc3b305e6 0xd3a4d0c5c90b9a) (w 0x1e0a086c10d05fa 0x269630f89a38d76 0x1fec471856111a1 0x26a614f85f8934f)) (q (w 0x106c26149ab8522 0x1ea43b849ad882e 0x1ea621784a08ee3 0x26be1d3825b0709) (w 0xf824d8c2c707c1 0x6041ee49b383f6 0xc7c1938394936b 0x26e639083dc936f))))) (q (q (q (q (w 0x26ee1ee895b0705 0x1bc44dec79b0d49 0xaba4dfc1ff0012 0x1c141ef49c184b6) (w 0x1a9400449c38556 0x25fc3c046a58d4e 0x271601b84a08d4f 0x1c1a4e3c28f04f1)) (q (w 0x163238bc7170f46 0x256c1c249c989e6 0x27361ac88669397 0x1c6a4e7c1710a9d) (w 0x1c543cf46bf8d7e 0x19c03485fc8e37 0x274e23184a293a3 0x275603180650bf9))) (q (q (w 0x161a35dc6bb0e49 0x1aec3c149d789fa 0x15be2b789788d77 0xaea3bac7850ee9) (w 0xaea4bcc291052e 0x19c15f49d98482 0xbb6176838293b7 0x1a423b9c7a30ee5)) (q (w 0x24ec15549dd8bfe 0xfe41fd85549277 0x1cb43cd874093bf 0x1ce63cd87388e83) (w 0x278620684530e5a 0x278e05380ab0d45 0x15524f2c6010d05 0x180430e49e789aa)))) (q (q (q (w 0x27ae21584a293d3 0x1fc22b6c56d0841 0xe428e49ed874e 0x13dc21049ef806a) (w 0x12344a8851713e3 0x225c053897a93e7 0x27d610682e892f7 0x14724fbc29707a1)) (q (w 0x13cc21049f9885a 0x19dc195865493f7 0x16c434b49fd8cde 0xb9c10382e493ff) (w 0x177c31f866e85cb 0x28062ef867685cf 0x12c2501c31f06f9 0x24ec30e44b1896a))) (q (q (w 0x281605584a2896b 0x1cb2386c96f0e19 0x1cb62068009137a 0xd52100c2010039) (w 0xbfc1cc496f85fe 0x281e1da8396937b 0x162a368c6d10b4d 0x128a2c4c5890836)) (q (w 0x1d843c3458b80d2 0x282e26a85169413 0x153c506c4fd0c6d 0x118c24d44d189a2) (w 0x19bc1278672941f 0x284e14689209423 0x69c50ac9150b4d 0x1554243854e942f)))))) (q (q (q (q (q (w 0x286e17f863c9433 0x176a50ec7a30dd1 0x18da50fc447087e 0x1a42364a218b76) (w 0xf72511c54f0a9a 0x18042f44a25875e 0x21a41d1887c944f 0x1d2a514c6a10d32)) (q (w 0x150c480874b943a 0x98c1094a1d82a6 0x28ae114821d003a 0x69a48cc9190351) (w 0x132c2354a2d828a 0x1472517c3f90842 0x150a518c59b0856 0x276415f4a338aba))) (q (q (w 0x1a4030849e93b3 0x28de44e85a6946b 0x1c7c39f4a398a82 0x1cfe00484550d6a) (w 0x1d7a51dc6090be9 0x115c483475f9412 0xbfc31c49078d2a 0x28f626a88589413)) (q (w 0x1e8c51fc7590b4d 0x192431b47a18f42 0x1cde39b840c9483 0xdf2521c5bb1481) (w 0x6043414a45826e 0x29261d183dd148f 0x1a5a525c4a50b51 0x9cc4a64a4d8d42)))) (q (q (q (w 0xc140098274949f 0x246e48d85a894a3 0x145a529c915034d 0x126a52ac515006e) (w 0x128a52bc49f0066 0x29664fc842d005e 0xe0a52dc31f0ce5 0x147c33b4a5d874e)) (q (w 0x298628f85a694bf 0x298e34f852d0b69 0xe41108a4f14a1 0x84c2f285d70bb2) (w 0x18dc31e85fd064a 0x1084244860d0b76 0x215442f88271486 0x227644e85a88c1b))) (q (q (w 0x1e0c3c2875d0b51 0x1e143ae85aa9487 0x1e0e25286190f06 0x1084248848f0b69) (w 0x293e12483528b6b 0x122424781d310ad 0x215442f84cd0842 0x3b41a7460d8c1a)) (q (w 0x299634c869694a3 0x17942ec82430ced 0x29a634f869694cf 0x1762535c59b10ad) (w 0x18e2536c5e50442 0x1832537c64b05ee 0x1cc4206460d94d6 0x29c63ab85a68e63))))) (q (q (q (q (w 0x1772539ca370a7d 0x191c3454a75885e 0x54c1c34a778d32 0x29ee1b6835294f3) (w 0x29f632582f70c75 0x103253fc1530a85 0x16dc31b47358e6a 0x2a0e325863a9503)) (q (w 0x103252dca5b0c75 0x1d843a747418e82 0x2a160ba85548e9f 0x130a543c5570b51) (w 0x1ac2354a898136 0x72545c5f70bea 0x9d2546c0ef14aa 0x298a547c3890522))) (q (q (w 0x121c2428a638b22 0x215442f8a410842 0x2a4630685bb0bea 0x1342549c0eb0039) (w 0x18f442a8827151a 0x11ac2ca863709f2 0x134620d806b10aa 0x166c546c42b0a29)) (q (w 0x250c27c84d1152b 0x18342dd85f50c6e 0x27bc549851689a3 0x1a5c32e865b0bb2) (w 0x209c31e863710aa 0xe0438d86808cb7 0xfb442788510746 0x198c109828f04d2)))) (q (q (q (w 0x95442f88270bca 0x2a4e19282eb0c7e 0x7453383010459 0x175c2ec80390a0e) (w 0x1a44432855d1526 0x1ac54786370d2a 0x216c41389430c7a 0x117442c84871522)) (q (w 0x217c42a84d10842 0x196c30685bb0bea 0x250c2dd85f500d6 0xd641f044d18c1a) (w 0xd3c01a834c8cb7 0x2a3e1b38672904f 0x8b2184c1f10611 0x173432a422d83da))) (q (q (w 0x16f60f985bc8cab 0x1372183c1f1060d 0x7bc13a44dd87f6 0x9e60f7827884eb) (w 0x11aa13bc1ef04ed 0x7c4182446b87f2 0x9ee0f7827a860b 0x184a237c3f908dd)) (q (w 0xfe423646138b96 0x11c61fc847088db 0x1852496c3f91259 0x172c30846158b96) (w 0x15e62cb85788c23 0x279a4abc1f112ad 0x166c0e949e78b2a 0x2a461eb87b083a7)))))))) (q (q (q (q (q (q (q (w 0x271a4f1c0a113c5 0x167c50249c783de 0x11561f88454940b 0x97a229c3f108a5) (w 0x17042f0425f83ce 0x19162e286448bc3 0x1322178c1e905e1 0x79c12e44c987e6)) (q (w 0x85e0f2821684bb 0x262a0f5c1eb0b71 0x165c05e45b98102 0x262e2cd89f8817b) (w 0x146a47ec59711f9 0x7a438749f98b3a 0x27ce4cb89f28e1f 0x1cfa515c1ef1455))) (q (q (w 0x1acc004473f87e2 0x1ad635a80088d67 0x22354c6a90011 0x1abc00446ab8d56) (w 0x1abe37881fe8013 0x7fa378c6f303fd 0x1bdc0ff46f38dea 0x7fe37c81fe8deb)) (q (w 0x103237bc72f0819 0x1d0c277440d8e66 0x1be63c9865889df 0x1962397c7950cb1) (w 0x1e3c32c47338f2e 0x1b863d186e08cb3 0x1b2a277c79909dd 0x1d8436d46cb8f0a)))) (q (q (q (w 0x1b8e3b086e28db7 0x1b92367c72b0d9d 0x1e6c37e46e58e56 0x1c0e3cd87028dfb) (w 0x1aa232cc79b0cb1 0x1e7437846a98f3a 0x1bde3ce86f68de3 0x1bca355c7910d55)) (q (w 0x1e4439846f38f22 0x263be80088e57 0x103237ac77d0de9 0x1d5439e440d8efa) (w 0x1ace3aa86b28e63 0x1b1239ac7550e69 0x1c7c35a46c58e3e 0x7b60f6801c8d6b))) (q (q (w 0x72102c2050039 0x7bc00e41f383e6 0x7c60f8801c83df 0x72101c2030039) (w 0x210c00e471f906a 0x1d0e403801c8e7b 0x723aac8490039 0x211400e47618fd2)) (q (w 0x3e0078212803b 0x84a00ac0150425 0x20dc10940198032 0x16fc1fa81ea8427) (w 0x16f62e385bc83d7 0x1c7a0f9c3fd03e5 0x22cc39e471f87de 0x84e45a82128e7b))))) (q (q (q (q (w 0x1d523a1c8130e85 0x1fd43b04755917a 0x7645c801c8ec3 0x29a23bec22b0609) (w 0x52452e47858b22 0x1e461a389568f1f 0x1e4e00a800f03e1 0x9da3cac3a107b9)) (q (w 0xa4413b479780ce 0x3c43ccc399072a 0x1aec30e479b8026 0x1acc388479d87be) (w 0x13cc50642f185e2 0x18e427a863c8e23 0x1fa60d488088f47 0x128424d806508dd))) (q (q (w 0x20d63a58544900f 0x20de347829f0c25 0x2a02421c3ad0d6d 0x268c30e4845898a) (w 0x9de03182769093 0x1a8a459c6a70cfd 0x22d600a8019001e 0xbac506c4c50c75)) (q (w 0x177c10a85da94bb 0x2a4e2478a629503 0x1a8a493c2eb124d 0x147254bc11d024a) (w 0x6043404a998862 0x17f414a86149537 0x2a7e01881ec953b 0x1a8a550c2eb1281)))) (q (q (q (w 0x1a43514aa380ca 0x29542a6854f01d2 0x2a9e2658aa58a2e 0x152c51a8a570d45) (w 0x181430189209553 0x2ab630086189557 0x1a2a557c69f0041 0x2ac63288837906e)) (q (w 0x1502394c72907c1 0x1472559c1470ac2 0x217c45a4ab58066 0x13263a084c8916b) (w 0x1d062ce81130a2d 0x16062c085830841 0x13142fa844d0a7d 0x19f255bc4d10b76))) (q (q (w 0x3b426e4ab98c02 0x175a55dc51b0a2a 0x133431b4abd884e 0x2afa560c4f9157f) (w 0x8841a9464d8c9a 0x1cac3a9856a957f 0x135c0b286a28ad7 0x1d4e2ca854d0aa2)) (q (w 0x2a92561c1251531 0x1dba552c59509aa 0x109c28a476f8d6e 0x2b1e3d08680958b) (w 0x1452564c9170b4d 0x134421389110892 0x2b2e234855089a3 0x11a42a94acd82ea)))))) (q (q (q (q (q (w 0xee41cb455382ea 0x2b461d086d0959f 0x2a2a569c5690b4d 0x2a2e2dd8935090e) (w 0xc1a56ac4310a35 0x2b5e1cc83970642 0xe5a56cc155034d 0x2b761398adb82c6)) (q (w 0x2b7e07480ef069d 0x153c31d813f12d9 0x1e6e079879a95c3 0x17f42fa82690c29) (w 0x2b96301861895c7 0x2ace374803f1565 0x16a2573c2ff0699 0x15c42104ae98ad2))) (q (q (w 0x48456a4aeb8aea 0x2bbe33385da95db 0xfb2214c4290a35 0x8b2578c3670d42) (w 0x2bce2ec85d70072 0xd541a9831f0611 0x2bde08f822b15eb 0x2be621385310a35)) (q (w 0x24b257dc51f0ce5 0x149c2104afd89e2 0x178c2eb4aff8a62 0x2af62f18abc9603) (w 0x23d2581c12515a9 0x1a5a47ac4f7091a 0xde433b4b058b2a 0x4ac0d54b078d42)))) (q (q (q (w 0xe8c1ee4b098182 0x5860b0854e9617 0x1d4c22f86a309ae 0xe8c1ef4b0d8b2a) (w 0x2c4608b81dc961f 0x1a6432983610ce1 0x2c5635987009627 0x27f251dc45d1475)) (q (w 0x29a24fec417088e 0x1c0c12e4b178b1e 0x13143a0425d8d5e 0x2c6e17e83549633) (w 0x174c28c4b1d823a 0x19cc1a984f5163f 0x2c861b681170cee 0x268c33e82e70c31))) (q (q (w 0xb9e3ac897f0eba 0xe52591c3610ce5 0x1952592c3bb05e6 0xf3c3484b27865e) (w 0xdac33b4b298c16 0x183c3484b2b8bca 0x2cbe2e88352965b 0x22d2598c3a30da1)) (q (w 0xd4c1a7822105e6 0x22d61398269152e 0x175a54bc66d165d 0x1d2429f4b2f8a0e) (w 0x2c8e3258b229667 0x1a0259ac89d0a7d 0x16542684b37936a 0x136c31e4b3989aa))))) (q (q (q (q (w 0x110422489109677 0x2cfe2f1866e967b 0x178244ec89d1465 0x1e2c3b58645080e) (w 0x101e14286f50de2 0x15323c5c109034d 0x29da5a0c4910912 0x2d0457f4b438ae6)) (q (w 0x10825a0c4d50b2a 0xbfc1ca4b45891a 0x192c17c863a968f 0x2bfc5a08b429693) (w 0x1a341e185869683 0x2d0e323869914ee 0x2af25a5c3b507d9 0x6842a04b4d8b76))) (q (q (w 0x2d3e00581268343 0x217c57f845903a5 0x10ac2eb4b5190aa 0x1fa25aac85716a7) (w 0x213a3f4c08313c6 0x1ec42fc8b31116a 0x2d4422c84b3091e 0x2d5442685bd15fe)) (q (w 0x215c42f88550cae 0x2194428851f10c6 0x1a6435086670cd6 0x9d2427c85b0d2e) (w 0x24ac28d48b5852a 0x244251492b885a 0x25c04886a293c7 0x2d562268b3496a3)))) (q (q (q (w 0x133c4d68b510946 0x2a3421584c51576 0x2d46252853d10b6 0x1ce6140873908a9) (w 0x128c25280830d59 0x48c23288090936 0x135c28d86a30206 0x2134546842b1606)) (q (w 0x1082356c8570cae 0x2a8c2504ab19562 0x2a8e21581d31256 0x10ac55d84cf16a2) (w 0x213c42b8859151a 0x213c431885b0d5a 0x1ab609f87e8899f 0x15423f4c75f0c39))) (q (q (w 0x3b428d484f95d6 0x2a8e546842b1546 0x2c0e20b84231575 0x1ab25a8c063093d) (w 0x118c47e855109ae 0x15440788aa88d5b 0x28c2554c46311fa 0x1a8c11684cb023a)) (q (w 0x115c23280310842 0x2a8c0e984a10892 0x91c215885f10aa 0xb3416886b696af) (w 0x2d6e09f81a896b3 0x18365a6860d156d 0x216255bc30b0e1d 0x1d242678b390c1a))))))) (q (q (q (q (q (q (w 0x183451e4b398eae 0x113424f44d189a2 0x216c59c85a68c1b 0x2ce6018822c947b) (w 0x211651388450a7d 0x186430e823b080d 0x115c42c44078636 0x2a8c2268aff108a)) (q (w 0x215420384a503a6 0x188c412885d10be 0x268c3ab87710e92 0x19f431f86830eba) (w 0x101e300875912fe 0x2096432885710c2 0x191639a878d0c89 0x216c51e88250b4d))) (q (q (w 0x27c23c6ca65099e 0x292c5514825890e 0x101c2688860908b 0x215c43287570e92) (w 0x101e42b851f108a 0xc6e18d84e70c89 0x1346341867d094e 0x139e26c811d0a2d)) (q (w 0x19f2422c4cd1481 0x216a18dc6830636 0x29943c684cf080e 0x133e22c849a880f) (w 0x1d8a3c6c4d90a2d 0x108c403485d9216 0x27c619083049217 0x18ea51ec3030731)))) (q (q (q (w 0x121c4fd4a4b85f6 0x215c2cd840693f7 0x177c3c18b56880f 0x165c2158b530bba) (w 0x114e22985e88f07 0x1d8c25186ef0d59 0x12943a985ab085a 0x1fac2ab8aa908c6)) (q (w 0x157442c85970ad2 0x1ab642b885b080e 0x21842de86010f05 0x216442b88550d5a) (w 0x1ab642d84070aba 0x128c3c1c02f15a9 0x165c2318753085a 0xd458684208ea7))) (q (q (w 0x2a8c28d85dd088e 0x16f42158b53154e 0x2154356851f0ea6 0x15a43f5855710be) (w 0x21942ae88590b2e 0x1ab642b885b080e 0x13542a6845715fd 0x155c42f8855154a)) (q (w 0x216435688570b2e 0x216c20388650aba 0x1ab61158a74880f 0x176a0b0c4db02c1) (w 0x13723a9c22b085e 0x3b454647eb89e2 0x2156215859b0a36 0x216607880e91461))))) (q (q (q (q (w 0x216e2f2837b0ced 0x108242fc4251601 0xdac3384861891e 0x29ac34b48658bca) (w 0x187a203c4070d32 0x12bc4a28a6b8ebe 0x2a8e4a68394951b 0x19ca203c785080d)) (q (w 0x194c3474aa58ca6 0x2aa601a8126954f 0x1952580c3770ced 0x2d5e3388b0d89f2) (w 0x2d7625787e91289 0x1502535ca6b0b55 0x177c30f4b5f8292 0xd407681ec96c3))) (q (q (w 0x2d9611482bc96c7 0x146a5b3c1210369 0x1c0c12f4b69885a 0x21f41e187ec84bf) (w 0xaea381c55d0abe 0xb04164884d0da6 0xe6c38186d08da7 0x15745984703872e)) (q (w 0x21f42ae86d09663 0x1c0c43386991452 0x1a423286d310e2 0x2844f5882b00d6) (w 0x21bc369c82b0d2a 0xc5406d81ce8e07 0x8e4143812f09d2 0xf7c0c481870a82)))) (q (q (q (w 0x2424372874907ba 0x36e1d087630eae 0x21ba097cb190a81 0x36c2d484a5146a) (w 0x219c438855f0e06 0x56c0b6816f0fda 0x1a5443a8829027e 0x1d2409741cf9056)) (q (w 0x13a437d412f8a3e 0x61c11c828708fa 0x1b7c1ee83df0312 0x21ac0a4812f0e42) (w 0x4be21988751052 0xa1e1d785690da1 0x1ce4000864109dd 0x187c300843d0e7e))) (q (q (w 0x2fc060847716ba 0x113402c81d3094a 0x1b3c3a489a30a7e 0x1d8c3ab875d0eb6) (w 0x21c42ae8a390b4e 0x131426c84d710f6 0x21d4414886b1462 0xb2c08d808301aa)) (q (w 0xa9400680b90162 0xb2436840018026 0x1fb443483af0ad2 0x43d981b9038a) (w 0x16634c887c8003 0x215405840018002 0x147c009800d054a 0x26c43740018002)))))) (q (q (q (q (q (w 0x1a7c43940018002 0x21ba000c00101ab 0x6000882b0142 0x176a18ac6a110d1) (w 0x29c43744778892 0x9bc1cc40018002 0x600086b089df 0x2c3a358c3a107bd)) (q (w 0x17f236fc55d12d2 0x12cc23746fb8b76 0x1a6c43e47038946 0x1a6e2af856110e6) (w 0xaea39fc3a70d05 0x1d6e426838504aa 0xb0409f86bf0592 0x6e43f688670742))) (q (q (w 0x1ecc00081c510d2 0x16a42b4805892d3 0x185c2b486829453 0x71c439869910fa) (w 0x6e43f688670742 0x1e9c3d981c510d2 0x24ba514ca2912d2 0x262c216851b09e2)) (q (w 0x21b45b5c6951633 0x6b4437800110ee 0x25a43b18a2896db 0x21cc5b681cf02d2) (w 0x1fb40e28869038e 0x145a4b4c7b30372 0x219c34d8ad10a3e 0x5ac0b480f110e2)))) (q (q (q (w 0x71443481c710e6 0x1a540d681b90fda 0x21ba4b4c9690f66 0x73c43b886d16d6) (w 0x21cc0e2886912d2 0x1ecc00081ad038e 0xb2c35f875a838b 0x169c56887630582)) (q (w 0x36c2d441c78742 0x1a6c1d081c7025e 0x1fb40f1887110ce 0x20a40ac816b02d2) (w 0x2e409f800110ea 0x36e1eb85a1038a 0xc5406d8b6d039d 0x291c58740d581aa))) (q (q (w 0x213416589e881b7 0xe5c139826d10f2 0x1a5406a8b66825f 0x46c0da41c58002) (w 0x1a540008042838f 0x6d408d86d2839f 0x21a4000869501aa 0x1a7c43981c50d42)) (q (w 0xb4c2b4896a862b 0x6fc0db87b30fda 0xd6c55586828d37 0x25fc1ee83df0472) (w 0x16a43b187591212 0x1f3c43a882910d6 0x21a434f88730d36 0x263443846d38d42))))) (q (q (q (q (w 0x35434a85570aba 0x1b4a3adc69f10e6 0x1a6c3e785230a42 0x1a84434869f10e6) (w 0x6e409787b28d37 0xebc1d187ed10ce 0x1d744d1869b0736 0x46c415875b0b52)) (q (w 0x1a5406a81b5062a 0x71435088690002 0x73c252869f10e6 0x1aec4f4400180b2) (w 0x6000886e80b3 0x3560a5814f0d69 0xea41ee83170d01 0xb0c16286ae825f))) (q (q (w 0xe8c4e58b0e838b 0x5340a886b2839f 0x15fc2bd8420862b 0x1a6e2af8ad0862f) (w 0xb0e16182c503fd 0xb161cb83210731 0x21dc00c80151055 0x25415e46d3801e)) (q (w 0x1d6e1378396812b 0x2b023e7c2c70dbd 0x28c25149698b76 0x28a6190868e931b) (w 0xafa2b6c4f70ad9 0x15324e3c2bd138e 0x1282523c55101e2 0x12142374aab8156)))) (q (q (q (w 0x17dc244846a88df 0x21dc3694ad18bfa 0x2d9e18183948da7 0x2a7649a85bb1539) (w 0x21b4415894d1675 0xbe4325863896d7 0x2dbe10e82b696db 0x2dc61cb80ef0725)) (q (w 0x10825b9c1470351 0x1c6c4f24b75884a 0x128238dc3a7135e 0x153a4d7c42d012e) (w 0x8541564b778ade 0x14545b1851a96f3 0x2df638682ac96f7 0x24ee4f4825b1275))) (q (q (w 0x2dfe21084f70a9d 0x2e0608d816b0369 0xf524e5c9cb07bd 0x2e1614b8b838642) (w 0x7c25c3c7eb0a35 0x13cc5a24b8981d6 0xc125a2c5550aa2 0x2e2e31e8637064a)) (q (w 0x146a237c46f0941 0x281457ec4a115fa 0x18f25c6c42d1316 0xc9431e4b8f89aa) (w 0x26fa5c8c4d50c6e 0xc1431e49bf84fe 0x2b5a5c8c4d51722 0x28645bf4ad784da))))))))) (q (q (q (q (q (q (q (q (w 0xb4c02c8b0e96ff 0x2e4e113835280b3 0x2e560f781ed057d 0x2e5e1fb83f91409) (w 0x2e3605581211719 0xaec035842b1409 0x91c1164b998156 0x146a5cdc5d70bba)) (q (w 0x2e76216898b09e2 0xe025cfc4910c29 0x22d42fa47178e2e 0x10ac2ee48b58bfa) (w 0x127c21f8b449743 0x109c210443f8946 0x2e962158b9a9747 0x1a345d3c4910b0d))) (q (q (w 0x15a438d4ba98d1e 0x2eb616587b49757 0x177c31f88b30c35 0x130a459c6770ce6) (w 0x17245a94baf891a 0xb2432d4bb18b8e 0x27ac57e8a309767 0x1c141544afd8856)) (q (w 0x2ed621585da8e0b 0x2ede22484430a35 0x1ce35586c900e5 0x1852344c689164d) (w 0x1c5c15746ab853e 0xc401985dc8d93 0x145c2138b7e964f 0x146a5bfc9970a3a)))) (q (q (q (w 0x25444854bb9884e 0x1294306490b882a 0xd3408f8b888c1b 0x12444e4495186a6) (w 0x2eee2fc85510aaa 0x11da5dec0ed0c75 0x191c5044477884a 0x17ec1c48304977f)) (q (w 0x1a2c34684870642 0xe242fd4bc18c12 0x151e345868d0a8e 0x3cc5e083fb15fd) (w 0x1a6432386390c6e 0x2d0c297837c8bf7 0xc1434685470772 0x84410585cb1342))) (q (q (w 0x3cc5e08ac10bf6 0x1a6432386390c6e 0x182c1e0868c8a5f 0x255c18f85c90f26) (w 0x1a643398a110cde 0x18dc1fd80f30a5e 0x17f2297c6470c72 0x1eea2a3c5f70912)) (q (w 0x1fea2fdc815010e 0x5143fb4b43875e 0x1a5a5e0c885102a 0xf8a5e1c6370a02) (w 0x21142104bc58212 0x166c034846a978f 0xa7c26a8697072e 0x9a42a385fd0bee))))) (q (q (q (q (w 0x19cc18f879312ae 0x2f0c33785c91422 0x18e431b83fb01e6 0x2f2616488969787) (w 0x1aac1cb4bcb8c36 0x19d2355c5470bee 0x228a5e6c445088e 0x1d5216ec7c505ba)) (q (w 0x2f3e4738015001e 0x2f4616c82d5001d 0x2f4e16c82d50f25 0x3c0f781ed056d) (w 0x2a7a5eac213002a 0x2a7e15d82b700c2 0x2a7a5ebc16d072d 0x645ea4bd996e2))) (q (q (w 0x2f665ec839697ab 0x543a14bdb84c2 0x207400c881d001e 0x5400c883097bb) (w 0x20c25efc89f001e 0xe525f0c16902da 0x17725f1c3990522 0x16ec2ec4be58b76)) (q (w 0x2fa6193839297cf 0x2fae1248243056d 0x155450c80ab08d9 0xafc13289c697db) (w 0x99430585f697df 0x9844bc839697e3 0x2fa618f8be897e7 0xad612482430569)))) (q (q (q (w 0x2fd62ae855f1009 0x78a521ca430c3d 0x13044994bf78a5a 0x276e4ed81b49267) (w 0x11b62aa8a1908d9 0x167409080a50369 0x135c5f68b8097f3 0x5c44ef8bf903de)) (q (w 0x2fb6137826d0b3a 0xd525fdc1230d71 0x19b45a94bfd844a 0x24c35c4bff90aa) (w 0x3006091859d011a 0x236a058c0b10369 0x300e5fa87f90ad2 0x184a602c6470d19))) (q (q (w 0x90c15e4c078922 0x283631f8a0c9813 0x18ea4d3cc03134d 0x207a605cb6701e2) (w 0x301c3474c0d8c02 0x2c9c5b24c078d1a 0x303e10d809496cb 0x304624784470975)) (q (w 0x304e01780350579 0x1a4432983cf17b9 0x15742af88230fca 0x304c5c44c158d2a) (w 0x11a40b28550982f 0x10ec01180449833 0x12fc20a84c08047 0xa5414d82b6808b)))))) (q (q (q (q (q (w 0x24404b8742897f 0xaf403182788983 0x90c1038beb1837 0xee41f64c1d8492) (w 0x308632b880a983f 0xddc3384c239042 0x309e0b3854e984b 0xe12614c3cd0d1d)) (q (w 0x244c38a82ab00a6 0x96c2f54c2b84b6 0x30be2ae8816985b 0x2dfa618c5e50bb1) (w 0xb040694c338b2a 0x30d615782a90bf6 0xd4a61bc42b1029 0x1a43554c398cd2))) (q (q (w 0x2f7261ec5fd1877 0x9c41358b9b14de 0x16ec2ee82470016 0x1d0a61fcc371222) (w 0x18e413a80f30452 0x31063258b6d0c6e 0x1774123829517ba 0x30fc61b89110b76)) (q (w 0x17741068c409887 0x310661f8c370b76 0x3cc3bec77d0e85 0x30d44b88750988b) (w 0x3054593802b0a7e 0x13645bd88190e86 0x121422e881714c6 0x198421089fb08b2)))) (q (q (q (w 0x311431c87a30bc6 0x85440e8813098a 0x24d42268c3f04aa 0x99440482931886) (w 0x91c6208bdd04d2 0x30dc48885bb0bba 0x341808b9a9013 0x18f23bec5dd0efa)) (q (w 0x994134877d1012 0x91c61f8c4117ba 0x30dc48885bb0bba 0x24442f18bc68efb) (w 0x16ec3be8547186e 0x10823bec813103a 0x1a40be48098bc6 0x2f1e231849e903b))) (q (q (w 0x1a4e2c083cf0d25 0xc2260ac3670ced 0x30d6192863301e6 0x1ae261bc3250699) (w 0x145c1a7809f01e6 0x48c2ce894f17f2 0x30fe03182b697f3 0xd4c1a680eb0611)) (q (w 0x2ba62578ae89883 0xaf2621c0a30085 0x1df44104c3f987e 0x92c12382bc988b) (w 0x5b40b486b8988f 0x19da624c123129e 0x25f2625c5150886 0x8745ea4c4d813e))))) (q (q (q (q (w 0x9b45c44c4f8b8e 0x269a628c395072e 0x85a629c5570a9e 0x1dac37e86f7000e) (w 0x170411b85e10ed2 0x155c4ee861c800f 0x315e24785f898ab 0x3dc175863f0661)) (q (w 0x25fc0c383830d02 0x3de1d386e103fa 0x15b262cc3a112d5 0xff42de452b8a56) (w 0x16f61fd8b628adb 0x23ba344c4fd0d11 0x16744a748ef8b2a 0x2d8e2cd89ea929f))) (q (q (w 0x307a60ac6a11829 0xfe44124c1f8d3a 0x8e11a8022904b 0x130211ac3fb13f5) (w 0x1a6460244c18136 0x2e062ce8b8093f7 0x1e4a602c59b135d 0x166c5ce47938032)) (q (w 0x2ff60928bfc973b 0x24aa52cc59b14b1 0x166c581492b8b36 0x2e362cd8b8c9607) (w 0x288a625c5311895 0xfcc2644a2392ca 0x2bde0068af68993 0x1ce2322c5c50c89)))) (q (q (q (w 0x166c485473987e2 0x2bf62cd8afc9217 0x1a4a5a2c9df1689 0x149c5904693841e) (w 0x2c660088b189643 0x2fda21fc597087d 0x1a645584bf78276 0x2cc00580b49563)) (q (w 0x17dc035846a8167 0x165c50740b58bea 0x1e4e1098792941f 0x2c0a547c6a1151d) (w 0xc0c6054b038a62 0x310e2cd8c429817 0x312256bc01315ad 0x166c58c4c498b3a))) (q (q (w 0x184e14a86129633 0x2bd255ac02f1569 0x340bb4c5b844a 0xa2c4904c5d8016) (w 0x5c00d88309243 0x2d62e580b498bf 0x318e2e38c61883a 0xd4a632c2910af9)) (q (w 0xc041aa4c67805e 0x98c1014c698232 0x317c17b830117be 0x31ae0338a9e98bf) (w 0x1d0a3b7c76f0bc1 0xd32636c0a90146 0x151c30a4c6f844e 0x645ca4c718bee))))))) (q (q (q (q (q (q (w 0x84c5e8801518e7 0x265a5e8c2d505b2 0x5e263ac1230b3a 0x112c0244c7781d2) (w 0x31ee03080ae98f3 0x267c3cbc7970729 0xd3a63ec3b3041a 0x4fc51c4c7f822e)) (q (w 0x320e14a83929903 0x7ca49cc9390181 0x171c00780150032 0x321e1798792990b) (w 0x2d2a644c01903d9 0x13d432a4c8b85aa 0x1bd637a871c991b 0xddc38ec2d907d9))) (q (q (w 0xe5c0348178991f 0x10445714c9196e2 0x1552571c3fd07f2 0x135452a4c938b2e) (w 0x50c0a086b4992b 0x50e08386b48283 0x1a9e4f286a713d1 0xe641cb83bf190d)) (q (w 0xb7c1708c86992f 0x326e17f83929933 0xd3a64ec15f0721 0x327e17f8ae7006a) (w 0xd410f8c87069d 0x323e3508c8e843f 0x1d0a5accb590e6d 0xe6c1c94ca180c2)))) (q (q (q (w 0x329621885da9947 0x1952633c03118cd 0x25e2653c2ff05e6 0xafa654c39900c2) (w 0x32a41c94cab844a 0x32b614b8c3e9953 0xbf41c880e9069d 0x32860178ca0995f)) (q (w 0x32c6638829b0bed 0xd3a659c2cb0f5d 0x8846434cb5823a 0x27a265bc34f06a6) (w 0x28343404cb98efe 0x2d5c60a4a0d8a82 0x32ee092835296af 0x207a65ec59b0d2d))) (q (q (w 0x19da65fc8210efa 0xddc35085e514c2 0x19c4586867694c3 0x2e4a660c5e5161b) (w 0x2fac6424cc38246 0xdac6424cc597d2 0xef41ca4cc786c2 0x19c03589e69993)) (q (w 0x33363cd863a9997 0x7ba667c26116e1 0x230a668c019001e 0x1af2669c5950b36) (w 0x232400c8015001e 0x335e17a834c99ab 0x251c66cc1450ff1 0x191c3384cdb8352))))) (q (q (q (q (w 0x33660a98cd899bb 0x21c266fc3b90d19 0x195c4394ce18cae 0x5240a987e499c7) (w 0x21bc32b88cc99cb 0x33a60a387ee99cf 0x33ae155893f128d 0x2f3a240c4810555)) (q (w 0x13545bf4bcf8032 0x11244774b7f8b2a 0x173c47744438886 0x110c21088250e22) (w 0x153c50c89df13ce 0x2822221c4d50b2a 0xb241ef44498cbe 0x33be1ac83dc99db))) (q (q (w 0x33c61808bbd069d 0x18525decb891779 0x8dc2f046158926 0x33d61b3834c99e7) (w 0x2c0635085e51601 0xf8a67bc59b1189 0x2bea67cc2c7010e 0x33ee34085a70c7e)) (q (w 0x33f62e685c90cdd 0xada67fc6011859 0x3352680c393068a 0x18ea681c37306f6) (w 0x1a7466f4d0585fe 0x3cc075851699bf 0x1a545054d078d2a 0x2f1e2cb8bc69a13)))) (q (q (q (w 0x127a10dc21b0579 0x158c39a4d0b8122 0x210e1d488429a1b 0x1cda572c4a715c9) (w 0x3432687c5670ac6 0x1c5c1544d0d8ace 0x34463118c408e2f 0x85a53ac22914e9)) (q (w 0x344e15482ab004e 0x12ac30c84390b55 0x345e35a87329a2b 0x15742b3856313c1) (w 0x32a61368ca893c3 0x7e44f28d1513c1 0x1c94393897f1346 0x278630083df0e46))) (q (q (w 0xe5268cc44d14fd 0x1bf46894d1b82be 0x19fa68ec6af0dfb 0x11fc30349b5936a) (w 0x275413882ba8c0f 0x25f6047897c9a3f 0x295a690c55d0b51 0xbac4af4a57894a)) (q (w 0x53e0a786a492bf 0x30c229cc5390ce5 0xb0415d4c31843a 0x349621984c89a47) (w 0x28364bf803f1419 0x19125b7cc1b16dd 0x1a0423d843309da 0x169c34185a9030e)))))) (q (q (q (q (q (w 0xdc4339447b8ad2 0x12bc6904d278c96 0x34a6219872c9a43 0x13427680d7004a) (w 0x169c2d4868108fa 0x6240c381a9034e 0x1b8c37681f90f3e 0x15a41c187190e2a)) (q (w 0x2b62026c3a7028a 0x2d62276c1530aba 0x1c846774b59894e 0x2d7a677c78b11f2) (w 0x5141c14d2b8abe 0x163e2c7854e9a5b 0xe0a697c6470d1d 0x127a698c3dd066a))) (q (q (w 0xe025d7c8f7175e 0x244c38a82a9067a 0xcd419c87169a67 0xe8c699872107b6) (w 0xcde19b81aa87b7 0x1a020a5c14b029d 0x16ec297414f8aba 0x22c04486b28a5f)) (q (w 0x1c5e49f82aa8d67 0x34ce2ae81531419 0x17f44ea8067087d 0x54c4b68d329a6b) (w 0x1c84391871512db 0x103620686f89a67 0x1be637b87470a49 0x1d1e147829b0bf1)))) (q (q (q (w 0x180461589e10bd9 0xf7c390877104b6 0x1cca2f6c3a30592 0x38455b40d581aa) (w 0x305a399c3850702 0x27865c9834d187e 0x2a841c14ab7844e 0x1c8447c87151202)) (q (w 0x301a550c15307be 0x14ec33b4c178ca6 0x52a29dc36d0bc6 0x15845064c2b8052) (w 0x2cee1808b3a941b 0xd4a69bc2191881 0x34e60d582150206 0x120c028828d00e5))) (q (q (w 0xe143418105020e 0x1afc4bf8a2d0312 0x1d8c3ac86ef0dca 0x2852028c145074e) (w 0x8944f040738aba 0x9b456d428d8022 0x1b960b18c968907 0x3c00a81ed06a9)) (q (w 0x285664382130032 0xe541cc829107a9 0x6ac49f82ae95b7 0x34f605482bc9a77) (w 0x34fe163808712cd 0x33ea6a0c8fb0351 0x1d5c374897f0d2a 0xaf42034cfb91f2))))) (q (q (q (q (w 0x17ec2cb87bc9a87 0x147c5384d45810e 0xec637a83b094e3 0x1bd61cb805f0339) (w 0x151a6a3c0870b49 0xebc3fb4d498b76 0x35365f984069a97 0x15a43f285990ff1)) (q (w 0x2a415f4d4f97ea 0x351e1638d469aa3 0x1eea6a9c51f1601 0xa3c5034d55895e) (w 0xd4a6abc6951696 0x51c50b4d59848e 0x356e2f285da942f 0x6646aec18d0729))) (q (q (w 0x358627e8ca69abf 0xaea6b1c5e50ce1 0xaf26b2c26105ae 0x33426b3c219149e) (w 0x19ca668c213002a 0x35a634a865306e6 0x27ea6b5c69519f9 0x5e26b6cd2f174e)) (q (w 0xab26b7c019002a 0x25c46b8c9b10672 0xb1c69087631212 0x1aec30d4d73810e) (w 0x320e1e08c828d77 0xe4a50bc55f142d 0x239c5e747978f2e 0x120624085a8979f)))) (q (q (q (w 0xd326bac8490dd5 0x3c00a8d7783da 0x107c2c380fc9af3 0x177207ec695083a) (w 0x146427a86550c5e 0x112c023802b005a 0xc64103820d027a 0xb634a85350ce6)) (q (w 0x62c01681150d79 0x6c40ef816302be 0xebc16488b2805b 0x1a5446788970fee) (w 0x101c46788cb0c02 0x69a023c1cb0a6a 0xebc59b8cfb0676 0x205443788970fee))) (q (q (w 0x18c42fe413d919e 0xe4c5b88c91060e 0x107e2e785188317 0x17dc0bc80f1021e) (w 0x62c4d5829f00d2 0x8340e581b104d2 0x14d418c8673008e 0x16542cd802d0d2a)) (q (w 0x225c6b987ba805b 0x334c467881510de 0x1ec438682aa808f 0x1ef20c5c4071aaa) (w 0x62a225c7c70aba 0x177c20382550bf6 0xe5c34a8319118a 0xb42cd81b7077e)))))))) (q (q (q (q (q (q (q (w 0x62e2ce81de805b 0x51c09e402d805a 0x4f666988150fee 0x14d4339863f037e) (w 0x269c46281cb0d2a 0x166c01685950396 0x35543d88480805b 0x30bc4114481880e)) (q (w 0x1c3602384068cab 0x1c8448983410559 0x1efc16389b119f2 0x1c3440c889b10e6) (w 0x101c2cd81b70bf6 0x1c360c5802d06ae 0x188c0c3831d08f5 0x339c370897f03f2))) (q (q (w 0x289459b87230e4e 0x229c3fb8147075e 0x334c4678815112e 0x6fc4628595134e) (w 0xb41ab870d0396 0x33441cc402d8b36 0x6dc023431d8f26 0xab2023c59b080e)) (q (w 0x25c437789b1066e 0x33da0dbc2c71212 0xebc4b54047808e 0x11e023818a866f) (w 0x340c339863f0279 0x16544d385350d2a 0x11c0e581bf118a 0x2d6a016c59b005a)))) (q (q (q (w 0x9543b183970dde 0x31546aa84810b52 0xb1c0db87891aaa 0x205443788970f76) (w 0x101c2ce85fb0d2a 0x166c2ce81df0786 0x107a023ccf7005a 0x35b46978711099a)) (q (w 0x1a54323866f0b2a 0x263c09b8d030782 0x14d40e5869519ce 0x33446b78398826f) (w 0xb409b8046827b 0x1a54590402d8b36 0x11c26e8b1e808f 0x45c18c82ff06a6))) (q (q (w 0x4342ca8c7f0a6a 0xb6016869506da 0x33ec17589411459 0x4362ef8a8c808f) (w 0x5243fb41378a3e 0x166c442418b9186 0x6143908d70836f 0x251c16386eb11f2)) (q (w 0x17ec4378cd30f76 0x2c7a20fc59d0b36 0xc643398353186a 0x107c08b836d18fe) (w 0x107e20386950a6a 0xf8410a835706a5 0xe8c4b6447b855a 0x107c0db448183fa))))) (q (q (q (q (w 0x45c53d441f805a 0xf7c15383848e1b 0x34a2153c7270e32 0x169c27480d708fa) (w 0x61c0c489010b52 0xa9c37186ed03f2 0x62c3fb83a10abe 0x229c41c88c719a6)) (q (w 0x16542cd808b0112 0x11f43168d2481af 0x16a42d384e101c6 0x157c69581890706) (w 0x334c0c587f70742 0x1d5c2ca859b118e 0x1b840fe803f11f2 0x165406b8cdb0dd2))) (q (q (w 0x61e1ab893c81af 0xb444280d7080d 0x231420f81cb0b36 0x166c40a402d8b36) (w 0x225c01680d78b3a 0xfdc2eb402d8b36 0x2d8433b418987fa 0x1e2434a851f0b46)) (q (w 0x11f61338396883f 0x13a6005800d02f1 0x168e00a8c871991 0x335209ec7930279) (w 0x2c944648c9704ce 0x5d40b986bc8dc3 0x11f61df847c8dc7 0x2506005800d02f9)))) (q (q (q (w 0xf3c34a85831659 0x26c63c98d7892d7 0x1b8253dc1f11aed 0x42a370c6bd02c6) (w 0x1c8469846d78dae 0x2c7e37488f903fa 0x7ba1b4c369157d 0x2afe1c98993104e)) (q (w 0x2c86305846b0bf1 0x16542cd896b04d2 0x2cb611581f2964b 0x232a59bc6571889) (w 0x643b04b5b8c02 0x358a617c015001e 0x157446b4c4586f6 0x3cc4ab4c5591d6))) (q (q (w 0x26024abc6370c72 0x192c33849818d2a 0x29e612d8a789993 0x1d52692c28f19a1) (w 0x3c00a80190cae 0x5140d446d38da6 0xf241e28c849a53 0x157c0aa8b729a63)) (q (w 0xb434a898282ab 0xf14603498399ce 0x2dcc4614c07841a 0x22144a488ca99cf) (w 0x1f0c49d87c69ac7 0x251c4114d6d8f6a 0x336c3f74d6f9122 0x1bbc46180d702aa)))))) (q (q (q (q (q (w 0x16544d385a90ec6 0x7540e085fb1aaa 0x260c203802d039a 0x4f429a8b0082ab) (w 0x16541bc86951342 0x1a541bc83ed0766 0x35c61bc86951696 0x1a54171824b0631)) (q (w 0x24dc40a4d7386f2 0x16544d385a90ec6 0x35c46b98d57027e 0x7046aa85fb06f2) (w 0x260c0aa81cd03aa 0x5564628407005a 0x24de10980191361 0x45c07e83530442))) (q (q (w 0x5541b281cd0b2a 0x260e01683c50792 0x7e44d8ca870d21 0xab4171870b0536) (w 0x45c1a982150482 0x7546aa81c10bf6 0x260c1f682c1080e 0xb40aa83650d2a)) (q (w 0x35c60ea802c9307 0x24ee406893b1045 0x2eb4364c25b0d91 0xd3c1a982eb042a) (w 0x22426b9c5fb022e 0xab436489131972 0xd3c1a982eb042a 0x17ec6aa8d73022e)))) (q (q (q (w 0x32e608b81548d93 0x1c2c3768bc10351 0x32e41a98215055a 0xe6c1f682c11276) (w 0x7042fd88cb0d92 0x260c6b88d55039a 0x5541b284070d2a 0x1f0465b46c9805a)) (q (w 0xb2c3dd47c18596 0x16a42ca89a69973 0x1f04156870b03f2 0x2d2c08b8353042a) (w 0x7542fd8d550d2a 0x208a3e0c365039a 0x4fc2d481a91a9e 0x1c2c6ab86ed03f2))) (q (q (w 0x85412082ad05c6 0x1f04160811706a6 0x7040ea8d550bf6 0x101c36481cd1306) (w 0x2314016815506ca 0x1f0659b880a8d93 0x260e346848713ad 0x275e6428c610279)) (q (w 0x32145688c6119a1 0xed42ca89d6966f 0x179418c4c618766 0x12d218cc3750d2a) (w 0x22121bac2550bfe 0x6a437481fd0706 0x73440a8bc10bf6 0xe6c63f82eb03aa))))) (q (q (q (q (w 0x5540e0840706ca 0x1e3c40644b5805a 0x230c6b787f719ce 0x1c1c38581fd0dda) (w 0x1e3e2fd82ad0bf6 0xa6c3a389830d21 0xbac10a878f05c6 0x101c08b8c7f06a6)) (q (w 0x7540e686c90382 0x1a5425a83ed0582 0x1654016815506ca 0x9a4648874683ab) (w 0x12d663f82f313ae 0x1e3e41386e30729 0x31841f68b050969 0x1a540ea81cd0382))) (q (q (w 0xb40aa83650d92 0xb408b8368805b 0x8841a6402d82aa 0xb62cd802c82ab) (w 0x7061e483c5126d 0x7561ca899302f1 0x22ac02683a7008d 0x1fe446d88d3107a)) (q (w 0x2cbc5334047910e 0x3c36e43658d2a 0x31021b4c019002a 0x1a5411085e519ba) (w 0x7041dc83c5096b 0x264c63b834e8383 0xfb40ed8c99072a 0x32643c746c98d2a)))) (q (q (q (w 0x2e9a36ec69507da 0x2a3c347868d0a4e 0xb7c17089370ca6 0x3f434a83ed03b6) (w 0xd9c0e083670b2a 0xa94016859501fa 0x23541b441c18b42 0x1e3e0c6869086d3)) (q (w 0x25c43778d390559 0xa6c6aa89b091ab 0xb8a4c1c3cb0d2a 0x7443b18983054a) (w 0x260e34a83cb07da 0x92c6aa8a5f0b55 0x17ec46a87631306 0xd9c1f681d10582))) (q (q (w 0x7060e083cb0d2a 0x92c1a985130bb5 0x70440a43cb8482 0x1bbc3678b088383) (w 0x166c0e088969307 0x26c61b08aa48383 0x24d20e0c59d0381 0x33524ebc6fb052a)) (q (w 0x16544614a5f8b36 0x1fdc2b488ce9613 0x2e9e14d82e2965f 0x31862fd88d51029) (w 0x31fe2cd87630582 0x169c673c55d119d 0x195446a841e9a73 0x17ec69c8d550b52))))))) (q (q (q (q (q (q (w 0x166c20fc53d0582 0xfb40e88cd318fe 0x11a63fc3670d2a 0x33ec4804047934e) (w 0x22143fb88cf074e 0x40c2cd8bf5102a 0x2a3c49b8325069e 0x2fd42d3851f1ad6)) (q (w 0x233c41c80509a9f 0x3dc5ee40518fee 0xfcc02888230fca 0x1f5c4428ce50a82) (w 0x1d5c3a4875917ea 0xb7c6698d4f0b36 0xfb463f81db0172 0xa94016869506ce))) (q (q (w 0x147c60a40518b42 0x165c4a2844a81ef 0x2f762d585a71aaa 0x2f743b1859b18c1) (w 0xb04170824b01ee 0x1a54028836307da 0x3de36e86c880a3 0x107c0e888c90d91)) (q (w 0xa940168cd30a7a 0x1a541f680510b42 0x3da20fc3670b36 0xa9446481d1005a) (w 0x85465d81f081ef 0xab417e81631026 0xb8c36a8d5711aa 0xb407b85fb03b6)))) (q (q (q (w 0xfb41608971054a 0xd9c2d0859b0d2a 0x146028841f0ec6 0x1441b183cb07d9) (w 0x142454740518d2a 0x3de190832f069e 0x20542ca85a1008d 0x1ad2023c051078e)) (q (w 0x1cdc044808b01be 0x14844a3804d145a 0x229c44287f719f6 0x233c46387d71072) (w 0x16a42198815094e 0x1684152802d0b4e 0x26ac465404d97ea 0xe142a1825b089a))) (q (q (w 0x1afc3a4888519ca 0x2fd402687630eae 0x3dc49b83c7008e 0x1441cd86951342) (w 0x268449b40478b36 0x1a5402383b3076a 0x3562023c36700a2 0x1a5454786710a12)) (q (w 0x53c6b7404d86c6 0x1d8c3ac86ef12fe 0x3dc6a98d3881ef 0x17ec584804d0c7e) (w 0xedc023839b03a2 0x298207bc59b00a2 0x11c58480f717ea 0x25fc34088ce85c7))))) (q (q (q (q (w 0x18fc17187590797 0xe6c5848bf5009a 0x166c028804701ee 0x1365ad88ce808f) (w 0x1a0a023c59d008d 0x225a028c8cf16b6 0x11e0e080470b36 0x293207bc7930349)) (q (w 0x6720e0c3d7008e 0xa661e383ed0532 0x38c29085230991 0x1d5c53c85410b4e) (w 0x23e423a81fd007e 0x240450e84ed0dd2 0x236a171c1530aba 0x1ed220fc89102a6))) (q (q (w 0x69c04387bd02a6 0x4940f944338356 0x12940e946c9823a 0x235606884948dbb) (w 0x31f24f1c46713c5 0x13d455d4a6185e6 0x146a584c42b152a 0x9cc2fe4bdd8856)) (q (w 0x84c0078c8897eb 0x54c4614c15802a 0x31f60d38c61910a 0x24be5b183f9125d) (w 0x33941c14c7f8856 0x1fbc0a388869913 0x33ee0d48cdb1977 0x2a3269cc4af13d1)))) (q (q (q (w 0x24043fc4a8d8596 0x7bc2fe4d4f945a 0x254e4a982aa9aa7 0x1eb2617c7ff185d) (w 0x8ac4a84d59895e 0x28457e495194f6 0x5bc48f8b7e9ad7 0x94463c4d6f89aa)) (q (w 0x1856150861484a3 0x3252636c0ab18d9 0xa943d84c798b2a 0x337634c8cdc992b) (w 0x110a0d9c1b31941 0x1a6469744438b92 0x263e34c898e9943 0x274a23ec16308f9))) (q (q (w 0x167c55549d38b2e 0x14e634f85389557 0xd92697c19f1a89 0x3ac48243658bca) (w 0x2ef60068bbc920b 0x31fa592c47d1649 0x10644fe4c7f8b36 0x1dbe2e0876e8833)) (q (w 0x333212ec1e704b9 0x170c30349fd8606 0x12d61b584b48c0f 0x213a584c59b1611) (w 0xd9c5ab484f93be 0x6ce07481b296af 0x10625dec01b1779 0x82425a4419888a)))))) (q (q (q (q (q (w 0x2d5e3508b56896b 0x2e1e55a8033170d 0x237a666c29519a1 0xfec31b4d458c02) (w 0x96c16587c29ae3 0x35ce0438b728f87 0x31c238dc1490e35 0xbf40f84d77853e)) (q (w 0x9bc5718bd89af3 0x89c0e18ab69af7 0x35fe2ae85a69afb 0x2d7a6c0c4af0895) (w 0x1c543a4838314ba 0x34de1048d3696bf 0x34b26c1c2d507d9 0x158438d4d2d874e))) (q (q (w 0x203440f87e5102e 0x2b1656284208e37 0x221c3f78d730f69 0x1bfc00182169ae7) (w 0xe0f486f10e1e 0xc2df85c31859 0xabc142830d0462 0x96c4a48a79070a)) (q (w 0x1bac0fe8773030a 0x128a001c1530dd2 0xfdc00b83f9015a 0x306c15b41e98022) (w 0xa166b9880c8463 0xe4a186c2fd1969 0x33422dfc34d0562 0x321c2df46f184c2)))) (q (q (q (w 0xbf41798bd28b7f 0x1bfe113834d156e 0x31c25e9c3011969 0x4743734c1b83de) (w 0x65e0cb80d28dcf 0xe42616cbc90551 0x118c52343918736 0x15743d0814e98e3)) (q (w 0xd540798af49ae7 0xe5c1e085a29b0b 0x2e5e5cb8b949b0f 0x12726c4c09903c5) (w 0x99c2d14d8b896e 0x15e421045a39b0e 0xbf40f745798846 0x1f926c3c397072a))) (q (q (w 0xf7a6c6c16d02c6 0x6fc3eb47058e0a 0x364623188b49b1f 0x1ce26c9c16b17f5) (w 0x138e2a1854109c6 0x67239cc2fd0731 0x27c4a74d958646 0x2d460358b509b2f)) (q (w 0x347e1388cb11a3d 0x29426ccc1cb0f75 0xc945144a5181e6 0x354e4b28d529453) (w 0x364a6cdc2c1153d 0x3c431e4d9382de 0x1c442c24d9d81de 0xf7449383829b3f))))) (q (q (q (q (w 0x283a38cc7270e32 0x271a493c463168a 0x1bc26d0c2250152 0x1bc615e82bf0492) (w 0x345ce84dd1315 0x2e1e0068b86973b 0x18d42ed866d06a1 0x2ac5cb43519742)) (q (w 0x2f444b98014972f 0x117e22f854c92e7 0x368e1fb83f90935 0x36961fd83f70a29) (w 0x154220cc4190979 0x7ea25ec465146a 0x2e820fdc93d0592 0x10ac42a8b7b03e6))) (q (q (w 0x117e22f8a229b4f 0x312417f816d0511 0x1fdc69688849893 0x11a42a64da9902a) (w 0x96c2f7454d9446 0x954651867e9447 0x74c2338da69947 0x14b46d24dab9256)) (q (w 0x36be08d878c9b5b 0x306e0f982031835 0x2e8a565c16f1595 0x18e25d1c8ef1b4a) (w 0x280e3398a111406 0x1ca26d8c2d30f69 0x6c5c54db386b2 0xe0a6dac3fd07f6)))) (q (q (q (w 0x3ec2034db7827e 0x36ee4f288d69b73 0x25fc01f88cf0a82 0x36fe0a985409b7b) (w 0x230a3a5c9010e96 0x1eea6e0c8c509da 0xf7469083591b1e 0x1e9c3d2890903f2)) (q (w 0x225c43783a300a2 0x1c3a6c7c8c51186 0xb34185833b01be 0xf7448083830472) (w 0x242437786bf161e 0x54c1d180510f4e 0x205446388c3112e 0x6ee0dd85888473))) (q (q (w 0x225c1d187a100a1 0x36ea387c8cf0617 0x196a3d0c8990746 0x8e4467465b85a6) (w 0xb04578886e8473 0x268c6e0861d0212 0x7343ae8d550fae 0x155c2d3819903a2)) (q (w 0x2d6c2d085890a3e 0x2d22d0c815119e 0x167434b40b58b8e 0x16ec2488d9e9b77) (w 0x256c5854d9f9516 0xe8c028495b8706 0x16444ff4dc1912e 0x2b1648f8ac493ff)))))))))) (q (q (q (q (q (w 0x19ba6e1c4d90609 0x15ec2bf8cfd1012 0x148c3eb4dc58d3e 0x138422787410992) (w 0x15042a180e3098a 0x38e46386230706 0x2c2c1ab8bf91b1d 0x37043d38909112e)) (q (w 0x13262f68406889f 0x1d24071813f089e 0x1c3c3d3879f0d7e 0x229c46588971b82) (w 0x225a071c8c5118e 0x367c11c80e30746 0x38e31185570f0a 0x38a11cc0eb0f21))) (q (q (w 0x1674576444f8392 0x38c22781ba89c3 0x6f60de80e28377 0x1ba4227c1fd12d9) (w 0x19bc2e786368e1f 0x21bc08482e28e83 0x231c40a88cb0fae 0x188c3398379118a)) (q (w 0x251c40a42e38d42 0x35542d487630dde 0x74415e8083118a 0x101c64285d105aa) (w 0x19bc171837112ae 0x1a841bf8a8f0ce6 0x7e469042e39602 0x19f40e887a50f76)))) (q (q (q (w 0xb8c31f88c516b6 0x155c0de85891b3e 0x370a071c1bb01c6 0x19cc31b863906e2) (w 0x34820ddc6a1151e 0x2d6c3dd8d5505ce 0x1d0428a41bd918a 0x233c07188c285c7)) (q (w 0x29fa173c5af01c7 0x120451f45af946e 0x367c18588c48f23 0xb9c071851f0aae) (w 0x225c3c8881485cf 0x1cca185c8c51186 0xb9a399c381066a 0x168446242e7949a))) (q (q (w 0x16742ab851f0616 0x367c07182e70b5a 0x233c07182e70b5a 0xb9e1d0871881c7) (w 0xc2e4618d2b0fed 0x172448f850d0bad 0x19342c345a18b8e 0x16b654585bb0922)) (q (w 0x101a214c1250851 0x2994071479184e2 0x25b61b681dc8f4b 0xf6251bc5e30b01) (w 0xb251fc50f0472 0xdf414b8959056e 0x13cc5d4832707a2 0x255c2e885cf0a32))))) (q (q (q (q (w 0x1d0428c49578b22 0x19bc4b689568e83 0x28fc34c86471422 0x16742c8837f131e) (w 0x191c3378cfd146e 0x255e3d280e30d32 0x146251bc69d180d 0x10842798515147e)) (q (w 0x27ec24885e30b9e 0x19bc50881bb1a62 0x1a74323898f19fa 0x6ee071837f12ae) (w 0x101a34ec1171725 0x14b4462495781f2 0x322452e8540947f 0x1d243b186bf19ca))) (q (q (w 0x1e942ce85a70eae 0x2ea41cd8a3f0a3e 0x14b434c864709ee 0x1e962ab80e30376) (w 0x101a51fc14916bd 0x21c41648a5d956e 0x24241ee835706b2 0x1b442d382c10ec6)) (q (w 0xe6c28f85571132 0x1a6432384f71752 0x234429a87d901c6 0x2a2e0dd852d0f4a) (w 0xda41bb85e519b9 0x1e945458a370792 0x14b434c84f71752 0xda607186470376)))) (q (q (q (w 0x38c1b488c90b01 0x16b21b4c1bb0a62 0xda40dd80e30a5a 0x160c05a85808b5b) (w 0x6ec29883690b5a 0x16446d640b581c6 0x38e20884130b0a 0x162205ac8a90169)) (q (w 0x352c46741bb9322 0x16242d881ba86d3 0x104e0a3878a8377 0x1fbc4068ab30509) (w 0x2052142c8871122 0x33b22d6c7f716e6 0x2d6c33e45b18302 0xbe413087928f4b))) (q (w 0x2a2e6098ad4946f 0x2b52551c4831545 0x28dc1ca4aed822a 0x8a404a4a37872e) (w 0x2d7e4a68798812b 0x2dce115812512dd 0x2d1c033815f03dd 0xbf99936))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,141299459285046),(1,5821333838919109726230351664373774),(2,2398346971951317434382),(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,1053922586415644778),(16,17181712591),(17,1188999232510689289),(22,123160269013145),(30,100617126535310),(31,3416411),(32,133606435078322),(33,122059751022734),(34,123159329751184),(35,1004403328727646255),(38,138554170261613),(40,14020660531782042222652),(44,4612167947572344217617),(56,1153060609137115352),(57,1292601819042373720),(74,96768768483463),(88,4503205015900996322278172613755014),(89,927837191354318991),(90,1094496220117319739),(93,549708249223172657682385600646),(94,990912328639307915),(106,282270278410049357829766340614),(107,1826846),(109,37782916774043986845720624),(113,138553297944771),(123,76473524235190090077667496),(124,127556637876399),(125,100617059385486),(126,9335083948771970334876),(134,1049392045397245969),(151,14020966716625669070901),(155,1049458016698892305),(158,564566551271195428713596698780),(160,123615100178952994481725446),(161,1012654900665982928595003260938),(165,117570471193471488694116358),(167,14020088509750865256508),(170,101167352135849),(171,1134992872366907451),(176,8966117539901095518355),(192,3121473),(193,8929061886975671803965),(194,3481903),(195,175934276116527),(196,1900739),(197,981897978933895195),(203,62871116281940435107168392),(208,104575478007447634317598735),(210,139104530219186),(217,85222285762590),(219,14966800442),(221,138553297944732),(222,5192876282181029006178921894084699),(224,106115153797167),(225,1597606),(226,117269494144196338226946082),(227,999886538786627726),(231,4611978784841981575194),(233,13960339658),(234,65893393987040002270527634),(244,8191286721063968555152),(245,23757471843),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(252,3514721),(253,292764765259087886),(254,3416379),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(265,107214464712872),(267,1324087979945549830),(269,792729753027199111),(271,68915671629080378624761991),(278,819750800968704134),(280,8633913992795529773222),(282,1026942225236975816),(284,102266997989527),(296,128103306305670),(302,247605539200129040543652315146),(303,14352044302795322777610),(314,837765199746654346),(315,1053937981860438159),(316,1053944578930204810),(317,1053944579064422538),(320,14315123807345938333762),(322,5111707018198229858482824394784815),(323,4612122915974116933661),(324,842270997189091467),(326,828762948562706567),(332,633891798155465475254576693396),(339,129357461045743320324849679),(346,833262149740863630),(353,122105197422654854925770786),(354,102816485294234),(366,8929021365024385925136),(369,9445831977653931540690),(370,105564995960976),(371,129361814882671981582589978),(374,11585073225236054728730),(376,2312358119223893354409706884513798),(386,837769598330101906),(387,1089971177462849682),(388,1089973376486105234),(389,104580127104908852632109115),(390,102816686727315),(391,9335079445721964413122),(394,122407096840658888262115334),(395,8412728729037172129949),(396,122608499892377),(397,63140865383266934065693321275441217602),(398,8412557569709464420506),(411,37782510945682611908247581),(424,601704451103867260325932089494),(434,15168430249),(436,1135020366264541245),(442,8744526850458294542350),(456,842270998262923325),(472,2515266397298923014271456770277404),(485,15385719577837346455612),(492,139104530088114),(493,37781330205429361757511722),(497,2398328957551734079502),(515,1425454),(517,707150362641645626),(518,34458075586175828362805302),(521,10551947467966604615705),(524,77380550704335439410069648),(527,9298140900131283918875),(532,999917878022430855),(537,86446239720610822038478870),(543,68916852324294334302339214),(545,133606300934298),(548,9482720952853525373111),(549,9298140877039728304144),(551,1032515439619671655611281924127),(553,896368328807712184897381171210),(554,1486246156249423882),(559,70730351792736862400528523),(565,981897982156300426),(566,70730351788228314701971594),(567,579423041812259353445935464586),(568,1053962173398212746),(571,119310904795302),(573,792372905794208187097280798734),(574,102815948316811),(576,1032515439619671655611617468447),(577,846779546028187787),(600,8412728724089973891266),(602,1139533313754980521),(606,8191345281055546007691),(607,130303873360038),(608,932325396946477086),(612,430840916551228937893929558075),(615,8670969628123868012742),(616,517249969219722723866344168847097861832770),(622,1089990970819895442),(624,14496817287),(625,57491484122094753617131020108429475850),(627,1094496769738727571),(628,981871590655615111),(630,37782510941179011878084630),(631,1058448728716075162),(661,8412728729038447386818),(663,139104530292918),(665,1026940025743884441),(668,134155519590553),(669,140750978736281),(675,129207784546474),(678,67103500542408132340056203),(681,8670960626972128403595),(693,2515266406971510306941989988876316),(694,16242262243),(695,9335079443522806939842),(700,626466576730749234180510990490),(702,100617126535338),(704,9335079443521531822237),(708,1135030266232520860),(709,8191286722711960797323),(711,1013430877135978650),(713,846779546028261515),(720,16309330143),(721,76472970648196653763477643),(722,2398346971950243561486),(726,10552465438556990169102),(727,29319845736440269612998687),(728,209461327659055),(730,5192883711030522651565709531349186),(732,9334975834338937225364),(734,116009685147786),(735,4624854911611423452702424729747624),(752,197919140020264),(758,309517352276805460249215983663),(765,927828394320977935),(771,307042076882487431396084695084),(774,999912926259847243),(776,138554371817644),(777,130307833036971),(778,16913375373),(802,35365286459720864111280180),(806,139104530219221),(810,9298140884736309698590),(812,26106282038),(813,1441187618577653777),(836,134706416558269),(841,633901773675279393490155708573),(845,29319808829428677921341469),(846,101167352111257),(849,783706608773414958),(850,14351864145614343323654),(851,4612167954170420625456),(852,14499438098204019736582),(853,9298217483319410770074),(854,124258706972807),(855,14315123789751604543522),(856,1441187618846277661),(857,122406174417886809864421391),(858,15089733908562725388294),(859,15089887040847405711394),(860,8191178609932020826246),(861,176478864867376),(862,113259496685702),(863,3547451),(864,1589797059895279630),(866,3350793),(868,124806851911818),(869,3481873),(870,3514641),(871,3547409),(872,3579082729848245289008),(873,8929251052458102587560),(874,9445602263284059619501),(875,14462490561363849658374),(877,3514649),(878,13893189713),(879,37782510941179012280967216),(880,62266579616688071192494214),(881,986401580642427014),(882,68915671624569631903293579),(883,999919528296505491),(886,3514655),(887,3547423),(888,68915671633582329186009230),(889,14647165183078376472610),(890,66497856896835771717288075),(891,14499591248083033849922),(892,30226429389155004641198104),(893,133606435012778),(894,117579178034163979120885800),(895,68915929924032007033512111),(897,4746633558526102428419796874936458),(898,2398346971951317467174),(900,133606032556210),(902,12282282137),(903,710651029405472784137509625887),(904,133605831188693),(906,3383611),(907,1292559484488859662),(908,129361814882671981649944602),(909,579421831705627415874185322526),(910,9445602263833815408809),(911,80273610948675),(916,468418346074177584),(917,14647165200672710262850),(918,2028448957264014187361744988487686),(919,27112914998),(920,3318091),(921,6368958896100940945220405467365416),(922,14942313105852063088706),(923,15052993570294320398402),(924,842273747041992851),(926,80273610948709),(927,14020088505352482938909),(928,9445831977653528838294),(929,711649014735487006),(931,129206173704365),(932,3383643),(933,3394610782212584628246),(935,3514715),(937,127557241856135),(938,1089951383434608754),(941,1058449279075868826),(943,3023201),(944,702641815480746012),(951,3874140543242431954978),(952,3383659),(953,3416427),(954,3481963),(958,133606434652190),(961,122060287369351),(962,225),(965,1288059732078313497),(966,1094496769738457235),(967,9445872506200004993179),(968,129204093018158),(969,1026919683100868776),(970,1441187618846343197),(971,8633923006042299809964),(972,8633918497494601515146),(973,1053958323832209555),(974,486432744583692336),(976,940905160060981640721525850171),(977,133605831123122),(978,14020579451590151143516),(980,999913480378237063),(984,105564794388529),(992,129204831371294),(993,8633724777281293246507),(999,309514329630138468605683425297),(1012,194071050715184),(1013,1089990971155439762),(1027,70730351783723615630491846),(1028,1049464071731642562),(1038,8043694749126906568850),(1042,1026942225639629000),(1043,101167352135815),(1045,819735405792378934),(1047,837749804301860922),(1048,864771402066083904),(1050,1292583126337929242),(1051,9445872510601139028172),(1053,8265123215508995563547),(1055,3121499),(1056,1008886590141939808),(1057,123617277192009961460531234),(1058,16309305557),(1060,233653469315120),(1061,1134987379708313724),(1063,68916963058801972490772634),(1066,14497210515),(1068,13892804755),(1069,140751985254553),(1070,194068164837424),(1071,15168299209),(1072,8744783628215627874498),(1074,140753864417449),(1102,37782510945688660229046298),(1113,77379222277507167868649520),(1114,8670987639222433071242),(1130,71334740848004539675189388),(1143,133605361385670),(1144,1008901983707070513),(1145,13429788191944845393964),(1146,1026942225639678146),(1147,999912930287362190),(1148,3383583),(1149,2629919),(1150,1058466873409683663),(1151,981872139538481198),(1152,1288079525166702614),(1153,6420237140058287759494),(1154,103366643605651),(1155,9482612856018315649166),(1156,3547457),(1157,1053962173465305238),(1158,157784281120816),(1159,8264979067335235330075),(1160,133606435258566),(1161,3383599),(1162,2892063),(1163,2892097),(1164,3579064711049407315982),(1165,173179591688272),(1166,711647912471961630),(1167,16309330130),(1168,18112759891526742782501747786997104674),(1169,3579064711049407315990),(1170,15839617219),(1171,581900735427187533923858563226),(1172,1094496770007457994),(1173,118761216139399),(1174,1026940026280878283),(1175,68916963049800271264268430),(1176,8412670175645416308881),(1177,321264441915050288527732538172750590771340),(1178,133606502392010),(1179,8412544060560386654376),(1180,13614057440757258764296),(1181,5111627781571352946620957666295822),(1182,175926222979119),(1183,2482463),(1184,981886983952621703),(1185,133606502391978),(1186,193520556769297),(1187,1288079525166702606),(1188,11142315338119512449038),(1189,127556637810823),(1190,8965991420966902775942),(1191,100615985512590),(1192,7158165463546727645322),(1193,1771099123350428139534),(1194,1288059732078305294),(1195,127556637876270),(1196,1153060609203740843),(1197,37781330209935160945033242),(1198,1445688469694595114),(1199,6604497364079528575018),(1200,878304192523108507),(1201,914316493377454108),(1202,122060556427459),(1203,1771099121151404851214),(1204,133606435135701),(1205,1139533315029967005),(1206,8265006137867442045084),(1207,1094477526070509718),(1208,3547439),(1209,68915892971990466314748043),(1210,127558516924591),(1211,100617260753046),(1212,103915594293390),(1213,864778549428609088),(1214,842269899086766219),(1215,3416445),(1216,134155385372825),(1217,1072082975572320985181528924174),(1218,932347939015483531),(1219,932341891634380959),(1220,140754468774076),(1221,115462613680263),(1222,8191286724913870004363),(1223,139104530137272),(1224,2097377),(1225,103366643826827),(1226,8191142586083341156491),(1227,14899765398),(1228,932341340804694166),(1229,13356236864),(1230,869295345141883022),(1231,869297544702107818),(1232,17181745336),(1233,3481969),(1234,233653200879664),(1235,1135030266030686301),(1236,1058456975791464618),(1237,129206173802669),(1238,123159598211216),(1239,999913480378261639),(1240,1153060607324774581),(1241,2398328957552807952398),(1242,4612208495362153349176),(1243,102816753819802),(1244,226503757889592),(1245,2398346977999235465242),(1246,1094477526070542490),(1247,16616688737389691836617105506075492358),(1248,11142315338119445266446),(1249,2398346971951317467150),(1250,8191291231259122057351),(1251,8633913992245169733770),(1252,9298167940976341516444),(1253,2398346977998698528794),(1254,6863008486290155315225),(1255,8191345281055680061599),(1256,129207784136843),(1257,1058466322848465038),(1258,129207784038539),(1259,133606435012781),(1260,96218677321870),(1261,67101840096722676924661899),(1262,1153060607593250925),(1263,122060489121946),(1264,7158165463547868733606),(1265,8670969627573507727499),(1266,1711436585058926652),(1267,133605361270938),(1268,1657393389530382384),(1269,122059683872910),(1270,7084252354570109820987),(1271,122059884912775),(1272,851282596369686674),(1273,8412715218238961229974),(1274,864790646137094288),(1275,7084401006900703273116),(1276,118760544657558),(1277,139104530301116),(1278,9003105611335123452051),(1279,1843421),(1280,140751985377385),(1281,633899053555246745226778689688),(1282,932356186829086879),(1283,869297544030929050),(1284,1099011914909311159),(1285,1094496769940324502),(1286,1032515441575152628214060523546),(1287,1058466322915647686),(1288,140753864687785),(1289,18112759891526742782501742838389424141),(1290,68915671624575129729958038),(1291,3579078226246335963158),(1292,999919527894032538),(1293,1094498968359362743),(1294,3394610777814538117142),(1295,14027399334),(1296,134156727967954),(1297,13355924648406880313391),(1298,1441220604597829661),(1299,1630371791766306890),(1300,1153060607593193651),(1301,68915929865478613935382674),(1302,1288061931101593622),(1303,68916557171886655438127242),(1304,14094557334),(1305,12765709902292852490266),(1306,999913480378343563),(1307,73450656103665879947215002),(1308,3579082731499056414746),(1309,1139539913509396685),(1310,1094477525197996179),(1311,1022612225890252600466699935773),(1312,133605831123154),(1313,468427693735149616),(1314,7084382990303170461847),(1315,999920078253801619),(1316,4612172457769041354808),(1317,1099011913835520147),(1318,1818817),(1319,824256049930616982),(1320,116010826260627),(1321,194065882890262),(1322,122060287918215),(1323,999912930286821457),(1324,115462614106247),(1325,9445831977653528838325),(1326,873799495061995566),(1327,122607627501736),(1328,8633945524040772264110),(1329,15101296848),(1330,2072798),(1331,140752656728233),(1332,1843422),(1333,468427693466714160),(1334,15168102569),(1335,133605830877365),(1336,226513958740060),(1337,3579082731499056414794),(1338,124258706907271),(1339,139104530301148),(1340,94904624852840169098043423),(1341,7158165463545855164550),(1342,133604757135541),(1343,12765561280205473407007),(1344,13288415271),(1345,133604757119154),(1346,8191340772507713495179),(1347,193528878342224),(1348,67707557569799330850922639),(1349,999917876344643719),(1350,468427693466443793),(1351,134154915684535),(1352,95667175825457),(1353,130307229188301),(1354,14497235151),(1355,1049463522311200918),(1356,122059884773511),(1357,1445724207648047164),(1358,1135040712532394186),(1359,7158129430352400441490),(1360,455617246170867498827846647839),(1361,601697498931764164178862096518),(1362,1153060607324782773),(1363,1153060607593250997),(1364,6715367030839668039826),(1365,936862535235526815),(1366,1657393389530579024),(1367,1843407),(1368,76473192193793466381697218),(1369,10588994098295986184221),(1370,122059884716167),(1371,873799495061995695),(1372,1711436585663029340),(1373,8929224050653963911366),(1374,1851593),(1375,58639839069355527435075730),(1376,133605831155925),(1377,122059885043847),(1378,73450434868851531243421890),(1379,4612208489316651565116),(1380,176478126571608),(1381,8670969634721742708875),(1382,8670969634721742938251),(1383,1139516821147566234),(1384,8670987648019868237962),(1385,1585335794821431325),(1386,122060287426695),(1387,8929066404873044705419),(1388,3579082725447916797974),(1389,76169411027718040785748122),(1390,1058449279075721355),(1391,101167351947411),(1392,6369280803736230665563365718851643),(1393,138554237280443),(1394,1657393389329195085),(1395,1094477526137757862),(1396,1585335794820947985),(1397,8412710713539151020189),(1398,122060287451271),(1399,141301808414886),(1400,106115490046128),(1401,1044959370579132584),(1402,8929061901822569136274),(1403,1089973376687267975),(1404,14899814550),(1405,140753864425561),(1406,125358218330254),(1407,125358889861314),(1408,14497095849),(1409,133055538389193),(1410,2097371),(1411,127557845917849),(1412,1103514964244234447),(1413,1441220604597854264),(1414,9445868005901865517236),(1415,1441220604597854256),(1416,8265006136766252679319),(1417,139103791669429),(1418,10883876259756947619846),(1419,1843419),(1420,1026934524561440903),(1421,842273746773524627),(1422,102816619479187),(1423,10588723865274370416666),(1424,626468692314013048385370931338),(1425,1153055109766635701),(1426,9335110969817562456221),(1427,15167774855),(1428,9445872505652396794013),(1429,140751985369257),(1430,1022417731935420554),(1431,1135020366264803421),(1432,37782510941183410327478320),(1433,1860037229746470986),(1434,3579082731498653745226),(1435,71032435610616092207415434),(1436,819750800968704143),(1437,1094498968963309715),(1438,133606435135689),(1439,140753864687817),(1440,9335147001365508333762),(1441,8264843975289668640829),(1442,68916963058805820916039834),(1443,1094478076094898330),(1444,133604757168309),(1445,9445602263284059603117),(1446,16309379273),(1447,6715326495144419672203),(1448,999913480378474635),(1449,15571108047),(1450,7489814993673575350352),(1451,9298249011815740006580),(1452,16617317549041412627748213487919570978),(1453,128656685899885),(1454,486442091975933969),(1455,601709588411321238805166506118),(1456,202325776531504),(1457,13893189774),(1458,124256626532487),(1459,1094478076094660755),(1460,999917878424813703),(1461,601707171482019217629267410998),(1462,133605830910133),(1463,70729023428980979902259366),(1464,103366643761299),(1465,133603213631623),(1466,8412670174545703395522),(1467,626466576841461225469494444186),(1468,1360178899908419598),(1469,8191327255111224582282),(1470,3837283081693209870350),(1471,1094500068474699926),(1472,120407194755214),(1473,9298023808193931870364),(1474,9298023808193931911324),(1475,8929224050649534161031),(1476,873796744135131270),(1477,8966135548799832473746),(1478,1026934526239301767),(1479,133605831172274),(1480,8966135553747634798738),(1481,101167352111254),(1482,7158124910807975280774),(1483,7637740263871517638790),(1484,932341891634290827),(1485,1017922379652120710),(1486,1089990970483851399),(1487,138554371711148),(1488,15168299174),(1489,73450656256805862215680204),(1490,1017927327454445702),(1491,1067450430144184464),(1492,633901773675225360191439995036),(1493,37782879903070538155925530),(1494,837748699420827695),(1495,67708037248197291483988110),(1496,1876175),(1497,1441187618577834009),(1498,15570952358),(1499,128108004450454),(1500,122060287844502),(1501,5111749119646722314751251215253658),(1502,1099011909875818634),(1503,1139544311555645623),(1504,927843788424183835),(1505,9445831977654804037814),(1506,19647110851798349423779854),(1507,1058466322915647630),(1508,113262582964271),(1509,13577731485333833187375),(1510,134154445988024),(1511,1089970077414260850),(1512,8412584591307564245134),(1513,133603012305043),(1514,8412526042313250930856),(1515,846779545692659851),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,122060287893654),(1519,864790096045736000),(1520,7084391984856363483200),(1521,102816283992218),(1522,133606434980006),(1523,133606435258534),(1524,102816753819818),(1525,101716571013289),(1526,986391134476787871),(1527,6862977020473640075402),(1528,1139539913509036205),(1529,842269349196808334),(1530,1058470170803527819),(1531,977386684672082064),(1532,73449401725068868234485894),(1533,8191178614879823151238),(1534,100617260753031),(1535,124258706989203),(1536,824246152782291087),(1537,1135026963334570077),(1538,114363102011527),(1540,833262699832221838),(1541,1099011912359174291),(1542,1053929182612791326),(1543,792729753027223687),(1544,1067481219825541326),(1546,1026919682631073959),(1547,9445872505100493562028),(1548,8670969634721742692491),(1549,9298217465724473000070),(1550,1053944579802652841),(1551,1139516821147680944),(1552,100066162270238),(1553,133053122068510),(1554,1153055660596273321),(1555,8191345281055680061597),(1556,9445872510600199184541),(1557,963137300016940955029874106391),(1558,11142761267600078225446),(1559,810742502202245148),(1560,15168037033),(1561,1026941125657837718),(1562,134704335896755),(1563,1103483076057931942),(1564,1157553209621135510),(1565,76170997623361410262450315),(1566,9298217483319410770059),(1567,96768768655499),(1568,8929061902373466046630),(1569,114363102257291),(1570,140753864302745),(1571,128104850071694),(1572,8965959893569145757830),(1573,1153043564492038328),(1574,842269899086880907),(1575,8375632554165831827623),(1576,58639839069350577686372486),(1577,76170591776981236353024093),(1578,9298212975316300472413),(1579,1058460825156141226),(1580,29319845686888028321480733),(1581,73146875099735434166681735),(1582,837756402579759239),(1583,4929100957977402469016370397888576),(1584,981897980946931739),(1585,129207985979598),(1586,851280946699559085),(1587,101167351849095),(1588,1094475325906346131),(1589,7158129430351393734795),(1590,932341339932188702),(1591,101167352135855),(1592,8670969634721743102099),(1593,4624869764775942602002249773301894),(1594,13087727775),(1595,8043492070650799120522),(1596,133605361385607),(1597,7600770212331275804806),(1598,10552519508142810456086),(1599,1026940026280861838),(1600,5718927562597458444370),(1601,1139541010403442861),(1602,124806650757288),(1603,8412557571359201657000),(1605,9445602263284059594925),(1606,1135041812513841332),(1607,106115489980585),(1608,65893947393870761792094364),(1609,986403781008244890),(1610,105562780344367),(1611,68915671624569631903293594),(1612,68915893003520062491336849),(1613,1094478076094898346),(1614,6936818042713054355603),(1615,1094477526137757831),(1616,139104530170044),(1617,114854852747382799903588395),(1618,15570616455),(1619,9298262511619103187123),(1620,842270998598623371),(1621,824254950485901447),(1622,851276548451647627),(1623,6936818046012461760659),(1624,1135036313881682090),(1625,711647909250457630),(1626,101167352135827),(1627,8412557571909225906326),(1628,113259361738799),(1629,8043618171433854951451),(1630,2097359),(1631,86869069873182),(1632,9445868005898644258985),(1633,101167352111263),(1634,8375664084311025746090),(1635,124806986391724),(1636,1153055110840385717),(1637,133605361016971),(1638,1067478468093370536),(1639,846779546028318867),(1640,1026919682631098536),(1641,1826906),(1642,113261778665640),(1643,828762948898177171),(1644,981870484633411611),(1645,10552519480646496935950),(1646,139104530268344),(1647,1139544861982597307),(1648,119858982183002),(1649,123157517066336),(1650,711654509138894875),(1651,1135020362305347675),(1652,6862891406993494630427),(1653,27505239328232134907518990),(1654,175926223011887),(1655,2398346975798534291481),(1656,1099011912090706067),(1657,197919140020263),(1658,106115154460838),(1659,15034212448),(1660,2398328957001978265617),(1661,10552519497145680912398),(1662,17181745368),(1663,13356005718149585920047),(1664,56826413437437686773571754),(1665,113262114209945),(1666,1099011913835569335),(1667,141301741150355),(1668,1157558709595603094),(1669,8191291231262544633995),(1670,122408351372412926619615298),(1671,123315045737123898500644930),(1672,6863017558368784269427),(1673,91284746309640615218200616),(1674,1657518184167383113),(1675,34456821072447733923659782),(1676,12766061180315008196639),(1677,846779546229514387),(1678,50180385215554181418736295569766285346),(1679,1135036313881665675),(1680,1585335794821455889),(1681,96218677100593),(1682,1026919682966642856),(1683,1153055109766717621),(1684,1288061931101593614),(1686,11585118260681968443421),(1687,8227896424701978992655),(1689,794830952076878642830650073119),(1690,581900735574761486513669161099),(1691,8929061902373466005673),(1692,13577366647034033340433),(1693,1734183115005848895502),(1694,932341891634348167),(1695,2398288419657529606161),(1696,176473696845838),(1697,96768164479022),(1698,1053965466496508000),(1699,2398346971400487747601),(1700,133606435037354),(1702,842268248410013742),(1703,10552519480646496935958),(1704,932341341542989959),(1705,4766925872859400083915588722835590),(1706,113259362132049),(1707,8228117154419229171866),(1708,702640713217220636),(1709,13288939686),(1710,995398884292706461),(1711,121508585685149),(1712,9298262516566905512115),(1713,91282533384974779801788430),(1714,842269349196734606),(1715,824254950418858126),(1716,1139533315768230041),(1717,1026934525165486219),(1718,5111746632278970139491206711869454),(1719,1094495116645810315),(1720,134156727894211),(1721,4612208489316584456252),(1722,157787166998576),(1723,9298226495469085237418),(1724,7158178974346951868550),(1725,9298217462428689891503),(1726,101167352119471),(1727,1585335794821455960),(1728,9298140877039728304209),(1729,9445602263833815408813),(1730,8929174493463661822102),(1731,58639839069354975732777094),(1732,67706930236360894685839503),(1733,7637861884154690543758),(1734,842258351797813276),(1736,71032730817082911062605962),(1737,8191340757661420576902),(1738,66497856869826268782346380),(1739,824254949747802251),(1740,113260235005968),(1741,7158124924002987294769),(1742,133605830647955),(1743,623995230714351889742208549058),(1744,70729798237272470224715911),(1745,122059751022787),(1746,14899937475),(1747,8191327260059026669702),(1748,94908277736063161129214002),(1749,8670969632521981649090),(1751,1094496769738530963),(1752,837748699890663473),(1753,3837283091039595659289),(1754,133603750527158),(1755,1414215499172503602),(1756,100616723611694),(1757,2097311),(1758,8458388797232750554108603306311706),(1759,12765561280206010277919),(1762,9003024539396951523485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8c603c15f03e5 0x2af418b4c138906 0x37145628cfd0c5e 0x15ec2bf869f0a5a) (w 0x66460943178b22 0xcc4642457b94aa 0x63c13086690bca 0xe541c984311296)) (q (w 0x63e31786351826 0x28ac2f28ca503e5 0xefc1cc8cd104da 0x18d40c781930776) (w 0x15ec0c7c5c709b2 0x972198c8850d2e 0x17ac1d682d108a2 0x4bc1ee83e1144e))) (q (q (w 0x1d64484877112fe 0xd642d387630eae 0x232c5ad886f0fae 0x231446388cf112e) (w 0x976218894a825f 0xcc428f8535025d 0x155c18b85b7054a 0x89c32f8ae68663)) (q (w 0x1a5c0c783311a0a 0x984642418f910a 0x176c01785e5057e 0xcc621882290a32) (w 0x144c13680f503e5 0x19dc2ed863117d6 0x321410e85e51422 0x304c0c9819b077e)))) (q (q (q (w 0x66e34a8b490662 0x233c4658b5b0bd5 0x15043a687750663 0xe541c9813f04aa) (w 0xefc642457b8b6e 0x18bc508857b0776 0x155c0cd84c50c6a 0x8746ad419b8d2a)) (q (w 0x98464d812e8af7 0x2d242bd8c85077e 0x147c29a85010a0e 0xa942db818f0336) (w 0x4be2ab8317110a 0x63e21882290bb9 0x25340af81ef0725 0x120e2418aa30337))) (q (q (w 0x64c1df8c310639 0x161420e818f0906 0x2214097871116da 0x4be0dd8317016a) (w 0x1de43eb89091765 0x95433a833106f6 0x58c4c983970c62 0x32142db890503e6)) (q (w 0xe5c0b1894c863b 0x346c35e457f8726 0xc742bf8267129a 0x145c5a4889710de) (w 0x2fe420385150b9e 0x81c522431d94aa 0x4bc18e88848aff 0x2eca18ec0b50376))))) (q (q (q (q (w 0x21bc3eb8a2b9592 0x301a522c8c5112e 0x29142034aa382c6 0x155c564cbf9158b) (w 0x301e29a851f062e 0x301c562cb731589 0x221418e851f0a6a 0x2d40dd8317025e)) (q (w 0x25fc18d431d8aae 0x29145d985230e46 0x225c5ad886f0fae 0x231446388a7119e) (w 0x19cc106837c980f 0x35144714c139422 0xc7431a8d5c9913 0xc7605a81bb110a))) (q (q (w 0x1d04522c51f1489 0xe5409386350c62 0x346e5fc8aa316ce 0xdf433986311abd) (w 0x146401a85db0bca 0x22145b984311692 0x34ae34a802d016a 0x18d43178c130f2d)) (q (w 0x2dcc01686951a56 0x2dcc52280b5110a 0x167401684071a36 0x4bc442831d0d2a) (w 0x155c05a81bb062e 0xbfc6638154863b 0x6ec0cc831c82ab 0x58c0af86bc863b)))) (q (q (q (w 0x1e7c31f87a482bf 0x340c3b885e50cea 0x954133833119a2 0x233c5b383970d7a) (w 0x16c62d889e4948b 0x1d9c668822f1085 0x291435e81eb04ce 0x188c0af8b67072e)) (q (w 0x2bb44678839118e 0x2db43118c070b62 0x215c4658897119e 0x1d9c5b98bf88ecf) (w 0x1d9e18b85570332 0x22120cdc1630335 0x11ce20e84730ece 0x2d7a3b3c47d0029))) (q (q (w 0x6343cc419b8336 0x280c01a85190c66 0x22142188b730bba 0x2d7c0c9819a90af) (w 0xb41b2876710ae 0x2db420e84730d2a 0x2b220cdc317110a 0x155c56285350a3e)) (q (w 0x66429a851f062e 0x1c442c288850336 0x2d418b812f063a 0x28da097c8c30376) (w 0x1a5c64785a1031a 0x2d720ccc3b70d42 0x1eec0de8cb90a3e 0x74446288cf16b6)))))) (q (q (q (q (q (w 0x66420385570d42 0x4bc4618317110a 0x7ba097c1bb016a 0xf7c44d419984da) (w 0x4bc4ff8d9e8337 0x6ee57f8b3e825f 0xf8a05ac0b51109 0x434b41bd85a6)) (q (w 0xb40ee43178b3a 0xb8416f813c863b 0xb866c481b485bf 0x3da20eca65025d) (w 0x16740ee40f7990a 0xa6c5ec44738b22 0x4f41e0826113f6 0x14d46b4802d1422))) (q (q (w 0x16442ce80fd08e6 0x191c34c80b5083a 0x14041ec40fd825e 0x13a40938bb6827b) (w 0x7262c881c9061e 0x1d042ce84e9024d 0x7245d484f305c6 0xde46668acf16e2)) (q (w 0x263c3378a1106e2 0x337c4c4849115fe 0x1a6405a80fd0772 0x6ea07ec12f0c8e) (w 0x1a6432383c31312 0xf0c4c485810b06 0x4bc05a80fd0d32 0x2d1c0338c9a81fb)))) (q (q (q (w 0xf040aa8c848377 0x2dcc0f981bb077a 0x191c68284d9177e 0x2d609780fd016a) (w 0x38c07ec6470c6d 0x2d605a83fd07f6 0xd545fe811d03dd 0x321c5f4834e81c7)) (q (w 0x2fac1a9412f942a 0x32aa097c12f0432 0x32b42c94155805e 0xb8e15d84068393) (w 0x277a20ec3fd1ae1 0x2404674447392c2 0xa2c3b74593834e 0x74a3a0c61f0c3a))) (q (q (w 0x2a04156485788ae 0x24457f8da692c3 0x2d8c0e9859b0966 0x277e37781aa9313) (w 0x187c5be87890682 0x8b42ed85df0596 0x1294611842b10c6 0x1f145b1808303a6)) (q (w 0x239c45e83331312 0x280e0178b8693ff 0x2e8250ac6a11979 0x118c57f856d16f6) (w 0x166c45e88e708ae 0xae42034a458856 0x177c39482c10592 0xd64252856d0be6))))) (q (q (q (q (w 0x1f8425085dd0bb6 0x45401780351146 0x2c5228b9d142a 0x6f215cc42b0b36) (w 0x27461187c50212 0xd642b68b9b1556 0x24b43f084590106 0x149c29a8aff18fe)) (q (w 0xccc21588bd11ce 0x157447641bd8572 0x12e45588a1d11c2 0xb4c4c287c5111e) (w 0x17ce45e88e70582 0x24041cd8c51111d 0x1e2448486ef07be 0x40c22685f30c3e))) (q (q (w 0x177c5cd80690a36 0x8d446c856d16a6 0x129458188e7152a 0x22f46d38467100e) (w 0x6f455d841b0572 0x8d6199842b0b36 0xaec3f082c11b65 0x129411a88210226)) (q (w 0x146c55d841b100e 0x10ac5cd806500d6 0x119c2b68b530bbe 0xae445e81bd1b4e) (w 0x369c23283330b36 0xae42cd88bd037a 0x6f450a88a2837b 0x2c0462b8afe837b)))) (q (q (q (w 0x74c45e88e713fe 0x15b45b180630142 0x166c215898d174a 0x8d6199800b037a) (w 0x14d426e81271461 0xd5c29c42b98a4e 0x40c09384c319f2 0x2aec584851b0836)) (q (w 0x1f1411a88a30572 0x28404888631846 0x166c0058013131a 0x6f45b181d30856) (w 0x369a11acb030666 0x29aa15cc59b0f06 0x2ac43182cb12c2 0x25c437789551042))) (q (q (w 0x12cc3e289450ec6 0x14d457f88e10fc2 0x22f4473851f0a5a 0x20c0e984a50856) (w 0x259a29cc1bd16c6 0x249c50f82cb042a 0x218c5d28c230ada 0x28403082350f8a)) (q (w 0xae40818989131a 0x20c29c851b0f06 0x10ac0de81d316c6 0xccc45e88e70b36) (w 0x98415141bd919a 0x14842918736846b 0xcae195837c8a73 0x36ea2f9ca6511d9))))))) (q (q (q (q (q (q (w 0xb0452e49278d42 0xf7c67683dd06ae 0xd8461b8672925b 0x27fe2328b6292c3) (w 0x1ac60a28d410d61 0x233250ac0910941 0x32d2021c0830086 0xb244514a4585ea)) (q (w 0x23840de887b0382 0x1ec0ee4a5d8f0a 0x1a645004a8181a6 0x15744d188ed0c3e) (w 0x23840d38ad90dd6 0x11943aa4aab8f0a 0x2ac62cb849f0f52 0x1872562c9611881))) (q (q (w 0x1d5c3bf85a908fe 0x19643a24ac9894e 0x4a60de81290a4a 0x14962cd812516d1) (w 0x233404188e715f9 0x211c45d80d48e8b 0x6f408181a70116 0x239c035898881ab)) (q (w 0xe6c1cb4aed917a 0x242459fcced1613 0x21ec0e088a30f12 0x2da63c288e1037a) (w 0x2da430e86030be5 0x1e1447084a715da 0x14446c545f38b36 0x23642328a85109e)))) (q (q (q (w 0x1a940a0814d1006 0x223c2f982810e6e 0x69c3aa813f01aa 0x23e43a28103023a) (w 0x211c45d88e511ce 0x1f14044808b0106 0x2334292859b010e 0x3560de887b1042)) (q (w 0xa2c34c8a010c35 0xd7442181ff11da 0x1cd439b835706b6 0x1dfc564893d19da) (w 0x211c45d88e50e42 0x6f443d81c11146 0x26922f9c78511c2 0xa043928cf3094e))) (q (q (w 0x15c35283e10ed2 0xaac0828107025a 0x3540d582ad0352 0x1f842f988f91226) (w 0x211c45d88e50252 0x21ec0e088a30a3e 0x1e144708821037a 0x30625780c081ab)) (q (w 0x200c1df807b0469 0x1cdc0a58141111e 0x18742ff847f0502 0x211c45d88e50b52) (w 0x4a616b878511c2 0x2740a58d65111d 0x4a425388cd0502 0x7e40d480c10f8a))))) (q (q (q (q (w 0x4ac47c89a30d96 0x1c843928727020e 0xf841f18bcf0fc2 0x23941ab836106da) (w 0x6f443d88471176 0x3232094c78511c2 0x5061a78517064a 0x22ec47284a70819)) (q (w 0x8d63c288e1037a 0x268c56489210c39 0x1bac47c835b06ba 0x10360d583e30b4a) (w 0x1a540a0c6990281 0x1ca42ef86770cea 0x23942068103025a 0x21ec28f88471176))) (q (q (w 0x4a43c288e1037a 0x8d441080d5080e 0x4b434e87e0825b 0x20840de887b0252) (w 0x2b12094c0d5080e 0x19c2096c2270dfe 0xb746208325021a 0x2adc37f834d0582)) (q (w 0x101c45e88e7044e 0x1a843c288e10382 0x6f443d88a306ce 0x239c096410d8a3e) (w 0x23840e08407117a 0x228c1b386a10f0a 0x43608681bd10f6 0x12ea096c11d0ea9)))) (q (q (q (w 0x155c4f24235890a 0x10360358b6285bb 0x28c0de887b01f6 0x4b6092812c8977) (w 0x23340de887b0976 0x12ee0de887b1726 0x2bfc28b859b1199 0xd146c288bd11ce)) (q (w 0x6f443d84bb068e 0x23642cc82e08be7 0xe0c0a281491042 0x60c1ee87210e2a) (w 0x3942f985b91006 0xbac1a3830901de 0xd5c08683d70f0a 0xdb41b58361179e))) (q (q (w 0x223c0de887b0976 0x21ec096835485c3 0xb842f9c227037a 0x2332170c1bd10f6) (w 0x333c1a287551aa2 0xb8413083c10726 0x12ec1b58361179e 0x3ea170c1bd10f6)) (q (w 0xb8413188cd0146 0x12ec1b58361179e 0x3ea170c1bd10f6 0xdac1b08bcf04c6) (w 0x1bfe0de887b0976 0x1bfc047809f03c1 0x21ec25d836d07ae 0x1bfe0868785037a)))))) (q (q (q (q (q (w 0x4a239ac1050d69 0x2384291852105a6 0x1f841b5810d0f0a 0x6f443d84bb06da) (w 0x20c3c288e1128a 0x4a63e2872703f2 0x23323a2c09d1199 0x4a63a281290156)) (q (w 0xada3a2c2fd1939 0x9843a287550062 0xb04401888f0736 0xf845128b0b07ba) (w 0xd845e783570252 0x6f443d84bb06d6 0x1bfc17088ed021a 0x6f407d887a8253))) (q (q (w 0xbac2f941298252 0x2c2c39087150702 0x954130888f0746 0xb8447686ff0252) (w 0xdac1b08bcf06ae 0x4340de887b0976 0xb860b38c968253 0x6aa25dc2491a6d)) (q (w 0x20822f9c0870e2e 0x1bfe0de887b0246 0x2aaa38bc2330551 0x2bfc1a4872f062a) (w 0x119c46c856d1742 0x22f44738b6308ca 0x4b408188471176 0x22c04181bd10f6)))) (q (q (q (w 0x218c52e86ff119a 0x233425284b30252 0x148c29080d48967 0x4a4431878511c2) (w 0x13ac06c872c8a43 0x166c259804281b3 0x29742904043919a 0x10ac25084a50b56)) (q (w 0x1e14470859b0122 0x4b40cf812910c6 0x6f443d81170fc2 0x10c0d588f90eae) (w 0x10e46686ff0206 0x137c2ac857911b1 0x1cdc47680bb146a 0x23342568d0d0b36))) (q (q (w 0x14842d585a7094a 0x4b409281170fc2 0x21ec45d88bd11ce 0x67c3c288e1037a) (w 0x8cc18981ff0d6e 0x9fc4238cf912ce 0x4346a382c70be6 0x6ac47c875711ca)) (q (w 0x218c02187c5010e 0x4b637f81030252 0x102425480d50b55 0x23e43ab812d080a) (w 0x1f1416380870356 0x40c37f819f0086 0x218c086878511c2 0x8cc4df40438252))))) (q (q (q (q (w 0xaac06e80570052 0x25c40d581a9055a 0x28c206ac3130dde 0x165c34b40dd89ae) (w 0x2f72119c8d9025b 0x2c3c47944098b36 0x1dec20284a984b6 0x1bcc3b78d1d111e)) (q (w 0xc4c11e828b196e 0x25c41f083df06ae 0x2a345ae87631212 0x211c47288e7128a) (w 0x1e1447081bd10f6 0x218c52e8043021a 0x147c20444058252 0x10160218405095b))) (q (q (w 0x10f4151806f0185 0xe6c68e874104aa 0xf841ef8313047a 0x24244b886cf1346) (w 0x2d743b1875d0bfe 0x9f42578945151a 0x211c4728405095a 0x10c3c288e1037a)) (q (w 0xb943e2886314ba 0x2334094810d07ae 0xa2c32c86ae80df 0xf7c30e8313047a) (w 0x1d7448489a307c2 0x239453585ab0ec6 0x1e1447081bd108e 0x4a44318a5d021a)))) (q (q (q (w 0xf5e11e876e8187 0x1016156808315f9 0x239c1ab8353042a 0x4a44318a5d0086) (w 0x12b60de887b119a 0x23b440181630b45 0x1d5446c855d0abe 0xd4c657822b1562)) (q (w 0x10c3c288e111ce 0x1012259c1bd10f6 0x297402188e7046e 0x10160948863119a) (w 0x1bdc34c85590465 0x17841d4876b11da 0x22ec47284050ede 0x233425384ab108e))) (q (q (w 0x1c9c0fc85a70186 0x4340948863127a 0x1a42119c78511c2 0x17fc33d88ed0d32) (w 0x1da226fc5570736 0x8cc2f0827f0dfa 0x169c26f861b080a 0x12b449e872703f2)) (q (w 0x218c52e810d037a 0x238406184ab0252 0x95425942338f0a 0x85415682a90106) (w 0xd5c65b8353040e 0x24240fc83e10b4e 0x239c11987890f0e 0x218c52e8043021a)))))))) (q (q (q (q (q (q (q (w 0x30c46684a50252 0x21ec1cd878511c2 0x9f43b74233837a 0xc4c30d8cb7047a) (w 0x169c1f084df06ae 0x244c0fc87210efe 0x211c47382330e16 0x10c08681bd10f6)) (q (w 0x12ac094886314ba 0x8ce3c288e10186 0xf5c11ec9dd0c35 0x211c489872107c2) (w 0x4a44318a5d021a 0x8bc3b7427f8d32 0x194c2ff8bcf0c36 0x2974423868f0d22))) (q (q (w 0x101634c812910c6 0x347415482370479 0x101459488e904b6 0x29740de884711ca) (w 0x1a64447812910c6 0x30c255827f080b 0x60c1cd878511c2 0xe8c476839d073e)) (q (w 0x155c0868233111e 0x12b638b8d1c84ff 0x108411084771655 0x194c3288609179e) (w 0x23a4594868f0d22 0x25c41f084ad04b6 0x155c13f87891212 0x211c47288bd11ce)))) (q (q (q (w 0x218c52e81bd10f6 0x60c1cd88cd0252 0x23b434c839d073e 0x434119888f0746) (w 0x1f841ae86f284ff 0x1604254853b0ef6 0xf5c25684050c36 0x24244b889a307c2)) (q (w 0x9fc2d387630eba 0xe7c1ce88ed0d32 0x8cc44781830746 0x239445e88e70736) (w 0x4340de887b108e 0x12ac094886314ba 0x1e1447080c3094e 0x156423188d88307))) (q (q (w 0x22ec33c86070bf2 0x17e2119c5ff11d2 0x23b459888d908c6 0x1e1447085ff0466) (w 0x23a412a8a5d021a 0x8ce094886304b6 0x1a645898b29179d 0x2cc434d88ed1006)) (q (w 0xab40418bc711b2 0x177c3b78237045e 0x96c47482330c36 0x4340de887b108e) (w 0x1294094886314ba 0x238406188cd0956 0xbc211bc5570f0a 0x270c02980e1004e))))) (q (q (q (q (w 0x8dc1c283810e0a 0x1b440de88471176 0x244c52e878511c2 0x1c944d187210e2a) (w 0x4a4431810d19da 0x3840138b14846f 0x1c144e18d1300a6 0x1da2029c3850702)) (q (w 0x8cc30d85e10cb2 0x22ec11b81f700a6 0x233425581bd108e 0x1e1447086d10186) (w 0x1c8438a891314ba 0x43467687251346 0x14a070c12910c6 0x22ec07081f504ae))) (q (q (w 0x244c52e81bd108e 0x43467687210e2a 0x8f2029c12910c6 0x23b400386990782) (w 0x321c46c855d0ab2 0x2c6c1aa836b1562 0x270c10a808306a6 0x1e1447088e70e0a)) (q (w 0x268c2ab8a5d0086 0x218c0868ced0e4a 0x3860de887b0252 0x1d520fac6991979) (w 0x12f44d7839901e6 0x23642cb8167184e 0x23b4143855d1006 0x223c070825503ea)))) (q (q (q (w 0x60c368855700a6 0x129425584a7119a 0x4343c288e10186 0x1bc094886314ba) (w 0x1be10a89b280a7 0x14c28f84091199 0x3541ef40438086 0x11ea029c90907c2)) (q (w 0x19d2061c90912e2 0x31aa06ac6770282 0x18242fc40e18026 0xc8c09c80fe821b) (w 0xe5402f819d09f6 0x4a60b18013072e 0x283a086c4590219 0x15420a0c4450882))) (q (q (w 0x157429f418382e2 0x8de05789788467 0x359211ec59103b9 0x28c0f84257811e) (w 0x3a41cc427f9aa2 0x11bc25142f185fa 0x5cc076846c8647 0x11be0928830880b)) (q (w 0x1a5a16ec39b05b9 0xd3a23bc63b0cbe 0x89c2ee447b86d6 0x12ce023889a8953) (w 0xaea25ec0d10985 0xc9c34744df970a 0x11aa275c6530ce6 0xab42034521890e)))))) (q (q (q (q (q (w 0x540078c728a47 0x2d44051806c801f 0x266229dc465146a 0xa0c1c24579827e) (w 0x20d44a342838516 0x164c443428b82a6 0x20ec67745819a9e 0x164e44d88730fb6)) (q (w 0x26c22f9ca3f1371 0x2f4415e46538d32 0x17fc4a18b5a8cb3 0x1e9c65183308d37) (w 0x1ade4678b5b0ef2 0x18ea379c9091259 0x1c72190c32f0642 0xfb2197c69506c6))) (q (q (w 0x1a54645832f0b7e 0x86461f80ae8b7f 0xecc2df46f7933a 0x118c64942118422) (w 0x1bf61db83968b7f 0x1bfe5a480f10409 0xaa238bc5cf0cdd 0x24244b883e10672)) (q (w 0x69c09f8a368673 0xf841ef833b0736 0x2f6238ec9090dde 0x1cb613083b505aa) (w 0x19da397c3711991 0x1e2a195c66f0656 0x75c01647378dde 0x10f42728a1283af)))) (q (q (q (w 0x18742d480bf047e 0x2b24060894516fa 0x1c2c0fc86cd095e 0xb2c15689130efe) (w 0x128422b8b74847f 0x16a221ec931093e 0x8c0604741895e 0x1d561148d508e8b)) (q (w 0x34e23b4c20d182d 0x167c250476b85a6 0xeec5ea476f8136 0x6ac405477b877e) (w 0xabc3e18bac8f0f 0x1b2c3ae478b855a 0x209205fc0bf0b56 0x1b2e24f84a10882))) (q (q (w 0xe623e2c5bb15a1 0xad613682b500c2 0x30fc15f808f05d1 0x2b9a410c26d0fc3) (w 0x142c2bd4825844e 0x1c6c411483b9656 0x1fe453f87ee8e37 0xb2415448438fca)) (q (w 0x218e5598412908f 0x3402108c35f0421 0x322c16a8261076a 0x1114261487b8d2a) (w 0xfd42f488b6888b 0x9c42fe45e987e2 0x35d40d4488f88ce 0x34d245dc087095e))))) (q (q (q (q (w 0x1e6c23648bd88c6 0x23da3cdc01302e6 0xd645e248cd88c6 0x23861398bd691b3) (w 0x239616082c91a85 0x15562a889c90aa9 0x2a52473c6a11655 0x2cc0308acf191a)) (q (w 0x322c1478c99015a 0x2a3c47387931696 0x268401782f305fe 0x281a473c3470d42) (w 0xa3c64c80ad00c2 0xbcc3c98b4b1916 0xd1c35089a1005e 0x23b628585da91d3))) (q (q (w 0xd2c47388e90bca 0x27c34e81e091cf 0x27c4738347011e 0xbcc0e487928d3b) (w 0xd2c1a3869f1342 0x1a7634e869f1076 0xbf40f8834b0385 0x1a440c681dc9077)) (q (w 0x2a04692829b072e 0x326460f418d8782 0x76a0c6c2f3031a 0x355c60f8ba70f1e) (w 0x19da3c7c3c10d2a 0x17943c948e78bc6 0xf7c0c0814e91d3 0x20ee092883a91e7)))) (q (q (q (w 0x273a490c48518ad 0xafc20349998b32 0x269627a84dc933b 0x20ec136869d01f5) (w 0x4a24d8c4070d3b 0x168c5958aff0b06 0x4a64d0801702c6 0x2ea44dcc6610bb5)) (q (w 0x1a3a4dfc41b0ae6 0x2bfc28589bf1372 0x2cac3c949b9802e 0xd1c4d082f30c1e) (w 0x19cc32880171012 0x268409489b90cee 0x1a441a3834b1076 0x1e4c128818c8c1f))) (q (q (w 0xd1c172811705e6 0x1e4c15188c50382 0x1742c3848d1656 0x2c1cb806102ea) (w 0x19cc34286770ca2 0x183c1a589a11372 0xd1c4d882a50252 0x63641d812305e6)) (q (w 0x6341c78b2b0b45 0x20ec1a581291372 0x2a12094c3471342 0xd1c660418d8a0a) (w 0xb9617f812905e6 0x16921c7c5130bb9 0x161e40a889706d2 0x70437589a31795))))))) (q (q (q (q (q (q (w 0x233c46281a716b6 0x40c1cb813f102a 0x1e4c58682670bbe 0x20ec17982ff05ca) (w 0x26c41a389a10246 0x268c30d42e58252 0x68c40a460f8dd6 0x2a0464a85fb0c1e)) (q (w 0xb43a3825107da 0x40c2f286970f26 0x30442ef82a51342 0x18403485f90bfe) (w 0xb941398397027e 0xbcc17f8129161a 0x48c1a3883b0016 0xda445941299362))) (q (q (w 0x230a0d1c8cf112e 0x233c0a38b5b0aa6 0x298a128c1a70fee 0x1bac4d1861f094a) (w 0x68e08181a304a2 0x68a128c2c91149 0x323458685df1792 0x298a0d1c52d0ce6)) (q (w 0xfb464c82e58832 0x329c20d8d611342 0xbfc094852d0ce6 0x32442fc4419868e) (w 0x17fc60682730aa6 0x208c1d782c91166 0x26c40d1880f0fca 0x14b43398d61191a)))) (q (q (q (w 0xbcc41d81230252 0x106620c834705fe 0x106427f81630de9 0x14b43398ca71ac2) (w 0x1066094883b068e 0x1a441398a930c25 0x13fe41d81290832 0x14b42c88c4b0b69)) (q (w 0x13fc1cb8175134a 0xbfc34786910ca2 0x268441d801705fa 0x13fe20c8129068e) (w 0x13fc187853711cd 0x20ec00b81290832 0x1622094c3471342 0x17942d186e5031a))) (q (q (w 0x2bfc29684870a12 0x5c34486730ce2 0x2694339418d9342 0xed40ee430f8fd6) (w 0x1a5c0168b2b0f26 0x26c415281291342 0x106617983470246 0x106620c85090d2d)) (q (w 0x10641e18cc1192d 0xe241c589a105e6 0x106617f83470252 0x205c67685611535) (w 0x68c40787e51046 0x68e29686730c7e 0x68c243c5e5192d 0x163c1cd8b0d1342))))) (q (q (q (q (w 0xbcc2968673191a 0x26c41c4818d0832 0xbfc1a3883b0246 0xb920d1c1290716) (w 0x329c20d81a303b2 0xe2c0c6852d0ce6 0xd1c41d81290712 0x19ca0c6c41905fe)) (q (w 0x14b459541a38a5a 0xe2c20c818d0b46 0x20ec1a389a10252 0x63632a88188253) (w 0x225c46182c911e5 0x7661cd88cf118a 0x153434f863f0d42 0xbcc6468ca70836))) (q (q (w 0x1a646b0883b0d2a 0x2c42172c2ff0252 0xb941cb441982c6 0x4a4350869f0832) (w 0x1e4a172c83b0246 0x9cc133856d14da 0x20ec17985cd05ca 0x172424342e585fe)) (q (w 0x3241298cd4890f 0xefc0598487018e 0x23b433a40b3872e 0x2c4403080b28193) (w 0x1a7c1a5834705e6 0x20ec091869d0d42 0x2d0c44d40b38252 0x1a74172840689ff)))) (q (q (q (w 0x14de6aa88c485cb 0x153664a85fb0b0d 0x77211ac4470469 0x153411a80d3026a) (w 0x2e145c1829d00da 0x1a640818397090e 0x1a7c059869d080e 0x20ec09181290d42)) (q (w 0x1a8434f883b0832 0xd1c06481230252 0x1762059c2e50696 0x172447440c98ada) (w 0x2cc13382730192 0x20ec1a582f305fe 0xbcc13388e88167 0x2e82064c5c91076))) (q (q (w 0x58c4d341298ada 0xa7c1cb413582ea 0x1794251879300c2 0x119c2fc8bf50b9e) (w 0xbfc2e480c90252 0x2cc41d834b05e6 0xd2c5da40c98d2a 0x15b2064c0c90166)) (q (w 0x4a65d08b6308ce 0x2ce05980c91979 0x1762172c2731879 0x89c0e443478b92) (w 0x2d5c1a288208833 0x4bc10585c91342 0xbcc17f826d0832 0xd1c3c9412f8166)))))) (q (q (q (q (q (w 0x82e1a9836b198e 0x32da1a3c0b305e6 0x2cc1a383451342 0x10662c884b2868f) (w 0x233c3fb82871189 0xc3c28c851f0592 0x101c20c85910b2a 0xc3e17f80b305fa)) (q (w 0x75c64c859103b5 0x2c342e9830f1696 0x166c17982ff068a 0x4bc1a3847d041e) (w 0xd9c23e823c825f 0xd1c097835306da 0xdac65b412f8166 0x75e05982f30f26))) (q (q (w 0x355a097c59d025d 0x21020d8c3670362 0xd4c203822b0382 0x1a541b380b3025e) (w 0x1e3a11ec87b05fa 0x1a541b38b4b1932 0x21ec016820f040e 0x75a0d8c23d0362)) (q (w 0x1a540d883671342 0x84410c89368363 0x2414571820483af 0x267c1d98a6104e6) (w 0x1a544d081d7126e 0xd3c413822106ce 0x6c467a86950daa 0x704351420f86ce)))) (q (q (q (w 0xee44c989051082 0xd3c41381d7041e 0xd9c67a89a10daa 0x2d20d8c1b10d2a) (w 0x75e34a8b05197a 0xadc4f0892504f1 0xb6410c8363187e 0x2f541f28936841f)) (q (w 0x34dc20e89e08423 0x84416c821906c6 0x172c1e48687078a 0xb546328af08423) (w 0x9e61af8b92847b 0x9e4113850912c1 0x74437b42798d2a 0x83c10883d3051a))) (q (q (w 0x268449b832f05b2 0x166c2ce869506ce 0x6c613c823d0362 0x33da107c5091655) (w 0x6c60d884070382 0x22820e0cda31151 0x186412882c90c02 0xc0d442118c3e)) (q (w 0x32a463b400382a6 0xb5c203423d92ee 0x186c21a83d684a3 0xa36164870484f3) (w 0xc3e12a839b042a 0xcbe12189b719a1 0x8c2187c30f080d 0x128a118cbd50432))))) (q (q (q (q (w 0x12821a3c3f707f2 0x20621afc4a3090a 0x236a1b1c8f112ce 0xe0c2a18843074e) (w 0x336c37481fd007e 0x18ac0a7436799b2 0x25fc1c1814f9b7e 0x54c37481fd007e)) (q (w 0x2b621d9c55d128e 0x16440d843b98206 0x2cc1a941b1949a 0xf5e031840c878b) (w 0xe64034806116c5 0x14721ebc2ff07ae 0xf9621584d9023a 0x2ef4678832f06a9))) (q (q (w 0x2d1c4de829105fe 0x25ba206cd0501e2 0xd5220cc039006e 0x175428d44358456) (w 0xd24335865f1412 0xf7c6cd8406890f 0x69c47c872119da 0x1af409f816d102a)) (q (w 0x22a417f82f10732 0xbc608181b1112e 0x954412828d080d 0x225c5b9839b05e2) (w 0x121c1a782150362 0x241435e428d85fe 0xd3c146854d9326 0xa365b982ff090e)))) (q (q (q (w 0x230a243c11d0d79 0x20540d38ccb062a 0x48c0818839114e 0x9c47c82170e02) (w 0xb2438287211386 0x121c15a840719da 0x9541488cd5045e 0x15341cd832705e2)) (q (w 0x225c146896f15ce 0x2dcc17f81b10666 0xcbc6428708804f 0x90c17f89bd0522) (w 0x197c2064217864e 0xbfc1a785c703e6 0x1f945068822845f 0x1c8c47c81a9102e))) (q (q (w 0x2834374428d8e42 0x1fc444c88a50352 0xa3614683dd101e 0xd3c22483d7045d) (w 0xfec50d422f85fe 0x326c48281ef03e6 0x11242de8ae6856b 0xf5c11786c91436)) (q (w 0x2d1a013cb73004e 0xbfc1a78355042e 0x9e0138696842f 0x6d2117c3c50699) (w 0x2bfc21442f1823e 0x172c66643158842 0x2ee50a80ba869b 0x2ef20dec6570379))))))))) (q (q (q (q (q (q (q (q (w 0x165437343c58026 0x10362ca892887af 0x1c2214c59d1b5d 0x16640c140718d32) (w 0x121e3508d268307 0x3822a6c59d1b25 0x1a6427540e1802e 0x154e350872e89d7)) (q (w 0xad22b0c6991549 0x36945bd41bb8376 0x2f605e845e856b 0x101222fc00b1891) (w 0x1a643b444058026 0x16262cd8da68b0f 0x3a2c7cda51b55 0x2c05d400f8426))) (q (q (w 0x68e34f81a28177 0x138a109c3511461 0xb2c45d43518b8a 0x14ee2cb853a89c7) (w 0x22f22c7c59b0b1d 0x16545d145a3802e 0x84e21582128b6b 0x86a2e2c2d30f8d)) (q (w 0xef4642421b8152 0x7ca2e5c68f0782 0x2dfc28e816b0862 0x173626a85951ade) (w 0x10ac0058c7f0569 0x183e5d28ba1164e 0x9dc03187830405 0x23dc430849e8c27)))) (q (q (q (w 0x144e28983528c33 0x52315c25b1a75 0x1fba342cb3718c6 0x155c2b485510816) (w 0x1945a2440b8a7a 0x8e431d468780c2 0x48c26685168d13 0x49408e82028d3b)) (q (w 0x244c1648d628d47 0x113c1d387f68dcf 0x1ba446288cf1186 0x345a37ac88519b6) (w 0x150c012810508a2 0x16b42098147142e 0x230c41c87d70fee 0x166c31188cb114e))) (q (q (w 0x1d243b186ef0b2a 0x167406b85a70eae 0xe8c6998b0e88a3 0xe8c38789468def) (w 0x1f6408488708e03 0x166c37a80d68e0b 0x146237ac5950b22 0x62420e87098cc2)) (q (w 0x18da20ec3fb07ee 0x18cc33947098e12 0xdf4319c7090a02 0x1a542eb8b9b0e5a) (w 0x10742d083650f26 0x167418182ff024e 0x2d2c16f81da8e1f 0x77634a866303ba))))) (q (q (q (q (w 0x774579872d0655 0x1c3c283850d0c6e 0x1e4c20e894d0ece 0x165434a812706ca) (w 0xbfc2d085910b3a 0x95c0ef41dd8606 0x2c1c4a682df8ece 0x1644016859d0312)) (q (w 0x16841b287930a6a 0x1a5464582de883b 0x198c35e8793005a 0x16742cd8637083a) (w 0x7742d083650606 0x1cb416f441d8b22 0x1e4c20e83fb129a 0xb42d0859d06ca))) (q (q (w 0x18ca0eec59103ba 0xbac34a834306ae 0x1ec1df819c85bf 0x69c2fd87f7027e) (w 0x1c4c37689550826 0x166c08488c305be 0x175c0eb859d0b2a 0x166c43785dd042a)) (q (w 0x211407f87d705fe 0x88c3c980350606 0x101c21885dd0b42 0x16440ee818f005a) (w 0x16742cd88150b36 0x7766b2840680f7 0x15742a0883f0f49 0x69416fc8c3119e)))) (q (q (q (w 0x2f8c09f86390c7e 0x166c2ca863d098a 0xf0464186908687 0x9a43e2441d8d2a) (w 0xd0c462463393a2 0x91c60a8be30c66 0x18f428685d70bba 0x16442ca859b00f6)) (q (w 0x11424a407b8b42 0x17454f82d70536 0x20740be8b9b04c6 0x1b7c3de417d9282) (w 0xd0e3da87b70f8e 0x203441186df101d 0x318440a4633902e 0x18aa16fc2df0e1f))) (q (q (w 0x18ae46b88870e0a 0x69431f84c505bd 0x167403d863d0c72 0xa1216fc59b0b2a) (w 0x2a442fd88c319d6 0x3fc44b8a81033a 0x101c1f68b270056 0xa3c14881ef005a)) (q (w 0x122c230825504ca 0xb7c4eb8d49090a 0x6942628695102a 0x18e4331834f02fa) (w 0x211455e84210a1e 0x16842eb8247182a 0xfec26c850d0bba 0x16440eb807b0c7a)))))) (q (q (q (q (q (w 0x23142cd85950b3a 0x2212015c5910b36 0x5f646188c50dee 0xd1434a85010ce5) (w 0x136418285dd186a 0xa1603d802b0a1a 0x17642ee86630a25 0x141c2e9867685bf)) (q (w 0x1c242eb44858d2a 0xd2c1a284850a1b 0xa14015863705be 0x143e14280fc85bf) (w 0xf1c289c0830de9 0x314151470992f2 0xe1a062c0af0566 0x221466c88c51236))) (q (q (w 0x67425289a701ae 0xaec12a8293092a 0x16440eb859d018a 0x3162ca859b08e2) (w 0xa8415d819d0a25 0xb5438480c5069a 0x31611681d706fa 0x336444b81571375)) (q (w 0x8da151c815110a 0xa8c040819d0396 0x16542cd80c5160e 0xd5c116859d03ae) (w 0x8de13287c4818b 0x8b42e98485018a 0x31628385950b36 0x2bc03f80cb0929)))) (q (q (q (w 0x16740eb84bf138e 0x1fe2ca859b08e2 0x232c4678bab0fed 0x1c6c462888519b2) (w 0x16742c885950b36 0xa640ec819c8197 0x1fc20380cb0102 0x16442ca859b0d2a)) (q (w 0xd9c65d407f83ae 0x269c64a85fb12a6 0xfb40ce80491502 0xa440168407016e) (w 0x8d42458255051e 0x275c3e28237089a 0x1764331807f0efa 0x1e4c210850d018a))) (q (q (w 0x3ac2878365157a 0x340098d9d01ca 0x18fc16f8db51716 0xac17582850c6e) (w 0x166c34a85a100f6 0x75c2c8859d0b2a 0xc0c31e402b908a 0x904527404989b2)) (q (w 0x232c2f688ce80f7 0x221445388c7118a 0x2de34a8d8280ff 0x1ba2062c06508e1) (w 0xa441f640cb8796 0xb41bc82d5056e 0x4c05741d98d2a 0xa7c3c940af801a))))) (q (q (q (q (w 0x6960d28ca114ee 0x225c30e871d0f11 0x205443788cf0d36 0xbfc2e388c51aaa) (w 0x1cb464282d70582 0xff42c8859b17b6 0x18c42e5859d190a 0x8d634a81d70056)) (q (w 0x35fa11bc5bb0055 0x23e44bf87570636 0x69c25584a70dd2 0x1f5c2ae810915b2) (w 0x231c43788cf0d36 0x188c40a88a71186 0x23142cd85950b3a 0x8d401685910b36))) (q (q (w 0xbfc2c88397027e 0x75c01586310b96 0x345426842358d2a 0x1dfc3cf85a91afe) (w 0x15743bb877103f2 0x231c4678b5b0662 0x166c31188a71186 0x95413488c50b2a)) (q (w 0x16dc2c8859b046a 0xac31885cb190a 0x114211ac69503ae 0x164c142c69515f6) (w 0x16444d3837d01ae 0x14cc33742918b2a 0x7cc12b8045092a 0xadc06280310ba2)))) (q (q (q (w 0x166c148802d12f2 0xbfc18185c707fa 0xa745c283890736 0x18c42e58595053e) (w 0xed41df869503ae 0xac2c88c85046a 0xc72062c02b0b76 0x35a11ac59d0b22)) (q (w 0x18ec31f80cb0352 0xe6c4bc84d90106 0x984654839303e6 0x269c09f859b046a) (w 0x13a42c881d7083a 0x3145f1859d0b2a 0x842065c02b190a 0x12940d386eb1346))) (q (q (w 0x108428c84950206 0x177c2f1862f0c92 0x75c34a832b0ce6 0x166c40a85c707fa) (w 0x25c461642358b3a 0x16ac2ed8763042a 0x125431d84a50cc2 0x8d428f8aff0a02)) (q (w 0xa4c016840706fa 0x10c412a8261052a 0xefc55184710726 0x16442cd80cb08fa) (w 0x2f8c09f85c707fa 0x3214062841d0b2a 0x32e015823703ae 0x8d633285010c75))))))) (q (q (q (q (q (q (w 0x13342f181d11265 0x27f431d866f02f2 0x171c0eb85910b3a 0x11c41fe872d17c6) (w 0xa542ca859b1326 0x8d41da83930526 0x2aa212bc6950daa 0x167428c85db120a)) (q (w 0xa763b883308523 0x269c25285a90eae 0x10c42108aa3092a 0x19243318291084e) (w 0xa4c11a82570c5e 0xe4c2388255052a 0x1b541da802d1326 0x166c34a80cb0e5a))) (q (q (w 0x171c2db83fd0b22 0x31420e859517c6 0xac11b81d7190a 0x95e2c88cf68197) (w 0xda42d840cb8196 0x101c25988cb119e 0x2dcc55189a7047a 0x16742cd80cb0362)) (q (w 0x10742ca8be30b22 0x8dc0eb8c85018a 0x1dcc19840c58056 0x146408185810dd2) (w 0x17540f6825509b2 0x196415d8973012a 0x2dc041823503b6 0x166c38480d70dea)))) (q (q (q (w 0x16742e385b707fa 0xac64282d5018a 0x19da065c5910b2a 0x14d40ec83790ba2) (w 0x321406585910d2a 0x12bc56c40cb8056 0x1f5c3dd855d0212 0x230c43788cf0e1e)) (q (w 0x32c0e881cd102a 0x167406285950b36 0x166c2dd88c50362 0xcc2065c02b0b22) (w 0x42463e41d984b6 0x76e40a886f0fae 0x6c40ec87790dde 0x8d62db88851196))) (q (q (w 0x8f601684070b76 0x16742ca859b0196 0x32e062802b0b22 0x147c09d84511189) (w 0x196405b85d50a32 0x166c2dd851312f2 0xac31a8c850b8e 0x6c4062830501d6)) (q (w 0x16442ca89a70196 0x16742ca859b047a 0x2de062802b0b22 0x11ac20385f90469) (w 0xa4c15080810576 0xa6405781cd07d2 0x2dc1e381d1033a 0xc1400980ef01ca))))) (q (q (q (q (w 0x16542cd86950196 0xac64281d70b3a 0x3282040c1b1018a 0x32140eb80810792) (w 0xa7c53b40818056 0xac64280b79942 0x5f444b40cb83ae 0xb040bec815119e)) (q (w 0x226402c87bc846b 0x225a11ec8d7110e 0x1d64148c8850902 0x233c11e855d0b52) (w 0x8f640a88c51aaa 0x1ba4516833b1615 0x225c14887f70e46 0x230c467886f110a))) (q (q (w 0x8f40e58815118a 0x164406280810196 0x32e2cd85950b3a 0x8f63df8d550685) (w 0x32e01585bb0195 0x203c3e583591491 0x202c411818d101a 0x33ba148c823181a)) (q (w 0x225c3eb82958746 0xa66437870f110a 0x16442ce8291119e 0x16ec06280cb0102) (w 0x2dc015859b0b2a 0x32e0158c8503ae 0x101a150c1d7016d 0xb04041807f007a)))) (q (q (q (w 0x1e9a01ec6f70e02 0xe8c01e87a10de6 0xd5c4af403d912e 0xadc4f0825501c6) (w 0x166c1138235187e 0x13242c8859d0b2a 0x157445588d31132 0x16542cd803d18aa)) (q (w 0xff42cd88850b22 0xf62cd88cf0b76 0x205203fc2c902f9 0x23142cd859d007a) (w 0xf62c8859b0542 0x5f640782d30f5d 0xf406542358c66 0xac64280c50102))) (q (q (w 0x20c0cb85fa807b 0xf441ee87210dce 0x1a2c347848f0736 0x934259807f106e) (w 0x18c4118840706ae 0x1ec1aa896f06a6 0x75c2ca859b0d2a 0x8dc11082070b8e)) (q (w 0x16742c8803d0056 0x1ee01e8695041e 0x1f5c0ed88fb1765 0x16542ce807b10de) (w 0x1fe2cd88970b36 0x2062bd85070ced 0x3074062c6950bca 0xf403f84070197)))))) (q (q (q (q (q (w 0x32c016407f846e 0x8dc01e859100fe 0x4fc1b4828c80ff 0x16542cd8adb112e) (w 0x16742f2807106ae 0x87406286f10106 0x2844318807f0b8e 0x1a5401e857b0a0e)) (q (w 0x242435b40cb8056 0x65c1ee8896832f 0x16dc06584830736 0x18fc03883fd06ae) (w 0x15ec2838a110c62 0x1fc062859b0d2a 0xf410e85e5194a 0xcc2065c02b046e))) (q (q (w 0x65e650839704aa 0xe6c1e18ce700a1 0x69c3fb813f032e 0x23e43b8897f0826) (w 0x2ecc08487210e46 0x2054461886f0fae 0x231444b81d70b2a 0x101c2cd859d0b22)) (q (w 0x164403f80cb005a 0x1ec11b802b0b6e 0x1fe01e831900f7 0xb641038c4f16dd) (w 0x17943238c248197 0x65e03d803d0d2a 0x35cc0e88d2f0c55 0x9041f6839b07a6)))) (q (q (q (w 0x141c31f85db042a 0x2c041bb86710a3e 0x6c410388cf0bca 0x164434a8407118a) (w 0x166c40a859b0b2a 0xac01e80cb00fe 0x1fe0cb807b0b3a 0xedc4d38ac7119d)) (q (w 0x18fc31887970736 0xddc338851f018a 0x81c34a85e51602 0x1ec0cb807f118a) (w 0x16542c8802b007a 0xae01585bb0b36 0x1a54514813d09d5 0x226a01ec02b03ae))) (q (q (w 0xf4467407b852a 0x192c015407f8b36 0x14dc5ad8620818b 0x268c510828503a2) (w 0x147c2ae8d7f0eba 0xfb416085530bbe 0x1a5424385010642 0x95c03f80c506e2)) (q (w 0x230c015859b0b22 0x260203fc59b0b2a 0xac062807f06de 0xac26c8a4a80ff) (w 0xac1b98980818b 0x1c12065c02b0c96 0x1d242c08cfb0342 0xf740ea872111f2))))) (q (q (q (q (w 0x14043398357064e 0x167434a863b098a 0x192c06280cb01ae 0x165401e89a70056) (w 0x1404510413d8b22 0x4f418f8673050a 0x192c06582570d2a 0x165401e89a70056)) (q (w 0xebc448413d8b22 0x7520cbc1570fde 0x4f41cd819705f2 0x31401e859d0b2a) (w 0x296a062c02b0c96 0x218c50b84c50a3e 0x1f4c3f888a50212 0x31432588691132))) (q (q (w 0x1a5406580d7007a 0x1fc12b802b0b2a 0x3163278c28807b 0x166c46789810531) (w 0x31403f859d0b2a 0xc9434a81d7007a 0x32e015831f05f2 0x32c4c087c10521)) (q (w 0x165419282f9063e 0x3142ce807f0b22 0x1a540eb802b007a 0x4f667388c28197) (w 0x1d4443787370fad 0x2d2426288c30a82 0xdcc1ca813f027a 0x2d24280864b0ce6)))) (q (q (q (w 0x31406588150776 0x95c01e869503ae 0x166c2ca859d0056 0xa6468186728343) (w 0x83431d8501119e 0x75c06280cb102a 0xac03f803d0d2a 0x6842cd85950b3a)) (q (w 0x2c8a01ec02b0c96 0xac01e86950a02 0xae015803d14fa 0x186a01ec27f057d) (w 0xe8c06d407f809a 0x17d41a685fc8197 0x6862dd8a6701b7 0x36c3258a6f1785))) (q (q (w 0x75613887e083a3 0x14820ebc02b07c9 0x33943f741db80ca 0x83e66c8887028e) (w 0x2842118c5210bf1 0xe8444b42378c8e 0x96c46542578fee 0xa16113840684ff)) (q (w 0xa363ec83591131 0x1622148c2c90c39 0x24ac0e984a100ca 0xa664f380b4852b) (w 0x34b4156833d10e5 0x226c0fe81850362 0x34a435886e90dd6 0x1fec40c82cb010e)))))))) (q (q (q (q (q (w 0x12bc48c42a191c6 0x1f02151c087028a 0x203c60682d58362 0x32cc411828716ba) (w 0x1b1a151c0b90546 0x1d415681ab1856 0x24644b886ef009e 0x1d8c3028603017e)) (q (w 0x25141658b5d010e 0x1f9440287f30fce 0x2e415082a31ab2 0x23e43ab8ae88547) (w 0x181a16cc0871a52 0x252414185650872 0xb2c27187410c3e 0x1d5c16c88bf095e))) (q (q (w 0x23e40fe89a3030a 0x51469486e90dd6 0xb544074145810e 0x12bc3538c59103e) (w 0x32cc41183a70ad2 0x1b0a0a2c0b9028a 0x30401180290296 0x260c15681ab0352)) (q (w 0xb2c4b886ef0d9e 0x7dc2f04023810e 0x34343b68cf3047e 0x1e243a0861f0872) (w 0xb2c04380230ec6 0x20143f987fd0fce 0xa8c0a28d590fca 0x302011c0b90542)))) (q (q (q (w 0x10e436686f90256 0xab44b38b7d0e16 0x1d12014c0870596 0x187c3c486cf1306) (w 0x3434362876d19e6 0x24e430f40c19a1e 0x1fb2095c4390876 0x6ac3f883410362)) (q (w 0x1d043b186ef00a6 0x1f9c3fe87f30182 0x30616580870256 0x2b243a085630051) (w 0xab4385891303f2 0xb2c3fe87f30182 0x97c3634029810e 0x13c4b880750556))) (q (q (w 0x1d8c30286010c06 0x25145ae80bf1232 0x201416580870052 0xa605c8d590fca) (w 0x8dc67e832701ed 0x13e34c8ca1131e 0x1d62d389171259 0x1d0205cc25b07b5)) (q (w 0x36205fc1f90aae 0x195c43440c1886e 0x516134832e81b3 0x5142b68bff112d) (w 0x18c0f7830d163a 0x3645018895113e 0x16740da853d0c46 0x253c39c897a81b3))))) (q (q (q (w 0xe641a28cb683ef 0x20c211bc123113e 0x2fdc2fc878300ca 0x9a41cb82e1053e) (w 0xd4a11fc89f190e 0x167411f812306d6 0x2c6c600835306aa 0x321a11fc94f0246)) (q (w 0xe5c03289ab06d6 0x226450180d91062 0x2c6c1aa8353047e 0x228c2ce894f113e) (w 0x238211fc123042e 0x18c03282371352 0xe6211bc23f129e 0x20c418682fd028a))) (q (q (w 0x227c11f8031046e 0x15d40ce4145929e 0x2fdc27880ff062a 0x184c55a8c670276) (w 0xe241498c011062 0x1e6413b82fd05e6 0x18c06c889917da 0x85c451814503ee)) (q (w 0x225444f8123129e 0x135455a40d98b3a 0x2dc02740ff8b2a 0x17d41ba85fc809f) (w 0x277 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,141299459285046),(1,282282671080314557490545287182),(2,2398346971951317434382),(3,3874194599633979097127),(4,14794586003383372562438),(7,8412526041763293757582),(10,1026919682631073931),(12,1026919682631073939),(14,1053922586415644778),(16,17181712591),(17,76170591488721166876925969),(19,133605562474679),(20,623969538125527468451786096657),(21,1990879),(22,123160269013145),(30,62569069307998211073687698),(31,3416411),(32,133606435078322),(33,1982578),(34,123159329751184),(35,1004403328727646255),(36,133605830910099),(38,138554170261613),(39,139104530170072),(40,14020660531782042222652),(41,8782530966338704686193726175043598),(44,4612167947572344217617),(55,6161505285384316510222),(56,139104530268376),(57,1292601819042373720),(58,58639654196540239965069372),(61,4543735157975533664551676160458777),(63,13577938674013013082160),(64,9445777923460736344233),(74,96768768483463),(87,927828394523099279),(88,4503205015900996322278172613755014),(89,102816619585687),(90,133605495619790),(91,139104530170029),(92,37782879758955350617096239),(93,67103057766500568564744331),(94,8634076146574324023435),(95,235860076011537),(96,136128400686889749762659555718424179056646),(97,130872972157190267312922638),(98,9445872510050443370653),(100,1157527920853803159),(101,4612172457769041354800),(106,73148572375853143183253654),(107,1826846),(108,7084391998050771615808),(109,1058470170803470504),(110,120410416005267),(112,96768768565387),(113,58639654561377445085495434),(123,9335147001362890719400),(124,127556637876399),(125,100617059385486),(126,139104530219218),(127,133605360787591),(134,1139539912234213546),(148,1089984920418369675),(149,3283880773225885605902),(150,17181663439),(151,77380550618754950318416011),(154,9298167922280885215325),(155,1049458016698892305),(157,71032730740451889146880014),(158,1135026966690013277),(160,1058466323519627465),(161,1012654900665982928595003260938),(165,117570471193471488694116358),(167,517286689366230118061172669833153459150879),(170,824254950485975175),(171,1134992872366907451),(175,927844338112880774),(176,8966117539901095518355),(190,864777999537807390),(192,3121473),(193,990912328102273183),(194,3481903),(195,175934276116527),(196,1900739),(197,981897978933895195),(198,9298167939323516395550),(199,15168036999),(203,1135009371148263485),(204,7158178969948368552070),(205,11806925119050203234352),(208,9445827469655854891188),(209,16376406200),(210,76473524235190092762087592),(216,1581239),(217,85222285762590),(219,14966800442),(221,8965964399369407094918),(222,1982519),(224,14899871939),(225,1597606),(226,117269494144196338226946082),(227,999886538786627726),(228,842269349196906635),(231,4611978784841981575194),(232,9445827469656525979816),(233,13960339658),(234,71031476240308272547283083),(235,133604555808915),(236,896344759403255067514730143791),(237,995415378242396303),(238,842268247806033966),(244,8191286721063968555152),(245,23757471843),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(250,2072783),(252,3514721),(253,292764765259087886),(254,3416379),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(261,6752319077328457351318),(263,8043618172539943247899),(264,111230473617506906587922479),(265,8966095014753717239958),(269,932341891634372743),(271,68915671629080378624761991),(278,819750800968704134),(279,102816686727334),(280,71335294322393143039049866),(281,12765709902292852555850),(282,5111707020012651614580096153288734),(284,102266997989527),(286,5111721883151878889546913189068816),(296,97318390079534),(299,927847086824071227),(302,15570690183),(314,837765199746654346),(316,911156512899798751023703883810),(317,1053944579064422538),(319,1053955566462165035),(320,14315123807345938333762),(322,12282290222),(323,4612122915974116933661),(324,842270997189091467),(325,3357676757270472679438),(326,8043645190834743615543),(328,1657384041869484079),(330,8191327260609655390402),(332,1094496219311980698),(334,15238145640646872678442),(339,129357461045743320324849679),(346,999917877820973194),(348,972891331985793162),(353,122105197422654854925770786),(354,102816485294234),(366,1711489367120257131),(369,96768432914478),(370,1135036313881763979),(371,129361814882671981582589978),(374,11585073225236054728730),(376,8191178614880360054919),(386,837769598330101906),(387,1089971177462849682),(388,1089973376486105234),(389,104580127104908852632109115),(390,102816686727315),(391,851275998561624129),(395,12215115830),(397,63140865383266934065693321275441217602),(398,8265145753303577247900),(401,70730351783723065270190218),(411,37782510945682611908247581),(412,15975173132048042156074),(419,122059683815566),(424,7018003432872599576236663391862794),(431,999912930488664206),(433,4543690602109528456742335236194318),(436,1135020366264541245),(455,124259780575383),(456,842270998262923325),(472,2515266397298923014271456770277404),(473,309519770017737200168606097422),(476,5571353610007043366938),(482,134156727279763),(491,120411020255379),(492,139104530088114),(493,37781330205429361757511722),(497,2398328957551734079502),(514,70730351788226114403623059),(515,1425454),(516,14497210518),(517,4503237210805494513561964932472890),(518,133605428519114),(524,1094484123408851079),(527,9298140900131283918875),(532,133605159592083),(537,86446239720610822038478870),(538,100617260548231),(542,564567761377750798491456774286),(543,68916852324294334302339214),(545,133606300934298),(546,1008925627570028688),(548,9482720952853525373111),(549,9298140877039728304144),(551,1032515439619671655611281924127),(553,896368328807712184897381171210),(554,1486246156249423882),(559,1094477526070452363),(566,70730351788228314701971594),(567,7084373966059203543104),(568,1053962173398212746),(569,8191340764260302307484),(571,1094496769336090802),(573,100617260703894),(577,73449401725068867697614982),(579,133605159870645),(596,124258102993071),(598,50180385222982426264936842372453842978),(600,8412728724089973891266),(601,8265145753304180457519),(602,1139533313754980521),(605,8929061901823307538601),(606,1008921229187940529),(607,130303873360038),(608,932325396946477086),(615,8670969628123868012742),(622,1089990970819895442),(623,623979815212848661163731550350),(624,14496817287),(627,1094496769738727571),(628,981871590655615111),(630,37782510941179011878084630),(631,1058448728716075162),(639,8265006121920630620221),(657,1360182748199043086),(658,118761148833927),(661,8412728729038447386818),(663,139104530292918),(665,1026940025743884441),(667,123159127916625),(668,123314123386405014953541657),(669,8080610766818475344011),(675,129207784546474),(678,986388934379659398),(682,623989487837070846992120512666),(688,139102717935797),(693,2515266406971510306941989988876316),(694,16242262243),(695,9335079443522806939842),(700,932341340804661275),(701,13288988841),(702,100617126535338),(703,7084382990303170502807),(704,10552519497145680912406),(707,139103925928117),(708,972891331985752198),(709,8191286722711960797323),(711,129207113482447),(721,8670996659618042208395),(722,2398346971950243561486),(726,10552465438556990169102),(727,29319845736440269612998687),(728,4612167954169413992495),(730,8966144560948903051468),(732,9334975834338937225364),(734,116009685147786),(735,1058466323049865370),(738,1134986279256596529),(741,77380587606840682627948712),(742,8966144565347150454934),(756,199027308986435),(758,309517352276805460249215983663),(761,4949509609958751729581581532594205),(765,927828394320977935),(774,999912926259847243),(775,68917110646270859077402798),(776,138554371817644),(778,16913375373),(780,586852495584297529826197651598),(802,35365286459720864111280180),(806,139104530219221),(809,139102717927605),(810,9298140884736309698590),(813,1441187618577653777),(834,8670951612624034693288),(835,68916963058805820781355147),(836,9003105598140916899991),(841,633901773675279393490155708573),(846,8966117537701669822623),(849,873798944634888330),(850,14351864145614343323654),(852,14499438098204019736582),(853,9298217483319410770074),(854,124258706972807),(855,14315123789751604543522),(857,122406174417886809864421391),(858,15089733908562725388294),(860,8191178609932020826246),(861,176478864867376),(862,113259496685702),(863,3547451),(864,1589797059895279630),(868,124806851911818),(869,68916963067817418620002446),(872,3579082729848245289008),(873,8929251052458102587560),(875,14462490561363849658374),(877,3514649),(878,13893189713),(879,37782510941179012280967216),(880,62266579616688071192494214),(881,986401580642427014),(882,68915671624569631903293579),(886,3514655),(887,3547423),(888,68915671633582329186009230),(891,601676641603635984366515388447),(893,133606435012778),(894,869297543829495962),(895,73449401720561968193028230),(897,4746633558526102428419796874936458),(898,8043600154838469697559),(902,12282282137),(903,981897980947972123),(904,133605831188693),(906,3383611),(907,1153055660260917447),(908,129361814882671981649944602),(911,80273610948675),(916,468418346074177584),(917,14647165200672710262850),(920,3318091),(921,6368958896100940945220405467365416),(922,1012654900665982928595003195398),(926,80273610948709),(927,14020088505352482938909),(928,193520556802065),(929,711649014735487006),(931,129206173704365),(932,3383643),(933,3394610782212584628246),(935,3514715),(937,127557241856135),(938,113811198918791),(941,1058449279075868826),(943,3023201),(944,702641815480746012),(947,8412557569709195894923),(949,13577366647034033479697),(951,936862535235395729),(952,3383659),(953,3416427),(954,3481963),(957,68915745429563624255717533),(961,122060287369351),(962,225),(963,10552357352159087607822),(965,91282533294879697443012622),(966,1094496769738457235),(968,129204093018158),(969,1026919683100868776),(970,1441187618846343197),(972,8633918497494601515146),(973,70730351788226114403811475),(974,486432744583692336),(976,940905160060981640721525850171),(977,133605831123122),(980,999913480378237063),(984,105564794388529),(993,8633724777281293246507),(999,309514329630138468605683425297),(1012,194071050715184),(1013,1089990971155439762),(1027,70730351783723615630491846),(1045,819735405792378934),(1047,837749804301860922),(1048,864771402066083904),(1050,1292583126337929242),(1051,9445872510601139028172),(1056,1008886590141939808),(1057,856720400505552597449374777372),(1058,16309305557),(1059,1360122824748253222),(1060,233653469315120),(1061,1134987379708313724),(1063,68916963058801972490772634),(1066,14497210515),(1067,120410483581133),(1068,13892804755),(1069,140751985254553),(1070,194068164837424),(1071,15168299209),(1073,37782289539703984942719001),(1074,140753864417449),(1095,1058470171138973835),(1102,37782510945688660229046298),(1114,8670987639222433071242),(1126,8670969634171181932686),(1130,71334740848004539675189388),(1132,2398324453952106733582),(1138,91268995096625),(1143,133605361385670),(1145,37783211944481458322112560),(1146,1026942225639678146),(1148,3383583),(1150,1058466873409683663),(1151,981872139538481198),(1152,1288079525166702614),(1153,6420237140058287759494),(1155,9482612856018315649166),(1156,3547457),(1157,1053962173465305238),(1158,157784281120816),(1159,8264979067335235330075),(1160,133606435258566),(1161,3383599),(1162,2892063),(1164,3579064711049407315982),(1166,711647912471961630),(1167,16309330130),(1168,129206643695786),(1169,3579064711049407315990),(1171,1581215),(1174,1441258545667907644),(1175,68916963049800271264268430),(1176,8412670175645416308881),(1178,133606502392010),(1181,5111627781571352946620957666295822),(1182,175926222979119),(1183,2482463),(1185,133606502391978),(1186,193520556769297),(1187,1288079525166702606),(1188,11142315338119512449038),(1189,127556637810823),(1190,8965991420966902775942),(1191,100615985512590),(1192,7158165463546727645322),(1194,1288059732078305294),(1195,127556637876270),(1196,1153060609203740843),(1197,37781330209935160945033242),(1198,1445688469694595114),(1200,1153040264145051814),(1201,914316493377454108),(1202,122060556427459),(1203,1771099121151404851214),(1204,133606435135701),(1205,1139533315029967005),(1206,8265006137867442045084),(1207,1094477526070509718),(1208,3547439),(1210,127558516924591),(1211,100617260753046),(1214,842269899086766219),(1215,3416445),(1218,932347939015483531),(1219,932341891634380959),(1220,8412647653798115942534),(1221,115462613680263),(1222,8191286724913870004363),(1223,139104530137272),(1224,2097377),(1225,103366643826827),(1226,8191142586083341156491),(1227,14899765398),(1228,990912328639144095),(1229,13356236864),(1230,93469629595694),(1233,3481969),(1234,1103514964244193426),(1235,1135030266030686301),(1237,129206173802669),(1238,123159598211216),(1239,999913480378261639),(1241,2398328957552807952398),(1242,4612208495362153349176),(1243,102816753819802),(1246,1094477526070542490),(1248,11142315338119445266446),(1250,8191291231259122057351),(1251,8633913992245169733770),(1253,2398346977998698528794),(1254,6863008486290155315225),(1256,129207784136843),(1257,1058466322848465038),(1258,129207784038539),(1259,133606435012781),(1260,96218677321870),(1261,67101840096722676924661899),(1263,238046347968526),(1265,8670969627573507727499),(1266,1711436585058926652),(1267,133605361270938),(1268,1657393389530382384),(1269,122059683872910),(1270,7084252354570109820987),(1271,122059884912775),(1272,851282596369686674),(1273,8412715218238961229974),(1274,864790646137094288),(1275,7084401006900703273116),(1276,118760544657558),(1277,139104530301116),(1279,120410415939723),(1282,932356186829086879),(1284,1099011914909311159),(1285,1094496769940324502),(1287,1058466322915647686),(1290,8191291231262276198539),(1292,999919527894032538),(1294,3394610777814538117142),(1295,14027399334),(1296,134156727967954),(1297,13355924648406880313391),(1299,1630371791766306890),(1301,29319845722916825072001049),(1303,68916557171886655438127242),(1304,14094557334),(1305,12765709902292852490266),(1306,999913480378343563),(1307,73450656103665879947215002),(1308,3579082731499056414746),(1309,1139539913509396685),(1310,1094477525197996179),(1311,1022612225890252600466699935773),(1312,133605831123154),(1313,468427693735149616),(1314,101167352160403),(1315,999920078253801619),(1316,4612172457769041354808),(1318,1818817),(1320,116010826260627),(1321,194065882890262),(1322,122060287918215),(1323,999912930286821457),(1324,115462614106247),(1327,122607627501736),(1329,15101296848),(1330,2072798),(1332,1843422),(1333,468427693466714160),(1334,15168102569),(1335,133605830877365),(1336,226513958740060),(1337,3579082731499056414794),(1338,124258706907271),(1339,139104530301148),(1340,94904624852840169098043423),(1341,7158165463545855164550),(1345,133604757119154),(1347,193528878342224),(1348,67707557569799330850922639),(1349,999917876344643719),(1350,468427693466443793),(1354,14497235151),(1355,1049463522311200918),(1356,122059884773511),(1358,1135040712532394186),(1359,7158129430352400441490),(1360,455617246170867498827846647839),(1361,1022419930287661190),(1363,1153060607593250997),(1366,1657393389530579024),(1367,1843407),(1372,1711436585663029340),(1373,8929224050653963911366),(1374,1851593),(1375,58639839069355527435075730),(1376,133605831155925),(1377,122059885043847),(1381,8670969634721742708875),(1382,8670969634721742938251),(1383,1139516821147566234),(1385,1585335794821431325),(1386,122060287426695),(1387,8929066404873044705419),(1388,3579082725447916797974),(1389,76169411027718040785748122),(1390,1058449279075721355),(1391,101167351947411),(1392,6369280803736230665563365718851643),(1394,1657393389329195085),(1395,1094477526137757862),(1397,8412710713539151020189),(1399,141301808414886),(1401,1044959370579132584),(1402,8929061901822569136274),(1403,1089973376687267975),(1404,14899814550),(1406,125358218330254),(1407,125358889861314),(1409,133055538389193),(1410,2097371),(1411,127557845917849),(1412,102815746965565),(1413,1441220604597854264),(1415,1441220604597854256),(1419,1843419),(1420,1026934524561440903),(1421,842273746773524627),(1422,102816619479187),(1423,10588723865274370416666),(1424,626468692314013048385370931338),(1426,9335110969817562456221),(1427,15167774855),(1428,9445872505652396794013),(1430,1022417731935420554),(1431,1135020366264803421),(1432,37782510941183410327478320),(1433,1860037229746470986),(1434,3579082731498653745226),(1436,819750800968704143),(1437,1094498968963309715),(1438,133606435135689),(1439,11806758473773254975535),(1440,9335147001365508333762),(1444,133604757168309),(1446,16309379273),(1447,6715326495144419672203),(1449,15571108047),(1450,7489814993673575350352),(1452,16617317549041412627748213487919570978),(1453,128656685899885),(1455,601709588411321238805166506118),(1456,202325776531504),(1457,13893189774),(1458,124256626532487),(1459,1094478076094660755),(1461,601707171482019217629267410998),(1462,133605830910133),(1464,103366643761299),(1467,626466576841461225469494444186),(1468,1360178899908419598),(1471,1094500068474699926),(1472,120407194755214),(1474,9298023808193931911324),(1476,873796744135131270),(1477,8966135548799832473746),(1478,1026934526239301767),(1479,133605831172274),(1480,8966135553747634798738),(1481,101167352111254),(1482,7158124910807975280774),(1483,7637740263871517638790),(1484,932341891634290827),(1485,1017922379652120710),(1486,1089990970483851399),(1487,138554371711148),(1488,15168299174),(1490,1017927327454445702),(1495,67708037248197291483988110),(1496,1876175),(1497,1441187618577834009),(1498,15570952358),(1500,122060287844502),(1501,5111749119646722314751251215253658),(1504,927843788424183835),(1505,9445831977654804037814),(1507,1058466322915647630),(1508,113262582964271),(1510,134154445988024),(1513,133603012305043),(1517,7158183480145401471149),(1519,864790096045736000),(1520,7084391984856363483200),(1522,133606434980006),(1523,133606435258534),(1524,102816753819818),(1525,101716571013289),(1527,6862977020473640075402),(1528,1139539913509036205),(1529,842269349196808334),(1533,8191178614879823151238),(1534,100617260753031),(1535,124258706989203),(1536,824246152782291087),(1537,1135026963334570077),(1538,114363102011527),(1540,833262699832221838),(1541,1099011912359174291),(1543,792729753027223687),(1546,1026919682631073959),(1548,8670969634721742692491),(1549,9298217465724473000070),(1550,1053944579802652841),(1552,100066162270238),(1555,8191345281055680061597),(1559,810742502202245148),(1560,15168037033),(1561,1026941125657837718),(1564,1157553209621135510),(1565,76170997623361410262450315),(1567,96768768655499),(1568,8929061902373466046630),(1569,114363102257291),(1570,140753864302745),(1571,128104850071694),(1574,842269899086880907),(1577,76170591776981236353024093),(1578,9298212975316300472413),(1581,73146875099735434166681735),(1582,837756402579759239),(1583,4929100957977402469016370397888576),(1587,101167351849095),(1588,1094475325906346131),(1590,932341339932188702),(1591,101167352135855),(1592,8670969634721743102099),(1594,13087727775),(1596,133605361385607),(1597,7600770212331275804806),(1599,1026940026280861838),(1600,5718927562597458444370),(1602,124806650757288),(1603,8412557571359201657000),(1604,1135035763991093344),(1610,105562780344367),(1611,68915671624569631903293594),(1615,1094477526137757831),(1616,139104530170044),(1618,15570616455),(1624,1135036313881682090),(1625,711647909250457630),(1626,101167352135827),(1627,8412557571909225906326),(1630,2097359),(1631,86869069873182),(1633,101167352111263),(1634,8375664084311025746090),(1635,124806986391724),(1637,133605361016971),(1639,846779546028318867),(1640,1026919682631098536),(1641,1826906),(1643,828762948898177171),(1646,139104530268344),(1648,119858982183002),(1649,123157517066336),(1654,175926223011887),(1655,2398346975798534291481),(1661,10552519497145680912398),(1663,13356005718149585920047),(1667,141301741150355),(1668,1157558709595603094),(1669,8191291231262544633995),(1670,122408351372412926619615298),(1671,123315045737123898500644930),(1672,6863017558368784269427),(1674,1657518184167383113),(1676,12766061180315008196639),(1679,1135036313881665675),(1680,1585335794821455889),(1681,96218677100593),(1682,1026919682966642856),(1691,8929061902373466005673),(1693,1734183115005848895502),(1694,932341891634348167),(1695,2398288419657529606161),(1697,96768164479022),(1702,842268248410013742),(1705,4766925872859400083915588722835590),(1706,113259362132049),(1708,702640713217220636),(1715,824254950418858126),(1717,1026934525165486219),(1718,5111746632278970139491206711869454),(1723,9298226495469085237418),(1724,7158178974346951868550),(1725,9298217462428689891503),(1726,101167352119471),(1727,1585335794821455960),(1728,9298140877039728304209),(1730,8929174493463661822102),(1731,58639839069354975732777094),(1732,67706930236360894685839503),(1734,842258351797813276),(1736,71032730817082911062605962),(1738,66497856869826268782346380),(1739,824254949747802251),(1740,113260235005968),(1742,133605830647955),(1744,70729798237272470224715911),(1745,122059751022787),(1746,14899937475),(1748,94908277736063161129214002),(1752,837748699890663473),(1754,133603750527158),(1755,1414215499172503602),(1756,100616723611694),(1757,2097311),(1758,8458388797232750554108603306311706),(1759,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac0a2c4671319 0x175a10bc58903ef 0x2cf421042378cce 0x54c2a2423f92d2) (w 0x9de64a89e884bf 0xa0e163808700a5 0x22d2149c669045d 0x49461c42a188b2)) (q (w 0xa8e3a9822b025a 0x1b2456a82131739 0x1ab4115800b0b36 0x3462d42138546) (w 0xb5601789c48547 0xb6644d89450f6d 0x29aa16fc00b1b41 0x4944c542e18592))) (q (q (w 0x3b407485be85e7 0x2f4c33584e6862b 0xb045ed43198d2a 0xf841cd8197080e) (w 0x27aa190c3dd127a 0x84c3b0806100d2 0x1fda192c6950fee 0xe6c002808315fa)) (q (w 0x101c13382c9072e 0x8ac5c98cb70ec2 0x2cc10a87f10ffe 0x1a8417e822f064a) (w 0xe64136830e8167 0x264c11786a10fe2 0x28d43fb42678166 0x4d456c830f894a)))) (q (q (q (w 0x1a54133813f1b1a 0x40c34f87fb0d32 0x1d82133c0b3069e 0xd3c01a8267061a) (w 0x1d2059c22f0166 0x1fd465a8d070a3e 0x1fc40cb869f0ff6 0x314c34c80b30d42)) (q (w 0x294434c869f0d2a 0x38453d407595be 0x33b41608407044a 0xe0c38a872107be) (w 0x1fd41a7835305d6 0x1fbc35087f1032e 0x4fc03a86990166 0x3860708406844b))) (q (q (w 0x99e1ef8ced0582 0x23e40d381230fc9 0x65c3b082670e42 0x1a6405986a10fe2) (w 0x894081813f00ea 0x99c08f8c5c84cf 0x101a08fc0b3044a 0x1d840028225813e)) (q (w 0x854041803105a6 0x6fc1a981b50f5a 0x1a6405981970222 0x1a843f8811f00ea) (w 0x2344a740318d2a 0x44608f80750ec2 0x99e34a8c6705e1 0xc4133811103c5))))) (q (q (q (q (w 0xc634f86a1023e 0x1b7c4008bbb0ff1 0x1eb46ac82d300b2 0x201434f87fb0d2a) (w 0x44635087f10d32 0x18c08880910fed 0x348c203411180ca 0x1fe44d385b11542)) (q (w 0x1dc2fc85551002 0x65c402806d0c2a 0xc43f281110d32 0x1a5434f86a10fe2) (w 0x1b605987ef023e 0x31bc49682eb12b9 0x1fc434c81970fea 0x95405987ef0d42))) (q (q (w 0x1fdc21f87f880ef 0x1dc20382c91542 0x65c3fa87ff00da 0xc43f281110d32) (w 0x1fbc08f86a10fe2 0x2a844b1406d8166 0x1fcc3fe82c90bda 0x1fbc34c8197100a)) (q (w 0x1a843fd87f10166 0x36e401887e50d3e 0x47c088806d00d6 0x1542036c0b30fde) (w 0x1fe43938469017e 0x1645508b0f1002 0x1b43d68d5905a6 0x1fbc34c8197100a)))) (q (q (q (w 0x1fec3f8811f0166 0x1f9434a869f0d42 0x84c3fb40318062 0xc403bc76100db) (w 0x258c2a8403180ea 0x1b7c2d487f90aae 0x7e434f87fb0d2a 0x1a644028b0f0e4e)) (q (w 0xdfc62e86a10fe2 0x210a03ac5e7033e 0x127c5e3844d134e 0x12946ac87f7012e) (w 0x1a7c3fd869500ea 0x1c843a4819f06fe 0x1fc434c8805161e 0x13540de40758d42))) (q (q (w 0x20044f28c0318a6 0x1fec34a8c5d00ea 0xdfc01887ed0d3e 0x1c8c4bf819f0746) (w 0x1fc434c8805161e 0x136457040758d42 0x155c60181bd0c7e 0x1a5430089e50cfe)) (q (w 0x25fc39087150746 0x291a04bcb0f0e46 0x1a54059c55712c6 0x34240de40bf8a7a) (w 0x1b4428f87f7062a 0x25c40083a3017e 0x1a843f880310fda 0x1a6434f87fb100a)))))) (q (q (q (q (q (w 0x1bdc1768802812f 0x1d8404b87f9041e 0x2c3c390871500ea 0xc43f6869f0ff6) (w 0x1a6440283a306fe 0x1d60cf86a10fe2 0x1ba4585833b0b01 0x195c401844f0e46)) (q (w 0x1fb434f87fb0ff2 0x20141d1837f0062 0x25e35087f10d32 0x1f2408785351a11) (w 0xe8c01887ed19de 0x1a843f88699100a 0x110c33a40bf812e 0x28642c684f709fa))) (q (q (w 0x136c05f813f0a9e 0x25c34c869f0d2a 0x2fe0de87ec812f 0x1d8204bc0970062) (w 0x101c3d68097012a 0x1d416082c905a6 0x71a03ac6a10fe2 0x1c541c28097827e)) (q (w 0x1f241ac83dd0e42 0x95404a8761037e 0x101c3d680990576 0x1a5416082c905a6) (w 0x20141d180310fda 0x1f9435087f10d32 0x25c0e7410f80ea 0x201434a82bb04aa)))) (q (q (q (w 0x25e35087f10d32 0x200c26c82fb1505 0x30bc088c7ed0cae 0x26404b82d705b6) (w 0x122457f40978062 0x200c4a184290df6 0xf6c32b880104aa 0x1ff43fa87ff0bda)) (q (w 0x1fe208fc7ed0fe6 0x1dac69087410166 0x47c20380970f5a 0xc434f87fb0d2a) (w 0x1c9c0fc87251346 0x1fc434c8805161e 0x1ffc5c640978d42 0x16ec11b40b38fee))) (q (q (w 0x200c218812115aa 0x101c2f686571002 0x43c04b87610166 0x1fcc3fe80750fca) (w 0x201434f87fb0d2a 0x1fb435087f10d32 0x253456d40758062 0x1a643fa81bd0222)) (q (w 0x25e00687ed0d42 0x2ce03a87ef0062 0x6f431d865d0a2d 0x2cc07780e901e2) (w 0x2ce01887ed0d2a 0x135447789ef15dd 0x2952087c4310d2a 0x10c434a89ef15de))))) (q (q (q (q (w 0x244431a8798823f 0x6f633382371296 0xad45f283230fed 0x1a540bc81bd0f06) (w 0x1d8408f810f0862 0x147c64081bc837f 0x47c26281bf09c2 0x10c408787f9134e)) (q (w 0x1fec34c86571006 0x43e3b087ed0d3e 0x12946ac8c050fed 0x1fbc059810e823f) (w 0x2852018c03100ea 0x1a542528d590856 0x1d6018869f0ff6 0x28420380230051))) (q (q (w 0x26245b1898d0f5a 0x1a6434a87f50ffe 0xc4005869f0ff6 0x131459940238856) (w 0x2bfc2d48a950eae 0x119422d87f9134e 0x1ffc03a8023089a 0x1a7c3fd86990fea)) (q (w 0x135462940238062 0x1fda014c6951806 0xb2417140238046 0x1a5418740318582) (w 0x1fbc4be87ac80eb 0x2c2c16082d3080e 0x1a6440283e1127a 0x8c1ab86a10fe2)))) (q (q (q (w 0x12946858d588167 0x1c9c0fc85a90fee 0x1a7c3fd86950166 0x90c6c486f0837b) (w 0x1a7c3ff8c2f06f6 0x43a0dfc0230d42 0x44408741c782d2 0x1fda088c02306c2)) (q (w 0x1a841be82490436 0x295c3fb420f8046 0xc8439381f90b52 0x1b4107837b185e) (w 0x1fec34c86950fea 0x44401183570fe2 0x83e0de86a10d3e 0x25fc10dc9e51001))) (q (q (w 0x333c391839b1356 0x1a6440287f50642 0x1a8401183570fe2 0x99e0de820f0ec2) (w 0x30bc605836b017d 0x83c3b0826707aa 0x197c35086990222 0x86a05fc1bd0046)) (q (w 0x2dc41cd83d51356 0x127c04182ab04aa 0x25fc0fc85a9094a 0x1c8439187271226) (w 0x1fec34a893d0fee 0xd5c34c88050d3e 0x1a843f882c90046 0x43a088c0bf080e))))))) (q (q (q (q (q (q (w 0x83e3b0806d80da 0x2ed2088c1bd0222 0x1fdc4898847042a 0x1fb43e48bb30e42) (w 0x2fa41b0837304aa 0x1fc405f84070222 0x2fe01186690d42 0x20c04e82ab080d)) (q (w 0x185c2fc849f04aa 0x17fc3fb84a51ab2 0x279434185a91002 0x1c9c489897f03f2) (w 0x1a541ee87210e46 0xd5c402869f0ff6 0x1a843f881970046 0x200a05fc699017e))) (q (q (w 0x1fb4088c2ed081a 0xe0c17581ad086a 0x1fbc1ee87210e2a 0x1a843f88183032e) (w 0x154409f802306ae 0x1a646018a470ec2 0x2fc2ab869f0ff6 0x291c03b41838d2a)) (q (w 0x1a7c3fd86991806 0x43c05f85570d2a 0x1544523818302ee 0x1a7c3fd86991806) (w 0x5de05f85570d2a 0x1b6429c81110215 0x9406f80090d6a 0x6a40d383830b56)))) (q (q (q (w 0x1c9c47c871503f2 0x65c3f780b30e42 0x5bc0ba80750fca 0x1fcc3f387fd0096) (w 0x20142b386a10fe2 0x1a646018551027e 0x155c34a869f0ff6 0x2952004c177017e)) (q (w 0x19ac34a84e90a96 0x227203ac0090046 0x1d840b987f9134e 0x201434f87fb00ea) (w 0x24034844d0d32 0x3a4078851680eb 0x2fe011866b0d2a 0x1d405f811f0ec1))) (q (q (w 0x2434f87fb00d2 0x2c006806c80eb 0x30bc0418c0880db 0xc840d482c1080e) (w 0x242437783e1127a 0x1a843f886990fea 0x25a05fc02306ae 0x1fdc232876105fa)) (q (w 0x2fc3a88a330ff2 0x1d44db8adb00da 0x201434f87fb0fca 0x113401186a10d32) (w 0x11943fb406d8012 0x6d406480eb021e 0x1d60b880090d2a 0x258c04d876b0f59))))) (q (q (q (q (w 0x5c456d80750fee 0x1d244d18a330ff2 0x1a7c3fd87210e4a 0x1a843f88699100a) (w 0x101a03ac009089a 0x1d449e8321037e 0x1a843f886990fea 0x1d6036802306ae)) (q (w 0x26dc1b08069038d 0x24011806d00ea 0x2b6c3358d0680db 0x1b409f89b70d32) (w 0x15fa03ac6a10046 0xe5c0da83d50192 0x1d4107806b00ca 0x1a6456d80090d2a))) (q (q (w 0x8c036813f136e 0x2ed43fb40758d42 0x81c0058669045a 0x1ac1cb83d517e6) (w 0x1b409f8065136e 0x1a6435080230012 0x8c350869f12da 0xbf403b407580ea)) (q (w 0x4fc4db869915b6 0x1d4350802300da 0x47c01485a880ef 0x341c3b083070053) (w 0x1a7c3fd872703f2 0x26dc34c8adb0cd6 0x1a84011806d027e 0x1d8205fc07700ea)))) (q (q (q (w 0x30bc3d68c0f012e 0xc8416082d3080e 0x1dc05f83e1127a 0x1b409f89b700ea) (w 0x1a843f886990fea 0x200a036c02306ae 0xbb42a4854b15c2 0x197c34a813f02f6)) (q (w 0x1fc40cb80090046 0x1a6403687ef0d42 0x1a7c01487fa80eb 0x65c1ee872703f2) (w 0x1a843f8806d0d32 0x1e32014c02306ae 0xa203bc695078a 0x200c03b876100ea))) (q (q (w 0x1c54335865f0cae 0x1a640cb83dd0e42 0xd5c35087f100da 0x1d82014c7ed0046) (w 0xa43fb821310aa 0x86a011c0230cd6 0x20142328467134e 0x2cc391897f0fee)) (q (w 0x2403681970046 0x1a7c34c86a10fe2 0x8e10489f48013 0x203a014cd770bed) (w 0x5c45c8406d80b2 0x1d65bf85cd02d6 0x2e2a03bc09b15f9 0x1a5a04bcb9b0a22)))))) (q (q (q (q (q (w 0x1974510409b8056 0x298c29b40b38d2e 0x1a646dd40bf894a 0x10c0158a688193) (w 0x42e1d18b1e81bf 0x240419f833b12b5 0x2c62087c3a30216 0x2e845d28b39006a)) (q (w 0x47e1af84208223 0x3f431c84d913e1 0x119c60d41778c8e 0x60e084890082f7) (w 0x232a0d6c11b1461 0x1a8404d41bd83b2 0x1f2204dc6570086 0xa341ac83830292))) (q (q (w 0x242435f83dd066a 0x225c2d381570ec6 0x147c0648149934e 0x6fe04d85350a5a) (w 0x2840f984d90359 0x6b62e38c7f014e 0x48408d816f03e5 0xac26a80751432)) (q (w 0x27c46ca40758b8e 0x19746dd416f860a 0x56c0b785050c76 0x46c09081f300f2) (w 0x2bfc03a81bf016a 0x149c0d683fd0b8e 0xccc1bf86570086 0x1d5c3b881bc80f3)))) (q (q (q (w 0x21220dec5370b56 0x16ac53b875d0bfe 0x6e429b8c95037a 0xac0ad8995080e) (w 0x16dc04d852d0a3e 0x1d405a81bf0b76 0x6b41fe85c715fe 0x195c02183330a4e)) (q (w 0x199c12e41c780f2 0x6e40de41d99b76 0x3240ec8407037b 0x16dc296851f03e6) (w 0x149c0d681c7037e 0x171c57f80750b76 0xccc32b804307fa 0x14b428f81bc83b3))) (q (q (w 0x1d40df85bb0b6e 0x6b41fe85c715fe 0x195c02183330a4e 0x32543f485aa837b) (w 0x29dc2ff81b90a6e 0x26c296851f037a 0x2bfc03a81bf016a 0x149c0d683fd0b8e)) (q (w 0x1d632b80430666 0x1f5c44b865b0f75 0x14dc2d587631212 0x1d420389c70132) (w 0x76426c851d0baa 0x16ec0d68079038e 0xdfc32b80430056 0x149c29a852d0a3e))))) (q (q (q (q (w 0x17141f040758136 0x1643d540799616 0x1e41ac87e30fbe 0x2e040ac814880f3) (w 0x14d4296851f036a 0x1d407e802b0136 0x10c26c811b1462 0x1e444b41bd8cae)) (q (w 0x14dc2d587631212 0x28c40de8099037f 0x136408d80b301fa 0x147c32b80430056) (w 0x1d404d85350a5a 0x2ec40558c7e837b 0x2cc2818236838f 0x32820ecc02b0d2e))) (q (q (w 0x6e40df417782ee 0x2d40ec81770292 0x10c0de8b91038e 0x14b428f837f0cae) (w 0x26c19985270a6a 0x17b441841bd80ea 0x212c39e871f003a 0x147c0dc8148837f)) (q (w 0x52604d85350a5a 0x5ac48f811b1865 0x183a103c4d51722 0x5dc0a4420f9762) (w 0x149c0de820f016a 0xdfc03a82070056 0x52619986570086 0x1e445282771141)))) (q (q (q (w 0x1d7448489a303b2 0x52429b85ab0ec6 0x81c10780b502ee 0x26c03a81bd080e) (w 0xdfc32b80430056 0x149c29a852d0a3e 0x83c46240758666 0x195c02185270056)) (q (w 0x1e6199852d00ea 0x149c03c81c71189 0x231203cc0750a5a 0x10c03c8527035a) (w 0x1d603a852d0cae 0x14bc2dd8d1f1835 0x2314215835e80f3 0x52601588dd0842))) (q (q (w 0x47e2158bb1023d 0x1afc12a87331615 0xb3416880311212 0x4f402880cb0f4e) (w 0x10a403c8601118e 0xac03a8da509c2 0xe8c19986570086 0x52446786a1112e)) (q (w 0x211404f811f0d3e 0xac03a8da5157a 0x10c199837f040e 0x27c08f88cb0cae) (w 0xac6d284e100f2 0x1d42148845157a 0x32e19986570086 0x10a406585890d79)))))))) (q (q (q (q (q (q (q (w 0xac03a8da509c2 0x47a065c6570086 0x5260158a95099a 0x1452065c0cb1b75) (w 0x1a2433a41778e2e 0x125416d8044837b 0x19243258421001e 0x17c05a8611037a)) (q (w 0xafc665826300d6 0x109c2ea85cf187e 0x299428b8515152a 0x276a0e3c5c70056) (w 0x76604f85d50a22 0x28fc4bf87a111b5 0xe843ca87210e46 0x6744d38009112e))) (q (q (w 0x1ac02f8b990532 0xd5c26a82b100ce 0xdf419483270bb6 0x30740ec851b0226) (w 0x71c31786750d42 0x7cc04f8dbb0d3e 0x3694270842900f2 0xac53280cb06fe)) (q (w 0x1d432b80430666 0x55c2f988c280cf 0xd5c0688c43112e 0x6e400484d5134e) (w 0x83403382bb05d2 0x76428d811306fa 0x18bc33a8c1d0d42 0xdfc04f869f038e)))) (q (q (q (w 0x13840f98da500f2 0x29940658dbb0852 0x195c02180750056 0x235417440678666) (w 0x98c035805f0c22 0x108461f82bf016a 0x15ec2f185d10292 0x135426681d900ce)) (q (w 0x36ec34f86a1038e 0x32c2e381f3013e 0x36941bf807914ca 0x1d421484e10056) (w 0x19e19986570086 0x6ac0d380850295 0xa46588d7a80eb 0x1b043a0407984de))) (q (q (w 0x168c6c840858596 0x34634a8aa68197 0xc8a0a5c31f12ed 0x14e20abc4a300d6) (w 0x89c58d41c78e6a 0x81e14b8cc483b3 0x3660d88be101b1 0xadc63782070725)) (q (w 0xf444b4207844e 0x9bc113889505fa 0x2744418421b8362 0x13bc10380e902aa) (w 0x6c4137821b12ee 0x6c43a382e882ab 0x31bc5f58227056e 0x20c407d8065011e))))) (q (q (q (q (w 0x81e4bb811d0362 0x9c444a822701c5 0x81e5fe81b1040e 0xadc5b2824f18bd) (w 0x86e11381b11afa 0x34945ef829b1285 0x16ec17b821b0496 0x89c0d8889f17ce)) (q (w 0x7545c4421b840e 0xbd418f8af518ce 0x89c44f88950f26 0x6c40aa821b040e) (w 0x173c3368518849f 0x3cc518889684c7 0x83462083090472 0x81c11380fb049e))) (q (q (w 0x55410d84bb0362 0xbd42378af48473 0x12ec11c82711a4a 0x55411381b1113e) (w 0x1e4a0aac21b040e 0xadc18f826506d6 0x227c10381551afa 0x5560d88851044e)) (q (w 0x15b41138ba1112d 0x5560d8885102aa 0x2a405181d71061 0x225c0aa81b110a2) (w 0x266c07c42078362 0x3ec14782e90496 0x21441138207057a 0xd8463740f98362)))) (q (q (q (w 0xb6c5ef815505ee 0x3e40d8885105ae 0x20c418080e2840f 0x81c15b8c3f012a) (w 0x2144113815501f2 0x20c2071c1b1112a 0x3e60d88125023a 0x4b6096865f0c75)) (q (w 0x9542a882dd072d 0x180451385eb089a 0x81e215829482ab 0xa0210dcbe50085) (w 0x1dba11cc5590ab6 0x93e49884210846 0x15d42b88aff0b69 0x9be5c7804284cf))) (q (q (w 0x10a13bc44f0085 0xf6402142818c7a 0xa3e05a8a76851b 0x10a14dcaff0ac1) (w 0xda402842b1947a 0xb3625980e28577 0x208c3d7806d1019 0x54c1d1838280db)) (q (w 0xb761dd8c8485a3 0x10a171c3a30765 0x188c18442ed89aa 0xbd617c804285e3) (w 0x10a17bc2fb0085 0x18e402142f98c96 0xc1631d804285f7 0x10a183c5bb0085)))))) (q (q (q (q (q (w 0x188c2b64309929a 0xc563188042861f 0x10a190c6350085 0x188c26e43258c5e) (w 0xca63238042864f 0x10a195c4cd0085 0x136c021432f89a6 0xcfe26c80428663)) (q (w 0x10a17fc2ff0085 0xc0c02143438c92 0xc0618080428607 0x10a1a6c9e70085) (w 0x25bc021436594ee 0xdbe3118aba86cf 0x10a1b8c64d0085 0x1c4402143739222))) (q (q (w 0xdde3d1804286eb 0x10a1bcc8450085 0x24d4021437b969a 0xe5647780428713) (w 0x10a1d3c62315ed 0x139c02143af9682 0xed656080428767 0x10a1dbc6231605)) (q (w 0x2e44021416182c2 0xf163118af48787 0x10a1e3cbc30085 0x2db402143c9953a) (w 0xf463118ad68797 0x10a1e9cb6b0085 0x302c02143d996ce 0xf7663c804287b7)))) (q (q (q (w 0x10a1f2cc9f0085 0x2b9c02143e99412 0x104e4fd804287db 0x10a20eccdd0085) (w 0x2e2c02144239692 0x10d622180428853 0x10a21bcb7f0085 0x29bc02144398892)) (q (w 0x10fe4c780428877 0x10a221c52f0085 0x188c36944498df6 0x11464eb8042889f) (w 0x10a235c6231a6d 0x188c6c2446f9676 0x12063118b9c88fb 0x10a22fc45f0085))) (q (q (w 0x2d402144859b3a 0x120e2418042816b 0x10a206c40d0085 0x16d40214489946e) (w 0x12ce6da80428917 0x10a25dcb5f0085 0x188c06a44c9937a 0x11de23b804281ab)) (q (w 0x10a07ec0fd0085 0x121c021407180e2 0x133637f8042890f 0x10a268cbe70085) (w 0x6ec0214027804e 0x134e31187ea8377 0x4a226ac69d0085 0x188c4d241298c46))))) (q (q (q (q (w 0x106620c804289b3 0x10a26dca410085 0x3dc02140b7816e 0xa6614c804281ef) (w 0x10a0d0c1a10085 0x69402140c5818a 0xae0158042834b 0x10a0ebc1d70085)) (q (w 0x74402140498092 0x8fe11f804283a3 0x10a0d6c1ad0085 0x188c1514097812e) (w 0x6f60de80428547 0x10a0a4c1490085 0x282c021404f809e 0xc6618c804289bb))) (q (q (w 0x10a059c0b30085 0x3fc02144e398d2 0x4b6096804281ff 0x10a020c0410085) (w 0xa3c021426784ce 0xa3e3d885228087 0x221c46b825b108d 0x210408c8b9289cf)) (q (w 0x62274c0a5013e 0x2c6c1b5836117de 0x89c08c801306a6 0x19ac34b44eb91ba) (w 0x25dc079859d0a2e 0x13a627584e90232 0xba406684310075 0x334623825c819b)))) (q (q (q (w 0x48415f82bd04c2 0x36ea066c229014a 0x33411482bd07d6 0x6641cb40cd814a) (w 0x29941ea43eb87b2 0x8140ae89270b3a 0x5a40b680cd0406 0x5a40cc81f10726)) (q (w 0x36920aec16d019a 0x7cc2ce8697046e 0xfdc0b680cd02d2 0x16745fd415d82ba) (w 0x11b6176846c89d7 0x13ec0ca832d0201 0xcfc28b80f50272 0x167408d830307b2))) (q (q (w 0x3d45cb86bc81eb 0x3d60ae80cd0cae 0xe62080c4eb1055 0xc5c17e8b1b0566) (w 0x3d4080811b036a 0x3360ae80cd0b3a 0x249c62689d905d1 0x5741cb83bf0372)) (q (w 0x137c066826d013e 0xe5c1cc809f124e 0x3240ae80cd04da 0x5ac26b8c32813f) (w 0x3360ad89948193 0x2d8c5cb806b130d 0x247430e40f58156 0x139c20341399032))))))) (q (q (q (q (q (q (w 0x8540d882271132 0x65613c861c82bb 0x21ba13cc4ab16b1 0xc0e35086970b36) (w 0xcb6436887715fd 0x17e203cc30700f1 0xb2435d43d98bfe 0x3ac21b44df99da)) (q (w 0x3ae1e1826f090a 0x2b4a07ec2ed01f9 0x202c07e887d14a6 0x153c4cc87ed027e) (w 0xac28e8103184e 0x14b4439851f05da 0x3f643b80eb072a 0x21b450c8aff0915))) (q (q (w 0xf0e43b82ed0056 0x69c081898b10dd 0x1d5c0b888f91016 0xf4c1ee851f0b4e) (w 0xbb41e1813f02ea 0xdd42ab887701d6 0xf4c1ee852d10e6 0x139e43b80eb02ea)) (q (w 0xf0e27383750785 0x5d41e9842d10dd 0x3ac1e1854f01fa 0x3f6176802b10ee) (w 0xf0e176802b1531 0x248c25287a910dd 0x484405878510e6 0xf7428f83c30206)))) (q (q (q (w 0xbb42a7813f01fe 0x115c43743c38056 0xc1422084f90842 0x3a4077851d09ba) (w 0x153c03483c31056 0xac43b886d081a 0x46c3c343c385da 0x119421b81f30206)) (q (w 0x1d8c37780fd0a92 0x21dc29588730b4e 0xf0c2ab851f10da 0xf4e07f808310de) (w 0x6a40f9816b1015 0xf4c1a6813f146a 0xac365808301fe 0x1d8c37788f501fa))) (q (q (w 0x21dc29588730b4e 0xf0c2ab851f10da 0xbb454a40fd90de 0xc3a07ec86f01fa) (w 0x24c4107842b099e 0x2de45da40ff8836 0xb2c3b185df12e2 0x20c3d98945151a)) (q (w 0x147c2cd8c7f01fe 0x14b4439887710da 0x21bc426832d0836 0x21bc04e8c7e81ff) (w 0x14b443b830303c2 0x14d407f832d0836 0x22920b5c31701ff 0x101a181c19713da))))) (q (q (q (q (w 0x2d4c464432d92ea 0xa8a1e1c5c90b8e 0x14d406a42a3824a 0x356016811706da) (w 0x166c1fd84b1040d 0x81a1b6c3c30a0a 0xd5c0d143d38b36 0x177c34f866e885b)) (q (w 0x12e40be842d0e52 0xdb427a83d3094a 0x14140d8880f07f6 0x177c0c68a4286db) (w 0x19cc33a86990062 0x2624094806b0692 0x81c25284c30122 0x2064292859b101e))) (q (q (w 0x4a2018c3c30362 0xc21e9c6730692 0x106c265832b09ea 0x14943a1836d082e) (w 0xc61fd850501da 0x45c0d8836d03c1 0x166c4988206882f 0x111c038442d8786)) (q (w 0x247403682070883 0xc9c40f84c9085a 0x119c03580690842 0x20642cd845b08ca) (w 0x1d0c01881b106da 0xfec07685050a4a 0x24c424e406d8786 0x1b420b83278122)))) (q (q (q (w 0x149428887430062 0xf0c07683fb0a0a 0x2d8c04885888063 0x1b6282852507f6) (w 0x80435182e9056d 0xfec05185bd03de 0x141429281b101da 0x268c5b08bb486db)) (q (w 0x6ac4b386eb042a 0x20c0818207094a 0xdb42038c950a0a 0xfec018806d0362) (w 0xb041f1406d8b36 0x2b453d82b706ae 0xdb62de81ef1062 0x20d2036c06d16c5))) (q (q (w 0x1ed421983e382a6 0x68c4d644178f7a 0xdbc26c81290692 0x21c145887f004e) (w 0x113426287b71132 0x12840d8858908ca 0xfec07680310b36 0x21e03685050a4a)) (q (w 0x4a60948a1f0291 0xd2c69f8399082d 0x1a40438129042a 0xfec2c4846500d6) (w 0x1b4250844d098a 0x40c01885050a4a 0xf8c48040878b36 0x2e5403580fa8347)))))) (q (q (q (q (q (w 0x3b4282852507f6 0x21e0368087080e 0x21c041806506d9 0x6c407683fb0206) (w 0x1b428285250062 0xdb61fd8588810f 0x12821f1c5050a4a 0x14142cd83fb0252)) (q (w 0xf8c04380910692 0x14141fd812887c7 0x107c2ae8888882f 0x5740d381a30a7e) (w 0x1dfc4b886ef0e92 0x1a641cc82110f12 0x2d4c20383d30bbe 0x40c20b834b01f6))) (q (q (w 0x129428281b1098a 0x24c4195830f09ea 0xc41fd84a10972 0x21c048844d0b36) (w 0x1a4035846708ca 0xf8c53d83c300da 0x3b41fd85050a4a 0x1b61e183268063)) (q (w 0x21fa018c5110061 0x2d52043c303032e 0xdc16a84a3094a 0x2e6a01bc55d005e) (w 0x4542cd8217060e 0x1444282803107f6 0x144401a821a82bb 0x3b4018815d024e)))) (q (q (q (w 0x65e2cd821682bb 0x8462d4874b1111 0xdbc1fd89ad040d 0x1414288815d0b36) (w 0x80c102844e842f 0xc41fd81150402 0x8061e1815d01da 0x338c01b865710f9)) (q (w 0x49c0ae84c519c2 0x166c07680310402 0x2e842f8868a806f 0xbc25180370d32) (w 0x13640188201024e 0x5741b784f301da 0x16f42cd85050a22 0x14442cd821713c6))) (q (q (w 0x6ac6598138806f 0x1d8c3ae86ef1346 0x17fc10a83630b52 0x15442fc8a1f0aae) (w 0x1840318687080e 0x274c0418463028a 0x4e61e18a0f094a 0x4e40f781f30bf9)) (q (w 0x118c507802f1262 0x40c01b84cb13a6 0x14442cd80ed07f6 0x16f45d040378786) (w 0xdc176830f0273 0x5144c6820e828b 0x132c288859b0062 0x51601b82ed061e))))) (q (q (q (q (w 0xc3c0a284650271 0x47a09cc03705da 0xa542de82b9143e 0x166c1fd85110a0a) (w 0x1c41cc8234828b 0x111c5a98321160e 0x2d8c08f806b00d2 0x24c425288190b36)) (q (w 0x5761e183fb0656 0x8b42e882430ce9 0x24ec1c889e48403 0xd944bf86551046) (w 0x187c247848d0f02 0x176c50f85df0842 0x32cc19083250402 0x31b40318407174a))) (q (q (w 0x49c0ae808300c2 0xcac49881450016 0x207c018813901da 0xa542528819006e) (w 0x166c1fd85110a0a 0x5760188c210786 0x195c43881a310cd 0xd41e88ba48407)) (q (w 0x128c22680690406 0xad440389ad0122 0x57401884c50206 0xdbc20d8037061e) (w 0x4e42cd85050a22 0x80e01b830f1742 0x1bf41208023001d 0x55c4c28bf30252)))) (q (q (q (w 0x166c14a81630146 0xa2409442178786 0x2e9419083250402 0x72c2cd8295042e) (w 0x3b4005812702c6 0x144409c80370406 0x58e1fd80310a0a 0xf0c1fd89311429)) (q (w 0x2e9419083988397 0x80600580a300c6 0x128c03583e7072d 0x166c0ef8cbd0402) (w 0x804030858a8403 0xcac2cd81630396 0x58e01885110406 0x123421084410b09))) (q (q (w 0xfec195859b052a 0x11344c641cb8786 0x1d24219853f080e 0x8443b187570dde) (w 0xb3c1d286ae8403 0x27a44f280750476 0x1bbc4d1897f155a 0x1d8c3ae8759083e)) (q (w 0x221c2d48ad9009e 0x234c46b88d10f7a 0x24c410088ab107a 0x166c2628295094a) (w 0x1d61e183fb0656 0x112c02c81cd1131 0x13c49889a711b6 0x235c4688887052a))))))))) (q (q (q (q (q (q (q (q (w 0x1d41fd832b0b36 0x3b400581270396 0x4e40ae820302c6 0xc42828511006e) (w 0x1eca0e6c3c30206 0x1f0c1658387067a 0x8545da85df0c3e 0x54c5b180830f16)) (q (w 0x268c0c2898d080e 0x1ba4375844d03fa 0x8062cd89010346 0x22242ae804f1121) (w 0x804226806c8423 0x13140e682110346 0x72c03a83fb0656 0x4e40ae820302c6))) (q (q (w 0xc42828511006e 0x129410340318206 0x14142cd83fb0062 0x2abc101832b028a) (w 0x14141fd82068063 0x16cc01040378b36 0x48c0184021806e 0xc4090836c806f)) (q (w 0x12f407a406d8a0a 0x1d65a98ba5088e 0x4e611682431799 0x2764011837d1799) (w 0x524127813901ea 0x1d418783250656 0x167c1fd82070252 0x348203ac3c30142)))) (q (q (q (w 0x1d207ac9e90ebe 0x1b4233845b00d6 0xc407681210a0a 0x2932010c0370042) (w 0x44c01880210b3e 0xbc5cd40218062 0xdc018859f0946 0xbc05081f280db)) (q (w 0x167c076806d0946 0xc40108511140a 0xbe25780f48043 0x166c2858529125d) (w 0xf0c21040318786 0x1d61e1853280db 0x15ba076c3c313e5 0xf0c25840f58786))) (q (q (w 0x4861e18a2e8227 0x62094c3c3125d 0xf0c00a40198786 0x4e61e18afe802b) (w 0x23d20a2c3c3075d 0xf0c57541498786 0x58e1e18afc82bb 0x2dda0e5c3c30f25)) (q (w 0xf0c61941cd8786 0x80e1e18c868403 0x87a103c3c3192d 0xf0c21b42118786) (w 0x87e1e18cd0842f 0x213a116c3c31ad5 0xf0c244423b8786 0x93e1e187668487))))) (q (q (q (q (w 0x2622144c3c30915 0xf0c00742958786 0xae61e1877a801f 0x24c2167c3c31a49) (w 0xf0c37242d58786 0xc861e18c148607 0x1862192c3c30d0d 0xf0c07b43278786)) (q (w 0x6961e181a481ef 0x8fa19ec3c30879 0xf0c088423f8786 0x1de1e180768223) (w 0x99a065c3c30195 0xf0c14d42678786 0x3261e180c88537 0xaa075c3c301d5))) (q (q (w 0x30409943638cae 0x224a060c4790262 0x96c4408acf167e 0x22fc09f85ef04aa) (w 0x1bb43908a270352 0x1c1c38589130ee6 0x82a098c3f507e2 0xe5c1cc82c50782)) (q (w 0x854081834110d6 0x82c58485a48417 0x229a105cacf1126 0x5141ee436d8426) (w 0x1c7c1b6886b0cae 0x1514455817302ea 0xfc1f983ef07e2 0x220409f81a90dd2)))) (q (q (q (w 0xab410581311292 0xaac12a89491102 0xd04003420b8262 0x1bbc3bf81ab0c36) (w 0x180451387790ee2 0x4c4156820b117e 0xffc20083f507e2 0x14d420441318806)) (q (w 0x40c08488a70faa 0x82e3bc86ef0356 0xd0654a80210811 0xfc412f436d8272) (w 0xfc4119425f87e6 0xee4076423387e6 0x15142bc881081db 0xdbe1f983f104be))) (q (q (w 0xf8412c83a90329 0x242419c877f07be 0x289c30087790ee2 0xb2441983f507e2) (w 0x96453288be84b3 0x86a12cc3631126 0x7bc10f84310446 0x1b42a3827304d2)) (q (w 0xf2c1bd83790092 0x195c45b83ef060e 0x26e04d885304b2 0x83a111ca23116d) (w 0x195c1a08527035a 0x96645383330b3e 0x20c183820b0445 0x4e4293835f041e)))))) (q (q (q (q (q (w 0x195c1b183410856 0xccc1fa83ef07e2 0x229c04d888110a6 0x83a04dc2591022) (w 0x166c1838341076a 0x1e622180788417 0xd042158307046d 0x1dd451388a7116e)) (q (w 0x299445f82330e9a 0x195c1fa83f10d2e 0x1e4075422386c6 0x241c09c4233860e) (w 0x229c3dc8341013a 0x289c3b8877f0ed6 0x22fc4498233116e 0x22ac5828a65149a))) (q (q (w 0xfd41f783f10446 0x26c1b186570666 0x26c53488ae8137 0xe844e5409b86c6) (w 0x59444087f304b6 0x6c4449813f02ea 0x59645b809b10d6 0x3b2111c365117d)) (q (w 0x29c2076c557094a 0x1c7c0d483b311f2 0x3b45e38a350106 0x155c09f854d1022) (w 0x118c47e85bf14b2 0x2c5c457809b10d6 0x8ce45382ed0056 0x14ec42982c902c9)))) (q (q (q (w 0x153402e881101da 0x119405e834d027e 0x8cc0eb82f30e3e 0x224c01582ed114e) (w 0x22bc04d886b0362 0x1664565405d962e 0xfcc1f88b34817b 0x9e015802681db)) (q (w 0x20420b2c09b10d6 0x1f3c11142338516 0xb5445787b9175e 0x127c19384a50226) (w 0x21ac0d8889307de 0x220402e88ab0136 0x44e01588a702ca 0xfc404180a10465))) (q (q (w 0x220402e88ab07e6 0x68a111c8a702ca 0x135428b88110206 0xfcc1f8832b0a4e) (w 0x594440809b10d6 0x8ce015805d1156 0x88c38f83190d2d 0x26c43582130056)) (q (w 0x4e41d94237914e 0x44c23384590e3e 0x84c01583ef046e 0x8cc453809b10d6) (w 0x4fc4a788108227 0x1ddc3a7854504be 0x96c38f85ef0446 0xfc408988b703ae))))) (q (q (q (q (w 0x59444083f307ea 0x21ac109805d1156 0x1fca089c8a70136 0x33409f874f05ce) (w 0x224c0918d9706de 0x22ac0b288810362 0x21ac01588a700ba 0x104c45f40cd8136)) (q (w 0x22dc2f48a270bfe 0xe6c0fb83f507e2 0x1d3c08187750e32 0x97c0a981a30e9a) (w 0xfcc1f880cd1022 0x59444081b11126 0xac453805d1156 0x26c435811310a6))) (q (q (w 0x21ac10981d70e3e 0x251202ec8a70136 0x3cc38f40cd8a3e 0x229c1098a31045a) (w 0x3ce04d886b0246 0x20c3dc82c71365 0x25dc0b1807710a6 0xd3c1ab81b11126)) (q (w 0x21ac0918355042a 0x3ce07988a70136 0xa2c081808302c5 0x20441f983f10346) (w 0xc9438f411381e6 0x2d8c06e81d30282 0x26c43582130682 0x44c455859708c6)))) (q (q (q (w 0x155c36e8ad88283 0xdc2df88fd027e 0x3cc40881410206 0x118c457809b10d6) (w 0x44e44081131156 0x48622e81210a9d 0x74a089c113114d 0x15440a0c3410292)) (q (w 0x165c23183ef0293 0x5cc109871e82cb 0x21ac453816502ea 0xc820b2c1130136) (w 0x26dc3f988bf079e 0x157c2ae8d870442 0x2c6c17e8cb510b2 0x147c2698a730026))) (q (q (w 0xfc41a08a310902 0x22bc02e83f307de 0x229c455809b10d6 0x229a0b2c11302ca) (w 0x3b428f84a50b1e 0xfcc1f8855d14e6 0x24422240ed915e 0x119c08684a30176)) (q (w 0x3cc1a0842b0b36 0x49408e871f04e6 0x3b445f809b10d6 0x5944538113054a) (w 0x118c0a088fc81db 0x229c01b80ed1156 0x26c43583ef02ca 0x177c25282e0806f))))))) (q (q (q (q (q (q (w 0x2d4c38f851f0176 0x4741a0842b0b36 0x22bc0d8889301e6 0x26c43586ad054a) (w 0x3b602e8037061e 0x3cc40882c90261 0x26c43581b11126 0x3b445b81630106)) (q (w 0x229a01bc8a7006e 0x179c18784a90856 0x214c04d886b00ba 0x1b2454b405d806e) (w 0x3ec05188a681db 0x3ce04d886b04e2 0x2e841a080ed1769 0x21ac07988a7044e))) (q (q (w 0x22dc01b88530136 0x1a7c4c8803780ba 0xcbc26d4037806e 0xdc082814280bb) (w 0x3b616e82428137 0x12079c90d0351 0x1a940e286af0756 0xdc1ae835b020e)) (q (w 0x9a410881ee820f 0x474100411384e6 0xcfc0f7412589ae 0x50e2f284d08263) (w 0x1f420b2c91d0469 0x242459883e1139a 0x1d020d1cd7f0ec6 0x47406e41c590ba)))) (q (q (q (w 0x340dc80b083ef 0x2c608c81590026 0x265c26e8a3b047d 0x2ee20acc3070056) (w 0xac4cb806d047e 0x145c56a81308403 0xf1a098c02b132e 0x86c11586610cce)) (q (w 0xac56a843106e6 0x11640214211860e 0x56410086090712 0x145a0acc30706e2) (w 0x265c11f82010656 0x17ec09d42018056 0x5209dc537192a 0x88e1838a6d0876))) (q (q (w 0x9140da80d30275 0x5435081430482 0x27544e880df0342 0x137c44b4015860e) (w 0xbec2ef816f010e 0x82424382f915e6 0x2e6c2148503002a 0x101c2ff848f0446)) (q (w 0x9cc0b182990bea 0x17c230827104d6 0xac00989d113aa 0xc1c10085470422) (w 0xcfc059401582b2 0x265c00a81ef0262 0x8042a382110056 0x335c6884015860e))))) (q (q (q (q (w 0xd4218821a80bf 0x14d41a040358422 0x11241838c3a8167 0x25dc203413184e6) (w 0x50e11384e28277 0x1ba0acc11b0029 0x31bc203406f86ae 0x68601b86b482df)) (q (w 0x1caa0dac0370ad5 0xdc3524201806e 0x86e01b86a88423 0x1912111c0370635) (w 0xdc6864233806e 0x8de01b8d0e846b 0x1aca11fc0370bd9 0xdc0294241806e))) (q (q (w 0x91601b853880a7 0xa0a12cc03704f1 0xdc11c425f806e 0x71e01b81c68473) (w 0x233201bc0370181 0x165426e40c18b2e 0x9c60d882cc84d7 0x11b2097c695025d)) (q (w 0x166c10742798b2a 0x16a42ad8244841f 0x134c51842838b56 0x1844ff428b8682) (w 0x5c2cb8148858f 0x1eca0a4c2c708ca 0x21a4433887d00b2 0x31c46a9405990f2)))) (q (q (q (w 0x5240f981490b2e 0x153a163c597148e 0x6ec1a742cd85da 0xada0ddc2ff07ca) (w 0x15c1c142d59962 0x54401b40578702 0x25542d385ab003e 0x1bb40fc8133034e)) (q (w 0x7ba00fc1090db6 0x22d413d40378966 0x7cc32b886d0952 0x4ce0f783f907ee) (w 0x12a413d845104e9 0xfdc0f98133006e 0x34ea01bc1ef07f2 0x28c410a80830206))) (q (q (w 0xfe41fd8ba116c6 0x22a41fb84a9080e 0x7bc12a8c750e86 0x91c190413383e6) (w 0x2e6c0c485dd04c2 0xbd4140415187ee 0xfec0f981510cae 0x4cc415803703de)) (q (w 0x25942bb8472806f 0x45429a8ad48267 0x32608d80c8822b 0xf3406885830535) (w 0x924125808081a3 0x52c5c940818d2a 0x52e113838f0237 0x27da0a8c1d50d91)))))) (q (q (q (q (q (w 0x1a4c346857d0782 0x12fc0d8869512b2 0x7246bc4189844e 0x4f45ad8a49036e) (w 0xd5c3318189119e 0xe3c52f8b9312ee 0x2af461889750296 0x2314454830f031e)) (q (w 0x195c4378271044e 0x16442ca859b0056 0x2fc413282d48313 0x166c618814b0d0a) (w 0x7120a5c2270b2a 0x1eec5c9813d06ae 0xa5c16b86c90d22 0x17e40ed80650582))) (q (q (w 0x99425f80fb0afa 0x166c46285950d2a 0x63e2c88271044e 0x35f45c9808102a1) (w 0x6240a5818f198e 0x195c43781b1044e 0x2c82040c59b0056 0x297c2dc88cb04aa)) (q (w 0x3bc0728a79070e 0xf14175831f0026 0x2214669835506a6 0x2ca4009823081cb) (w 0x34419082f10c16 0x166c0158695068a 0x155c68c40ef8b2a 0xc843058b290bf2)))) (q (q (q (w 0x232c077834f06c2 0x854154825504b6 0x244c38a874901ca 0x12d41ae83e10e42) (w 0xe7446782c303fe 0x1a5412b83a3073e 0x6c441c88c71152 0x1c3c32b886f008e)) (q (w 0x334c01687d7110a 0x16742ca802b01ae 0x166c4628081080e 0x12ac11c40ef8b22) (w 0x1c541c1862d1b7e 0xb2446383df0e42 0x1c643a781f90506 0x26c120821101de))) (q (q (w 0x20e44638103020a 0x1c3c32b886f008e 0x334c01687d7110a 0x23142ce85950056) (w 0x22404585910b36 0x26e040840701ae 0x14244b081871a21 0x1ba40fe869501ca)) (q (w 0x6c412b88f90e42 0xa9c1d188cf096a 0x11c04d81a70dda 0x2214387865710de) (w 0x35c4628081080e 0x16742ca859b0056 0x25ac03640e58b22 0x19dc19086510bc6))))) (q (q (q (q (w 0x14241a486530ce6 0x156c22a414b8d2a 0xbbc6df854514f2 0x3bc3988241098e) (w 0x233c25a80e50296 0xfc15382570746 0x69c37486ed03fa 0x20e445480890136)) (q (w 0x195c43780470362 0x35c66988850e1e 0x101c2ce85950056 0x16442cd88c50102) (w 0xd5c0688d10807f 0xf8410a8257119e 0xb2415683df161e 0x1bac47c81850e42))) (q (q (w 0x6c4023803f128e 0xac442865710de 0x231466988a901ae 0x166c2c88081080e) (w 0x19e408383b0807f 0x12c097810504fa 0x1af455f89670406 0xc3410a822b0442)) (q (w 0xd5c1ad835d045e 0x35c1ef83e10736 0x1f5c41c88c71152 0x11c01f837f005a) (w 0x166c4628081080e 0xb24023409b8b22 0x3462c8859b118a 0x954117836b040d)))) (q (q (q (w 0xab4155813f042a 0x23e448981a90b5a 0x1674068809b0e42 0x101c2cd8cd301ae) (w 0x150204dc03f0102 0x98c59284c5027a 0x10c42ee85db061e 0xe4c09f815f068a)) (q (w 0x334c2ca802b040e 0x1a8c1df8591118a 0x297c2cd88a9049e 0xda068c36106d6) (w 0x8542ee8b1d0862 0x95413482a9061e 0x101c015824f01a2 0xdac52f87491226))) (q (q (w 0x11d40e340d186c2 0x169c2d48543034e 0x1d2447c855f028e 0x39639381f90e42) (w 0xaa40af8255040d 0x8bc10a822b0442 0x244c203859b01a2 0x1c8407287f70592)) (q (w 0x1f5c41c88c719a6 0x2314023803f005a 0x22404585910b36 0x20420380d70136) (w 0x23140c38046805b 0x204203859b0b22 0x884370402d805a 0xb4117830d0456)))))))) (q (q (q (q (q (q (w 0xc72016c03f0b36 0x6c42ce85910102 0x195c437402d805a 0x166c015802d007f) (w 0x3ec16782bc8057 0xb608d8d67044e 0x14c3b14047880e 0x22640a9887e8103)) (q (w 0x34610d86d68137 0x35e17b82f90609 0xc60b180310681 0x39624c84970929) (w 0xac4fc84d30a39 0xafc12482ce81df 0x2742034105857a 0x26bc2178702820f))) (q (q (w 0xac526412f8016 0x236c14388d0828f 0x3d20a5c7f91132 0x98420341518bc6) (w 0x13c0a88070830b 0x61e2bd840682a3 0x3b607683bf0485 0x101a03cc079080d)) (q (w 0x177c1704189837e 0x6de48788d0831f 0x7260db81cf11c5 0x6c1fc80370bf9) (w 0x79c0f282ae806f 0x75616482ac839f 0x2e820edc1030029 0x55c07d41e583da)))) (q (q (q (w 0xb7c25481f30146 0x3ee21581d70056 0x186a0abc0831231 0x49a0f3c5c10b86) (w 0x58c01883230026 0xc6015809d025e 0xac60c81210475 0x13444e884348243)) (q (w 0xd4137834b1712 0x55a097c307002a 0x12dc24d4157894a 0x101a0f7c02b084a) (w 0x144423e41fd8952 0x2e840fb81ec83ff 0x29ea0fbc6ad0292 0x1a5a02fc22700be))) (q (q (w 0xb4c0e242038056 0x25fc0a782d0838b 0x1c8439187150e92 0x183450e414f8746) (w 0x846015855d09da 0x14a10dc02b14c9 0x24b2029c971039e 0x233c09e83a3029e)) (q (w 0x231446188a9110a 0x1c8a0a7c21b007e 0x233c1d1892d04ee 0x231446188851152) (w 0x2c2a0e7c14f0436 0x76c19d80510302 0xe8c0a9810b1202 0x230c442813d119e))))) (q (q (q (q (w 0x73c0a7821b10de 0x238c08788728217 0x42c44488d1036e 0x2912085c21b039e) (w 0x117409c410f86c2 0x6061158ca4829f 0x291a0e7c1ff0bb9 0x53e01583d7029e)) (q (w 0x76e34086291b51 0x576454855702ba 0x48609f81211781 0x101c11b84ab05c1) (w 0x68406881c70d02 0x9431482ef005a 0xe0c04180550206 0x4840d48385034e))) (q (q (w 0x177c2f18ae502ba 0x20e44638333033e 0x25fc390871511f2 0x24b439289a30e46) (w 0x22a410d88cf0746 0x176c1a48674804b 0x14c42138af90c7e 0x233c2ab815d0d02)) (q (w 0x76a016c02b0436 0x53c60d8c19165e 0x25fc0128181005a 0x24b439087230e2a) (w 0x67c10d88cf0746 0x962012c02b1152 0x2ab403f85630c86 0x268c2ef80510cfe)))) (q (q (q (w 0x1c8c392897512fe 0x8fc300892d080e 0x232c10d88cf0746 0x22a44638025061e) (w 0x96442810b1072 0x4cc016c14502a1 0xf240c440558056 0xfe420881330952)) (q (w 0x441fb80170036 0x114a068c02b07fa 0x1cec18881eb00ae 0x8d410082330eca) (w 0x19fc68a85670ac6 0x25fc4d181f900a2 0x1c9439387150ee2 0x2d6c49687210e46))) (q (q (w 0x231c10d88cf0746 0x94068812f1196 0x42c29e819f110a 0x1461b5846a804b) (w 0x49a012c0251189 0x6c4cb8da50a6a 0x5da02bc02b0022 0x9443740d18056)) (q (w 0x4fc67741218cae 0x1afc6db412f9432 0xa243d383351432 0x18fc1a1867f136a) (w 0x9ac1ca85cf037a 0x4ce01583a305da 0x14d409c812f0fad 0x233c1d18b5b0266)))))) (w 0x3ac02a8307110a 0x12cc0cf82ed01fa 0xac09080250216 0x3f66bf88c280ab))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,141299459285046),(1,282282671080314557490545287182),(2,2398346971951317434382),(3,3874194599633979097127),(4,17248256028),(7,810744151738220686),(10,15771811954),(12,98967590600851),(14,1053922586415644778),(15,71281879755114352782148243267682295833),(16,14161666199),(17,105565264421008),(18,67707446821770997436784671),(19,12550856818),(20,1135036313881780394),(21,223),(22,139102919344242),(23,4612167956919937794065),(24,579421832480570825252088823953),(26,15771689074),(27,1058470170333364358),(30,62569069307998211073687698),(31,13825917043),(32,129206710583410),(33,1139540462728233074),(34,123159329751184),(35,100615381434414),(36,124257364500594),(38,138554170261613),(39,139102986633330),(40,837770147750289523),(41,130869909614858717284786190),(42,8265069192110716493855),(43,13087719582),(44,623992509044666608256260112438),(46,124259109331058),(47,480376957082565700990937383027),(51,96217938223159),(54,116561924391106),(55,6826047444147654483982),(56,139103791939698),(57,1292601819042373720),(58,119310703411353),(59,113810125013137),(60,1058448728984010798),(61,4543735157975533664551676160458777),(63,13577938674013013082160),(64,874015893279261768013310058510),(66,3579082707306444627982),(67,1135012671697158205),(74,96768768483463),(75,559605119523002516699394130034),(77,8043645209524696244251),(79,12550791327),(87,927828394523099279),(88,67102983871424687523471507),(89,1695897),(90,121510666289266),(91,139102986281074),(92,37782879758955350617096239),(93,67103057766500568564744331),(94,1058466873409265803),(95,120960104661073),(96,1058466322848489614),(97,130872972157190267312922638),(98,9445872497403442208882),(100,14698143891),(101,8670987648569691291822),(102,193528609906705),(104,1153055660260917458),(106,8560298157134755078259),(107,115460868825202),(108,842273746303631424),(109,1058470170803470504),(110,120410416005267),(111,1843314),(112,96767426256942),(113,12281446446),(114,71334740857013389673750668),(117,1017933924792713330),(118,68613440133636077340803186),(119,8043672216284825796723),(121,2398328957551734112270),(122,1139532216458084546),(123,1139509673315336306),(124,100615448510528),(125,70730204160219333814247538),(126,12987489725868378169432),(127,977381185301667894),(128,716152614362857526),(130,833264898855452814),(131,113809185431598),(133,8265123243002826334239),(134,1139539912234213546),(135,12282405011),(136,1017927327454445736),(137,581890458266291085233161035922),(138,14899421319),(141,100617462079638),(143,8191309245660920299662),(146,120408805425299),(148,8191331766408306016398),(149,3283880773225885605902),(150,8080619774018401484914),(152,1135036311264125042),(153,37721286762946504243564216959430516791),(154,9298167922280885215325),(155,1049458016698892305),(156,14564294850),(157,100617260548142),(158,1135026966690013277),(160,121509928059074),(161,824254949747744882),(163,193),(164,14698537099),(165,623989487689375270816709279792),(168,1139531116745080946),(170,7708211985079540881192987537530978),(171,7711383090889526337562),(172,129203287777394),(175,927844338112880774),(176,8191345281052122964082),(177,13892763790),(178,623987673341388136545421893662),(181,119309226369078),(183,101167352135726),(189,76170997537793017811976326),(190,864777999537807390),(192,15570755719),(193,10551947470167238500377),(194,102815948431406),(195,13288939566),(197,981897978933895195),(198,9298167939323516395550),(199,8596619635896386854959),(202,111225160157999574620143650),(203,8670942605975475314822),(204,7158178969948368552070),(205,11806925119050203234352),(208,1841990940500246534),(209,3772978842397303845547785587269680),(210,9335070435771178877042),(214,8375799207145401213042),(216,1581239),(217,85222285762590),(218,307039356319764441765379637276),(219,8265123232001669980187),(221,846779546632380530),(223,5111746634092432917145506055413807),(224,14899871939),(225,1597606),(226,436899745752350737),(228,41875225666774143691750395262588502047),(229,98968060395688),(230,76472749431397802879500442),(231,8338878683104956170355),(232,9445791435910093799538),(233,13960339658),(234,1360122824748220430),(235,113811735601266),(236,842273747377504403),(238,842268247806033966),(242,8338860673102009942150),(243,24696889392),(244,8191286721063968555152),(246,873790146729820294),(247,113813011112081),(248,873796743799586950),(249,124804368777350),(250,2072783),(251,1017933926202097847),(252,3514721),(253,292764765259087886),(254,124258102992942),(257,256),(258,873797843311214726),(259,6899906535768945041562),(261,1058459724100780146),(263,1017930077911302318),(264,512550097742866670766921080854),(265,13893034119),(267,120406859235442),(269,253),(271,98967590625448),(273,7707625168855826912316079257256008),(274,87420772114478),(278,113810125013131),(279,102816686727334),(286,5111721883151878889546913189068816),(287,37782879916602228967170095),(290,15052993577442018426905),(296,97318390079534),(299,927847086824071227),(302,15570690183),(303,130869909614858166656557073),(307,995415927192526962),(316,8634062628074497851506),(319,1053955566462165035),(320,124258908258418),(322,12282290222),(325,981898528287768691),(326,139102315233394),(327,11142698207316199915534),(328,1657384041869484079),(329,1157553209889710246),(330,932356186560405638),(332,995408780903792754),(334,15238145640646872678442),(336,71032730763038616022532234),(337,837770147750010995),(344,842266599142613106),(346,999917877820973194),(348,6973711529761297465501),(349,114857251076358494183194689),(354,102816485294234),(355,8670960626971927199878),(358,999920078253408370),(359,98967926169768),(364,12987516739770835992640),(369,309519770017737202917385166862),(370,1135036313881763979),(374,14698569842),(378,102816485367922),(380,16443154546),(381,134155586650226),(383,102816619585650),(384,100617327632498),(385,6899906535768945041547),(386,134154512908402),(387,15772442738),(388,7158178972145177116786),(389,104580127104908852632109115),(390,102816686727315),(391,15705333875),(394,134705409581170),(395,12215115830),(401,70730351783723065270190218),(404,16980549746),(405,14295916658),(406,127558516924462),(408,120410684416114),(411,37782510945682611908247581),(414,67103463617393137456128142),(415,14161174642),(416,1769679),(417,16443416690),(419,122059683815566),(424,7018003432872599576236663391862794),(431,999912930488664206),(435,842273746773524594),(436,1135020366264541245),(438,13893206210),(442,124259646742642),(443,124259109585010),(445,15772229746),(467,837770146676269171),(475,119860660609139),(482,6863013045421294633075),(483,9445831973256153186418),(485,124257364779122),(492,129206173646957),(493,1098981675721973874),(500,1099002566443196530),(501,58639839069350577686233202),(502,842274297670320242),(514,70730351788226114403623059),(515,1425454),(517,4503237210805494513561964932472890),(518,120960977551474),(521,139104060145778),(524,896319142465953906),(526,139103791677554),(527,9298140900131283918875),(529,115461271756914),(540,9482644370219249098866),(541,124257096343666),(543,139102717935730),(545,139103992987762),(546,1008925627570028688),(559,842273746303672434),(567,1017933924591100018),(568,1053962173398212746),(571,999914578413764722),(573,100617260703894),(574,7785363769252576936051),(577,58639839069350577887559794),(578,124255217016946),(598,50180385222982426264936842372453842978),(601,107214867447922),(605,579414578187675272741955616882),(608,932325396946477086),(612,842273747041992818),(614,58639802148829836312887410),(624,14496817287),(628,8264965599971626868832),(629,824246152782233734),(630,37782510941179011878084630),(631,1058448728716075162),(639,8265006121920630620221),(667,123159127916625),(678,986388934379659398),(707,139103925928117),(727,29319845736440269612998687),(728,4612167954169413992495),(741,77380587606840682627948712),(776,138554371817644),(853,9298217483319410770074),(860,8191178609932020826246),(862,113259496685702),(872,3579082729848245289008),(879,37782510941179012280967216),(881,986401580642427014),(886,3514655),(898,8043600154838469697559),(902,12282282137),(927,14020088505352482938909),(929,711649014735487006),(932,3383643),(938,113811198918791),(941,1058449279075868826),(952,3383659),(961,122060287369351),(962,225),(968,129204093018158),(972,8633918497494601515146),(973,70730351788226114403811475),(974,486432744583692336),(980,999913480378237063),(1047,837749804301860922),(1048,864771402066083904),(1051,9445872510601139028172),(1056,1008886590141939808),(1067,120410483581133),(1069,140751985254553),(1071,15168299209),(1073,37782289539703984942719001),(1074,140753864417449),(1095,1058470171138973835),(1132,2398324453952106733582),(1138,91268995096625),(1145,37783211944481458322112560),(1148,3383583),(1151,981872139538481198),(1153,6420237140058287759494),(1156,3547457),(1157,1053962173465305238),(1161,3383599),(1162,2892063),(1164,3579064711049407315982),(1168,129206643695786),(1174,1441258545667907644),(1182,175926222979119),(1183,2482463),(1189,127556637810823),(1191,100615985512590),(1192,7158165463546727645322),(1195,127556637876270),(1203,1771099121151404851214),(1208,3547439),(1215,3416445),(1225,103366643826827),(1227,14899765398),(1230,93469629595694),(1233,3481969),(1235,1135030266030686301),(1241,2398328957552807952398),(1248,11142315338119445266446),(1253,2398346977998698528794),(1260,96218677321870),(1263,238046347968526),(1268,1657393389530382384),(1292,999919527894032538),(1299,1630371791766306890),(1301,29319845722916825072001049),(1304,14094557334),(1308,3579082731499056414746),(1320,116010826260627),(1334,15168102569),(1338,124258706907271),(1347,193528878342224),(1348,67707557569799330850922639),(1349,999917876344643719),(1350,468427693466443793),(1355,1049463522311200918),(1359,7158129430352400441490),(1361,1022419930287661190),(1367,1843407),(1372,1711436585663029340),(1377,122059885043847),(1382,8670969634721742938251),(1390,1058449279075721355),(1404,14899814550),(1415,1441220604597854256),(1421,842273746773524627),(1427,15167774855),(1430,1022417731935420554),(1431,1135020366264803421),(1447,6715326495144419672203),(1449,15571108047),(1457,13893189774),(1464,103366643761299),(1474,9298023808193931911324),(1476,873796744135131270),(1482,7158124910807975280774),(1487,138554371711148),(1488,15168299174),(1497,1441187618577834009),(1498,15570952358),(1508,113262582964271),(1524,102816753819818),(1525,101716571013289),(1535,124258706989203),(1536,824246152782291087),(1549,9298217465724473000070),(1560,15168037033),(1570,140753864302745),(1578,9298212975316300472413),(1594,13087727775),(1597,7600770212331275804806),(1602,124806650757288),(1604,1135035763991093344),(1610,105562780344367),(1631,86869069873182),(1633,101167352111263),(1639,846779546028318867),(1654,175926223011887),(1661,10552519497145680912398),(1663,13356005718149585920047),(1674,1657518184167383113),(1679,1135036313881665675),(1680,1585335794821455889),(1694,932341891634348167),(1697,96768164479022),(1702,842268248410013742),(1706,113259362132049),(1718,5111746632278970139491206711869454),(1724,7158178974346951868550),(1727,1585335794821455960),(1728,9298140877039728304209),(1740,113260235005968),(1745,122059751022787),(1746,14899937475),(1752,837748699890663473),(1756,100616723611694),(1758,8458388797232750554108603306311706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x47a090c1f303c9 0xac1a383410a4e 0x4be0b58340823f 0x265c09041458cae) (w 0x376015814901ba 0x2d8c0e9809d0889 0x2e24140409d8682 0x1c144ef414f8042)) (q (w 0x24642d581530ec6 0x4400b803682bb 0x1ed46908890806f 0x12342064177910e) (w 0xba0c4c85708ae 0x221c3da819f8596 0x368c5448346837b 0x71e0158411081e))) (q (q (w 0x1cfa0edc3b7023d 0x146a0f2c6010ad2 0xac28e41eb8056 0x806015855083ff) (w 0x145a113c02b0945 0xac35c42318056 0x8d601589968467 0x4a211bc02b1431)) (q (w 0xac56141298056 0x8ee0158acc8473 0x7320b0c02b02c1 0xac15a41cd8056) (w 0x90e01587a88483 0x2a2a125c02b1b49 0xac3c1424f8056 0x986015847684b3)))) (q (q (q (w 0x1012131c02b0645 0xac3cd426b8056 0x9c6015840a84df 0xd7a05dc02b0175) (w 0xac0e042758056 0x9de015833c8383 0x7a20aac02b02a9 0xac57c41e98056)) (q (w 0x2c601580b084f7 0x45213ec02b0599 0x864203402b8056 0x8661328406822b) (w 0x101a054c0a9080d 0x252c20342298452 0x296052840684cb 0x240a056c2a50159))) (q (q (w 0xadc2034283854a 0x9b61368406850f 0x101a04cc099080d 0x28c20342898566) (w 0x2ae05584068147 0x101a047c08f080d 0xb6c203421d843a 0xa9e4ec84068537)) (q (w 0x101a154cb95080d 0x2fac20342ab953e 0xabe6618406855b 0x32a159cccf080d) (w 0x347c20340cb854a 0xade2418406856b 0x1e6215ecc31080d 0xa9425d42bf854a))))) (q (q (q (q (w 0x25604a84068587 0x101a127c24f080d 0x3c203425d84ba 0xb2e3ad8406801f) (w 0x101a166c4ef080d 0x223c20342b98572 0x9be152826e85a3 0x2ea16ac755080d)) (q (w 0xa9410740bb854a 0xf601e8406841f 0x25a088c2a50221 0x19c2034097854a) (w 0x65e0cb840680cf 0x101a150c2a50541 0x76420342d79a7a 0xa3e152828e83b3))) (q (q (w 0x101a0f4c2a503d1 0xa9406a41998332 0xb6e53a840681ab 0x101a16ec3eb080d) (w 0x27c20342df89d2 0x82e152820a813f 0x2c2076c0ed080d 0x50c20340b1854a)) (q (w 0x41608284068287 0x101a08dc11b080d 0xc4203405180a2 0x17e02f84068063) (w 0x101a04ec09d080d 0xa8c20340fb81f6 0xde1fe80368547 0xd400a8159012d)))) (q (q (q (w 0xfe404e4097860e 0x59440c409d86da 0x41c3db4165828e 0x22642768211095e) (w 0x52108c89b114a 0xc1c16d82d1029e 0xccc259820b054b 0x15443f42d18cae)) (q (w 0x51c44b42db828e 0x32fc168805505c3 0xb4632b85e7028e 0xad401a8159105d) (w 0x195c221830705a2 0x25c16880670666 0x37c199865705a2 0xa8403640978cae))) (q (q (w 0x65202ec01300ba 0x236206fc601075a 0x1f4404181071b62 0x10ac29a85270252) (w 0x51c43f82db0682 0x10ac13a809c8253 0x4a440688850156 0x4a655788848157)) (q (w 0x68c44340ab8156 0xd040c4851f0a6a 0x195c19982db06da 0x224444482c91106) (w 0x51c43f80ab0436 0x106c0d6820e832b 0x22140d1c36d0682 0x195c1998195101a)))))) (q (q (q (q (q (w 0x2ae09480ab1106 0x155c0fc80cd009d 0x3361f081c50e4e 0x6243e981090421) (w 0x203c44b809d0166 0x86c055865700ce 0x24540c1409d828e 0x147c3e988991afe)) (q (w 0xdb41a080b30312 0x229444d8897112a 0x51c32b80ab0436 0x203c0d188968253) (w 0x225432b83330252 0x16ba04ec09d028e 0x36040e987bd089a 0x20c0ae84a5095e))) (q (q (w 0x62413a80310a3e 0x2cc1b6842b0682 0x195c04b814700aa 0xccc02b809d0436) (w 0x592094c0ab00ce 0xdb421581890062 0x15c10d8657012e 0x205405580670666)) (q (w 0xc605580670252 0x1f6c0c481b700f5 0x195c0a380b306da 0x86c47188b10156) (w 0x8dc09f807a8253 0x4cc29a81390fb6 0x4a408580eb05da 0x322447180671032)))) (q (q (q (w 0xccc0a380311162 0x25c10d80ab0cae 0x20c46c4031813a 0x10ac3f1882304ea) (w 0xccc05981a306da 0x195c46780679182 0xc404e82c90436 0x6240c188d680f7)) (q (w 0x68c1b687df103e 0x232c45c83330166 0x2c3c05c872111f2 0x2ac32b82c900f6) (w 0x1e1404b8031013a 0x1ee1878ba08063 0x1e44167836100bd 0x70c0288db91a86))) (q (q (w 0x47454b405f850a 0x65c5d08121176a 0x28c14281c30426 0x1ec0a2821300be) (w 0x47a03dc145050a 0x21b404bc36d082a 0x4dc20e409d8062 0xb4c0668357087e)) (q (w 0x21a404e81070f66 0xc403d8873028e 0x1ecc2578058813b 0x25a02cc031028e) (w 0x21cc04e8059020e 0xc403d886d054a 0xcc4096816e80b3 0x53c09d409d8602))))) (q (q (q (q (w 0x52404e81f303e2 0x3ec14281c30426 0xa140e1807b054a 0x22b202ccaaf00b2) (w 0x2254460881305c6 0xc4097820a80f7 0x29c119409d80b2 0x48c0eb822d02c6)) (q (w 0x8fc0fa887c814f 0x219c434809d10f2 0x164018814710ea 0x2ac55788728157) (w 0x1d8c0bb40ab8062 0x222c041809100a6 0x1640a3887f0592 0x3040f780ac8173))) (q (q (w 0x52423182c701ea 0xa5414140c1806e 0xdb40ed8459021a 0x84c02c80c1006e) (w 0xff40a040c18156 0x1640658463058e 0x2b2065c0ab0426 0x76c22c80b9052a)) (q (w 0x220c406888906da 0x304055821300b2 0x1ec45840b98196 0x116414a81e080f7) (w 0x76c041807b06da 0x2ac10981470166 0x1ee05c80cb0182 0x10ec06d845906d9)))) (q (q (q (w 0x1ec183803714da 0x70201bc7850156 0xb6203dc1e90972 0x1d241a840b983f2) (w 0x1c8447984ab094e 0xe8c36f804b02a6 0x7462a88d7161e 0x270200ec8df11d6)) (q (w 0x26c10a81a9127e 0x25c0fb8ba10106 0x225443f8059061e 0x582025c1471142) (w 0x79455c87f10aae 0x18fc67f87710f3e 0x16dc1468305114a 0x20c4180846f0662))) (q (q (w 0x25a04dc2130292 0x226400180c18106 0x228444d804b0136 0xc40a3887f112a) (w 0xe02c80370156 0x672025c31301bd 0xe6c056855700fa 0xdb400980e70b4e)) (q (w 0x28c467d81b7125a 0x40c06e82350516 0x1c840d481ab027e 0x1c2c48986ed03f2) (w 0x147c10a808303aa 0x217c1a08ba1023e 0xc02c8213061e 0x9c2009c0ab006e))))))) (q (q (q (q (q (q (w 0x1e9c5138ab9089a 0x9dc3da409b8ef2 0x26c029825f0106 0xc14448863f0686) (w 0x11bc19885b7051a 0x84c0a4882f0602 0x222c41680590592 0x244417409b9106)) (q (w 0x22440de81d7012e 0x2234444809b0436 0xdc05582131106 0x26e02c80030026) (w 0x25c05d851f02ad 0x2102056c42b0682 0x5240eb80cb837e 0x33602c8213028e))) (q (q (w 0x54c20f88d3047d 0x96c00b81c9015a 0x84c0a3801d0196 0x86c06680590592) (w 0xdc00180130136 0x4c05581d70156 0x8fc0fa88228007 0x206c4078819103e)) (q (w 0xdc0a38003101a 0x35a001caaf00b2 0x2e43854013867e 0x8541ab828f1366) (w 0x20c64a847d14a2 0x1dc51880ef0a3e 0xd04091809701ba 0x71c02c81470856)))) (q (q (q (w 0x7604e82130006 0x217c06d805d02f5 0x74183843b14da 0x71c04e82130436) (w 0x28c200ec00300b2 0x32c41740378246 0x28404b405d828e 0xc10d805d002e)) (q (w 0x2ac1098059003a 0xc3c5ff8a5080b3 0x2ac02c80a7006e 0xe5578003003a) (w 0x51c43480551015 0xb8200ec0030062 0x9444b40378006 0x205400e8003028e))) (q (q (w 0x38c434401d8006 0x72012c031028e 0x23fa02ac031062e 0xb0444288cf0dbe) (w 0x72c0648219050e 0x17c09d811b078a 0x1440128003050a 0x7409182a30436)) (q (w 0x26402f402580aa 0x7400180250a6e 0x8c2012c0550546 0xabc19681cf0cda) (w 0x15400e8123050a 0xf12012c025061e 0x21cc16f8123050a 0x9600e80250062))))) (q (q (q (q (w 0x80426b80650201 0x2a1a028c0f5039a 0x306c60080bd0a6e 0x15344a78c750192) (w 0x11fc33d81b480b3 0x1874095817f09ca 0x78c00285ab0b52 0x300410a85371ada)) (q (w 0x79c29e8147078a 0x16403f85df01aa 0x20c06187890ec6 0x9ec2a6894f00a2) (w 0x7463a83a70246 0xc01b82c90062 0x1534092802500aa 0x14602a801d074e))) (q (q (w 0x166001827f1109 0x62c02c82571395 0x1660018147110a 0x8c4262830b1109) (w 0x1b44390851f0e92 0x51c4d3808719da 0x21202ec2c90006 0x56c4a78083027a)) (q (w 0xf14080823d042a 0x86c02e80b10372 0xdc16483a700a2 0x9401881470246) (w 0x9600e80550006 0x9601280031189 0x11c05282250465 0x9402a81230286)))) (q (q (q (w 0x8e42a64047803a 0x14609182ed042e 0xc6001803110dd 0x2dc062886501ed) (w 0x8fc46783290d32 0x221446388cb00b2 0x5405a82c90006 0xdc018812300a2)) (q (w 0x940018047003a 0xe3c28003118a 0xef4001401d85ea 0xc61dd8002804b) (w 0xa01bc2690005 0xc24001404784e6 0x1560ba800280a3 0xa02cc1730005))) (q (q (w 0x5c4001405d82ce 0x1de0b6800280bf 0xa042c38b0005 0xe4c001408782d2) (w 0x26e1cb80028133 0xa04ec3990005 0x61400140a185fe 0x29e1368002814b)) (q (w 0xa055c2fd0005 0xefc00140ad8782 0x2e61c680028163 0xa05ec9930005) (w 0x8ec00140c386ce 0x32656e8002818b 0xa065c2b10005 0x1aac00140cd96e2)))))) (q (q (q (q (q (w 0x36e1e5800281af 0xa06ec3db0005 0x2c6c00140df9a9a 0x3ae5f4800281cf) (w 0xa07ac2070005 0xfb400140fb87d2 0x42e21180028203 0xa086c2b30005)) (q (w 0x1b8c001411b8872 0x4860ee8002823f 0xa094c30d0005 0xadc001412b82be) (w 0x4be5518002825b 0xa099c2bf0005 0x132400141378586 0x50616580028277))) (q (q (w 0xa0a1c2cd0005 0x1334001414584d6 0x53e15c80028293 0xa0a9c26f0005) (w 0x9c00141578606 0x56e1178002804f 0xa09ac1350005 0x172c001415d8832)) (q (w 0x126024800282bf 0xa0b0c2930005 0x364001416388be 0x5960ec800281b3) (w 0xa0aac1550005 0x6640014167858a 0x5b616e800282d3 0xa04fc09f0005)))) (q (q (q (w 0x35e4001407980f2 0x3b6076800282df 0xa089c1130005 0xb9400141318262) (w 0xe0dd800282e3 0x37c007c2a7001d 0xdac08a815a81bf 0xe601c8262822b)) (q (w 0x2740f880a901bd 0xe2065c0cb02ce 0x334028803d0152 0x39403640398132) (w 0x184400781eb1216 0x644058865d0042 0xbec14083770326 0xe4242808502f2))) (q (q (w 0xe606d82030196 0x56a01ec1070241 0x294144821f06c2 0x59c06f4085822a) (w 0x53c05882e88197 0x3a407881fe819b 0xa1c15584850baa 0x39632b80fe81bf)) (q (w 0x207c40b802f0f5d 0xbe411817d1032 0x39601f80e50681 0x3fe02c80550409) (w 0xf601e8107001d 0x350a083c42b030d 0x31e14d8253018e 0x225c472804d0f39))))) (q (q (q (q (w 0x98406380af0a6e 0x51c3c2821b067e 0xe6c08385e5043a 0x1e40b4816d00a2) (w 0x29410f80a701ca 0x29410f81870862 0x4e414c8494815f 0x179415683150cea)) (q (w 0x2c40668611057a 0x19404d81470436 0x1e14047804500b6 0x32c04e80510146) (w 0x1e14028808f03be 0x32c04e8079028e 0x3212022c0e5015e 0x2c9c1438187052e))) (q (q (w 0x32c02282290066 0x8c2022c0af0136 0x3a407880dd0cba 0x39405c820302d2) (w 0x29410f81870862 0x4bc01c405b808a 0x14404c83d500ba 0x51c10d800f00c2)) (q (w 0x2c4096400f85aa 0xb5401e800f03be 0x39403c81470f0a 0xa9a007c05b008a) (w 0x26402881cb00c2 0xcdc44b403987aa 0xaa409a88c5119e 0xa5c63d8537021a)))) (q (q (q (w 0x37c10d82c104a2 0x86c09580090072 0x1140a387850406 0x3e072800f00b6) (w 0xcc132866704b1 0x16c0078229133a 0x4c0f9400f8406 0x3c06d8167014e)) (q (w 0x33c011401381ca 0xb5c12180210076 0x86114842f0152 0x230c46788630fad) (w 0xac13c886f102a 0x84101800900f2 0x59c07680a70026 0x36c10481470436))) (q (q (w 0x394007810b098a 0x52c51c819a8013 0x19d46de851f0e46 0xe6c2ea85d1044e) (w 0x4d4075899d0582 0x1a403080e1017a 0x524097816901fe 0x36c0a387850436)) (q (w 0x4fc26282f9003a 0x1dfa009c10b01e2 0x1254252861f053a 0x177c2f1806d00fa) (w 0x86c12e832b016a 0x254160800b08e2 0x199c011824e8057 0x26412a825d0056)))))))) (q (q (q (q (q (q (w 0x74101803100ba 0x16dc10d820d0c22 0x24009802101b6 0x51c007810b00f2) (w 0xbb40bc401d81ca 0x3c4009800b003a 0x1e4007810b0012 0x3d45c2400981ca)) (q (w 0x3e0d881430282 0xc3c19681610405 0x86c08a8287001e 0xd8408280850276) (w 0x3e004828502b6 0x80c019816112ad 0x3cc0d981650e86 0x38c007813f00c2))) (q (q (w 0xa1c160808306ae 0x56c1b08105010a 0x2604f8009050a 0x3e23480470bf1) (w 0x442009c44d07b1 0x765d08b53048e 0x195c0b58341007d 0x26c14f8b9e8043)) (q (w 0x31402a8047001e 0x8ac0b08180801f 0x16409240238406 0x86c00780231836) (w 0x3c406b400f8042 0x7ac11880370baa 0x43c23d866b0032 0x5bc08e80e70252)))) (q (q (q (w 0x6601182031836 0x8e1cd80c906d1 0x25fc29f80130d05 0x1c8439186270e92) (w 0x4f40118ced11e6 0x233c44b8bc91186 0x6c400c80470012 0xdac110815a8027)) (q (w 0x3c00988c48047 0x4a2007c0210436 0x4e08e80e700de 0x3e101869f001d) (w 0xb24002804b03f5 0x19042b1867c800b 0x345400284a7000e 0x1e243d3807f0522))) (q (q (w 0x55a002c0530ec6 0x155c597820100d6 0x47c0aa86250cfa 0x232c46781530d7a) (w 0x189c0a68540800f 0x4f41228ab90342 0x60400388c301fa 0x177c25380d50fae)) (q (w 0x1e243d3807f0522 0x8c3a887630ef2 0x134002808b0112 0x232c19988c7118a) (w 0x233c0d888971792 0x55c35e40059072 0x56c09482550456 0xda41d68357095a))))) (q (q (q (q (w 0x25c4496893d0752 0x8c19980051212 0x225c4678839118e 0x8400481b11792) (w 0x7aa002c21b001e 0x14d406a81170ba6 0x20543c28004800f 0x3e0128586800b)) (q (w 0x6405d80631241 0x24215809706da 0x66010800503ea 0x1eda012c1711835) (w 0x4a454688310122 0x226c28f866d0bbe 0x2abc1a0809716a6 0xae10981b10012))) (q (q (w 0x854145810312cd 0x240fb8ba10026 0xc3c01580090592 0x8400280190182) (w 0x19b409484c08027 0x25c296821b005e 0x6c41a081f716a6 0x8400c830f0026)) (q (w 0x10c40774005800a 0x195c000401389d6 0x1c32000c0050406 0x3d40f14007800e) (w 0x13ac0468063000e 0x362003c023129e 0x854041835703f6 0x464073894f069e)))) (q (q (q (w 0x1382003c0070156 0x253c01985db0cda 0x2c006822b12a2 0x40028009000e) (w 0x140918012800f 0x1c03b805f010e 0x1e140a380050002 0x5402481268003)) (q (w 0x401a8001060e 0x1f5c1ac886e800b 0xc0898028800f 0x10408d8a510202) (w 0x40508203060e 0x1610d80050007 0xb2005c15f0349 0x147c00f400d8002))) (q (q (w 0x3405a88c3009e 0x21bc0038bb30e4e 0x231c41c88c50fae 0x1e44b80010012) (w 0x85c13c8145169d 0x4f411180fc8027 0x345409f84a70026 0x268c0fc81a713d2)) (q (w 0x1c9439388f912fe 0x1345d987210e46 0x225c00080091792 0x232c46788c5118e) (w 0x21bc3eb8109000a 0x9c3c28815000e 0xd401240058002 0x418381590436)))))) (q (q (q (q (q (w 0x24c09b4007800a 0x92406981af011a 0x179405f841d049a 0x3dc249848f0f3a) (w 0x1a3c05b88370736 0x3402180b50bfe 0xb24194800f0d32 0xaea006c0090002)) (q (w 0x27a46aa81b9165e 0x1c8c392897f1346 0x21bc46788cb1766 0x1400688c50fae) (w 0x2444b82c9000e 0x199412040078f0a 0x7b4596815d01f6 0x4cc061834f010e))) (q (q (w 0x28400481630246 0x1410d80030002 0x1e0fa8005800e 0x229408480730355) (w 0x1f4c434889b1132 0x2046bf400d901e 0x1f743e687d90027 0x2403388d90fb6)) (q (w 0x41b68189155e 0xd0428f80970106 0x21cc009887c802b 0x54414887510e2) (w 0x62455780270012 0x25c041800106da 0x2062009c3410a3e 0x1f2c405818d1456)))) (q (q (q (w 0x147c00682c90026 0x25c1a081890106 0x9c0048aaf06da 0x1e0038001000a) (w 0x9c00381a30011 0x160a38001000a 0x1b460d846103a1 0xdec01a804910b6)) (q (w 0x418380050a6a 0xc1c22183c70686 0x12460d40078002 0x4c40008307006a) (w 0x1e00386990002 0xe003821b0005 0x1d462285730015 0x3c0a883290d32))) (q (q (w 0x225a003c0050002 0x9f2005c0050166 0x3602e800104ce 0xda459785b1119d) (w 0x2400280b31196 0x2312003c0070027 0x1400380158166 0x1e001800b001a)) (q (w 0x1b41ba84f301a1 0x124403a80710bc6 0x3dc05b80ad0826 0x3c1948699188a) (w 0x4c000c001000a 0x16c446f400d8006 0x269c00688e309fe 0x1c000800b0012))))) (q (q (q (w 0x67c6cc400b8006 0x2cc46788c31196 0xc0008009000a 0x1c002800b002a) (w 0xff4000c1470f0a 0x1600880008007 0x2003c3f70001 0x6c0004009802e)) (q (w 0x361fc80008017 0xc00081fd00ad 0x22a40004007800e 0x12940c780f8801f) (w 0x147c0e9801d16a6 0x24458824b046a 0x40068003001e 0x6007800100f6))) (q (w 0x3c00084eb0039 0x240058003000a 0x4003809f0003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h56 h59 h80 h95 h107 h115 h119 h124 h125
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3956,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),(R u34 Z1715 34),(R u56 Z2755 56)⟩,⟨⟨Z293,Z4051,Z293,Z293⟩,(R u18 Z1082 18),(R u34 Z1923 34),(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z511 u66 66),Z1277,(R u107 Z2197 107),Z3505⟩,⟨Z676,(R (R Z1469 u31 31) u61 61),Z2374,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3978,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u115 Z952 115),(R u98 (R Z1745 u66 66) 98),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z341,Z4074,Z341,Z341⟩,(R u82 Z1121 82),(R Z2009 u119 119),(R u127 (R u124 Z3297 124) 127)⟩,⟨(R u107 Z556 107),(R u82 Z1319 82),Z2236,Z3614⟩,⟨Z735,Z1503,Z2435,Z3874⟩⟩,⟨⟨⟨Z147,Z4000,Z147,Z147⟩,(R u82 Z997 82),(R u98 Z1827 98),Z2971⟩,⟨⟨(R Z378 u16 16),Z4102,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1182,(R Z2062 u120 120),Z3341⟩,⟨Z619,(R u59 Z1361 59),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨(R u80 Z809 80),Z1535,(R u34 (R u18 Z2557 18) 34),Z3911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4029,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z1888,(R u124 Z3111 124)⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,(R u34 Z2119 34),Z3452⟩,⟨Z651,(R u124 Z1424 124),Z2339,Z3763⟩,⟨(R u80 Z828 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2671 u51 51) u60 60),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3963,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),(R u34 Z1723 34),Z2787⟩,⟨⟨Z314,Z4056,Z314,Z314⟩,(R u18 Z1093 18),(R u98 Z1937 98),Z3222⟩,⟨Z518,Z1286,(R u107 Z2203 107),Z3540⟩,⟨(R Z695 u16 16),Z1478,Z2378,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z962 115),(R u107 Z1781 107),(R u59 Z2916 59)⟩,⟨⟨Z345,(R Z4080 u39 39),Z345,Z345⟩,(R (R Z1151 u31 31) u55 55),Z2026,Z3319⟩,⟨Z565,(R u82 Z1328 82),(R u107 Z2253 107),Z3619⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1513,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4012,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),(R u98 Z1839 98),(R u124 Z2994 124)⟩,⟨⟨(R u80 Z387 80),(R Z4107 u39 39),(R u80 Z387 80),(R u80 Z387 80)⟩,(R u56 Z1191 56),(R Z2088 u43 43),Z3375⟩,⟨Z628,Z1375,Z2311,Z3733⟩,⟨(R u80 Z813 80),Z1541,(R u98 (R u82 Z2583 82) 98),Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,Z1898,(R u124 Z3115 124)⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1234 u120 120),(R u34 Z2132 34),Z3462⟩,⟨Z656,Z1428,Z2345,Z3793⟩,⟨(R u18 (R u1 Z838 1) 18),(R u80 Z1649 80),(R (R Z2721 u55 55) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z914 82),(R u98 Z1731 98),(R Z2801 u120 120)⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R Z3227 u125 125)⟩,⟨Z544,(R u18 Z1297 18),(R u107 Z2211 107),Z3560⟩,⟨Z705,(R Z1494 u95 95),(R u127 (R u107 Z2414 107) 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R u115 (R u107 Z1792 107) 115),Z2947⟩,⟨⟨Z349,Z4086,Z349,Z349⟩,Z1156,Z2039,Z3324⟩,⟨(R Z588 u16 16),Z1337,(R u124 (R u107 Z2257 107) 124),Z3635⟩,⟨(R u80 Z754 80),Z1525,(R u80 Z2477 80),Z3900⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4019,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1012 82),Z1872,(R u124 Z3003 124)⟩,⟨⟨(R u80 Z399 80),Z4124,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u56 Z1200 56),Z2096,Z3412⟩,⟨Z633,(R Z1391 u123 123),(R Z2326 u125 125),Z3741⟩,⟨(R u80 Z817 80),Z1547,(R u115 Z2624 115),Z3924⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,Z1065,Z1904,(R u124 (R Z3119 u123 123) 124)⟩,⟨(R u65 Z450 65),Z1259,(R u98 Z2145 98),Z3488⟩,⟨Z660,(R u124 Z1433 124),Z2362,Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2732,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u98 Z1737 98),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,(R u82 Z1114 82),Z1997,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z550,(R u18 Z1305 18),(R (R u107 Z2220 107) u123 123),Z3595⟩,⟨(R u80 Z713 80),(R (R Z1499 u95 95) u125 125),(R u127 Z2424 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3993 u39 39),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R Z1178 u119 119),Z2046,Z3331⟩,⟨(R u80 Z604 80),(R u59 Z1350 59),(R u124 Z2268 124),Z3661⟩,⟨(R u80 Z805 80),Z1530,(R Z2512 u51 51),Z3904⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1027,Z1881,(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,(R u107 Z2106 107),Z3427⟩,⟨Z645,Z1400,Z2330,Z3759⟩,⟨(R u80 Z823 80),(R (R Z1627 u16 16) u31 31),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3930⟩⟩,⟨⟨⟨Z282,Z4045,Z282,Z282⟩,Z1074,(R u34 Z1916 34),Z3177⟩,⟨(R Z480 u2 2),Z1268,(R u98 Z2157 98),Z3495⟩,⟨Z666,(R u124 Z1439 124),Z2367,Z3809⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1692 65) 98),(R (R Z2750 u119 119) u125 125),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3958,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),(R u34 Z1716 34),(R u56 Z2767 56)⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,(R u18 Z1083 18),(R u34 Z1924 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z512,Z1280,(R u107 Z2198 107),Z3517⟩,⟨Z688,(R (R Z1470 u31 31) u61 61),Z2375,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z953 115),(R u107 Z1777 107),Z2912⟩,⟨⟨Z342,Z4076,Z342,Z342⟩,Z1126,(R Z2010 u119 119),(R u127 Z3300 127)⟩,⟨(R u107 Z557 107),(R u82 Z1322 82),Z2241,Z3615⟩,⟨(R (R Z745 u16 16) u31 31),Z1504,Z2446,Z3875⟩⟩,⟨⟨⟨Z148,Z4003,Z148,Z148⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2972⟩,⟨⟨(R Z379 u16 16),(R Z4104 u39 39),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1184,(R Z2063 u120 120),Z3351⟩,⟨Z620,(R Z1362 u31 31),(R (R Z2300 u47 47) u61 61),Z3710⟩,⟨(R u80 Z810 80),Z1536,(R u34 (R u18 Z2560 18) 34),Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1052,Z1892,(R u124 Z3112 124)⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1231 u120 120),(R u34 Z2125 34),Z3456⟩,⟨Z652,Z1425,Z2341,Z3764⟩,⟨(R u80 Z829 80),(R (R Z1632 u16 16) u64 64),(R u124 (R u115 Z2681 115) 124),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3964,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),(R u34 Z1724 34),Z2788⟩,⟨⟨Z317,Z4057,Z317,Z317⟩,(R u18 Z1094 18),(R u98 Z1938 98),(R Z3224 u125 125)⟩,⟨(R Z536 u43 43),(R u18 Z1290 18),(R u107 Z2205 107),Z3542⟩,⟨(R u80 Z698 80),Z1479,Z2379,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z963 115),(R u115 (R u107 Z1789 107) 115),Z2922⟩,⟨⟨Z346,Z4083,Z346,Z346⟩,(R (R Z1153 u31 31) u55 55),(R u56 Z2028 56),Z3321⟩,⟨Z574,(R u82 Z1329 82),(R u107 Z2254 107),Z3620⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1514,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R u82 Z1009 82),(R u98 Z1841 98),(R u124 Z2995 124)⟩,⟨⟨(R u80 Z388 80),(R Z4109 u39 39),(R u80 Z388 80),(R u80 Z388 80)⟩,(R u56 Z1192 56),(R u107 Z2091 107),Z3395⟩,⟨Z630,Z1381,Z2320,Z3735⟩,⟨(R u80 Z814 80),Z1542,(R u98 (R u82 Z2586 82) 98),Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z1900,(R u124 Z3116 124)⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u34 Z2135 34),Z3464⟩,⟨Z657,(R u124 Z1429 124),Z2354,Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z1652 80),(R (R Z2722 u55 55) u61 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3968,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1732 98),(R Z2802 u120 120)⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,(R u82 Z1108 82),(R u98 Z1950 98),Z3229⟩,⟨(R u107 Z545 107),(R u18 Z1299 18),(R u107 Z2214 107),Z3578⟩,⟨Z707,(R (R Z1495 u95 95) u125 125),(R u127 Z2416 127),Z3855⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3989,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R u34 Z1810 34),Z2948⟩,⟨⟨Z350,Z4089,Z350,Z350⟩,Z1167,Z2041,Z3325⟩,⟨(R Z590 u16 16),Z1341,(R u107 Z2258 107),Z3637⟩,⟨Z761,Z1527,(R u80 Z2481 80),Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,(R Z1874 u39 39),(R u124 Z3004 124)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R u56 Z1202 56),Z2100,Z3415⟩,⟨Z634,(R (R Z1392 u95 95) u123 123),(R Z2327 u125 125),Z3745⟩,⟨(R u80 Z819 80),Z1551,(R u115 Z2630 115),Z3925⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4041,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1069,Z1905,(R u124 (R Z3120 u123 123) 124)⟩,⟨(R u65 Z452 65),Z1262,(R u98 Z2148 98),Z3489⟩,⟨Z663,(R u124 Z1436 124),Z2363,Z3803⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2745,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,(R u98 Z1739 98),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,(R u82 Z1115 82),(R Z2005 u119 119),(R u127 Z3293 127)⟩,⟨(R u107 Z551 107),(R u18 Z1306 18),(R (R u107 Z2221 107) u123 123),Z3596⟩,⟨Z716,Z1500,(R u127 (R u107 Z2425 107) 127),Z3866⟩⟩,⟨⟨⟨Z139,(R Z3994 u39 39),Z139,Z139⟩,(R u18 Z983 18),(R u34 Z1814 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z365,Z4097,Z365,Z365⟩,(R (R Z1179 u95 95) u119 119),(R Z2058 u120 120),Z3335⟩,⟨(R u80 Z610 80),(R u59 Z1351 59),(R u124 Z2269 124),Z3665⟩,⟨(R u80 Z806 80),Z1532,(R u115 Z2525 115),(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4025,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1038,Z1882,(R u124 Z3108 124)⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,Z2109,Z3437⟩,⟨Z646,Z1406,Z2331,Z3760⟩,⟨(R u80 Z825 80),(R (R Z1628 u31 31) u64 64),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3931⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1075,(R u34 Z1917 34),Z3197⟩,⟨(R Z481 u2 2),Z1271,(R u98 Z2158 98),Z3496⟩,⟨Z669,(R u124 Z1440 124),Z2368,Z3813⟩,⟨(R u18 Z896 18),(R u98 (R u65 Z1694 65) 98),(R Z2751 u125 125),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3960,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z903 82),(R u34 Z1719 34),(R u56 Z2768 56)⟩,⟨⟨Z305,(R Z4053 u39 39),Z305,Z305⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z3220⟩,⟨Z513,Z1282,(R u107 Z2200 107),Z3536⟩,⟨Z689,(R (R Z1471 u31 31) u61 61),Z2376,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u115 Z1778 115),(R u59 Z2914 59)⟩,⟨⟨Z343,Z4078,Z343,Z343⟩,Z1129,Z2011,Z3317⟩,⟨(R u107 Z558 107),(R u82 Z1323 82),(R (R Z2247 u43 43) u60 60),Z3617⟩,⟨(R (R Z746 u16 16) u47 47),Z1507,(R (R Z2457 u16 16) u47 47),Z3878⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4008,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z999 82),(R u98 Z1836 98),(R Z2989 u60 60)⟩,⟨⟨(R u80 Z381 80),(R Z4105 u39 39),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1187,Z2064,Z3359⟩,⟨Z621,Z1369,(R (R Z2302 u47 47) u61 61),Z3725⟩,⟨(R u80 Z811 80),Z1539,(R u34 (R u18 Z2561 18) 34),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1053,Z1893,(R u124 Z3113 124)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1232 u120 120),(R u34 Z2128 34),Z3458⟩,⟨Z653,Z1426,Z2342,Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1643,(R u124 (R u115 Z2682 115) 124),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),Z2789⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,(R u18 Z1095 18),(R u98 Z1942 98),(R Z3225 u125 125)⟩,⟨Z541,(R u18 Z1293 18),(R u107 Z2207 107),Z3543⟩,⟨(R u80 Z701 80),Z1481,Z2381,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,(R u107 Z1790 107),(R u59 Z2928 59)⟩,⟨⟨Z347,Z4084,Z347,Z347⟩,(R (R Z1154 u31 31) u55 55),Z2029,Z3322⟩,⟨Z575,(R u82 Z1331 82),(R u124 (R u107 Z2255 107) 124),Z3632⟩,⟨(R u80 Z751 80),Z1515,Z2462,Z3896⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4017,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1010 82),Z1852,Z2997⟩,⟨⟨(R u80 Z396 80),(R Z4111 u39 39),(R u80 Z396 80),(R u80 Z396 80)⟩,(R u56 Z1197 56),(R u107 Z2093 107),Z3397⟩,⟨Z631,(R (R Z1389 u95 95) u123 123),(R Z2323 u125 125),Z3738⟩,⟨(R u80 Z815 80),Z1545,(R u98 (R u82 Z2587 82) 98),Z3920⟩⟩,⟨⟨⟨Z244,Z4037,Z244,Z244⟩,Z1063,Z1901,(R u124 Z3117 124)⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R u34 Z2137 34),Z3465⟩,⟨Z658,(R u124 Z1430 124),Z2357,Z3799⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1654 u95 95),(R (R Z2724 u55 55) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3969 u39 39),(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1735 98),(R Z2805 u120 120)⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,(R u82 Z1109 82),Z1955,(R u127 Z3251 127)⟩,⟨(R u107 Z547 107),(R u18 Z1302 18),(R (R u107 Z2217 107) u123 123),Z3589⟩,⟨(R u80 Z709 80),(R (R Z1496 u95 95) u125 125),(R u127 (R u107 Z2420 107) 127),Z3856⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z973 18),(R u34 Z1811 34),Z2958⟩,⟨⟨Z351,Z4090,Z351,Z351⟩,(R Z1176 u95 95),Z2042,Z3327⟩,⟨(R u80 Z596 80),(R u59 Z1345 59),(R u124 (R u107 Z2259 107) 124),Z3639⟩,⟨(R Z776 u95 95),Z1528,Z2482,Z3902⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4021,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,(R Z1875 u39 39),Z3016⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,Z1210,(R u107 Z2102 107),Z3417⟩,⟨Z640,(R (R Z1393 u95 95) u123 123),(R Z2328 u125 125),Z3756⟩,⟨(R u80 Z820 80),Z1552,(R u115 Z2636 115),Z3926⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4042,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1070,(R u34 Z1906 34),(R u124 (R Z3121 u123 123) 124)⟩,⟨Z455,Z1264,(R u98 Z2151 98),Z3491⟩,⟨Z664,Z1437,Z2364,Z3806⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3974,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u115 Z950 115),(R u98 Z1740 98),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z336,Z4071,Z336,Z336⟩,(R u82 Z1119 82),(R Z2007 u119 119),(R u127 Z3294 127)⟩,⟨(R u107 Z554 107),(R u18 Z1308 18),(R (R u107 Z2222 107) u123 123),Z3602⟩,⟨Z722,Z1501,(R u127 (R u107 Z2427 107) 127),Z3868⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,(R u18 Z985 18),(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z366,Z4098,Z366,Z366⟩,(R (R Z1180 u95 95) u119 119),(R Z2060 u120 120),Z3337⟩,⟨Z615,(R u59 Z1356 59),Z2276,Z3668⟩,⟨(R u80 Z807 80),Z1533,Z2539,Z3908⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1044,Z1886,(R u124 Z3109 124)⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,Z2115,Z3441⟩,⟨Z647,Z1411,Z2332,Z3761⟩,⟨(R u80 Z826 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3932⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,Z1076,(R u34 Z1918 34),(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z483 u2 2),Z1273,(R u98 Z2160 98),Z3498⟩,⟨Z670,Z1441,Z2369,Z3823⟩,⟨(R u18 Z898 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3962,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z906 82),(R u34 Z1720 34),Z2778⟩,⟨⟨Z308,Z4055,Z308,Z308⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z3221⟩,⟨Z517,Z1285,(R u107 Z2201 107),Z3538⟩,⟨(R Z694 u16 16),(R (R Z1473 u31 31) u61 61),Z2377,Z3831⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z961 115),(R u115 (R u107 Z1780 107) 115),(R u59 Z2915 59)⟩,⟨⟨Z344,(R Z4079 u39 39),Z344,Z344⟩,Z1132,(R u56 Z2025 56),Z3318⟩,⟨Z559,(R u82 Z1325 82),(R u124 (R u107 Z2252 107) 124),Z3618⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1510,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4011,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1000 82),(R u98 Z1837 98),(R u124 Z2992 124)⟩,⟨⟨(R u80 Z384 80),(R Z4106 u39 39),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1190,Z2083,Z3372⟩,⟨Z622,Z1370,Z2307,Z3726⟩,⟨(R u80 Z812 80),Z1540,(R u98 (R u82 Z2577 82) 98),Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,Z1894,(R u124 Z3114 124)⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1233 u120 120),(R u34 Z2131 34),Z3460⟩,⟨Z654,(R u124 Z1427 124),Z2343,Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u80 Z1648 80),Z2700,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),(R u98 Z1730 98),Z2799⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,(R u82 Z1103 82),(R u98 Z1943 98),(R Z3226 u125 125)⟩,⟨(R u107 Z542 107),(R u18 Z1296 18),(R u107 Z2209 107),Z3553⟩,⟨Z704,Z1490,(R u127 Z2411 127),Z3850⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u115 Z1791 115),Z2946⟩,⟨⟨Z348,Z4085,Z348,Z348⟩,(R (R Z1155 u31 31) u55 55),(R u56 Z2031 56),Z3323⟩,⟨Z581,(R u82 Z1332 82),(R u107 Z2256 107),Z3633⟩,⟨(R u80 Z752 80),Z1516,(R u80 Z2474 80),Z3897⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4018,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1011 82),Z1860,Z2998⟩,⟨⟨Z398,(R Z4113 u39 39),Z398,Z398⟩,(R u56 Z1198 56),(R u107 Z2094 107),Z3399⟩,⟨Z632,(R (R Z1390 u95 95) u123 123),(R Z2325 u125 125),Z3739⟩,⟨(R u80 Z816 80),Z1546,(R u115 Z2623 115),Z3923⟩⟩,⟨⟨⟨Z247,(R Z4038 u39 39),Z247,Z247⟩,Z1064,Z1903,(R u124 (R Z3118 u123 123) 124)⟩,⟨(R u65 Z449 65),Z1254,Z2140,Z3467⟩,⟨Z659,Z1432,Z2361,Z3800⟩,⟨(R u82 (R u65 Z862 65) 82),Z1659,(R (R Z2726 u55 55) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3971,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z941 u51 51),(R u98 Z1736 98),(R u56 Z2875 56)⟩,⟨⟨Z333,(R Z4067 u39 39),Z333,Z333⟩,(R u82 Z1113 82),Z1991,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R u107 Z548 107),(R u18 Z1303 18),(R (R u107 Z2219 107) u123 123),Z3591⟩,⟨(R u80 Z711 80),(R (R Z1497 u95 95) u125 125),(R u127 Z2422 127),Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),(R u34 Z1812 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z352,Z4093,Z352,Z352⟩,(R (R Z1177 u95 95) u119 119),Z2044,Z3328⟩,⟨(R u80 Z597 80),Z1349,(R u124 Z2266 124),Z3641⟩,⟨(R u80 Z804 80),Z1529,Z2488,Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4022 u39 39),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,Z1880,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,(R u107 Z2103 107),Z3424⟩,⟨Z643,Z1394,Z2329,Z3758⟩,⟨(R u80 Z822 80),Z1606,(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3928 u39 39)⟩⟩,⟨⟨⟨Z277,Z4043,Z277,Z277⟩,Z1072,(R u34 Z1912 34),(R u124 (R Z3122 u123 123) 124)⟩,⟨Z459,Z1265,(R u98 Z2154 98),Z3493⟩,⟨Z665,(R u124 Z1438 124),Z2365,Z3808⟩,⟨(R u18 Z891 18),(R u98 (R u65 Z1689 65) 98),(R (R Z2748 u119 119) u125 125),(R Z3949 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,Z951,(R u98 Z1742 98),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z340,Z4072,Z340,Z340⟩,(R u82 Z1120 82),(R Z2008 u119 119),(R u127 (R u124 Z3296 124) 127)⟩,⟨Z555,(R u82 Z1316 82),Z2223,Z3613⟩,⟨Z724,Z1502,(R u127 Z2428 127),Z3873⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,(R u18 Z986 18),(R u98 Z1826 98),Z2965⟩,⟨⟨(R Z377 u16 16),Z4101,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1181 u95 95) u119 119),(R Z2061 u120 120),Z3339⟩,⟨Z618,(R u59 Z1357 59),(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨(R u80 Z808 80),Z1534,(R u34 (R u18 Z2551 18) 34),Z3909⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,Z1887,(R u124 Z3110 124)⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,Z2117,Z3451⟩,⟨Z650,Z1421,Z2333,Z3762⟩,⟨(R u80 Z827 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2647,Z3935⟩⟩,⟨⟨⟨Z289,Z4050,Z289,Z289⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z509 u66 66),Z1274,(R u98 Z2163 98),Z3500⟩,⟨Z671,Z1447,Z2370,Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1714 34),Z2753,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
