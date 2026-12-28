import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576202 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501730326) (lf 129758144315562) (lf 126455514972206)) (node (lf 30238650343447) (lf 106115557105825) (lf 8389566573) (lf 16644595832)) (node (lf 87421577519247) (lf 794703) (lf 3490127) (lf 87421577519247)) (node (lf 129205167038635) (lf 1810525) (lf 10201563160) (lf 129205167038635))) (node (node (lf 13355835527) (lf 106115288719513) (lf 132506990739632) (lf 128655075131446)) (node (lf 118208171532435) (lf 1679555) (lf 3547567) (lf 128657222615126)) (node (lf 1008894837821505688) (lf 7852433491) (lf 3539297) (lf 1008894837821505688)) (node (lf 15906250925) (lf 123709890961569) (lf 95668115193886) (lf 15906250925))) (node (node (lf 96217938911371) (lf 102816351084699) (lf 2007157) (lf 133053390143546)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 3359023) (lf 16242221170)) (node (lf 1876137) (lf 14430134423) (lf 3457393) (lf 1876137)) (node (lf 106114751783081) (lf 1941733) (lf 11677319203) (lf 106114751783081))) (node (node (lf 10134659219) (lf 106115557187741) (lf 1892535) (lf 13825065027)) (node (lf 1286173) (lf 630859) (lf 3473729) (lf 136355683172466)) (node (lf 1384489) (lf 136904298930389) (lf 86871619387416) (lf 1384489)) (node (lf 6863008549520194945170) (lf 13282160193960349040680) (lf 16107462768) (lf 6863008549520194945170)))) (node (node (node (lf 1597575) (lf 828762948696850582) (lf 68727060930667) (lf 136351119769646)) (node (lf 47832446984211) (lf 106115489988768) (lf 68727329366077) (lf 123159127523406)) (node (lf 87421510402190) (lf 1728595) (lf 3293523) (lf 87421510402190)) (node (lf 129205167022219) (lf 68725987057693) (lf 100066027552796) (lf 129205167022219))) (node (node (lf 145138219417606) (lf 106115288604825) (lf 7852679267) (lf 12214829110)) (node (lf 7896026202252887867526) (lf 1876173) (lf 3490073) (lf 14362312790)) (node (lf 417827) (lf 14832836821) (lf 3342691) (lf 417827)) (node (lf 20267261994) (lf 15101264032) (lf 10603749406) (lf 20267261994))) (node (node (lf 113810124955783) (lf 103366643761306) (lf 112434676543674628493180980) (lf 13087801408)) (node (lf 10671595675) (lf 15638143177) (lf 3522863) (lf 128658296356966)) (node (lf 1026919682631073954) (lf 53332287348821) (lf 3252619) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 1612345848116297798) (lf 12483584058) (lf 132504104607913))) (node (node (lf 12013723795) (lf 106115557073053) (lf 66527500640313) (lf 15033172035)) (node (lf 121508719763613) (lf 15906611405) (lf 3178821) (lf 121508719763613)) (node (lf 12416524455) (lf 123709622395033) (lf 102264782405656) (lf 12416524455)) (node (lf 4094107701) (lf 136905372803273) (lf 1015843) (lf 4094107701)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 132507057627309) (lf 12214362166)) (node (lf 87421443301523) (lf 614467) (lf 3227907) (lf 131955220676686)) (node (lf 106113677910169) (lf 16309199059) (lf 3490135) (lf 106113677910169)) (node (lf 8633913991695749628042) (lf 15101304989) (lf 113260167282716) (lf 8633913991695749628042))) (node (node (lf 9597722763) (lf 4094124083) (lf 63228563054643) (lf 113262180548666)) (node (lf 828750302635278484) (lf 56630687948871) (lf 3473695) (lf 133055940280416)) (node (lf 1466531) (lf 14832803989) (lf 3506535) (lf 1466531)) (node (lf 97318524477583) (lf 8634112179769926238370) (lf 123155906297886) (lf 97318524477583))) (node (node (lf 927828394254614662) (lf 68723839311931) (lf 2040051) (lf 12885729344)) (node (lf 102815008776339) (lf 13893214411) (lf 3424567) (lf 15436054630)) (node (lf 56628540203047) (lf 66526963769429) (lf 3473785) (lf 56628540203047)) (node (lf 1466419) (lf 128108608643271) (lf 1597603) (lf 1466419))) (node (node (lf 14161436819) (lf 1581121) (lf 1693419987324829752) (lf 15436636262)) (node (lf 1302559) (lf 113813011087502) (lf 3293509) (lf 1302559)) (node (lf 15637881001) (lf 14832787659) (lf 113259898847256) (lf 15637881001)) (node (lf 16443154611) (lf 1925227) (lf 105564793733166) (lf 16443154611)))) (node (node (node (lf 319495) (lf 66524816023593) (lf 202317723697256) (lf 123157516910646)) (node (lf 100615985504407) (lf 1663171) (lf 3350935) (lf 123159664394326)) (node (lf 123705863938201) (lf 16309182611) (lf 3375457) (lf 123705863938201)) (node (lf 12684992683) (lf 123709890863261) (lf 133051376877596) (lf 12684992683))) (node (node (lf 13624270987) (lf 3959775259) (lf 16309313715) (lf 15369453626)) (node (lf 972878685320454292) (lf 113812943986823) (lf 3260709) (lf 15704342629)) (node (lf 1384611) (lf 1540279456911474710) (lf 3342697) (lf 1384611)) (node (lf 96768768655502) (lf 860261) (lf 131951999451166) (lf 96768768655502))) (node (node (lf 1812127763) (lf 68723839311917) (lf 1990887) (lf 131954281152576)) (node (lf 12550660251) (lf 13893197963) (lf 3350935) (lf 15704490090)) (node (lf 100617059360903) (lf 123709622509769) (lf 3219847) (lf 100617059360903)) (node (lf 133603213615283) (lf 15503777959) (lf 15033720928) (lf 133603213615283))) (node (node (lf 954862087250813074) (lf 21475369020) (lf 1024059) (lf 16107724912)) (node (lf 19193389082) (lf 6510207053) (lf 3342667) (lf 19193389082)) (node (lf 90068884532266470469812234) (lf 14765670602) (lf 126454038577176) (lf 90068884532266470469812234)) (node (lf 16443220149) (lf 130307900137643) (lf 117659421818926) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 47830836387863) (lf 869298094524989600) (lf 8389566557) (lf 1015875)) (node (lf 87971601793174) (lf 925775) (lf 3539279) (lf 87971601793174)) (node (lf 102816082649227) (lf 68725987057749) (lf 86871887822876) (lf 102816082649227))) (node (node (lf 11208417415) (lf 136902151184567) (lf 16175169712) (lf 131953610063926)) (node (lf 100615985488007) (lf 1679561) (lf 3383707) (lf 131955757547606)) (node (lf 1008911880453079196) (lf 6241820693) (lf 3162467) (lf 1008911880453079196)) (node (lf 15906349229) (lf 15101296856) (lf 100066161770526) (lf 15906349229))) (node (node (lf 113810124955787) (lf 846779546229620890) (lf 68727597867123) (lf 136351925076026)) (node (lf 32437673615371) (lf 8486466154191170060422) (lf 3440943) (lf 16644874360)) (node (lf 1482925) (lf 14430036119) (lf 3482023) (lf 1482925)) (node (lf 132503030849705) (lf 2007269) (lf 11678277678) (lf 132503030849705))) (node (node (lf 12013707411) (lf 103916399665309) (lf 1761463) (lf 13826023502)) (node (lf 1279072875734867994) (lf 761933) (lf 3506497) (lf 16241361010)) (node (lf 3825541159) (lf 123709622493337) (lf 10939990040) (lf 3825541159)) (node (lf 8929043885775664726162) (lf 13282196226605860028456) (lf 16241279011) (lf 8929043885775664726162)))) (node (node (node (lf 1204363) (lf 1515577) (lf 68727060930605) (lf 11677958190)) (node (lf 30238650327047) (lf 106115221553312) (lf 3162371) (lf 15369617486)) (node (lf 88521357631641) (lf 63227757764691) (lf 3359063) (lf 88521357631641)) (node (lf 6862972516324592599178) (lf 12839492372788570325020) (lf 102265050841116) (lf 6862972516324592599178))) (node (node (lf 1138699) (lf 136902151184553) (lf 7852679251) (lf 105565599039546)) (node (lf 7896026205551422750854) (lf 1876181) (lf 3391773) (lf 126458870415456)) (node (lf 811043) (lf 16443449557) (lf 3359079) (lf 811043)) (node (lf 20267261990) (lf 1859683) (lf 13087522846) (lf 20267261990))) (node (node (lf 113811198697607) (lf 102816283967642) (lf 136905641320661) (lf 113262583201856)) (node (lf 10537361555) (lf 127557845983430) (lf 3277107) (lf 131956831289446)) (node (lf 1368103) (lf 66526963769431) (lf 3375481) (lf 1368103)) (node (lf 864788446912544936) (lf 1612345848116297766) (lf 12885426211) (lf 864788446912544936))) (node (node (lf 14161207443) (lf 7084401006900703232156) (lf 1693419988130267224) (lf 15033983072)) (node (lf 121508719730837) (lf 1695823) (lf 3195205) (lf 121508719730837)) (node (lf 15637749927) (lf 136903761928345) (lf 105563317338136) (lf 15637749927)) (node (lf 12416622771) (lf 136905372803241) (lf 1335420) (lf 12416622771)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 1067481769849749676) (lf 13087719478)) (node (lf 100615582834835) (lf 680003) (lf 3285391) (lf 133054732320846)) (node (lf 123705863954585) (lf 14295916691) (lf 3539287) (lf 123705863954585)) (node (lf 1417261) (lf 14832803997) (lf 117658213859356) (lf 1417261))) (node (node (lf 11476770955) (lf 4094124059) (lf 16443662547) (lf 117660227125306)) (node (lf 972865490711134356) (lf 12027736546106338197510) (lf 3490079) (lf 136354475212896)) (node (lf 1859747) (lf 1761367) (lf 3539303) (lf 1859747)) (node (lf 96218744414351) (lf 8929260084949279064226) (lf 15369224222) (lf 96218744414351))) (node (node (lf 927837190347636870) (lf 68723570860061) (lf 2040039) (lf 15369502784)) (node (lf 10671579283) (lf 129206509478091) (lf 3473719) (lf 131957099724906)) (node (lf 100617059377319) (lf 66526963769369) (lf 3506553) (lf 100617059377319)) (node (lf 92487031319405306755432466) (lf 15504007367) (lf 13825761358) (lf 92487031319405306755432466))) (node (node (lf 7748434236364146507923) (lf 175926223011896) (lf 1121530463204868280) (lf 15704342595)) (node (lf 157232243359766) (lf 13893189774) (lf 3342661) (lf 157232243359766)) (node (lf 1044936280432255142) (lf 14832787611) (lf 117657945423896) (lf 1044936280432255142)) (node (lf 12685090997) (lf 7315742819) (lf 11677491246) (lf 12685090997)))) (node (node (node (lf 2617434119) (lf 66524816023577) (lf 132507057856689) (lf 12214640694)) (node (lf 118208171548823) (lf 1728707) (lf 3449251) (lf 14362124374)) (node (lf 123708011454621) (lf 8929188018558074372242) (lf 3440993) (lf 123708011454621)) (node (lf 11611234445) (lf 1008927826794610844) (lf 136349911810076) (lf 11611234445))) (node (node (lf 11476885643) (lf 103916399648939) (lf 16309182643) (lf 126456320278586)) (node (lf 1269787) (lf 118210990497927) (lf 3309861) (lf 15705350250)) (node (lf 1482915) (lf 1540279456911376406) (lf 3285391) (lf 1482915)) (node (lf 96218677297294) (lf 958565) (lf 133051511095326) (lf 96218677297294))) (node (node (lf 3422740499) (lf 68723839311901) (lf 1990871) (lf 133053792796736)) (node (lf 12550627475) (lf 129206509461643) (lf 3375425) (lf 133057014022256)) (node (lf 127005338427527) (lf 136904298930391) (lf 3416479) (lf 127005338427527)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 15436374118) (lf 102816619585683))) (node (node (lf 954862087519248530) (lf 21475369016) (lf 942187) (lf 16241279043)) (node (lf 19193389078) (lf 7583948877) (lf 3359055) (lf 19193389078)) (node (lf 102816082665643) (lf 14765670554) (lf 128653061865496) (lf 102816082665643)) (node (lf 1499191) (lf 129207851638955) (lf 123156980039726) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 129207784521898) (lf 131953073193006)) (node (lf 47832447000599) (lf 106115490054320) (lf 8389566525) (lf 1597564)) (node (lf 87971601793166) (lf 7584096333) (lf 3162451) (lf 87971601793166)) (node (lf 129205167055019) (lf 68725987057741) (lf 10940022812) (lf 129205167055019))) (node (node (lf 13355901063) (lf 106115288703129) (lf 16175136944) (lf 133053121708086)) (node (lf 118208171532423) (lf 1745097) (lf 3211529) (lf 133055269191766)) (node (lf 1008911880453062808) (lf 14564368595) (lf 3260771) (lf 1008911880453062808)) (node (lf 1433647) (lf 123709823844512) (lf 102265185058846) (lf 1433647))) (node (node (lf 113811198697611) (lf 103366643826858) (lf 68727597867093) (lf 12483264570)) (node (lf 87421711769747) (lf 14564270279) (lf 3457327) (lf 1015909)) (node (lf 1876141) (lf 972895731106496662) (lf 3277173) (lf 1876141)) (node (lf 132504104607919) (lf 1892455) (lf 12214255651) (lf 132504104607919))) (node (node (lf 14161191059) (lf 103916399599773) (lf 1117025763931635894) (lf 14362001475)) (node (lf 103914654638235) (lf 14832738507) (lf 3522881) (lf 16644014200)) (node (lf 7046897705) (lf 136903762026649) (lf 95667712540696) (lf 7046897705)) (node (lf 1482805) (lf 136905372803303) (lf 16241680498) (lf 1482805)))) (node (node (node (lf 1335435) (lf 35737953558581) (lf 132507057873101) (lf 102266795671606)) (node (lf 47830836371463) (lf 1597507) (lf 3187075) (lf 126457662455886)) (node (lf 106113677910173) (lf 12470512450370236071954) (lf 3424599) (lf 106113677910173)) (node (lf 8633859947400709554314) (lf 15101305045) (lf 105563585773596) (lf 8633859947400709554314))) (node (node (lf 2885902347) (lf 9150418326558640242840) (lf 7852679219) (lf 12482797626)) (node (lf 1253401) (lf 1026937276964864194) (lf 3359007) (lf 128657893703776)) (node (lf 1368227) (lf 14564368533) (lf 3424615) (lf 1368227)) (node (lf 166029410254886) (lf 106994141370980030466244642) (lf 113260301500446) (lf 166029410254886))) (node (node (lf 113811198828687) (lf 1548349) (lf 1103514964915290292) (lf 117660629778496)) (node (lf 10537361547) (lf 1663051) (lf 3309875) (lf 133056342933606)) (node (lf 30239724216359) (lf 53332287348761) (lf 3424633) (lf 30239724216359)) (node (lf 1080961229026328744) (lf 1612345848116068390) (lf 12886237248) (lf 1080961229026328744))) (node (node (lf 12013756563) (lf 851282596235411612) (lf 1693419988130267192) (lf 1876163)) (node (lf 6936696433977169445004) (lf 183623744045126) (lf 3227973) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 9150593986187843240136) (lf 10201096216) (lf 12416589993)) (node (lf 12685058227) (lf 132506789159081) (lf 100067235512366) (lf 12685058227)))) (node (node (node (lf 873787397950750854) (lf 66524279136281) (lf 1080994217999302828) (lf 113261912113206)) (node (lf 118207768879251) (lf 811075) (lf 3293443) (lf 136353267253326)) (node (lf 123708011454623) (lf 16309215443) (lf 3244381) (lf 123708011454623)) (node (lf 4094009387) (lf 14832738461) (lf 15369207836) (lf 4094009387))) (node (node (lf 10403045515) (lf 3959840811) (lf 16443662515) (lf 123157785346106)) (node (lf 972878684850667668) (lf 118211393167559) (lf 3522847) (lf 15033401440)) (node (lf 368681) (lf 48934106587159) (lf 3211625) (lf 368681)) (node (lf 96768768688294) (lf 8929278099347788546210) (lf 126454441230366) (lf 96768768688294))) (node (node (lf 7600842271574514024582) (lf 68723839311925) (lf 2040023) (lf 126456722931776)) (node (lf 102815008776331) (lf 15772262603) (lf 3506487) (lf 133056611369066)) (node (lf 96218610196615) (lf 123709622509781) (lf 3539321) (lf 96218610196615)) (node (lf 102816619602099) (lf 15504007335) (lf 14362001443) (lf 102816619602099))) (node (node (lf 29139004497941) (lf 175926223011896) (lf 1024115) (lf 15705071722)) (node (lf 157232243359766) (lf 13893157006) (lf 3162439) (lf 157232243359766)) (node (lf 1400875) (lf 14832722075) (lf 123155503644696) (lf 1400875)) (node (lf 12416622741) (lf 130307900334283) (lf 13087653934) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 106115288719541) (lf 16175169768) (lf 15369420854)) (node (lf 118207768879239) (lf 1859779) (lf 3482023) (lf 15369683030)) (node (lf 123708011454617) (lf 5973385299) (lf 3490145) (lf 123708011454617)) (node (lf 15906218155) (lf 1843297) (lf 10469998620) (lf 15906218155))) (node (node (lf 13624369291) (lf 103916399648923) (lf 133605898215603) (lf 128655343566906)) (node (lf 17044376608787) (lf 127008023109831) (lf 3326245) (lf 16108003440)) (node (lf 1417385) (lf 1540278906820018198) (lf 3375473) (lf 1417385)) (node (lf 106114751783085) (lf 1876195) (lf 136350046027806) (lf 106114751783085))) (node (node (lf 5570224147) (lf 106115557187765) (lf 1990839) (lf 136352327729216)) (node (lf 12550627467) (lf 15772246155) (lf 3408193) (lf 136355548954736)) (node (lf 8486285992611741450374) (lf 123709622509721) (lf 3383707) (lf 8486285992611741450374)) (node (lf 133603213631667) (lf 1908841) (lf 15704342563) (lf 133603213631667))) (node (node (lf 1237015) (lf 106115557171377) (lf 942139) (lf 16241942642)) (node (lf 88521357615247) (lf 647245) (lf 3440975) (lf 88521357615247)) (node (lf 129204361732267) (lf 14765605018) (lf 133051108442136) (lf 129204361732267)) (node (lf 1396146674501828646) (lf 129758144512202) (lf 11677769774) (lf 1396146674501828646))))) (node (node (node (node (lf 1335431) (lf 12416639155) (lf 1941613) (lf 133052584837166)) (node (lf 47830836371475) (lf 106115490054304) (lf 8389369917) (lf 117661569302606)) (node (lf 87971601760398) (lf 925793) (lf 3277139) (lf 87971601760398)) (node (lf 129204361715851) (lf 53332555702301) (lf 95667980976156) (lf 129204361715851))) (node (node (lf 13356032135) (lf 136902151184565) (lf 1990771) (lf 136351656640566)) (node (lf 118209782210711) (lf 1745101) (lf 3424537) (lf 136353804124246)) (node (lf 352291) (lf 14832804051) (lf 3309923) (lf 352291)) (node (lf 166029410254886) (lf 15101296800) (lf 105563719991326) (lf 166029410254886))) (node (node (lf 96217938911367) (lf 103366643826842) (lf 68727597867061) (lf 12885450816)) (node (lf 102815008792731) (lf 15638012103) (lf 3506479) (lf 1876092)) (node (lf 1876149) (lf 1777753) (lf 3309941) (lf 1876149)) (node (lf 132504104607917) (lf 57731273252903) (lf 12215148598) (lf 132504104607917))) (node (node (lf 10403111059) (lf 106115557138589) (lf 2039929) (lf 14362894422)) (node (lf 121506840682651) (lf 15906480331) (lf 3547567) (lf 121506840682651)) (node (lf 11879653543) (lf 136904298930377) (lf 100065759117336) (lf 11879653543)) (node (lf 7852171315) (lf 132506789404841) (lf 16644333688) (lf 7852171315)))) (node (node (node (lf 1597579) (lf 35737953558569) (lf 132507057873069) (lf 105565330604086)) (node (lf 47832447049751) (lf 581699) (lf 3195139) (lf 128656685744206)) (node (lf 123705863954589) (lf 14430150867) (lf 3473751) (lf 123705863954589)) (node (lf 8633913990596238000266) (lf 15101305037) (lf 13087506460) (lf 8633913990596238000266))) (node (node (lf 5033385995) (lf 1531963) (lf 7718199347) (lf 13087752250)) (node (lf 10330573028832560988180) (lf 1630279) (lf 3440927) (lf 131956428636256)) (node (lf 1400995) (lf 16443482325) (lf 3457383) (lf 1400995)) (node (lf 97318524510351) (lf 133606435250403) (lf 117658348077086) (lf 97318524510351))) (node (node (lf 783713206178758790) (lf 35738222026781) (lf 1117027413064843444) (lf 123158187999296)) (node (lf 12550643867) (lf 12175328511995280900106) (lf 3359031) (lf 136354877866086)) (node (lf 56628540153895) (lf 66526426882073) (lf 3449251) (lf 56628540153895)) (node (lf 1080969475564863656) (lf 1612345298024710182) (lf 1335363) (lf 1080969475564863656))) (node (node (lf 14161240211) (lf 864795044384964764) (lf 1693419988130136120) (lf 15435874371)) (node (lf 8117414157133615939724) (lf 13893189830) (lf 3260741) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 9150562459341049888920) (lf 13087473688) (lf 15637815465)) (node (lf 12148170901) (lf 9150634525732254580904) (lf 102266258800686) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 66524816023605) (lf 1974385) (lf 117659958689846)) (node (lf 87421443301511) (lf 1630403) (lf 3326211) (lf 13825441870)) (node (lf 106113677893785) (lf 14430134419) (lf 3318163) (lf 106113677893785)) (node (lf 11879686315) (lf 123709890928797) (lf 128653330300956) (lf 11879686315))) (node (node (lf 11476787339) (lf 3959840795) (lf 16309313747) (lf 12483076154)) (node (lf 972878685320454294) (lf 127007486189767) (lf 3178789) (lf 15436914790)) (node (lf 10773348927599370633250) (lf 1540279456911474758) (lf 3309929) (lf 10773348927599370633250)) (node (lf 96768768688270) (lf 827491) (lf 128653464518686) (lf 96768768688270))) (node (node (lf 1812111379) (lf 35738221912093) (lf 2039991) (lf 128655746220096)) (node (lf 10671579275) (lf 15772278987) (lf 3522871) (lf 136355146301546)) (node (lf 127005338443943) (lf 119311441764505) (lf 3187075) (lf 127005338443943)) (node (lf 102816485367955) (lf 127008828350631) (lf 14362632278) (lf 102816485367955))) (node (node (lf 46731190542357) (lf 175926223011896) (lf 1024107) (lf 16107044931)) (node (lf 157232243359766) (lf 113813011087502) (lf 3244363) (lf 157232243359766)) (node (lf 25841543503883) (lf 14161633435) (lf 15369175064) (lf 25841543503883)) (node (lf 12685058197) (lf 130307900334251) (lf 113261375242286) (lf 12685058197)))) (node (node (node (lf 11208351879) (lf 106115288719529) (lf 132506990739632) (lf 126456051843126)) (node (lf 100615985488019) (lf 1459221260487196738) (lf 3514795) (lf 126458199326806)) (node (lf 864779649745649816) (lf 6241820755) (lf 3514795) (lf 864779649745649816)) (node (lf 12685025453) (lf 193520556802136) (lf 10940039198) (lf 12685025453))) (node (node (lf 13624500363) (lf 103916399583387) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 17044376608779) (lf 118211393151111) (lf 3244331) (lf 16241279077)) (node (lf 1482921) (lf 14430134471) (lf 3441009) (lf 1482921)) (node (lf 132503030849709) (lf 1908965) (lf 10604216350) (lf 132503030849709))) (node (node (lf 5570453523) (lf 106115557187757) (lf 1892567) (lf 12885917760)) (node (lf 6862900449933387776138) (lf 8634004080183119200394) (lf 3440961) (lf 16107143280)) (node (lf 8486322021408760414342) (lf 119311441666201) (lf 85772107743256) (lf 8486322021408760414342)) (node (lf 133603213598867) (lf 66528037642343) (lf 15704809578) (lf 133603213598867))) (node (node (lf 47830433718291) (lf 106115557171361) (lf 876603) (lf 16643981379)) (node (lf 88521357582479) (lf 7584096335) (lf 3457359) (lf 88521357582479)) (node (lf 102815948431499) (lf 14094516378) (lf 136349643374616) (lf 102815948431499)) (node (lf 1396146674501828630) (lf 129758144512170) (lf 15369355310) (lf 1396146674501828630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b2295c55d0a55 0x1b9e26d84ad8aba 0x153c26146e981ee 0x1bb601b82f28dd7) (w 0x9e2377c55d09b5 0xdc02746f18dce 0x11b424e85508de7 0x128427245518a5e)) (q (w 0x9ec24f84e289cb 0x2ec12346f58966 0x1be62a7854c8def 0x1bf623686fb89be) (w 0x14fe2a6854f0a7d 0x13021afc35f0559 0x153c28d46ff8aba 0x11aa381c54d0e03))) (q (q (w 0x12b428c470587be 0x9ea384c0fb0e0f 0x11bc2a6849b09be 0x1c362a784de8e17) (w 0x1302297c49d0a5d 0xb5c1bc470f8dde 0x1c4e15e82ee8e23 0x12d238ac03505e5)) (q (w 0x6140dd44b58942 0x1c660a881a68e2f 0x14f238dc1750491 0x150c258471d8dfe) (w 0x25c083471f898a 0x4c40ef80148e43 0x1c9605381088e47 0x1062393c21303f9)))) (q (q (q (w 0x10241ef84710a7e 0x14fe38f80f88813 0x9dc07c824d0ded 0x128c24e84db0962) (w 0x3ea260c4c1098a 0x7ac0f046f78102 0x1cae08e83a48e53 0x1b9e13c86e701f5)) (q (w 0xea2396c2250291 0x134082472f86d2 0x199c2eb80148e63 0x147628f851c8e67) (w 0x150c27f473589c6 0x150e0e4828a89ff 0x1342280c51f0a01 0x33400a47378936))) (q (q (w 0x33c31785c90196 0x17ac34280148e73 0x19242e680148e77 0x176433580148b9b) (w 0x18bc2e480148bb3 0x19ae114872c8b93 0x13121abc35706bd 0x13840d5835f893a)) (q (w 0x3c00980de898b 0x34c06b80148e5b 0xa6414d83788e7b 0x1d062ae84ce8e7f) (w 0x136a3a1c6fb08dd 0x1d1e10087458e82 0x8043a4c49f09a9 0x153c286474b8966))))) (q (q (q (q (w 0xcec3a7c4af0e9b 0x1d4e2ae850a8ea3 0x1cdc25747558a96 0x12cc3a482028eaf) (w 0x184c2e380148eb3 0x128625084c88b8f 0x6f414444c98356 0x185c10986a68eb7)) (q (w 0xd2c313475d8c9a 0x14623afc6190c2e 0x127c25947618ea6 0x1bbe377850a8ec7) (w 0x186432782130d65 0x9740e081488ecb 0x18cc34e85d70bf2 0x10c0824767833e))) (q (q (w 0x19aa3b5c0d50ed3 0x522335c6c70bd6 0x1b1c2f5860b037a 0x1dbe3a880f48edb) (w 0x12cc0d5849f098d 0x74c24984ca893f 0x70430544938972 0x175c0a444b38eda)) (q (w 0x13a414f44b98d3a 0x1b1c2f581488baf 0x4dc24c84bc8bd7 0x12f602081048933) (w 0x3443b6c0910205 0x1dce06e82488ee3 0x9e23bac6ff0a31 0x10c2e647778e6a)))) (q (q (q (w 0x1dee0c281b48ef3 0x1df606a80410211 0x4223bcc7790c95 0x714142477f809a) (w 0x1e0e26282788f03 0x13ea3c2c0d30205 0x1d5c07944fb8aba 0x1e1e27f84b081e7)) (q (w 0x1e2635183e50d3d 0x1ea375c6eb09a1 0x1e2e0fb833101d6 0x3ea3c6c2970585) (w 0x16842fc87518ea2 0x186030878a8f1f 0x16723c5c54f09f9 0x182a3c8c251049e))) (q (q (w 0x3ea3c9c58704b6 0x17d400a46f58dea 0x174c00a47958b86 0x1c7c07d45d38cc6) (w 0x4b40ae47978356 0x54c0e081b882bb 0x9740ea82448f33 0x1e7616484248f37)) (q (w 0x182224ec49d0a81 0x10022a0c5f90696 0x8b23cfc1990346 0x9ea3d0c13d0286) (w 0xc241bf47a3898a 0x136c13d47a5859a 0x5c421244a38946 0x1ea608581028f4f)))))) (q (q (q (q (q (w 0x1eae14b829905dd 0xcfe177833f06fd 0x1b323d6c3c10825 0x1a923d7c45f08b6) (w 0x1ebe3d7869f08b2 0x91a3d8c02505e9 0x6b23d9c1eb03e6 0x6640c646eb8dd6)) (q (w 0x122a3dac2470496 0x425b87b78aae 0xcb403d47b9826e 0x2c405b825d065b) (w 0x115435247bb850e 0x116c35347bd88a2 0x1a923dfc7bd0dc2 0x18923e0c61708ba))) (q (q (w 0x1f063e0846308b6 0x1f0e0d4870f04f1 0x122e246848b0001 0xbd2246c2d905e5) (w 0x65c0c747c5804e 0xe6a3e3c1bb0372 0x128c26747c9864e 0x9da267c1ff0947)) (q (w 0x4bc0dd47cb849a 0x1f1e3e387cd825a 0x1f3e10882130afd 0x1f462f682130be1) (w 0x11ba3e9c0d906f5 0x5441e747d5842a 0x4cc1de83b28faf 0x1f6e02481068fb3)))) (q (q (q (w 0x1f7601d803d0809 0xbda203c40707fd 0xb5c19f47df85ae 0x1abe18186ae867f) (w 0x1f8601b80390809 0x9ea38ec71d0355 0xc1c34847e38426 0x1f9638184708d23)) (q (w 0xeca3f3c2130b4d 0xeca3f4c45308a2 0x1a223f5c45d08c2 0xc5c1bf47ed8d22) (w 0x1ac08147ef81b6 0x1fce3a281fe8fe3 0x3cc0ff47f584ee 0x1fe610a80810fef))) (q (q (w 0x6da3fdc0db06f5 0x6da3fec199033e 0x8c0af47ff82ce 0x20060db81bb02ce) (w 0x200e084834106fd 0x1d7410a81110ae5 0x87c142480583f6 0x126c26881fc900f)) (q (w 0x1c3413b449b83a2 0x1c3606c824a89a3 0x202614c829b06fd 0x141627485570a09) (w 0x1e52405c1150205 0x174a406c049009a 0x34c40685f7008e 0x203e0838103006a))))) (q (q (q (q (w 0x1ed2390c0490e41 0x5ca3dac24b025e 0x5d41254811858e 0x205610a865c9027) (w 0xdfa40bc3770211 0x153c2964819862a 0x20761c782ac9037 0xde2129c2530b19)) (q (w 0x1243bc481f871e 0x34c08447798c96 0x208e0a181ce9043 0x1074211816f07dd) (w 0xd541ac82ac904b 0x20a61b382ac904f 0x2072172c2e506f5 0xd3c237482b871a))) (q (q (w 0x20be1af81a8905b 0x52418c04d05ed 0x7fa2b1c56f0ac6 0x7cc144456f8e6e) (w 0x1edc27448338516 0xa1a3dbc29f0002 0x1ca639481e103da 0x5241ac1f9089d)) (q (w 0x4541d341398272 0x20e60ee824a906f 0x80a41dc25f0491 0x2044161483d8dd6) (w 0xec61de83b09023 0x18123bbc777073d 0x44c3b8483f8606 0x210e16b82ee9083)))) (q (q (q (w 0x4da422c34d073d 0x124e0f3842d0926 0x3dc423c707073d 0x212e05d88498702) (w 0x3da172c2e506fd 0xf5c3ec484d8106 0x116c22f83b287af 0xde401e82de8767)) (q (w 0x1d5c07d484f86f6 0x96c13b485183fe 0x1d0e3a1827690a7 0x91a209c2e90825) (w 0xfec125485581b2 0x107a42bc0d906fe 0x45c14348598392 0xda41b182ac90b7))) (q (q (w 0x217e10d827a90bb 0x104a1b0c3611051 0x20a6212841d0342 0x7c60f881f90489) (w 0x1c523ffc7ff0375 0x3240824715807a 0x218e16e840490c3 0xbb23a4c7490a21)) (q (w 0x2196286854f09fa 0x7fa433c1d103fd 0x1c041cf47578eae 0x21a619d87018a1a) (w 0xce4435c74f01f5 0x21be047876e90db 0xa7a438c1891071 0x59c0ae44f389e6))))))) (q (q (q (q (q (q (w 0x21d623c85ee90e7 0x1c8c43a487781b6 0x21ee130885a90f3 0xe7a43ec0bb01ed) (w 0xe8c2fd487f8702 0x220e02181089103 0x1442442c3070c09 0x23c42448878a3e)) (q (w 0x117422885ed0a82 0xe342fd845b0bf2 0x1cf41bc80bb0b42 0x1cf62fa85c306fe) (w 0x161c29084e510a5 0x42c1cf85f10fa2 0x17da424c1030222 0x139c26b488985fe))) (q (q (w 0x139e42f85f089af 0x17d41978879087d 0xd1c2a0888090f3 0x21e443b837a9117) (w 0x182c2e185f5002a 0x1cf639e83f505ba 0x21de179802105dd 0x21e62fd86051112)) (q (w 0xb5c2fb83011101 0x2236195832f06f2 0xa1a424c0971091 0x13442a6488f823a) (w 0x9040c544d188e2 0x212a2a6c439080a 0x17bc42b85a1011e 0x103c2a6843f08f2)))) (q (q (q (w 0x182c2fd854110f2 0x170c1bf8379071a 0x17e422e85ed0006 0x1cf4446845108b6) (w 0x212e1a383a28a9b 0x3640f081430829 0x2ec425886f0b42 0xbfc2fd838d06f6)) (q (w 0xa9c2ff85c30c0a 0xac421f845d0bda 0x78622d85f90bee 0x12bc43f887d06f5) (w 0x14342ae854f0a32 0x1436047833b0a16 0x21242b2808510d1 0x168406c837b0702))) (q (q (w 0x150443a85ed0a1a 0xa12286c6090bf2 0x7fc10587d10392 0xcec288851f09aa) (w 0x8f40a485a1011e 0x17fc2e181d901b2 0x212c43a81d10bda 0x14342fd838d06f6)) (q (w 0xac40f0840f0c16 0xfd416b843f0bee 0x17e4304888d0a9a 0x1422e845b08a2) (w 0x78622c86010e7a 0xb0e17788770585 0xde2286c70701f1 0x78415682e905ce))))) (q (q (q (q (w 0x17ea0f0c5ff0bea 0x3da2a6c605060e 0x155c27445c3811e 0x11141d6829f0a46) (w 0x152c29887050792 0x142c288855d0a3e 0x13a615883df066e 0xf22285c3110559)) (q (w 0xbec274451187be 0x146c3a6833885f7 0x1576206850a89d3 0xbea276c4ed053d) (w 0xb0c30585f71116 0x17042f982e705d2 0x18041f885f50bfa 0xbee30286090bf2))) (q (q (w 0x1f4410a811d0ac9 0x221444045c18bda 0xbec1568325064e 0xc2421385f50bfe) (w 0x114422d845903c2 0x17d42ff81e10aba 0xbee16982c283c3 0x17c22aec8890bea)) (q (w 0xb5440f473d8f26 0x15762ae86048fa3 0xea2278c4f1053d 0x86c13b481f822a) (w 0x17fc0f088249093 0x1416282829e90d3 0x7fa43cc0dd06fd 0x1e2c296487d811e)))) (q (q (q (w 0x1e2e158886e8a5b 0x1e2c2d080d910e9 0xe341bd884b0176 0x17dc305845d0bda) (w 0x1e2e300845b0bf2 0x21d61d383290751 0x15343c5838d0e21 0x21fe13082468f17)) (q (w 0x20943c54881818e 0x1e2e22881e10bfe 0xab2442c0690205 0x17fc2fa878b0fa2) (w 0x17ec412855c9113 0x17fc3c582ad1112 0x114422d81e10bea 0xf9420e455d88b2))) (q (q (w 0x222610d87428f17 0x1f62445c21104f5 0xa5c1eb47d9853a 0xec609983b087af) (w 0xed2226c3c30899 0x4c40f143b58266 0x62e097818a83c7 0x6320c7c12f031d)) (q (w 0xa6c18d418d825e 0x57e096815e8637 0x113a160c2970581 0x4bc0c8444f8786) (w 0xb7e14c82de8323 0xfba20ac3c10829 0x10c40643ef877e 0x1fa609987e8901b)))))) (q (q (q (q (q (w 0x20d23f5c1330fd5 0x4cc1d94835865e 0xf861dc83e08767 0xb3a224c3bb0891) (w 0x49c0bc42cf8522 0x5e61dc83e2824f 0xc320e9c12903a5 0xa3c159430d8526)) (q (w 0x4ae09583ac8567 0x20021d6c8050d4d 0x4c439443e38f9a 0x1f3614b88108e53) (w 0x21ddc3bb0925 0x125c0004493892a 0x123e2478000892b 0x4da000c4910001))) (q (q (w 0x12ec09b4491896e 0x125e275829e826f 0x12aa14fc4ef053d 0x153c25344ab8ab6) (w 0x12a628f84a8894f 0x13d225bc5570a45 0x156424744bb8aae 0x125e2ac8496891f)) (q (w 0x13b2000c5490001 0x14ec29244eb8a92 0xa7e29d829e89db 0x124a277c5170a11) (w 0x145c27844938a2e 0x125626c849489e3 0x52096c12d0029 0x4cc00a413b8276)))) (q (q (q (w 0x4be09780148267 0x52098c1310029 0x167c00a44d98b9e 0x14262ed801489eb) (w 0x5228bc5e50029 0x161400a451f8bc2 0x14962f380148a47 0x52200ac5df0029)) (q (w 0x340a44007800e 0x460088148801b 0x4aa0a4c5d10291 0xec2095c3b7052a) (w 0xef41da43b7853a 0x14ee14e87e8876b 0x20d22a4c29d0fd5 0xa741d943c38786))) (q (q (w 0x4ce14e81328767 0x52226cc28d09b1 0x16ac27a41498cda 0x1426338850889eb) (w 0x147a28bc67d0a2d 0x163c291451f8cf2 0x149634085248a47 0xeea00ac6750029)) (q (w 0x142c2ae41298252 0xff21ddc5ff0bea 0xeec21b854f85aa 0x10920f0c55d03c2) (w 0x1eb40d0813d07de 0x3400381308777 0x156612782768aaf 0x139a2adc08110a1))))) (q (q (q (q (w 0x1d5419c44e7822a 0x20c07d455d88de 0x163e16882c28b0b 0x137c42684e70b41) (w 0x7fc26a87370ec6 0x159421f808503a2 0xe8c2e083630656 0x116c2fc83b110ea)) (q (w 0x2ec0f084510c12 0xab41c6831106f6 0x11742f685f50bfe 0x1684047878e83c3) (w 0xd1c1b782b10226 0x163c1d383a30bee 0x17e40f082a7071e 0x117422d84510bda))) (q (q (w 0x3e20f0c6010bea 0x16821b1c2ed0f0e 0x96424c44e781f2 0x173e01b818c8b3f) (w 0x174626d84ad01f1 0x176e13d86fb08e1 0x3400880070f29 0x78622c81e08bbf)) (q (w 0x9da2f0c08f0de9 0x2142ae45e589ca 0x179e0ce84148abb 0xce2336c3fd080a) (w 0x7c0964671810a 0x157610a855c8cf3 0x14da340c4e50f95 0x20c43646fb89e2)))) (q (q (q (w 0x14d41f047cb869e 0x1c5443b87948a6b 0x11ec30147e986ee 0x200626d885e8fd7) (w 0xa2c143819f0399 0x35c0698794900b 0x71c12f82889023 0xc241668378906b)) (q (w 0x19b616b866c909b 0x17c22efc5ff0bbd 0x5941f048518eee 0x21d622f882490bf) (w 0x1cf608581110e79 0x107224bc4970a69 0x13bc2934535858e 0xcec02e830c8a4f))) (q (q (w 0xb9c16f405d866e 0x17f4282805c911b 0x217c237405d8be6 0x14541c5450588d6) (w 0x10342a7438b89d6 0x9dc39a839e89d7 0x37416e837c8a2b 0x17f6384839e8a9f)) (q (w 0xe7a384c08f01f5 0x33c12344e989d2 0x22461c4839e90bf 0x924449c1ed03c5) (w 0x7fa44bc24b112b 0x7440ee85ed042a 0xdf4037831a83bb 0xe3c16a87d11133)))))))) (q (q (q (q (q (q (q (w 0xac419b47d1854e 0x1e4e3c988489137 0x21430082b10675 0x212622e85ed08b2) (w 0x10fa44ec1810829 0x91c122837307ee 0x11040e485df04ba 0x1e4c0ee846f0be2)) (q (w 0x1d4c27284d70a96 0x214207833b0a26 0x1e742b2841d042a 0xe441a383690592) (w 0x17b40f083a70752 0x1bbc19d41dd88ba 0xda42b2808504f6 0x2122164c3a31096))) (q (q (w 0x16840898565069e 0x136c25687530e12 0xb241c8858710a6 0x18242e085ed03c2) (w 0xc042fd860708ba 0x23c1a7878e8593 0x45408e85a10aca 0xac40ee82c90be2)) (q (w 0x11742f684590c02 0x11dc30185f90c12 0x11d430384790bde 0x77618085fb0c16) (w 0xb26202889d07f9 0xa1c05b80610171 0x2e60ee883e80c3 0x77630584750c0d)))) (q (q (q (w 0x7721fbc3590751 0xdf205cc0b908b6 0xe4c156458785be 0xba42f34393872a) (w 0xbb21cac3fd080a 0x10341fe45c18562 0x17c61f482ac8bcf 0xd961b583650559)) (q (w 0xde21b5c40d0839 0x1b40f1478f9132 0x182a3c9c2450492 0x5b4212483f88ea) (w 0x212620e840f0bbe 0x3da425c1f90899 0x36412448998102 0x227e12f8284913b))) (q (q (w 0x772450c4770c05 0x124205cc0b908a2 0x1e3a0eec12b096e 0x12463368395054e) (w 0x228e17782c50585 0x228a192c3250e21 0x11ec30188a585ae 0x17dc2fa845308aa)) (q (w 0x139a453c6070172 0xc241bf80bb1022 0xbbc43b82af066e 0x20460ce818a89cf) (w 0x1242338c34d0ce1 0x1134239449185ae 0x19b41cd82631092 0x36c1bf8071048e))))) (q (q (q (q (w 0xdc3ca878f0316 0x21dc15182a5058e 0x17d416182ef05e6 0xb5c20283fd033a) (w 0xe4e1c9837c889b 0x114c05c844d0bed 0x229c2ff853b08aa 0x11343f58606889b)) (q (w 0x229e3768404889b 0xca419248a985b6 0x22ae15b82ee864b 0x1e522f3c2d30bcd) (w 0x22a443b818b0fde 0xb5c1fe8405033a 0xdf403787e88317 0xe7a0cec2d70e22))) (q (q (w 0x62c2fb47038e06 0x1fac2ff83b30172 0x139c2fc418b8c0e 0x17ec226818b0a82) (w 0x181c23d860305ae 0x148425a80b90bee 0x15041cf85190ea6 0x62e2fd844d0316)) (q (w 0xc1417782af00b9 0x1d4c37c8705088a 0x17616b85190a36 0xbca182c06d06f5) (w 0x36c1bf42db85b6 0xa8c17d444d8632 0xa8c153836c85f7 0x209417383ba86db)))) (q (q (q (w 0x139e1f388588777 0x180a388c1df0495 0x17dc1cf847700ba 0x180421386050172) (w 0x114422c886880bb 0x18041dd82c28c03 0x2e42fb85ff0bea 0x1504304860b00ba)) (q (w 0x116422d85f908a2 0x2e442185f68beb 0x2cc0fa88488bff 0x1cf44284601816e) (w 0x16842b286010222 0xcec03e808f010a 0x17fc15782c7058a 0x17b41cf85190ea6))) (q (q (w 0x1824305805d0bea 0x116c2fc84510a82 0x17ec0c5845d08b2 0x67202ec60b1142) (w 0x2e42fb805d0702 0xbd202ec60b1142 0x27c081418b8572 0xc243a6833c833b)) (q (w 0x23c384837f095e 0xad42d087150bf2 0x17b44068795055e 0x113443b82ef05e6) (w 0x180c2f782d708ba 0x2e42fb847708f2 0x20fc30381e10c16 0x50c0e6405d80ba)))))) (q (q (q (q (q (w 0x4ac1e440b9827e 0xad6180861483c3 0x185215cc1750351 0x86c31345418606) (w 0x16860c2824a8acb 0x18322f6c1890495 0x86c28a45ef88f2 0x1c3c0d4451586a6)) (q (w 0x17de37880f88beb 0xe5e1cc83970559 0x92a2fdc0d906fd 0x180612485ff83da) (w 0x1874008800d0b8d 0x181606782488c07 0x922301c0070c05 0x110c2354609830a))) (q (q (w 0x34c04881088c17 0x1ffc0af81ba8e7b 0x1fa601381ba8f2b 0xde23f5c3291039) (w 0x1d42037c37d00de 0x43c08247518106 0x13417a480d818e 0xec421f8464903b)) (q (w 0x20fe0ec82448763 0x171a424c0271039 0x180a428c0d501a2 0x8a414546038c3a) (w 0x21a6112828690b3 0xf7c2ed426784ce 0x22861ec815e8bb7 0xd0e01283430151)))) (q (q (q (w 0x6d2456c16b02bd 0x1b412248af82ae 0x8a430148b18492 0x11e42244603844a) (w 0x79c266854703a6 0x16e418385b083cf 0x1a400e8130899b 0x132626485328a8f)) (q (w 0x2082459c151079e 0x7b413748218142 0x9ea45bc19f116b 0x1a409847478e8e) (w 0x1d1e10887469173 0x1a223c2c0a10f09 0x6543dc48bb8606 0x1ee60c18896832b))) (q (q (w 0x22f6097812d0375 0x22fe14b82991061 0x924125825d03c5 0x101440883fc9183) (w 0x230e05081029023 0x23162b980a10ac5 0x1d1a463c2d70809 0x1c3c0d348c982a2)) (q (w 0x23360e3889e9197 0x1052467c41d0d79 0x1ac08448d18346 0xc9c1be48d381a6) (w 0x2a246ac8790636 0xc6a46bc0030016 0x54435548d9864e 0x1e36163878c91b7))))) (q (q (q (q (w 0x101246ec3e90839 0x18c2173c3ff05ce 0xbfc32548df8606 0x236e46d861891c3) (w 0x1e5a471c08f0dcd 0x239e0a888e5811e 0xce2474c2b10ea1 0xbfc30c48eb811e)) (q (w 0x1ad2476c6150c46 0xffa477c63508f2 0xbfc2d848f1881e 0x193a479c5b90b5a) (w 0x92247ac659060e 0x234617383ff11a2 0x1b0400680070a2d 0x7040de800691ef))) (q (q (w 0x3400385c891f3 0x34c3b648fb8c72 0x23f6181863e8edb 0x1c097812d0369) (w 0x19e247fc149001a 0x19e60db81b5006a 0x92247dc01111f5 0x22c433c490181aa)) (q (w 0x23fe00888fe9207 0x5ec481c9030491 0x1c00684f4920b 0x16ce2d980110b66) (w 0x1c00680110b99 0x11c2e649078ca6 0x242e180864e9213 0x192a484c0411211)))) (q (q (q (w 0x243e327890d8602 0xdfa381c70308dd 0xac4326491180e2 0x7cc12249138caa) (w 0x5b40b481b4922b 0xb9402682de82d3 0xc0434b491786fe 0x246e18086929233)) (q (w 0x1ff60bd87fd0491 0x1a4248ac1eb1229 0x44c08346918602 0x247e181851e923b) (w 0x230a46fc8df0c7d 0xb9416f48c381a2 0x11c08442df86fe 0x2082491c0a51243))) (q (q (w 0x248c0978317122e 0x6140c180d91012 0x245e48c86b49043 0x1abe3f686910d5d) (w 0x1fb63d981e3048d 0x922492c3010d29 0x249e06a8105006e 0x249c0828547048d)) (q (w 0x2dc19680b08a8f 0xc042b8432d812e 0x24a60c28404924f 0x1a1a1d8c4590761) (w 0xc0c345492b8602 0x2c3f882de925b 0x24be180868e8fe3 0x6e2498c22b0515))))))) (q (q (q (q (q (q (w 0x23c2499c01d0046 0x3341be493582fa 0xf7c20c40cd85ba 0xf601e80de926f) (w 0x109206fc3010b59 0x70c212493987d6 0x24f6067837a9277 0x157249fc4790b7d)) (q (w 0x24fc2d2455d869e 0x190c1a785688b4b 0x189c1a78566927f 0xd2c1a785749283) (w 0x15fc1a686b29287 0xd4c2b949459286 0x251435389478d32 0x15f41a686b0928b))) (q (q (w 0x6e401b81b49293 0x253642e83a89297 0x22f24a7c4590b75 0x60c45c49518142) (w 0xdea4a9c2470492 0x6140f849558702 0x25661c883a692af 0xed24adc8270751)) (q (w 0xef429d43b5853a 0x15261de85488a77 0x212a1d9c3bd0765 0xf04209432f865e) (w 0x180e11086028827 0x2282133c11704cd 0x250c4a34027804e 0x155e00885569097)))) (q (q (q (w 0x213a0f3c42d03cd 0x115443a48a18e7e 0xcb609f832c90eb 0x163a3f8c0d30fe1) (w 0x5242ab458f8546 0x1ee600587b88aaf 0x113a196c0050659 0x18e447d494384ba)) (q (w 0x23ee16b82f28c73 0xa124a3c3010b21 0x87447f495d843a 0xa8c3d6495f843e) (w 0xf3615883cc92c3 0x258e10f821d0bbd 0x107e1df83c1083d 0x259634b82b10da1))) (q (q (w 0x57609f846102b9 0x6724b0c96107dd 0xfc17940c5818a 0x25a601d867892cf) (w 0x25ae36883df0dc9 0x22f204cc0990205 0x1ec24b6c09f0146 0xb9c20a496f8096)) (q (w 0x4445e497187fe 0x34008850892e7 0x8740e081bd11f2 0x149235bc6b70caa) (w 0x1b0c003800d0022 0x6f410e822312eb 0x110c354422382da 0xb5c43b49778d4a))))) (q (q (q (q (w 0x25ee11d820892f3 0x23fa4bec17d0369 0x91a4bfc25f04ba 0x724403498180ce) (w 0x260e1f68424900f 0x1b1a4afc3bd12bd 0x1b0e36186c10886 0x149439d844311ed)) (q (w 0x1b0c003800d0022 0x1b0e18186928887 0xc0c34b46c78db6 0x340088132930b) (w 0x155a4c3c3bd000e 0xd841d1498983aa 0x25064a086169317 0x228e451829705dd))) (q (q (w 0x244606d8911048d 0xb224c6c1851205 0xb2614e82990542 0x2f605f80bd0929) (w 0x21e24c7c0cf06f9 0x9944c4487985ba 0xa1a4c8c24b0492 0x19c12549938242)) (q (w 0x25c40d083fe932b 0x25864b084248343 0xf2a4cbc30912a9 0x704457499987be) (w 0x267606d86789337 0xb0a2d6c2b10b59 0xa5e16b8843052e 0x116c23b85b701be)))) (q (q (q (w 0xfb41f384750b76 0x16cc0e485bf084a 0x16ce2d8825f04ba 0x13324cfc4770b6d) (w 0x11d44a744cd8b66 0x47403083a48b67 0x266e0c2899a80c3 0x8a44d0c11d0515)) (q (w 0xcbc1d084729347 0x24540b48986865f 0xec01f881882d3 0xccc05288c48077) (w 0x13162628274918b 0x15dc00680110ac5 0x522b1c577000e 0x1aec008800d000e))) (q (q (w 0x44003812e934b 0x3400385d2934f 0x1072345c68b0022 0x5e24d4c3bf0782) (w 0x107c47f46fb8df6 0x26b603882de9357 0x26be23e847b0c79 0x26c604780810ae5)) (q (w 0x26c42b380830c2d 0x1dd63ba81a89367 0x1e5a47bc01111ed 0x54436749b582a2) (w 0x23c10049b78c4e 0x10a621483ca9373 0x16c24ddc175034d 0x20bc25849bd8f2e)))))) (q (q (q (q (q (w 0x26fe1af82b8905f 0x270635a84750d61 0x1fce10887f31115 0x4124e1c1550371) (w 0xc1c34c49c5822a 0x77622381dc938f 0x40a2cfc2550b3d 0xe0c27945478a8e)) (q (w 0x122420c4383870a 0x6243b9438588da 0x12260ba87c28833 0x1ba279c0f90b5d) (w 0xfec1bf477385ae 0x12e24e4c319087e 0x11b24e5c1c3037e 0xb5420049cd888e))) (q (q (w 0x13447d49cf881a 0x101e1d5840693a3 0xe9a4e9c2290971 0x25324eac3910236) (w 0xc0c343494d823a 0x2766228875c93af 0x17da4edc8ad0849 0x22b2127c0c1049e)) (q (w 0x1ba413948ad803e 0x12b411b80f684e7 0x12bc118856e8dd3 0x260c156423181ee) (w 0x260e08c83a68adf 0x2162447c225111d 0x229c40848598222 0x5e41e548a785ae)))) (q (q (q (w 0x1e7417482ac82f3 0x11e435442e98846 0x4ac0bc479d8c66 0xe641b083a882f3) (w 0x740294399874e 0x1bae375872693bb 0x16ba224c5450891 0xca417445459366)) (q (w 0x109420885f085d3 0x11f43e043298846 0x1b5c23b86e48823 0x277e10982768be3) (w 0x183a4f0c34b1249 0x1d8c38449e38e12 0x279e4dc89e589aa 0x120c3a149e98426))) (q (q (w 0x37e38480de93d7 0x1b7a4f6c2130bc1 0x27841cf49ef860e 0x92c0cc826e93c3) (w 0x1c7c0d649f1848e 0x11ec36c471f81f6 0x136c256870893e7 0x17462e8827a93eb)) (q (w 0x27de14782930679 0xe7a4fcc82f0e11 0x83c13d43838706 0x23c3ab85c2841f) (w 0x91c12688e293f7 0x11dc23a86d491c7 0x1f5e15887d693fb 0x92a417c82f01f5))))) (q (q (q (q (w 0x27fe0c28249116a 0x6ea423c8470e11 0xd2c4234a018096 0x251c1c489189407) (w 0x1a324f0c9e1128f 0x11d428b468d8602 0x1892503c73b140b 0x11dc3144a0988ea)) (q (w 0x27cc3714a0b8c42 0x283623a86e093e7 0x16ea507c4770cad 0x15942b34a1188ea) (w 0x20542b545658f9e 0x2142b047cf8f9e 0x23c240ac3331366 0x11d42c04a138302))) (q (q (w 0x285e23a857c942b 0x11d42f54a198b02 0x52400689a69437 0x18643b285e0934f) (w 0x1d3c3844a1d8c9e 0x23de36088f6943f 0x2232244c24d0911 0x1a82446c03f07f2)) (q (w 0x11d43524a2188ee 0xbe41a885d69447 0x28963f186e486a3 0x16c2513c2130de9) (w 0x17c0944a1d943a 0x28a629f81a88253 0x27aa515c1810f25 0x11e431f49eb890e)))) (q (q (q (w 0x11e434b4a2d8dbe 0xf9c2124a2f8c62 0x267e4cf85be9463 0x1b4a1e6c1510799) (w 0x91a369c6df08ee 0xd2c3054a3383b2 0x1312305c6930d2a 0xbfc34b44c582a2)) (q (w 0x28de13184b8946b 0x28e630a82130d29 0x3400380110a45 0x1c008851e8a47) (w 0x11f4315451f801a 0x28f623c862a9477 0x1b5251fc197134d 0x1b564d7864108fe))) (q (q (w 0xc04318847f0d1d 0x11dc23c863c935f 0x11fc23b86449483 0x183423f86209487) (w 0x291e23b89a4948b 0x2926356847f0c69 0x1b8a525c301145d 0x293e23e8a4d88f2)) (q (w 0x1914528c4750c81 0xc0c36f4a53949e 0x16fa52ac4790d2e 0xb7409c45b38b66) (w 0x1af428f4a578532 0x16041a986e48a3f 0x16042c285be8d7b 0x166e1c4859a94b3))))))))) (q (q (q (q (q (q (q (q (w 0x16462c883890d2d 0x23da2cdc59b0dc9 0x29643544a5b88ea 0x297610f854294b3) (w 0x3b4077833100f1 0xdf443b873880f3 0x3b623c8a4105ae 0x3b607684790b15)) (q (w 0xcc622e8a4f14a1 0x1d4439cc46112c9 0x21dc01a873a949f 0xb5c47d806f06fa) (w 0x17f2528ca430db2 0x20c5278a510702 0xcc61a683310b7e 0x11d434988e90d99))) (q (q (w 0x17f61a68a4f08c2 0x87412e885f1325 0xf042078989134e 0xff616b83fd080a) (w 0xff442fc9fd13e5 0x17f4056839d0a92 0x1242198c45d0662 0xcc41fec85f0a92)) (q (w 0xcc622e83330bfa 0xdf41bf843d0729 0x27ce15788429327 0x27f65218a410db1) (w 0x3a407080ed14a1 0x724145828504da 0x17f410f813d027e 0x1b52076c33108ba)))) (q (q (q (w 0xccc2fe80ed0922 0x482076c45d0a92 0x724145828504c2 0x2b41ce83fd043e) (w 0xcc422e85fd0666 0x296c2f540ed81da 0xff651186a88663 0x17f632184790dc9)) (q (w 0x1b5636f84750db5 0x1aa2521c1d50661 0x29463e08a4f88ea 0x3b607681fb08c6) (w 0x28c252dc1890809 0x11745084a5f8392 0x3b607685bf1423 0x29862b484790b01))) (q (q (w 0x1b92531c45d14a5 0x117422b8a0d941a 0x160422e8a1694cb 0x236443c40ed81da) (w 0x101250bc85f0a9e 0x2ec5144a67825e 0x9743cd824702ea 0x233422e833103aa)) (q (w 0x29a6076822114c6 0xa12291c5950a45 0x7360e6833104ba 0x73444f81810341) (w 0x298c0d28a6910be 0x11743ec80ed0442 0x1f241bf41cd88c2 0x1f2616b859586fa))))) (q (q (q (q (w 0x3e418080bb0d26 0xe241cf8521096a 0x217c1ce84750b32 0x101411f8594913f) (w 0x227c48c4a6985ae 0x29a444fca510696 0x724142885f09d6 0x21ec532839d03f6)) (q (w 0x11743ec8a630442 0x3b40e6846308c2 0xb541ca878e839b 0x124444f878f854e) (w 0x1f6423181cd10be 0x298c0fd887b08ba 0x1184076822114ca 0x98408b828281db))) (q (q (w 0x16fc0768a10839b 0x11dc00a40ed81da 0x11d439d42838e76 0x231604d88c4913f) (w 0x163a40ac1fb1029 0xa8417d458f8542 0xbee03489808543 0x285a030c22900c1)) (q (w 0x20241c949818016 0xca60a283288727 0xba24c0c98114a5 0x13ac3c742e9883e) (w 0x28464c08a068f1f 0x3b404f80a308ba 0xdf416b8946942f 0x72452149478702)))) (q (q (q (w 0x290e4668285048e 0xc044bb860b0d2d 0x5cc1ee892508d6 0x107c029801f000e) (w 0x290c140825d14d2 0x1f643c788cd0fc2 0xe7c28d86f908c2 0x36450b8109128e)) (q (w 0x117422b8945021a 0x4441ce81a514c6 0xe446a417381da 0xa9c3d684228c17) (w 0x4c402482df0636 0x92c14081db0c16 0x20240b985cf0492 0x69422e80d90212))) (q (q (w 0x298c4668a1701da 0x9141e0855682e7 0x91a3cdc79b07fe 0x5cc13f8a63040e) (w 0x118c0768a6301b2 0x9740e4833082e7 0x1eb641a82870516 0x90a291c8910a45)) (q (w 0x741028031025e 0x314082810300f2 0x147429180c704c2 0x110c4a2846f0aa6) (w 0x180c0a485eb12ea 0x1eb4105821f043a 0x3b422e845703f6 0x298c0b98835073a)))))) (q (q (q (q (q (w 0x1e606c81028063 0x3b40b98031014e 0x27c097403194c6 0x12434840a78146) (w 0x23440c480a70212 0xb2422e84610fb2 0x3160768a630062 0x424062849100a5)) (q (w 0xb244688189014e 0x694531845d0fb2 0x217c076803108c2 0xa9c2c3403188ba) (w 0x31616f831b064e 0x3b453180d90061 0x29c098824a8063 0x40c0ce801d0c16))) (q (q (w 0x3b606c8809020a 0x632018c4630061 0x4544e04173832e 0x27020cec45d0062) (w 0x25943a840318062 0x11d424885bf0b02 0x1244349420590be 0x1b343a882b110be)) (q (w 0x294410285bb0afa 0x8160fd84610a92 0xff418dc34f1431 0x2592102ca0d040a) (w 0x16043a882af1086 0x217c23a84610b7e 0xac44218692864f 0xabc42f84610d9a)))) (q (q (q (w 0xc9c2dd857d0ea2 0x283418dc3fd0636 0x6760ce8031023a 0x672193c0cf10fd) (w 0x16b42da419d88ba 0x18ec15886308a47 0x161e15886948aa7 0x3b40cec4570339)) (q (w 0x81e103824481db 0x18ca2d6ca4d0c81 0x3b45294603927e 0x7b40ae820881db) (w 0x816076820482bb 0x182e12f825d11ed 0xe9c3f584750d09 0x20140a0806106d2))) (q (q (w 0x1fac1d346958442 0x23dc1b4c06106d2 0x97434a86c10cfa 0x814110828704be) (w 0xc60ce81a50062 0x294a102c2610c09 0x87419840318062 0x97418d89748c0b)) (q (w 0x297441a8605050e 0x294c0ce80ed0062 0x294c12e833081db 0x884143828b033e) (w 0xc40ce8a5d01da 0x295446f403188ae 0xc622e803081db 0x25c20cec9f70cc9))))) (q (q (q (q (w 0xd3c2bd431b8346 0x24c50346058d42 0x1eb60e0805c8d2b 0x61452947eb8062) (w 0x15362a68153036a 0x1743bdc1530ef5 0xc42a6811b04da 0xa1442f813d027e)) (q (w 0x4c208dc21f0fd6 0x6143cd421f83b6 0x18cc1a5863484db 0x61416489028a9b) (w 0x124624886908593 0x9b613681bd0591 0x1f6442f8a5300ba 0x18ce230811b0062))) (q (q (w 0x1e6e12f818512e1 0x294c12e825f0bbe 0x18cc23087d910be 0x217a08dc0310236) (w 0x108c20f88ff081e 0x1743c081c5043a 0x177e018811b100e 0x1e640da80ff12f5)) (q (w 0x9fc20f897f02a6 0xc402e81210502 0x3fe2ef82610236 0x8ec10489330d29) (w 0x25fc0a981b51296 0xa0413f805d083e 0x177c08d803101fe 0x4864b0842281ff)))) (q (q (q (w 0x81a07fc0ff14a5 0x1e044ae88ff02f6 0x81e0e2841f100e 0x1f3402883bb05dd) (w 0xfb411d82091266 0x1e6421281b51296 0x25fc230877b02a6 0x107c08a820704fe)) (q (w 0x1bc28b4207838a 0x1741038a528503 0x3fe018811b01fe 0x17208dc79b10bd) (w 0xd3c20442078062 0x12cc2b1851f0972 0x87411186b7134a 0x9c4143826d0416))) (q (q (w 0x81c08d81bd0382 0x118407f80310fb2 0x9740e08330843b 0x8841438207033e) (w 0x46a103c0ff043a 0xa2c12f896312be 0x3fc01882070512 0x20cc4d5411b94a6)) (q (w 0x81e52e805d038a 0x71c14481a30845 0x3fc08d8207043b 0xd2c35440318062) (w 0x117401840ff8d6a 0x46e134875a8063 0x1b92103c4750dbd 0x118c018422188ea))))))) (q (q (q (q (q (q (w 0x88e18a83788063 0x1902134c91f0ba5 0x11f4321426d88f2 0x15362a686428813) (w 0x28122b1c1c10515 0x177e4f785d39302 0x91c0cc84910319 0x2c3ec80db0496)) (q (w 0x124652985df03b6 0x36c125818510bd 0x294c2488a1103b6 0x1ba248c46308ba) (w 0x22f22efc2d7072a 0x31c2a34633917e 0x91c0ed812e8d2b 0x9343c146b78492))) (q (q (w 0x1dee46582788eb7 0xdf4184838109d1 0x61c43144e986fe 0x1e6e0ed824a8f33) (w 0x4bc12547cd830a 0x1c923f5c8090262 0x27c3bf47258082 0x201e1588692813f)) (q (w 0x572376c03f0dd9 0xa64098415d8f66 0x1f340c2824b080a 0x201e40386cc90ff) (w 0x54e0e181530369 0x218e43f818510c5 0xaae15582a50775 0x192a1ddc2d71235)))) (q (q (q (w 0x5b410448cb9226 0xfe4198842310e6 0x1ac125815d0332 0x153c35b87eb03b6) (w 0x294c404837b06fa 0x14542be433190be 0xcec52c88cb08ea 0x153e03e80a70126)) (q (w 0x1cc0ae80eb04dd 0x1ce0ed824b0332 0x1d4c2a78a2314b1 0xe7c2908519096a) (w 0x24c4a28093014e 0x9340ed824b00e6 0x1adc23187eb05ae 0x217c404887906fe))) (q (q (w 0x1244198838114a6 0x201a039c031073a 0xabc177896508ea 0xff41a58701066e) (w 0x1cc184837108c6 0x218c24883310702 0x1ce3ec8a5310be 0x24e4b284790aa5)) (q (w 0x281a039c45d00e5 0x1f6403987dd01b6 0x299a039ca5310be 0x117403940a78e7e) (w 0x3ae168836080e7 0x18ca168c1f30411 0xe1413a4331809a 0x14ac272853d0a96))))) (q (q (q (q (w 0x37446a42758a66 0x10c24643858016 0x153e0c281ca8a7b 0x3aa2a9c2c70581) (w 0x10c16d40eb8532 0x18ce18b87fa85b7 0x15121c2c2d90709 0x15043114545902a)) (q (w 0xa9c18888a08a83 0x1fae1e182868e03 0x1c42403c8d70211 0x65c2a748159392) (w 0x108c1ff841d02de 0x63c09e8026832f 0x60c3ca418f8f8e 0x2dc0fa807a8847))) (q (q (w 0x1f3c307407b8166 0x2de23c86288167 0x169c32a89b50c1d 0x20410886f483eb) (w 0x218e18086b48a9f 0x158a439c11d0751 0x159413d45638452 0x23563a580f69143)) (q (w 0xa1246fc5110b69 0x96c13c40b98172 0x24960a88782923f 0x91c0ec817b0aad) (w 0x1c8c3da49478492 0x98408686949297 0x6a438788a08d2b 0x73611481cc8e1f)))) (q (q (q (w 0x4ba1ccc1190731 0x744260495d8306 0x54431144c18dd6 0x2043a346cb8d96) (w 0x1d2e3a580fa8dd7 0x1d2a1f9c3f3126d 0x168a4afc081042a 0x3aa2a2c9b30a8a)) (q (w 0x3ae1ad88a31352 0x20f20e5c1430395 0x12d407d435b82a2 0x25863a7833c907b) (w 0xf324b1c0210595 0x20ac1d1452d8a5a 0x57e00f815e92ef 0x89e115822711fd))) (q (q (w 0x6d40db801f13b5 0x6d445681b692f7 0x185c4da869e915b 0xc0435849818b5e) (w 0x272617483a89357 0x26424edc3070d61 0x15c3db4991819e 0x58c0ca40578646)) (q (w 0x6a402c802d0036 0x128407d80f90356 0x9ec13c81e9096a 0x114c366402d89ca) (w 0x25c048851682c7 0x8a411288f68123 0x7a606a85ec832b 0x25a2191c7d110bd)))))) (q (q (q (q (q (w 0x44408145ed8016 0xb1616288428f6f 0xdf24b4c6e70cb5 0x1d4c19c49ef81b2) (w 0x28040228130940b 0x76e0ed8994940f 0x324cac0730cb9 0x28460c187fd0ffe)) (q (w 0x234250bc4590ca9 0xe8a468c3ff081e 0x258407b435586aa 0x25860ba882e81ef) (w 0x422521ca1f0679 0x1c4b949339266 0x173c4b34973801a 0x1e2c1504967831a))) (q (q (w 0x1e4a150c8dd055a 0x4fc0e7478b922a 0x10fc2a483b0839f 0x15ac042860e8763) (w 0x2ce2b280b291bb 0x13fc19e884d05d9 0x23c25784b10e9a 0x1e1c17644ff8e12)) (q (w 0x6fc482478781f6 0x24160108716909b 0xce251cca390c95 0x80a041c34f0106) (w 0x11744ec40f381e6 0x293616b837e93b3 0xe5e3978397074d 0x92251bc265146d)))) (q (q (q (w 0x173c4034a5184c2 0x6f44814807831a 0x12e252ac17b04be 0x226252cc25d04be) (w 0x185c2d785450eae 0x57c0da47578ae6 0xda4402415f836e 0x1a743338699023a)) (q (w 0x4dc10687a286d3 0x19343c1820f04ae 0x1bfc26d85d50d36 0x124c18383690356) (w 0x105c33285d5017e 0x131c3b184f300b2 0x22c2a281510356 0x185c1e285f91302))) (q (q (w 0xe6434c41378b5e 0x19343d1875d060e 0x151409b859310f6 0x1a74333879d1302) (w 0x17e430b8151078a 0x1ccc39089d6826f 0x210448e8103006a 0x364405420d8226)) (q (w 0x15cc445864d041f 0x136c4e3807d041a 0x17e40a881ab0dfe 0xb5c45183a8841b) (w 0x11dc3de86a1075a 0xc0c34386a908ea 0x83410083070d32 0x6ac2618737026e))))) (q (q (q (q (w 0x185c3ce83c502a2 0x116451141378bf2 0x1aa409b820d8d3e 0x95e08e89c6826f) (w 0xff21b4c07103c5 0x1d5a1ccc69f08b2 0x91405d81d101b2 0x1e7409b820b1076)) (q (w 0x124e11289d2875b 0x6ac261849b0489 0x1e7410586170bf2 0x604510449b826e) (w 0x124c354879d0936 0x95c144449b826e 0x1a7c22c878b147e 0x894114849b02a2))) (q (q (w 0x4dc2fc869d0c2e 0x5441cc42578f3a 0x151224dc5f90c2e 0x7f410081d110aa) (w 0x185c0d384c30e6e 0x1e7409b820b0bf2 0x11b2343c49b04ae 0x12061ef89370902)) (q (w 0x1d04353849d0a96 0x1a7c0fe822b09a6 0x11641d681d10972 0x185c3c58245122a) (w 0x1e7435481370416 0x1a1c0ba849b04ae 0xf2c0ee846c8457 0x134c3a0852f0a96)))) (q (q (q (w 0x1f403c854483bb 0x1a7c1ef81dd0402 0xff423a847708b2 0x82c30b85d50d36) (w 0x58412f84930d52 0x296413f89310d4e 0x4dc115827d0f3a 0x1a7c38e893680f3)) (q (w 0xff403c84590816 0x24c435386a90bf2 0x9f43ce8a5904fe 0x83203cc1370456) (w 0x17e430b807902a2 0x126c3d140798d52 0x4dc10580790c9a 0xfcc1e540798bf2))) (q (q (w 0x136c270852b093a 0x114435383df04f6 0x4de34f86a10d4a 0x12741e58407126d) (w 0x136c27083df0a56 0x4dc0c2827b0f7e 0x11dc35441378d3e 0x11644ec8136841b)) (q (w 0x19343ce80790d4a 0x3642794137949e 0x95e2d0822b8176 0x1a8213ec15b1401) (w 0x1d9c4ce427f841a 0x25c421c85a1048a 0x6140d28417045e 0x4dc03c827f14aa)))))))) (q (q (q (q (q (q (q (w 0x4de1fe879d0cce 0xd43998a0113ad 0x6d43b386091162 0x69411781850e2e) (w 0x4dc0a5879d00f2 0x14ec0d043ad84fe 0x52c0c281b5082e 0x1e409b820d0d42)) (q (w 0x12043d740798f3a 0x1a9c35483fd084e 0x138424e84df0df2 0x193403c875d04f6) (w 0x4fc4114079875a 0x1d7437e8852826f 0xe5a1d6c4670c9a 0x6140af43978232))) (q (q (w 0x48609f81430242 0x3e407d808b0179 0x13ac285843e8117 0xf2c35081d10756) (w 0x1d04295847703fa 0x1a7c13b815109b6 0xfac1f383ed0eba 0xff434e86170cce)) (q (w 0xf7403c86a30d52 0x13b426540bd8c9a 0xf2c02d81d30256 0x16e0a881fd0402) (w 0x1d0421384770f5e 0x66447841d38a56 0xf2c0f283ab0972 0x116434f815100b6)))) (q (q (q (w 0x14ac3a083dd084e 0x214c26d84770d42 0x164c32686a9045e 0x185c05e89d9146e) (w 0x1e7403c86a307fa 0xa5c49540bd849a 0x15cc0f2c9a30d32 0xfac35383ed042a)) (q (w 0x1e435183e70392 0x15121e5c6a10c2e 0x7241f680fb03ca 0x1a8403c86a307ce) (w 0x111c02d41e58b5e 0x1be439b881b08da 0x1a644a2889087e7 0x146c0f28859022a))) (q (q (w 0x185c1e583f3095e 0x1aa41fe8427045e 0xa2c1f586a707ba 0x1a7c0e4879d02e2) (w 0x79603c86a307ce 0x2964130859308ee 0x2f63ce86a9017a 0x22b41e5c1851441)) (q (w 0x8bc3b38a5907ce 0x17403c86a30d52 0x38a203c79d017a 0x12ac3df83ad0906) (w 0x9e42d084dd0176 0xff4213815f116e 0x193412683dd0d52 0x8343508185080e))))) (q (q (q (q (w 0x28dc2c980bd00ba 0x38e1fe84590f3a 0x38c0e1816b0369 0x17410686a1030a) (w 0x1e4351879d017a 0x28dc1d68592817b 0x1e241f386a714b2 0x1e4351879d0d3e)) (q (w 0x2f422083dd0d52 0x9dc1f984de81c7 0x8bc30b864d0eba 0x1e7435483fd084e) (w 0x7942c9416b8d4e 0xa941f7816b04c2 0x9341ee879d089e 0x38c1e280bd03f2))) (q (q (w 0x12e40cf832883cb 0x199c0f283eb0896 0x7e41fe80790d46 0x7963548477017a) (w 0x272c456818504fd 0x1e435181e500ba 0xf1405e81f90f3a 0x1f9444840bd81c6)) (q (w 0x43434c89450b26 0x38e35381150222 0x796117847707e5 0x12bc0d6822b0e35) (w 0x1a7c0a881e50986 0x124c42685f908b2 0xff421386170cce 0xf7403c86a30d52)))) (q (q (q (w 0x796105879d017a 0x109c2fc81510f5d 0x7e422c812083f3 0x8b43d980bb11aa) (w 0x38c2d781e50a8a 0x185c14482850416 0x1e435186a907fa 0x1a9c05e83dd0f3a)) (q (w 0x74c37c89cc81c7 0x185c3f184db09be 0x1e7435483fd045e 0x1d74353864d07ba) (w 0x1741e589028243 0x1aa433380e30242 0x16a071c0bd0f3a 0x95424281dd0aa2))) (q (q (w 0x17e40a8816b04b2 0x1d7423b86a1131a 0x5c434f82850c9a 0x1a9c071816107ce) (w 0x185c33385d50d36 0x1aa41fe8427045e 0xf743ce80790d46 0x11441fe405b817a)) (q (w 0xff4228805a81c7 0x131c3b1822a80b7 0x5d43d78151034e 0x12e40ec8245048e) (w 0x185c09081c702d7 0x1e435183fd084e 0x16c0b780bd0f3a 0xf2c12240e381c6)))))) (q (q (q (q (q (w 0x1744e581d90243 0xff405e805b01c6 0x1e7403c86a30d52 0x12b412b86a080b7) (w 0x93413c84db041a 0xff43ce89cb03b2 0x1e435181c50c9a 0x1a8c4e581d90242)) (q (w 0x1aa43ce83fd00f2 0x71c52c816a817b 0xff421386170392 0x17e43ce80790d46) (w 0x4fc0e540e3817a 0x5e2090c0e3017a 0x136c29485390fc6 0x130c37f859f1036))) (q (q (w 0x28fc38c877b02c2 0x1a6c0a8824502ea 0x1aa43ad869d0baa 0x109c09081510c9a) (w 0xfc43ce807907fa 0x185c1cc80e304fe 0x1efa090c0bd0bf2 0x6ac26187370e4e)) (q (w 0xe640a8812103a2 0x2f42fc80e30c9a 0x2f61fe84270c2e 0x16c03c84250d45) (w 0x344028405b817a 0x1e60db85ed0cf2 0x2f6132826311fd 0xedc41283f50585)))) (q (q (q (w 0xecc29d83bd053a 0x115422880c481c7 0x312090c0050006 0x586002800305d6) (w 0x22e20b5c47b0c41 0x5be38b85a10046 0x5e622c847d0c49 0xa24143816d147d)) (q (w 0x72e504862882db 0x29405087b90b8d 0x11641f141d388b6 0x1f4a0eec1830f72) (w 0x11440f2c3b10786 0x7e423d862483f3 0x254c45c85c700d6 0x7740b7862103a6))) (q (q (w 0x184c428877f009a 0x7e64b7877e83a7 0x13400188490f8d 0x8360fc80d913a2) (w 0x1343ca83d90375 0x8ac01f818e8457 0x63e02682f505e6 0x20720e9c20d03a6)) (q (w 0x23ec0e9420d8456 0x2cc2ac41d3809a 0x5bc2f7422b8226 0x234c08482df0c52) (w 0x74c309800b01a6 0x235c01f880284ab 0x414084811307c6 0x5e412a85c701ae))))) (q (q (q (q (w 0x7743be42578c1a 0x9542e3825710a2 0x185422c816084ab 0x91c340851282c3) (w 0x2504059843b0676 0xc062812105be 0xac402d860f000a 0x184c0b781610c3e)) (q (w 0x16c03e80030c2a 0x48605b860c818b 0x271408980a5018a 0x9540e981050212) (w 0xac422c861e818b 0x36409041618c4a 0x34c2e340c5818a 0x5be06280470082))) (q (q (w 0x2dc30685a10fe1 0x40c30988b903a6 0x11c02085c702de 0x16840b540b7818a) (w 0xbb43d2833682d7 0x250426d84fb0ea6 0x11f431284510456 0x183c089861f0562)) (q (w 0x18540bc805b022a 0x5e4199841082f3 0x61438881ca82f3 0x5ac31241cb85be) (w 0x18340e5831900e2 0x171c0b780b702f2 0x16240628041008e 0x43c4ac40b783a6)))) (q (q (q (w 0xad205bc0b7018b 0x2de05b861903a6 0xf61bc803d06f5 0xc2087c45d0da9) (w 0x84c315403188ae 0x1c242dd416b8c86 0x62444a416f8c4a 0xf0c1bd417983d2)) (q (w 0x10d421981cb848e 0x68c20941d388a2 0x95623b86b48457 0xa8212bc1c3115d) (w 0xbac48d4265881a 0x71c0e488f684ff 0xa86026816e838f 0x6140db81670e2d))) (q (q (w 0x84c251872682cf 0xb0e335885a856b 0xbd614381eb02d9 0x2402194c1751451) (w 0x10bc2ae43998312 0x20441743ad885a 0x54426487d68787 0x101416685c08797)) (q (w 0xf8e0478a4287b3 0x6d41f7c1bf0aad 0x197a1f9c1d502a6 0x6141ff43fd88ea) (w 0x95612a86ac880f 0x102e31d84790da1 0xd8a208c7ab0cc5 0x21419d4413855e))))))) (q (q (q (q (q (q (w 0x41a219c34d085f 0x10d6026873100ce 0xb4c17783d301c5 0x1a3a071c2a30bce) (w 0x24ea169c69708ee 0x8fc4ce444787d6 0x113e06e85168897 0xe12236c15113cd)) (q (w 0x36c227447b88c6 0x12061a5839e889f 0x13fa241c0490211 0x28c08444938562) (w 0x10a224dc0d9008e 0x422214c70507be 0x181419c449d85f6 0x281426d44a38d42))) (q (q (w 0x12e622e885e8957 0x69425981c1148d 0xb0e13082c28967 0x2092264c9a91051) (w 0x5244b944cb9352 0x137606a8a108293 0x6da0bcc00b02f1 0x119c03944e1830a)) (q (w 0x137602084dc80e7 0x16a276c18511a1 0x217c2e184f388b6 0x96c37884ff8972) (w 0x195c36c85970c42 0x27f406780bb0972 0x146e4da805c8a17 0x2894295c45110bd)))) (q (q (q (w 0x18a427f84ad09b6 0x12e428584770cbe 0x21cc2c0450b8176 0xccc1a380ff069e) (w 0x1fac1d245398dca 0xbfc15943a5823a 0x17c10183c707c2 0x14dc28384bb061a)) (q (w 0xc7c278829f0bae 0x250a159c39f070e 0x4741d282870656 0x160415986b50657) (w 0x11bc0b2820b042a 0xc241d8844108d6 0x1b9429c83390ede 0x5c004885f084e))) (q (q (w 0x146439b86f90a16 0x12bc3a6819d095a 0x37406d828309fe 0x1674199808f0176) (w 0x114436289fd019e 0xc0c36942b390be 0xce4094846e870f 0x1ab408e816c8253)) (q (w 0x1740a681290696 0x97c3d0824502f6 0x8bc25c81430326 0x64e10586d70d76) (w 0xf861148225000d 0xc2441684410761 0xf84235c4a30af6 0x82c4dc89fb0326))))) (q (q (q (q (w 0x23c199800910be 0x217a0c9c6d70d76 0xf8636b833308d6 0xd1c1a583a50d59) (w 0x1b5c220846f074b 0xd2c39586ac88d7 0xc241b988eb068e 0xf8423583b106e7)) (q (w 0x1b5c047833310be 0xe961d286d687c3 0xe94448832b0d59 0x8542bd83730762) (w 0x14ac36b819307c2 0x146415984770b2e 0x12b437c87370e9a 0x2ec42f84ff095e))) (q (q (w 0x36c1418009019e 0xccc4fe850b01ba 0x217c0e583b08327 0x197a0e5c68513fa) (w 0xace439808f144e 0x3fc15980830b01 0x287c19988eb068e 0xccc37281cb0612)) (q (w 0x114425c8a0b0326 0x27e450541cb90be 0x64c4fe88130972 0x238a159c4b91416) (w 0x27f425c8a0b0326 0xcae0e584770cae 0xf8a0e9c1d3087d 0x12c4e143738562)))) (q (q (q (w 0xe941b9868e874b 0x74c18483190506 0x60c42f83b70d92 0x72c23b86bb134e) (w 0x91c0cc825d0966 0x12e450581930496 0xcac159805d13fa 0x217c279885f08b2)) (q (w 0xec3da41938972 0x364125885f1042 0xee4fe8193133e 0x197c10884ab04ed) (w 0x24820e5c581010a 0x60c14182b3812e 0x952195c9fd01b2 0xd3c37243738d22))) (q (q (w 0x128a0e5c5810396 0x1b5c04282770dde 0x72c23b857b0cae 0x1fc414141cb8f9e) (w 0x454405804d003a 0xf864fe80d9138a 0x202442a81e510bd 0x64c4cf89fd01b2)) (q (w 0x72a0f2c52b0076 0x282c3da83e10656 0x215412680d90496 0x16c4fe8193133e) (w 0xc2429584b90076 0xf8642f81e50632 0xdc40381130209 0x66425c83e10306)))))) (q (q (q (q (q (w 0x267c06c824b10aa 0xf8601d89fd0326 0xfc084807d09d1 0x21540cc87b50b9e) (w 0x64c4cf80d90496 0x14ac2f8834b13fa 0x95425c803b00b6 0x12cc49943e187c2)) (q (w 0xa0c0e5804704ba 0xc641f081830656 0x16c29581e50612 0x92c12681990076) (w 0x64c4cf80d910aa 0x12e442f89fd1416 0x64e06487a88077 0x6661d8829d087d))) (q (q (w 0x1e5a0e5c34b0e05 0x1f9c2d141e5936e 0xec639a84808657 0x9de2d385b104ee) (w 0x5b21f0c8770b8d 0x1e1a21fc267022e 0x45c08d446b8562 0x128e29f81aa8237)) (q (w 0x1a120bec17d02bd 0x142255c62f08f2 0x16f2259c0050016 0x5ac30644bb8656) (w 0x196410986dc82d7 0x96c32244f38c46 0xfba27fc7910b16 0x77c40a43ef8386)))) (q (q (q (w 0x84c3fa450b81b6 0x14fe50381ba8a73 0x15461be88d906fd 0x156606b80d30b99) (w 0x1576159873d0b99 0x134179896f102d 0x1343e287c68b27 0x13447d81f901b2)) (q (w 0x3a42ae812483f3 0x17343fd804d093a 0x15760fc85590e62 0x20ac4f88535039d) (w 0x3a4115881d0aba 0x6e424e87fb02f6 0x194c32481bb0f8e 0x1a4526804d0e62))) (q (q (w 0x7e42ac877f0b9a 0x207409f80268373 0x12743fd80e913e2 0x1a404f8731009a) (w 0x7e42ac877f0b9a 0x29340c741b98372 0x173404f81b90ab2 0x173204fc1f90ab2)) (q (w 0x27c02688d30b26 0x11e432f409f8a7a 0x187c0428578831f 0x6b20dcc89b0672) (w 0x11e42ce41cf846a 0x114452941f98b16 0x12760858860846b 0x1b5a29ec0eb12ed))))) (q (q (q (q (w 0x156632b86210fc6 0xea2aec1d10ab5 0x148c46f458b83a2 0x156a2c9c5b90b7a) (w 0xdac413459f842a 0x217c0ec803a86d7 0x99615382648b5f 0xa9e19282c50559)) (q (w 0x225a162c3b30809 0x34c52643258016 0x170632587790632 0x173e391885703a5) (w 0xbb22eac90b0b81 0x195448983dd0a5a 0x1741d0845912c6 0x74023860f0206))) (q (q (w 0x11e431585cf08ba 0x194c2ea882b0cbe 0xb342e0864d0c92 0x2cc100437186e2) (w 0x130c089873711ba 0x183c0a881ad1216 0x11740ba84510206 0x7422c8655080a)) (q (w 0xc6448485cd00ba 0x1704326837106fe 0xd2c228865c86e3 0x226c1a383a30c9e) (w 0x244c17684fd0e9a 0xb3418484590caa 0x19341b8837d06f6 0xf2c30743718b82)))) (q (q (q (w 0x11c02e865508ba 0xeac1d780050ef2 0xdc6326800306e2 0x10f445a81a30805) (w 0x11e431581e90732 0xdf448583910cbe 0x170401b803906fe 0x63e0c7862a8733)) (q (w 0xe642e683190b9e 0xdc622d864906e2 0xdc61b880d9031d 0x24341ccc0211085) (w 0x12d422e89e28743 0xdfc16682ed0a06 0x183a1d7c45b0c9a 0x100e1f183cb88ba))) (q (q (w 0xebc05d886f0795 0x19342d384030612 0x12dc0f043cb88b6 0x20ac16585d707ba) (w 0x206c166837905c2 0x3ec05d84af06c6 0xc2419a831d075e 0x192432983f1084e)) (q (w 0x19342d386470ca2 0xf2c1a3864f0caa 0x192c22d88cb0742 0x8422c83710732) (w 0x169c1cc88cb0806 0x116422d864d06e2 0xd406585cc8043 0x78639185a08197)))))))))) (q (q (q (q (w 0x19241758055147a 0x197c526864b0042 0xdc41bf803900ab 0x8d2165c0210196) (w 0xf8c307899510e2 0xccc2d380211196 0x100a18ec64f078a 0xc7419ac843055e)) (q (w 0xc642e680cd0722 0x8406582cb0612 0x169a065c3710b4e 0xdfc1848371066a) (w 0xb8416740cd8072 0x125427c80c106c6 0x30407b8087011a 0x16342d385cb0c8e))) (q (q (w 0x20e41f1860e81ef 0x192c46580f70c56 0xe41bf8309019a 0x169c1f8802b006e) (w 0x32c1e2833306e2 0x173418c80548057 0xae1b880210056 0xd42e680db031d)) (q (w 0xae50b80210056 0xae015845b0c99 0x28ca02ac3290809 0x97441f40cb84ba) (w 0x3de4bc84b8819b 0x172165c01d0f61 0x212c444431d8ffe 0x10140ed81328653)))) (q (q (q (w 0xdfc035812e83b7 0x11ec0ed823f1012 0x117442f82d701ee 0xd8e208812e866b) (w 0xb5c07b82eb03b6 0xcd417d845d10be 0x117442f83350832 0x296c38987d883b7)) (q (w 0x1e6a17dc2d7070a 0xcd6202813301b6 0x11841c880731381 0x57422b826f141a) (w 0xc4404837d0d6e 0xbec19a81850302 0x217c07b82d703b6 0x36c1b1407388ba))) (w 0xb5c17d833500e6 0x3dc175845d10be 0x39c45d14a6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(16,8966176071297988091968),(19,109413622153383),(21,1094503914953367616),(22,130869909619371662761017375),(24,1581239),(29,1917106),(30,8117513250619136376978),(42,8670987639213103767578),(43,2028471240184499819158772492877830),(45,14362787926),(46,1425454),(48,1013428676367556761),(55,14765605011),(57,1695927),(60,510089935987702996093879148678),(61,65289816399338940839149714),(65,12618117929806504124441),(69,123623216890473809235402781),(72,8928940288138948984946),(73,1035941176475836487),(76,824246703410593945),(79,932350687727312960),(83,71032730821583759226257542),(89,1116998272919207993),(91,100067303481398),(92,8855306453475109806254),(94,68915745429563624255717533),(98,15100797085),(101,1094480824873951386),(102,1094480824873951402),(111,10552465438553030713399),(113,132506923425997),(117,9187564042676491460815),(118,16107815098),(121,2029367048982220718102),(123,13893034119),(127,1008923972597653593),(135,16107626608),(141,869290946961055897),(144,12483739702),(147,10994736881380184383498),(148,511841506800300719987525046715560516452374),(149,194621209395299),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(155,131954281717937),(156,873791246241448070),(157,873797843311214726),(164,8412526041763293757582),(169,1085468127255675049),(175,8486322025807343861928),(176,6715128301021855014966),(177,136905438937190),(179,1058448728514699406),(180,8375664084311025746090),(181,9150449853955188408377),(182,8412584595705812050080),(183,10552627581337849446487),(185,1053939631262097546),(188,73148682898672905106964619),(190,71032878224385271357874344),(197,113812943519879),(198,1053937981860438154),(199,12886425664),(200,1053944579064422538),(201,87421711753366),(202,8929093428119875035250),(203,8892393622247847755963),(204,74962403921718345767469234),(206,188030850195478),(208,1080993118353236138),(220,846820506821127387566534443087),(227,8929309605300572397682),(229,4464634536726975143992),(230,7121285482350571135129),(231,1360119526481846310),(233,8966135548799899549850),(238,56523997470041351514079371),(240,601709890642776143012215996550),(241,1089971177462849682),(242,74961887138102021258993686),(243,1819518576525467666),(244,1058448728715944075),(248,134702725243050),(250,69520318997307479908802582),(252,12483526684),(258,106115422830749),(259,16107069552),(262,7637771797866613039238),(263,1013416031581102230),(270,132504104575136),(271,7158178974346951868550),(272,16643981427),(273,133605428486346),(275,75264044855604722401665196),(277,130307833176253),(280,18438295717155610424459286),(282,2039994),(295,35738087579677),(297,7084252354570109820987),(298,15705309280),(299,1085494515534741673),(306,616566986015747811327707029698),(307,106115020071065),(308,1080977170065604742),(310,133053390233714),(313,2398346976348290105366),(314,108505704541429080116437048),(315,4543735167950094162212434165039134),(318,1040445325121503367),(319,133048558166095),(320,8929215034653381017714),(321,128652659474566),(331,1058472370632253640),(335,1805998431794724930),(336,708174850121096000172169510999),(339,8670996654669434552514),(341,9150670556728431124683),(345,788217356300263559),(346,544971292731129894),(348,20268277807),(352,1035941177416278150),(353,7121285480150742540412),(354,129207046324394),(356,8855495604659660652719),(357,13892771975),(359,1486246156249423882),(360,6973693518111768363158),(361,15705161806),(365,129206509101195),(367,1053957775351300234),(370,14094540954),(371,129207784546474),(372,1085489020795371696),(378,8412584595705744941216),(386,120960373383315),(390,1522279351851835410),(397,8855504637700055998634),(398,93469830922286),(401,133056008208589),(402,8929066404872709161099),(403,106115422896285),(404,554661820739554943554306932761),(405,7084369466306188484638),(406,55616823422433217888854151),(407,616567288136508743590943850657),(408,7637740263871517638790),(415,129207046365338),(417,896316391606640786),(424,117270269065098162682323010),(426,123709823836373),(427,8412692696941886718105),(429,3800277004654618165270),(431,3481903),(432,9187505493132019597506),(433,770195809891303502),(434,9187505488733100589209),(436,1089987120515678387),(437,596758131887771846591286796482),(438,1117015867454570701),(441,131957100642510),(449,123323420671525002857349186),(451,16108044367),(453,37480390175749196260851740),(457,1026931779137937562),(458,1080993118353596618),(459,1026944423119003801),(466,932341891634372743),(470,4464630027627306311705),(472,1445722007349723223),(473,1859799),(474,16242262243),(475,15705358563),(477,1090000316063957089),(481,247723820847456281),(486,108202698242195238399959087),(491,133056142303399),(492,100953976925443160764244047),(496,7637861873705840361526),(497,391858252256043039),(503,8892357563211104788655),(505,596756014607177867081553363110),(507,123709488177312),(510,12885844032),(515,1062978719843836079),(516,136351925076083),(517,15436562534),(521,896259761522335770),(522,131957301805228),(527,16175112368),(529,69520134529876093897367686),(532,931039112868091517959456620582),(535,12617969311017995788313),(537,12618009843414642122777),(538,932341340871843987),(543,8412584595705207955609),(545,9150675030637351862389),(547,136905372328105),(548,14757953769650516557876),(549,7158187983745028841627),(550,133604220297363),(551,1089973924563828850),(565,3800421135787424473110),(566,3800421123141765816351),(576,1585333595798208599),(577,932332544376094855),(580,103915324973103),(581,14351864145614343323654),(582,13892698251),(583,14499438098204019736582),(584,1080990366688133217),(585,8117031311027879731231),(586,15089733908562725388294),(587,277330306866276262777314623528),(588,15089887040847405711394),(589,842273747377578119),(590,87421711753358),(591,19260629030),(592,3547439),(593,25841073643546),(595,3449113),(596,3514649),(597,1597626),(598,3383583),(601,113260302065807),(602,3547423),(604,1917111),(605,9150449851754554531870),(606,788217906391629963),(608,50348303450550708166514794870102867999),(610,3800322046149054095407),(612,132506856521949),(613,1117025214578606280),(614,8265010643666361106462),(615,292764765796057110),(616,4464580488581832212536),(619,3547447),(620,80273610948675),(622,8412557569709665673355),(624,1058448728581857422),(626,3547457),(627,1085497268072095913),(628,7453178213453494149142),(629,132506923581645),(630,8670987630975357657242),(631,3318099),(632,1824012830304206914),(633,9150666030035837517881),(634,711649014735487006),(637,3383631),(639,102265050898493),(640,3514703),(642,113652309244507547402813528),(644,1035908187906162790),(645,1099011915513290899),(646,23689682970),(648,13208413754460270772294),(650,4464548965583463874585),(651,1089951383434608754),(653,783682963702538262),(654,3514721),(655,1080962878159519856),(657,8486430102296889712670),(658,1116972981198831736),(659,2908499),(661,2040042),(663,3481959),(666,132506990485703),(668,4464404832802530803734),(669,2040035),(670,616566985831280376637925425346),(671,62569069307998211073687698),(672,131955221250102),(673,1085473625417785504),(674,963870386419859479),(675,7158183480144327598234),(676,1859767),(678,9150593984536695742522),(679,35737819144217),(680,1089988771125084306),(681,1049465170840576134),(683,1026919683100868776),(684,11807033228537447759978),(685,252231819058208793),(686,806175123316138009),(689,869290946692645017),(690,1116992773347090489),(695,72846193301954303540723881),(706,157236001497113),(707,9150512868060786516039),(709,1916979),(711,126458200187085),(712,927827291655610446),(713,7261716728910819167369514036420638),(714,1008918480274292890),(717,1116978477548707933),(719,544965794837291033),(720,1058448728716075162),(722,12483543070),(726,16241868914),(727,15705006261),(729,15503441950),(737,1288077325875011610),(739,819735405792378934),(740,837749804301860922),(744,35737886253082),(745,1089988767366824061),(748,1008886590141939808),(749,4464621029226359300152),(751,1080993118353481875),(752,391848905467682847),(754,238048629981240),(757,98967590600828),(760,16644915320),(762,21542330410),(763,35738154688538),(765,115462278439071),(766,16644522104),(767,851283146058317978),(768,102816485294234),(769,9150548933144977547322),(772,1058449279075868826),(773,8929093430319905046642),(793,120960708993171),(796,837768498281513018),(822,1080993118353481932),(824,12618009843415447429145),(828,7158129430352400441490),(837,927840490828922958),(838,126457662455905),(840,16107815009),(842,873804443132616861),(855,16107962574),(862,1116976278793887833),(865,133054732320881),(867,133057014775922),(869,8855473083357954695207),(883,35738154688534),(884,1860019085119840278),(885,292764214899236889),(886,13892935819),(889,783720354011013254),(890,35737886253078),(891,157233854013465),(892,3449209),(893,297139463225707137219013656616),(895,3383599),(896,1094503367077175502),(897,4464634536726975152184),(899,2892063),(900,157236001693727),(901,544999332492353592),(902,102816283967647),(903,9150404799259365204010),(904,1094477525197996179),(905,127008023109834),(906,13892804747),(907,1058448728514674830),(911,211692274780987414),(912,932333094467477639),(913,8965991420966902775942),(914,7932924206644854997131),(916,7121280982050149761170),(918,878304192523108507),(919,123708548317337),(921,963850593868234838),(923,3449143),(924,927842136874475591),(925,80273610948732),(927,1802435),(928,3383607),(929,4464634531777360658488),(930,2629943),(931,292764214899187734),(932,2810167),(933,252231818252902422),(934,3449175),(935,2810143),(936,396364600662286361),(937,3383639),(938,3088727),(940,1292563332980850710),(943,9150593984536427307062),(944,2892119),(945,3514655),(946,9150593972441799458873),(948,932333094467485835),(949,932347937941610635),(950,87971601784979),(952,842261101920067731),(953,129207381909651),(954,23689814058),(955,436899747295928380),(958,842269348257251467),(959,932341340804694166),(960,1085473625686343855),(961,35738154819622),(962,118208238706835),(965,8929070911222122463402),(966,1049465171377447046),(967,1090000317608280269),(969,8929070911221921120426),(970,8486322025257252274310),(971,25841073643542),(972,129207784300683),(974,14362820694),(975,129206173802669),(979,132503567728809),(982,106114751733806),(983,7651246166),(985,102816753819802),(986,8633918497494601515146),(987,869282149592932502),(988,8929066404873044705419),(989,477901379235346250862649589906),(991,8053997654),(992,7651115062),(993,35738154819626),(994,113810661818503),(996,8670978634773165211802),(997,544983389170819097),(998,8670811988390866796691),(1000,1090000317541171405),(1001,120960373448863),(1002,13872496542762075086873),(1003,108202661326189092844003375),(1004,16242229475),(1005,932333094467453063),(1006,129207784136843),(1007,129206509420686),(1008,129207784038539),(1009,175929981149239),(1012,896312544523829383),(1014,73146948904731627220058258),(1015,118211057508499),(1017,292764215704494102),(1018,2398346976349900914710),(1019,2066283061724846440470),(1020,4464359791307088150553),(1022,842269349196808334),(1024,226507516026905),(1028,1597594),(1029,1013416029702013078),(1030,1013412731167154318),(1031,720663361620656174),(1032,8670987639222433071242),(1036,133605092835482),(1037,3449191),(1039,123709555220639),(1040,968376735967305887),(1043,8412728726839155589314),(1045,1026944424931295426),(1046,13872496542762007986201),(1048,932356186829086879),(1049,106115020226720),(1050,1085473625619144864),(1051,123709823656095),(1052,1094477526070542490),(1054,29058392086),(1056,1013412731167121555),(1057,15772278982),(1058,1585320401323089945),(1059,3579082729849721643039),(1063,8634067133876638679234),(1066,103366643826847),(1070,8412728726838417309849),(1071,1982698),(1073,15033401423),(1074,188571546370118),(1075,1396214294534086678),(1076,869298094323531929),(1077,23018594326),(1078,396364601467592726),(1081,123709555220633),(1082,1085497267870949576),(1083,13893189767),(1084,129206710657163),(1086,11437373169657520209951),(1087,581900129672843494267743715462),(1088,869297544366383261),(1089,932332544376094859),(1090,806232304901111955),(1091,3514711),(1093,175926222970905),(1094,130305953980587),(1095,1013416031648391321),(1096,1585335794821431325),(1097,1089975025887764626),(1099,8929066404872709161106),(1100,1288059732078313497),(1102,103366643761311),(1103,80273610948723),(1104,1441288232415461441),(1106,8671005661869159080130),(1107,1058470171139063982),(1108,129207784562827),(1109,127007486197961),(1110,8597218666330316988586),(1112,103366643761299),(1113,463924642386993199),(1114,864795044317855900),(1116,873796744135131270),(1117,123159127662688),(1118,7158124910807975280774),(1119,113812541137055),(1120,73147133372170714242826386),(1121,968376734960574611),(1122,968361341193633816),(1123,129207784562858),(1124,3800322043399670800406),(1125,8486466157489234174016),(1126,1085473625619234989),(1127,129757943210096),(1130,2066283055127776673814),(1131,963870386017198219),(1133,8486511180284925698087),(1136,927847083938684992),(1138,391843407305424927),(1139,463918594066341919),(1140,3800425643785433899033),(1141,12617969311018801094687),(1142,1080987069697146934),(1143,15033909344),(1145,1080987069696950302),(1146,131956429291584),(1147,1089970077414260850),(1148,8412584591307564245127),(1149,15772278926),(1150,131953878229050),(1151,8412526042313250930856),(1153,7158183480145401471146),(1154,8670866033785418596487),(1155,864790096045736000),(1159,123159128309824),(1160,111063292403859),(1162,102816753819818),(1163,15034073212),(1164,13825441889),(1165,133054732320865),(1166,1013397337601654926),(1167,175930249584669),(1169,968370137823658119),(1170,463906499774046255),(1171,113259899002904),(1172,1058470170803527855),(1174,15369617521),(1175,128656685744225),(1178,1085496717980590253),(1180,136905372336297),(1182,120960373448861),(1183,9150422813659485626426),(1184,9150548930945954291766),(1186,1117015867252736089),(1187,73450656103665879947215002),(1188,8929233021562488823895),(1189,601709588411321238805166506118),(1190,8412728719690920632473),(1191,127004197142558),(1192,532372856252041408883350126726),(1193,58639839069350577686372486),(1194,14094123101),(1195,1103511113872875695),(1196,15100805277),(1197,8412728725738905682080),(1198,7158178969948368552070),(1199,544965794031984665),(1200,94011398545430),(1202,1035941172315086919),(1203,1053956123936522411),(1204,8929088885480067686422),(1205,1117019159747502185),(1206,58639654547857848767987850),(1208,1080993118353195178),(1210,1116991675178483832),(1212,15772278919),(1213,8892366571509669814442),(1214,1058442681200779430),(1215,68915893012529460567990440),(1217,123709823361177),(1218,13825441905),(1219,124806650757288),(1220,8412557571359201657000),(1221,9187505493132220924098),(1222,8670843516337842946223),(1223,120959836577949),(1224,8412557571358597644445),(1225,8966198612939584725146),(1226,74961887183172657987985472),(1227,10335526995),(1228,13208413754460270772262),(1229,8671010152272834715817),(1230,7158178970498392998043),(1231,15704768542),(1232,1013416031379914905),(1234,1053941280395296874),(1235,1026919682631098536),(1237,133055940280399),(1238,8634004066435935133834),(1239,128656686399585),(1240,963853886832238615),(1241,963870386016215063),(1242,463901001343295510),(1243,9150620988537844391975),(1245,166037731794982),(1246,8264852966542716223510),(1247,28522668079),(1250,1013416029702013070),(1252,8892344074953217671328),(1255,132506923409578),(1258,15101075613),(1261,133055940280433),(1262,927837190884548746),(1263,1441218405574606903),(1264,12987624833859279659095),(1266,170979897040927),(1267,391843957598109727),(1268,4464503914743111925791),(1269,4612231005115496538168),(1270,544983388030165023),(1271,120959836577951),(1272,7084391996402779259034),(1273,15772278855),(1274,176477455179807),(1275,188022327369750),(1277,3209985700644520189978),(1278,1917114),(1279,71031476294353117611524250),(1281,4464548965584940228639),(1285,15704965174),(1287,128655746375744),(1289,1085496717980688557),(1290,10201489432),(1292,16241590296),(1293,98967590600819),(1294,74961665822243225328156759),(1299,544971292730974230),(1301,73148682903179255057121453),(1302,16107651184),(1303,13825949774),(1304,132506654736553),(1306,113258020085857),(1308,9150512907648506642489),(1309,105565599457344),(1312,15704998013),(1314,128655344189494),(1316,128657894359136),(1317,13825949793),(1318,129206710821018),(1319,14362239062),(1320,869297543829495962),(1321,1982650),(1322,873804443132747949),(1323,1058457524204880006),(1325,1058470170803527819),(1327,132506654875817),(1328,12483493912),(1329,1523895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576202,get4 s2576202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172423f88c70029 0x19c526415d8266 0x114211418180d6 0x6fc0da40458006) (w 0xf8a0edc15902f6 0xadc41542fb855e 0xc6e18d83fe866b 0x254c26e81830bfd)) (q (w 0x266089809886e3 0x10921bcc1c511f9 0x5c447f4385838a 0x107c1458833106a) (w 0x79c277830c82e3 0x28aa145c05f03cf 0xc40ca822504be 0x15f408e89aa844b))) (q (q (w 0xe66018862512be 0xe642dd81151355 0xe66018862502a2 0x1740c281c512f5) (w 0xccc3d780310732 0xe6642f8a5308be 0x19f4360895b1355 0xebe10a855c8743)) (q (w 0xcce19983990f7d 0xb5c19f8877089d 0x294c19983998d26 0xe841cc433390be) (w 0x217c1d984eb14a6 0x35428b43338666 0xe660838105014a 0x7428b8037112d)))) (q (q (q (w 0x230c1cc820f0202 0xc92107c031022a 0xfd41ed43258062 0xc6c0d082c88733) (w 0x9f436141a1830a 0x182c0c28249089e 0x6843ec86db1336 0xe8606885168593)) (q (w 0xf2e02380410a2d 0xb5c49c8a310555 0x2944305839b00a6 0x22743e985fb05ca) (w 0x2c00281c71016 0x344034810901a2 0xaae018836903c6 0xaae155825d1139))) (q (q (w 0x217a172c1150a8d 0x42402983db949a 0xda4002800b00d2 0x90401881eb0fda) (w 0x15421fac2ab0476 0x75c42f83330776 0x1ac41fa8285038e 0xaac120823b05ca)) (q (w 0x7ac05c42ab8cfa 0xaac018889303c6 0x1a440589da8173 0xaac36d80b901a2) (w 0x7ae0ba83c28173 0x1c403683db0d85 0xfac197837a8557 0x1b84466828511ee))))) (q (q (q (q (w 0x15f42ad82150416 0x189448d86b1023a 0x1c403681d10062 0xf6c0eb81c70b76) (w 0x1c403682ab0db6 0x5440b141d78172 0x82e25787370406 0x156c10a80fb0dc2)) (q (w 0xaae01886250102 0x2c40ca88350d8d 0x75c1ed82ab0afa 0x2e42dd81d10c0e) (w 0x18c038806900da 0x1894105860680c7 0x156c312406d8062 0x1b407d40b18062))) (q (q (w 0x2c410a86e10102 0x18940e880b90b76 0x258444b406d8062 0xd2c44840b18062) (w 0x1a9404780b083af 0x189418386db0666 0x223c35885bb0062 0x2e4303806d0afa)) (q (w 0xc403181e31126 0x5440b186e080db 0x1cdc0ff8203042a 0x18940408899095e) (w 0x25e448d40b18062 0x2c42be888f0d62 0x2e42dd81d10c0e 0xc403181e31126)))) (q (q (q (w 0x1b4227885f0176 0x1b64bc869280c7 0xc8c42e40b185fe 0x182c03080b986ba) (w 0x2c4358811d050e 0x217c112867d0d82 0xccc3524061889e 0x1b0421f82448163)) (q (w 0x1ac20b1c26100c6 0x71c05889a103ae 0xae430341c78db6 0x1ac40eb80b08417) (w 0x92c03081c68557 0x97437181950416 0xd7c370806304be 0x166425685190962))) (q (q (w 0x47415541c782c6 0x82c434816c8417 0x91403086db0dc6 0x18c36081c7048e) (w 0x166425685190dc2 0x58e07c806182c6 0x5b6130843f0485 0x1b6c095881b1331)) (q (w 0x6b419984770986 0x5bc35287af02a2 0x1b8407880310c4a 0x92c04581750a52) (w 0x178c0b6859900c2 0x189430386c10cf6 0x58c05d86e30062 0x2443db406180c6)))))) (q (q (q (q (q (w 0x22e42f81e901b2 0x41404880370649 0x1eea0b1c1110f6e 0x35404880c7044a) (w 0x16ec088877102c6 0x5cc144416d80c2 0xcb20b7c063048a 0x44412f860b032a)) (q (w 0x35428b816d02de 0x4443b88163018e 0x22a030c0610b76 0x2394352408b80c6) (w 0x114c366845502a2 0x22c2dd80310c4a 0x79a030c60700c2 0x20c416805f0642))) (q (q (w 0x8542ad845f0d4a 0x54436684530dc2 0x12bc37c874d0f2e 0xc4312808101f6) (w 0x604029405f8afa 0x40c082801d0a2e 0x18c42f81e901b2 0x181c02f85bb022a)) (q (w 0x1dd4448408b80c2 0x166412586e302ea 0x1ac41a9888101b2 0x15f403186e10116) (w 0x181c030805f0b76 0x207c191836082c7 0x58c18386b1041e 0x17c2dd867d0d82)))) (q (q (q (w 0x17e30380610db6 0x139a0b1c9490161 0x17ec125860b07f2 0xc2406c88550d9a) (w 0x10cc33885bb0562 0x1a9425a87530b0a 0x217c19985210a32 0x5b60188625073e)) (q (w 0x58c0b683890dc5 0x18402f857d0d62 0x7242b7416380c6 0x9140f585ba82db) (w 0x181c0b6860b10aa 0x15f403180310c4a 0x19f41c7805f00c2 0xa2a0b7c38d0d82))) (q (q (w 0x20c43e8173888a 0x114c3708215105a 0x2c424986e30d9a 0x12bc37c87370e9a) (w 0x20dc2dd808101f6 0x15f4018862502de 0x186349806100be 0x1a4c42f80e30f91)) (q (w 0x18c193859902c6 0xfb414b40b180be 0x10943da833f07ce 0x72405880610dda) (w 0x18c12582470c16 0x58c036405f80be 0x17c227885f0116 0x17e03183270b32))))) (q (q (q (q (w 0x186397882b074d 0x1da202fc05f14a5 0x1db428b806381ae 0x25e4140406d8e42) (w 0xaf4366408b85ae 0x10cc0d586a502a2 0x1bfc3a98843055e 0x1894108827b09b6)) (q (w 0x15f4349885f00e6 0xc04303805f0cb6 0xadc1cc82ee8163 0x189422b86e081c7) (w 0x196c2be82110436 0xcd4045416380be 0x16ec0a882db0d9a 0x210c312854f0356))) (q (q (w 0x1ac433e86c100e6 0x9ec26d86ff0162 0x17c32d857d02c6 0xc8424b40b18c0e) (w 0x1f54042833908e2 0x117c37086a5069e 0x5340a886cd08a6 0x136c3a986bf0cf6)) (q (w 0x196c13d84df0df2 0x1b320a6c60700be 0x11843e0854907b2 0x6ac0ba814d0c4a) (w 0x1a4c36182fd0352 0x136c37f84fb0162 0x196c303816304f6 0xe9a058c57d00be)))) (q (q (q (w 0x2c442f414d9392 0x49c09a80288163 0x424784bf094a 0x1e0c00d8059017e) (w 0x96c37387c30bee 0x16642dd824f0dc6 0x178c03083970226 0x181c33e86c10cf6)) (q (w 0x2c4056805f0cb6 0x22a00dc85f07e2 0x6c35884810702 0xac41a5833a8053) (w 0x38c1c985948117 0x1c543ec83d107ae 0x13c4e784050802 0xb5c4bc88430de6))) (q (q (w 0xc1c36d891b11f6 0x3c400d86b10d82 0x10c48d40e390be 0x42c08181050122) (w 0x96c3208599018e 0x17c32d86b104a2 0x38c2dd80b10036 0x24401c8550824f)) (q (w 0x1274064876d0136 0x16ec058810b0326 0xa4370409181c6 0x165418b82650d4a) (w 0x25e407e8517149a 0xb6c03682d711f6 0x217c183891b0db6 0x1b0413c84e30a3a))))))) (q (q (q (q (q (q (w 0x2c402f865b0cfa 0x24409380e30b76 0x6e371801b0d62 0xa60b284690df5) (w 0x1a9202fc3d50fb1 0xc44b4406d88be 0x1f43048897049a 0x24600d81830016)) (q (w 0x8e011801d0e2d 0x145c45c80670b41 0x19e00d80230cfa 0x1b041b880910b75) (w 0x19c00d80230cfa 0x1f7402f87168123 0x6c0338091006a 0x854100403590be))) (q (q (w 0x19e1ea893480bf 0x16ea048c34f085d 0x9ac0b380fd0bee 0x2ec00d813f027a) (w 0x26e32d80e5049a 0x7cc0fb80b90169 0x67c47b8123023e 0x1b04227899d0046)) (q (w 0x61404d80e50cfa 0x294a04dc0d90036 0x158a058c85f0c12 0xa8400d40b9822e) (w 0x1cc1b48a4c8193 0x7b448d80e390be 0x26340c2899d0496 0x6c42f867d14a6)))) (q (q (q (w 0x16840f680e281cb 0x24a43ec827d089e 0x61413f869305ae 0x1a42091c01b10be) (w 0x1b041f7879301ee 0x1824227824501ca 0x6c42f81850246 0x52c29f891a81cb)) (q (w 0x170c25787370406 0x3940ea8625011e 0x74405d88b10cfa 0x61444e85bb048a) (w 0x6c42f81230c12 0xafc02582f681cb 0x394352891b05ae 0x6c0918609089e))) (q (q (w 0x6d2072c5ad10be 0x32436140f780ce 0x1f8c38b84db095a 0x1b422986e107aa) (w 0xb2432d81a10db6 0x118431285ad0036 0x7fc042857c8193 0x16ec3a083cb123a)) (q (w 0x84c13d89fb09b6 0x71405d81d10cb6 0x263430482451162 0xd407286b10cfa) (w 0xe82091c01b030a 0x16ec3be8107008e 0x6c05d809b0b86 0xfbc07b4035806a))))) (q (q (q (q (w 0xd42d0860111ee 0x196c3f184db095a 0x1b8431281230c16 0x614229846104ae) (w 0x324036801b0d82 0x9b201ac85f0b5a 0x1f6400d86e30342 0x32642f806d806a)) (q (w 0xa8c0e2816d02bd 0xdd44ff40f7854a 0x3a407386088247 0xd9c23240e78246) (w 0x39c1d183590247 0x6144948a1301ee 0x19f436080c914a6 0xd43ec80e50d62))) (q (q (w 0x32600d885f03f6 0x1b041d4895b0245 0xd407286b10cfa 0x32606482a303f6) (w 0x13ac156835508c9 0x1b04233882b00da 0x1f6407286b10cfa 0x32442f81fb006a)) (q (w 0x614173898a80db 0x19f436082351056 0x6c42f80350fb2 0x1ac403686e10192) (w 0x106c456406d81ca 0xdd404d83a68193 0x54c4c482450b42 0x24a40c281a1081e)))) (q (q (q (w 0x1b0442f8a53080e 0x1f6407286b10036 0x1b43128031006a 0x15ec23b85808037) (w 0x1b622c801a806b 0x6a04dc45b1431 0x116c00d40e588a2 0x3de08a86ae81cf)) (q (w 0x48e14e82991251 0x49e06c89110aa1 0x186446d808f1379 0x271446b89dc826b) (w 0x26a09fc0311016 0x10c407241638102 0xa4c1f185a882cb 0x58c4d8416d851e))) (q (q (w 0x5be0b8842482c7 0x1401d872310bd 0x1c4400d41718016 0x6562d0805c8327) (w 0x25940d4c4770d91 0x1720d5c2d30562 0x7140b741c7888e 0x7560df897c82df)) (q (w 0x6a0f3c3150035 0x76400d41eb88ba 0x7b6391801a83b3 0x6a0f9c4270769) (w 0x10dc00d420b887a 0x89621c801a841f 0x6a0f1c42703c5 0xc6400d42438622)))))) (q (q (q (q (q (w 0x97e21d801a84a3 0x6a135c42708c9 0x206400d41df83be 0x9fe21387d884db) (w 0x1f42140c44d0035 0x109c460428b884e 0xa8621387b8852f 0x110a155c4270fd9)) (q (w 0x109c19742b7884e 0xaf621387928573 0x6a164c42714a5 0x109c3c742e59326) (w 0xc1e21385d285ff 0x6a188c7010035 0x251c00d42238446 0xc664a5801a862b))) (q (q (w 0x1e2a191c8390035 0x66400d4325884e 0x5e621381788333 0x217a196c427112d) (w 0x74c00d432f884e 0xcce213855083a7 0x6a19ac50b0035 0x33400d40cb8196)) (q (w 0xae015801a819b 0xda20f0c1e10035 0x109c1ed4355884e 0x6e010801a86b3) (w 0x38a010c4270161 0x109c09340b1884e 0x49e06c892281c7 0x19e409981c50341)))) (q (q (q (w 0x48c0c280d101aa 0x266c13f81e086bb 0x29541de898709ba 0x6141ae86010246) (w 0x297c41088ac86cf 0x107c018897f084a 0x5ec4564369838a 0x107c01883e5044e)) (q (w 0x1af435a4227838a 0x89c3d9822c86e3 0xda43c087a7070a 0x714018816f0222) (w 0x1dfc022895082df 0x1abc09388bf009a 0x89e22f816f0062 0x10402688c304d1))) (q (q (w 0x49c11389c5022a 0xb7a0b7c0d902de 0xcb40f0422783ce 0x1092116c1850246) (w 0x171a134c3450aa6 0x1f3405b436988c6 0x49c1b4801302e2 0x68c4ff40b781b2)) (q (w 0x117c074827f080e 0x5c40f086090c66 0x5bc09380131186 0xcbc113416f81b2) (w 0x7ec0b78331045a 0x2de06c8127016e 0x1c943be804103b9 0x1e5205bc0d9016e))))) (q (q (q (q (w 0x49e0018041030e 0x18a20b7c11d02c5 0xb5c505418788ea 0x68e1c88121131e) (w 0x58402d87510b45 0x5860c3834700b6 0x58441382d50445 0x5860c386130c3a)) (q (w 0xe440f3893d1489 0xc2442741dd830e 0x16c1b787cb0546 0x184c0b0831103ba) (w 0xe4430a86270ace 0x68c06285a3030e 0x5841c883a282c3 0x61c07289590232))) (q (q (w 0x4f40bd815e8233 0x474127860e82bf 0x151430e861300c2 0x4642c480e701e2) (w 0x58618086190c1a 0x56e023815b0375 0xcbc2308185041a 0x235c08884bc8347)) (q (w 0x147a0ddc77d01aa 0xd720eec68b0606 0x414083832f0046 0x3de0d181c501ee) (w 0x3de07b84e1065d 0x3f451887b311fd 0x71420f87810512 0x79c52f897e83cf)))) (q (q (q (w 0xcba0f3c1c5083e 0x79c0d181dd1336 0xa1a0eec0f704ba 0xc4124832501fa) (w 0x7ce1b381f2841b 0x3f412389ad0555 0x8340d782850512 0x79c0ee81f30342)) (q (w 0xc40dd80f7008e 0x61419740f78346 0x22720eec1b50377 0xdea0d7c1dd035e) (w 0xd54034810301d2 0x1804125832d04de 0x6bc07b846101b2 0x2f44ff41af8376))) (q (q (w 0x48c0d08079083e 0x11c1ea889d065e 0x6bc0d881b302ae 0x27fa03cc0f70346) (w 0xcba05ec32f01b2 0x8fc0ad88bd0246 0x2f2068c0d101aa 0xca42bb40d584c6)) (q (w 0x241c15b89750292 0x55c0b3832e82af 0x354137880d0216 0x34612680d1020a) (w 0x2f406880c70041 0x114c010c0f700f2 0x94c32f407980ba 0x19b449640bd89fe)))))))) (q (q (q (q (q (q (q (w 0xaa41de84770d76 0x51c0a281410bd6 0xf041df88cf082e 0x3561d889de81a3) (w 0x1cfa07bc3911279 0x5720a0c72d0722 0x10c45c812f0496 0x516035829b003a)) (q (w 0x2aa0a3c75508e1 0x2ae039806b0596 0x1b920abc0fb0b6d 0x13fc31540ff81fe) (w 0x236c3cb40bd817a 0x2ae1a080aa82b7 0x2a20d1c8b90075 0xd04039806b0596))) (q (q (w 0xb5c14d81a2835f 0x2ac0d7809705b2 0x2ac0a282f30347 0x4040d182f0828b) (w 0x572080c1450156 0x35c0808025025e 0x1ac14d814501b2 0x8a42a140258156)) (q (w 0x34408d88fe8157 0x46e275832e8203 0xab20a2c5af13f9 0x3441ab415d81a2) (w 0x6be06883608347 0x420d8c0d110b9 0x344006401181a2 0x1e0688006801b)))) (q (q (q (w 0xd920d9c0d110e9 0x3442ab41bb81a2 0x79e06888f883bb 0x25320f9c0d11311) (w 0x3444d3420d81a2 0x89e06883148447 0x522114c0d11055 0x34426e414981a2)) (q (w 0x8fe0688990845b 0x256a127c0d1072d 0x3441f9425381a2 0x98e068853c84bb) (w 0xfba142c0d106d5 0x344132428781a2 0x186068806084cb 0xa9a144c0d105e9))) (q (q (w 0x21402f40d181a2 0xa8e3b2887c80bf 0x2ba153c9f513bd 0x11ca02bc2e300ae) (w 0x4020f8c1f1122a 0x2e60e280b904ce 0x1b4080c4750d05 0x41c16584d884cf)) (q (w 0x191a083c04d086a 0xf7421281c504f6 0x1d4c272854b08e2 0xa3c1a583370a26) (w 0x1d4c40042a98526 0x4542b686470122 0x41c15486690226 0xa3c09380e50cfe))))) (q (q (q (q (w 0x19940b6826703f6 0x676432819c820f 0x1994148828f011e 0xa44147819c8553) (w 0xa441478864833b 0xd2c072867e8557 0xcd2156c91d0cd2 0x11e4008862d12ae)) (q (w 0x75421286830386 0xf3c1e4814b07ba 0xbb426c84fd1036 0xa5414882ad008e) (w 0xa3c14982ab066e 0x67403e80850ada 0x198415485a9024e 0x19bc0fd8665020e))) (q (q (w 0x41e08080e704ce 0x18b20cec47d0c59 0x1c342d441cf839e 0x9fc0738665011e) (w 0x19840ba82d7080a 0x140414882ed035a 0x73c10081d10a62 0x14cc25084d703fa)) (q (w 0x5441478295079e 0x99c33781070be6 0x1c0088306820f 0x6ec22a81f101ca) (w 0x84c108867f0ada 0x7140e1840d0c8e 0x109420e8683037e 0x460c28107051a)))) (q (q (q (w 0x191c109853b0cfd 0x22b406481c5080e 0x440c2826703f6 0xa544594011820e) (w 0x99c33785f3051e 0x1a0a008c011020f 0x440ddc62d08f2 0x73e12f82de8023)) (q (w 0x4433984770d05 0x7c6288867e8023 0x7c20fec3030cc1 0x27dc287852f01ca) (w 0xa54147877f00fa 0x199400886770cde 0x6ea0f8c10701ce 0x19940b681f101b2))) (q (q (w 0xb5c494416d81ce 0x67408381bb865e 0x19dc0fe816d04fe 0x1842008c2670022) (w 0xe8a008c01103d6 0x40400841078452 0x21fc06d812c8023 0x4060ac87990246)) (q (w 0x18a2096c2d10489 0xa5a0b6c21308c6 0x2854375865f12c2 0x676052809d0b7e) (w 0x1a5a0f8c303040d 0x11d419781f1067e 0x1b440a884a283e3 0x68402e847508be)))))) (q (q (q (q (q (w 0xb24197845f04fe 0xddc209834483fb 0x2ec0fe4267859a 0x11d416480d90b7e) (w 0x7c623a862903e2 0x7f64af84550441 0x27402e8a1502a2 0x117c368832f0046)) (q (w 0x11d416480d90b7e 0x5d41338404851b 0x3e4258835f035a 0x2412133c0bb02a2) (w 0xddc0e18345004e 0x9e0c289290cf2 0x99c34b82bf1085 0x16fc146802700ba))) (q (q (w 0xd1c34282c901b2 0xcbc23a86290da2 0x197a146c45f04fe 0x1ad2147c11d0fc6) (w 0x2fc245828f06a2 0x1b142f4859d00f6 0x130203dc011068e 0x1ec161865f02da)) (q (w 0x257c38f80590b02 0x131c3b1801701f2 0x5d40d686ff09b6 0xc3c22a832d0442) (w 0x9fc1648a13068a 0xd1c146833f0d2e 0x117c3688151065e 0x6ca00bc4750c52)))) (q (q (q (w 0xc3c1bf832d111a 0xb2400b82bb02ba 0x117c13f84eb0d0a 0x11d4197828d067e) (w 0x202c0888370802f 0x1bfc26d87e30cbe 0x5d422a81ad0442 0x5c2df8103065a)) (q (w 0x117c36882c902a2 0x5e14684750c52 0x1ee19781850659 0x54400b807d0339) (w 0x1cec146807b00ba 0x11d431486d10592 0x16fa00bc45f03e2 0x2540508a1503fa))) (q (q (w 0x249432f407b88ea 0x93450d80958392 0x109444682490c02 0xd1416085530a6a) (w 0x1b441a3815100f6 0x9fc1978a1308ea 0xdfc1ac800508be 0x1ee16480db062e)) (q (w 0x2fe06482870849 0x6142d084070c02 0x5c06d807b00ba 0x9fc164832f03e2) (w 0x5e23a862908be 0x2c0c480dd0659 0x118c164832f002e 0xffc05f81a0802f))))) (q (q (q (q (w 0x1684300845f04fe 0x1ee19784630592 0x17ac04a82e904d1 0x117c13f86d11426) (w 0x1a41aa80050c66 0xb241258601065a 0x11d423186290d0a 0x1ec02e832f05ae)) (q (w 0x1ec1d9831a80f7 0x99a03dc32f049a 0x257c2c081a3013a 0x1a5c16a868502a2) (w 0x15942e8409585ae 0x714013865f0346 0x25402e899d0046 0x1154368831b0442))) (q (q (w 0x1cec2df845f0766 0x1ec05d80db01b2 0x118c31486850592 0x11d419782dd05aa) (w 0x274013805c80f7 0x1fe42c080950346 0x8840a181d1082a 0xaf412286d107fe)) (q (w 0x1a1422f83b308aa 0x16fc16a84630c52 0x1cec05d807b113a 0xcbc16e82c901b6) (w 0x1be43ea402788ea 0x1bdc3fc84af085a 0x1ec0138248812b 0x2542df40278592)))) (q (q (q (w 0xb2423a80bb01b2 0xcbc01382c480f7 0x1a5c15f82ee804f 0x16040d1809d04ce) (w 0x118c314801700f6 0x1fbc097818500ba 0x1b4401381890d0a 0xb241d9847508be)) (q (w 0x1ee22a8221065e 0x94c4af828f0b01 0x1ad204ac6850b2a 0x136c04a8391073e) (w 0x6b426386ff0a3a 0x5c03d837d0702 0x54422a822102ea 0x61402e845f0da2))) (q (q (w 0x18a419782c9004e 0x197a03dc47508c6 0xe7c3f186b51016 0x131c37f851d09b6) (w 0x27bc0528381035a 0x54403d85bf01b2 0x117c22a86d10442 0x5d42318629002e)) (q (w 0x1fbc097818500ba 0xb240c484750d0a 0x81a03dc027065e 0xf1413f811b0852) (w 0x1b4204ac81b0df2 0x5c04a809d88be 0x1154110807b08ea 0x54404e40178986))))))) (q (q (q (q (q (q (w 0x118c314801700f7 0xcbc23a818500ba 0x18a200bc2c9004e 0x61402e846300f6) (w 0xb24013832f08ea 0x1740ba8017035a 0x9c19782c9030a 0xc0c0cb8206802f)) (q (w 0xb24013888d07f6 0xcbc00b82d70d2e 0x5bc129407b88ea 0x117c36881510e3e) (w 0x5d423186290d0a 0x11d40c2805d05aa 0x9c197801700f6 0xb5c34b88630592))) (q (q (w 0x1ee23a832f002e 0x23140818113122d 0x246204ac0d90b02 0x11d4197801705ae) (w 0x197c22a870e813b 0x118c04e86b51016 0x25405680d902ea 0x5c16b807b0b7e)) (q (w 0x9c0c4818500ba 0x5e19784750592 0x5c05280a10e75 0x9c0c4807b0b7e) (w 0x5e23a832f0592 0x59c3fe86010291 0x4f40be4027830a 0x16ac384861280f7)))) (q (q (q (w 0x27617d8842812b 0x2052c15100bd 0x4424a40018022 0x2fe008838a815b) (w 0x13c208dc011053d 0x44016413d8022 0x59e0088382805b 0x15a014c0110051)) (q (w 0xee401440118022 0x15e01887288053 0x7520b6c34d11d1 0x2dc010406780ce) (w 0x12ec13b85bc8043 0x5f61f18a0a82df 0x22a209ac1350b61 0x22a41974189841e))) (q (q (w 0xb64136871304fe 0xbbc157817c832f 0xdfc184819700b6 0x10c4cf807305b2) (w 0xccc1bf8189091a 0x1c5416c81970016 0x10c3b980a68087 0x1be03780430266)) (q (w 0x182053c13d0a6d 0x4b4003413d8226 0x5640ed815304ba 0x118413f81a0825b) (w 0x298c0c281eb025a 0xfe4265412d803a 0x4b438b82c88313 0x922096c1eb02b2))))) (q (q (q (q (w 0x31c44082610512 0xce44cb839e818f 0x136c27187530a3a 0x67616b806e832f) (w 0x11d403641a392f2 0x20440c841ad8e76 0xec12088088323 0x25407387328367)) (q (w 0x5440d384c70ec6 0x5d42fd805d0b8e 0xa640c881eb0536 0x142444f8133025e) (w 0x5044044095835a 0xa6c2fd84aa8283 0xd8a0c8c12f0532 0x6440a085d90602))) (q (q (w 0x48c0d94191825e 0x25604a812f0322 0x48e02b80d31109 0x44401d876d00ad) (w 0x1c844974057845e 0x1dac49741918222 0x18f40c88771002a 0xb3a00ac11100ae)) (q (w 0x39a000c00109ee 0x211c3104057865e 0x16dc02b86a10062 0x7040e64015802a) (w 0x66c01989a5031a 0x33c0ec824901de 0x27f408b832704c2 0xe0419783890b2e)))) (q (q (q (w 0x39436b40338db2 0xcc00a40ef8696 0x15c350832f01de 0x135c4338198802b) (w 0xe7c0e585210882 0x8542c587f68067 0x6400840ef8102 0x1cdc28c8201073e)) (q (w 0x85425784ad094e 0x3bc061815706a6 0x14ac36b86b90bba 0xc431085b70102) (w 0xc9a008c0150af6 0x16dc008863d0aba 0x1b5c0188621042a 0x165c00a857b0a56))) (q (q (w 0x4434a89fc8023 0x1a82008c5970cea 0xc4310808500ae 0x112200cc0150af6) (w 0x1dc03a82e30236 0x2bc1cf88910faa 0x1d04254851d0a96 0xcbc0e881ff09aa)) (q (w 0x15e1a982150076 0x14ac36b80110032 0xc431080150af6 0x6fc02e40118d72) (w 0x6652a805c802b 0x17203ac17b00b9 0x59410140778ffa 0x167a057c1510fae)))))) (q (q (q (q (q (w 0x12140e540c3875a 0x86c4f5851501df 0x135c37481fe82af 0x31a0b2c5550a96) (w 0x9c02e40c7821a 0x4364f280a4804f 0x1ea0bdc74f0121 0x17203dc031037a)) (q (w 0x1d9437a41919252 0x6fc0af41998c9e 0x23c3ac85c282bf 0x23c0b086148337) (w 0x69e0db805c82c3 0x15aa0d6c24f127d 0xe040d141b38122 0x276184809c836f))) (q (q (w 0x18320dec0bd054d 0x117c204879d13da 0x6fe036847d08c2 0x8a2083c8ab020d) (w 0x6fc51d41c19156 0x120431a41bf80da 0xf41c081c98c86 0x21b425683090a32)) (q (w 0x1e7201ec0f101f6 0x6c408f41cd81ce 0x6c60d880b4823f 0x7320cec3910339) (w 0x84c3fa81cd811e 0x8cc53186e50242 0x7561648645046e 0x9ca0b2c16508e1)))) (q (q (q (w 0x6dc24041db8462 0x76a0f8c50d036f 0x1b943148213039a 0xb240ea8a630c8a) (w 0xb840178000839b 0xbe046800185da 0x3520eac2c901cd 0x3564f58703090a)) (q (w 0x1e7432186350a9a 0x1f2c4c18a6083b7 0x6f41c8837b0612 0x2ec0ea879d03b6) (w 0x5ac3068643039a 0x6b409441bd94c6 0x9640a786f90e9a 0x9cc46a84af017a))) (q (q (w 0x76c04785c313f6 0x5ac0de81d50f3a 0x18bc321863b0c1a 0x11e40df8a63039a) (w 0x12c2924129839a 0x10c52688fb04a2 0x3d405d84e8829f 0x4a6094818e82d7)) (q (w 0x182015c02b11f5 0xb240364061823a 0x5ae383816a835b 0xc7c1718a41017d) (w 0x146447581c9036e 0x1c2425784ad0e9a 0x18dc1ce879d01c2 0xc1401d40bf8c86))))) (q (q (q (q (w 0x6dc01e83090702 0x1d3428c88eb0392 0xe7404784af095a 0x11fc008403d8c86) (w 0x2e42c440e19492 0xd2c0b540b98a8a 0x4ca0b5c2d7036e 0x4435641bd92f2)) (q (w 0xbdc3f487948023 0x726047816a837f 0x8d42fe816b1469 0x1e7404786df0f3a) (w 0x11e423e80e101ce 0x73601888ef0242 0x17f4045816b145d 0x76e3ce82350816))) (q (q (w 0x11f407341fd835a 0x53e0b5814e8403 0x2e204ec09d1499 0x2e60788031011e) (w 0x30405c814f1495 0x1e7407082350176 0x2e623e81cd01ce 0x23c31381f102c1)) (q (w 0x39c3ce82350062 0x58607381fc829f 0x53c07a84af0e9a 0x2e6070847d0172) (w 0x39c3ce808f0241 0xd6c09041cd8062 0x1740d680310816 0x11f411b8239039a)))) (q (q (q (w 0x53e23e814e83e3 0x1d340d6820103b5 0x7c40a780f5095e 0x2e647780e10172) (w 0x183404781d50f39 0x53e05c80e18062 0x58201ec03d01f5 0xb240a7863510d6)) (q (w 0x2fc01e414f8172 0x23c11a854d0c6a 0x53c19780e70f3a 0x26bc01880b90c1a) (w 0xf605c814f0c6a 0x15a430189f30ea1 0x1e7411a858f041a 0x18bc0d682c901ce))) (q (q (w 0xde441940b9807a 0xf408e85630c72 0x8540a38090817f 0x1e7432185690c06) (w 0x39c3ce82b1017e 0x18340d6863b00f6 0xb2428d82350062 0xf7c07080b90c62)) (q (w 0x183431f82350c86 0x1ee0d680310c76 0xd3c090821502c9 0x25ac068887314c2) (w 0x1e742c78a2d0bfa 0x8d40d6803101ce 0x1ec23e81cd08f2 0x2e6078803d0282))))))))) (q (q (q (q (q (q (q (q (w 0xf205fc20100f5 0x3040fc40e193aa 0x50403040c181c2 0x2982070c0f1007a) (w 0x3842fe80930122 0x30407a84af0e9a 0x8d40d680bf0f3a 0x2e403d847d039a)) (q (w 0x1ee01880b90a82 0x8a41638385009d 0x25e447d88430346 0xf4078804f8086) (w 0x180c474407b80f6 0x6b431d86310ad2 0x3d205cc79d046a 0x1e7405c80c102f6))) (q (q (w 0x17f40498a610242 0x73403080e70f3a 0x8d401e81ad0062 0xf6255807b0592) (w 0x27f203dc8a50751 0x25c198403d807a 0x203c21a88310686 0x40a05cc2eb00ba)) (q (w 0x1f7a05fc0d30302 0x1c843ed80490686 0x69445380bf0266 0x10c01882d70172) (w 0x2e4091803a8173 0xcca05fc03d0b4a 0x2e00580d705ba 0x30628984d70149)))) (q (q (q (w 0x35e05287490121 0x2fe47780bf1495 0x25414c829d0809 0x3860098009001e) (w 0x13a415780fd0fbd 0x3c616b80850866 0x6da01ec03d0b49 0x17f453080f10ec2)) (q (w 0x39c3ce89451496 0x2fc01e81110592 0x21402b40bf846a 0x23bc05f89fc80af) (w 0x3c608a80b8817f 0xf408a80b901d9 0x53205cc9fd017e 0x35a076c115038a))) (q (q (w 0x1843ce8a610126 0x3c416485fd01ce 0xf420580ed00ba 0x12ac4fe80b9017e) (w 0xe8c1f484c8807b 0xf2049c0eb04c6 0x61402e403d846a 0x2fe0ac805c8173)) (q (w 0x172025c04b00b9 0x11c02e40eb82aa 0x14e0d28052808f 0x172076c1b500b9) (w 0x71402e40f18386 0x3f60d2818c81eb 0x17208ec18300b9 0x13402e40418082))))) (q (q (q (q (w 0x48e45e805c809b 0x1720a0c2a100b9 0x79c02e4147917e 0x53e481805c829b) (w 0x1720aac67900b9 0x1dfc02e41598e2e 0x5964b6805c82c3 0x1720b4c16900b9)) (q (w 0x54c02e417b933a 0x60e3cc805c82a7 0x1ed20c2c22700b9 0x69418c418d834a) (w 0x70e456805c836b 0x1720e2c1a512cd 0x182402e41498292 0x756276805c839b))) (q (q (w 0x1720edc22d00b9 0x95c02e41e7880e 0x7e613e805c83e3 0x1720fec49b00b9) (w 0x97402e42018896 0x89e159805c841b 0x172116c3a500b9 0x14fc02e409f813e)) (q (w 0x8c6143805c845f 0x172033c06700b9 0x11402e41e183c2 0x6860d0805c808b) (w 0x172119c9ff00b9 0x32402e40238046 0x4fe0d2813e8193 0x1720d2c95d00b9)))) (q (q (q (w 0x49c02e415f82be 0x2de05b805c824f 0x172010c02100b9 0x40402e41bb8376) (w 0x4b6096805c8203 0xf202ec1bf00b9 0xf60188121035a 0x147407381b700b5)) (q (w 0x63a0d6c27b09c6 0xb240d6418f807a 0x292c0c7821303f6 0x149c18641ad91de) (w 0x11bc09580890642 0x152c3eb833b066e 0x13543a0852f110e 0x6b42fe408989a6))) (q (q (w 0xf409485a48257 0x6b646581b28253 0x1d4c02f83c70121 0x277c26884db0e82) (w 0x298402d80bd069e 0xf409e80e7018a 0x84c25582c903f6 0x4a4095840b031e)) (q (w 0x6bc1d1403d8bfa 0xf611a803c80bf 0xb5c4bc839500dd 0x170c05d809c80df) (w 0xa61a48028813b 0xa2c16b80d1020d 0x1b401e40bd88be 0x34c0b0403d8592)))))) (q (q (q (q (q (w 0xf601e89fc81a3 0x10c0b280d10245 0x160a026c147009a 0xf409040d1849e) (w 0xb9201ec2c903d6 0x3ac0f0819505ba 0x261c3d680ed02f6 0x68405c8019019a)) (q (w 0x12c0994019807a 0xb5c02e82810322 0x11601e80b9008a 0x16e427985e10d45) (w 0x176138862301ce 0x64413f81eb0089 0x1abc022c03d05ae 0x34e102803c819b))) (q (q (w 0xb7a083c0cd065d 0x1804125814106aa 0x76401e4121807a 0x2e605c803c8253) (w 0xf2095c1ed0079 0x36c01e40dd81ba 0x33e067803c81b7 0xf206cc0d90079)) (q (w 0x8f401e41478482 0x63e130803c82cb 0xf20d7c2450079 0x92c01e41b3848e) (w 0x1d603a803c836f 0xf208ec11d0079 0x8ec01e41bf83be 0x5fe0bf803c83b3)))) (q (q (q (w 0xf20efc7b30079 0xa0401e41ed9082 0x64e0c9803c83f7 0xf20a0c1410079) (w 0x53c01e4205913a 0x5660ac803c829f 0xf203bc0770079 0x7cc01e4235922a)) (q (w 0x8de43c803c83e7 0xf211cc9110079 0x5a401e423b899a 0x5ee0bd803c82d3) (w 0xf20c2c1850079 0x31c01e423d93e2 0x6360c6803c818f 0xf20dac1b50079))) (q (q (w 0xc8c01e424194b6 0x91e15e803c848b 0xf20e6c1cd0079 0x65401e41e983d2) (w 0x9263e9803c832b 0xf20eac1d50079 0x8fc01e41db83b6 0x79e0f3803c847f)) (q (w 0xf20bcc1790079 0x7f401e424b8bf6 0x806100803c83fb 0xf2106c20d0079) (w 0x64401e424f865a 0x94e509803c8323 0xf20e9c1d30079 0x78401e40cb8196))))) (q (q (q (q (w 0x6860d0803c83c3 0xf212bc3270079 0x8c01e42338466 0x5c60b8803c8047) (w 0xf212cc6010079 0x1c3401e40e381c6 0x6960d2803c84bb 0xf20afc15f0079)) (q (w 0x2dc01e40f781ee 0x86010803c816f 0xf203cc0790079 0x40401e41bb8376) (w 0x87e10f803c8203 0xf2130c7ef0079 0xc740a44027804e 0x9440e9403d80ee))) (q (q (w 0x8b403bc1a50256 0x1d406582230f5a 0x75c2c44149823a 0x197a111c6270c52) (w 0x156401984770426 0xd2c1bd81970702 0x39c02d825f011e 0xec2f881470292)) (q (w 0xedc5058255133e 0x41c0728107019a 0x12c3e240338d5e 0x5c401d812b045e) (w 0x10c0198107019a 0x33425c80cd06e6 0x336078822c8067 0x12c0c5858f02b9)))) (q (q (q (w 0x57605c803a820f 0x73a0c5c0b9065d 0x62c0958185019a 0x4740ae814703b2) (w 0x9aa066c0330172 0x12cc127415d802e 0x170c2d34185804e 0x139425a82790c1e)) (q (w 0x14844f08a1c839f 0x3d4073805b039e 0x93405d80cf0402 0x9020ecc1af036e) (w 0x78452b8237041e 0x774076815501d6 0x76409481bf0462 0xcc0af804502ba))) (q (q (w 0x766197815d819a 0xe41be822b0841 0x69c0e180eb0272 0x7740768155029e) (w 0xec09481bf0462 0x57c066815d03b2 0x2e40c240cd8066 0x4e623a891681d7)) (q (w 0xcbc06680e5008a 0x402066c0cd01ca 0x654122820d04fe 0x2fc10441018172) (w 0x9bc11a813b0046 0x5ec00a81f3035e 0x8fc08080dd01b6 0x12e401880b902a6))))))) (q (q (q (q (q (q (w 0xce0668033017f 0xf202ec05d0cb1 0x9640db81310096 0x2dc135404b8326) (w 0x9a080c033019b 0x49e09381e1008e 0x2514450819704a9 0x27c0e9812b044e)) (q (w 0x5840a4807d004a 0x2dc02d80430096 0x40406c8127076e 0x76c16f409f8066) (w 0x36401d814504be 0x364093809f0277 0xea04fc0330202 0x124445d4101828e))) (q (q (w 0x7f402680bf021e 0x87a026c09f0066 0x9c0ca80470082 0x7740e389708083) (w 0x65412c827f03aa 0x13405c8047824e 0x132019c03301b2 0x13422b80330a56)) (q (w 0x13613f81ba8067 0x2e40d2831705bd 0x4840288026813f 0x1341358141013e) (w 0x140c5824e809b 0x90c1bd404d809a 0x41c03b409f871a 0x11402583b701ce)))) (q (q (q (w 0x12e019809f0086 0x27e11b820f0305 0x8cc0d0820b01ed 0x3b40a6819f0462) (w 0x96404f81e1003e 0x2e40138195039a 0x47403b401f8066 0xf612c803c80ef)) (q (w 0xc244cf81ab02f9 0x12c04fc0e700b6 0xf205fc04d003e 0x4c405f837f0072) (w 0xedc03b8193036e 0xb7a01ec04d003e 0x7c01e8003013e 0x197a001c04d0096))) (q (q (w 0x247c314403d941e 0x13630781190b12 0x32413582850745 0x10140f383750342) (w 0xc197827f0066 0x4dc13740778316 0x1140808002813f 0x3260b2803a817f)) (q (w 0x52c4cf819b1415 0x3240d781d1045e 0x2ec06d80e700b6 0x11405f80770006) (w 0x27e0cf809e817f 0x1344fd83031471 0x74407c84ad09b6 0x17405c809f035e))))) (q (q (q (q (w 0x9d204fc0e700b6 0xcac2d385bf07be 0x27c2da85bd0b26 0xeac073805d00b6) (w 0x33c0bd81a10032 0x1dc00180bb0066 0x6a00cc0bf0172 0x52c26d81591142)) (q (w 0x58c07d88d5095a 0x47c1d3401b8166 0x33c20283750746 0x2e40bd80f5139e) (w 0x6c139860e80bb 0x2442b0401b8166 0x6c2d185bd0a46 0x73c0d885130a8a))) (q (q (w 0x6bc01181f7049a 0x5a41128133130e 0x273c07a80f100ba 0x2ec06e80db02f6) (w 0x57c05c80bf0006 0xcc00c80e700b6 0xc080801980ee 0x641c382d28037)) (q (w 0x4a4118405d817e 0x17400d803b02f6 0xe00c80770006 0xcba00cc0e70a89) (w 0x24a00dc27f0342 0x3ac0198003008a 0x17a00dc01b065e 0x2e420282e706ea)))) (q (q (q (w 0x9fc0018033065e 0xe00180e50036 0x12c09d401b819a 0xc06c801b003e) (w 0x7e0d6865c8037 0x2e400d80470005 0x6a001c00301b2 0x1f82001c0030a56)) (q (w 0x654122821f04fe 0x2e4001812d004e 0xce02881228037 0xc09680db01ba) (w 0xc25c801b008a 0xc02084b88037 0xe00d80d90036 0x186200dc1950075))) (q (q (w 0x62c03640418546 0x2c425940458006 0x1141278259004e 0xc036832f0036) (w 0x9e05c81010037 0x36c06e81330321 0xc0fc801b05ae 0x26141034045804e)) (q (w 0xcbc022804788ea 0x93413c83fc8097 0x27ea028c4ad09b6 0x10402681b10166) (w 0x1440d781d103de 0x1cdc26d851913c2 0x8d407c84af095a 0x1c22f805b0b66)))))) (q (q (q (q (q (w 0x3d400a80330046 0x36c06e89cf02f6 0x7c400d80bb019e 0x11400180270096) (w 0x1184001806d065e 0x114c00140078006 0x840364007800e 0x1c0018075002b)) (q (w 0x67c1ea80ec8037 0x2dc03c81a1048e 0xcbc00180070036 0x5200dc00300da) (w 0x1c001801b0286 0x1e200ac00308a6 0xc19780b700ce 0xc0368015000e))) (q (q (w 0x1b42001c00308c2 0x11d431485bf11ce 0x1e0018017149e 0x13d200ac0af0679) (w 0xbe4053401b92f2 0x21b4185842b0a0a 0x285403080ff0d6a 0x1be436286970186)) (q (w 0x1c2425784750442 0xff422f805b011e 0x11c2298417078a 0x289c1104021800e) (w 0x114c00b805b011e 0x1c2d980070042 0x1ad40e482208043 0x5c05e845300b6)))) (q (q (q (w 0x86003802108ea 0x10c0b589790a49 0x16cc010832e8047 0x1184003c187000e) (w 0x11d4018865e8043 0x1d3c0454027800e 0xb3402a403381f6 0x628182ed0002)) (q (w 0xb3425889bf0809 0x1aa4001846b01f6 0x21c01680008083 0xc1f88041011a) (w 0x1aa415885e90d8a 0x1a5c13f86d108c6 0xcbc0138021000e 0x164158802e8003))) (q (q (w 0x623a80008043 0x600084750b7d 0x9e01889950c9d 0x600380730001) (w 0x95c069818f0511 0xbe097824e800f 0x414081801d00a5 0x14c45c81088083)) (q (w 0x12240d940458006 0x50c07e404784ba 0x12e0c6824f03c6 0x14c01780a10211) (w 0x14600081790006 0x712029c071008d 0xbc127817902fe 0x15635780010006))))) (q (q (q (q (w 0x1abc02a85df065d 0xd6202ac45304fe 0x154012c483004a 0x406c86af0002) (w 0x228202ac6af00e6 0x14c1ac4059832e 0x10c01780010006 0x1abc01286af11ea)) (q (w 0x9600080d90002 0x9402a8461004d 0x2c10f8046804f 0xcbc0008003002e) (w 0x1aba013c027004a 0x401380a30906 0x9600080d9004a 0x9e0008179005d))) (q (q (w 0x2d2017c08500b1 0x9bc132836d03be 0x1e7c07481250736 0xc5c18980650206) (w 0x60416b87730472 0x940008027149a 0xb2c24140258272 0x9609c8001004a)) (q (w 0xcba029c0690319 0x1cc09c4025804a 0xac400a4025804a 0x406c8024802b) (w 0xde01b824e804b 0x9fa02ac2d704c1 0x165417f884307a6 0x5c063813905ae)))) (q (q (q (w 0x235a00bc001004a 0xc444180630222 0x36400b832e804b 0xdc02540178002) (w 0x12e2318050806f 0x5d423a87c30cbd 0x1140d981b7049a 0x4025800b0006)) (q (w 0x77c3c682b88017 0x40c11e826b1086 0x60403880e30382 0x452682d70ee6) (w 0x9c02a8027002e 0x5c005819d0016 0x2e197800b00e6 0x285431485f51115))) (q (q (w 0x5d400183fd08ea 0x160058005049e 0x10ac3a98739066d 0xd3c13d870b09b6) (w 0x293c50a865f0436 0x120c23184750442 0x2c00284570146 0x9c01b40058002)) (q (w 0x4140f68103012e 0x400b80990226 0x4fa002c0050006 0x9c3c2806b06b2) (w 0x7408a80310006 0x5c000880b138a 0x202c05080368017 0x40018031138a)))))))) (q (q (q (q (q (q (w 0x14a022c00b002e 0x2c02280a911ae 0x271400e80310006 0x2e00b80011016) (w 0x7b40138031006d 0x202c4e2801d0016 0x5c00080030062 0x600080d9000a)) (q (w 0x40f5400581ca 0x5e00080e68017 0x1852013c00100d9 0x168a01bc5710422) (w 0x7d2022c5610422 0x169c307856b0102 0x168c46485b48097 0x14600186f50ac2))) (q (q (w 0xc10880150af1 0x5640d874d0e6e 0x18642b3816d0c3d 0x159407d84af002a) (w 0x15140288037008a 0xc025801700b6 0x12c0014051804e 0x1bd407389b28097)) (q (w 0x14e013804b0002 0x16d40a880190e8d 0x402985610b46 0x14e013804b0006) (w 0x84400a809b0ae5 0x12bc25684db009a 0x400c856501f6 0x9c0258053006e)))) (q (q (q (w 0x12c029804500a2 0x30400f4015804e 0x5200cc56b0caa 0x1b400c40158016) (w 0x5c02d80050cba 0x2c30780030002 0x6cc24481b68033 0x364017401f8006)) (q (w 0x160406a857e805f 0xac4044402f805e 0x1a2435986ab014a 0xde00080030aea) (w 0x16c0598019005e 0x5c01383f1128a 0x18a2017c015000a 0x159c30c862702ae))) (q (q (w 0x251402d8019005e 0x245a017c005002e 0x9542f8803502ae 0x1402d8019128a) (w 0x11a017c017005e 0x36400181ff03a2 0x11604288a10e8a 0x15e42af825b0989)) (q (w 0x9c06280450b02 0x400180e700b6 0x2cc0178019002a 0xbf408d4015800a) (w 0x111403f830d0a0e 0x1d4c3a1833b0372 0xac4314880104b6 0x186c073805b1282))))) (q (q (q (q (w 0x4642c486270ace 0x1854000806d0c3e 0x6400280b3002a 0x1952005c00b005e) (w 0x2cc2d3860f08da 0x20043a080a4802b 0x15842d185b50b7a 0x151402d80150dea)) (q (w 0x7ac05980270006 0x5600280170002 0x423b802b0cad 0x1fcc01a40198cbe) (w 0x64005402b9416 0x4cc09788c68033 0xb5c47d81fb0092 0x11616d802f8002))) (q (q (w 0xaa005c00b002a 0x39c0e8805b010a 0x40f580350076 0x2c505800b0032) (w 0x7fa005c00103d6 0x8543ea808302e6 0x1be436886cf069e 0x12bc4da874d0e6e)) (q (w 0x16c00080030e12 0xc400b8545000a 0xf3200ac0270016 0x144c299833b08d2) (w 0x544158883d13ce 0x542b8857f0af2 0x5c2a2805b0006 0x14013800b0062)))) (q (q (q (w 0x16d406b85bc802b 0xc00a85610a46 0xc400b805b004e 0x23a200ac0050016) (w 0x18542b3861f1282 0x16c00280150b46 0x2c0188027002e 0x660d486d0802b)) (q (w 0x17c401d83af0069 0x26dc0b588da8057 0xb5c0fd8022808f 0x8544f340238002) (w 0x11c01185750d66 0x16c01380150006 0x1400580310a8a 0xae002802b002e))) (q (q (w 0xb5c03781fb0379 0x1260008043009e 0xae00580150056 0x17c401a810d0031) (w 0xc00b805b0056 0x14013800b0062 0xb5c0fd801a8057 0x4015899f0086)) (q (w 0x5ac30c401b802a 0x39c024805b0a8a 0x168c00a80011416 0xc400d80050c4e) (w 0x22405240158016 0x16442cd82b1042a 0xcea00dc0010006 0x135c3a980a50b0e)))))) (q (q (q (q (q (w 0x6c42285210a32 0x31c00180850d1a 0xc402d802707e2 0x1400b89450016) (w 0xda00dc927002a 0x6c2ba86b3042a 0xc402d802707e2 0x1400b89450016)) (q (w 0x6c012802e8037 0x5c00a800b01b2 0x1b1402b859c8037 0x16c01a86b50be2) (w 0x39c00884770062 0x5406380050036 0x4fa00dc00b0002 0x45400180d900f6))) (q (q (w 0x96005800100da 0xfdc054402b802e 0x202c4e28229003a 0xac0b880d9106e) (w 0x54018801b022a 0x11430a401b8016 0x6c30c8a0b0602 0x940058031002a)) (q (w 0x6c5058017002a 0x16c2005c00b0062 0x1b2c472401582b6 0x79200dc0030b72) (w 0x5447086f50426 0x23cc02d8003011e 0x9c00b805b0036 0x27200ac8ed000a)))) (q (q (q (w 0x23c0238003093e 0x6e00b805b0006 0x16e42de834b0bb5 0x169c25d85b10b6a) (w 0x7400d83e0803b 0x10c0fd801700b6 0x9c000801505ae 0xcc32a4015800a)) (q (w 0x1b3a00dc64b0cba 0xcea00ec08f144e 0xac41e6874b0052 0x206c17c801d02a2) (w 0xc07d84af0e9a 0x1bd200ec05b011e 0x105c00d801d1472 0x5400b805b011e))) (q (q (w 0x1d2a00ac027000a 0x23c00a876511b6 0x1400b805b0006 0x3bc0b74015804e) (w 0x16f41a585bf13d6 0x6e2d384bb0b62 0x1400b805b002a 0x148424285e4802b)) (q (w 0x764f5839f0396 0x12d427d802101f1 0x1f0a012c5210a32 0x121c056849902ee) (w 0x85c012848102ce 0x234314801d0432 0x185430f8033010e 0x183c30c86270ebe))))) (q (q (q (q (w 0x542d185c50c36 0xfc4001801700b6 0x8a00ac005004e 0x23c0cc801d811e) (w 0x16c00d801700b6 0xf840028015002e 0x5416b804303f6 0x5600081eb0002)) (q (w 0xa00dc2dd0481 0x23c513808f03ca 0x16c04781f48047 0xc3078027002e) (w 0x17dc28180208053 0x162412d802d0dce 0x18a408c861f0c2a 0xc01185c50c36))) (q (q (w 0x25409988c68043 0xb5c02181fb12f2 0xa400b805b0042 0x541f88001004e) (w 0x96c0684021800a 0xc0a8800b0f06 0x16d42d380150b7e 0x842d18001129e)) (q (w 0x133a00ac00103d6 0x17c401d821303a2 0x1422f805b011e 0x8600a803d1416) (w 0x17c407389e900b5 0x8400c8151000a 0x40018a0b007a 0x1b42da4021802a)))) (q (q (w 0x142de82b502a2 0x74401085a70b46 0x5400080030076 0x120a00ac0150972) (w 0x8602181b5012e 0x400180d90d5e 0x36401040238016 0x8600580010006)) (w 0x8c00a80450d5d 0x23802a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1589363),(1,1589294),(2,2040002),(3,12953321629),(5,1589400),(6,98967590600843),(8,128657894416490),(10,13020692638),(11,1761474),(12,15705358438),(13,15772434571),(14,614089291515276773989596717087),(15,106664574533697),(16,128656753574047),(17,131956429308096),(18,874017708070119397536651534359),(19,1892546),(24,1581239),(25,36573806509518714615095318),(29,1917106),(32,7600779221730224848943),(33,1695883),(34,129206509387935),(45,14362787926),(48,123708078825625),(49,113810192195723),(54,1892466),(85,1085473624411078809),(101,106115020046450),(108,1302683),(110,1269899),(111,10552465438553030713399),(112,1925315),(114,2039922),(115,1761394),(121,2029367048982220718102),(149,873796743262683250),(151,873792345753075846),(154,69521499588928199467917359),(158,123708078547097),(196,74962293205222906729660587),(209,15772385487),(215,12617924778),(235,12987070844371909402653),(244,129204562944139),(245,1499250),(253,13557194866),(258,12617859231),(261,124808731189362),(270,132504104575136),(273,106394622530888827910414390),(274,15235178610),(283,15772303499),(285,1008912432087941150),(292,14765670559),(293,14094516383),(297,132506923581613),(302,11946770591),(303,14161436786),(321,128652659474566),(367,1053957775351300234),(592,3547439),(602,3547423),(629,132506923581645),(668,4464404832802530803734),(739,819735405792378934),(760,16644915320),(855,16107962574),(928,3383607),(943,9150593984536427307062),(950,87971601784979),(955,436899747295928380),(1114,864795044317855900),(1123,129207784562858),(1133,8486511180284925698087),(1138,391843407305424927),(1159,123159128309824),(1163,15034073212),(1194,14094123101),(1212,15772278919),(1231,15704768542),(1243,9150620988537844391975),(1245,166037731794982),(1264,12987624833859279659095),(1281,4464548965584940228639),(1285,15704965174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x7a411b820b0035 0x81415281888037 0x92c12488b50736 0x89412f825309d6) (w 0x9c487801f01ca 0x400a802301b2 0x36400d80410216 0x5400580010006)) (q (w 0x1d044db82028037 0x1ddc26d875f0696 0x1aca00fc05b04f2 0x1f400f86190a72) (w 0xe041028109049a 0x92c124803f0072 0x406c825f05be 0x1400b890f002a))) (q (q (w 0xec0e88003004e 0x54022801b8036 0x4f400a801b0042 0x40f5800b002a) (w 0x374065800c802b 0x37a006c0150002 0x1a00dc521096a 0x1e00a800b022e)) (q (w 0x239200dc01b13c1 0xc00d85b111b6 0x14013801700b6 0x6e00a80070062) (w 0x187c11180250065 0x171430a86190c4e 0x16c1f8801b0b46 0xc40028027002e)))) (q (q (q (w 0x245a002c015000e 0x54002801108ee 0x4bc095825c800b 0x40c04b876d0002) (w 0x2c00a811101b2 0x2ac10e800d0023 0x2c00281110d5e 0x2ec0794005802a)) (q (w 0x74412f815112aa 0x282c01d8019011e 0x1b400183810346 0x400280e700b6) (w 0x171a006c0150062 0xb5c00e81fb12f2 0x4073805b01ca 0x5400280430062))) (q (q (w 0x282c50185f0802f 0x16c072800d002e 0x54018800101ce 0x231c11281ae801b) (w 0x148425089bb0002 0x16d44cf81d702a2 0x168c2df85830b7a 0x1b4001800d0476)) (q (w 0x4073805b01ca 0x5400380050062 0x16c0368003026a 0x54018800101ce) (w 0x44403180108003 0x5400580050002 0x4030800a8003 0xe0048001802a))))) (w 0x2002c00f0001 0x38400040078026 0x1400380030506 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h123 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576202 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨Z518,Z1646,(R u61 Z3182 61),Z4100⟩,⟨Z761,(R u40 (R u8 Z2020 8) 40),Z3686,Z761⟩,⟨Z1058,Z2329,(R Z3939 u126 126),Z1058⟩⟩,⟨⟨(R u65 Z127 65),Z1426,(R (R Z2908 u104 104) u119 119),Z4045⟩,⟨Z551,(R u98 Z1731 98),Z3339,Z4119⟩,⟨(R Z825 u72 72),(R u34 Z2125 34),Z3764,(R Z825 u72 72)⟩,⟨(R u82 Z1115 82),Z2474,Z3963,(R u82 Z1115 82)⟩⟩,⟨⟨Z340,Z1490,Z2965,Z4062⟩,⟨Z621,Z1795,Z3536,Z4148⟩,⟨(R u82 Z909 82),(R u123 Z2212 123),Z3829,(R u82 Z909 82)⟩,⟨Z1213,(R u98 (R u82 Z2586 82) 98),Z3981,Z1213⟩⟩,⟨⟨(R u65 Z434 65),Z1529,(R u127 (R u123 Z3062 123) 127),Z4079⟩,⟨Z671,(R u40 (R u34 Z1906 34) 40),Z3617,Z4165⟩,⟨Z970,Z2261,Z3919,Z970⟩,⟨Z1282,(R Z2670 u36 36),Z4010,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1388 u95 95),Z2755,Z4032⟩,⟨Z528,(R (R Z1656 u95 95) u128 128),Z3195,Z4105⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,Z3704,(R (R Z776 u95 95) u111 111)⟩,⟨Z1069,Z2345,Z3944,Z1069⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1437,(R u61 Z2917 61),(R Z4049 u126 126)⟩,⟨Z562,(R u98 Z1740 98),Z3437,(R Z4123 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3967,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z344,(R (R Z1497 u95 95) u125 125),Z2990,Z4066⟩,⟨(R u109 Z648 109),(R u98 Z1839 98),Z3543,Z4153⟩,⟨(R u82 (R Z916 u66 66) 82),Z2224,Z3854,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,(R (R Z2615 u55 55) u59 59),Z3986,Z1226⟩⟩,⟨⟨(R u65 Z446 65),Z1540,Z3091,Z4085⟩,⟨Z713,(R u98 Z1948 98),Z3632,Z713⟩,⟨(R u82 Z998 82),Z2267,Z3924,(R u82 Z998 82)⟩,⟨(R u18 Z1299 18),Z2690,(R Z4015 u126 126),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,Z2795,Z4036⟩,⟨Z539,(R u34 (R u1 Z1666 1) 34),Z3321,Z4110⟩,⟨Z809,(R u109 Z2096 109),Z3722,Z809⟩,⟨Z1075,(R u109 Z2359 109),Z3949,Z1075⟩⟩,⟨⟨(R u65 Z221 65),(R u61 Z1454 61),Z2932,Z4053⟩,⟨(R Z612 u68 68),Z1763,Z3464,Z4138⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3791,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1161,Z2537,Z3972,Z1161⟩⟩,⟨⟨(R Z348 u72 72),Z1504,(R u127 (R u123 Z3045 123) 127),Z4071⟩,⟨Z656,(R u109 Z1880 109),Z3575,(R Z4157 u126 126)⟩,⟨Z935,Z2235,Z3862,Z935⟩,⟨Z1235,Z2623,Z3992,Z1235⟩⟩,⟨⟨(R u65 Z452 65),Z1606,(R (R Z3096 u59 59) u64 64),Z4092⟩,⟨Z724,(R (R Z2006 u104 104) u111 111),Z3639,Z724⟩,⟨(R u82 Z1011 82),(R u109 Z2307 109),Z3928,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2700,Z4019,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1412,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4041⟩,⟨Z544,(R u98 (R u65 Z1692 65) 98),Z3328,Z4115⟩,⟨Z816,(R u109 Z2109 109),Z3758,Z816⟩,⟨(R u82 Z1107 82),Z2370,Z3958,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u61 Z1467 61),(R u123 Z2953 123),Z4058⟩,⟨(R Z617 u68 68),Z1779,Z3493,Z4143⟩,⟨(R u82 Z901 82),(R (R Z2193 u47 47) u59 59),Z3800,(R u82 Z901 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3977,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1515,(R u127 (R u123 Z3055 123) 127),Z4075⟩,⟨(R u109 Z660 109),(R u109 Z1893 109),Z3613,(R Z4161 u126 126)⟩,⟨Z960,Z2254,Z3868,Z960⟩,⟨Z1268,(R u123 Z2640 123),Z4000,Z1268⟩⟩,⟨⟨(R Z509 u66 66),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),Z4096⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u40 Z2013 40),Z3670,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1048,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3934,Z1048⟩,⟨(R u82 Z1332 82),Z2736,Z4023,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R Z2751 u125 125),Z4029⟩,⟨Z519,(R Z1653 u95 95),(R u61 Z3183 61),(R Z4101 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 (R u8 Z2021 8) 40),Z3688,(R (R Z773 u95 95) u111 111)⟩,⟨Z1063,Z2341,Z3940,Z1063⟩⟩,⟨⟨(R u65 Z128 65),Z1427,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4046⟩,⟨Z555,(R u98 Z1735 98),Z3341,Z4120⟩,⟨(R Z827 u72 72),(R u34 Z2135 34),Z3765,(R Z827 u72 72)⟩,⟨(R u82 Z1120 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3964,(R u82 Z1120 82)⟩⟩,⟨⟨Z341,(R Z1494 u95 95),Z2966,Z4063⟩,⟨Z632,Z1796,Z3539,Z4150⟩,⟨(R u82 Z910 82),(R u123 Z2216 123),Z3830,(R u82 Z910 82)⟩,⟨Z1215,(R u98 (R u82 Z2587 82) 98),Z3982,Z1215⟩⟩,⟨⟨(R u65 Z440 65),Z1532,(R u127 (R u123 Z3063 123) 127),Z4080⟩,⟨(R (R Z695 u6 6) u16 16),(R u40 (R u34 Z1916 34) 40),Z3618,(R Z4166 u126 126)⟩,⟨(R u18 Z972 18),Z2262,Z3921,(R u18 Z972 18)⟩,⟨Z1285,(R Z2673 u36 36),Z4011,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,Z2768,(R Z4033 u126 126)⟩,⟨Z529,(R (R Z1657 u95 95) u128 128),Z3317,Z4107⟩,⟨Z804,Z2067,Z3716,Z804⟩,⟨Z1070,(R Z2354 u45 45),Z3945,Z1070⟩⟩,⟨⟨Z194,Z1438,(R u61 Z2918 61),Z4050⟩,⟨Z564,(R u98 Z1742 98),Z3452,Z4135⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3784,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2488,Z3968,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z345,(R (R Z1499 u95 95) u125 125),Z2994,Z4067⟩,⟨(R u109 Z651 109),(R (R Z1850 u68 68) u104 104),Z3559,Z4154⟩,⟨Z917,Z2229,Z3858,Z917⟩,⟨(R Z1229 u72 72),(R (R Z2616 u55 55) u59 59),Z3987,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z447 65),Z1547,(R (R Z3092 u59 59) u64 64),Z4086⟩,⟨Z716,Z1958,Z3633,Z716⟩,⟨(R u82 Z1000 82),Z2269,Z3925,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2691,(R Z4016 u126 126),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,(R Z2804 u126 126),Z4037⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),Z3324,Z4111⟩,⟨Z810,(R u109 Z2097 109),Z3724,Z810⟩,⟨Z1076,(R u109 Z2362 109),Z3950,Z1076⟩⟩,⟨⟨(R u65 Z226 65),(R u61 Z1457 61),(R u123 Z2941 123),Z4054⟩,⟨(R Z613 u68 68),(R Z1769 u36 36),Z3465,Z4139⟩,⟨(R u82 (R u65 Z866 65) 82),Z2170,Z3792,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1167,Z2538,Z3974,Z1167⟩⟩,⟨⟨(R Z349 u72 72),Z1510,(R u127 (R u123 Z3049 123) 127),Z4072⟩,⟨(R u109 Z657 109),Z1881,Z3577,Z4158⟩,⟨Z948,Z2242,Z3863,Z948⟩,⟨Z1260,(R u123 Z2634 123),Z3994,Z1260⟩⟩,⟨⟨Z455,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z3123 u128 128),Z4093⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3641,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R Z1021 u68 68),(R u109 Z2309 109),Z3929,(R Z1021 u68 68)⟩,⟨(R u82 Z1325 82),(R u61 Z2705 61),Z4020,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1413,Z2898,Z4042⟩,⟨Z545,(R u98 (R u65 Z1694 65) 98),Z3333,Z4116⟩,⟨Z819,Z2114,Z3760,Z819⟩,⟨(R u82 Z1108 82),(R Z2381 u126 126),Z3959,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R u123 Z2954 123),Z4059⟩,⟨Z618,Z1781,Z3495,Z4144⟩,⟨(R u82 Z903 82),(R (R Z2195 u47 47) u59 59),Z3823,(R u82 Z903 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z3978,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1516,(R u127 (R u123 Z3056 123) 127),Z4076⟩,⟨(R u109 Z663 109),Z1894,Z3614,Z4162⟩,⟨Z962,Z2255,Z3875,Z962⟩,⟨Z1273,(R Z2643 u119 119),Z4006,Z1273⟩⟩,⟨⟨(R Z510 u66 66),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u63 (R u61 Z3135 61) 63),Z4097⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 Z2014 40),Z3680,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1051,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3935,Z1051⟩,⟨Z1341,Z2745,Z4025,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,(R (R Z2752 u119 119) u125 125),Z4030⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),(R u61 Z3184 61),(R Z4102 u126 126)⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 Z2025 40),Z3697,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,Z2343,Z3942,Z1064⟩⟩,⟨⟨(R u65 Z129 65),Z1432,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4047⟩,⟨Z556,(R u98 Z1736 98),Z3352,Z4121⟩,⟨(R Z829 u72 72),(R u98 Z2145 98),Z3771,(R Z829 u72 72)⟩,⟨Z1129,(R (R Z2484 u111 111) u128 128),Z3965,Z1129⟩⟩,⟨⟨Z342,(R (R Z1495 u95 95) u125 125),Z2977,(R Z4064 u126 126)⟩,⟨Z645,(R u98 Z1827 98),Z3540,(R Z4151 u126 126)⟩,⟨(R u82 Z912 82),(R Z2218 u111 111),Z3847,(R u82 Z912 82)⟩,⟨Z1217,Z2594,Z3983,Z1217⟩⟩,⟨⟨(R u65 Z441 65),Z1534,(R u123 Z3068 123),Z4081⟩,⟨Z700,(R u98 Z1936 98),Z3619,(R Z4167 u126 126)⟩,⟨(R u18 Z985 18),Z2265,Z3922,(R u18 Z985 18)⟩,⟨Z1288,Z2678,Z4012,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1395,Z2782,Z4034⟩,⟨Z530,Z1659,Z3318,Z4108⟩,⟨Z806,(R Z2089 u45 45),Z3719,Z806⟩,⟨Z1072,(R u109 Z2356 109),Z3946,Z1072⟩⟩,⟨⟨(R u1 Z211 1),Z1444,(R u61 Z2919 61),Z4051⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),Z3460,Z4136⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3787,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2513,Z3969,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z346,Z1500,(R Z3016 u126 126),Z4068⟩,⟨(R u109 Z653 109),Z1852,Z3560,Z4155⟩,⟨Z922,Z2230,Z3860,Z922⟩,⟨(R Z1231 u72 72),(R (R Z2619 u55 55) u59 59),Z3988,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1551 u126 126),(R (R Z3093 u59 59) u64 64),Z4090⟩,⟨Z718,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3635,Z718⟩,⟨(R u82 Z1007 82),Z2270,Z3926,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2692,Z4017,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1404,(R Z2805 u126 126),Z4038⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),Z3325,Z4112⟩,⟨Z813,(R u109 Z2102 109),Z3745,Z813⟩,⟨(R u18 Z1081 18),(R u109 Z2364 109),Z3954,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u61 Z1465 61),(R u123 Z2942 123),Z4056⟩,⟨(R Z615 u68 68),Z1777,Z3467,(R Z4140 u126 126)⟩,⟨(R u18 Z890 18),Z2174,Z3794,(R u18 Z890 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2539,Z3975,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z352,Z1513,(R u127 (R u123 Z3050 123) 127),Z4073⟩,⟨Z658,(R u109 Z1886 109),Z3578,Z4159⟩,⟨Z949,Z2250,Z3864,Z949⟩,⟨Z1262,(R u123 Z2635 123),Z3995,Z1262⟩⟩,⟨⟨Z471,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),Z4094⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3642,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1023,(R u109 Z2311 109),Z3931,Z1023⟩,⟨(R u82 Z1328 82),Z2732,Z4021,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1421,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4043⟩,⟨Z547,(R u98 (R u65 Z1695 65) 98),Z3335,Z4117⟩,⟨Z822,(R u34 Z2119 34),Z3762,Z822⟩,⟨(R u82 Z1109 82),Z2435,(R Z3960 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1479,Z2958,Z4060⟩,⟨Z619,Z1789,Z3496,Z4146⟩,⟨(R u82 Z906 82),(R (R Z2196 u47 47) u59 59),Z3826,(R u82 Z906 82)⟩,⟨Z1210,(R u98 (R u82 Z2577 82) 98),Z3979,Z1210⟩⟩,⟨⟨(R u1 Z421 1),Z1527,(R u127 (R u123 Z3057 123) 127),Z4077⟩,⟨(R u109 Z664 109),(R u109 Z1898 109),Z3615,Z4163⟩,⟨Z966,Z2256,Z3881,Z966⟩,⟨Z1274,Z2647,Z4007,Z1274⟩⟩,⟨⟨Z512,Z1643,(R u63 (R u61 Z3137 61) 63),Z4098⟩,⟨Z752,(R u40 (R u8 Z2015 8) 40),Z3683,Z752⟩,⟨Z1053,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3937,Z1053⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z4026,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z1371 123),Z2753,Z4031⟩,⟨Z525,(R (R Z1655 u95 95) u128 128),(R u61 Z3187 61),Z4103⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u8 Z2031 8) 40),Z3703,(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,Z2344,Z3943,Z1065⟩⟩,⟨⟨(R u65 Z130 65),Z1433,Z2912,Z4048⟩,⟨Z557,(R u98 Z1739 98),Z3434,Z4122⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3966,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z343,(R (R Z1496 u95 95) u125 125),Z2978,Z4065⟩,⟨Z647,(R u98 Z1828 98),Z3542,(R Z4152 u126 126)⟩,⟨(R u82 Z914 82),Z2223,Z3848,(R u82 Z914 82)⟩,⟨Z1223,Z2604,Z3984,Z1223⟩⟩,⟨⟨(R u65 Z443 65),Z1538,Z3071,Z4082⟩,⟨Z701,(R u98 Z1937 98),Z3620,Z701⟩,⟨(R u82 Z997 82),Z2266,Z3923,(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),Z2680,Z4014,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1399,Z2783,Z4035⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),Z3319,Z4109⟩,⟨Z807,(R u109 Z2091 109),Z3721,Z807⟩,⟨Z1074,(R u109 Z2357 109),Z3948,Z1074⟩⟩,⟨⟨(R u1 Z212 1),Z1447,(R u61 Z2931 61),Z4052⟩,⟨(R Z588 u16 16),Z1746,Z3463,Z4137⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3789,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1158,Z2525,Z3970,Z1158⟩⟩,⟨⟨(R Z347 u72 72),Z1503,(R Z3017 u126 126),Z4070⟩,⟨(R u109 Z654 109),(R Z1877 u45 45),Z3572,Z4156⟩,⟨Z926,Z2233,Z3861,Z926⟩,⟨(R Z1234 u72 72),(R (R Z2620 u55 55) u59 59),Z3991,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1552 u126 126),(R (R Z3094 u59 59) u64 64),Z4091⟩,⟨Z721,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3637,Z721⟩,⟨(R u82 Z1009 82),Z2273,Z3927,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),Z2697,Z4018,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,Z1407,Z2859,Z4039⟩,⟨Z543,(R u98 (R u65 Z1689 65) 98),Z3327,(R Z4113 u126 126)⟩,⟨Z815,(R u109 Z2103 109),Z3756,Z815⟩,⟨(R u82 Z1103 82),Z2368,Z3956,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u61 Z1466 61),(R u123 Z2952 123),Z4057⟩,⟨(R Z616 u68 68),Z1778,Z3488,Z4142⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u59 59),Z3799,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3976,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1514,(R u127 (R u123 Z3051 123) 127),Z4074⟩,⟨(R u109 Z659 109),(R u109 Z1892 109),Z3579,Z4160⟩,⟨Z950,Z2253,Z3866,Z950⟩,⟨Z1267,Z2636,Z3996,Z1267⟩⟩,⟨⟨Z472,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3126 61) 63),Z4095⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2010 u111 111) u119 119),Z3665,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1026,(R u109 Z2320 109),Z3933,Z1026⟩,⟨(R u82 Z1331 82),Z2733,Z4022,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1425,(R (R Z2907 u119 119) u128 128),Z4044⟩,⟨Z550,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3337,Z4118⟩,⟨(R Z824 u72 72),(R u34 Z2122 34),Z3763,(R Z824 u72 72)⟩,⟨(R u82 Z1113 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3962,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R Z2963 u125 125),Z4061⟩,⟨Z620,Z1790,Z3521,Z4147⟩,⟨(R u82 Z907 82),(R u123 Z2210 123),Z3828,(R u82 Z907 82)⟩,⟨Z1212,(R u98 (R u82 Z2583 82) 98),(R Z3980 u126 126),Z1212⟩⟩,⟨⟨(R u1 Z426 1),Z1528,(R u127 (R u123 Z3061 123) 127),(R Z4078 u126 126)⟩,⟨Z665,Z1901,Z3616,(R Z4164 u126 126)⟩,⟨Z967,Z2258,Z3918,Z967⟩,⟨Z1280,Z2652,Z4008,Z1280⟩⟩,⟨⟨Z516,Z1644,(R u63 (R u61 Z3139 61) 63),Z4099⟩,⟨Z755,(R u40 Z2019 40),Z3684,Z755⟩,⟨Z1057,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3938,Z1057⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z4027,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
