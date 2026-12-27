import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899417126) (lf 16443482325) (lf 3326247)) (node (lf 792721504878035080) (lf 12416622741) (lf 999920078253801626) (lf 3211625)) (node (lf 1946378259) (lf 12685058205) (lf 1925227) (lf 136353804124246)) (node (lf 96218610196615) (lf 129207314768011) (lf 134706416484532) (lf 96218610196615))) (node (node (lf 13355835527) (lf 62126769446957) (lf 118211661586583) (lf 3506487)) (node (lf 14161207443) (lf 101167352135830) (lf 14967070935) (lf 3375481)) (node (lf 51131384569883) (lf 141300197630113) (lf 130307900154029) (lf 2031736)) (node (lf 3825541159) (lf 14027432077) (lf 1153058410180968632) (lf 3825541159))) (node (node (lf 5033517067) (lf 12953460905) (lf 8120901717) (lf 3211591)) (node (lf 5838659603) (lf 106115288719529) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 1288047087359016974) (lf 12027736550504451858438) (lf 1153054011597586640) (lf 1288047087359016974)) (node (lf 8560118009301034123400) (lf 7583965257) (lf 3195139) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 16308920467) (lf 6241869907) (lf 3539287)) (node (lf 84628054144109948558278664) (lf 12685041835) (lf 13282160193960348811304) (lf 128655075131446)) (node (lf 12953329817) (lf 15638012103) (lf 134706483716307) (lf 12953329817)) (node (lf 4094042157) (lf 133605361344659) (lf 3326235) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 1540279456911474758) (lf 3408175)) (node (lf 936845490254889096) (lf 16443154581) (lf 6241869909) (lf 3342701)) (node (lf 6107127819) (lf 864795044384964764) (lf 130307900334251) (lf 136354072559706)) (node (lf 127004935774343) (lf 1679437) (lf 66527500640313) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 999917878962176150) (lf 3375425)) (node (lf 7748434236364146507923) (lf 35737953558581) (lf 193520221224992) (lf 3539321)) (node (lf 121506840682651) (lf 1153027620096835744) (lf 130307833036972) (lf 121506840682651)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 942187) (lf 7046832169))) (node (node (lf 13624254603) (lf 8855301943827497320616) (lf 8120901657) (lf 3342667)) (node (lf 84023517546404981246148614) (lf 136901614297257) (lf 128108608643239) (lf 1245208)) (node (lf 157231907782670) (lf 117661167575174) (lf 1153054011328954544) (lf 157231907782670)) (node (lf 129204361732267) (lf 1728595) (lf 3326211) (lf 129204361732267))) (node (node (lf 3154239495) (lf 4094074931) (lf 6107586587) (lf 3440993)) (node (lf 101715631349911) (lf 12617924778) (lf 132506789404873) (lf 117660629778496)) (node (lf 1482921) (lf 14027399305) (lf 134156727894226) (lf 1482921)) (node (lf 12684992683) (lf 1744981) (lf 3440927) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 1540278906820018198) (lf 3522863)) (node (lf 5570224147) (lf 1396146674501730326) (lf 6241755165) (lf 3482023)) (node (lf 10537361547) (lf 1441187618913386528) (lf 129758144512170) (lf 136354877866086)) (node (lf 127005875298439) (lf 7315529805) (lf 1693419987324829752) (lf 127005875298439))) (node (node (lf 13490135177) (lf 11879702697) (lf 1777753) (lf 3522881)) (node (lf 117108525703317) (lf 66524816023607) (lf 194621209395299) (lf 3309947)) (node (lf 121508719730829) (lf 1679561) (lf 1657386792527921232) (lf 121508719730829)) (node (lf 11342766217) (lf 183623811121166) (lf 2105567) (lf 11342766217))) (node (node (lf 11476885643) (lf 12282405043) (lf 119311441666201) (lf 3490127)) (node (lf 118207768879239) (lf 136901614280857) (lf 127558852821158) (lf 133051376877596)) (node (lf 270365) (lf 5973286983) (lf 7852679251) (lf 270365)) (node (lf 15772016811) (lf 63227757748243) (lf 3514795) (lf 15772016811))) (node (node (lf 11745222791) (lf 3825639445) (lf 121510733439179) (lf 3539297)) (node (lf 119309428072601) (lf 11946770586) (lf 136905372803273) (lf 131954281152576)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 2007157) (lf 30239724216359)) (node (lf 11879686285) (lf 7852466261) (lf 3178789) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 1450033) (lf 122610110881943) (lf 3309875)) (node (lf 10403094675) (lf 101717107859607) (lf 121510666338508) (lf 3277173)) (node (lf 14698111115) (lf 141300197728417) (lf 1941613) (lf 133057014022256)) (node (lf 1035927981128999046) (lf 15906480331) (lf 136905641238713) (lf 1035927981128999046))) (node (node (lf 1812062219) (lf 16174686383) (lf 8120901719) (lf 3227973)) (node (lf 3691192343) (lf 66524816023577) (lf 16242262243) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 1630279) (lf 132507057856721) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 7583965261) (lf 17248952513) (lf 15637815465))) (node (node (lf 10537246859) (lf 133602810945683) (lf 1117012018962530504) (lf 3359063)) (node (lf 819738705199775878) (lf 136901614182553) (lf 1908841) (lf 105565330604086)) (node (lf 4362346521) (lf 5436416009) (lf 7718330419) (lf 4362346521)) (node (lf 1417261) (lf 133605361361107) (lf 3424537) (lf 1417261))) (node (node (lf 14027071629) (lf 12685058227) (lf 122610245001371) (lf 3424615)) (node (lf 7969822186296669536392) (lf 1423171020843745308) (lf 1117024664621465800) (lf 126458199326806)) (node (lf 56628003266567) (lf 6107521035) (lf 136905641320661) (lf 56628003266567)) (node (lf 15906218125) (lf 16443416787) (lf 3309861) (lf 15906218125))))) (node (node (node (node (lf 141838208024582) (lf 1360113478899417102) (lf 14832803989) (lf 3162411)) (node (lf 936836692953890952) (lf 16443187381) (lf 990912328639266970) (lf 3309929)) (node (lf 1946378251) (lf 12684992669) (lf 7315742763) (lf 1753174)) (node (lf 127005338443943) (lf 119860459298954) (lf 136355885252788) (lf 127005338443943))) (node (node (lf 11208417415) (lf 62126769446953) (lf 122609976533143) (lf 3522871)) (node (lf 12013756563) (lf 101167352037526) (lf 14967062742) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 869298094524989600) (lf 132507057627309) (lf 85837127663781805736280084)) (node (lf 2751782921) (lf 15906611405) (lf 1153058410180837560) (lf 2751782921))) (node (node (lf 9597722763) (lf 132504104607913) (lf 5973385241) (lf 3342663)) (node (lf 3691175943) (lf 106115288719513) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 157232310468630) (lf 127008023060679) (lf 1153054011597586608) (lf 157232310468630)) (node (lf 1400875) (lf 16174948557) (lf 3227907) (lf 1400875))) (node (node (lf 1171471) (lf 1089971177462849682) (lf 6241869899) (lf 3244381)) (node (lf 84628054252200188107210772) (lf 12685041819) (lf 13282196222757367775272) (lf 131953610063926)) (node (lf 105563922071704) (lf 13490512009) (lf 134706483716275) (lf 105563922071704)) (node (lf 7315267629) (lf 981902380739747986) (lf 3391773) (lf 7315267629)))) (node (node (node (lf 9799024774) (lf 97318524477583) (lf 12617969311018801217558) (lf 3440943)) (node (lf 936845490254872712) (lf 1499191) (lf 6241869901) (lf 3285391)) (node (lf 10404368996933625331722) (lf 1581121) (lf 130307900137643) (lf 1785946)) (node (lf 100617059360903) (lf 5436448843) (lf 1693419988130267224) (lf 100617059360903))) (node (node (lf 10268778631) (lf 11879702701) (lf 972895731106496662) (lf 3440961)) (node (lf 29139004497941) (lf 66524279136309) (lf 193520221159456) (lf 3162491)) (node (lf 103914386186381) (lf 1153027619828400288) (lf 131957301805228) (lf 103914386186381)) (node (lf 7046897705) (lf 5436399631) (lf 942171) (lf 7046897705))) (node (node (lf 10403045515) (lf 1466419) (lf 136903762043093) (lf 3359055)) (node (lf 100615582834835) (lf 136901614297241) (lf 128108608413863) (lf 100066027552796)) (node (lf 1318945) (lf 126457260597382) (lf 9445818463007429755056) (lf 1318945)) (node (lf 11611234443) (lf 50033618231379) (lf 3350935) (lf 11611234443))) (node (node (lf 122887) (lf 3557187605) (lf 6107521051) (lf 3473761)) (node (lf 119307817394327) (lf 12617924762) (lf 132506789404841) (lf 119859653066816)) (node (lf 1482925) (lf 15638143177) (lf 134156727894194) (lf 1482925)) (node (lf 11611234445) (lf 5973385299) (lf 3473695) (lf 11611234445)))) (node (node (node (lf 2617434119) (lf 96768768688270) (lf 122610110882003) (lf 3178801)) (node (lf 3422773267) (lf 1396146124410372118) (lf 12839352759550854397980) (lf 3506545)) (node (lf 120407060603019) (lf 1441187618644951072) (lf 129758144315562) (lf 1884262)) (node (lf 819750800968704134) (lf 5436448781) (lf 141303956283625) (lf 819750800968704134))) (node (node (lf 13490266249) (lf 132503030849705) (lf 5973401685) (lf 3547567)) (node (lf 954862087250813074) (lf 66524279136297) (lf 133606435250403) (lf 3416479)) (node (lf 6936696433977169445004) (lf 1745097) (lf 1657386792527921200) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 183623408467982) (lf 2097374) (lf 15637749927))) (node (node (lf 13624369291) (lf 133602945179827) (lf 136903762043033) (lf 3539279)) (node (lf 118209782161559) (lf 106115288604825) (lf 1044962122311188646) (lf 1277980)) (node (lf 4362346521) (lf 7047028807) (lf 7852679219) (lf 4362346521)) (node (lf 129204361715851) (lf 12470512453668838203410) (lf 3547567) (lf 129204361715851))) (node (node (lf 95667109314694) (lf 7852204085) (lf 121510733439131) (lf 3162467)) (node (lf 6789122479188201341064) (lf 1548349) (lf 136905372803241) (lf 133053792796736)) (node (lf 56628003282983) (lf 1663051) (lf 66528306159701) (lf 56628003282983)) (node (lf 15906250925) (lf 6241820693) (lf 3195173) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 35737416622125) (lf 119311441649815) (lf 3359031)) (node (lf 12013707411) (lf 100617327796375) (lf 121510666338460) (lf 3309941)) (node (lf 981870491076804746) (lf 106115288670369) (lf 1639370194860736556) (lf 136355548954736)) (node (lf 1035927981531652230) (lf 13758980237) (lf 141303956185273) (lf 1035927981531652230))) (node (node (lf 5033287691) (lf 12953460909) (lf 5973401625) (lf 3260741)) (node (lf 5838675991) (lf 106115288719541) (lf 1892455) (lf 105563317338136)) (node (lf 8117414155484147122316) (lf 5839069255) (lf 132507057856689) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 663625) (lf 141303889133760) (lf 12416524425))) (node (node (lf 11610988683) (lf 12282388627) (lf 977398781112287384) (lf 3424599)) (node (lf 963853893275631750) (lf 7084382990303170461848) (lf 66528037642343) (lf 117659958689846)) (node (lf 10805813401) (lf 7047159881) (lf 7718199347) (lf 10805813401)) (node (lf 3288703019) (lf 133605361377491) (lf 3490073) (lf 3288703019))) (node (node (lf 11879587977) (lf 12148170901) (lf 120410684874907) (lf 3457383)) (node (lf 7969822190145161576584) (lf 12953559221) (lf 1080992019110232232) (lf 128657222615126)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 136905641320629) (lf 10847144907794660253702)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3326245) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 16443416725) (lf 3309867)) (node (lf 936845489046913160) (lf 12685058197) (lf 999919527894007962) (lf 3342697)) (node (lf 6107144219) (lf 106115557138589) (lf 59930564976683) (lf 126458467762266)) (node (lf 100616656707719) (lf 128656552321162) (lf 2039929) (lf 100616656707719))) (node (node (lf 13355901063) (lf 11216124826914795126824) (lf 999917878962176198) (lf 3277117)) (node (lf 14161240211) (lf 100617260679318) (lf 6241853521) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 1153027620096901296) (lf 131957302051020) (lf 85837127663781805736280076)) (node (lf 7046766631) (lf 14832738445) (lf 1121530463204868280) (lf 7046766631))) (node (node (lf 10403029131) (lf 16174686377) (lf 8120901705) (lf 3162443)) (node (lf 5838659591) (lf 136902151184567) (lf 1612345298024710182) (lf 131951596797976)) (node (lf 157232310468622) (lf 118210990497927) (lf 1085497268139327664) (lf 157232310468622)) (node (lf 1342130966025822218) (lf 16174948553) (lf 3285391) (lf 1342130966025822218))) (node (node (lf 3154239499) (lf 1482805) (lf 51133398212635) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 12684976283) (lf 13282196226605859799080) (lf 136351656640566)) (node (lf 160532187676712) (lf 14564335817) (lf 134706483585203) (lf 160532187676712)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3359007) (lf 7315365933)))) (node (node (node (lf 1105927) (lf 96218744414351) (lf 1540279456911474710) (lf 3457327)) (node (lf 3422724115) (lf 1396146674501828646) (lf 6241869853) (lf 3375473)) (node (lf 10537361555) (lf 35738222010417) (lf 129207851638955) (lf 131956831289446)) (node (lf 127005875364007) (lf 6241755211) (lf 1693419988130267192) (lf 127005875364007))) (node (node (lf 11342520455) (lf 132503030849709) (lf 999917878962077846) (lf 3473729)) (node (lf 86321931657363) (lf 35737953558569) (lf 193519952724000) (lf 3187075)) (node (lf 121508719763613) (lf 696393) (lf 1974385) (lf 121508719763613)) (node (lf 11879653543) (lf 183623811153990) (lf 876635) (lf 11879653543))) (node (node (lf 11476787339) (lf 63225610018867) (lf 119311441764505) (lf 3440975)) (node (lf 118207768879251) (lf 106115288703129) (lf 127008828350631) (lf 105563585773596)) (node (lf 2214830105) (lf 1646665) (lf 1990771) (lf 2214830105)) (node (lf 15772000427) (lf 63227757764691) (lf 3449251) (lf 15772000427))) (node (node (lf 385039) (lf 7852171315) (lf 122610379350219) (lf 3490145)) (node (lf 119309428007061) (lf 12617859226) (lf 136904835915977) (lf 126456722931776)) (node (lf 12081004712) (lf 14564270217) (lf 134156727763122) (lf 12081004712)) (node (lf 15906218155) (lf 6241820755) (lf 3490079) (lf 15906218155)))) (node (node (node (lf 9597689991) (lf 96768768655502) (lf 119311441748119) (lf 3211569)) (node (lf 5570256915) (lf 101717107957927) (lf 121510733455517) (lf 3539313)) (node (lf 14698127515) (lf 141300197728441) (lf 1062978719843958954) (lf 131957099724906)) (node (lf 1035927981531660455) (lf 14027432139) (lf 141303956283577) (lf 1035927981531660455))) (node (node (lf 900812294652502150) (lf 12953460911) (lf 48934106603545) (lf 3178821)) (node (lf 954862087519248530) (lf 66524279136281) (lf 15705358563) (lf 3383707)) (node (lf 8117288054694580748428) (lf 1745101) (lf 1657386792527724592) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 1712209) (lf 17249018097) (lf 12416589993))) (node (node (lf 13624500363) (lf 12148170899) (lf 136903762026649) (lf 3277139)) (node (lf 118209782145171) (lf 136902151184553) (lf 127558852591782) (lf 105564793733166)) (node (lf 270361) (lf 4899528713) (lf 64329148424243) (lf 270361)) (node (lf 15771984011) (lf 120410953392339) (lf 3383707) (lf 15771984011))) (node (node (lf 14027071631) (lf 7852236853) (lf 122610245066955) (lf 3309923)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 132506789159081) (lf 136352327729216)) (node (lf 30239724199943) (lf 6107537483) (lf 66528306159669) (lf 30239724199943)) (node (lf 12684992653) (lf 14564368595) (lf 3227941) (lf 12684992653)))) (node (node (node (lf 10134610055) (lf 35737416622121) (lf 122609976631495) (lf 3424567)) (node (lf 10403111059) (lf 828762948696850582) (lf 121510666272924) (lf 3342709)) (node (lf 1286173) (lf 141300197695665) (lf 132507057873101) (lf 1966192)) (node (lf 1384489) (lf 14832771277) (lf 136904835801273) (lf 1384489))) (node (node (lf 2885902347) (lf 132504104607917) (lf 66526426882121) (lf 3293509)) (node (lf 47832447000599) (lf 101717107974297) (lf 57731273252903) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 6912925767) (lf 141303419347121) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 7583965257) (lf 3162371) (lf 15637881001))) (node (node (lf 11611119757) (lf 16308953267) (lf 1117012018828214424) (lf 3473751)) (node (lf 963870385950048390) (lf 9150418326558640242840) (lf 66527500755017) (lf 119858981978166)) (node (lf 106113677893785) (lf 14027399367) (lf 63228563054643) (lf 106113677893785)) (node (lf 4094009387) (lf 120410953375891) (lf 3522841) (lf 4094009387))) (node (node (lf 14027071625) (lf 16443154611) (lf 999920078253867210) (lf 3506535)) (node (lf 7969822190145161560200) (lf 12953559213) (lf 1117020816129196200) (lf 131955757547606)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 134706483601589) (lf 10847144912192706764806)) (node (lf 1433647) (lf 16443449557) (lf 3162407) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 1761367) (lf 3359023)) (node (lf 936845490254889100) (lf 16443220149) (lf 1810525) (lf 3244397)) (node (lf 6107127827) (lf 106115557073053) (lf 130307900334283) (lf 131956025983066)) (node (lf 127005875314855) (lf 128657491845258) (lf 66528306077753) (lf 127005875314855))) (node (node (lf 13356032135) (lf 11216124835161333661736) (lf 8191327264458147414166) (lf 3350935)) (node (lf 14161436819) (lf 1515577) (lf 193520221225040) (lf 3506553)) (node (lf 103914654638235) (lf 1153027620096901280) (lf 131957302050988) (lf 103914654638235)) (node (lf 3825606697) (lf 15906480269) (lf 1153058409375531192) (lf 3825606697))) (node (node (lf 11476770955) (lf 16174817457) (lf 5973286937) (lf 3244363)) (node (lf 5838921751) (lf 101717107875993) (lf 128108608643271) (lf 136349643374616)) (node (lf 157232310435854) (lf 127008023044231) (lf 1153054011597390000) (lf 157232310435854)) (node (lf 11745468587) (lf 131955422757064) (lf 3293443) (lf 11745468587))) (node (node (lf 122891) (lf 3825639475) (lf 6241869851) (lf 3375457)) (node (lf 88520954929289) (lf 12013887643) (lf 136905372803303) (lf 1490998)) (node (lf 1417385) (lf 15638077641) (lf 133605898215603) (lf 1417385)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3408159) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 1540279456911376406) (lf 3506479)) (node (lf 1812127763) (lf 1396146674501828630) (lf 6241820701) (lf 3457393)) (node (lf 120407060603027) (lf 1441187618913452064) (lf 129758144512202) (lf 133056342933606)) (node (lf 127005338427527) (lf 6241787981) (lf 1693419988130136120) (lf 127005338427527))) (node (node (lf 11342651529) (lf 106114751783081) (lf 999917328870719638) (lf 3506497)) (node (lf 99516339658901) (lf 35737953558553) (lf 1859683) (lf 3219847)) (node (lf 121508719730837) (lf 178126521466952) (lf 62129454063665) (lf 121508719730837)) (node (lf 12416524455) (lf 183623811153934) (lf 207815348928602) (lf 12416524455))) (node (node (lf 13624270987) (lf 1378164161628233746) (lf 136903762043081) (lf 3457359)) (node (lf 100615582834823) (lf 136902151184565) (lf 127558852821190) (lf 131951865233436)) (node (lf 4362346525) (lf 5436416071) (lf 7852679267) (lf 4362346525)) (node (lf 11745452171) (lf 63228026216531) (lf 3482023) (lf 11745452171))) (node (node (lf 11745222795) (lf 4094107701) (lf 122610379350171) (lf 3514795)) (node (lf 101715631349897) (lf 103366039781530) (lf 136904835915945) (lf 128655746220096)) (node (lf 1368103) (lf 15638012041) (lf 133605831098546) (lf 1368103)) (node (lf 12685025453) (lf 7852433491) (lf 3522847) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 96218677297294) (lf 122610110881991) (lf 3277107)) (node (lf 5570453523) (lf 101717107957911) (lf 121510733389981) (lf 3391859)) (node (lf 14698111123) (lf 141300197728433) (lf 129207784521898) (lf 1917034)) (node (lf 1035923583082487942) (lf 14832738507) (lf 136905641238745) (lf 1035923583082487942))) (node (node (lf 1138699) (lf 132504104607919) (lf 5973401673) (lf 3195205)) (node (lf 1237015) (lf 66524816023605) (lf 16242229475) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 14228750536) (lf 1657386792259289136) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 663629) (lf 17249018049) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 16308936883) (lf 136903761928345) (lf 3342675)) (node (lf 118209782145159) (lf 136902151184537) (lf 127008761233574) (lf 1425454)) (node (lf 532513) (lf 7047094345) (lf 7718330451) (lf 532513)) (node (lf 1053937981860438154) (lf 133605092925651) (lf 3211543) (lf 1053937981860438154))) (node (node (lf 11879424137) (lf 12416622771) (lf 122610245066907) (lf 3342691)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 136904835670185) (lf 1572928)) (node (lf 56628540203047) (lf 7181393995) (lf 1675403390463148084) (lf 56628540203047)) (node (lf 15906349229) (lf 14832804051) (lf 3260709) (lf 15906349229)))) (node (node (node (lf 11208351879) (lf 62126769446959) (lf 122609976631447) (lf 3473719)) (node (lf 12013723795) (lf 101167352135846) (lf 121510263619740) (lf 3252619)) (node (lf 51129237069845) (lf 141300197695649) (lf 132507057873069) (lf 1982578)) (node (lf 3288670247) (lf 15906513101) (lf 1153058410180968664) (lf 3288670247))) (node (node (lf 5033385995) (lf 16174686381) (lf 66526426882073) (lf 3342661)) (node (lf 3691175955) (lf 136901614297269) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 1812127759) (lf 5839052807) (lf 141303419314353) (lf 1812127759)) (node (lf 15637749897) (lf 925777) (lf 3187075) (lf 15637749897))) (node (node (lf 13758603405) (lf 133602945163411) (lf 1794139) (lf 3490135)) (node (lf 1253401) (lf 9150449853405299277976) (lf 66527500754985) (lf 126456051843126)) (node (lf 12953329821) (lf 14564270279) (lf 13651113095330339110962) (lf 12953329821)) (node (lf 7315234859) (lf 133605092909203) (lf 3244315) (lf 7315234859))) (node (node (lf 14027202697) (lf 12685090997) (lf 999920078253867162) (lf 3539303)) (node (lf 1269787) (lf 12953559197) (lf 1117024664621220008) (lf 133055269191766)) (node (lf 100617059377319) (lf 120410282221707) (lf 136905641074869) (lf 100617059377319)) (node (lf 26941189316623) (lf 14564368533) (lf 3211559) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda391c3bf0759 0x1ad42f2472586ca 0x50c394c6290e4f 0x1cb6352860a8e57) (w 0x1ad4314472f8cf2 0x1c6c22486c48e63 0x18c62e986308e67 0x1cd633c86a50bd1)) (q (w 0x17b418985d10c5d 0x1ce607f82ea8e6f 0x18ac39dc6a50d45 0x1cfe1b2845c8e7b) (w 0xcda3a0c4b3099d 0x1ad4303474388a2 0x1d1e39386a08e8b 0x1a8c3a4c6a50cd1))) (q (q (w 0x163c3a6c4ad0e97 0x1d4626d858a8e9f 0x51c3a9c7270ccd 0x1d5e35a86a08eab) (w 0x1a8e2e686a30b1d 0x19ea3acc6b50ccd 0x6bc150467b8b9e 0x1cc4303475b854a)) (q (w 0x1d5e3ab861a8e63 0x1c923aec1b309fd 0x97c150475f872a 0x174c2f747618196) (w 0x1a1a3b2c1450ec7 0x1d9e28d85f50d3e 0xbb23b4c1d1042d 0x80c07f876b8386)))) (q (q (q (w 0x17542f28607028a 0x1db612e82a08bcb 0x1dbe067818b0545 0xc4a3b8c7450d19) (w 0x1a442f54773843e 0x34421647758c1a 0x1de60c784d48eef 0xa323bdc2610015)) (q (w 0xa0c2c1477d8562 0xd741b2842c8eff 0x1e0e1ae834a8f03 0x1ce23c2c7750289) (w 0x17ac187814505e6 0x18342ea85cf0c52 0x2e40a345d58c0e 0x114c2d3460782aa))) (q (q (w 0xc4439481468e73 0x1e2617f86f68f0f 0x19b23c5c2cd02d9 0x1e3e317878d8cde) (w 0x1942327c6910c9d 0x1a4630786518cde 0x12aa3c8c5cd0c39 0x44c00547938ea6)) (q (w 0x444005410f821e 0x172c31f4795821a 0x1e2a3cbc5fb065e 0x11343a1478b85a6) (w 0x1e661ed84248e87 0x8143cdc5cf0c19 0x1ad430d479d8c5a 0x1e8639e858e8f3f))))) (q (q (q (q (w 0xa443d1c79f0c51 0x1e9e2e886208f4b 0x196a3d4c5ed0522 0x1eb62f487ab8d4a) (w 0x1ad432c47af881e 0x1ece3c885e88f63 0x1ed62f687a70525 0xca22e9c5d30c21)) (q (w 0x63415246118452 0x1b6c21c86e48f6f 0x1eee3d886668f73 0x5b22e8c5d10bd9) (w 0xbf43c545ed8366 0x1efe114816c8f7b 0x171430b47c18dae 0x1b5a2e2c5f7049e))) (q (q (w 0x1f063e087c3845e 0x17ea3e2c635065d 0x85a2e5c1650b96 0x79c17445fb8096) (w 0x17b23e3c2fd064a 0x17b62d185a70af6 0x1f26175805105d1 0xc423e5c7450ccd)) (q (w 0xf7421447cd8f1e 0x1f460e882108f9f 0x5923e9c1d10a25 0x12cc28847678ece) (w 0x1f5e3ce83108fab 0x199c325c6b50c95 0x15ba3edc3b10fb3 0x1ecc0a047dd8966)))) (q (q (q (w 0x1c4c273871c8283 0x1f8633c84c28fbf 0x1f823f1c64f0bd5 0x13ac26a45cd8b9a) (w 0x1cb430e47e18306 0x1cb611e83288c3b 0xa14201812f0169 0x173c2f581468fcb)) (q (w 0x1ebc0a3460d8c1a 0x1fa6352864c8fcf 0x85a3f5c18d09a9 0x136c26147ed831a) (w 0x1fc639b81468fdf 0x17ee0e785fb05d9 0x8123f9c27b0169 0x1e0c2a447f58c1a))) (q (q (w 0x150c1b384fc8f07 0x94417447f78a8e 0x96c15047f985f6 0xdac2a447fb8196) (w 0x173c34747fd86ca 0x7a40fb85128fff 0x200e1cf852a9003 0x2023b8c7710a65)) (q (w 0x1c12402c047009a 0xba2403c6dd02ee 0xbaa404c1c30496 0x84a405c27704fe) (w 0x1874146480d838e 0x1874103480f840e 0x204e35685bc9023 0x20560b280030be2)))))) (q (q (q (q (q (w 0x1a5a40bc4490b1d 0xffc05a46978d66 0x80c39883109033 0x16fc2de80029037) (w 0xa443ab85908b7b 0x1d5e1fb849e8b7f 0x1b1a40ec2f3061d 0x1daa40fc2af0562)) (q (w 0xce4213476b85e6 0x208e15a858e9043 0x131240bc2b5102d 0x14c28b482582ee) (w 0x13c28b482780a2 0x173c3164829809a 0x18c10145cf8d1e 0x1a3e3b882028c5b))) (q (q (w 0x1dc608b83dd0909 0xc3c3d1c7a3051d 0x2e40a0828e9057 0x45c23f4141856a) (w 0x7a40f78212905b 0x20c60bb828c905f 0x1912419c5710b1d 0x1ec434646458d5a)) (q (w 0x20de15a86f4906b 0x19e241cc3db0909 0x9c217483b8d4a 0xfec19b483d8046) (w 0x151c0dc84fc907f 0xfdc19b48418a82 0x169c14185809087 0x92c17848458b3e)))) (q (q (q (w 0x168c0de84fa908f 0x1e6c10148498b3e 0x21360d781969097 0x2146152884f8542) (w 0x214e195827f0651 0xcbc00188130c69 0x204e14385828c6b 0xca419381b505b9)) (q (w 0x215e257856a90ab 0xbc242cc25d0549 0xbf4176485b84ba 0x1e5e3cb816490bb) (w 0xd2242fc033066d 0x1f34254486186be 0x126c19a849c8f9b 0x127633786928937))) (q (q (w 0x1dda349c3db0851 0x10042b447778e86 0x21961ec847f10c7 0x168a433c43b0951) (w 0x592434c59f037a 0x171613685530b8a 0x50c435c7ad0819 0x21be3a984a890db)) (q (w 0xe5c23f48718286 0x2ec0a14873890a 0x21de12e856e90eb 0x18d243cc4cd096d) (w 0x13521bac37506f2 0x15a21bcc36706ba 0x14c1c246358966 0x51a43dc47f08fa))))) (q (q (q (q (w 0xc3a43ec28f0f66 0xe8c29447a18f42 0x16e4121854290ff 0x220e27385489103) (w 0x221620787bb0959 0x1522443c15d064d 0xc4c2c8821909b2 0x1541c248898572)) (q (w 0x9f414382e89117 0x1d4e3a984ac911b 0x1d342c8488f828a 0x1eba3a6c4db0892) (w 0x224643a80bb0876 0x224e19b83d50705 0x22c04380150069 0x127624e866c802b))) (q (q (w 0x12aa336c25d0ad5 0x225e3338895877e 0x15a42b7827d0b05 0x12b43ec83ac9133) (w 0xa3c3d3865e9137 0x22763d9828e8f4f 0x12a244fc51f02d9 0x103232dc65b0e92)) (q (w 0x17bc32c814308d2 0x19c433386330d6a 0x17be3a9814288d3 0x50a32cc3bf0a61) (w 0x1d2606386b58f5e 0x13423d7c1d510b5 0x12b2450c18709d6 0x90419548a38776)))) (q (q (q (w 0x22460aa8890914b 0xa8a453c34b0855 0x212454c185058e 0x18fc19748ab878e) (w 0x22b601580f28c7f 0x12a430dc7590c35 0x19bc32f4759851e 0x22be0ea877a8cbf)) (q (w 0x2a458c34b0849 0x58419548b38232 0x188e3198622916b 0x22de21280250851) (w 0xa4a45cc0c7051d 0x22dc45848bb8c46 0x22f621884a89163 0xa8445fc023032d))) (q (q (w 0x5a445f48c1853e 0x102245fc29f0542 0xefc19e8531106a 0x230e0638142906b) (w 0x1032462c1b50545 0xa7a463c6690f56 0x28415048c98582 0x13440d785a69197)) (q (w 0x61c26848cd89de 0x15ec129856a919f 0x18e631c832e91a3 0x234e26880270691) (w 0x1d7426b48d5899e 0x16d42cf475d899e 0x95c0b648d789ce 0x236e0d984fa91b3))))))) (q (q (q (q (q (q (w 0x237620787bb094d 0x11f231ec63d065d 0x1d2c2c548df86fa 0x13140d284e491c3) (w 0x1f6425541a5897e 0x238e23183ae897f 0x23962bd82570ad9 0x1212473c7db0959)) (q (w 0x55444248e98232 0x1541c148eb8176 0x19e2476c5110a1e 0xbfc17546798fd2) (w 0x23be19e87228fd3 0x16ca478c09f0015 0x139c2a048f38b6a 0x23de157831291eb))) (q (q (w 0x23e61508023053d 0x1fca47dc0530705 0x128441c47f38136 0x23f620088129073) (w 0xa454c0cf1151 0x172400145c78b8e 0x17062e080028b93 0x592001c5c30005)) (q (w 0x17cc0b245c38be2 0x17ce2fa81648be3 0x5922fac5f702c9 0x18dc19741658bf2) (w 0xcbe31d832e8bef 0x16ba2fcc6b10b5d 0x1acc2f145af8d56 0x176635285d88bc7)))) (q (q (q (w 0x17722edc66f0bb5 0x1ab433945dd8c66 0x17f635685fc8c67 0x16ba301c6ad0c05) (w 0x1abc2e045af8d5a 0x17c635785f08b83 0xa2fbc6af0bed 0x1a7c2f940038d3e)) (q (w 0x18de34f86388be7 0xcba2fac68b0be9 0x19942e3432f8d16 0x18e6332863c8b8f) (w 0x18022f0c6270bc1 0x189c2e446018c4e 0x189e00c81968b93 0x1e5a31dc3a30a8d))) (q (q (w 0x75a26ec4dd09be 0x28442844df80a2 0x7a40eb463d800e 0x294332c2f105d6) (w 0x173c29a466f8012 0x18662e386188b9f 0x19ce2f4873b0b21 0x15ba345c3f710c5)) (q (w 0x51234fc56b07f2 0x1aae1d986a58fc6 0x15042a481f30a51 0x31406085c88d5b) (w 0x15e446b46af828e 0x1ace18383288d63 0xc42431c0a707c5 0x1cf42c845cf8b9e))))) (q (q (q (q (w 0x92c42b473d8626 0x23fe1a3842e90af 0x143a480c51f0a8d 0x7b429549038a32) (w 0x10b2483c517120b 0x2f42064909816e 0x243600f800a9217 0x1382487c6390d05)) (q (w 0x2222488c5f10d02 0x17a4393873b0c52 0x8f417e83289227 0x245e27388d4922b) (w 0xbaa31ec0a70c79 0x8421749198496 0x247613e82ea9237 0xcda48fc343099d))) (q (q (w 0xd9c2a149218786 0x91c2a449238a8e 0x12cc44c49258b72 0x24a6259850e924f) (w 0x162c2c882730aed 0xe3c1c683ac84e7 0xec00785c89257 0xf4a007c3b1075a)) (q (w 0x24b6204840f0122 0x2441e9800f0cad 0xe12007c409081e 0x198c24940918732) (w 0xdf428744938c6e 0xec1bd46378a3a 0x23fa01dc3b1075a 0x172c342466381ae)))) (q (q (q (w 0xc3c3c784a891ff 0x4641c08480925f 0x24ce01781c09263 0x24d626b836109a1) (w 0x22fa463c8c70951 0x23b245fc5830efe 0x24de2598929072e 0x98a49cc3470859)) (q (w 0x24ee17882ed04f2 0xa3a49ec7930285 0x444176493f8aa6 0x2941f2494183aa) (w 0x29c33749438902 0x143c0e6852a8cdf 0x73417649458a2e 0x13a4356494785fa))) (q (q (w 0xe1424046ad8662 0x252e12e829e9293 0x253624b8495066d 0x2412123c2470655) (w 0x241628785170746 0xee01d86450f89 0x64a322c3450859 0x253e26884cf004e)) (q (w 0xcda4a8c4f1066d 0x247a4a9c44f0896 0x35c49c491f89da 0x133c1af88d492ab) (w 0x115c22a833692af 0x256e16b832a92b3 0x235c4aec4011089 0x1c924afc4e70b6a)))))) (q (q (q (q (q (w 0x2112392c3fb073a 0x21162da833309e2 0x11f24b0c12f01f9 0xb5c2d349439286) (w 0x1a0c0d249638b6e 0x28c13141a58c72 0x240a4b2c2e905da 0x96c152490386e6)) (q (w 0x25a615f85a292cf 0x25ae180825105d5 0x169a4b6c2870b01 0xbc07d496f8592) (w 0x25ce1da854892e3 0x133a4bac02510c1 0xed42a34977882e 0x25a62bd896892f3))) (q (q (w 0x253a4bdc23f0a8d 0xf842b7497d919a 0x2606122854892ff 0x152e291823f0a95) (w 0x11f24c1c0b90285 0x17ba4c2c3a30732 0x9741754987877e 0x262e40082ec9313)) (q (w 0x15aa4c6c05d0101 0xc92431c56910c6 0x974460498f85fa 0x264e31985c29323) (w 0x25ea4cac51d066d 0x10ec485497b8a3e 0x169c165897c9217 0x51408186ae92fb)))) (q (q (q (w 0x265e14382ea8d5f 0x2534240499984fa 0x267605b81469337 0x172a3a5c74b0951) (w 0xa3a110c2210446 0x31c0a342238aaa 0x267e1cb883e8aab 0x15a24d0c4d909a9)) (q (w 0x26961eb89a38af2 0x1166198833508b1 0x15b24d3c26105e1 0xe5c421425984b2) (w 0x12cc273897c9087 0x1274256497d8b62 0xfd41f345318a62 0x238647084ac9353))) (q (q (w 0x26ae27782d90b4d 0x21f24d6c49d0a6d 0xb542d349af8172 0x25b6200896c9363) (w 0xca24d9c3fd0b01 0x26b425649b58476 0xdac0dc84fe936f 0x26ee259875c9373)) (q (w 0x26f601180a10015 0x84a4dfc5ad0dc1 0x1b924e0c5130a7a 0x74417849c38572) (w 0x271e2598516938b 0x272622482b9125d 0x1e5a398c7310405 0x8742e149cb8882))))) (q (q (q (q (w 0x4242e349cd8436 0x8740b249cf820e 0x9e417849d18436 0x8e42a449d385da) (w 0xff41fa856893ab 0x2766038821493af 0x84a09fc13f1109 0x74417649db8472)) (q (w 0x277e25989d693bb 0x1f9a47ac5b511e9 0x60c26847e78176 0x278e12b82e893c3) (w 0x279628883990705 0x1f641d749e78a2e 0x27ae169832a93d3 0xb3419349ed8482))) (q (q (w 0x1ace11d86b293df 0x1cf24f8c26105d5 0x5239ec21f09b6 0x27ce04581bf06de) (w 0x241a4fac1b30331 0x15aa483c9290966 0x8424fbc2570af6 0xbec0b649f98306)) (q (w 0x28c17449fb85fa 0x199c25449fd85da 0x2806082814493ff 0x167a501c16f0409) (w 0x26f4216495d92ba 0x5bc2df4a05884a 0x281e26784d709b2 0x28260b3822d0fed)))) (q (q (q (w 0x282e19b83fb08fd 0x7bc506c2790611 0x284614d82f0941f 0x10b23d2c7a50625) (w 0xd7c1a549a99352 0x285621784291427 0x15ba50bc73b0b19 0x9f42b74a1987b6)) (q (w 0x205250dc3db0ad2 0x73c49d4a1d83ba 0x282e4398a0a943f 0x1e92510c18d0545) (w 0x6cc0c947a5855e 0x1522511c4cf09ae 0xd1c26b4a258b72 0xbc417d8262944f))) (q (q (w 0xe8c2954a2985da 0x28b61b584d49457 0x2052517c343066d 0x211a0b9c17902e6) (w 0x170a0bcc2930386 0x87c47b48158c06 0xdac1b0842c908f 0x10a40108a1291ef)) (q (w 0xe8c28a4a13885e 0x14aa518c37d0902 0x8426b4a3383ee 0xd0c5054a35803e) (w 0x10b2505c42f0852 0x10c42164a378686 0x28ee22e84289473 0x120251ec02509ad)))))))) (q (q (q (q (q (q (q (w 0x28fe47483e507ee 0x15b2520c3f707c9 0x1ff44ca4a438142 0x29162b887a0932b) (w 0x145a523c4750b65 0x2121ccc5110732 0x104c4314a498036 0x15a41be8a4b8b66)) (q (w 0x87c3474a4d93ae 0x1ba441a86ec8d1f 0x1834103468f8d1e 0x1c3406381770c1b) (w 0x52c34786fd0dc6 0x1b5c042808b00c6 0x143c2098519074e 0x136421883c90b66))) (q (q (w 0x6fc2b489d7066e 0x1a3e1b584fb0372 0x1a3a41ac33d0761 0x7441708325149a) (w 0x275c19b859d0386 0x15ac1b584fb0372 0x14c61df85308d1f 0x293609a832b0611)) (q (w 0xefc4f4c9e90959 0xdac1cc8336949f 0x31c2064a5193ae 0x1a3e3478a5094a7) (w 0x5b429081cd0a29 0xcc41be845b05b2 0x291c4a24a5184ee 0x16844eb83db14a2)))) (q (q (q (w 0x292c2b585690d1e 0x2362347c9d70ad2 0x241c4ab852109de 0x104c43184751252) (w 0x275c2b585690b66 0x143c1cf83c691b3 0x15a4209886308ea 0x1fc2525c36513ae)) (q (w 0x292c2d94a518172 0x1682347c8d90d1e 0xcdc27b87fd036a 0x145c4fb81cd02da) (w 0x104c431863708ea 0x15a44eb868f11e6 0x1a3e28f851088eb 0x145c46cc8fb05d9))) (q (q (w 0xcdc1ec851103ee 0x9dc0b681cd0732 0x11d42b585a310d2 0x31c43e48fb8ad2) (w 0x15a452388629497 0x218c1ed88d890c7 0x14440fb88fb0666 0x5b40e683990a2e)) (q (w 0x11d443485a304ee 0x21223ac56b0ad2 0xefc1d74863803a 0x23ee031808491b3) (w 0xe642888a3305d9 0x17362e6864c9467 0x1efa523c33d11de 0x12c48647bf845e))))) (q (q (q (q (w 0x27f4486c2130422 0x295e0e38a5585da 0x1dfa52cc22d1219 0x14a252dc56b0d3e) (w 0x14a62a18549073e 0xbaa3a5c74b0b1d 0xd2252ec2f103d2 0x12cc26b4a5f926a)) (q (w 0x1bb419e86e894c3 0x298e25984d08dd3 0x842532c27f05d1 0xbb2533c1b5035e) (w 0x2992534c1c7105e 0x12343694a6584ee 0x1c2422486be94d7 0x29be47b84fc94db))) (q (q (w 0x2852538c377075d 0x21cc1c24a7387be 0x62c1524385890a 0xb3c16a816c94eb) (w 0xcd41f38a3a94ef 0x29ac3854a3b8662 0x2241d0806094f3 0x13c41c43a18102)) (q (w 0x29f617d832694f7 0x84a53fc02f01e5 0x279a540c1cf00de 0x74428b4a8383a2) (w 0x2a1e533816c950b 0x299a544c2fd05f6 0xb541954a6783a2 0x6044ec4a8b8b6e)))) (q (q (q (w 0x2a3e037800a951b 0xe7c1b38539078d 0x7401182148a73 0x1a3a549c8f11523) (w 0xdac46d4a958392 0x169a54bc5a10b46 0x16041fe833311b6 0x14417548db952e)) (q (w 0x9f4143888d1533 0x2a7627385429537 0xcda54fc4190545 0xdac27f4aa1878a) (w 0x1d022cec59d037a 0x1342551c36b06be 0x12845054aa589de 0x2a9e34882049417))) (q (q (w 0x212554ca5b0541 0x145a555c1b9037e 0x8640424aad83aa 0x22bc1cc4aaf8402) (w 0x147427483369563 0x2ad61b384fe9567 0x1b1a55bc2c50b4d 0x1af2363c4390876)) (q (w 0x1b1e36387010892 0x22c2380c36f0109 0x842212c42506c2 0x8d41954ab9809a) (w 0x2ae655c82149577 0x14a42d083fd1329 0x6cc10a43fd8b4e 0x5344c149958372)))))) (q (q (q (q (q (w 0x12d40c1816c9307 0xbb40e788f0957b 0x16dc1934abf85d6 0x2232560c2d705fe) (w 0xefc3714ac383a2 0x2b1e0248060958b 0x8ec564c24102d9 0x2b3603681469597)) (q (w 0x293a567c3bf0959 0x12843cc4ad180da 0x2ade2db8ab68f33 0x2452560c15d1581) (w 0x16e42d949158b72 0x256e2db895a95a7 0x29d22a5c3c30a95 0x10ec4754a7581ae))) (q (q (w 0x25f64be88f291d7 0x272250fc009143d 0xbec2c149c982b2 0x2b5e0a886d295ab) (w 0x2b6634f85830ad5 0x234a48dc01d1235 0x5b2469c7410966 0x2b761608adb8576)) (q (w 0xe0a56fc33d0985 0xcf43894ae1872a 0x2b9613c82a095c7 0x2b9e268893509fd) (w 0x1c823f5c3390fd5 0x12da574c71309b6 0x23fc2714aeb8ace 0x14441cc852a91ff)))) (q (q (q (w 0x297e52f84d695db 0x2bbe25c85670909 0x2952578c0750a91 0x27408d4af383a2) (w 0x2bde0e4821095eb 0xbaa57cc36f0069 0x137c1754afb813a 0x2bf617d816b0ff2)) (q (w 0x296a57fc0d30541 0x61c25a4a5b84ba 0x9744a58b0195b2 0x2c1625085b29607) (w 0x2c1e4c881ad1295 0x263a584c25102d9 0xfe42c04b0b8452 0x18962fa862487f3))) (q (q (w 0xb54586c22f0649 0xbb4029811a961f 0xf6c2b44b1193fa 0x2c561ed88b69627) (w 0x2c5e08181010b91 0x23a258cc1150901 0xc0c5844b1b8702 0x85a58ec2f105da)) (q (w 0x9045844b1f80e2 0x9741744b218476 0x2c9601282a29647 0x9744a580230541) (w 0x61458482a0964f 0x9041924b298046 0x2c3e2db8b0e9657 0x10a4217835f107d))))) (q (q (q (q (w 0x92c17982e8907f 0x2cbe1158212965b 0x1042598c0cf01f1 0x741514b33867a) (w 0xd942d34b35803e 0x9442c04b3786ce 0x62c10b458184ba 0x2cee0f78ab89673)) (q (w 0x2cf657681f30a21 0xa8259fc2390429 0x63414f4b4181aa 0xa8c0c38b089687) (w 0x8bc4fc4b458542 0x2d2608b890c968f 0x169a007c33d001d 0x26cc2d348bd917a))) (q (q (w 0x16fa5a5c5a11367 0x16fe15a843f017a 0x5b2543ca65150d 0x2d3e15f8b4d8592) (w 0xd224cbc9970cd9 0x15441c4b518942 0xb6c2d14b5380a2 0xb1c0bf82a296ab)) (q (w 0x2d66160816c96af 0x13925adc72f0981 0x2e435e490f921e 0x2ec36d46bd818e) (w 0x1b8235ec6bd0d72 0x1a441d746db94e2 0x5dc38846918406 0x20fc23f46e18dca)))) (q (q (q (w 0x29c625083db10e6 0x2d761b0836b0f31 0x1a2c3cc84c70849 0x20e45ae8337133e) (w 0xf6c250847f10e6 0x2d760368754884b 0x1b41d94b5f912a 0xa425b1c33d16c3)) (q (w 0x2bac1784b65818e 0x23a408c81d50a2e 0x153c2604aeb8b62 0x13042b888568a9f) (w 0x1e4441d858d0efa 0x165433648578e76 0x7345914b6794b6 0x2dae0e1820096d3))) (q (q (w 0xf6c48d883d0ed1 0x2dbe10f831096db 0x2db25b8c37d0a25 0x54c1874b6d8b62) (w 0x14f459e4b73855e 0x2ca4151453d8a22 0x290e4788a4296eb 0x2a725bbc3a70a55)) (q (w 0x3440054a9d8b6a 0x13bc4d84b79819a 0x2bec00549b18b6e 0xa8401182871536) (w 0x2dee13e8283053e 0x9225bec06d0fe9 0x9260438083036e 0x2dfe17482950421))))))) (q (q (q (q (q (q (w 0x2e0617e81cb1645 0x211a5c1c25d0ad9 0x10a23d1c2af0f46 0x2e162d880a7013e) (w 0x23625c3c1810429 0x1c43bd4b898c96 0x25fa5c5cab9042a 0x8c40b6497f84c2)) (q (w 0x145a5c7c22b171b 0x7544464b918702 0x1db44a58ad9137a 0x296c336825d10ee) (w 0x228e22288a29727 0x2e560c880cf0545 0xbaa5cbc4eb13c1 0x172a5ccc10d04aa))) (q (q (w 0x2a155c2b30556 0x223456c42b3821a 0x2e761f0882c9737 0xd225cfc1d30425) (w 0x2e8649a84d7146a 0x240e32c890311b1 0x512575c38115d5 0x62c10a4ba380da)) (q (w 0x8e455c4ba5966a 0xc641908a54974f 0x2eae27385a09753 0x2dc2552c1831549) (w 0x1a7c1f14b718a3a 0x5bc14943e38ade 0x2ebe0318214975b 0x221e18282cd110d)))) (q (q (q (w 0x168a44bc727112d 0x16f25d8c57b059e 0x7c4fa45bd8186 0x2ece393814493eb) (w 0x1d325dac2d902d9 0xed447a474d877e 0x13141a984e4976f 0xe8c19b44e58982)) (q (w 0xc8a3fec5470ffa 0x2fc2de4bb982be 0x2eee3cd82068b7b 0x129a5dec4b10981) (w 0xb3c1934445888a 0x2f0610c8204977f 0x2f0e03480650b8d 0x1ff25e2c1610645))) (q (q (w 0x1dd410147fd87f6 0x2f1e0e485128eeb 0x2f260f381f30a25 0x151c2a4852312a1) (w 0x25461e18aa08a47 0x280c15145238a46 0x1e1c31480b70e8a 0x2ae45494a038622)) (q (w 0x2a4e0c68a21053e 0x236e54b827d11b5 0x233a550c21912e5 0x5bc26148cf837a) (w 0x16441f885769797 0xf142a443f18b1a 0xff42a14bcd89d2 0x2f3e158830e87fb))))) (q (q (q (q (w 0x93a5e8c6f70dce 0xc0c0b646198c32 0x80a5eac30117a7 0x12b25ebc3110ed6) (w 0x101c25147558eaa 0x12a4090830e97b3 0x17443c686291186 0xc225edc6210f3e)) (q (w 0x2f7617582f103d2 0x14bc10c85490e39 0x18a42c8831309b2 0x17a439383b50e76) (w 0x12b2297c1430bde 0x1e342aa840f0756 0x18a431787270f62 0x3fc17582f317a2))) (q (q (w 0x2f6c147824b0a5e 0x1b9c36982b1018e 0x1e5a5efc5b10872 0x2f7c39043938726) (w 0x2f860ad814b17bf 0x177e00185df0215 0x27445f1c06d0fe1 0x92c2e38bdd04ca)) (q (w 0x3fc081810102ea 0x2f6c2978b65051e 0x1b9c36982b1018e 0x5d639085b10872) (w 0x1f325f0cbe10ded 0xba408c82f314f2 0x8641158b0905e2 0x1bc10b821302fe)))) (q (q (q (w 0x1fec21c800b039e 0x18325f2c7210ede 0xbc40b780b70386 0x27425f3c29f0542) (w 0xf245c14be98b8e 0x2f7405b8b7b081a 0x2fa25f5c25d0542 0x1f3403280690202)) (q (w 0x99417981470286 0xa845ee82eb016e 0x7dc0f682ec80cb 0x2c240c887f717d3) (w 0x16c406788a90546 0x20041c084a297db 0x2fbe0ea82ed0612 0x73425b868f1465))) (q (q (w 0x22a41518b090322 0x1c5c5f7800b019e 0x1c7c03282510b52 0x199c3b187b117d6) (w 0x1fec20384a90ce2 0x1f6a032c6d30dae 0x1f6e19d88a30776 0x22a45f6823f1611)) (q (w 0x1c5c38e8bef0016 0x199c25685a9077e 0x1f6c31f86af0e4e 0x2f9c12e82510e3e) (w 0x194247849100da 0x2f9436b87fb080e 0x2e8a032c6d30872 0x1f6e25486710ec6)))))) (q (q (q (q (q (w 0x12dc2d485170e2d 0xa8415182e70322 0x2c59380cf0e3e 0x1f6c53c811908f2) (w 0x1fec21c806501fe 0x1963908be50dae 0x1f6e37b815b0296 0x202c5ee4be597c2)) (q (w 0xa3c07f824b17d7 0x16c40638bdb0a5e 0x1b4c37b8439054e 0x2fb62d4871697b7) (w 0xc3c17982ed039a 0x151a5f8c6710c62 0xefc38e823f17d2 0x1c7c5f884ad076a))) (q (q (w 0x1bdc2d88bdd04ba 0x2f0c40686d697e3 0x8640d4806302ca 0xc4c0a2859105ea) (w 0x18c43b1873b061e 0x20360ec86710cd2 0x19c26c86730289 0x1c742e4823f0a92)) (q (w 0xed41dd83bf0c7e 0x12a4256848f0922 0x14bc06280c1101a 0xaf40b68bf101fe) (w 0x1b4c5ed86e7058e 0xa9c2d884390dee 0x56c5f2852f8e42 0x178432b46738296)))) (q (q (q (w 0x25604a83d30216 0x5bc0ff82150dad 0x1862085c21900c6 0x13cc2a441ff8126) (w 0x1c9c21889fe8bc3 0x31c44e88c28c33 0xbe631282f88caf 0x1fca230c46110d9)) (q (w 0x16c42d180f90af2 0x203629085128c4b 0xff24ffc33d1049 0x69c1c94bc389e6) (w 0xc3c09281d904e2 0xbcc18481230622 0x10c43ef85a68247 0x4962d884a9112a))) (q (q (w 0x135c2cb80250c49 0x1f7a138c56309a2 0x168c2d08431130e 0x1b5c0bb871304e2) (w 0xb9c149816f163e 0xac07f85b10496 0x10cc19e81a484e3 0x225409283bb076e)) (q (w 0x6962c2893d0952 0x1b5c1c9c21f0e39 0xc440f7890d0a46 0x16c417482f30612) (w 0x71c10f86d6930f 0x26ac3ef816d0a6e 0x17e428084b50976 0x136421b84a50c72))))) (q (q (q (q (w 0xefc19e87de894b 0x12942fcc5ef081e 0x5b2252c5b10b4e 0x1c7426a854b0312) (w 0x103c1df833915c6 0x10c42cb89590bde 0x123c2488987094a 0x15b42578579034a)) (q (w 0x153447282710ade 0x1e4406386d30b62 0x1ffc2f4883b0f56 0x1c9c33386290bd6) (w 0x1f7a138c0ff1186 0x1b5c2f78177077e 0x168c2d08b1f0862 0x98c149827d02de))) (q (q (w 0x3fc2d8824b05ce 0x20045f644a58dce 0x1c7c23c82e90612 0xcf42ab84108a97) (w 0x7020d2c125034a 0x86410f85578fbe 0x81c101816f02ee 0x73436b816d00da)) (q (w 0x70c2d4871703a2 0x230c2f5879b0a96 0x2f6e38f80ff0dce 0x168c2d084310bf1) (w 0x1f7c1fe45f98b62 0x87c0bb82190e3a 0x1b5c03682070406 0x70c2d4871703a2)))) (q (q (q (w 0x2f6c0b585f9111a 0xac138871f094a 0x46423b81170016 0x1eac3cd8bd908be) (w 0x230c2f485eb0f22 0x16c40a586e7018e 0xff60ad80ff0ce6 0x5dc38e8a9d0e25)) (q (w 0x71c0f686d7043e 0xc3c10c82f305d2 0x1e443148b650626 0x195c2f487270496) (w 0xb64373816d1186 0x52c1fe82a705a2 0x231a1fec0ff0ce6 0x23942d183c90862))) (q (q (w 0x22ea463c5b10af6 0x12a43e686710216 0x92c13e85a30862 0x29a436b48bb8b62) (w 0x2fc6031806d17b3 0x212e2f5830d1095 0x1b5c036814710fa 0xbcc17681c303a2)) (q (w 0x19c03585de97e7 0xbb450682f08bbf 0x74458f4bf583a2 0x7dc0f78a9c963f) (w 0x2fe65f88a4a97ef 0x1b443e884b0aa9 0x8c4546484b818e 0x73c0b6800b17f7))))))))) (q (q (q (q (q (q (q (q (w 0x212c5fec6d7038e 0x70c2d4871f04c2 0xbcc5f982ed0e2e 0x892425c24b018e) (w 0xa4c092889502ee 0x17a439387910cce 0x17c42aa87870c2a 0x49606381d917e2)) (q (w 0x8961308a8d0015 0x8c438b85a90e3e 0x22f230ac1d1039e 0x1c7439384f30cce) (w 0x1b5c0368b5f0aaa 0x5b418482ed0c2a 0x20ac15682a9024a 0x16c45ee824b1096))) (q (q (w 0x24645f94125818e 0x18642aa48bd85e6 0x9f445d85a30c33 0x186245dc0c70b62) (w 0xa1c36b85a300da 0x22ec17882eb03a2 0x1c7c2d48717117a 0x31c2d88125118e)) (q (w 0x10dc1dd8884824b 0x27443c3433b8676 0x185430cc6d700da 0x7640b6830905da) (w 0x20ac15682a902ca 0x31c5ee824b1096 0x92c15686568c2b 0xbdc09082eb02ca)))) (q (q (q (w 0xdf44ac412185e6 0x115438b83e50906 0x95438f85a30b52 0x9f62d8825704fa) (w 0x2c436800d162d 0x1c7c47283c907c2 0x7440e787170b52 0xa1c2d184310c32)) (q (w 0x48413e82f105d6 0x18e431f861504ca 0x29e424784910676 0x1b4c2d88407024a) (w 0x92c5fc4121818e 0xb4416c8bdd02da 0x1b9c0a58121054e 0x9f6339815b07fa))) (q (q (w 0x2f7415080eb12d1 0xff616585b104ba 0x1014005802b1661 0x1fec2d885a30b02) (w 0x3ac2d146158596 0x2f7417582a1050e 0x2a30cc2cb0b62 0xa8417480cf00a2)) (q (w 0x8fc291484b8ff6 0xfa421b812290db 0x261c53c84ab0952 0x4642f186290cce) (w 0x2c2f38727111a 0x33c17281430b46 0xa8442580b701d6 0xb2c3fd85b10296))))) (q (q (q (q (w 0x12da091c0ff0da6 0x11e428b800b172a 0x16a438587170232 0x974173871f0b56) (w 0x48e16587fb0246 0xdf423cc1cd1019 0x22a44ac8b090bc7 0x1c5c5f7800b0c2a)) (q (w 0x9442d585a90e16 0x48c1fe86190e3e 0x56c13e82cb0ff6 0x48e37b8673080e) (w 0x9f62f487911759 0x12a21fec0630aa9 0x90c5e145e78872 0x19ce54d816c8c2b))) (q (q (w 0x212e38585ab0e3d 0x255a438c10510e1 0x16c430a48bb8b2e 0x48e0b081228c2b) (w 0xa3a45ec4ef09a9 0xac43ac461b8c36 0x1b9c39080c70872 0x7dc50647598dee)) (q (w 0x1bdc09286e6918f 0x126c23784870296 0x1d6448cc12302b6 0x92c09184870296) (w 0x4b409482ea8eb3 0x24645ef86f692d3 0x48c3ac89690296 0x1b9c5fc816c8eb3)))) (q (q (q (w 0x92c0ad849b08de 0xb4415381230296 0x126a48cc75905b2 0x24644b48bdd08de) (w 0x2f843ac812305a2 0x126c2378bea8eb3 0x10042c0491992d2 0x2cc65f6871e930f)) (q (w 0x2c2423c8bad84ba 0x168407582a30366 0xb2c2d183fb093e 0x11b43ac89870b62) (w 0x3ae091815b0936 0x56c0a5852f17ca 0x18643ed40eb81d6 0x25a448c849b08de))) (q (q (w 0x5843ac812301d6 0x48e27b833681d7 0x1c02236c1c7165d 0x1ae2237c5b1166e) (w 0x1aea30cc81f1386 0x2b3235cc81f106e 0x5fc10a47018176 0x21a40b647598462)) (q (w 0x207e2de87c48fb7 0x7fa41bc1891269 0xaf40b6426d84da 0x270e15082c71233) (w 0x150a438c48d10e1 0x2cbe2d884f3048a 0x2424b9c4d912e5 0x144a048c0550a16)))))) (q (q (q (q (q (w 0x1b45f3450b8702 0xcf42a8870e9787 0x10e42c5840f081a 0x1ec29184fa8e1f) (w 0x98c31285790062 0x59c0b582e913fa 0x2f7e2d885a302b6 0x1cc215846f0695)) (q (w 0x7ac08d80070cde 0x56c5ef805103ce 0x2f7e2d8873908a6 0x1c5403683770d55) (w 0x127432c4be18e0e 0xce428c8be1112a 0x16c03d842b03f6 0x98c08d86250aca))) (q (q (w 0x5ac0a582e913fa 0x114c2d1815b01fe 0x12762d8873909b2 0x199c325806d0761) (w 0x18965f083bf112a 0x10ac263856f1095 0xb9c028811b0cde 0x56c5ef84e7093a)) (q (w 0x1b5c2d8873908a6 0x3e404c80b4893b 0x2d25efc3330062 0x12e204cc099080a) (w 0xce421584d70ac2 0x64c2a384fb0c4a 0x2f7c07c802b00fa 0x52c24e81ef03ee)))) (q (q (q (w 0x1ce407f81670dae 0x16c422985a30132 0x225224ec16b02b6 0x1c74312c3bf135a) (w 0x136427d846f0432 0x158c2bc8a2310da 0x168c0b3816b04c6 0xed449e446f8b62)) (q (w 0x11bc3e481ef010a 0x108c08d805b0096 0x2dc06880cd01ce 0x56c07f814b093a) (w 0x12762d8873908a6 0x2c4413185630a2d 0x10aa4d6c2e913fa 0x1ec2a384fb098e))) (q (q (w 0x16c45ef80f900fa 0x3340ad816702d6 0x14c288811b014a 0x7344d6880103ee) (w 0x12740b5815b0132 0x29e422987390b46 0x2660ad85b10946 0x26424ec4a10e05)) (q (w 0x87c312409981d6 0x1fca4d6c71d098f 0x225c5004bdf880a 0x1bac03686cd0de2) (w 0x108c23749ad935a 0x1d407c80d1019a 0x8fc2a3807d00f2 0x136436b814b135a))))) (q (q (q (q (w 0x114c2d18bdf0e72 0x128c53c815b0b62 0x148c37e407d82b6 0x127403e446f843e) (w 0x2640ad8bdd17d2 0x46a03ec16b01d6 0x27f404cc0850096 0x1c742a381ed03f2)) (q (w 0x12ac1798219076a 0x199c18787730626 0x3fc5d985b10c52 0x25e25efc06d0dee) (w 0xc4c255871d0432 0x16c431486670ee6 0x1b3c082870692f3 0x22543c7877297c3))) (q (q (w 0x2c0e580568f1f 0xce42158029014e 0x1d41d783b106e6 0x151c0ca83b500f2) (w 0x59c2d8823f153a 0x2f840a2407997d2 0x1c9c325878f00f2 0x2f745f4806d12f2)) (q (w 0x1b5c38184a117be 0x1bc20cac16b0296 0x193c3338079112a 0x1b3450085eb0e4e) (w 0x2f740ca86eb00da 0x1c0c2508a7917be 0x56c0b586d70296 0xa9c07880e901de)))) (q (q (q (w 0x247203cc0eb00fa 0x294453407d8602 0x3a608d8007019a 0x19cc074899902d9) (w 0x26b427984f109ce 0x16c439c85a309b2 0xb445da40e988a6 0x128c53c80e901df)) (q (w 0x52c03c815b093a 0x274203cc6d701d6 0xedc4e540e98c72 0x86c10e80f185ea) (w 0x2f4445184ab0952 0x1c9c31486670626 0x1b9c36982b11402 0x1bdc03687210e16))) (q (q (w 0x65638184a114f2 0x3ac0a5807902b6 0x194c47140798dae 0xc4c2f2862889e3) (w 0x1244247863e8bcb 0x12ac07884a88ce7 0x86c10e830f1146 0x1c9c2f286290cce)) (q (w 0x1c6c0a2848d0562 0x1b3c3718be10e0e 0x18743be40f180da 0x11043e2461d840e) (w 0x3ae07587028d9f 0x1df626583e70855 0x17540e1816f040d 0x238e12e8b2310b2))))))) (q (q (q (q (q (q (w 0x97447182a715fd 0x3fc5d948e381a6 0xaf41878bdd0c52 0x238c57f82f3054e) (w 0x1284036884b04ba 0x1b462d586d0923b 0x3ac36b814b1239 0x24024bcc15b00f2)) (q (w 0x1bbc1da86f10432 0x16b42558895040a 0x1e6c33389c302de 0x17ac393825d10b2) (w 0x16ac500848d0de6 0x25e4366806d0dd6 0x3ac25080d302b6 0x52c2d880790dae))) (q (q (w 0x5dc553883480f3 0x240615382a281d7 0x814189897982de 0x26b627385a69333) (w 0x5b24e5c1571405 0x119c23049d18af6 0x168c1d2895888c3 0x16c403e81370266)) (q (w 0x1f605782d10602 0x118623484610951 0x46a234c1cb05d9 0x202501c005000e) (w 0x1dcc38e4aa7805e 0x3cc1ff87f2976b 0xac06788f901f6 0x1740f3808087ff)))) (q (q (q (w 0x22a459a816d163a 0x4ca3f9c96b0056 0x2f4618182ed03d6 0x22a234c30308d1) (w 0x4e40f3894d166e 0x5b4181805d05da 0x2f7e2d881150056 0x2f4423480ad0015)) (q (w 0x2f7e08a8bdf02da 0x155e0b781770aad 0x87c2ab8179040d 0x1e6c3148bd70432) (w 0x17a42f587270f22 0x1b9c0ab80c70aaa 0x1b403e8bdf005e 0x1f636b8703022a))) (q (q (w 0x87c2918a4b0dc5 0x1794058824b03ce 0xc0c5e882eb05da 0x1b40b681570b62) (w 0x2c40f3846e82f3 0xc0c5e882ed0bca 0x202c16c817902da 0x55c2d8807d054e)) (q (w 0x1f608a86d700da 0xc3c0bcc2b10e41 0x55c2aa87270c52 0xc34525446f80da) (w 0x18a41758bd70496 0x17ac39382f30f36 0x1b40ab855508de 0xbac4a0877a88df))))) (q (q (q (q (w 0x1b5c23786e68a47 0x1c0c251807d022a 0x1b44e5407d80f2 0x1fcc234800a88df) (w 0x1fce3fd896b02da 0x2fa4491894d0271 0x87c0b6871d00ba 0x55c2d885e50432)) (q (w 0x1fcc153896b00da 0x25ac5e986d7022a 0x25045f64139822a 0x9743f9c71f0016) (w 0x2932491c1571786 0xf144a683370162 0x1c7402c808b0786 0x11bc10c821f0016))) (q (q (w 0x22a43fd892305e6 0x4e40b3802f058e 0x4544b586d70b62 0x1f6251807900fa) (w 0x124424780e90405 0xba40d282650386 0x129419d871f17b6 0x2c06382710056)) (q (w 0x11dc22f86e70da6 0x1eac3c881170232 0x17ac3cd85e91076 0x3fc0a287270cce) (w 0x152a074c15700da 0x31c13885f9111a 0x117c0ab86e70016 0x45c08c847701fe)))) (q (q (q (w 0x1eac07482e505c6 0x1b407f81450bd2 0x1f425181570dae 0x484243812481d3) (w 0x1f407486e702ae 0x1c4c0f68a9c81d3 0x2d94125817705d2 0x1c74373816d1496)) (q (w 0xc4c3b982f30432 0x1c9c3c88629061e 0x55c07f81450bd2 0x49652586e68243) (w 0x4e603682eb0496 0x1c9c0d2c5550dcd 0x55c179830f0c52 0xb4416c81210272))) (q (q (w 0x1b40ab80e9054e 0x5d2074c7030dae 0x3a403e86d702ae 0x1fec45940e98e06) (w 0x2c5f78b308243 0x2f0c128825d0ff6 0xb2c25183ff0242 0x1f436b807902ae)) (q (w 0x55c032412181d2 0x14bc03e80e90242 0x1c0c03e812102ae 0x1f617981fa80cb) (w 0x4d2074c4f30b4d 0x2662058c4950162 0x18c42e98763133a 0x4e6250870a8243)))))) (q (q (q (q (q (w 0x131c233876509e1 0x5d60368157077e 0x7642e88a0105f1 0x15ec102816d0c1e) (w 0x1c74425817709e6 0x5d437382ad0fbe 0x9bc39c85a309b2 0x16c417985e5054e)) (q (w 0x1b422984a102ae 0xd040bb80c882eb 0x17242e086430bae 0x4c3e683b306a2) (w 0x424083846708d6 0x1d143258145040a 0xc443c386290e4e 0x55c06f813902ea))) (q (q (w 0x32636b806d080e 0x273426c86331779 0xc3c15382a90e72 0x17a4393883b0c52) (w 0x192083c1770b62 0x202410341758272 0x17ac3c8879b051a 0x70c40742718bd2)) (q (w 0x3fc17c82ed04d2 0x5dc13881451402 0x212c38b897d0e26 0xbcc2d686d70dce) (w 0x114c2508157061a 0x1b5c10e821b00da 0x1394397820686a3 0x181434184b1038a)))) (q (q (q (w 0x30c08489cf0cea 0x5dc0838147028a 0x212c38b897d0e26 0x87c22984a10dce) (w 0x16b436b821d0436 0x5d438e83510b56 0x1940ab80c9043e 0x65a064c6d700da)) (q (w 0x6412e84050efa 0x168c07d80f70366 0xa8c15087fb0e72 0x114c06480d30596) (w 0x19425080790b62 0xb1c4b840798e42 0x41e27884aa8193 0xac437343518ce2))) (q (q (w 0x1b5c03681570bca 0x136453143c385e6 0x5bc0bb858d0e1a 0x9c62f482710e76) (w 0x1c341ffc4b3144d 0x2c30e816f02ee 0x3fc17689f10386 0x9d41348271028a)) (q (w 0x1c6408e82f91282 0x12840ab80f10e2a 0x3c6179806d0b0a 0x1cec1a889730b19) (w 0x9c62d885e90ec6 0x13ac237c34709a9 0x18740b781770e26 0x148c0e181cd02da))))) (q (q (q (q (w 0x9c40a280ff05da 0xbe4132827504d2 0x6544258717023a 0x1614250840702ae) (w 0x3c42d682f300da 0x87418685ad0b56 0xf0c10c821f0436 0x1e436b806502ea)) (q (w 0x207c0a340f18dce 0x55c18786290e4e 0x42423384a90882 0xd440a288a3076e) (w 0x18bc31887270f1a 0x55c158830f0c52 0x5d407886e700da 0x212a03cc6d700f2))) (q (q (w 0x3c625086d711c6 0x212c181825d1385 0x3c406984a1123a 0x1b5c032807900da) (w 0x94c57f406582ae 0x23e40054079857a 0x16c44bd40f18f92 0x656408829282eb)) (q (w 0x1740e6851f03f5 0xc362c085a284e3 0x11121a8c3a50105 0xb6407443c38776) (w 0x15ec2d140e98b62 0x3a168c2d1088b 0x2b7a252c64b0f62 0x16b438b44c782ee)))) (q (q (q (w 0x10e42c844e58e16 0x16b438344f18562 0x95c17545238e2a 0x152e0d886268a5f) (w 0x17062a181f70a51 0x1baa032c0650ded 0x54436645d78b5a 0x79e0f3816c8bcb)) (q (w 0x16a437d45f98372 0xbf40b646278dfe 0x12343c98a008c67 0x190e2d889ec891b) (w 0x19d620f841301ed 0x1de03f80770751 0x16c403fc2fb13dd 0xca43de832a8753))) (q (q (w 0x2b2237fc5b10df7 0x8ec03286ff0752 0x1940b080650dfe 0x1bfe17e89b480cb) (w 0x2eea123c161048d 0x5b238ac5eb02ee 0x58432183a9122a 0x190e0b086428753)) (q (w 0x46a38cc7c90015 0x1aea397c2eb0f92 0x23323b2c15702aa 0x11823bec5b112ee) (w 0x1e4e05d84618876 0xc9c11d824115b5 0x16c40af87bd8652 0x202611d816c8f9b)))))))) (q (q (q (q (q (q (q (w 0x203e0aa81510d6d 0x204638083bf0ea5 0x2c841508afb01e1 0x1c3240fc5b1064a) (w 0x57c4da48e3867a 0x24760b688f98b62 0x112636484490e41 0x29b2491c7010d91)) (q (w 0x29e24b5c6c70942 0x194491449d893a 0xb04595497183fa 0x1b2421d870292e7) (w 0x1364492871c92ef 0x17a439d87210b22 0x247424e83bf12e2 0x25ac25684a9076a))) (q (q (w 0xaec15381fd00ca 0x29aa4bdc81f058a 0x2624bec4a9123a 0x7e450189fd15f2) (w 0x151c0b68be903da 0x1ccc40483b5124a 0x1f3453588950956 0x16c44bd845f12fa)) (q (w 0xb1415d81fd00ca 0x248c3134099903e 0xbac4a3825d0272 0x207c15d891c8273) (w 0x1f3607f8ba28c4f 0x7f4032816d0272 0x19c440f82bb0ec6 0x97436841398132)))) (q (q (q (w 0x51450080ff05d6 0x1d8c313813900da 0x16c44b980990ce2 0x2640a587bc8133) (w 0x178204cc9fb0b62 0x2a2a09cc5b10486 0xcaa313c24102be 0x1b462d8824102be)) (q (w 0x1c723dec0990582 0x12b41df83b50272 0x24764b8849c8273 0x19c43b189230e05) (w 0x7f403281391247 0x12844bb84a10132 0x236a09cc1fd00ca 0xa8c1508b4504ba))) (q (q (w 0x18543838b5f016e 0xb042d8813914f2 0x4e604c81670f7a 0x2adc0d9894b1095) (w 0x29ac16084a90862 0x26409c845f0f7a 0x1b4c0368a0092e3 0x25c4338876312e7)) (q (w 0x1c3a09cc7bd0272 0x13ac151894b016e 0xb0449284d90366 0x17a439d87ab0e3a) (w 0x1274390891d076a 0x1ef425484ad077e 0x4e422f896b0132 0x128449181fd00ca))))) (q (q (q (q (w 0x12a224ec1fd00ca 0x1c9c333870f8892 0x24744b9870a923b 0x4e43de849d14f2) (w 0x1cca09cc1fd00ca 0x127625484ab077e 0xb0409c86d1101d 0x1bdc0fe80650132)) (q (w 0x4e611d83228133 0x2b4c38e46d182be 0x16ca399c1551022 0x12cc5c947bd8b6e) (w 0x247617e8b689023 0xc2c04c843b0e65 0x25ae00e88588e67 0x120424285671209))) (q (q (w 0x10bc0138a1492e3 0x275c44c49738546 0x1b4618386d092f7 0x25f615184cd085d) (w 0x2322359c15f0d65 0x202464c1691602 0xc644cec0450096 0x1f243d781b1136b)) (q (w 0x204400588c1160e 0x16cc38185b71682 0x247456e894b164e 0x35c00549c384ba) (w 0xf7c00549cb81aa 0x21642668191085e 0x12d40b68b811396 0x16cc38185b715b2)))) (q (q (q (w 0x273e12e89c315fa 0x273c16087bd1605 0x7f412e89c315fa 0x270e399830b0132) (w 0x2b4a4e7c0ff0bdd 0x1d524f6c30b0132 0x1bf43aac06d077e 0x27be1288afc8dfb)) (q (w 0x27f618580990f79 0x289e5848b21131d 0x293618580990b65 0xd1c49c859d09a5) (w 0x96c14a81cb0016 0x2a269c2eb05da 0x9443fc82fb1532 0x50c53c886e8b3b))) (q (q (w 0x1b444a380ff0232 0x167405b89cb02da 0x1c62368c0d501ae 0x2b9c14d816d05fa) (w 0x7f436884b913de 0x272a368c0d501ae 0x1b4418a82970f92 0x1fe64a3816c8da3)) (q (w 0x145c43c89a912f9 0x7543fc811900a6 0xa8c0c8800b04a2 0x1492437c2a104b6) (w 0x21740fd81191476 0xbf411d81cb00b6 0x644005886f02da 0xa84151825104b6)))))) (q (q (q (q (q (w 0x134a292c30b0132 0x51407f89470972 0xefc25686710ec6 0xc540b6806d0e3a) (w 0x1c0c36885250576 0x27f41858099149a 0x55439989c313da 0x289c46044d381be)) (q (w 0x273c175452583fa 0x5b438e82fd077e 0x55429282bb052e 0x72c47846d1816e) (w 0xefc38e486f85da 0x21bc43cc0ff0bde 0x2dc128816d05fa 0x230418a871890df))) (q (q (w 0x35c06a86d110de 0x1ccc0aa80b70dfa 0x1b460fe89ed09a6 0x2cc44a3847b1289) (w 0xfd422e83e70662 0x65c0b68027085a 0xa8c4b9825104b6 0x37c18580991182)) (q (w 0x251237ec1fd096e 0x2b441b98b3108f2 0x1bf415d816d0e3a 0x1b4452687030b6e) (w 0x270c25b873302aa 0x2ee2269c9ed09a6 0x1d5438e46d185fe 0x59c5a280b70dfb)))) (q (q (q (w 0x2bac59847198582 0x2dd412d800b1096 0x59c37e80b70542 0x134c4f687190582) (w 0x134e4e18a4d02aa 0x134c06f89fd0891 0x134e0af813681bf 0x90c38cc4eb0a51)) (q (w 0x296a399c5b902ce 0x2182437cb69096a 0x2f1220dc0250836 0x91a4b9c1f70476) (w 0x2e040b642478b72 0x29342db872092fb 0x37e06f86c89387 0x232457e897d0015))) (q (q (w 0x2172408c25d1022 0x13424bec1cb0222 0x1fca4e7c1870372 0x1fce16187fb05fe) (w 0x14c289897302d9 0x167400581d50ff2 0x37c1618b950ff6 0x16143fd88111662)) (q (w 0x37c1618b9503fa 0x290458d47f99386 0x25ce4258b311262 0x34c38184390df9) (w 0x1fe40b38b45016e 0xb0c4e18a4d0b72 0xb0c29286fd81be 0x584452452581be))))) (q (q (q (q (w 0x37c16185250ff3 0x1e163c282028a4b 0x2c3d789b50f91 0x2c9c58388c90362) (w 0x161412e89911296 0xc8a452c2c30ff6 0x2a464c2ff02ba 0x22a457689b583aa)) (q (w 0x4e24f6c7fb02ce 0x5840b6813985fa 0x2cc44f688c104a2 0x14942dc88a5096e) (w 0xb0c4e181fd0dfa 0x26743d7452581be 0x264458384b50362 0x2c2ce881115b2))) (q (q (w 0x9744a58b270ff6 0x1fca2cec14b0586 0x2b2237ec2c3172a 0xc9c19582fb05fa) (w 0x167437e8ad68fe7 0x14940fe89c30b0a 0x2c2446046fd81be 0x20460fe814b0272)) (q (w 0x16e440889ed1661 0x167437e84b70fe6 0x37c16185250296 0x37e0fe89c30b0a) (w 0x20404383690069 0x16e4183872c806b 0xda60df8af88587 0x2c52292c1f916ed)))) (q (q (q (w 0xc045cc459d8942 0x1cb62da8baa8dfb 0x23e2234c11108d1 0x13bc3be47f3860e) (w 0x204604f8afa8efb 0x290a452c251132d 0x8fc13848f9800e 0x25ce004897284e3)) (q (w 0x9c24cbc27f15c9 0x54443842718606 0x12360a8848c90e3 0xf941fb83351291) (w 0x844d443e5870a 0x7b40b649499236 0x26a60a686d2933b 0x270e17f811505d9))) (q (q (w 0x2bb24f6c2fd15b9 0x96c00549ef83ee 0x289e0c68ae693fb 0x28ee17e81d115d9) (w 0x1842521c4390e05 0x37c36b4307860e 0x184619c890881bf 0x2d02484c3db08f9)) (q (w 0x73c0054a4d84b6 0xc8418f8ba51752 0x36c04e8abe94b7 0x296c12d87fb0542) (w 0xc6418f8321174a 0x74459e83228633 0x12dc18c8b311476 0xc662d985b901be))))))) (q (q (q (q (q (q (w 0x82614f820905d1 0x2cc218fc1c702d9 0xc8618e831515e6 0xc6606f85b30632) (w 0x1f2451dc09d0015 0x2c9c0bf89fb05d6 0x27ee12e876d1296 0x27ec18a886f15b9)) (q (w 0x27ee11a832290df 0x2e94535ca810015 0x293452d89fb062e 0x16cc06f886f0632) (w 0xc8643783208633 0xc62104cb090411 0xc6606f85b30642 0xa7c54982510f7d))) (q (q (w 0x71c5bf4321831a 0xc8418e831515ba 0xc5606f85b30632 0x29ea18cc25f1681) (w 0xc865a98213121a 0x1f3a437c06f173d 0xefc41a47cf81aa 0x21402c816293f7)) (q (w 0x229456c4a5b8112 0x9743d78a7b896a 0x97442788589533 0xc542dd85b2956f) (w 0x96c06a8850957f 0x1fec42689669593 0x444366484d8196 0x55c00581511532)))) (q (q (q (w 0x213e427896695b7 0x259e0a887950d99 0xbac0e182f31035 0x27f41754adf85e2) (w 0x2be60e98b9095cb 0x2bee0e8825b05e1 0x1bb22f2c1570bc9 0x55c4b34afd82ae)) (q (w 0x2bfe03789da92cf 0x96c4274b01839e 0x2b26564800a909f 0x29ea581cafb0015) (w 0x29ee12e82f103a2 0x8cc583c17f0421 0x2cae28f8a08962b 0xa9c15c87610d7d))) (q (q (w 0x1c0c23086c88ec3 0x2a640058ac9109a 0x212c53d8ab7016e 0x23e45368a4488c3) (w 0x2a64005884d0ec2 0xbac1798a7b156e 0x1184375884b04ba 0x2451f4461862a)) (q (w 0x1d8657282ed00aa 0x2a465c0a71195 0x23f45c14a459532 0x97452282eb07c2) (w 0x24c431e800a94db 0xc2254ccb3108fe 0x7a40548997025e 0x12a2054c25b05e2))))) (q (q (q (q (w 0x32c36380cb1246 0x2b94564800b0152 0x121c36b8b311636 0x2a618a84611532) (w 0x10e432d8ae30811 0x145c0ea8ac90e06 0x121c05483c908e2 0x12dc2308b311532)) (q (w 0x2a457c8b028153 0x2a625b84611662 0x4be27a885f06e1 0x11845228a6d1739) (w 0x45c00540a98152 0x2a4413884b06e3 0x1bca230cb31096e 0x1445cd44718b56))) (q (q (w 0x21dc33680a50016 0x12d423080a904ba 0x28c052856e8cb7 0x5a453289908de7) (w 0x4443e488010612 0x974005805300a2 0x118432d80a9062a 0x248c04e884e9247)) (q (w 0x1444e0484f8152 0x144a491c0530096 0x5b428f81c90706 0xa0c3bf817f066a) (w 0x29415082a50ada 0x248c00580a3013a 0x2afc054884f0b66 0x22c2230c4610cb6)))) (q (q (q (w 0x248c1b8477f87f6 0x196c230884f0b66 0x1baa054cabf0152 0xc54054815708e2) (w 0x1d944268ada88c3 0x1184054831508e3 0x196e3c4876088c3 0x11443a1837f1335)) (q (w 0x5b40e58b1c88a3 0x214412884510192 0x2c0ab865b01a6 0x11842f2814b0eca) (w 0x1d92064c3150152 0xc5405480c9109a 0x43c18a80a908e2 0x2a418a84610bca))) (q (q (w 0x43e34584988193 0x3245808b031661 0x259c0648a7b157e 0x2482054c0a9062a) (w 0x201405880870062 0x8e457f805900de 0x85c0da831e8063 0x9c21640b1842a)) (q (w 0x114600389488193 0x15ba230c1cf05e1 0x28fa238c25f07be 0x11f232dc0090232) (w 0x464240476186fe 0x87c3ce484d86fe 0xf74416479d8ee6 0x1d863b0887a909f)))))) (q (q (q (q (q (w 0x214643d838108f9 0x1a2c44c88431209 0x248651787989087 0x2d2491c4e712ad) (w 0x2d607a80fb0502 0x10b24a4c6b90db1 0x1baa4cbc021003a 0x53435d49c182ae)) (q (w 0x54c35b46cd8d9a 0x28fe15a8a06945f 0x1cae5b980b90e55 0x291619883330931) (w 0x24dc25983a3021d 0x18ee1ce863a821f 0x24de1ce83a31081 0x8f418d844502d9))) (q (q (w 0xc6e2dc863b0486 0x1116003809f114d 0x229e0aa80b916bd 0x1fcc321888702d9) (w 0x28be0a78a2e910f 0x1dda536c3bf0e0d 0x1ea40a14a7b868a 0x2afe11c8bcc9533)) (q (w 0x1832322c0d70c89 0x28bc3664adb8172 0x21640648ab68d9b 0x28be30c830e8193) (w 0x2b9636282af0dc5 0x1b14371855715b5 0xc7e12b831e8aaf 0x4a4096896905da)))) (q (q (q (w 0x1c660b3871895b7 0xc7e176831f05d5 0x19924ecc18f13b1 0x35c42c4b418ef6) (w 0xaca5bbc19116d3 0xace591898900a2 0x1de25c0c1bb0101 0x60c45e4b91868e)) (q (w 0xd1c0c784d6917b 0xd461ce83509727 0x2b32234c46902d9 0x34422e4b998172) (w 0x2e6e45b842f07f6 0x8425cfc2d31191 0x4b40454ba98372 0x8641798a549757))) (q (q (w 0xe5c3e94bb9861e 0x6045474bbb8746 0x5b411982110426 0x207452a4b2b9656) (w 0x189433882190c62 0x2ba41588157112a 0x1c7437b86e70e42 0x1efc17f8a54977b)) (q (w 0x9842d88b2b177a 0x2e0c2b688b104ae 0x12641fb840107f6 0x744522810f1776) (w 0x2cae272849b090e 0x1dfa42bc2b110ad 0x92c2ea477f87ee 0x1b40ab82070c3a))))) (q (q (q (q (w 0x1b9c39081770562 0x144c0e186f70e26 0x1dfc24c83a3072e 0x43c59586d7148a) (w 0x1b44d74bbd89ca 0x1b2430c81571787 0x15b412586f70dce 0x24dc24c83f70802)) (q (w 0x1b5c5de85b100ca 0x13940878a451656 0x95c0af8854977b 0x12641fb84010ada) (w 0x16e4569893700ca 0x2cac24d8bbd05fe 0x2ef6272810f148a 0x87c57481570c49))) (q (q (w 0x43c243871d0dee 0x2cac36b8bbd09ca 0x1b9c45386c8978b 0x2f4e0328bcd8e3a) (w 0x117400d815d0105 0x159c458891b1736 0xe941ce877f1086 0x6e17f89410ef6)) (q (w 0x129c05f844106e9 0x1e340a483af0786 0x81c30785d10ca2 0x3fc3ca81c3001a) (w 0x6c03682eb05d2 0x1b9c39083bf02ee 0x1dfc24c871d0e26 0x43c5de8a45090e)))) (q (q (q (w 0x2f1436b82ff09ca 0x1b5c5e98b2b0936 0x6e5958487177a 0x11740c2807902d9) (w 0x2b244e580c910b2 0xe5c23c851303aa 0x29143bf84990746 0x2e0a041c4e5021e)) (q (w 0x922064c3f70802 0x107c55b8859003e 0x16c44b4893708f2 0xe74522849b0106) (w 0x2e0c24c8397074a 0x139408780c9117e 0x2b74078408384ba 0xf7c04182ff123a))) (q (q (w 0x97406488bf1706 0x126c595810f0036 0x8645b5401b89ca 0xe5c1d1863b0a26) (w 0x1c4c373817716b6 0x150428784d9095e 0x1b5c1cb83a3073a 0x1b8a041c4991776)) (w 0x21220aec70d02ee 0x124c8b10ac2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(7,6937411062853300212682059015684176),(10,62871522110316105037971596),(13,9150679556780054995035),(24,596753294081258281509414183051),(26,53198934889711962890010758),(29,826975986097646090927729082438),(50,14966702233),(59,8707854107422429159561),(60,1094492919233421465),(62,8707655931444491026493),(63,1153027619626942617),(65,633898146565752146224578461878),(72,15906463915),(74,34457706651298199509360650),(76,122607827943471),(84,9150621010532305518713),(88,833264898855452814),(90,534854175943384603354314457224),(100,133605495578807),(111,12953510062),(116,9187564038827596390553),(117,31133049948863736691679246),(119,136901614207129),(120,846777897297789074),(131,15939572196787035045902),(133,3288653839),(135,1094503917571252442),(144,130872971774374953070362638),(145,1121524414548639913),(146,6715006686787539304462),(151,596752388752168830615831494825),(156,106115221528736),(159,26599578125317122549833743),(160,36572035410388215885144078),(174,8855473083357954695207),(178,222104838832168),(185,31131758528153741401669642),(186,1085496717779533997),(188,136343804387383),(202,16624574905800796888285198),(210,1288129554824822798),(243,98967926169768),(255,4206091864025759563782),(260,56826302747962746659504296),(272,1842034374364004401),(273,93696068076206599713513494),(274,8965923860924910084234),(291,132504104665241),(292,42540346786820020327253793228092793032),(300,1099011913835520147),(310,4317051551644913844230),(312,132506923147421),(313,113652751966364216383438932),(318,1292624905967648790),(341,1842038771873669164),(345,1094478075826249862),(353,1085473624679514269),(360,9445854495651665453209),(380,274748167525040156),(387,9445602256686251507869),(390,77380439906779054632001715),(394,136354341593271),(396,1094492919300546707),(397,616567590699987023428794720417),(399,1094478075289469082),(400,73450324183863695800156299),(407,220457719136328),(413,47833655017494),(424,995408228329308296),(436,128103306305670),(440,120406926246022),(444,127007620407462),(450,8634076146023963771018),(457,131945757810735),(460,129207784546474),(464,53199082463666751589662856),(468,132506118004889),(497,8966135553199758000274),(498,599233709365912283561411625098),(504,113652751966364216383176756),(508,134706416476340),(510,1288108114348269600),(511,8966176092743296925831),(525,14564253847),(530,1094502817254269082),(546,69521204589670402100715667),(548,16644243545),(552,73148203422956718444896391),(556,136354006221005),(560,97868280184971),(564,98967322075275),(566,11745468558),(567,1044962121572728967),(568,1094498968694874259),(570,77380440032896890051510454),(572,129206375235757),(582,50033148010510),(585,3431499767861029175324),(589,14832844956),(590,12987624852550708854816),(594,1022572930636017775533137494096),(607,184174372323360),(611,13208337187767973240879),(617,8117436690524915581076),(622,36573880323514957748928556),(623,1053937981860438171),(626,1917146),(632,13872496536164938293303),(645,1062978719373934731),(657,131957100593264),(658,16108069005),(660,9445818461907917865132),(663,133603280724122),(664,508966138500808736),(668,15906709713),(670,1157554312018534570),(677,126455515504777),(679,13208395741161340067878),(682,1288077325875019790),(683,22747295570864065900159205360663762297768324104206),(704,134704402981043),(718,1094495120471548039),(727,213862662881370),(734,213858702778378),(735,4464580488031405129753),(736,9445818461907917971632),(737,213308745809960),(738,526949196901974034),(739,222652312666118),(740,224851335921670),(741,224853617901608),(742,1508763056686546982),(743,34156139261156903793066016),(744,3514655),(745,3547439),(746,11179528585139546488846),(747,119859653206080),(748,3449113),(749,3514649),(750,3547417),(751,405339361438220303),(752,9445854494551616913577),(753,129207314784429),(754,12886179873),(755,1585333595462623264),(758,77380440028378443594170535),(759,396360749821411350),(760,216057524879400),(761,218256548134952),(762,220455571390504),(763,216059672625224),(764,128105185681579),(765,103365838422155),(766,3186983),(768,3350823),(769,3186987),(771,157233853964302),(774,1734183115005916004366),(776,999917878961037335),(778,75264524606063026254479529),(780,1116992773347090489),(781,1589801458478759958),(782,299601136580997818180438376462),(785,3547447),(786,508963938671919136),(787,136902151053469),(790,1360165705768886314),(792,3547457),(793,106115557130408),(794,1099011915513651410),(795,1085496717980950733),(796,222656742391880),(797,1153054010590732464),(798,1035943925054292115),(799,224306009833544),(801,122608499892377),(802,8191327264457543311495),(805,3383631),(807,3481935),(811,3209985700644520198170),(812,202317723697256),(813,8929224051203585425547),(815,3514711),(817,8523395679382683443335),(818,1053940181017772170),(822,134156727894199),(823,128657021845651),(825,224306613780509),(826,67405547493827958780666004),(828,2941263),(829,3481959),(837,133605831188693),(839,1085496717980573866),(840,2951812344557387202574),(841,8966117539351138853014),(843,3416435),(847,133605831123122),(849,1896081971361808440),(850,184170345349134),(853,333304857480085518),(854,9445818461907851018441),(855,15090724729618744713230),(856,9187573055923462799573),(857,140750441783453),(858,3247018808625516986390),(860,1116998270905163831),(862,117659959230487),(867,136353804386393),(870,105563586494497),(871,1747463181846544456),(872,106115221553309),(877,100953939833753197487767566),(880,9150620988537844391975),(884,1035945574924869696),(889,133605830647955),(893,1153027619291398297),(894,12147990675),(895,140750441783456),(896,1288077325338148889),(903,1585403418477559840),(906,10588894999310626013198),(908,9445818461907850756265),(913,183626025746502),(914,14832836817),(915,3383583),(916,2629919),(917,2398346975798601400345),(918,1121530463808970936),(919,981888084806434962),(920,1445681871819456526),(921,1085496168560468137),(922,2941215),(923,1292568830941724704),(924,9445854489604284416153),(925,3449209),(926,299615645461891771489036132384),(927,1117012018828288152),(928,1094503917638443206),(929,119311441690777),(930,3383599),(931,3088671),(932,3247018808627060539418),(933,4464634533977927385120),(934,4464621029224211546137),(935,4464634531778367258656),(936,13872496542763753201752),(937,157785824821280),(938,508955139558866966),(939,121510196510876),(940,100617059377294),(941,100617260703894),(942,9150666051479267770566),(943,119311240405195),(944,8634076146574324023435),(945,3547423),(946,12886147105),(947,4021867631414115401768),(948,129204361674894),(949,10335264811),(950,133603012305046),(951,828762948495417479),(952,999919528229552275),(953,11806425149669892284448),(954,1292559484488859662),(955,8191322754810400415879),(956,1044962120431952007),(957,133602676392070),(958,9187519004481060266153),(959,8486502194534135013576),(960,999917328803635350),(961,77380144830941365928329350),(962,1771099123350495248398),(963,2398346971950310670350),(964,12684861504),(965,106115288629401),(966,3514721),(967,4169378527561963135008),(968,3449143),(969,50033617797145),(970,10537361542),(971,3099395317540793450536),(972,1094495120471548102),(973,3481903),(974,34154552733070276633559054),(975,3383607),(976,36574286084320138514333728),(977,279794095952431733781381193750),(978,19647073926779507122053142),(979,1544765462205054998),(980,1292563883072208918),(981,3449175),(982,2810143),(983,1094503914349478027),(984,3383639),(985,2547999),(986,1292563332980850710),(987,1040432131183337622),(988,1117010367546597430),(989,2892119),(990,16711925953),(991,106114953126063),(992,106114953125934),(993,106114751733806),(994,213310893555784),(995,1153027619828416685),(996,12617924747),(997,2892079),(998,157240565030944),(999,8191340775807120760979),(1000,129204428857510),(1001,129758144315567),(1002,1094504467595583658),(1003,19647258394225192422604814),(1004,2892111),(1005,9445854496201421258924),(1006,1094503917571162290),(1007,136904834941030),(1008,1085494517078286505),(1009,2744607),(1010,121508719665298),(1011,3247018808625516978190),(1012,106114818744474),(1013,1044962119425318983),(1014,1040432130981970062),(1015,13208413754460270542886),(1016,2398328957551801188366),(1017,122608499925149),(1018,1771099121151471960078),(1019,77380403125894095123644584),(1020,1153027619828342937),(1021,101167351931027),(1022,9445818454760085913776),(1023,3481969),(1024,129206173802669),(1025,131957301846188),(1026,792727553399939208),(1027,8486484158686758821927),(1028,106114953126056),(1029,12416622746),(1030,1058458625931321514),(1031,10470228001),(1032,12617703571),(1033,136355885252797),(1034,164380478373928),(1035,1693419988129865753),(1036,977380085656101010),(1037,19647258394225192691040270),(1038,1441255788969918496),(1039,1004408832393674935),(1040,8191327264458147020871),(1041,13872496542762075086873),(1042,13208332681418425950255),(1043,129207784136843),(1044,129207784038539),(1045,19647258430258388293386262),(1046,999920078253867155),(1047,103915594293390),(1048,11437445227251558137903),(1049,1693488158186602552),(1050,1504258906229702670),(1051,1040455772226789511),(1052,1094495120404332698),(1053,3449191),(1054,999917328870465671),(1055,8191349782456284315798),(1056,77380403125894095123906760),(1058,1121529364297220297),(1059,96718234826095207838384153),(1060,77380440032895240448442568),(1061,1982682),(1062,999920078253826187),(1063,999920078253908115),(1064,8191345281055680200843),(1065,1153027619627073696),(1066,633900260636220797006654996632),(1067,1042418959786412277015595376678),(1068,133602945056918),(1069,133602945089690),(1070,106114483306650),(1071,116561924137097),(1072,119311374540934),(1073,7674638251220114931847),(1074,8966135555399117086874),(1075,1585317652208025625),(1076,1153058410180837545),(1077,1292581477406097430),(1078,1153058409979478189),(1079,129204428857483),(1080,50033684881430),(1081,999919527894032538),(1082,1288077324331466777),(1083,133605831098551),(1084,1080949128625913878),(1085,8634076146574324023500),(1086,2066283061724913516558),(1087,130307833176236),(1088,1085497268139204777),(1089,9445854494553160679600),(1090,3247018814125625311254),(1091,1153044113106641049),(1092,62480206806862360130151595710674632729),(1093,128656552321195),(1094,16443154602),(1095,396360749821411342),(1096,47833453641753),(1097,7933050323380293140618),(1098,193521630543904),(1099,157787502641184),(1100,1117026313418997970),(1101,396360752640344096),(1102,1292563883072307222),(1103,1085497818096238760),(1104,1085494518957400233),(1105,193522167259168),(1106,1094498966547374234),(1107,508957339119116313),(1108,100616656593031),(1109,72543076349276516007379080),(1110,6789122479188201341063),(1111,1094503914081181830),(1112,8486502191785355919560),(1113,120406926311558),(1114,1153027619828400281),(1115,999917878962176135),(1116,1396163716999209010),(1117,9187582057624823865558),(1118,1121523314097250473),(1119,74962440756647601322213550),(1120,8486331036855090659496),(1121,1288077325875019802),(1122,824256049930616982),(1123,1067458677488115868),(1124,869295894964707481),(1125,116010826260627),(1126,9445854489055267061929),(1127,1040455771153162409),(1128,1121529913046130869),(1129,8966176093294126874824),(1130,1044962122311319752),(1131,1121530463808970968),(1132,183626025746446),(1133,633900564675690833456655655079),(1134,3394597274163891191830),(1135,8670969634721743126733),(1136,4464634540574997348384),(1137,1080990361923018823),(1138,136905506832565),(1139,396360752371597326),(1140,999919527894007947),(1141,47834125090841),(1142,1062978719844090060),(1143,1504264404861640778),(1144,98416425255046),(1145,16712081630),(1146,1121528814205984976),(1147,1049460773398061206),(1148,1099011909875818634),(1149,936845488912662543),(1150,136355885326525),(1151,36271648864101102147436584),(1152,100616455241785),(1153,111233498888057286883606542),(1154,1080993118353596618),(1155,8966198612941531087050),(1156,8966117539901095993546),(1157,1540278906819895321),(1158,792729753094414482),(1159,36271907132035531643879464),(1160,33853797224871843798024232),(1161,5821685454393598548673618205999129),(1162,132504104575136),(1163,9187564043226314358984),(1164,833266547921584281),(1165,999917328870269063),(1167,1121523315976626377),(1168,73450766923757856256327884),(1169,9187564043226314383574),(1170,132506722107585),(1171,9150679564477508780242),(1172,1094504467595583690),(1173,183624683593798),(1174,846853145309220565352855535686),(1175,3394597262067920994336),(1176,1058467972988493963),(1177,8560118009301034123417),(1178,127008761258150),(1180,8523395679932774531207),(1181,1089971176791556242),(1182,414375148330893334),(1183,11437508310082001494038),(1184,129205234016395),(1185,73148203431966121018425546),(1186,1080993118353457354),(1187,129205569691802),(1188,9150449851754151936057),(1189,133603012305062),(1190,121510733349021),(1191,8560329705972183711912),(1192,16174973137),(1193,136903762043084),(1194,8523395679932774801543),(1195,1044962122311344342),(1196,136903761952921),(1197,1121502421899804825),(1198,9445854495102983708888),(1199,9187568552323835470040),(1200,547234786332095281645961289864),(1201,1121523865061171353),(1202,1089974476131958954),(1203,105563519238177),(1205,1094475325906215047),(1206,134706416558269),(1207,9445854489604351516841),(1208,601711403312841325522302951578),(1209,133055806881931),(1210,119311374540951),(1211,14362542169),(1212,100615380738087),(1213,1117026313419038930),(1214,106114483200139),(1215,133605831172243),(1216,1153054011328954537),(1217,1288059731944095769),(1218,1067475172176052429),(1219,134705006960819),(1220,133603280740506),(1221,1058456974717698202),(1222,6494033124652764741768),(1223,1153027619828400301),(1224,8966153548904489402536),(1225,195166803951656),(1226,128104850071694),(1227,999917878961627271),(1228,6491118844266153468700924303376398),(1229,8191340768109532520602),(1230,130304208887976),(1231,121510599155912),(1232,127006881923177),(1233,1121529913046376658),(1234,1121529913046393045),(1235,133602072543379),(1236,10469253145),(1237,9445854489054595588249),(1238,9445854494553160745144),(1239,2066283061724913541134),(1240,1121523315305357481),(1241,77380440037399939721396404),(1242,129204093075590),(1243,4169432583403485921312),(1244,1117024664621359281),(1245,74962367014719950362837190),(1246,116009685147786),(1247,128655075008566),(1248,119859653066785),(1249,120409476645021),(1250,129204563075226),(1251,1094503917571096746),(1252,544986136809275417),(1253,118209782145162),(1254,1747432393037717551),(1255,1040455771018895529),(1256,1121531013698519208),(1257,12148097178),(1258,1153054011328954543),(1259,133605831155925),(1260,127005405601927),(1261,132502896590990),(1262,129205234163866),(1263,1094503917571219669),(1264,1044962122311000233),(1265,133603280724138),(1266,8670987648019666911370),(1267,1058470171877130378),(1268,396360752640032782),(1269,9445602257235738886297),(1270,106115557171383),(1271,8855504637700055998634),(1272,133603280502931),(1273,8597119583838906024076),(1274,1049465169229701263),(1275,136905506963637),(1276,1040428282691272873),(1277,1504264404861640718),(1278,100617327558790),(1279,13208332681419566800943),(1280,1288079523354746894),(1281,119857237680263),(1282,8191327264457341853834),(1283,571996609764109550677930729494),(1284,77380403125894095123636397),(1285,8523382168583801094294),(1286,864795044317855900),(1287,864795044317896860),(1288,824252201505603735),(1289,8486502191235264069775),(1290,8486502191235264069766),(1291,1896081971361939512),(1292,1094498968963571890),(1293,1094498968963571893),(1294,18438037404183536125165574),(1295,1089971177127100555),(1296,1040432681274695830),(1297,8523413684433464967302),(1298,1085495067505336496),(1299,74962256293718160435437736),(1300,8929093426470473384082),(1301,131957301944492),(1302,1040450824424702118),(1303,96723215973969593341804576),(1304,71032730830600308289519770),(1305,1080993118353178778),(1306,127008760782983),(1307,8523395679932774949014),(1308,999917328065019993),(1309,85222285721734),(1310,1040455769877831815),(1311,571996609764109550677863374870),(1312,1089992620221554834),(1313,14362288217),(1314,14832845001),(1315,4169432591650293104678),(1316,7674741847755574050951),(1317,3209985700644520198158),(1318,118209849516179),(1319,508955141370806286),(1320,19647110851798349490888718),(1321,1540279456911474743),(1322,103365905604778),(1323,103365905604781),(1324,8892118868581959295122),(1325,62871226962402128384057480),(1326,11946795162),(1327,1040455773099180166),(1328,1094503917571063974),(1329,1094503917638443174),(1330,12416622762),(1331,129205032837289),(1332,96218878525582),(1333,96768768491654),(1334,131956025802833),(1335,74961998034795331998515350),(1336,1094495120403939478),(1337,73450730043779953600913542),(1338,968374537145409671),(1339,136902151184556),(1340,14631010397),(1341,8191322754810601742471),(1342,1153027619828441248),(1343,6789163015433339715732),(1344,11812593803),(1345,1058470171877171338),(1346,129207784521903),(1347,101716571029674),(1348,869298644347904170),(1349,1121502421899878560),(1350,96768768680071),(1351,96217066496134),(1352,96768768532615),(1353,1040432681274704047),(1354,1085496717980590253),(1355,77380440032895240448180391),(1356,2066283055127843782678),(1357,16443154571),(1358,1121528814205984944),(1359,8228225256203448934566),(1360,1153054011327914033),(1361,1094503917571219657),(1362,1121523315976298665),(1363,6494015110253986824332),(1364,9150679559526484951190),(1365,1049453073729175692),(1366,129207784521867),(1367,747778653110495542407445430310),(1368,8966176089993846874246),(1369,8892398125847945208020),(1370,1117024664621293736),(1372,96768768655499),(1373,1153027619828392096),(1374,8634098642579275219111),(1375,1153054011261788335),(1376,136902150955161),(1377,134705946468527),(1378,131953609809974),(1379,918845935957803149),(1381,12953485489),(1382,157233317150742),(1383,193521630511136),(1384,508955141370929184),(1385,16175055041),(1386,1117027411990945981),(1387,1277985),(1388,1117026313418735794),(1389,8966113011559034003613),(1391,53802880862786068028850190),(1392,119860794843274),(1393,15435751495),(1394,8855256894083166642233),(1395,9150666051479267508390),(1396,136354877808745),(1397,1157554312287314059),(1398,1080993118353195178),(1399,70730536269184798213693594),(1400,9445818460804648018063),(1401,129205234172079),(1402,981870491076845706),(1403,1058442681200779430),(1404,1058470171944280203),(1405,1058446529491320979),(1406,126456722931745),(1407,132502896590987),(1408,16174669963),(1409,8670793969592901386374),(1410,17181663447),(1411,824255500577489065),(1412,100617327837352),(1413,1153027619828392109),(1414,9445602263833815408809),(1415,1121502422705234089),(1416,981896331814846620),(1417,1099011914909573335),(1418,1085468127255675049),(1419,224852074258438),(1420,999920078253801629),(1421,1058467972921311371),(1422,824252201572737178),(1423,129204361674887),(1424,106115154469041),(1425,133603280740522),(1426,896317493198766215),(1427,133603012305031),(1428,828762948294205575),(1430,11409006643),(1431,1121528814205919401),(1432,1982698),(1433,1540287703248683030),(1434,101167351849095),(1435,1153058407831904440),(1436,824254950485901447),(1437,851276548451647627),(1438,1080993118353236138),(1439,132502896558222),(1440,8966171557803494293638),(1441,1040432681274720431),(1442,1040432681274671254),(1443,1040437628540108969),(1444,986385087162826907),(1445,9445854495102983405748),(1446,1121498024323219628),(1447,136901614297260),(1448,1004423126850265222),(1449,1094495120404078731),(1450,5192913426426836602630814370693272),(1451,824254950418882710),(1452,869296445190471852),(1454,194066956681238),(1455,508957338582122518),(1456,183623408468015),(1457,1504258906229653551),(1458,1396163716999208998),(1459,1157558710065111223),(1460,1094492919233298567),(1462,77682450086326070702104711),(1463,11806425149670160719904),(1464,1085496717511073962),(1465,1441187618913443865),(1466,828762948294066311),(1467,1094501717473943687),(1468,118207768879242),(1469,16443170997),(1470,216198623187435542),(1471,6936809038262981484714),(1472,6826088033726422433932),(1473,134156727763127),(1474,1157543865919889555),(1475,792729753027199111),(1476,227056735043598),(1477,1094473127554310310),(1478,98967926202540),(1479,12081045679),(1480,1044962121572802695),(1481,1040455773166362759),(1482,1040432681274515591),(1483,1085494518957334697),(1484,1288059733152104473),(1486,1094496770007457939),(1487,869291496448434329),(1488,1040455773099180175),(1489,157233317150746),(1490,828762948562706567),(1491,132502896558219),(1492,1049434931854647462),(1493,66800826230520022209495176),(1494,15704973491),(1495,96768768655375),(1496,9445854495651665551541),(1497,227051298832398),(1498,11806997106822568337440),(1499,1121528814205984849),(1500,96720522695243806858944544),(1501,129207449002159),(1503,9445854468161995710624),(1504,1360184397399375886),(1505,2066283061725920231449),(1507,1062978718233125037),(1508,129206173704365),(1509,1612380482799722566),(1510,1080963976328347695),(1511,11806461178467179749408),(1512,779210707002671252),(1514,12684951709),(1516,95118091730990),(1518,864790096448290970),(1521,2398328957552807903254),(1524,15906218138),(1526,1917043),(1530,8670834501990755827866),(1531,1121528813870096557),(1533,11745435783),(1534,98967523311662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c3c681571129 0x14540e182018402 0x1e3a124c21f0492 0x9221bac159055e) (w 0x5dc1ba86c908a6 0x1c7437b87130dce 0xe8c00d84870106 0x12645dd86d7072e)) (q (w 0x1394522810f0efe 0x87c0bb82008107 0x1c7437b87130dce 0x20c2da85130386) (w 0x6c2438bbb0dae 0x1dfc24c83970746 0x1ef452284e5021e 0x29645e840838036))) (q (q (w 0x21a41308adb02da 0x100c20088e50ada 0x2eec24c895307ee 0x2d52100c5b103a2) (w 0xfdc20088e510d2 0x2394597816c8493 0x254c20984790746 0x2e43d24375933e)) (q (w 0x1b2410c815702ee 0x18ec37b87130dce 0x1b5c1ba82490932 0x291424d820100ca) (w 0x6c08780830b62 0x1004424420189ca 0x926522849912a6 0x1941bacbcd0dad)))) (q (q (q (w 0x121c10082491776 0x16c4272810f0036 0x2efc0b642018106 0x18ec23c831b0486) (w 0x4a4161431b872e 0x23943ed4129928e 0xc6c24c83f70802 0x2394121816c8587)) (q (w 0xb0c39284130ffa 0x4a617f85b10252 0x4a41248bbb06e9 0x20c2d882011582) (w 0x43c00d849b090e 0x1f2c44a408389ca 0x2c9c52689b4821f 0xe5c2898479169e))) (q (q (w 0x6c06484990746 0x6e385808309ca 0x1dea041c7a91599 0x2ee418940c99572) (w 0x1b0c2d686be8253 0x26240288b228403 0x9263948b6e80a3 0xa9453a80d50015)) (q (w 0x16d427389b28587 0x2994150431b8e5a 0x85a1bac16d1612 0x96c14d800b003a) (w 0xf0e00e8b38874b 0x1b5a201cb3b0bf5 0x84c36b44418162 0xc9413c863288bb))))) (q (q (q (q (w 0x15860138b248933 0x21a2319c06d0fcd 0x1eb4208463b8af2 0x1ea600f81988ca3) (w 0x84a3e5c17716f9 0x11423edc21113ea 0x16d44d64451803a 0x184630883b08ffb)) (q (w 0x235c3fe828307f1 0x247614182da9087 0x86449bca930dad 0xc445b7830f054e) (w 0x102c1e5837a92d3 0x18fc29984350a0a 0xecc1de83b909c6 0x5f4000833f0762))) (q (q (w 0x170c32486850bfa 0x193c10181dd0b96 0x9bc3d587ff0f36 0x1fc42f485eb0342) (w 0x2ec3808b7d0f0e 0x12e21dcc21f00da 0x27641088a5f0392 0x1740b143bd8456)) (q (w 0x122c25543cb810a 0xe541e3440b876e 0x10d63f188d8878f 0x51a282c1151639) (w 0x68450e46498eea 0x80c047803d0026 0x174c0a38145040a 0x220a009c26f0ec6)))) (q (q (q (w 0xf2c04446858b6a 0x13ac16389328797 0x7cc3424775830e 0x18f450a488391ea) (w 0x6ac47f463d800e 0xc4c009831091eb 0x25e410240138c62 0x18c42e9899891ff)) (q (w 0x25e61208b9e9267 0x239a1cfc39f0a25 0xd5c13948e7877e 0x1e445b242738c7e) (w 0xa0c05849998bd2 0x1bc236499f9706 0x96c04e82f0935b 0x96c17383e49367))) (q (q (w 0x27d605486f487cb 0x16562b685950b65 0xa8250ec12d0901 0x63426b4a458592) (w 0x18c036844094b3 0x21a40f4816c94eb 0x2592549c5a304fe 0x18644a44ab794ca)) (q (w 0x1a9635283ae9293 0x2b06287839511d9 0x12aa564c22d14ad 0x54c3d24adb890e) (w 0x54c39547a58172 0x23541ae84ce8e57 0xa1c13c856c86bb 0x16c41608b0c84f3)))))) (q (q (q (q (q (w 0x2354104832491ab 0x82617d85b11616 0x235615189750b4d 0x8dc52a8a890655) (w 0x13ac2a4497583a2 0xbf41148a549513 0x19422d4a55838e 0x167c48e85a695bb)) (q (w 0x2c365fb8ac8923b 0x87c3b9806d0e61 0x84c3d482108e63 0x66e00f819a8f53) (w 0x98a3d2c21f0f49 0x7440944b25814e 0x6a60d489108253 0x137e17584df05d1))) (q (q (w 0x1522488c37d1631 0x10dc31f4b1992a2 0x1a844444b2b8866 0x15442bb48898c52) (w 0x15de34e840907de 0x279a34ec1b503cd 0x7bc0b64b2f8966 0x85c02583a49673)) (q (w 0x12d443b43a58536 0x7444a5818d137a 0x16dc18a4b3b839e 0x7dc43f4b558b62) (w 0x2d6e11989f890ff 0x2dfa104c2bb0411 0x2c2c11481c705fa 0xd940424b6b8b62)))) (q (q (q (w 0xe121b2c33710be 0x19be00481170cde 0x22a5bfc487114d 0x4c338402d805a) (w 0x2e6e036821f112a 0x1da2528c2af14a1 0x2ee60e88213035a 0x2eee1578153135d)) (q (w 0xba407f81c30f09 0x13c5704bbd95be 0x2f160868132977f 0x3fc17982490289) (w 0x92610f8adf177a 0xa423d1c0b90f45 0xa825dec0b9055e 0x15525e6c2bd04a2))) (q (q (w 0x12125e8c0c70ca2 0x22a3abc4810eae 0xdac186408b8432 0x9745a584fb0666) (w 0x8b40b6430d84a2 0x94458a821117a7 0x2f6e20c8adc97af 0x2e941e1875903cd)) (q (w 0xa5c4fe8b3504a2 0x1d664018ac083cf 0xcaa401c1550d81 0x2c860a587651642) (w 0x1c0c3648ae30c65 0x79c36b863392ee 0xa5c06785b11642 0x1b025d2c9fd01ae))))) (q (q (q (q (w 0x1b0638286f90f26 0x1c7438183b90d91 0x139c36b80990516 0x2c845d284bb09aa) (w 0xa5c2c285b103ce 0x9406b80cf0536 0xee62d981e793fa 0x1b2437cc43b0ea9)) (q (w 0x16d438187650e3a 0x33c05b83b90b6e 0xf0a1dcc9fd01ae 0xee436b876907ca) (w 0xa5c59a829b04ba 0x212c0f389fd01ae 0xe6c56341e784ba 0xe7e1ca839e8773))) (q (q (w 0x36a1e1c2f305d9 0x2cc21f2c95312b2 0xc6c25b81cb0d1e 0x2d2c0f384f302da) (w 0x94414b85b504ba 0x83c118830c8f27 0x73c14b829b0fda 0x79c037879303ce)) (q (w 0xc941e547ed8dae 0x5b40328bc906d2 0xda60fe84ef0b66 0x14e41b48aab0619) (w 0x12c02980450a26 0x2d2c5d681d505da 0x79c002825104ba 0xc363c987ed052e)))) (q (q (q (w 0x17ac3ff85330e39 0x1c7410f86f686d3 0xdac5ed85b28797 0x25b42d185a107f6) (w 0x19425080da9557 0xf941fc85a2958f 0x14563884d08fe 0x560b1801487cb)) (q (w 0xb8c55583e51095 0x79c3f681fd061a 0x97412d8251052e 0x2b343f18b6085c7) (w 0xcd4428884a861b 0x16c412883f90b02 0x974171898703ce 0xfe6240884a87cb))) (q (q (w 0x10542d281231639 0x125c474865b092a 0x12c02783f91096 0xe7406980148247) (w 0x126c3ab865b0662 0x283c506816707f2 0xa5c12e83e50246 0x10c02785b70b62)) (q (w 0xb8c0f3804b05da 0x12dc5198b308087 0xfe608c884a8247 0x48e20d84d50246) (w 0x266c024837f1155 0x212c27b81bf0372 0xf1a1bfc5b1163a 0x39c0b1436786ce))))))) (q (q (q (q (q (q (w 0x15c1b38087010a 0xdfc5078a0d03ea 0x10c3c9825d05da 0xfe40f382e30b6e) (w 0x1692021c1e704ba 0xa5c12e80430246 0xf943c981e70536 0x10c0ea8b308087)) (q (w 0x28ca021c1e704ba 0xd202bc1d5104e 0x65a01ac00500b6 0x2d2a02dc2a30636) (w 0x2cc2043c2c909e6 0x944043816d1002 0x12c176804f04ba 0x58c01a40e7809a))) (q (q (w 0x11a40b680e7047e 0x21c02d82cb058a 0x94412e8043000a 0x2d3415140359602) (w 0x236a02dc04304a2 0x97402d8295168a 0x2fa4285405b8086 0x202043c1cb0232)) (q (w 0x21c42540e782c6 0x97401a805b1662 0x16e5b580de806b 0x9440b6822f160d) (w 0x16c40f82e101be 0x48e0e88510810f 0x16c1288b59010d 0x8240bf816c80b7)))) (q (q (q (w 0x65e408800a810f 0x16c43e3808701bd 0x5b202dc05b053e 0x37c16082bb16d6) (w 0x2c1400d405b80b6 0x115416d40878b62 0x21b42bc86b10e5a 0x79e0b3816b0b6a)) (q (w 0x18c036846d0dad 0x9461ab88f48413 0xa5e0d7880b02d9 0xa6e21d80bd081d) (w 0x102215dc0430545 0x9442c42e38792 0x7c4b5431b804e 0x26cc0f4881086af))) (q (q (w 0x216c0f4829686cf 0xf1e5d9862886ff 0xf1e1e3830f0ded 0xa84152837f1311) (w 0xb945a4437f84ba 0xfe621c875087cb 0x22ca124c06d0491 0x1b40094415822e)) (q (w 0xaee15d829e8837 0xa72171c33d05c5 0x11560678185058e 0x126e19b89530c89) (w 0x142e0c282c90575 0x153e3a884db0a9d 0x36a2c0c81901f5 0x2cc427280db87b6))))) (q (q (q (q (w 0x1ac656384808cb7 0x1d4631487271745 0x2c3c9c11909c9 0x1fb603682068fc7) (w 0x20663f6806d0ba9 0x65a40fc11509c9 0xd9c0eb405180a2 0x12d4005818d1366)) (q (w 0x65e59889bd10ee 0x53c1b3c06d0c19 0xbec18086f70da6 0x70c05b816f02da) (w 0x1b5c598805103d2 0x252c0c38197039e 0x21365988b270542 0x4b44a6845712c1))) (q (q (w 0xc2445f865b0d62 0x152c0f4800909ca 0x1a7c06f88a510ee 0x15442684b50ad6) (w 0xb944a58197039e 0x2cc41508b2700a2 0x37c3c9885a81bf 0x2c9c4a582a1032e)) (q (w 0x27b437b40df9662 0x21d43938629061e 0x1b4c38186c9029a 0x207c17980df054e) (w 0x3fc3f180d7019e 0x2cc4591885b1366 0x75c5c3816c829b 0x39a0cbc357000a)))) (q (q (q (w 0xc4c10c819703d6 0x2cc41ab82a70dee 0xc52073c6c91352 0x75a0cbc2c500b6) (w 0xc4c0b58219042a 0x18a40cb86f701ce 0x4544d488750e4e 0xa9c27287030d92)) (q (w 0x140a680df0532 0x33c06b8b3106ae 0x199200bc0ff002e 0xd5c00b880b0162) (w 0x37c14c8b31000a 0x2c61f080da802f 0x23f433280550905 0x18c0588b83133e))) (q (q (w 0xc3c3148727028e 0x139436486f702a6 0x5b416482c70582 0xbcc13f82e503d2) (w 0xa640a6801700a2 0x37c1538b31016e 0x28641658632802f 0x53c36b84b51552)) (q (w 0x2c37b818b0322 0x46408b81970da6 0x216406f84e5022a 0x5e598801706fe) (w 0x12a2058cb4300c9 0xb4c19140db890e 0x45456b40df8482 0x53627282eb01cf)))))) (q (q (q (q (q (w 0x5360a682ff15ad 0x5340cbc1570ded 0xa6600488f8829b 0x2422160c4a10f9d) (w 0x16dc5d842c58942 0xc56250884e85cb 0x37a22bc1cd0d1d 0x9143ba40df82c2)) (q (w 0x196e2da886c8a97 0x2942358c33114f5 0xb5430a477582a6 0x1dfe199877e8c2b) (w 0xe92222c0a70889 0xccc09743a585ce 0xc60ad8030825f 0x1b020adc1571735))) (q (q (w 0x74410946c19006 0x2a62c280a88f27 0xc8230ac1670c29 0xf1409743218012) (w 0xf1606a863c825f 0xc231ec5b912e9 0xd1c25a40318226 0x12841ed8a19085e)) (q (w 0x230c0a18703016e 0x1672089c14d1662 0x2b8c20847cf88a6 0x12d42b783c90fc7) (w 0x44c2f487ab1662 0x3fc08c81170016 0x5c37380c709ca 0x207e10c89d89007)))) (q (q (q (w 0x1f7c2da81e70a51 0x207c36b821f0796 0x5c10c88030976 0x139408c81170016) (w 0x1e120f3cb310dee 0x140e1b4850300da 0xcb41a9835b1259 0x2cac529432d89c6)) (q (w 0x5ec149824f012e 0x14dc1b485030722 0x12ec3fe871d065a 0x3fc22f8b310a9a) (w 0x46408b800b001a 0x1ffc2f487ab0f22 0xa9c06385850bd6 0x17d432a86170b96))) (q (q (w 0xbd42f886810bfe 0x454369831105ee 0x18a418982ad09ca 0x19ca196c6f70e4e) (w 0x1ad425485ef069e 0x172c401832d0862 0xc4c17b82f5055a 0x1c0c06381e70622)) (q (w 0x1b4c37b814d0f9e 0x1c9c3338629022a 0x5c38b86e70226 0x3fc08c81170016) (w 0x38a156cb3109ca 0x16741278431011a 0x79c2fa87030c2e 0xc4c0f082f5033e))))) (q (q (q (q (w 0x2dcc5de80b9051e 0x153415686c9055e 0x1b4c37b814d1662 0x17a43c885d9022a) (w 0x1b9c08987270c52 0x46408b800b002e 0x20ca046c4e501fe 0xf6c2ce856d0862)) (q (w 0x6a410f817a83cf 0x294c208843d097a 0x17fc12783f1012e 0x17d42f886170d32) (w 0x31c5b28657033e 0x78417a81e70e06 0x1c841588313061e 0x1e443d58629011a))) (q (q (w 0x44c2f487270e76 0x5c37b86d30dce 0x3fc0a68b310a9a 0x45c005800d022a) (w 0x290a046c4e50232 0x786390819f880e 0x12f40bd875509c1 0x19541e980970526)) (q (w 0x18e419786010d06 0x12a424883ed0ce6 0x162c2c781ab06a6 0x1ad41e4856d0ae2) (w 0x153439081e1081a 0x3422f814d1662 0x1c9c33387910e76 0x2c08985e90f56)))) (q (q (q (w 0x31c07f8119022e 0x25e27281150da6 0x68c1aa80ab0f2d 0x394071849107da) (w 0x76414d890b10ce 0xb5c53b86c912ee 0x10c456740ab880e 0x5b439989b10e3a)) (q (w 0x5342b788e5096a 0x13bc57140e59662 0xb942d3816d02f7 0xf2452984110862) (w 0x2ac072c7c701ca 0x1764063814d16ca 0x199c2f487ab0f22 0x45c00581130e4e))) (q (q (w 0x45436980ff0232 0x25c2db8b3109ca 0xa9c07240ab811a 0x2cc404b85b70156) (w 0x17a43d580c7011a 0x2c08987270cce 0x139407f8119022e 0x120c19a888a812f)) (q (w 0xbac17888fd15aa 0xbcc52187a08157 0xac417585710e42 0x2cc42b680ab0dee) (w 0x5c37384e5029a 0x290c52940e58e42 0x4413641a3880e 0xe45b288b90b1e)))))))) (q (q (q (q (q (q (q (w 0x7860e786d68023 0x3403481e78016 0x172434d8272849f 0x404247824f0b8e) (w 0x1bdc3f482f10da6 0x12b41c780110562 0x155401c819f0952 0x188c33386a11186)) (q (w 0x68c33087b10ec6 0x1c8407283c907c2 0x13940a68b310a9a 0x5c3738097080e) (w 0xf04123871c8023 0x1b4c2478b170c7e 0x1c8a072c38f0fd2 0x42c149410186e6))) (q (q (w 0x1bdc18882a903fe 0x12a425680e5033f 0xe40638b310a9a 0xbcc0a688c30aaa) (w 0x5c373809705d6 0xd6407041a3854e 0x219c256811f0ce6 0xabc3c486d3162e)) (q (w 0x1ec433381a30d92 0x53446180c7081a 0x5c373809705d6 0x2caa070c6230bba) (w 0x13dc58b83370712 0xbec4b186d302da 0xbc417581e90fd2 0x68e20389770862)))) (q (q (q (w 0xe4063854d033e 0xbac17988c30aaa 0x440a6862301c2 0x139459883d90792) (w 0x38600b86e7012e 0x1b5c0e78b870015 0x5ec2d385b50796 0xbc417581e902da)) (q (w 0xf2c36b417b8432 0x12d426485b5042a 0x15ec4fb85a30b4a 0x1bdc188821902f6) (w 0x294c20884310346 0x31c15380e10cc2 0x155403188c30022 0xf641f083c9029a))) (q (q (w 0xbac17984e51662 0x38600b86e7012e 0x12b20bdc1a30ded 0x38c36484a901ca) (w 0x199c45c81ff04d6 0x19843d885dd0c46 0x5b416a817b081a 0x38418786f705f6)) (q (w 0xe400880c70a9a 0xf240a688c30aaa 0xbcc2728b3107b2 0x25c17882eb03d2) (w 0x2a070c0170dce 0x2012072c66513b2 0x13940728055143a 0x266a0bdc2f105d6))))) (q (q (q (q (w 0x154272817b0066 0x116a019c2f101ca 0xcac1b281610662 0x2f742db82d51362) (w 0xbac0f4816d0066 0x12041fb8047009a 0xbc40728055090a 0x92437b403389ca)) (q (w 0x2a7438e803305f6 0x15436b848110fe 0x13940a680e5039e 0xbc41758011080e) (w 0xce00b86e7012e 0x15e42c9885f0381 0x16542d98abd02da 0x15bc472856d10e6))) (q (q (w 0x1c00483e11682 0x2cc400884e50066 0x25c17882eb03d2 0x852019c0170dce) (w 0x2af445e800b0042 0x2252023c1cf154a 0x294c58b84370ce6 0x1c9c3d8878d1186)) (q (w 0x1e1c314862f049e 0xf24369871d0622 0x2394180872d0dee 0x2cc413f857b05f6) (w 0x13610c82f3018e 0x53436b806d0c91 0x25c17881c3018e 0xcc10c80170dce)))) (q (q (q (w 0x7a40268b8c81cb 0x1341f08384809b 0x2cc401980e5039e 0xbac00884e5029a) (w 0x5c373809705e2 0x1b5c0bb83668067 0xbc40e180c7029a 0x1b9c04b80330e26)) (q (w 0x1d8c070404d802e 0x19843f140e18c62 0x73c005800d01c2 0x15bc1e483e1009a) (w 0x31c2728033096a 0x1b9c04b82f11662 0x27445494033802e 0xce45718431117a))) (q (q (w 0x7a4063841114a6 0x5b41188046809b 0x2cc42b788e5096a 0x384330804c808f) (w 0x3433280470792 0x445988005000e 0x25c17882eb03d2 0xcc2d880170dce)) (q (w 0x17a43d5890a808f 0x1b5c0328acd0d92 0xf241f0800b039e 0x13627280c71662) (w 0x1c9c241866701b5 0x194566805512ee 0x31c20386d70cca 0xcc023804d09ca)))))) (q (q (q (q (q (w 0x5c373809705e2 0x29d447340db829a 0x26ac2d3871d12ee 0xd2443083790d5a) (w 0x36c0c188bd0672 0x239425a816d09de 0x16c4023804d0ade 0xbac17881e90066)) (q (w 0x1b9c04b8407029a 0x465988011002e 0x16745c889b90429 0x45c005818f1236) (w 0x2b4c2db80ab0232 0xf6c2b684a10b66 0x2cc42728a19096a 0xbc402a86648067))) (q (q (w 0xcc2728b311072 0x1c8435c874a8067 0x2484218874312a6 0x21cc23f84870802) (w 0x1284373814d011a 0x15b42b88a19096a 0x4438184e507b6 0x1c82023cb31002e)) (q (w 0x1cec36488230f7a 0x10c421785e901a2 0x2c2ce83470226 0xcc07f8119022e) (w 0x15b425a8571008e 0x1c0c25083db1432 0x1b9c2728b310022 0x175c3774011802e)))) (q (q (q (w 0x11e21c874a8067 0x51a026c11908c1 0x86c0d44055886a 0x2cca04bc2b7011b) (w 0x42c5b240ab818e 0x38610c8bae81b7 0x16ca00bc25d002d 0x20d202dcb5500b6)) (q (w 0xc32072c33d0b9a 0x1284272410b867a 0x5364148bb88227 0x1f541098ab31679) (w 0x1d0400581d31052 0xf7c20e83d71726 0x2a0a0bdc6350966 0x2e5c0b6414d829a))) (q (q (w 0x15c541419f952a 0x73e29588ec8347 0x15020e9cb3d0425 0x147456085470bf2) (w 0x28bc11341e98732 0xbcc0e286030c26 0x209c04082ed0296 0x2cbc5df8049006e)) (q (w 0x8140e181db138e 0x194c31885d3040e 0x2a241da806d0762 0x5bc0d881ad0672) (w 0x13ac4508a630e82 0x19436b816d033a 0x16c4296819f0a3e 0x12844768501134a))))) (q (q (q (q (w 0x15c1c1419f866a 0xcd4250819f120e 0x84e02b89e6833f 0x1284476852b03da) (w 0x97434f41ed866a 0x52c09b86cc844f 0x1b443e86e6849f 0x1afc05c86dc84d7)) (q (w 0x1b2405c86e684db 0xb9c127826b04e7 0xbb2127c9490496 0x1d2a156c9e7104e) (w 0x134c53c87210892 0xca4192814b054e 0xab4173824f0486 0x53436b80650b62))) (q (q (w 0x93e476851f02da 0x141a580d90855 0x19412782e113ce 0x147c0b68227029a) (w 0x23b40cf844503da 0xcd419980870942 0x15c44d2869f13ae 0x67e1eb8569080a)) (q (w 0x1c8436488170dcd 0x203c17f885483db 0x1392113c14b0eca 0x13920cfc4a1033e) (w 0x160c20e8a2302f6 0x9740cf84a11132 0x27840dc80c8849f 0x165c21540c98306)))) (q (q (q (w 0x15942d142ad8ad2 0x295416d82ad0826 0x5b42d884cf1446 0x98412e80d90efa) (w 0x189410f8032855b 0x203c36b852314f2 0xcc565898e8067 0x139c26585990806)) (q (w 0x2472019c5b109b2 0x15a4019894f14aa 0x2ac41568417083a 0x5b43bd833708d2) (w 0x16c4127877d123e 0xce12e819f0942 0x5b403289ad0ef5 0xcc03280c90066))) (q (q (w 0x92c3da8acc8067 0x4ea064c0b902aa 0x93e07f805d0606 0x32626b816f0191) (w 0x81c0e18b2f137d 0xab636e85eb0f36 0x28040a2824f0d95 0x32436e8209055a)) (q (w 0x97404384a102aa 0x512064c4d702de 0x4ec09e80ff0296 0x1ada104c30300ba) (w 0x826104880f1402 0x70c59785ad0d85 0x8242f5879b040e 0x21c06486bf00da))))))) (q (q (q (q (q (q (w 0x9840cf80b3000a 0x135c0b7818902da 0x2e4c03286d7068e 0x2cba019c4a10066) (w 0x29742728827039a 0x133c26b81b302da 0x1284019856f083a 0x52c09a880e8067)) (q (w 0x279c4148a5a8193 0x7dc0f9899d064a 0xcc459b836f11da 0x1942d8816709f6) (w 0x1841d3850e826b 0x58c4f988050772 0x2d7a104c1b9037e 0x512082c10504da))) (q (q (w 0x155c3698105112e 0x1074005802900c6 0xb842b7841f07be 0x203c104832500ae) (w 0x1d6436b806514f2 0x2bb40e185970bda 0x4d40b681b9037e 0xcc2d884750b32)) (q (w 0x2a2c3b241058942 0x1ffc48142098296 0x2254333866b0c96 0x23b2127c2090aae) (w 0x18c042805f0a4a 0x189c1e58690855b 0x119440342f7877e 0x174c3b18207028a)))) (q (q (q (w 0x143c28c86590d2a 0x155c12782f706e6 0x6e40828209055a 0x1d640b681c3037e) (w 0x19436b813515da 0x166426c80330942 0x1ea2082c5b108ea 0x93e0b681358392)) (q (w 0x414156c4a10345 0xe9c1cd850e820b 0xcbe34e8b3c865b 0x1cc417b84630dd5) (w 0x1bda17bc71d14f2 0x128438e82f70f1e 0xcbc16a820911f6 0x70c3ac82a70376))) (q (q (w 0x59c0e7832d15da 0x58c01642098942 0x174c316402d864a 0x6b40db86710052) (w 0xb406484a90432 0xb9c059813b14f2 0x15bc13082e1115e 0x10c42098419082e)) (q (w 0x70c19682090b4e 0x59c5768759039e 0x67c04384a10b62 0xa615686d700ca) (w 0xb646c87d91129 0x32610981cd02d9 0xa625081050052 0x1274334873b03d9))))) (q (q (q (q (w 0x89c196813b14f2 0x73417380b3039e 0x68c4f382e100ca 0x2b6444c83df00ae) (w 0x21c25085b10052 0x142c0b64029833e 0x2c45f81cd020b 0x15c12e866d13ce)) (q (w 0x67c019802908e2 0x192014c2ad0942 0x11ac13640578346 0x1b45af8145005a) (w 0x127433887630e3a 0xb9c09d8a79101e 0x21c25082e104ba 0x73c434832d0dae))) (q (q (w 0x15ac2d88aed02da 0x128402b80b30826 0xab42b483df033e 0x322014c0290ae2) (w 0xa6250802902ce 0xcdc4a98345025d 0x23b428f816d033e 0x128401485b103d2)) (q (w 0xf7c130856e805b 0xd14209812e80af 0x2c01683371132 0x147c0b6819f00ae) (w 0x12842d881e911da 0x1074097402d8052 0x254c4b740c98826 0xcdc27a80c91132)))) (q (q (q (w 0x23b428f816d033e 0xa425085b103d2 0x67c06483368277 0x7a4476851f02da) (w 0x32601484a10b62 0x169c21581b50f05 0x364064889912a6 0x2419b84f50276)) (q (w 0x67c032802d000a 0x23b428f816d0066 0x128401485b103d2 0x23b428f816d029a) (w 0x128401485b103d2 0xb60d688c48053 0x1ea2014c0290225 0xce03281c70456))) (q (q (w 0x1bd2064c26703fd 0x2f0c35d413b82ae 0x1d34378414d8db2 0x67e37686f50d76) (w 0x68e0b6822b14ad 0x25240cf87510625 0x4f40a587f3036f 0xcc419a88410166)) (q (w 0x14c57083831622 0x8640f981f11792 0xbb407f84a10b62 0x6dc1c9814c8167) (w 0x147c3fb414d9292 0x2cc4c78227029a 0x68c03286d705ba 0x984125816d096a)))))) (q (q (q (q (q (w 0x16c4043802904ba 0x1392059c2ed01fe 0xa425080b30966 0xe540ba84fa8167) (w 0x16844a9844f101a 0x5362d882db0b46 0x151c289804515c1 0x5d611e851f03f6)) (q (w 0x114289839b0705 0x1acc588404583f2 0x3620dbc4a10b62 0x14e41b0842b10c6) (w 0x254c2cf884906de 0x6dc23c8bc90a26 0x12cc0a68175008a 0x9842b3816d0942))) (q (q (w 0x2cc17685b104ba 0xa42b181a300ca 0x73408940b38226 0x2ed2059c16d0166) (w 0x12740cf86710c62 0x13ea0a6c7f71292 0x112c227875f0a8e 0xb6c0a685a30b42)) (q (w 0x200412780650dae 0x29e42f281130966 0xbf41818a0f03ee 0x16c42b1825d0166) (w 0x2ce014816d0942 0x160c21584530029 0xcc419a856d0696 0x2b841c18af507be)))) (q (q (q (w 0x200450180530016 0x11417e830303de 0x12840e684b305d2 0xa40b680b314ba) (w 0xc2457940158226 0x7443ca89a6808b 0x2fec0058167008a 0x11600a823110de)) (q (w 0x223a059c44b0c75 0x1e34387414d8892 0xc3c136862f08ce 0xbb412582f304d6) (w 0x1b40a680ff05e2 0x25243b286d70942 0x20a0bac6f700ca 0x14240ba419f8172))) (q (q (w 0x1b820d1c5b10a86 0x17a404985c5142e 0x2b34135860d0436 0x1b40a6806d0c92) (w 0x1bdc0ba81c304e6 0x1944a487650dae 0x540ce81a309b2 0x24e02280290966)) (q (w 0x6cc0a6c1bd1295 0x1e540c28b6882eb 0x150c184850910b6 0x59c01485b102ea) (w 0x1424591419d802a 0x6740ba85b10a86 0x91401480150126 0x91400a4093802a))))) (q (q (q (q (w 0x5405984f31632 0x2c8a049c0930b62 0x542848245033a 0x6e42a040b38052) (w 0xba20bac5b10a8e 0x1c9c1258629103a 0x1bdc3b2814704d6 0x13cc139894900da)) (q (w 0x142402280650dae 0xed40ba80b30052 0xed44c080150126 0x24e00a85b10126) (w 0xf2c37387750d91 0x19436b806d0dee 0x2a7a022c093008a 0x2ce2d88869152e))) (q (q (w 0x291414f84190bd9 0x16c45a780b30ac6 0x2ce00a81670052 0x1ebc0ea80530a25) (w 0x15b42c183350a56 0x540b3841f1396 0x12cc04980450166 0x11400a875b0052)) (q (w 0x2162022c04504ba 0xa402284b5030e 0x53426a4093802a 0x61c04984230167) (w 0xa402284b5002a 0x2e41bb80548127 0x420a6c6f10d76 0x12d40c182311716)))) (q (q (q (w 0x5d60148015008a 0x1b64375814d0ddd 0x87c3ba8200829b 0x1b6c0098652833b) (w 0xefc10f819d0dba 0x148c2508765029a 0x19436b80450942 0x1b5c036809302ea)) (q (w 0x91438c409382ea 0xa425a80930b62 0x12d2022c015008a 0x5412185b10e32) (w 0x112049c0450052 0x18c5dc414d85fe 0x9cc56681470dae 0x112425486710ec6))) (q (q (w 0x24c0a6880f14f2 0x54022805b0c2a 0x2d74256414d8942 0x84436b844904e6) (w 0x22045128509076a 0xc940a581af037a 0x90c2d8814d0652 0xa400a86150126)) (q (w 0x54321804500b6 0x190c00a4093808a 0x1f4436b414d808a 0xc9417f8a79114e) (w 0x59c2f685a70372 0x18c303417585aa 0x1b5c3b1822f0f26 0x10c425687550ce2))))))))) (q (q (q (q (q (q (q (q (w 0x16c13686dd02ea 0x1d320cec6bf02aa 0x67438481a3856a 0x1c1c53686bf02aa) (w 0x67602d86dd0e0a 0x1b4c36b8789161d 0x5d421888710eaa 0x2e40aa81a30e42)) (q (w 0x1b9c38e86c90e26 0xc2c25085b1033a 0x11402d814d0126 0xa408984b3002a) (w 0xa62bd8720802b 0x2e4438815f0da5 0x114c13c86c9064e 0x1c2c37384310826))) (q (q (w 0x12842d882e5059e 0x5dc36b4045802a 0x12cc0e88a990e26 0xbac2b582e901fe) (w 0x2e4272825705f6 0x214a049c155056a 0x1b240328161046a 0x1c842d886e70126)) (q (w 0x11600a84a1008a 0xad43a5815f14f1 0x52c0b086c90892 0xa1c01486e7064e) (w 0x1142b8857b0506 0xa600a84a10b62 0x1d0a022cac309c9 0xa1433a407780ee)))) (q (q (q (w 0xe1c03b409384fe 0x74407b80f30a4e 0xa2454d888d16f2 0x5ac04384a10506) (w 0x1de0328239002a 0x15b41ef80930e5d 0x54250825700ee 0x9fc14280f880ef)) (q (w 0x104c20f83df0e5e 0x5425082570ada 0x128403b807b008a 0x1ea203bc065002a) (w 0x540b4817b03a2 0x96203bc07700ca 0x139203dc01507be 0x19402284a100ee))) (q (q (w 0xbaa022c0150942 0x4a417986d70f9a 0x19c43188763061e 0x112412b84a90dee) (w 0xa44a485e5002a 0x13942508a79008a 0x9fc2d140458942 0x95c472872f0826)) (q (w 0x16c4022857b00f6 0x1b9a022c0150942 0xffc03bc71302ee 0x17ac3cd820702de) (w 0x1b5c3b2806d028a 0x70c0e8800b00ca 0xbac17480ff021a 0xa400a83010f92))))) (q (q (q (q (w 0x5412b8011008a 0x1b5c40c80988053 0xdd415981c30316 0x1e43b2816b02d2) (w 0xa940b782a700b6 0x94c20f82a104fe 0x9fc39780150052 0x128420f83df0542)) (q (w 0x116014801504a6 0x15b4141831901e1 0xa4129804504f2 0x8cc5e94015802a) (w 0x11619e84088053 0x121203cc3bf0a6d 0x1fba03dc4811482 0x1b7a043c3b10cf2))) (q (q (w 0xefc3784093818e 0x3c611985e08133 0x3ce2bd88d108e9 0xe042148a3b08fd) (w 0x5416283db116e 0x3e626c8bca81ef 0x44e1d6838d0075 0x1034204833d0125)) (q (w 0x2b3c3dd80448127 0x2b60568bc4829b 0x3d20bac1c30a2d 0x222207ac0fb0502) (w 0xc6c1a4417b887e 0x2ce0c380b2833b 0x2c8a0d1c2cb1729 0x29ca0dbc1f503d6)))) (q (q (q (w 0x21120f8c007002a 0x88c20641f38a9a 0x420fcc7b10f3e 0x13020ffcb3104ae) (w 0x1eda100c1ab0342 0x1bca104c25f013a 0x113421442138966 0x24d2113c01507ae)) (q (w 0x541a18aa3140a 0x18dc0f4423d8966 0x12841ed891a83d3 0x9663bd89c4849f) (w 0xe8c29585091315 0x544254267920a 0xbec297426b8942 0x9e617d89e284db))) (q (q (w 0x9fe4ef8aa3066d 0x2cc40ff822502d9 0x2a043c9846d0022 0xa062cd82ba844b) (w 0x2c2200bc0171095 0xa1615182a5037a 0x1f2144c2bd0539 0x1f6189830f0432)) (q (w 0xf8c05280a106fd 0x1512050c25d10ee 0x1b5a052c39d0746 0x63c58f42ad9522) (w 0xb1654086d68567 0x22da16ec51f0a25 0x8c51e42e592f6 0x13440de8ae685ef)))))) (q (q (q (q (q (w 0xdbc0df84fe8633 0xc4c06d8554837f 0x36e31887630c46 0x22c2192c9ef0a21) (w 0x54199844b07ae 0x74c13c84b6865b 0x7443c982370f7e 0xcbe2db85a683a7)) (q (w 0x214c48a81bd02d9 0x67a0dec5b90656 0x2cf4579419f856a 0x181a195c1d1064a) (w 0xad444e434980da 0x1fa21a5c0b91306 0x10e4207434f822a 0x12fc1d74353867a))) (q (q (w 0x121423f8373090e 0x199c56d847c86ab 0x514352872706e6 0x243a1aac35501fe) (w 0x6ae0d5835b0b12 0xd66011801d0ed1 0x744532888d0b41 0xb2c150435b8b62)) (q (w 0x220c273835c86c3 0x7be0f78a8686bb 0xba21b2c53b0fb5 0x6341088b4303de) (w 0x6d41158b0883df 0xda60e8818d0422 0x96c1b48b35151d 0x7440f7818d0ed2)))) (q (q (q (w 0x2cc412dc05b0daa 0x5b4129801086d3 0x96c36a822b0462 0x42129c36900b6) (w 0x2ae44ec800b04be 0x63412d836904a6 0x1be2129c05b0daa 0x1c7a12dc6bb0eca)) (q (w 0x122c3e2425f94c2 0x286438f43698912 0x2d940d3820486df 0x1e6c2f4879102e2) (w 0x15bc38f41a78bd6 0xf24257855d06eb 0xca40de85c086ef 0xca6534816c837b))) (q (q (w 0xde60e889d31772 0x1c008877b1661 0x269c38f43838012 0x7c60f8871e870f) (w 0x15ac34f881313e1 0x2e821c6c2610de6 0x188c534829302de 0x13b4330816d15ba)) (q (w 0x10c44ab8a5309de 0x1bda1c7c0c70496 0x295417981971056 0x1c0c063824b063e) (w 0x5b412e86e7002a 0x1b221c9c1ff0022 0x197c485839300ca 0x233415388b90c42))))) (q (q (q (q (w 0x11dc1ec838f0b46 0x92c2d885690792 0x139437380150e06 0xe3e008825d03fe) (w 0x1e8c12d823b0931 0x253c2cc86c902aa 0x92c2d886d700ca 0x440b686e7018e)) (q (w 0x2c2c37b425b83fe 0x295416d43938b62 0x18c07f8a6885b7 0xe4c1578bbb0cae) (w 0x92c364815505b6 0xd7438e825b0dce 0xe3c2d888cd02da 0x97400a870303fe))) (q (q (w 0x9f42aa42db8022 0x9f606380631742 0x85c534818f1165 0x1bec0cb4393838e) (w 0x2e84105827d0296 0x1c7412d82db0726 0x16c4466816d06ba 0x5438182610496)) (q (w 0x9740ff84e50dce 0xe3c45d838f0022 0x65c2aa420b802a 0x96e1c98a5500c6) (w 0x1b5c03283490d91 0x13540d7816d04b6 0x174432f840f0672 0x1b9c06388b90c42)))) (q (q (q (w 0x1c0c008824b03fe 0x542d885a1054e 0x82c2b1825d04c2 0x1e20d7c4310022) (w 0x8442f582190ffe 0x1e638e81c704b6 0x19436481550ea9 0x1c7406380790dae)) (q (w 0x13bc273816d0dce 0x10c40d784d90992 0x974381826103fe 0x6be008820b002a) (w 0xe41f9811f0129 0x38c0a18a530952 0x1e340aa843b135e 0x1b242ed85d10cbe))) (q (q (w 0x1e445c80650c42 0x13240b686e7018e 0x167c43482a709b2 0x117c0d785a311ae) (w 0x92c0ff85b10a9a 0x5412e870304c2 0x1394008820b0ac6 0x52c545819680f3)) (q (w 0x8543b183fc812b 0x1d5456786d70ce2 0x1c400540e3818e 0x1b240328ab9042a) (w 0x1c7404a80e30876 0x47e0dc84f30366 0x1c7456680f10dad 0x1d8c44283b5077e))))))) (q (q (q (q (q (q (w 0x192078c40f0cc2 0x55404a86c9045e 0x47c2d34095832e 0x10c421d86c905b2) (w 0x9842d8809501e2 0x1e457186e7018e 0x54008825d0e06 0x1b24019816c812b)) (q (w 0x97438180950876 0x1e400881ff002a 0x18c19486d68067 0x3fc3b18555159a) (w 0xcc20787490cc2 0x7fc57186e7018e 0x4412e870300f2 0x256a019c095002a))) (q (q (w 0x55436480650f7e 0x7fc019814b032e 0x1d94183880e8067 0x8d44ad40798296) (w 0x249c2be8634812b 0x47e1168af681e3 0x3ca0d7c7d50e3d 0x16dc53e40f38966)) (q (w 0xf6c38f41b3859e 0x82e12b871e8373 0x1c7a117c56b0e3d 0x12cc38f42578ada) (w 0x9f63bd871e84b7 0x1c7a16dc54d0971 0x153413143078ace 0xca62a683e684c7)))) (q (q (q (w 0x1c7a1a4c3d70e3d 0xf8438f435d87b2 0xe4e2b2871e871f 0x1c7a12ec25d0e3d) (w 0x17b438f426184c2 0xe762a684b6872b 0x1c7a1d6c8650e3d 0x216438f43b19132)) (q (w 0xf063a0871e8773 0x257a1e9c68b0e3d 0x24a438f43d78a9a 0xf6e3cc871e87b3) (w 0x1c7a1efc54d1285 0x26ec38f43e19322 0xf9e50d871e87c7 0x28a21f8c9f70e3d))) (q (q (w 0x153450f43f38a9a 0xffe2a6895c87ef 0x1c7a200c54d12d9 0x234c38f440393e2) (w 0x10262ce871e880b 0x1c7a209cb130e3d 0x19b438f4417964e 0x1076591871e8833)) (q (w 0x1c7a20fc94b0e3d 0x2d4c38f44239706 0x10d63b6871e8857 0x1c7a21fcb6d0e3d) (w 0x29c438f4425884a 0x112e5b3871e888b 0x1c7a226c97f0e3d 0x271c38f42998532))))) (q (q (q (q (w 0x11865ce871e88b7 0x25ca232c9710e3d 0x153422844698a9a 0xc86190871e88a3) (w 0x1c7a00dc01b0e3d 0xc7c38f446d96ee 0x11c642b871e863f 0x1c7a23ac54d1085)) (q (w 0x153455b447790b6 0x12262a689648907 0x1c7a1dec54d0779 0x298c38f448b9676) (w 0x12464c4871e891f 0x1c7a1bfc37f0e3d 0x153449d405180a2 0x12762a6884a8933))) (q (q (w 0x1c7a259c7cf0e3d 0xc6c38f435786ae 0x12de4d1871e8637 0x1c7a03dc54d00f5) (w 0x3dc38f40b38166 0x5600a871e81ef 0x1c7a02bc0570e3d 0x67438f41b7836e)) (q (w 0x8f611e871e833b 0x1c7a136c26d0e3d 0x84c38f427984f2 0x9fe13f871e8427) (w 0x1c7a12cc2590e3d 0x89c38f44b98d26 0x826104871e844f 0x1c7a25ec54d1649)))) (q (q (q (w 0xcb438f42e585ca 0x286050871e865b 0x1c7a127c24f0e3d 0xe3438f44bf8fba) (w 0xb46168871e871b 0x1c7a019c0330e3d 0x3cc38f40f181e2 0x132e18382e881e7)) (q (w 0x6f62dc82370379 0x522269c1b90709 0x94429944e18f6a 0xefc44d42518a6a) (w 0x1c0421d875289c7 0x13de3c5832289eb 0x7cc276839d1289 0x96c19543ff87fe))) (q (q (w 0x140e2b8858c89f7 0x142e0b381c70f51 0x14463c5802b01f9 0x51a1afc35f1459) (w 0x1424117452390d6 0xfbc022450985ce 0xfbe3d883bf094a 0x98a252c3ed0089)) (q (w 0xbac09b827b0136 0x2e840e482da8137 0x6340b682150422 0x1f7c4ea871c826f) (w 0xd6c16d41c9876a 0x120c19142eb899e 0x248c0f9448380b6 0x77c0e244cf922e)))))) (q (q (q (q (q (w 0x149e52187208a4b 0x1ce2194c3290035 0x149c2c8452989e6 0xcd424b83288a5f) (w 0x2fb431b849c8653 0xcd41be83de892f 0xafc59482ba87bf 0x23f412b453382d6)) (q (w 0x14ee13584a28a73 0x42281c4d90a05 0x147c5e3454184ba 0x150c58a816c8a87) (w 0x85611982148a87 0x1d8c18980e1028d 0xdc458140e18c62 0x2382119c18b15f2))) (q (q (w 0xefc26d814d0aa2 0xdc62998104829b 0x512299c49f10f5 0x852084c0670212) (w 0x35c21642158306 0x73418d83710d8e 0x128a2a3c4310016 0xb8c12b44a3802a)) (q (w 0x5b433e82830cbe 0xa940b78185098a 0x1c0c19e86b5016e 0x284257825b0d82) (w 0x5c0e6841704ba 0x28624e805b0eca 0xb8e03682190f09 0x14242dd854d8a8a)))) (q (q (q (w 0x29bc39f82830b66 0x10bc0c283f502da 0x35c23682a5085a 0x1d9425185470142) (w 0x105c0e1825d01fe 0x127400583710636 0x5c0e886d7039a 0x22a448c40a180b6)) (q (w 0x2c0e684170142 0x2e0200bc49d002e 0x5b41ab8417036a 0x4ac18083030f2a) (w 0x5c050c41d024e 0x44408a810d093a 0x43639b8144802f 0xa8c18883a50785))) (q (q (w 0x1c9c1538629053e 0x18c10c8145021a 0x94c0e887690422 0x1c72093c18d03fa) (w 0x17ac327823911b2 0x8440318373028a 0x8cc0e88769150a 0x49c1ce849d17da)) (q (w 0x178c5ba412797da 0x1b2406b85610eee 0xa9c15882b90dce 0x5b42bf83368257) (w 0xe7427984570c6e 0x1ff40f985a30b4e 0x6d65f6849d0b6a 0x26f444984e909a9))))) (q (q (q (q (w 0xa0e45b83471272 0xf7450580cd0891 0xd0401d429f822e 0x17dc2f586410c9e) (w 0xefc22384430c0e 0x16ac1c484490fbe 0x1b2425d84070b52 0x1e4449f858c8077)) (q (w 0x13b422443018e76 0x1b5c036803b066e 0x1b9c1ac80d109aa 0x255449c83d5137a) (w 0x2c00688b7068e 0x10c45f6826b093a 0x2fb413385128077 0xfdc097819284cf))) (q (q (w 0x135424e8119000a 0x13a426a8a1109d2 0xcdc1a1842d04ce 0x24c428983d50746) (w 0x75408c83811636 0x2fb4135849d0076 0x229c36b403b8862 0x23c438e86c9138a)) (q (w 0x121c37383d7019a 0xf74160829f1416 0x1c0048117062a 0x10c45f6849d0076) (w 0x4be5bf86c88077 0x2c1be80d10902 0x12741ea83dd066e 0x18320c9c26b17da)))) (q (q (q (w 0x1bdc1f981c302aa 0x344364806d0f4a 0x2dc38e86e70016 0xc54066812e84cf) (w 0x5dc38e849d04ce 0x2fb41ce832b0dae 0x4be373803b0e26 0x99e218826b0851)) (q (w 0x121c56b810f040d 0x28c4240899b0386 0x10b41a2833706fa 0x1c74218826b00da) (w 0x1b5c0bb826707aa 0x1c4c5f6839d0656 0x2c24e86e70076 0x1274097826707ba))) (q (q (w 0x52c01580b4821f 0x1b4c4c181450d92 0x10b44cb8a48816b 0x86428a839f074e) (w 0x1e6c10382050386 0x2fb419a80b50bd6 0x5dc1ce843104d6 0xcda097c03b0e26)) (q (w 0x10a421683d5068a 0x1b4218826b025e 0xe7419586d7093a 0x1aaa097cbed0076) (w 0x11ec213833915ae 0x10c4135812f06e6 0x1b408b811501fe 0xec1ce832b0dae)))))))) (q (q (q (q (q (q (w 0xcba097c49d17da 0x20c26c8ae9054e 0x26a441d84c10dee 0x1b242f485590f4a) (w 0x2dc068814909c2 0x45c005806d025e 0x5dc08780ff022a 0x127438e832b0dae)) (q (w 0x1c4c1ce843117da 0x6d2087c6e70076 0x67c0418721054e 0x1b5c36481771352) (w 0x2fb405b835901a2 0x45401d87130862 0x2084355412f893a 0x70c28b837308f6))) (q (q (w 0x5142f5879b040e 0x52607f817700da 0x6d6542847b0851 0x6d436b8ad70291) (w 0x10c41358115025e 0x12745f686e70e26 0x12aa097c03b073a 0x9ac51c4149876e)) (q (w 0xcdc1ea8428836b 0xe7431b81b5068a 0x2fb413584310076 0x74424c41b5893a) (w 0xabc041420597da 0x1ef4224426782a6 0x34436482670dee 0x1b5c0bb81b5016e)))) (q (q (q (w 0x9ac005812f040a 0xec08786e70e26 0x1c8456b819e825f 0x99c37b87bd0fd2) (w 0x2dc066809f0d92 0x20fc24e811704d6 0x2fb431b871302ee 0xf7418a803b073a)) (q (w 0x109a0cfc49d04d6 0x2e141b280290f06 0x271409189d3013e 0xf740cf86d703a2) (w 0x43c0978007022e 0x10c41358bed093a 0x43e373803b073a 0x754097c1190931))) (q (q (w 0x2fb424e810f0012 0x67e57585b2821f 0x5b408282c70891 0xcdc405837d08f2) (w 0x22dc21683d50ac2 0x67c00580d70c8a 0xb0401d826b17da 0x41624e8431021e)) (q (w 0xa9c24b83cb0219 0x1b5c2b0833700da 0x22dc093842d07aa 0x2c0a780d70c8a) (w 0x3fc00b81190da6 0x16c16086f7020a 0x10c401d839d021e 0x2ed201dc26b093a))))) (q (q (q (q (w 0x16c37b83cb11fe 0x86c10e85ca820b 0x1cec2c7810d0aea 0x19cc09581450bd2) (w 0x23cc39088a30952 0x1e6c3148667020a 0x1b40a285eb0e4e 0x53c06b81270dae)) (q (w 0x45c08c86d30016 0x2fb424e80ff002e 0x16c37b803b04d6 0xbc40218720820b) (w 0x2c36481d50572 0x1bdc5f680d701a6 0xa9c526810500b6 0x734594800a81a7))) (q (q (w 0x4ac005410f83aa 0x144c47983810e42 0x28343eb81f70796 0x1bdc135849d0786) (w 0xbb40b782a100b6 0x293406982a3021e 0x49e0828bed054e 0x6140c3819f0015)) (q (w 0xa8c08781270a0a 0x12741538a4d01a6 0x24ba069c26b17da 0x24c44a0848705e6) (w 0x282a093c05b0dee 0x3561e283dd01aa 0xf544cd837d066d 0x2554331819106be)))) (q (q (q (w 0x124c1db83ae8257 0x272431485730c96 0xbb4179830f0f42 0x1c7401685450122) (w 0x23dc39e86c905be 0x1c841a686b10f02 0xdcc1be849b066e 0x47402d86f70b56)) (q (w 0x2c095871301ae 0x34c09381fd01aa 0x12745f6826b0076 0x1d2a0a7c1051016) (w 0x87417c872104ea 0x24cc10d849b061e 0xca425486710c62 0x47402d86f7090e))) (q (q (w 0x7f406a800b01ae 0xec0698127020a 0x12741ea8bed04d6 0x43c0c28504823b) (w 0x1dfc23f41858546 0x474240419f87aa 0x6140cf814f090a 0x35400580d70256)) (q (w 0x9ac5f6849d024e 0x34c0fe81050076 0xbb44638512823b 0x2943ab412797da) (w 0x1cc4142802d0e3a 0x49c0e181cd02da 0x2fb44058bdd052a 0x1274240805b0dee)))))) (q (q (q (q (w 0xa8c0878126814b 0x16c5f680a50542 0x15140cf8950814b 0x5b4142802d119e) (w 0x1c745ba880b052e 0x73428680910e62 0x29402d86f70386 0x34c08e800701ae)) (q (w 0x1274135810500da 0x22c40d402d97da 0x224c0b181c506da 0x10b421787770c0a) (w 0x40c19c83b50b8e 0x2b345b083af011e 0x18a4393864b028a 0x283418781d903ea))) (q (q (w 0xb417882ed0786 0x35c052837306fa 0x12740028007001a 0x1bdc13585a917da) (w 0x1b4c069810500b6 0x2a016c06d023a 0x49c178408b81aa 0xb404581d50702)) (q (w 0x9ac5f6849d023a 0x1b40fe810500b6 0xb602d86f702ae 0x12042a188011455) (w 0x7444e989dd0fa6 0x2c0c58b1e8117 0x1b5c57d808b0702 0x2fb424e8105005a)))) (q (q (w 0x20fc18a402d84d6 0x274c24c809f097a 0xdf4016826b05e2 0x2dca045cbed093a) (w 0x23e0a98b990e52 0x1cac38e8ad30ded 0x2b5c364806d149e 0x22dc3b487430dae)) (q (w 0xec135883d1236 0xdf41b9802d0dce 0x11ec0058bed093a 0x22c07f8115022e) (w 0x2fb424e838105e6 0x117 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,218254266155014),(7,6937411062853300212682059015684176),(8,1917106),(9,15975173128199684227086),(10,14967038066),(11,12282208411),(13,121510666362994),(20,132503232192687),(22,14429905011),(24,8892317028064202793099),(25,136904902959218),(26,1153058406086893707),(29,14429347929),(33,136901480046743),(34,1540287703315832914),(35,4464634533977860276256),(38,120408470053003),(40,846777345394131058),(42,508947441970757646),(43,124259243548786),(45,1581239),(50,14966702233),(59,126456051392551),(60,1153017723485356065),(61,67103463626397585247453299),(62,792352958149339777467081490464),(63,1153027619626942617),(65,2066283060076048810006),(67,36574175471417937675730958),(69,968385532999843955),(70,277330306866150151540777033775),(71,292766964819288089),(73,12618608874393092939858),(74,1121502421832695961),(75,2454448892348718271449158518186031),(76,131954280898624),(77,66497856874319423049252979),(80,824252200834523250),(84,1035949972367917177),(85,1540287703248683063),(86,6936696433977102327948),(88,8523400165938068603033),(89,1040440377856041074),(90,47524282374718861515769703985529962510),(100,4206114382023896416262),(106,67103463630890740856602771),(109,15975272216737939382304),(111,106115489931417),(112,130872677081342682534772758),(113,53198860891031297501618208),(114,3837386685927330725902),(115,14698111009),(116,9187564038827596390553),(117,31133049948863736691679246),(119,136901614207129),(120,9150643533480057020530),(121,9445854491254625575026),(122,7969808679346279465096),(123,8670960626972531286130),(124,1612416770911297606),(128,183632065863750),(131,15939572196787035045902),(132,157236269940747),(133,3800421133036833472534),(134,2398328957551801221134),(135,8670798477591716356242),(137,826975986208353579167042306118),(143,1085496714558021798),(144,130872971774374953070362638),(145,129758144512175),(146,6715006686787539304462),(148,11806974649298175066144),(151,8080493652885252431987),(154,71032878224385271357874344),(155,571992982433514145343633424499),(156,106115221528736),(157,136352327729185),(159,26599578125317122549833743),(160,36572035410388215885144078),(164,193520221134880),(166,36574249303442874379722784),(173,62128581517359),(174,8855473083357954695207),(178,222104838832168),(185,31131758528153741401669642),(186,129207784521771),(188,136343804387383),(189,8356986654850057351666474860937241),(201,35727282470368549516494811036295553071),(202,16624574905800796888285198),(203,1572897),(205,1035927981531652239),(206,963880284776226930),(209,1121523313090437255),(210,1288129554824822798),(211,10588822941716588077070),(212,33853797224871843798065196),(213,4132543599405718667321),(215,1062978720179241074),(217,136902151151776),(219,100616924930162),(220,120410953375858),(222,1085496166010183840),(223,136355549880457),(228,9445854458261290139729),(231,8855495625552462184620),(233,1058472369222705294),(240,11476754478),(243,94018043166766),(244,9445818462457271263412),(246,1693489811548209268),(247,1040432131183337642),(248,1035946121862733938),(249,1121528812863561843),(252,1022573837773095336522956595222),(255,1917109),(256,1612345298024603689),(260,8523220017003292156018),(261,12148170866),(265,1058472916428152946),(266,1085494515534733454),(272,1842034374364004401),(273,93696068076206599713513494),(274,11812593806),(275,968391028141899890),(279,134155586650226),(281,8670987648568080588967),(286,8671010164368401842290),(291,132504104665241),(292,801702860441378848),(295,986406525491798130),(296,7464223873909382567510261274902572),(297,127005874454574),(299,134154512908402),(300,8670757929249936556146),(301,129208120270962),(302,12282388594),(303,1058472919313989746),(304,12013690994),(305,819754100241612915),(309,1827031),(310,106115020046450),(312,132506923147421),(313,12215058455),(316,106115020177522),(318,98415552807026),(319,1058472920589369458),(320,1157562009069740198),(321,4888632709881555368296136372732039),(322,1049439330035351702),(324,6752323580377926148246),(332,134150553231474),(333,1540278906014588953),(341,1842038771873669164),(342,96767157788718),(345,129208119844999),(349,136901547188390),(353,7932924208295196278922),(354,11812298798),(360,9445854480805909438578),(365,15705333875),(366,1085496716369961130),(369,797162975386664986),(370,74961739744345654419316850),(373,616564265785057199026412576883),(379,127008760848519),(380,274748167525040156),(384,127243907144476693860114454),(387,124808731189362),(390,333304858486767638),(394,120960977658003),(396,9150666051479267647654),(397,109413688991858),(399,846772948488634482),(400,8080642274973436698738),(402,1080993118353334442),(405,131957167767727),(406,1121522765482598514),(413,47833655017494),(420,118211795902578),(421,4464359791306953932825),(423,120409476710557),(424,995408228329308296),(425,1540297599927115798),(426,8191340772499524943886),(427,100614911615090),(428,129204361552007),(429,9187537022178104352943),(430,120410819158130),(431,127008157278374),(432,1121496924475826326),(434,72846525437937515333279914),(435,211692274780995606),(436,213311497658440),(439,1017933926738837618),(442,124258908258418),(443,97863179329587),(444,129204361576590),(447,100615649935474),(449,1917075),(450,8634076146023963771018),(451,93468824330354),(454,136354609651826),(455,120410684416114),(457,134704335839346),(458,77380439906763660663775346),(460,129207784546474),(462,15436898419),(464,53199082463666751589662856),(468,132506118004889),(470,8338928240844812271730),(472,1117016966630621298),(476,100616455241842),(478,8523359628592948756595),(480,1058473471284658290),(483,7083819971070583324686),(485,131954280636463),(489,124259646742642),(491,9187564043225978830963),(492,1062978720179503218),(493,986407080079966322),(495,71032583247640519962632307),(496,8486331036854822174834),(497,74962256311735308865028210),(498,986392234055557275),(499,1017933926738862194),(503,1022573837736314447164596748375),(504,136904365744242),(507,819751349784764531),(508,13872496542763753201751),(510,1288108114348269600),(511,5192913423706938084037122984583283),(512,134705007009907),(513,103364428980338),(514,8671014676764995158130),(516,986407080079450226),(517,193520154026016),(521,1099002568590942322),(522,14698111110),(523,101167351783538),(524,134155586691186),(525,1950094376000938016),(527,101167352037490),(529,134154512949362),(530,1049459124130234482),(533,986406527370879090),(538,101167351906418),(543,77682154866361095603413106),(544,833264898251276334),(546,986406526230118514),(549,1157549361464795250),(550,124259511984242),(552,8191336271652905345139),(554,824256599686324359),(555,132506923581613),(556,136354006221005),(557,1058472919582457970),(558,96768432914478),(560,999920078253351026),(562,594282251440225659523716825202),(564,122060153118835),(567,1044962121572728967),(568,1042382087290659613793833115686),(570,9187564043225643245683),(571,100616723710066),(577,7121289985950265639027),(580,846776797584769139),(581,6789226074075668078706),(582,50033148010510),(583,1058473471284396146),(584,103366375194738),(585,3431499767861029175324),(587,132506319429747),(588,819748601005752435),(590,1785971),(593,14967062642),(594,12618036868312149450837),(601,9187464955233519591538),(603,1121520566325100658),(604,8191340775807120490610),(606,950359589014364275),(607,1058472920119394418),(611,13208337187767973240879),(613,1022433126507692146),(615,9187564043226314358899),(617,70730351788231059991249010),(622,36573880323514957748928556),(623,1053945678844510380),(624,2029367048981885141006),(625,508955141371117600),(626,1917146),(632,13872496536164938293303),(634,391857151200722969),(635,7121289985950399856793),(637,1080993118688764018),(641,1693488165703065656),(642,986388935117963421),(645,1035927981665935533),(648,65289115477109534427873415),(657,3247018815222586720270),(658,1342132619454013450),(659,16644751449),(660,77380440019370694583591065),(663,13873068553793035894840),(664,508966138500808736),(665,70730351788229414482444444),(668,9150580471538992431218),(669,1827034),(670,1157554312018534570),(672,15704973426),(677,1085494516071604377),(678,596758434119136580387752640538),(679,931039112868091517959456620582),(682,1288077325875019790),(699,123323051700608133906350132),(704,3732409073848838952774638649884808),(727,213862662881370),(734,213858702778378),(735,4464580488031405129753),(737,213308745809960),(740,224851335921670),(741,224853617901608),(743,34156139261156903793066016),(744,3514655),(745,3547439),(746,11179528585139546488846),(751,405339361438220303),(754,12886179873),(755,1585333595462623264),(759,396360749821411350),(761,218256548134952),(765,103365838422155),(766,3186983),(769,3186987),(771,157233853964302),(774,1734183115005916004366),(776,100953497265085985509793806),(780,1116992773347090489),(781,1589801458478759958),(782,299601136580997818180438376462),(785,3547447),(792,3547457),(793,1035945572240318496),(795,1085496717980950733),(796,222656742391880),(798,1085496715765997728),(799,224306009833544),(804,1771099123350495215630),(805,3383631),(807,3481935),(808,1292580927314640918),(811,3209985700644520198170),(812,202317723697256),(813,136905372631213),(818,1053940181017772170),(823,1053964373293645971),(825,224306613780509),(829,3481959),(834,1121528813870252208),(839,1085496717980573866),(843,3416435),(849,1896081971361808440),(850,360328654267564046),(855,15090724729618744713230),(856,999917328266371207),(862,117659959230487),(867,136353804386393),(871,1747463181846544456),(872,106115221553309),(884,1035945574924869696),(894,12147990675),(895,140750441783456),(906,10588894999310626013198),(913,183626025746502),(914,14832836817),(915,3383583),(916,2629919),(918,1121530463808970936),(922,2941215),(925,3449209),(929,119311441690777),(930,3383599),(931,3088671),(932,3247018808627060539418),(933,4464634533977927385120),(935,4464634531778367258656),(938,508955139558866966),(942,9150666051479267770566),(944,8634076146574324023435),(945,3547423),(946,12886147105),(947,4021867631414115401768),(948,129204361674894),(949,10335264811),(951,828762948495417479),(952,999919528229552275),(953,11806425149669892284448),(955,8191322754810400415879),(956,1044962120431952007),(962,1771099123350495248398),(963,2398346971950310670350),(964,12684861504),(965,106115288629401),(966,3514721),(968,3449143),(969,129204428857486),(970,10537361542),(973,3481903),(974,34154552733070276633559054),(979,1544765462205054998),(980,8486322025807343861928),(981,3449175),(982,2810143),(984,3383639),(985,2547999),(987,1040432131183337622),(988,1117010367546597430),(990,16711925953),(992,106114953125934),(993,106114751733806),(996,12617924747),(997,3800277003555106455574),(1001,129758144315567),(1005,8597218666330316988586),(1007,136904834941030),(1008,1085494517078286505),(1010,121508719665298),(1011,3247018808625516978190),(1012,106114818744474),(1013,1044962119425318983),(1014,166029410254886),(1016,2398328957551801188366),(1018,1771099121151471960078),(1020,1153027619828342937),(1021,101167351931027),(1023,3481969),(1028,106114953126056),(1029,12416622746),(1032,12617703571),(1033,136355885252797),(1034,164380478373928),(1041,13872496542762075086873),(1042,13208332681418425950255),(1043,129207784136843),(1046,999920078253867155),(1047,103915594293390),(1048,11437445227251558137903),(1050,1504258906229702670),(1051,1040455772226789511),(1053,3449191),(1054,999917328870465671),(1055,8191349782456284315798),(1059,96718234826095207838384153),(1070,106114483306650),(1079,129204428857483),(1081,999919527894032538),(1084,1080949128625913878),(1089,1121528813870252205),(1090,3247018814125625311254),(1091,1153044113106641049),(1094,16443154602),(1095,396360749821411342),(1096,47833453641753),(1098,193521630543904),(1101,396360752640344096),(1103,1085497818096238760),(1104,1085494518957400233),(1105,193522167259168),(1110,6789122479188201341063),(1113,120406926311558),(1114,1153027619828400281),(1115,999917878962176135),(1118,1121523314097250473),(1120,8486331036855090659496),(1121,1288077325875019802),(1124,869295894964707481),(1125,116010826260627),(1126,9445854489055267061929),(1130,633900564306638841349722792102),(1134,3394597274163891191830),(1135,8670969634721743126733),(1136,4464634540574997348384),(1137,1080990361923018823),(1139,508955141102370830),(1140,999919527894007947),(1141,47834125090841),(1142,1062978719844090060),(1143,1504264404861640778),(1144,98416425255046),(1145,16712081630),(1146,36271648864101102483046444),(1152,100616455241785),(1154,1080993118353596618),(1158,792729753094414482),(1160,8670969634721743085725),(1161,5821685454393598548673618205999129),(1162,132504104575136),(1165,999917328870269063),(1170,132506722107585),(1173,183624683593798),(1176,1058467972988493963),(1179,1040432681274703918),(1180,8523395679932774531207),(1182,414375148330893334),(1184,129205234016395),(1187,129205569691802),(1188,1116998272919207993),(1190,121510733349021),(1191,8560329705972183711912),(1192,16174973137),(1193,136903762043084),(1196,136903761952921),(1203,105563519238177),(1204,96722588789153246367678496),(1211,14362542169),(1212,106114214764697),(1214,106114483200139),(1217,1288059731944095769),(1218,1067475172176052429),(1222,6494033124652764741768),(1225,195166803951656),(1226,128104850071694),(1227,999917878961627271),(1228,1292580925569687590),(1232,127006881923177),(1236,10469253145),(1237,9445854489054595588249),(1241,100616723685523),(1242,129204093075590),(1243,4169432583403485921312),(1248,119859653066785),(1249,120409476645021),(1250,129204563075226),(1254,1747432393037717551),(1255,1040455771018895529),(1257,12148097178),(1260,127005405601927),(1261,132502896590990),(1262,129205234163866),(1266,8670987648019666911370),(1268,396360752640032782),(1269,9445602257235738886297),(1274,74961887318285597900062784),(1276,1040428282691272873),(1277,1504264404861640718),(1278,100617327558790),(1279,13208332681419566800943),(1281,119857237680263),(1283,571996609764109550677930729494),(1284,77380403125894095123636397),(1285,8523382168583801094294),(1287,864795044317896860),(1289,8486502191235264069775),(1290,8486502191235264069766),(1296,1040432681274695830),(1297,8523413684433464967302),(1298,1085495067505336496),(1299,74962256293718160435437736),(1301,131957301944492),(1305,1080993118353178778),(1306,127008760782983),(1307,8523395679932774949014),(1311,571996609764109550677863374870),(1313,14362288217),(1315,4169432591650293104678),(1317,3209985700644520198158),(1322,12953444525),(1324,1040455772025577647),(1327,1040455773099180166),(1330,12416622762),(1331,129205032837289),(1333,96768768491654),(1335,74961998034795331998515350),(1340,14631010397),(1343,6789163015433339715732),(1345,1058470171877171338),(1347,101716571029674),(1350,96768768680071),(1354,1085496717980590253),(1360,1153054011327914033),(1363,6494015110253986824332),(1366,129207784521867),(1367,747778653110495542407445430310),(1370,1117024664621293736),(1373,1153027619828392096),(1375,1153054011261788335),(1376,1062978719844090065),(1378,131953609809974),(1380,132503769047213),(1382,157233317150742),(1383,193521630511136),(1384,508955141370929184),(1385,16175055041),(1387,1277985),(1391,53802880862786068028850190),(1393,15435751495),(1394,8855256894083166642233),(1396,136354877808745),(1397,1157554312287314059),(1399,70730536269184798213693594),(1400,9445818460804648018063),(1401,129205234172079),(1402,981870491076845706),(1406,126456722931745),(1407,132502896590987),(1412,100617327837352),(1414,1121528813869981869),(1418,1085468127255675049),(1419,224852074258438),(1421,1058467972921311371),(1430,11409006643),(1436,103915929870504),(1439,132502896558222),(1443,1040437628540108969),(1444,986385087162826907),(1447,136901614297260),(1448,1004423126850265222),(1451,824254950418882710),(1453,1085494515534741673),(1455,508957338582122518),(1456,183623408468015),(1457,1504258906229653551),(1458,1396163716999208998),(1463,11806425149670160719904),(1464,1085496717511073962),(1468,118207768879242),(1469,16443170997),(1470,216198623187435542),(1476,227056735043598),(1479,12081045679),(1481,1040455773166362759),(1484,1288059733152104473),(1487,869291496448434329),(1491,132502896558219),(1492,1049434931854647462),(1493,66800826230520022209495176),(1498,11806997106822568337440),(1499,1121528814205984849),(1500,129204361699470),(1501,292764215704494094),(1504,1360184397399375886),(1508,129206173704365),(1510,100617461899414),(1511,11806461178467179749408),(1512,3210102802481504583694),(1514,12684951709),(1515,8892154900677848809638),(1516,95118091730990),(1521,2398328957552807903254),(1526,1917043),(1530,8670834501990755827866),(1534,98967523311662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a42a9873b1045 0x1b45cc81410123 0x1b5c56b86c90e42 0x22dc3b4874312a6) (w 0x11ec005883d1236 0x9ac07f8115022e 0xdf401686e70076 0xbb424e8bed0702)) (q (w 0xb4097408b8116 0x1274135808b0ee2 0x23c5968bba814b 0xbf4244408f80da) (w 0x1bdc569852b02d6 0x1b241ac86d7011e 0xcdc1a286b1085a 0x29400588b707aa))) (q (q (w 0x2fb4289802d0dce 0x1274135808b0ee2 0x260c048834a811f 0x127407f81150da6) (w 0x1b2439084990123 0xec047874312a6 0x22c3b8802d0dce 0x2d22047c49d04d6)) (q (w 0x1b429a86d70432 0xefc335888f0ffe 0x120407f8ad7159e 0x2dc41d1871d1222) (w 0x2fb428985190076 0x23c24e826b0116 0x12a42a9861a8117 0xad405c81550e96)))) (q (q (q (w 0x1b2424084870076 0x12141ea83370d62 0x127413587710016 0x1b9c0458bed03aa) (w 0x56c38e408f805a 0xffc2db81f30dee 0xcdc0478721089e 0x121424083d5090e)) (q (w 0x127413581d10dae 0x1c72047c08b17da 0x23cc37b85e50492 0x2fb40e886d70b6e) (w 0x16cc173849d022a 0x296135808b011e 0x1ac445b83d5066d 0x1c8404886c90e86))) (q (q (w 0x1b9c01d808f014a 0x9ac3b8800b005a 0x22c5f681d5093a 0x1b244d48754811f) (w 0x1b5c01d80b701a2 0x9ac3b8800b03a2 0x22c5f681d5093a 0x1c5438940918e3a)) (q (w 0x1b40488939016a 0x1b5c0e1802d0dce 0x9ac3b8800b03a2 0x22c5f681d5093a) (w 0x454479808f066a 0x1204135849d01fe 0x143a048c26b093a 0x1c740c98939073a))))) (q (q (q (q (w 0x74436b802d0dce 0x2c45b84730662 0x2fb40ea849d0ee2 0x2441d1826b0116) (w 0x11d41ce4091811e 0x2c45b80910c6e 0x75424e826b0ee2 0x246047808b17da)) (q (w 0x211c317878d159d 0xec3de86f702b2 0x74436b802d0dce 0x24422986c917da) (w 0x9ac04588f30e3a 0x125c2a7871c8123 0x20ec39d84bb073a 0x146c1558688814b))) (q (q (w 0xefc32c853703c6 0x154c1468587016b 0xe2401686e70b52 0x182c3a2868d0f22) (w 0x34e04780910e42 0x92c567834f15ad 0x34421783c90abe 0x1d7425780d303da)) (q (w 0x1c4c1a38ad30e3a 0x2c016803b014a 0x75424e826b0ee2 0x23c198808b17da) (w 0x182434b80910e42 0x183c3c6860b0e76 0x1c7405a8590814b 0xd1c26a8ad309b2)))) (q (q (q (w 0x2940b781770e26 0x182c3a2873b0d1a 0xb4373803b0b52 0x1dc400581d10dae) (w 0x2fb40ea849d04d6 0x1c8404783890116 0x78c3b340a58122 0x238429889b70aea)) (q (w 0xd3c56b83bf0b52 0x13fc38e816904c6 0xd1c26a8ad309b2 0x5bc0b881770e26) (w 0x1b5c01686e70076 0x9ac3b8800b03a2 0x22c5f681d5093a 0x1c8404783890662))) (q (q (w 0x70c05287ed0122 0x22c5f681d10dae 0x182c2a986a2811f 0x1b415882070c3a) (w 0x70c01686e70076 0x2fb404581d10dae 0x23c37b80910e42 0x2f3c33982f8814b)) (q (w 0x172c0ab84a91146 0x86c275816d04ca 0x1e3403682030796 0x1aa435386310ba6) (w 0xd1c26a84d90b22 0x5bc0b881770e26 0x7340e1803b014a 0x1dc400581d10dae)))))) (q (q (q (q (q (w 0x2fb40ea849d04d6 0x23c37b82b10116 0x244390802d0dce 0x1c4c3a18282811f) (w 0x81c5cc81770d92 0x24603685d30ec6 0x5bc0bb84d70e25 0x2e43bb86c8814b)) (q (w 0xecc19c80a50c1a 0x2b4438e80910ca6 0xb4373803b04d6 0xdf41b981d50386) (w 0x74436b806d0a1a 0x2fb424e808f0116 0xac07a82628077 0x4543f4874301a2))) (q (q (w 0x55c56b86c90dee 0xb401d814b02aa 0x2fb424e808f06fa 0xce4052403b800e) (w 0x554036860d061a 0x2de441f40918172 0xc541ee80910d92 0x1b9c135803b0016)) (q (w 0x1b5c0ea81c3005a 0x14341be837303a2 0x2fb424e808f0116 0x1da45dc8198805b) (w 0x22e0b381348077 0xa4c5b280390191 0x1d8c31188c30aaa 0x61c46a84d4811f)))) (q (q (q (w 0x24627785b10592 0x7441ca8ba90b4d 0x2960b385b114ce 0x18c19c899509a9) (w 0x1d8c3d88555081e 0x31c0c186710cce 0x123c281822e816b 0x92c0b7801104b6)) (q (w 0x1e4439d828f0522 0x28c1a388b281a7 0x440dc8445085e 0x28da051c01509ca) (w 0x3d600a833704fe 0x182c39d858b0e41 0xf64560839b155e 0xf8c117851d0ae2))) (q (q (w 0x7340b683f10416 0x1411e8b930dae 0xf0426c8a350862 0x97c0c4801902de) (w 0x24e413f83990386 0xd1c21781b904b6 0xd242144019802a 0x5600a827f01ea)) (q (w 0x541cc80571369 0x22a00ac25b0032 0x3d603280330456 0x3d401980a502d9) (w 0x10c403285b105a2 0x3d621c84ac814b 0x252081c43b0959 0x3fc1bc409582c2))))) (q (q (q (q (w 0x1554461810580c6 0x8c1a3825e823b 0x9d40d440198032 0x55c37840238436) (w 0xc0c0e68488824f 0x96c0298a328257 0x134a097c1d508b6 0x1ca42aa41358942)) (q (w 0x3342144141979e 0x2860508476829f 0x14a20acc4a10971 0x117c24e415b8b6a) (w 0xd62d8803482c7 0x4aa0b8c15509e9 0x128406a412b82d6 0x31c32888c281ab))) (q (q (w 0x1ec41d5840e82d7 0x1c84489817b028e 0x1320bdc3b50176 0x1dbc3fd800b006a) (w 0x1bda01ac0650596 0x5540ab86c9012a 0x8640b78b7c809b 0x1c743ef868509aa)) (q (w 0x18cc1da8339067a 0x5540b887e70eaa 0x19403686c912ee 0x1c0c37380c70dae) (w 0x23c175816c830b 0xce419f8671016a 0x72458688eb0206 0x31c2d8871d0fbe)))) (q (q (q (w 0x23a05ac4bb009a 0x1d8c19f811d17da 0x2b3c1df867111d6 0x23e02680c7016a) (w 0x1ffc19c89a10a6d 0x38c33588eb0432 0x23aa05acacf077e 0x1f7c0e484d50672)) (q (w 0x12ec047816f016a 0x2e3a047c04d0b62 0x18c1bc822503fe 0x2b8c44887e701fe) (w 0x1c0c3648977011e 0x2fb4019408f809a 0x19843b1811d0067 0x1ea205ac0c7081e))) (q (q (w 0xcac0e8823901d2 0x10c4052839d17da 0x1b9c0268ae3016a 0x22341de816c814b) (w 0xa9c2d385a30992 0x26ac04a86f70252 0x13ec393862903a2 0x23c2d8832b023a)) (q (w 0x1c0c3738185009a 0x2c341ad816c816b 0x26ac01980b509ce 0x1b9c0c2808f0b62) (w 0x38e567871c816b 0x7443938b710cce 0xcc2508703023a 0x29405a843112b2))))))) (q (q (q (q (q (q (w 0x1b9c0c2804d011e 0x38a026c4a10e06 0x2d3c0708b0d0ce2 0x1bdc0c682bb054e) (w 0x414019408f80b6 0x23c57188910fce 0x1cb2019c7030176 0x220c5a7816d16f6)) (q (w 0xed438e86330122 0xcc36b81710eaa 0x1d9436489770176 0x1c0c026805b006a) (w 0x5ec38e40338942 0x2ec0b88755006b 0x16c436b80650d92 0x1360ab85270e06))) (q (q (w 0x2b8c338818d01c1 0x1bdc0ab88eb0206 0xd2047c0bb00b6 0x1b2415c808f077e) (w 0x55c39087030b62 0x15da01ac05b0dee 0x88426c8ae90fd6 0xc3c189859104ea)) (q (w 0x16c37b87210e9e 0xbcc2fd88f0811f 0x6344b48a210162 0x1cec04782a70ede) (w 0x18c433387b10cd2 0x55c1df8acf0ce2 0x1bdc02680350e06 0x1284019852700b6)))) (q (q (q (w 0xfe40a683ee811f 0x19a439d808f0e26 0x1c0c22f8acf0cce 0x128401985270e42) (w 0x23e02d86f702ae 0xf242b885510845 0x28240fb8ac88123 0x16c415382a11612)) (q (w 0xd45ab808f0e3a 0x16c37b804d0a4e 0x1722052c4a10066 0x18fc24986af00ce) (w 0x1d3c49583ed0776 0x30404880a5008e 0xd4c02280b7018a 0x117c393864b0f62))) (q (q (w 0x16c37b81570e42 0x2b8c38980330a4e 0x29aa023c4a10e06 0xa9c052876f0196) (w 0x8e42a484d90b22 0x199c35084ad076a 0xd40ab87210b62 0x149c02d86f7009a)) (q (w 0x1284047871d0066 0x2e9c0054047808e 0x972033c0cb019e 0x2d5c13b8029026e) (w 0x63403387b71442 0xd4047871d008e 0x149c02d86f7009a 0x1aa201ac4a10066))))) (q (q (q (q (w 0x281c27884c901c2 0x27642a48b5109b2 0x16c41da8239157e 0x128438180c70a4e) (w 0xd437382b102ae 0x34a023c0330e42 0x1d3c333866903f2 0xac4023804d895a)) (q (w 0xcc293872102ae 0x1c0c01a86e7018e 0x31c02640478942 0x2cfa026c7030dce) (w 0x1aa40b7876307fa 0x289426c85910b7e 0x55415a804d076a 0x1bdc11b83a90d92))) (q (q (w 0x149c3908703008e 0xd437384a10066 0x292c2ad80d2808f 0x55415a85e90a46) (w 0x19403686c90c0e 0x1bda032c0c70dae 0x55c56b86c9110e 0x22d2033c5b102aa)) (q (w 0xad437b86c9046a 0xefc02682a70562 0x16c403280470e3a 0xcc29387210e06) (w 0x19c01a86e70942 0x2cfc07c8548808f 0x155436b80630472 0x1d8c33d871d159a)))) (q (q (q (w 0x198432e83b5077e 0x1c4c5718353110a 0x1b9c0638067008e 0xcc3908527006a) (w 0xce2d884a10e06 0x5b201ac1b908fd 0x3fc08640478cb6 0x16bc4e6404d95be)) (q (w 0x46c187845f05ea 0x1c9c00b86290da6 0x16c37b80ff028a 0x33c319406580da) (w 0x1c032837f01ae 0x12d40548501000a 0x96c00840658976 0x16d439080650e26))) (q (q (w 0xa9c225804d0796 0x1b402d86f704ba 0x116c272404d8b62 0x2c054811900a6) (w 0x16d423b89b30e42 0x1fd430683cb0386 0x107c20b80b702de 0x1b402d804d086a)) (q (w 0x16c0cb404d8b62 0x16cc01984a280a7 0x18c1e3404d809a 0x2a1c17980ff105e) (w 0x1b5c0e882e9138a 0xa9c12e805b009a 0x70c1b340658a82 0x13602686d680cf)))))) (q (q (q (q (q (w 0x97420b80510541 0x8643c98010811f 0x12c39386290622 0x26cc07f800b0286) (w 0x2dc24582f308ee 0x97420b82a1011e 0x194026805b0dee 0x88c2c7404d80a6)) (q (w 0x121c1ef40658562 0x1c9c33384a917da 0x177a048c157080e 0x51c0a1806b162e) (w 0x55c19d863f0122 0xf3421889590712 0xf3c385803307a2 0xde44ed887880d7))) (q (q (w 0x1b436b8bed03a2 0x23cc38e409180c6 0x51c3938667159e 0x58c38580330122) (w 0x29636481530862 0x1ac0ab80910a45 0x27aa035c431014a 0x3f2048c5b90486)) (q (w 0xd52052c2d912b2 0x10ec3f340b1877e 0x8ac36b40b5867a 0x35e11c86d6818b) (w 0x42445185bd06d1 0x1b22070c5d10f1a 0xbfc57940e382aa 0x4cc13d87c881d3)))) (q (q (q (w 0x253a02cc30500b2 0x25e407140f984b6 0x4f4076899681fb 0x3b6135805d0016) (w 0xac358898d129a 0x2632081c26b0016 0x72c005802b08a2 0x46e17f826b0906)) (q (w 0xac4c6801b01d9 0x25f4464811b0016 0x25f4056810305fe 0xbfc166816d00ba) (w 0x3f40a580e31192 0x2b606888ac80bb 0x2b4005811100b1 0x52c40482cd015e))) (q (q (w 0x166071805d01fa 0x3f402c86fd02d9 0x544369805d0476 0x1763a1815880b3) (w 0x5640dc89850e85 0x5405140ad84d6 0x33606681f08147 0x65a076caff0dad)) (q (w 0x5bc107405980b2 0x40e16987f881fb 0xe001864706f5 0x1b5a04ac0950dad) (w 0x15c06c4111959a 0x4ce17381348237 0x1b5a09bc22d0dad 0x71c36b414d94aa))))) (q (q (q (q (w 0xce019853a82a7 0xdda0abc8bd0dad 0x5dc4ff82930496 0x5ee08e86d682c7) (w 0x61612587a70535 0x4420c4c3790dad 0x1942064111823a 0x19639d87910f56)) (q (w 0x1b5a08ec4fb0dad 0xd7425b4105820a 0x4a609486d68327 0x22a0ccc3c90a45) (w 0x142a045c05b0452 0x26642aa419f845a 0x12c42e486768353 0x1960638064836b))) (q (q (w 0x1c6a0e3ca590dad 0x5220e4c5e7112a 0x5942e586390ce6 0x3f436b414985ea) (w 0xefc09f88e681fb 0x193c477413f8872 0xcc3b0800a82cb 0x2c601980b083b3)) (q (w 0xa038c0710dad 0x20d41d9838b007e 0x23b4466889e8007 0x3cc12d81e904fe) (w 0x18440a3403f8b6a 0x199c32586710ec6 0x64423740f38066 0x7a6482848083c7)))) (q (q (q (w 0x121c218840903b1 0x7b60dc893d0bde 0x237a0f9c37316c1 0x116413f41f58066) (w 0x8160a58aba83f3 0x5b20f4c03303d1 0xb5c16a82cf00f2 0xcc5694079840a)) (q (w 0xa4c0648290840b 0x51c01c817700d2 0xe63b186230286 0x44a02ecb7100b9) (w 0x10cc1df8895067a 0xf740a74069886e 0xcc21640c98066 0x53e019842e8227))) (q (q (w 0x1212107c0330b65 0xcc23e421d8066 0x88e019847e8443 0xeb2114c03310e5) (w 0xcc45b422b8066 0x8be0198930845b 0x261211ac03311e5 0xcc41642398066)) (q (w 0x90e0198a12847b 0x285212fc03311d1 0xcc53742658066 0x9ae019838484cf) (w 0x2bba13ac0331635 0xcc23042778066 0x9fe019846484f7 0x2a2141c03308d1)))))))) (q (q (q (q (q (q (q (w 0xcc3b040a98066 0xa3e0198996851b 0x27d214ac0330d61 0xcc33742978066) (w 0xa8601987bc853f 0xb9203dc03300f5 0xcc1aa42ab8066 0xb0601985328573)) (q (w 0x1b5a019c0330069 0x74436b403582fe 0x62e0c586d682ff 0x1b5a0c7c18f0dad) (w 0x1de436b41818302 0x84610886d683a3 0x75a11bc2370dad 0x85c36b41d783fa))) (q (q (w 0x6360c686d6842f 0x1ca106c20d0dad 0x1bc36b407383fa 0x60e0c186d680df) (w 0x253a118c2310dad 0x7f41f042cd83fa 0xb563f086d6859f 0x1b5a16bc7d30dad)) (q (w 0x7f451142df87ee 0xbae4fc86d685cb 0x1b5a17ac90d0dad 0x2a5436b42f99506) (w 0xc3e3b486d6860b 0x1b5a189c9db0dad 0x10fc36b4315932a 0xcbe0fe88c08653)))) (q (q (q (w 0x1b5a19acb490dad 0x2c5436b433f944e 0xc8619086d68683 0x1b5a018c0310dad) (w 0xc7c36b434390de 0xd160fe8664863f 0x1b5a161c2c30dad 0x277436b43498fb6)) (q (w 0xd364e286d68697 0x1b5a1aac3bd0dad 0x48c36b435b8c7a 0x66e0fe819a8247) (w 0x1b5a14fc1fd053d 0xf9436b435d96b6 0xda65eb86d686cf 0x1b5a014c0290dad))) (q (q (w 0x96436b436d951a 0x82610486d684b3 0x1b5a195c32b0dad 0x2fd436b41d383a6) (w 0x89611286d686e3 0x1b5a1acc3590dad 0xacc36b436586ca 0x7be0f786d68567)) (q (w 0x137a08fc11f0dad 0x67c36b437783fa 0x6f60de86d6833f 0x1b5a119c2330dad) (w 0x7f406a4215842a 0xee01d86d681ab 0x3e21bccb470dad 0x22c36b40f983fa))))) (q (q (q (q (w 0x3a607486d68117 0x1c0a03cc0790dad 0x129400741fd80b2 0x1e3456784a703fa) (w 0x1a84353864b0f62 0x11c2007c4db0b22 0x10cc0d5437b89b6 0xe264f2845a870b)) (q (w 0xe560b784d9091d 0x6fc24781b10599 0xf2410e41bf84b6 0x11d41eb8220843b) (w 0xe6628c8250859b 0x1c0a064c4530191 0x6e405841c98392 0xe7e1ce832a8737))) (q (q (w 0x9641a6838104fd 0x1f0c10883350302 0x5fc0a6827902da 0x83a13fc39f0dee) (w 0x9fc18583a38b76 0x624038825884ff 0x5221d3caeb074b 0xc44100853503ca)) (q (w 0x20ec333868d0252 0x192c21984370c62 0x1c8c27186530c9a 0x132a0a4c33d077e) (w 0x14ac2e7823905e6 0x5fc16b8bc90a32 0x1c4a0f2c2190656 0xefc0f283730292)))) (q (q (q (w 0x1c7410c832b095e 0x1b4c00583290e06 0xe9c19a8115022e 0x83c37b8aeb02fe) (w 0x5261cf827f0542 0x5242f281150749 0xe7c150820f15d6 0x16dc03c414984fe)) (q (w 0xb7c25e826a80f3 0x2fb20f2c9d305e2 0xac437b42018292 0x4ce099836e8473) (w 0x1d2213fc23106d9 0x1c845718439027e 0x4fe38186e70e3a 0x12d410081e10266))) (q (q (w 0x18c18a42d78292 0xe4c0778bd10b4a 0x9ac36484310792 0x31c17388eb110a) (w 0x1c740088ae3077e 0xb5c1f8816d0dce 0x54c0f081330e06 0x3be1008149096a)) (q (w 0x6e402b82ab0015 0x3f603180fc8267 0x4cc2c183d30519 0x4ce1f384130372) (w 0xf6c0b683630149 0x254c19b8303025a 0x1406c87e50582 0x4d422280330452)))))) (q (q (q (q (q (w 0x7b2019c1b905da 0x12cc36480b9077e 0xcc07f811904fa 0xdbc1f381330326) (w 0x12d438e86e700ae 0x29607782010292 0x31c2aa80fd0525 0x1e2206cc6230ec6)) (q (w 0xbcc10c8a0f0622 0x366125863101b2 0x1c8c20883730439 0xbb406c86530cc2) (w 0x40411040d9818e 0x17ac1e484870c9e 0x3fc461816b127a 0x23ac364809501b2))) (q (q (w 0x4457183bf018e 0x1c0c09f86e70e3a 0x2560a480ef014a 0x1f0417084f70d91) (w 0x52c0ff801102aa 0x65c04a81530292 0x270c56b40a5812a 0x25604a80a5032e)) (q (w 0x254052cbed0a81 0xd415d40958292 0x2ac38840358592 0x1c0c04987b90872) (w 0x2ae0bf80108127 0x69206cc17f17d9 0xc7a077c6610ec6 0xb8406c827d04fe)))) (q (q (q (w 0x2ae0f080ab05ce 0xba417880d706cd 0xc240988baa81fb 0xd6c1b84101924a) (w 0x4044a88075092a 0x5b411e82110362 0x12644e980a70052 0xcd203ac1890696)) (q (w 0x3f403a810181ae 0x67c1ce812306ca 0x83a091c0ab012a 0xbd40c0825915d6) (w 0x984014816d0422 0x67c09180fd0416 0x79207ec0ab012a 0x3f405580950202))) (q (q (w 0xf2407780928203 0xc84027870304be 0x11740c080630016 0x984014816d0422) (w 0x3f408080110416 0x2ae04a819f0156 0xd341a4807504b1 0xc406b831300e2)) (q (w 0xd6c3b285e5022a 0x52c04a819f02fe 0x2c038822480eb 0x35c5f6826b071e) (w 0x1d942f281150062 0x2ac0a58075037a 0x8d404a4031812a 0xe7411940318062))))) (q (q (q (q (w 0x5fc1a6847706d2 0xd640c5829c80eb 0xba41848a650016 0x45c19a81371612) (w 0xd0428280750232 0x254052805b02fe 0x1d624e80318062 0x2563e18b9f0da5)) (q (w 0x2ae018817f09c9 0x8440c083430015 0x21743e0816d09ca 0x2ac4e983870062) (w 0xbe2055c3a300ea 0x199c0e440ef904e 0x1c9c04e81f114f2 0x1f0c0a282f501d2))) (q (q (w 0x22c0e9816d00c6 0xe8c0bf80ff04f2 0x139403a80ab0062 0x118c0b2409d8062) (w 0x31c1a988dd0cba 0x49c21c83bf067a 0x7f409d8afd1382 0x1b2404a816c8157)) (q (w 0x5fc045815504f2 0x544055849d09ca 0x22e018809d0dce 0x25607782df05f1) (w 0x27657a83590f29 0x199a013c027061d 0x62425580631712 0xefc07f846b08ce)))) (q (q (q (w 0x118c05b893c8157 0x18c18386a50486 0x44a074c189069a 0x1b22013c28f004e) (w 0x10c422985ef0172 0x7c4013800a81df 0x12c01d4027813a 0x3a40778027000a)) (q (w 0xcac38583bf0156 0xc424e86e70e3a 0x1a456740278116 0x225423188ee8077) (w 0x199c38e87130076 0x5ec2f587270c9e 0x140437380270e06 0x50c0828146804f))) (q (q (w 0xc401384e48077 0x22c03c8196804f 0xe7404a4027804e 0xd6c1a48af080d3) (w 0x5fc11b85b903a6 0x16f436784a880f3 0x424451840b01c2 0x18bc393878d0076)) (q (w 0x1bdc15881290c52 0x1e4373870b0e42 0x9c11a8031004e 0x1c43ca82588077) (w 0xec2f280ed0626 0xc40bf806900f2 0xc42724027804e 0xafc15d4027804e))))))) (q (q (q (q (q (q (w 0xd40a9820d02da 0x9c03a804c8063 0x85c0d6816c804f 0xd64e98bd908ba) (w 0xee11880c51611 0xb14108818b13f9 0xd3400840698076 0x82c1308bfc80eb)) (q (w 0x5b203ac07501b2 0xde44e98079829a 0xe8c03a808b804e 0x25611882ea80eb) (w 0x50437b409d82da 0x53c2f286e70e06 0x4ac08f8305099a 0x29c04f82f302da))) (q (q (w 0x274c24c808b00c6 0x1c840c4834d0696 0x364013807506ba 0xac40d4408b97da) (w 0xe3c29c827a814f 0x85401082d48157 0x9c170827d063e 0x22c0bf801103c2)) (q (w 0x3b413e40e180ea 0xbc40148211031e 0x1d404580e113a6 0xb9c0084029804e) (w 0xa203ac17f0052 0x127401382b3082a 0x63c03882168117 0x22e0458bec80e3)))) (q (q (q (w 0x842070c53f03a1 0x9e403c40e981ae 0x1d41d1802706f2 0x14f417a40798116) (w 0x9c107821304b6 0x3be19a84e481db 0xa403a808b01da 0x24da014c07901ae)) (q (w 0x63419f8319139e 0x84401d81ee80eb 0x1d40c682db02fe 0xa6201dc0270052) (w 0x67400583331026 0x5b422080b306ae 0x107c1dc84911016 0x63412e82c302a6))) (q (q (w 0x96c052407983c2 0x9c01480750076 0x941618a5e8077 0x13440e38b09050a) (w 0x54c0f082db1142 0xa401d818d02fe 0xec0c680e9004e 0xab2012c0270052)) (q (w 0x824005831b01c2 0xee40f781e100f2 0xec012820f04ba 0x960138029031a) (w 0xfec2d282a70249 0x2f541aa849f0992 0x9ac195809502da 0x8a450584010e06))))) (q (q (q (q (w 0x92c25e80630446 0xb7c1768035013e 0x944e9849905e2 0xa624e80d9004e) (w 0xa601484150939 0xa842f2812b0139 0x364038802917da 0x259a01dc027004a)) (q (w 0x36403880290542 0x3644e98027004a 0xe0c0f340298076 0x9fc0138029023a) (w 0x9f201dc15302da 0xec01a82f100de 0x55c59c406f8052 0x1bc0c780210422))) (q (q (w 0x9401d82ed006a 0x60c10b4021804e 0xba413e816d0096 0x3ba01ac0270612) (w 0xa843ca8035018a 0x84013811d004a 0x1c72010c0290076 0xd62f587ff0a6e)) (q (w 0x9c01d80710041 0x9c014811d03fe 0xa92010c025046a 0xafc220803100d2) (w 0x9c012818d0576 0x1d943c340298042 0x2dc02182ef05e6 0xb2c129805b0052)))) (q (q (q (w 0xc4108821900c6 0x63415d82bf0882 0xa60108027004a 0x16c3b280630219) (w 0x86416582a704a6 0xa407f80310422 0x9415d82bf0882 0x860138021031a)) (q (w 0x1c0c38e843915a1 0x961b9802d0e42 0x2b5c01281e90939 0x1fa4012c021073a) (w 0x2372013cbed04c6 0x1c0c36386bd15c6 0x121c0448265076a 0x204404d81bb097a))) (q (q (w 0x57c5cf86d10fd2 0x1c004807305fe 0x940e6816d0482 0xa845f68021004e) (w 0x241ce8a328013 0xb4c0b08a7e8013 0x260048bec804b 0x9e37388310e25)) (q (w 0x1a92014c3bf010d 0x1492018c041007a 0x1f2a01dc1df102a 0x1b9c1e58713018e) (w 0x24010802d0e06 0x56a004c009032e 0x193c41a403d85b2 0x1c82020c5550bd6)))))) (q (q (q (q (q (w 0xb438186f7014e 0x1fd2021c02100da 0x31c02084f31542 0x115c016870302da) (w 0x16d4010817717da 0x5dc102804300da 0x1b9c389839d0042 0x24436440418012)) (q (w 0x65c0a5815502da 0x245f684570082 0x31c0334009873a 0x5dc016870313a6) (w 0x1b9c01080090e26 0xbec40583268083 0x52c00481970b72 0x5dc52340438082))) (q (q (w 0x7a43898ae906e6 0xe740d9849d0e3a 0x7f40a58009032e 0x8402180410dce) (w 0x156c270400997da 0x5dc063806d17a2 0x1042020c6e715c6 0x104389404382c6)) (q (w 0x3fc010802d0e06 0x75428940418012 0x40e2404b8702 0x170c2fe860302fa) (w 0x19240d082b703ba 0x65be87f10f0e 0xc2031c2a10ded 0x1a1c01d851b0722)))) (q (q (q (w 0xaa40ee85f304a2 0xf2c3b98b6f0406 0x1c743ff879b0c52 0x15542f58727034e) (w 0xb438140318616 0x12ec2c280630062 0x2b3a018c0210a02 0x1c9c38e86670a4e)) (q (w 0xc401687030aaa 0x2edc1d740318082 0x1ac16683730a0e 0x15542f5864f093a) (w 0xb438184cf018e 0x1bda01dc2a10dee 0x232031c031040a 0x1fc4180843d049a))) (q (q (w 0x1c8415880651496 0x1c0c06385550bd2 0x14b425d8021005a 0xc402080630076) (w 0x1b9c5f6802100da 0xbb40fb8a2a8063 0x8bc08c81d50096 0x64414081e28077)) (q (w 0x45c06a4041841e 0x10601080410016 0x5c44fe81a30d91 0x8437b83bf0492) (w 0x1c0c38e803100b6 0x16c2dd803b0082 0xee24e8031041e 0x1b420d865313f5))))) (q (q (q (q (w 0x1c7437b83cb0e06 0xc402d80210e26 0xee5f6802d0076 0x16c37b4041846a) (w 0x162c04b858e8097 0x148c2f485510e76 0x18e036833b028e 0x18fc29787470d5d)) (q (w 0xcdc15183e9054e 0x151426c84e90992 0x27a41da83bb076e 0xb745b886d306e6) (w 0x73422b851f04e2 0x1b242a58bcd02da 0x86403180b70176 0x14b4025806d0976))) (q (q (w 0xb4521849d0e06 0x14ba031c7210042 0x151426c84c91202 0x5b422b851f047e) (w 0x1b241da854b179a 0x1aa405b80bb01ea 0x18c09080010ce2 0x1b425d828b0e42)) (q (w 0xb4381804b0a02 0xec0208bed0042 0x71410340018062 0x12e025803080c7) (w 0x19656687ad06a5 0x11415b83cd09b9 0x1cec3d5858f0b16 0x2d8c44d864d076e)))) (q (q (q (w 0x7c1444067867a 0x11541da808502da 0x5c173888f00c2 0x1403d851701fe) (w 0xac067849d000e 0x15443d58044800f 0xdcc5b180670c9a 0x1b410c821b000e)) (q (w 0xdcc0ba8784800f 0x106c3298b610006 0x1b2403280c1000e 0x1c0c521833d016a) (w 0x16ac24b8713005a 0x1b41ce84570a02 0x1c84054800d0042 0x4020803b0062))) (q (q (w 0x18a000cbed0096 0x86c4e681730c06 0xa5a001c5d30026 0xd7c288400780b6) (w 0x2bc12a800b02de 0x26c0b68195129a 0x37c095824b0386 0x270c17f811500da)) (q (w 0x1b4c14186c9069e 0x52c0aa81510dee 0x7f437380c700b2 0x3624e80210002) (w 0x3418581970001 0x52c37f816c801b 0x360068bec8027 0x400680e70011))))))))) (q (q (q (q (q (q (q (w 0x14c0004009893a 0xb2c15d40018012 0x3619e80428013 0x6412d811b0029) (w 0x2e40bb8082802f 0x7e35d86d90dda 0xdfa016c21f17c5 0x2b340a280b701fe)) (q (w 0x8403680010042 0x1aec04c81708063 0x1c7435e802c8077 0x1ffc1cc81ae805b) (w 0x17ac0e181dd04de 0x1b456686490f0e 0x8410f84bb0002 0xec0168ae50083))) (q (q (w 0x5c35e87030042 0x161411a87650002 0x1c0c016803a808b 0x34c2f4402d8eca) (w 0x436c86f50222 0x5b427584048077 0x115c1d880f10666 0x1b4291404b84b6)) (q (w 0x1b1c016804b0792 0x843b280451292 0x400b86bd0e06 0x1c6c06986e2805b) (w 0x2b343f885e9043e 0xec000802100da 0x1b403b879c8077 0x1d94010802d003e)))) (q (q (q (w 0xabc373401f8e3a 0x7e00f86f70d92 0x1b9c04181770e25 0x1862022c02104e6) (w 0x1d9400f8045046a 0x5b200fc02d0dee 0x61c14383250d1e 0x232c20f808f021e)) (q (w 0x96c25f84190896 0xb6000825d041e 0x7e00f80010099 0xc2410381c30141) (w 0x23c0b4816702de 0x8400082cf083e 0x1b241258bba808b 0x8403686e70022))) (q (q (w 0x7c05286f7003e 0xa441ca8590803f 0x19843d886230d42 0x96c51f83390536) (w 0x20dc0b640538876 0xdf40e6800b066e 0x28cc1f8844d0456 0x412d812f03d2)) (q (w 0xcc4277840480c3 0xfc40e681cf02da 0x96c097838904b6 0x44571818480c7) (w 0x1b40584067817a 0x1d5438d40698042 0x1be3aa86c480d7 0x14e00082b500a5))))) (q (q (q (q (w 0x1bc02987550dc5 0x1c0c35e86c700d6 0x841508205002e 0x5e00f805b0002) (w 0x1a2029c2a1003d 0x20a038c71d0372 0x2e403b8721056a 0x5c02986c90042)) (q (w 0x16c373801f00b6 0x340104017803e 0x1c741cd84e4801b 0x1b400f8001040a) (w 0xad406940738042 0x1554037806b0bd2 0x1cc38186bd0d8e 0x5c02d802100da))) (q (q (w 0x400f820500a6 0x1ae00f805b0dce 0x4cc15a80670e05 0x427287210d92) (w 0x1ac00b86e7096a 0x5e00f805b00a6 0x1daa00fc27902d9 0x72c42e405381fe)) (q (w 0x5e071801680cf 0x1ae10582fb06ed 0xdbc00c827504f9 0x1be000825b0372) (w 0x1ce05b848716bd 0x1c342aa87351049 0x14da03ac06d11c6 0x4441df85eb0ffe)))) (q (q (q (w 0x76c154899280f3 0x18345be80830962 0x1d40638555034e 0x4378806d02ba) (w 0x9d400540758042 0x5c25981b90192 0x1e44021407b8002 0xe42f486610cfe)) (q (w 0x1b437686e90aaa 0x10e06380010042 0x840ac807301ed 0x19437640738002) (w 0x8c2c740858dea 0x10e40a084f117c6 0x1b419d87110562 0x31c56685e90e76))) (q (q (w 0x20c1c2840e8047 0x8c0bb833d098e 0x24c1e482b9076e 0x2b342f487ab1076) (w 0x1c0c063802100da 0x2ed4020871c8047 0x1c9c31480210dee 0x3fc37380c71186)) (q (w 0x1ec381858500c2 0x1860ee88f48083 0x1e43c3864901d6 0x31c03683bf0676) (w 0x87c5f182a9043e 0x140406380750086 0x1b9c38185850042 0x16ec020807b0087)))))) (q (q (q (q (q (w 0xf240254041841e 0x1bd421c804b8a46 0x1c0c000802100da 0xce4330840e80eb) (w 0xac421c8a0701b6 0x96c2da8721018e 0x1c0c06380750002 0x83c02085b500de)) (q (w 0x1c0c000804a80eb 0x1d603a86e68097 0x160c0b484fd0a99 0xb9c0fa82570e4a) (w 0x1743a180ff0386 0xa542228227015a 0x33400580d1045a 0x16d400b80010372))) (q (q (w 0x176010820f15d6 0x8406380230109 0x14b402e86e70e06 0x83c02085b500ea) (w 0x41a011c001009a 0x1b41df841b01e6 0x114c010821f0e16 0x10638e86f7002e)) (q (w 0x96c00c80570015 0x4bc031804d8002 0x10202ec0230002 0x17402140418046) (w 0x118c02a40418082 0x8400a80b716be 0x10e43aa40438002 0x1b40218703018e)))) (q (q (q (w 0x1bd437586d90042 0x10e02080230de2 0x2ab419c83730619 0x6402680b705ca) (w 0x412d8021002a 0x31c0bc803a80ab 0x10402180550e06 0xdec315403b8dce)) (q (w 0xac43b980770e26 0x1bdc00080210e42 0x10401d871d0dce 0x59c05083088077) (w 0x144197810f02d2 0xb2c00480cb019e 0x97400b802106c2 0xec1d1802d0002))) (q (q (w 0xee000803e8013 0xec196803d008d 0x16d400b845305a2 0xf601180090002) (w 0x130c1c583eb0355 0x19fc41a8bd1081e 0x20c08586530cc2 0x1c4c01c806d067a)) (q (w 0xf438180c700ee 0xec010852d0002 0xee37380230012 0xa4c30f864f16c1) (w 0x92c275848f02de 0x3c41ba837302da 0x2c19c8421155a 0x6402b80b705ca))))) (q (q (q (q (w 0x96c22b8021002a 0x1b402540158002 0x2401087210872 0x1c0c06387030076) (w 0x1b9c01d8009002a 0x147c11f8544802b 0x9a00cc26702da 0x188c0018bcf04d2)) (q (w 0x6d4262867f0c62 0xa5419c800b006e 0x843a183370226 0x5c11382b10a02) (w 0x14c0a240038002 0x182c2f48bcf040e 0x151426c84710c56 0x1c4c12280030a3a))) (q (q (w 0x254406180bf00da 0x5c04180b7044e 0x8403b82b10002 0x15142ea8bc0804f) (w 0x82c00180210a3a 0x254401382670032 0x2dc05f80c3044e 0x1dc389806d0106)) (q (w 0xac400b8001019a 0x1c4a001c0210e42 0x66063872100ca 0x1b9c00180278e06) (w 0x5400480210dee 0x280c00340038076 0x147c03e84770142 0xaf40b681b7039a)))) (q (q (q (w 0x18a402282a7058e 0x1b42f587270f36 0x8c00b80210062 0x24000802d046a) (w 0x1ecc00640038006 0xe433f8661159a 0x1e0008021018e 0x1c2001c1970005)) (q (w 0xaa403040098002 0x292c3c38649006a 0x10dc03683bf159a 0x4412580c70eaa) (w 0x12ec2c2871d043e 0x8d400487030042 0x97c1cb849e8013 0x12cc0dc800b03b2))) (q (q (w 0xe0c0008193002e 0x9f42158032801b 0x3241b7800d0f2a 0x64c1f880170966) (w 0x1c4a006c001096a 0x240068703000e 0x1e37380030dee 0x1e003800309c9)) (q (w 0x134419c81f304ed 0x193c149816f09aa 0x2b342f485eb0f22 0x2c08c84250496) (w 0x8405180b701a2 0xe0c0088001002e 0x3611c87208013 0x1c0c006806d1495))))))) (q (q (q (q (q (w 0x84008824b0012 0x139437380070006 0x6401040098006 0x409987030dce) (w 0x1c0048003096a 0x292003c00309ca 0xe0cb80070006 0x1e0688347029d)) (q (w 0xc7407c8ab50111 0x5c0b080fb05a6 0x410281bf041e 0x28d4001805b0042) (w 0x2600581f905ee 0x4bc03782a1089a 0x4001820504b6 0x461508002801b))) (q (q (w 0x40c37f806b02d9 0xc0b080010042 0xc5c5534015802e 0x2174027804902da) (w 0x10ac12f826d05da 0x54003800b0232 0x8414f80010372 0x1e00b800302c2)) (q (w 0x408c826d02d9 0x75c00f40158006 0x8408186ff002a 0x5c00181610002) (w 0x1b421c81988033 0x1b9c3908069018e 0x81438180110e3a 0x1c001805b0042)))) (q (q (q (w 0xbfc2c0401f801a 0x1e2c06f802f004a 0x4641368067002a 0x16c00080dd0016) (w 0x5600b800302c2 0xc1c0f58a350101 0x41a2826b10ba 0xac00281610042)) (q (w 0x8e001823b002e 0x28d412089c30741 0x8c183816d03ae 0x84136834504d6) (w 0x1400181610002 0x7a011c0170056 0x54011811515ae 0x340038021053e))) (q (q (w 0x1d0c1a881f4800f 0x2c039824f0056 0x33410282750e3a 0x1c00080590372) (w 0x3600b800302c2 0x413080ab0805 0x3ec1b584f8803f 0x840cd801d0382)) (q (w 0x76001805b002e 0x90400e86d10741 0x14015878b02da 0x1600b800302c2) (w 0x9b4002801f0029 0x560018001128e 0x1b7c3dc8ac5001d 0x92c32b86e30dca))))) (q (q (q (q (w 0x4e40e682e9054e 0x5c0b0800105fa 0x3e001805b0e06 0x9e419181c305c5) (w 0x43c5800505f6 0xc00b81610042 0x3fc22f800f082a 0x1c008800d002a)) (q (w 0x91c48a878a801f 0xc00b8161001e 0x40c03f8012801f 0x4e00b800302c2) (w 0x1c00880e70029 0x4a006c00f001a 0xc007800d0b72 0x5dc0368028801b))) (q (q (w 0x1c4c38e872115c6 0x4cc38180210dce 0x400384b50022 0x1e001805b001a) (w 0x3400385b90031 0x13400440078006 0x96c09782a1071a 0x260018001040a)) (q (w 0x1b41df848d0e15 0x3600380210da6 0x8ec0e6852103f5 0x17c09e80af000a) (w 0x34414a8227066e 0x3417f89410016 0x4066871d0036 0x24008801702c2)))) (q (q (w 0x1b9c0138003000e 0x16c00480110042 0x136c07240018006 0x8438980770e42) (w 0x1c741df800300b6 0x40fe802100da 0xc10280090022 0x709ca)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h93 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3506⟩,⟨(R u72 Z400 72),(R u82 Z1328 82),(R Z2326 u125 125),Z3794⟩,⟨(R u15 Z619 15),(R u93 Z1532 93),Z2700,Z4122⟩,⟨Z949,Z1898,(R (R Z3016 u114 114) u126 126),Z949⟩⟩,⟨⟨(R u65 Z127 65),Z1197,Z2211,Z3578⟩,⟨(R u65 Z447 65),(R (R Z1390 u95 95) u123 123),(R u127 Z2420 127),Z3858⟩,⟨Z681,Z1652,Z2789,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R Z3119 u123 123),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u72 Z1225 72),(R u48 Z2235 48),Z3644⟩,⟨(R u15 Z525 15),Z1425,(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1770 u33 33),(R Z2906 u119 119),(R (R u15 Z745 15) u31 31)⟩,⟨Z1021,(R u48 Z2028 48),Z3319,Z1021⟩⟩,⟨⟨(R Z298 u66 66),(R u93 Z1280 93),(R u61 Z2282 61),Z3724⟩,⟨Z587,(R u93 Z1478 93),(R Z2670 u50 50),Z4045⟩,⟨(R u72 Z820 72),(R u98 Z1828 98),Z2946,(R u72 Z820 72)⟩,⟨(R u18 Z1087 18),Z2109,Z3449,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,(R (R Z2191 u47 47) u59 59),Z3538⟩,⟨(R u72 Z404 72),(R u82 Z1334 82),(R u48 Z2330 48),Z3817⟩,⟨(R u15 Z633 15),(R Z1552 u126 126),Z2733,Z4131⟩,⟨Z953,Z1905,Z3091,Z953⟩⟩,⟨⟨Z139,Z1210,(R Z2219 u123 123),Z3614⟩,⟨Z455,Z1395,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3864⟩,⟨Z701,(R Z1656 u95 95),(R (R Z2804 u114 114) u126 126),Z701⟩,⟨(R u18 Z983 18),Z1955,(R u63 (R u61 Z3135 61) 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1230,(R u48 Z2242 48),Z3670⟩,⟨Z536,Z1429,Z2624,(R (R Z3939 u62 62) u126 126)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R Z2910 u119 119),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1053,Z2064,Z3327,Z1053⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1293 18),(R u61 Z2295 61),Z3760⟩,⟨Z597,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2679,Z4068⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),Z2117,Z3463,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3543⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R u48 Z2344 48),Z3830⟩,⟨(R u93 Z652 93),(R (R Z1630 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z4156⟩,⟨Z963,(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64),Z963⟩⟩,⟨⟨(R u72 Z185 72),(R u72 Z1214 72),Z2223,Z3619⟩,⟨Z498,Z1401,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3871⟩,⟨Z717,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z717⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z3251 127),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u93 Z1262 93),Z2258,Z3686⟩,⟨Z547,Z1436,(R (R Z2642 u119 119) u123 123),Z3958⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z1801 34),(R u61 Z2918 61),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u93 Z1064 93),Z2080,Z3337,(R u93 Z1064 93)⟩⟩,⟨⟨(R u72 Z332 72),(R u18 Z1302 18),Z2307,Z3764⟩,⟨Z610,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2690,Z4075⟩,⟨Z922,Z1850,Z2965,Z922⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),Z3488,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1182,Z2203,Z3560⟩,⟨(R u65 Z437 65),Z1375,(R (R Z2376 u112 112) u126 126),Z3847⟩,⟨(R u93 Z664 93),Z1648,Z2753,Z4162⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),Z3112,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u72 Z1218 72),(R u48 Z2229 48),Z3635⟩,⟨(R u15 Z518 15),Z1413,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3923⟩,⟨Z721,Z1746,Z2897,Z721⟩,⟨(R u82 Z1009 82),(R u39 Z2014 39),(R u127 Z3299 127),(R u82 Z1009 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1271,(R Z2270 u112 112),Z3716⟩,⟨(R Z559 u79 79),Z1440,Z2647,Z4035⟩,⟨(R u48 Z796 48),(R u34 Z1812 34),(R u61 Z2930 61),(R u48 Z796 48)⟩,⟨Z1076,Z2096,Z3434,Z1076⟩⟩,⟨⟨(R u72 Z394 72),(R u82 Z1319 82),Z2317,Z3787⟩,⟨Z615,(R (R Z1525 u29 29) u62 62),(R Z2694 u114 114),Z4118⟩,⟨Z936,(R u39 Z1867 39),Z2994,Z936⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3495,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3517⟩,⟨(R u72 Z401 72),(R u82 Z1329 82),(R Z2327 u125 125),Z3799⟩,⟨(R u15 Z620 15),(R u93 Z1534 93),(R u61 Z2709 61),(R (R Z4123 u62 62) u126 126)⟩,⟨Z950,(R (R Z1900 u97 97) u103 103),(R (R Z3017 u114 114) u126 126),Z950⟩⟩,⟨⟨(R u65 Z128 65),Z1200,Z2214,Z3579⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3860⟩,⟨Z694,(R Z1653 u95 95),Z2795,Z694⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),(R Z3120 u123 123),(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1226,(R u48 Z2236 48),Z3651⟩,⟨(R u15 Z529 15),Z1426,(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1780,(R Z2907 u119 119),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1023,(R u72 Z2053 72),Z3321,Z1023⟩⟩,⟨⟨Z300,(R Z1285 u81 81),(R u61 Z2284 61),Z3745⟩,⟨Z588,(R u93 Z1479 93),(R Z2671 u50 50),Z4046⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1829 98),Z2947,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3452,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1161,(R Z2192 u47 47),Z3539⟩,⟨(R u72 Z405 72),Z1341,(R u48 Z2331 48),Z3823⟩,⟨(R Z643 u29 29),Z1606,Z2736,(R (R Z4132 u62 62) u126 126)⟩,⟨Z960,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z960⟩⟩,⟨⟨(R u72 Z172 72),(R u72 Z1211 72),(R Z2220 u123 123),Z3616⟩,⟨Z471,Z1398,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3865⟩,⟨Z705,(R Z1657 u95 95),(R (R Z2805 u114 114) u126 126),Z705⟩,⟨(R u18 Z985 18),(R u39 Z1965 39),(R u63 (R u61 Z3136 61) 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2252,Z3680⟩,⟨Z541,Z1430,Z2630,Z3944⟩,⟨Z777,(R (R Z1795 u97 97) u103 103),Z2911,Z777⟩,⟨(R u93 Z1057 93),Z2065,Z3328,(R u93 Z1057 93)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1296 18),(R u61 Z2296 61),Z3761⟩,⟨Z598,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2680,Z4069⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),(R u34 Z2119 34),Z3464,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1179 u95 95) u119 119),Z2197,Z3545⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R Z2354 u62 62),Z3831⟩,⟨Z653,(R (R Z1631 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),(R (R Z4157 u62 62) u126 126)⟩,⟨(R Z964 u81 81),(R u34 Z1918 34),Z3108,(R Z964 u81 81)⟩⟩,⟨⟨(R u72 Z186 72),Z1215,(R u48 Z2224 48),Z3620⟩,⟨(R Z509 u66 66),Z1403,Z2525,Z3875⟩,⟨Z718,(R u98 Z1736 98),(R (R Z2881 u55 55) u64 64),Z718⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1265,Z2259,Z3688⟩,⟨Z548,Z1437,(R Z2644 u123 123),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z783 15),(R u34 Z1802 34),(R u61 Z2919 61),(R u15 Z783 15)⟩,⟨Z1065,(R Z2089 u33 33),Z3339,Z1065⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u18 Z1303 18),Z2309,Z3765⟩,⟨Z612,Z1500,Z2691,Z4076⟩,⟨Z924,Z1852,Z2968,Z924⟩,⟨(R u82 Z1115 82),(R u34 Z2135 34),Z3489,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1184,Z2205,Z3572⟩,⟨(R u65 Z440 65),Z1381,(R (R Z2378 u112 112) u126 126),Z3848⟩,⟨(R Z666 u79 79),Z1649,(R (R Z2778 u50 50) u62 62),Z4163⟩,⟨(R Z969 u81 81),(R u98 Z1938 98),Z3115,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u72 Z1222 72),(R u48 Z2230 48),Z3637⟩,⟨(R u15 Z519 15),Z1421,Z2594,Z3925⟩,⟨Z722,(R u39 Z1751 39),Z2898,Z722⟩,⟨(R u82 Z1010 82),(R u48 (R u39 Z2016 39) 48),(R (R Z3316 u112 112) u126 126),(R u82 Z1010 82)⟩⟩,⟨⟨(R u72 Z276 72),(R u93 Z1273 93),(R Z2271 u112 112),Z3719⟩,⟨(R Z560 u79 79),Z1441,Z2652,Z4039⟩,⟨(R u72 Z814 72),(R u34 Z1813 34),(R u61 Z2931 61),(R u72 Z814 72)⟩,⟨(R u18 Z1077 18),Z2102,Z3437,(R u18 Z1077 18)⟩⟩,⟨⟨(R u72 Z396 72),(R u82 Z1322 82),Z2320,Z3789⟩,⟨Z616,(R u93 Z1527 93),(R Z2696 u114 114),Z4119⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),Z2995,(R Z940 u17 17)⟩,⟨Z1126,(R u98 Z2154 98),Z3496,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3524⟩,⟨(R u72 Z402 72),(R u82 Z1331 82),(R Z2328 u125 125),Z3800⟩,⟨(R u15 Z622 15),Z1538,Z2710,Z4127⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),Z3071,Z951⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u8 8),(R Z2217 u123 123),Z3602⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u48 Z2446 48),Z3861⟩,⟨Z695,(R Z1654 u95 95),(R (R Z2800 u114 114) u126 126),Z695⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R Z3121 u123 123),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1227 72),(R u48 Z2240 48),Z3661⟩,⟨(R u15 Z530 15),Z1427,(R (R Z2620 u55 55) u59 59),Z3936⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1781,(R Z2908 u119 119),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1048 u17 17) u29 29),(R u72 Z2056 72),Z3324,(R (R Z1048 u17 17) u29 29)⟩⟩,⟨⟨(R u15 Z314 15),Z1288,Z2285,Z3756⟩,⟨Z590,(R u93 Z1481 93),(R Z2673 u50 50),Z4048⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),Z2948,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3460,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z88,Z1167,(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2333 48),Z3826⟩,⟨(R u93 Z650 93),Z1617,Z2745,Z4154⟩,⟨Z961,(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),Z961⟩⟩,⟨⟨(R u72 Z173 72),Z1212,(R Z2221 u123 123),Z3617⟩,⟨Z486,Z1399,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3866⟩,⟨Z713,(R u34 Z1720 34),Z2859,Z713⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3138 61) 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,Z2253,Z3683⟩,⟨Z542,Z1432,Z2636,Z3946⟩,⟨(R u15 Z778 15),Z1799,Z2912,(R u15 Z778 15)⟩,⟨(R u93 Z1058 93),Z2067,Z3333,(R u93 Z1058 93)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1297 18),Z2304,Z3762⟩,⟨Z607,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2681,Z4073⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3465,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1180 u95 95) u119 119),Z2200,Z3546⟩,⟨(R u1 Z424 1),Z1369,Z2362,Z3832⟩,⟨(R u93 Z654 93),Z1645,(R Z2751 u125 125),Z4158⟩,⟨(R Z965 u81 81),(R u98 Z1932 98),Z3110,(R Z965 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u72 Z1216 72),Z2227,Z3632⟩,⟨(R Z510 u66 66),Z1404,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3881⟩,⟨Z719,(R u98 Z1739 98),(R (R Z2883 u55 55) u64 64),Z719⟩,⟨(R u82 Z1007 82),Z2011,(R u127 Z3295 127),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1267 93),Z2265,Z3703⟩,⟨Z554,Z1438,(R (R Z2645 u119 119) u123 123),Z4019⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 Z1803 34),Z2922,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u93 Z1069 93),Z2091,Z3341,(R u93 Z1069 93)⟩⟩,⟨⟨(R u72 Z388 72),(R u18 Z1306 18),Z2313,Z3773⟩,⟨Z613,Z1512,Z2692,Z4077⟩,⟨Z934,(R u39 Z1854 39),Z2969,Z934⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3491,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1187,Z2207,Z3575⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),(R (R Z2379 u112 112) u126 126),Z3849⟩,⟨Z671,Z1650,Z2782,(R (R Z4164 u62 62) u126 126)⟩,⟨Z970,(R u98 Z1942 98),Z3117,Z970⟩⟩,⟨⟨(R u1 Z211 1),Z1223,Z2231,Z3639⟩,⟨Z522,Z1423,Z2604,Z3929⟩,⟨Z723,(R u39 Z1763 39),Z2900,Z723⟩,⟨(R u82 Z1011 82),(R u39 Z2017 39),Z3317,(R u82 Z1011 82)⟩⟩,⟨⟨(R u72 Z287 72),(R u93 Z1274 93),(R Z2275 u112 112),Z3721⟩,⟨(R Z564 u79 79),Z1444,Z2655,Z4040⟩,⟨Z815,(R u98 Z1826 98),Z2932,Z815⟩,⟨(R u18 Z1081 18),Z2103,Z3439,(R u18 Z1081 18)⟩⟩,⟨⟨(R u72 Z397 72),(R u82 Z1323 82),(R Z2323 u125 125),Z3791⟩,⟨Z617,(R u93 Z1528 93),(R Z2697 u114 114),Z4120⟩,⟨(R Z941 u17 17),Z1886,Z3001,(R Z941 u17 17)⟩,⟨Z1129,(R u98 Z2157 98),Z3498,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),Z2170,Z3536⟩,⟨(R u72 Z403 72),(R u82 Z1332 82),Z2329,Z3813⟩,⟨(R u15 Z631 15),Z1540,Z2732,Z4129⟩,⟨Z952,(R (R Z1904 u97 97) u103 103),Z3086,Z952⟩⟩,⟨⟨(R u65 Z130 65),(R Z1208 u8 8),Z2218,Z3613⟩,⟨(R u65 Z452 65),Z1394,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3863⟩,⟨Z700,(R Z1655 u95 95),(R (R Z2801 u114 114) u126 126),Z700⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R Z3122 u123 123),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u72 Z1228 72),(R u48 Z2241 48),Z3665⟩,⟨(R u15 Z531 15),Z1428,Z2623,Z3938⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1792,(R Z2909 u119 119),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u93 Z1051 93),(R (R Z2058 u103 103) u112 112),Z3325,(R u93 Z1051 93)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1290 18),(R u61 Z2286 61),Z3758⟩,⟨Z596,(R u93 Z1490 93),Z2678,(R (R Z4049 u62 62) u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2958,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3462,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3542⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2342 48),Z3829⟩,⟨Z651,(R (R Z1629 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z4155⟩,⟨Z962,(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64),Z962⟩⟩,⟨⟨(R u72 Z184 72),Z1213,(R Z2222 u123 123),Z3618⟩,⟨Z497,Z1400,Z2488,Z3868⟩,⟨Z716,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2878,Z716⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R u61 (R Z3149 u29 29) 61) u62 62),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1260 u17 17) u29 29),Z2257,Z3684⟩,⟨Z546,Z1433,(R (R Z2641 u119 119) u123 123),Z3957⟩,⟨(R u15 Z780 15),(R u34 Z1800 34),(R u61 Z2917 61),(R u15 Z780 15)⟩,⟨(R u93 Z1063 93),Z2076,Z3335,(R u93 Z1063 93)⟩⟩,⟨⟨(R u72 Z329 72),(R u18 Z1299 18),Z2306,Z3763⟩,⟨Z608,(R (R u93 Z1498 93) u125 125),Z2682,Z4074⟩,⟨Z917,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z917⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3467,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1181 u95 95) u119 119),Z2201,Z3559⟩,⟨(R u1 Z426 1),Z1370,Z2364,Z3835⟩,⟨(R u93 Z663 93),Z1647,(R (R Z2752 u119 119) u125 125),(R (R Z4161 u62 62) u126 126)⟩,⟨(R Z966 u81 81),(R u98 Z1936 98),Z3111,(R Z966 u81 81)⟩⟩,⟨⟨Z194,Z1217,(R u48 Z2228 48),Z3633⟩,⟨Z512,Z1407,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3918⟩,⟨Z720,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2884 u55 55) u64 64),Z720⟩,⟨(R u82 Z1008 82),(R u48 (R u39 Z2013 39) 48),(R u127 Z3297 127),(R u82 Z1008 82)⟩⟩,⟨⟨Z244,(R u93 Z1268 93),Z2269,Z3706⟩,⟨Z558,Z1439,(R (R Z2646 u119 119) u123 123),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 Z1811 34),(R u61 Z2929 61),(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1072 u81 81),Z2093,Z3424,(R Z1072 u81 81)⟩⟩,⟨⟨(R u72 Z391 72),(R u82 Z1316 82),Z2315,Z3774⟩,⟨Z614,Z1514,Z2693,(R (R Z4078 u62 62) u126 126)⟩,⟨Z935,(R u39 Z1866 39),(R (R Z2990 u50 50) u62 62),Z935⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3493,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1191,Z2209,Z3577⟩,⟨(R u65 Z446 65),(R (R Z1389 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3854⟩,⟨Z678,Z1651,Z2783,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R Z3118 u123 123),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u72 Z1224 72),Z2233,Z3641⟩,⟨(R u15 Z524 15),Z1424,(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨(R u15 Z735 15),(R u39 Z1764 39),Z2903,(R u15 Z735 15)⟩,⟨(R u82 Z1012 82),(R u48 (R u39 Z2019 39) 48),Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1277,Z2276,Z3722⟩,⟨Z565,Z1446,Z2656,Z4044⟩,⟨(R u72 Z817 72),(R u98 Z1827 98),(R Z2936 u59 59),(R u72 Z817 72)⟩,⟨(R u18 Z1083 18),Z2106,Z3445,(R u18 Z1083 18)⟩⟩,⟨⟨(R u72 Z398 72),(R u82 Z1325 82),(R Z2325 u125 125),Z3792⟩,⟨Z618,(R u93 Z1529 93),(R Z2699 u114 114),Z4121⟩,⟨Z948,Z1887,Z3007,Z948⟩,⟨Z1135,(R u98 Z2158 98),Z3500,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
