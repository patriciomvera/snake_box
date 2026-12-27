import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119856431841296) (lf 155655) (lf 155655)) (lf 53328528777241) (lf 680003) (lf 66528037642343)) (node (node (lf 918828891648401546) (lf 1335363) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524455) (lf 15906480331) (lf 135806129692899)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 14564368595) (lf 3293443)) (node (lf 120409073885339) (lf 136902151184567) (lf 122610245066955) (lf 3211591))) (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 56630151028807) (lf 1925227)) (node (node (lf 711647915559436422) (lf 16643981347) (lf 711647915559436422) (lf 711647915559436422)) (lf 129205167038635) (lf 1712209) (lf 66528306159669)) (node (node (lf 118209782145171) (lf 15369683030) (lf 118209782145171) (lf 118209782145171)) (lf 133603213598867) (lf 119311441748119) (lf 3244315)) (node (lf 85835946946058649289785356) (lf 1414163272302936090) (lf 14832853197) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 10469621788) (lf 92919001391241) (lf 92919001391241)) (lf 434217) (lf 99135754527527676485877768) (lf 15906726061)) (node (node (lf 5570207763) (lf 105565599039546) (lf 5570207763) (lf 5570207763)) (lf 11879686285) (lf 131955422757008) (lf 16577781943)) (node (node (lf 101715094462613) (lf 15704342624) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501828630) (lf 53332287348809) (lf 3211559)) (node (lf 1302559) (lf 35738221977629) (lf 1859683) (lf 3342697))) (node (node (node (lf 10403029131) (lf 119857371365406) (lf 10403029131) (lf 10403029131)) (lf 127004935774343) (lf 50033081278475) (lf 7583965233)) (node (node (lf 46731190542357) (lf 119859653066816) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 133605361377491) (lf 16443613405)) (node (node (lf 32437539397643) (lf 133056342933606) (lf 32437539397643) (lf 32437539397643)) (lf 1515577) (lf 977398781112287384) (lf 3506491)) (node (lf 999887088878043278) (lf 1441187618913452080) (lf 57731273252903) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 696387) (lf 132506789404873)) (node (node (lf 17043571204103) (lf 14362632278) (lf 17043571204103) (lf 17043571204103)) (lf 11879653513) (lf 14027432077) (lf 134706483716275)) (node (node (lf 47832446984199) (lf 14630469710) (lf 47832446984199) (lf 47832446984199)) (lf 132503030800529) (lf 14832836821) (lf 3482023)) (node (lf 120407194820747) (lf 106115288604825) (lf 999920078253867162) (lf 3342667))) (node (node (node (lf 11208302727) (lf 15369175064) (lf 11208302727) (lf 11208302727)) (lf 864779649745617040) (lf 127008023060679) (lf 130307900334251)) (node (node (lf 88520417992841) (lf 12214362166) (lf 88520417992841) (lf 88520417992841)) (lf 15771984011) (lf 44535523123217) (lf 136905641320661)) (node (node (lf 118209782145159) (lf 133055269191766) (lf 118209782145159) (lf 118209782145159)) (lf 1089973376418857106) (lf 122609976631495) (lf 3522845)) (node (lf 121506840682651) (lf 103916399583387) (lf 14832738461) (lf 3539291))) (node (node (node (lf 900812294115631238) (lf 15369207836) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417385) (lf 13490512009) (lf 15906480301)) (node (node (lf 5570453523) (lf 119859250413626) (lf 5570453523) (lf 5570453523)) (lf 15906218125) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 119309428072601) (lf 15435874405) (lf 119309428072601) (lf 119309428072601)) (lf 101717107957911) (lf 66526963769429) (lf 3211569)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 1089997568963535010) (lf 3391859))) (node (node (node (lf 11476787339) (lf 126454441230366) (lf 11476787339) (lf 11476787339)) (lf 127005875298439) (lf 129207314768011) (lf 132506789224625)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 1089990970954121427) (lf 16376496348)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558553) (lf 1794139) (lf 3375425)) (node (lf 18144022470681) (lf 106115557171377) (lf 135805324288227) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 1745097) (lf 128108608430249)) (node (node (lf 9961593089371192508422) (lf 1335392) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15637749897) (lf 8707854109071898132620) (lf 133605898215603)) (node (node (lf 87421443301511) (lf 15435874382) (lf 87421443301511) (lf 87421443301511)) (lf 63225878454323) (lf 14832803989) (lf 3211535)) (node (lf 6862900449933387776138) (lf 864792845495894168) (lf 1810525) (lf 3342675))) (node (node (node (lf 13355835527) (lf 136349643374616) (lf 13355835527) (lf 13355835527)) (lf 352291) (lf 117661167575174) (lf 129758144512170)) (node (node (lf 7674638247921714299016) (lf 12214599734) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009387) (lf 53331750395921) (lf 16712130803)) (node (node (lf 7896026205551422750854) (lf 15369715802) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639445) (lf 9076798002144061571270) (lf 3490079)) (node (lf 121506572181645) (lf 103366643761306) (lf 14967038111) (lf 3490145))) (node (node (node (lf 5033271307) (lf 136349911810076) (lf 5033271307) (lf 5033271307)) (lf 1368103) (lf 15638143177) (lf 925775)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 11879637135) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 7969822186296669536392) (lf 16107044965) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 136903762043093) (lf 3408183)) (node (lf 122606352326807) (lf 12685107357) (lf 958565) (lf 3178869))) (node (node (node (lf 13624500363) (lf 136350046027806) (lf 13624500363) (lf 13624500363)) (lf 3825541159) (lf 128657491845258) (lf 132506722107568)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 1744981) (lf 134156258083004)) (node (lf 87421711769747) (lf 35737953542169) (lf 1558296054712582170) (lf 3522881)) (node (lf 18144022437905) (lf 869298094524989600) (lf 135805190037671) (lf 86871082516496)))) (node (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (lf 106113677910169) (lf 1876181) (lf 136904835670185)) (node (node (lf 9731956871) (lf 15704809578) (lf 9731956871) (lf 9731956871)) (lf 12550774955) (lf 5436465167) (lf 1099011914909499570)) (node (node (lf 118207768879239) (lf 16643981390) (lf 118207768879239) (lf 118207768879239)) (lf 92487031319405306755432466) (lf 1540279456911474710) (lf 3293461)) (node (lf 8043618171440365453450) (lf 1531963) (lf 53332555767837) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400995) (lf 5973352521) (lf 16175177963)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 132505178579089) (lf 16577880295)) (node (node (lf 48932092911641) (lf 136354072559706) (lf 48932092911641) (lf 48932092911641)) (lf 7852171285) (lf 9076798002144061472918) (lf 3260709)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 1585320401323098144) (lf 3342691))) (node (node (node (lf 2885902347) (lf 105563719991326) (lf 2885902347) (lf 2885902347)) (lf 11342766215) (lf 1663051) (lf 1648379043383132238)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 11812552846) (lf 120410953392339) (lf 1121531563521933496)) (node (node (lf 17044376608787) (lf 16643981413) (lf 17044376608787) (lf 17044376608787)) (lf 1107986675685277862) (lf 136903762043033) (lf 3211577)) (node (lf 122606218043535) (lf 12684992669) (lf 2007269) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 12483584058) (lf 112710479093899) (lf 112710479093899)) (lf 7046832169) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 47830836387863) (lf 786499) (lf 47830836387863) (lf 47830836387863)) (lf 12953460881) (lf 7852466261) (lf 3162371)) (node (lf 102814874558611) (lf 66524279021593) (lf 122610379350171) (lf 3260741)) (node (lf 53328528793617) (lf 106115221553312) (lf 1044962122311188646) (lf 105562780467216))))) (node (node (node (node (node (lf 548871) (lf 9664462864) (lf 548871) (lf 548871)) (lf 35736342732817) (lf 811075) (lf 62129454243913)) (node (node (lf 918828892453707914) (lf 639011) (lf 918828892453707914) (lf 918828892453707914)) (lf 11342766217) (lf 13758980237) (lf 135806129692883)) (node (node (lf 30238650327047) (lf 16241279043) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 14832804051) (lf 3326211)) (node (lf 102815008776339) (lf 101717107875993) (lf 122610245066907) (lf 3342663))) (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 106113677861009) (lf 56630687948871) (lf 7181459531)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 129204227498123) (lf 44535523155985) (lf 13724904574675183108148)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 837769598262853778) (lf 122610110881991) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 1414162721943142426) (lf 121510733389981) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370633250) (lf 14027399367) (lf 130307900154029)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 131955422724240) (lf 16577650871)) (node (node (lf 119307280507029) (lf 16107044960) (lf 119307280507029) (lf 119307280507029)) (lf 1396146674501730326) (lf 66526963769431) (lf 3309863)) (node (lf 17044242358287) (lf 35738221912093) (lf 106993846205060452603936802) (lf 3285391))) (node (node (node (lf 11476770955) (lf 10603986974) (lf 11476770955) (lf 11476770955)) (lf 12282290311) (lf 99740291179273090748661770) (lf 132507057856721)) (node (node (lf 10182981059645284720658) (lf 12885688384) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446957) (lf 120410953375891) (lf 16443613373)) (node (node (lf 50029725442059) (lf 136354877866086) (lf 50029725442059) (lf 50029725442059)) (lf 35737953558581) (lf 1117012018962530456) (lf 3522875)) (node (lf 999887088878010510) (lf 1441187618913452064) (lf 6913024039) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 630857) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 14630469667) (lf 43432789811215) (lf 43432789811215)) (lf 15637815465) (lf 15906611405) (lf 134706483585203)) (node (node (lf 87421443301523) (lf 786510) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 16443449557) (lf 3514795)) (node (lf 120409073901723) (lf 136902151184553) (lf 999920078253801626) (lf 3211601))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 864779649611399312) (lf 118210990497927) (lf 130307900137643)) (node (node (lf 114909770817679) (lf 12214452278) (lf 114909770817679) (lf 114909770817679)) (lf 129205167022219) (lf 62128917192783) (lf 16443662549)) (node (node (lf 6715326495144419672198) (lf 136353804124246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074931) (lf 122609976631447) (lf 3359007)) (node (lf 103914386186389) (lf 102816351084699) (lf 995415378645057692) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 14564335817) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 12483035194) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 6789122479188201341064) (lf 15436914790) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802102669491) (lf 66526963769417) (lf 3162419)) (node (lf 1288046537603203086) (lf 12953559227) (lf 1089999767986790562) (lf 3424627))) (node (node (node (lf 13624270987) (lf 128653464518686) (lf 13624270987) (lf 13624270987)) (lf 8486322021408760414342) (lf 128657491853515) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 128655746220096) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914660876304) (lf 981902380739747986) (lf 16376496316)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 51133398212635) (lf 3408193)) (node (lf 18144022470673) (lf 106115557171361) (lf 128108608643271) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 1876169) (lf 136905372803273)) (node (node (lf 87420906365067) (lf 15435874339) (lf 87420906365067) (lf 87420906365067)) (lf 8560118009301034123400) (lf 5436465227) (lf 1108019665061036242)) (node (node (lf 100615985504407) (lf 15704342606) (lf 100615985504407) (lf 100615985504407)) (lf 32439284424723) (lf 16443416725) (lf 3244303)) (node (lf 8043492070650799079562) (lf 1116998273120780456) (lf 53332555817045) (lf 3359063))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 417827) (lf 126457260597382) (lf 129758144315562)) (node (node (lf 7674638256168252850316) (lf 12214640694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 53331750363153) (lf 16712130791)) (node (node (lf 1253401) (lf 126458467762266) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 8191327264458147414166) (lf 3522847)) (node (lf 121508719730837) (lf 102816283967642) (lf 122610177982622) (lf 3514795))) (node (node (node (lf 1812062219) (lf 10940039198) (lf 1812062219) (lf 1812062219)) (lf 10846928731713944436742) (lf 14564270217) (lf 876647)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 11476983951) (lf 102157552558725185994768402) (lf 136905641238745)) (node (node (lf 7969822190145161576584) (lf 16108003440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135801968418983) (lf 119311441764505) (lf 3424567)) (node (lf 122606352326799) (lf 106115557073053) (lf 1876195) (lf 3277173))) (node (node (node (lf 7453250302387237781643) (lf 12214255651) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046766631) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 17044108140563) (lf 639043) (lf 17044108140563) (lf 17044108140563)) (lf 12953460905) (lf 5973385299) (lf 134156258083004)) (node (lf 87421711769739) (lf 66524816023605) (lf 1558295504352788506) (lf 3547567)) (node (lf 35736342749209) (lf 106115490054320) (lf 127008828350631) (lf 10939924496)))) (node (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 106113677910161) (lf 125358554317000) (lf 8855486620552901755048)) (node (node (lf 10671497359) (lf 16107044899) (lf 10671497359) (lf 10671497359)) (lf 11611234443) (lf 5302214727) (lf 1108019114164240562)) (node (node (lf 118209782161559) (lf 119861129461846) (lf 118209782161559) (lf 118209782161559)) (lf 102816619585683) (lf 1540279456911376406) (lf 3375385)) (node (lf 8043618172539877081226) (lf 33539064487963) (lf 53332555702301) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 102265050841116) (lf 84122371432583) (lf 84122371432583)) (lf 1466531) (lf 7047094345) (lf 132507057873101)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 11611234445) (lf 132505178546321) (lf 16577880279)) (node (node (lf 84628054252200188107210772) (lf 827488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 9076798001593970114710) (lf 3309861)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 1585320401323032608) (lf 3457383))) (node (node (node (lf 5033385995) (lf 10603749406) (lf 5033385995) (lf 5033385995)) (lf 15503532199) (lf 50033081294923) (lf 1974385)) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (lf 11812520078) (lf 133605092925651) (lf 1121531563521802424)) (node (node (lf 17044376608779) (lf 16644874360) (lf 17044376608779) (lf 17044376608779)) (lf 1107986675685277846) (lf 136903762026649) (lf 3359035)) (node (lf 720663361889681550) (lf 864795044787617948) (lf 1892455) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 12885426211) (lf 95118293082253) (lf 95118293082253)) (lf 7046897705) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 47832447000599) (lf 827459) (lf 47832447000599) (lf 47832447000599)) (lf 16174817457) (lf 5973385237) (lf 3187075)) (node (lf 120407060603027) (lf 94300641436780481642561560) (lf 121510733439179) (lf 3293509)) (node (lf 53330676293663) (lf 869298094524989600) (lf 1108013067185733798) (lf 9664225296))))) (node (node (node (node (node (lf 548875) (lf 15369109520) (lf 548875) (lf 548875)) (lf 53328528777233) (lf 598083) (lf 108807456308923179341512744)) (node (node (lf 1171471) (lf 1335374) (lf 1171471) (lf 1171471)) (lf 15637749927) (lf 14832771277) (lf 135806129692851)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 106114751733905) (lf 16443416787) (lf 3350935)) (node (lf 120407194820755) (lf 136901614297257) (lf 122610245001371) (lf 3375433))) (node (node (node (lf 4765048839) (lf 10201333784) (lf 4765048839) (lf 4765048839)) (lf 725166411895472272) (lf 47834057990151) (lf 7181262891)) (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 12550758539) (lf 53331750412361) (lf 13724918087123332661300)) (node (node (lf 118208171532423) (lf 128657222615126) (lf 118208171532423) (lf 118208171532423)) (lf 1089973376620322978) (lf 135804250415303) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 14832853149) (lf 3440987))) (node (node (node (lf 110512261177481) (lf 119857237147676) (lf 110512261177481) (lf 110512261177481)) (lf 1384611) (lf 14564270279) (lf 16175177933)) (node (node (lf 3422773267) (lf 12482887738) (lf 3422773267) (lf 3422773267)) (lf 12684992653) (lf 1728595) (lf 9150697582724241866934)) (node (node (lf 101715094462601) (lf 16241279072) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 53332287348761) (lf 3309867)) (node (lf 1288047087694594070) (lf 11658617006051033448476) (lf 133606435250403) (lf 3309935))) (node (node (node (lf 13624254603) (lf 10604027934) (lf 13624254603) (lf 13624254603)) (lf 15503646887) (lf 129207314784459) (lf 132507057856689)) (node (node (lf 10182981059645553156114) (lf 12885729344) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416572945) (lf 133605092909203) (lf 16443482301)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 1117012018962432152) (lf 3277117)) (node (lf 999886538786652302) (lf 1441187618913386528) (lf 6912794663) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 11953940565911115726914) (lf 136904835915977)) (node (node (lf 43432789794827) (lf 14631067738) (lf 43432789794827) (lf 43432789794827)) (lf 12416524425) (lf 14832738445) (lf 135805995344083)) (node (node (lf 100615582834835) (lf 827470) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827363070096) (lf 14564368533) (lf 3547567)) (node (lf 120409073868947) (lf 136902151184537) (lf 990912328639266970) (lf 3162451))) (node (node (node (lf 10134610055) (lf 128653061865496) (lf 10134610055) (lf 10134610055)) (lf 1335331) (lf 127008023044231) (lf 129207851638955)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8633913990596238000266) (lf 53331750412305) (lf 16712114389)) (node (node (lf 7895918115861830975622) (lf 14630518874) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852171315) (lf 118211661586583) (lf 3408159)) (node (lf 103914386186381) (lf 103366643826858) (lf 14967070935) (lf 3375457))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 1876141) (lf 15638077641) (lf 925803)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 11879669927) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 7969714099905612644488) (lf 15704342629) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 66526963769369) (lf 3309875)) (node (lf 88521357615247) (lf 103916399599773) (lf 827491) (lf 3506547))) (node (node (node (lf 11476885643) (lf 131951999451166) (lf 11476885643) (lf 11476885643)) (lf 1384489) (lf 119860459298954) (lf 132506990739632)) (node (node (lf 116558434312338) (lf 131954281152576) (lf 116558434312338) (lf 116558434312338)) (lf 12953460909) (lf 1089988771796639890) (lf 16376365244)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 1558296054712647754) (lf 3440961)) (node (lf 35736342749213) (lf 106115557105825) (lf 128108608643239) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 10939990040) (lf 89070240874630) (lf 89070240874630)) (lf 106113677910173) (lf 1745101) (lf 136905372803241)) (node (node (lf 9731956875) (lf 15436374118) (lf 9731956875) (lf 9731956875)) (lf 1400875) (lf 5436465223) (lf 1108019665061036210)) (node (node (lf 118208171548823) (lf 16107044942) (lf 118208171548823) (lf 118208171548823)) (lf 63225878470707) (lf 1761367) (lf 3178773)) (node (lf 8043618172539944263826) (lf 1116994424628641944) (lf 53332555817037) (lf 3408215))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 811043) (lf 1646665) (lf 1062978719843958954)) (node (node (lf 7674638256168252850312) (lf 15369420854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702989) (lf 62128917192721) (lf 16712130775)) (node (node (lf 31337759285257) (lf 128657491050586) (lf 31337759285257) (lf 31337759285257)) (lf 4094074901) (lf 9076798002144061571222) (lf 3178789)) (node (lf 6936696433977169445004) (lf 1548349) (lf 53332555800609) (lf 3539297))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (lf 10847144904496058220550) (lf 15638012041) (lf 876623)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 96768433111182) (lf 102158438002440724053245970) (lf 136905641238713)) (node (node (lf 7969822190145161560200) (lf 16241279077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 135801968320663) (lf 136903762043081) (lf 3506487)) (node (lf 122606218076311) (lf 12953559213) (lf 1908965) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 5436448843) (lf 1990771)) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (lf 11879653521) (lf 6241820755) (lf 2023647)) (node (lf 102815008792731) (lf 66524816023593) (lf 122610379350227) (lf 3178821)) (node (lf 53328528793625) (lf 106115490054304) (lf 1108013067185963206) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 1630279) (lf 9150634525732254580904)) (node (node (lf 10671480971) (lf 16107462768) (lf 10671480971) (lf 10671480971)) (lf 15772000427) (lf 5302214671) (lf 2007157)) (node (node (lf 100615985488019) (lf 14362083414) (lf 100615985488019) (lf 100615985488019)) (lf 133603213631667) (lf 1540278906820018198) (lf 3490073)) (node (lf 1286173) (lf 1414163272303001642) (lf 14832853205) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 105563585773596) (lf 92919001325703) (lf 92919001325703)) (lf 1859747) (lf 5436416009) (lf 132507057873069)) (node (node (lf 1812111379) (lf 133053121708086) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 131955422757064) (lf 16577880247)) (node (node (lf 84628054252200188107210760) (lf 1876064) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437233557518980268054) (lf 1777753) (lf 3326245)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 1585320401054597152) (lf 3211625))) (node (node (node (lf 5033517067) (lf 10603839518) (lf 5033517067) (lf 5033517067)) (lf 100616656707719) (lf 58829979623499) (lf 7584161873)) (node (node (lf 7748434236364146507923) (lf 12885540928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11409866894) (lf 118211795902611) (lf 1121531562716496056)) (node (node (lf 32437673631771) (lf 128658296356966) (lf 32437673631771) (lf 32437673631771)) (lf 1107986675685179542) (lf 136903761928345) (lf 3391803)) (node (lf 8191075032088930599054) (lf 1581121) (lf 7047274567) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 12886237248) (lf 112710479126669) (lf 112710479126669)) (lf 7046766601) (lf 14027432139) (lf 1666395641519685682)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 16174686353) (lf 6241820693) (lf 3195139)) (node (lf 102814874558603) (lf 106115288719529) (lf 121510733439131) (lf 3342661)) (node (lf 18143888220177) (lf 581699) (lf 1108012517094375590) (lf 9664315408))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126453501706256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 630851) (lf 136905372803303)) (node (node (lf 17043571204107) (lf 14362001443) (lf 17043571204107) (lf 17043571204107)) (lf 12416589993) (lf 15906513101) (lf 134706483716307)) (node (node (lf 47832447049751) (lf 14362001486) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 14295916693) (lf 3449251)) (node (lf 102815008776331) (lf 136901614297241) (lf 999920078253867210) (lf 3162443))) (node (node (node (lf 9597689991) (lf 10201374744) (lf 9597689991) (lf 9597689991)) (lf 864779649745649816) (lf 98531217785703672605851654) (lf 130307900334283)) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (lf 15772115115) (lf 62127843434569) (lf 16712114419)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 1089971177395601554) (lf 119311441649815) (lf 3490077)) (node (lf 103914654638235) (lf 103916399648923) (lf 14832803997) (lf 3490139))) (node (node (node (lf 110512261243017) (lf 10469769244) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 15638012103) (lf 16175177901)) (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 50033618231379) (lf 2039929)) (node (node (lf 119307280490633) (lf 16643981408) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957927) (lf 66526426882073) (lf 3178801)) (node (lf 1288047087694594062) (lf 106115557187757) (lf 1053968771944571042) (lf 3359091))) (node (node (node (lf 10403045515) (lf 15369224222) (lf 10403045515) (lf 10403045515)) (lf 15503515783) (lf 120410282221707) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 15369502784) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 133605361344659) (lf 15906611389)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558569) (lf 1117012018828214424) (lf 3350935)) (node (lf 1318945) (lf 1441187618644951072) (lf 13208337187768711561254) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 1679561) (lf 136904835915945)) (node (node (lf 43432789794823) (lf 786467) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 15906480269) (lf 135805995344051)) (node (node (lf 118207768879251) (lf 1876046) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 16443482325) (lf 3383707)) (node (lf 120409073868939) (lf 136901614182553) (lf 999919527894007962) (lf 3277139))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 126458200129735) (lf 129758144512202)) (node (node (lf 7674566190327676371080) (lf 119858981978166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 62127843434513) (lf 1117027414004498644)) (node (node (lf 7896026202252887867526) (lf 14630559834) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094107701) (lf 122609976533143) (lf 3440927)) (node (lf 121506572230797) (lf 103366643826842) (lf 14967070879) (lf 3440993))) (node (node (node (lf 1006739467) (lf 131951865233436) (lf 1006739467) (lf 1006739467)) (lf 125355869667490) (lf 14027399305) (lf 925799)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 11879669903) (lf 50033618214931) (lf 1693419988130136120)) (node (node (lf 7969822190145161576596) (lf 15705350250) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135802102669463) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 122606352326811) (lf 12685107373) (lf 860261) (lf 3539315))) (node (node (node (lf 13624369291) (lf 133051511095326) (lf 13624369291) (lf 13624369291)) (lf 3288670247) (lf 128656552321162) (lf 132506990543024)) (node (node (lf 116558702747794) (lf 133053792796736) (lf 116558702747794) (lf 116558702747794)) (lf 11879686289) (lf 1089990970819895442) (lf 15839494332)) (node (node (lf 85232590957988797898440714) (lf 136355683172466) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136281) (lf 1558296054712647706) (lf 3506497)) (node (lf 53328528793629) (lf 106115288670369) (lf 135805324288167) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 1876173) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 15704342563) (lf 87420906365063) (lf 87420906365063)) (lf 10994736873683535806474) (lf 44535523106831) (lf 1108019665060905138)) (node (node (lf 100615582834823) (lf 16241279054) (lf 100615582834823) (lf 100615582834823)) (lf 63225610002451) (lf 1540279456911474758) (lf 3277077)) (node (lf 8043618172539944263818) (lf 1116998273120665752) (lf 53332555816989) (lf 3424599))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 5436416071) (lf 129207784521898)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686315) (lf 101553901283135817486237712) (lf 16712130743)) (node (node (lf 48932092846101) (lf 131956025983066) (lf 48932092846101) (lf 48932092846101)) (lf 7852236853) (lf 9076770979996205891734) (lf 3195173)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 1585320401323098192) (lf 3162467))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 12282306727) (lf 8560262142083443769480) (lf 843855)) (node (node (lf 12013756563) (lf 133053390143546) (lf 12013756563) (lf 12013756563)) (lf 11812552870) (lf 102158438020455122562727954) (lf 1121531563521933528)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 119311441666201) (lf 3522871)) (node (lf 122606218076303) (lf 12953559197) (lf 1941733) (lf 3342709))) (node (node (node (lf 95118293049483) (lf 12482723875) (lf 95118293049483) (lf 95118293049483)) (lf 3288670217) (lf 5167996941) (lf 64329148424243)) (node (node (lf 30238650343447) (lf 14630469699) (lf 30238650343447) (lf 30238650343447)) (lf 16174686377) (lf 7852433491) (lf 2015454)) (node (lf 120407194837147) (lf 66524816023577) (lf 122610379350219) (lf 3195205)) (node (lf 35736342749201) (lf 106115489988768) (lf 1108013067185963174) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 10201186328) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 47834058006599) (lf 9150666052578913616040)) (node (node (lf 10671480967) (lf 16241680498) (lf 10671480967) (lf 10671480967)) (lf 102815948431499) (lf 5302181903) (lf 66528306159701)) (node (node (lf 118208171532435) (lf 14362124374) (lf 118208171532435) (lf 118208171532435)) (lf 133602945163411) (lf 122610110882003) (lf 3522841)) (node (lf 51129237069845) (lf 1414163272303001626) (lf 121510733455517) (lf 3293529))) (node (node (node (lf 110511187370119) (lf 10469531676) (lf 110511187370119) (lf 110511187370119)) (lf 368681) (lf 7047028745) (lf 15906726093)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 114912656949392) (lf 16577781975)) (node (node (lf 84122774184073) (lf 15435874400) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501828646) (lf 53332287348821) (lf 3162407)) (node (lf 8117414157133615890572) (lf 33539064438813) (lf 12986944727638820388896) (lf 3309929))) (node (node (node (lf 9597722763) (lf 117658348077086) (lf 9597722763) (lf 9597722763)) (lf 127005875314855) (lf 58829979639883) (lf 7584161841)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 120410819158163) (lf 1121530463204868280)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 1107986125593821334) (lf 1117012018962530504) (lf 3440955)) (node (lf 999887088878043286) (lf 11806208974138999439392) (lf 7047274535) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 548899) (lf 112711552966797) (lf 112711552966797)) (lf 11879653543) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 47830836371475) (lf 15704342595) (lf 47830836371475) (lf 47830836371475)) (lf 106114751766673) (lf 7852433429) (lf 3227907)) (node (lf 120407060603019) (lf 106115288719513) (lf 121510733373595) (lf 3162439)) (node (lf 35736342732825) (lf 614467) (lf 1908841) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25c632786511221 0x1caa4b9c44b0835 0x25d63b4872b8fd6 0x25d41f24977838a) (w 0x250c2a6882e92f3 0x5b40e2497b92da 0x1dc6386877092fb 0x1c2c3b7497f87ce)) (q (w 0xeba4c0c73107ce 0x1f7c3ee498382ae 0x1f8a4c3c76d130b 0x262639986cf0e1a) (w 0x106a4c5c5c50be9 0x1f7c3d7498d8aae 0x16f43eec7dd131f 0x7ec2de49918d9e))) (q (q (w 0x265639587ac9327 0x1fac3ed49978392 0x266e3f587ac9333 0x1cea3adc7eb0eb5) (w 0x1034121877b0f56 0x1c2638487ba933b 0xd6a3ddc9990e9d 0xa1430f499986c2)) (q (w 0x26862708586933f 0xb72399c70d0e65 0x1a1c31749a3854e 0x269e0ab83b0934b) (w 0x213a4d4c31d0759 0x25f24d5c9370b2e 0xeec42749ad820e 0x12d410585bc935f)))) (q (q (q (w 0x26ce08c85389363 0x26d6326865312bd 0x7ec4dbc16d038d 0x7ec0fb88029373) (w 0x8ec19080149377 0x1d2e3f2874a937b 0xcfa4dfc12703c9 0xa402549c186d6)) (q (w 0xb6403586329387 0xa74178863d138b 0x260e1da8982938f 0x27260fa80f70391) (w 0x272e15c82bd0dd5 0x19aa4e6c75b0ed1 0xf5c0dd49cf8c72 0x274e13285f693a3))) (q (q (w 0x1a9c34b49d58c0e 0xf944ba81c893af 0x276e30986d693b3 0x78a4eec6bf0ded) (w 0x222400a49df822a 0x524f1c09d13c3 0x1ec24f2c875013a 0x279e3b787b18f66)) (q (w 0xc1c1fc49e98b76 0x1c1e383875293d7 0x1e823a9c9950b75 0x27b63d687a18fd6) (w 0x1d824f7c3d7037d 0x1fa43ae49f18e16 0x1e9a4f9c72d0ebb 0x223400a49f193e2))))) (q (q (q (q (w 0x27d64f483e4911b 0x5243ec87d0029 0x21e400a48919122 0x1c5c3e1873890f3) (w 0xfda4fbc0e30486 0x27e61ea86ef0586 0x26324fdc389049d 0x99416b498d8aa6)) (q (w 0x138435d853093fb 0x28064f383e493ff 0x6560cb800f0329 0x1b3a0cbc7eb0e9d) (w 0x65c3b44a03930e 0x281e3858754940b 0x1ba2504c7310686 0x1e5a505c5d70bb2))) (q (q (w 0x283e3978a0d8fbe 0x1fac3c94a118a36 0x1cba509c7db0f27 0x281c1a24a158e0e) (w 0x21d400a4a178e62 0x286e17683f69433 0xdac4954a1d87aa 0xd7a50fc8df115a)) (q (w 0x168420d4a2184ca 0x22b42a188be9447 0x1e4c3d64a259162 0x1c2e3858730944f) (w 0x22c4471836b128d 0x1d643f387368e63 0x222412747598486 0x1dd420648899242)))) (q (q (q (w 0x8e411d83ac9453 0x175c2ec86ea9457 0x27ee51589fb145b 0x28ae436865110b9) (w 0x23b4517c65111b9 0x90c382873c9463 0x1cf635e86f68e0b 0x782519c06705b9)) (q (w 0x42c0ef4a35813a 0x1b6a51cc183146f 0x176434a4a3b8d4e 0x28fe1e583ae947b) (w 0x229443a8a390029 0x29060c581e490eb 0x290e11b823b06bd 0x19aa522c2a705ad))) (q (q (w 0x2740f24a478c8a 0x18ca525c1871493 0xbec1f94a4d854e 0x29463ae8750949f) (w 0x18c2529c6a70d29 0x6140ef4a558b8a 0x29663f487a294af 0x29762b78a5b8f2a)) (q (w 0x15ba52fc5c50d35 0x1a9c36b4a61899a 0x181c4914a638d62 0x182c2fd4a65924e) (w 0xc041fb4a6784b6 0x3ba535c3d514d3 0x7220d9c5110366 0x19344354a6d9422)))))) (q (q (q (q (q (w 0x9942fd4a6f90da 0x29ce13282dc94e3 0x29d6434865710b9 0x29de42e865510d5) (w 0x29e646883bb1095 0x28aa53dc9810391 0xec253eca750c0e 0x52519c2a51466)) (q (w 0x248a521c6c31486 0x5253fc9070cae 0x17643494885910a 0x137429a4a818ba6) (w 0x113430e4a838aa6 0x2592542c66f0cda 0xb6a543c6530c9e 0x212a544c25705e6))) (q (q (w 0x2a2e468886902ba 0x2a362ea85d90db1 0x2a3e22584510ce1 0x2a4615c82c70c65) (w 0x1f2a549c2490729 0x1a405647cb8fbe 0x1fac3e3406380c6 0x77a3f5c7690fbf)) (q (w 0x2a5e08a8a958422 0xe4a54cc4d90a65 0x11fc2374a9b8492 0x1d4254ec5890b1e) (w 0x2a863e48a9f8fd2 0x115a2dfc7dd0b7d 0x1aec4b04aa3851e 0x1ae44944aa58d7e)))) (q (q (q (w 0xf8a552caa51246 0x27341cf4aa78ed2 0x1be2555c3e31553 0x1c39a8aad8fca) (w 0x17fc3664aaf8486 0x1a7e34f86ce9563 0x1f22559c54d0d9d 0x1f1c33d47c98fd2)) (q (w 0x14340774ab58e1e 0x2ae62298048956f 0x2aee4b186bf1255 0x2aec35986b51245) (w 0x25a41b588ea9577 0x1ac435a8928957b 0x25bc35d892a957f 0xc3c1ab496f957e))) (q (q (w 0x1bec37c8006957f 0xe7452883448df3 0x2b060c288908df7 0x1eee1a187bb0da1) (w 0xb7416d82b70559 0x8dc11c82dc9587 0x20c2561cac3158b 0xe82563c36906d6)) (q (w 0x62c2c44ac9939a 0x1c3638687629597 0x16fc3b1c36f1565 0x174c2e445bf8a9a) (w 0x1bc31b4ab3847a 0xf9c4714acd80da 0x19bc22684be959f 0x1ac31b4ad18cda))))) (q (q (q (q (w 0xdac1f34ad380d2 0x2b5e31c863095ab 0x2b66128829505b9 0x1bb256dc2a705b1) (w 0x2b7e34e8add876a 0x1ba2570ca51067d 0xdac42c4ae38c72 0x1adc35a88ac95cb)) (q (w 0x2ba618a867e95cf 0x2bae35986b10b91 0x2bb635e86c10b91 0x77a511c59d1445) (w 0x28141a04aef81aa 0x2634087853295e3 0x2bd634e86ec95e7 0xb6257bc18d0b11))) (q (q (w 0xb6257cc2bd0586 0xb6257dc2b9057e 0xcc1354afd84fe 0x2bfe16c82dd04fe) (w 0x2c06561806d05b9 0x2082581c315073d 0xcec50f836f0432 0x2c1e1be83f2960b)) (q (w 0xeca584c6090cd5 0x143c3774b0b8316 0x1e363f2878c961b 0x1a743674b0f8eea) (w 0x1e1e3f287869623 0x24240c2809f1109 0x1bd40f181df00ce 0x2c562ff86d09627)))) (q (q (q (w 0xd0a58bc3cb0dd9 0xdbc4784b1984a2 0x2c76270858e9637 0x2c7e01980370a75) (w 0x1872590c5090835 0x2c8e335866f0516 0xe5a54fca9f0f45 0x1f1c33c4b258492)) (q (w 0x140c20d470f8e1e 0x2c9e2a386ce8f8f 0x1b5c36d828f0c35 0x2cae14586dc9653) (w 0x52596c2a905b9 0x2ab43ba4815902a 0x6d23bac40d000e 0x52556c07707a6))) (q (q (w 0xa1c1ca4245848a 0x782597c3f707ea 0xf4c0df4b318126 0x2cd618e835e9667) (w 0x1bba59bc31d0765 0x142c3744b39876a 0x2cf6386839e9677 0x2cfe48d81651085)) (q (w 0x106a2e3c5d30b8d 0x10c2022c24b008a 0x28042dc4b41888a 0x2d1625a85bc9687) (w 0x2d1e2d084650b15 0x1a4a4d9c98d1365 0x1ac451d4b498a1e 0x18642aa86d69477))))))) (q (q (q (q (q (q (w 0x1b5c14786da9697 0x2d3e4ca85b8969b 0x11fc2c44b51838a 0x3e40e24b538b1e) (w 0x2d5e18e869a96ab 0x17225acc7e90e59 0xd022e4c6bb0d7e 0x133418a856f153e)) (q (w 0x116c2308774953f 0x113422185fa96b7 0x2d7e4f983a096bb 0x16242c3806f08dd) (w 0xd0450a81c896c3 0x280e50183e296c7 0x16c445784cd1159 0x18b41d94b658b5e))) (q (q (w 0x2da6183866c96cf 0x16f25b5c6070ce1 0xfd25b6c51b144e 0x2d643d14b6f843e) (w 0x5b42b8897d0f47 0x133c263877496b3 0x2dc635986d8899f 0xb7c5b9c5ff0ce1)) (q (w 0x2dd61bb83e70da2 0x96c00a829b049d 0x26542de4b7784ce 0x12b45bdc1c716f3) (w 0x5740e24b7d8116 0x3e42a28a1096ff 0x13642364b8196aa 0x9c0254b838836)))) (q (q (q (w 0xb72013c0b70166 0x27b42dc4afd95fa 0x1d9c3c44b858ade 0x1e2600384630e06) (w 0x78a5c3c63f0c5d 0xc7434a4b89842e 0x2e360bb81e09717 0x1e6a5c7c21703b5)) (q (w 0x2e461a08a07940e 0xd025c9c3b50761 0x2e560e28a15942a 0x16e25cbc3d707e9) (w 0x7223cbc797131e 0x7124c7c519141e 0x28440e24b9996f2 0x2cda5cdc1071423))) (q (q (w 0x182c2fb4b9d8556 0x12942de4b9f84be 0x2e8e18283f89743 0x10325d2c38306b9) (w 0xf5c5b7477d8efa 0x2ea635d86f6974f 0x16ea3a7c99b0e9d 0x1ac437b499b8942)) (q (w 0x1e6e3d9879a9757 0x14d23abc7730ead 0xfe25d6c531006a 0x1d5c1a24baf851e) (w 0x2eb421985309763 0x16ec4ca81c69767 0x2ede4f685ba976b 0x1f525dcc1070389))))) (q (q (q (q (w 0x1034351877b0f56 0x2ef6143835c9777 0x2efe3d78a0d0a31 0x2f062fe803506bd) (w 0x183c2fb82810db9 0x2f1612f85f69787 0x10c25e3c7ad0b6d 0x2f262fa85f7006e)) (q (w 0x267e2fa899f0bf9 0xd725e5c6070dad 0x1a9c3744bcd8702 0x2f46142861a979f) (w 0x10325e9c16d0ae1 0x1f74365477b8ef6 0x2f5e25c866e97ab 0x1e9a587cb0f0819))) (q (q (w 0x63c2c747a78f66 0x2f6e083834097b3 0x11b25eec59d0dd1 0x2f7e318862f00e2) (w 0xfca5f0c98707c5 0x17fc3364be3876a 0x2f9e25085bc97cb 0x78a5f4c6070cd5)) (q (w 0x71a5f5c1df00ce 0xe0436d4bed8116 0x270e14189c297df 0xca22e3c23d0b8d) (w 0x176435743298476 0x172e11e85ca8d5f 0xab2193c23b064d 0x8dc13542ad8472)))) (q (q (q (w 0xc9611d832484d7 0x192a191c23b0645 0x175430d464b8bae 0x187e2ea861e8c37) (w 0x29c230ec5d50c39 0x16b458e4a718d82 0x2bae11e8aea963b 0x2d5a576c23d15d9)) (q (w 0x8f42e44b578d7a 0x2f2e3598bca8b93 0xa5a59ac6bd1669 0x173c30242318462) (w 0x18162e886a2852f 0x1a92231c3ff08c5 0x8cc18c46a38ba2 0x94e11782528633))) (q (q (w 0x134a26bc40109ad 0x100426a44d38802 0x956117825489ab 0x170a213c3fd084d) (w 0x43c54145c3846a 0x2a0e35a8b4a8d4b 0x27ea596c09d1659 0x2c1449549fb8796)) (q (w 0x2b165628afe960b 0x2dda57fc6b31785 0xffc3c44b4b8472 0x2d6e1ff8b5a8f13) (w 0x1a267c401099d 0x1c0c00347018e02 0x1bf637e80068e07 0x90a003c6ff000d)))))) (q (q (q (q (q (w 0x1cdc12146ff8e6a 0x1cde39c82428e6b 0x1032121c73b0485 0x1de420647398eee) (w 0x11063c28440881b 0x1c9232cc7c50cb1 0x1ecc38e47258fd2 0x1c9e3d987268e3b)) (q (w 0x1ca238fc7730e3d 0x1f943db47298ee6 0x1dce3f2877e8e77 0x1bf239fc7e50e7d) (w 0x1f9c39a46fd8fce 0x1ce63f387388e6b 0x1cda003c7d9000d 0x1f0c20647378f86))) (q (q (w 0x1c663d58718881b 0x1c023bbc7ab0f3d 0x1eac3bd47018f56 0x1c0e3b387028ef3) (w 0x5211bc2370029 0x8b400a423d847a 0x8e611c8014845b 0x5211dc23b0029)) (q (w 0x220400a4247848e 0x1dee42980148ecf 0x523bfc8950029 0x227400a4785913e) (w 0x1eae41b80148f3f 0x523d9c8a30029 0x1fcc00a47b79132 0x36006824e802b)))) (q (q (q (w 0x93a008c011049d 0x100c2e140138026 0x174c2e5424f8b9a 0x172e0fc8b7c8b87) (w 0xe7a3e1c1f51701 0xd2419147c58eba 0x44006823a8fb3 0x1f9e1dd83e28fcb)) (q (w 0x26723f4c48b0cdd 0x1c043a647f38872 0x1b3c50985188e9b 0x1f163e2872c906f) (w 0x2ee2429c9850da1 0x1914591488182be 0x22662818b48912b 0x227634a85050d35))) (q (q (w 0x227e37682c70c95 0x6da451c175075d 0x2d260b981e100be 0x13aa5bbc3d307ed) (w 0x36c2754b7d81aa 0x2f0e38187b89703 0x261e1f389870da1 0x19bc33582df0bfe)) (q (w 0x2fce262869697e3 0x2c0cc4bf5861e 0x2fe6187899897ef 0x14ea5f1c36117c5) (w 0x1dc41f14bfb885a 0x20de07d883697fb 0x2e525ffc5050dd9 0x3ec28c4c01862a))))) (q (q (q (q (w 0x301601782369807 0x2d6a41bc36f106d 0x18e45ef4c07883e 0xf8c56f86ce9813) (w 0x1e743c987710fb6 0x302e36086f695bf 0x1ef639a87bd052d 0x78a5e1cbc3049d)) (q (w 0x1da45ba4c0d812e 0x303e397872b130a 0x227e356889f0dd1 0x19b2608c6ad0dd1) (w 0x3340764c138c7a 0x14ea60ac1bf0376 0x1abc3744c178062 0x306e23f862e9833))) (q (q (w 0x135260ec2071685 0x117c2b644d5961e 0x307e24a85b6961f 0xa5a610c5b10ded) (w 0x16a420d427b84f6 0x97c5d24c238b4e 0x2cee2848b3a974b 0xfda612c20d07c5)) (q (w 0x3542774c2787ae 0x17d2614c5390a62 0x10a435f8c2b8c12 0x30be35f8b22985b) (w 0xf5c618c30b07ed 0x30d62e28c2c9867 0x30de22384430cd5 0x30e6337844d0cd9)))) (q (q (q (w 0x18ba61dc30b0ce1 0xccc3024c3d8b8a 0x136c34943338da2 0x1b2a61fc6bb0d56) (w 0xf5c1fd43338666 0x3106110830b07f7 0x1b3a621c4290bf5 0x134a13dc6cb04f6)) (q (w 0x32633d86790192 0x134e31d84650c5d 0x16e25fdc12917f5 0x1ed2622c3e313ce) (w 0x11a42c54bfd97fa 0xa4e0208292988f 0x31260c784690b19 0x1bda625c74304a9))) (q (q (w 0x111c2fb4c4d8d72 0xf2c1d84c4f8bfa 0x314e37283ae98a3 0x30725dfcbbf0b71) (w 0x26945714c1d8776 0x1b8434949a58c72 0x30f423f8bde98ab 0x1a243754c3d8b8a)) (q (w 0x94e39f825298af 0x316635f842d0a71 0x14c262dc3270765 0x1d4c0e24c5d986e) (w 0x112c22889ce98bf 0x317631c8c5d18c3 0xaac631c17d0761 0x319e3b483e698cb)))))))) (q (q (q (q (q (q (q (w 0x145a634c0d706b5 0x1ae44c54c6b8846 0x1afc2148c289317 0x11bc2c54c6d8822) (w 0x2f7c3048ab298df 0xd62638c639139e 0x3ba639c6bd063a 0x32e0a981550196)) (q (w 0x106a63ac6b30ded 0xfe263bc5a30b3e 0x19143744c798616 0x31f6194835e98f7) (w 0x106a63fc12304d2 0x2f22640c5550aa2 0x106a641c5f5088a 0xfe2642c55d0ab6))) (q (q (w 0x12144b94c87871a 0x2a4437749738a12 0x11945c34c898c82 0x19041e786ee970f) (w 0x32362d686f69917 0xeb41d880d7064d 0x7d407c8b6c991f 0x19041ec86ee9923)) (q (w 0x183c1c286dc9927 0xa1c36e4c958d66 0x325e31c86150cda 0x2d02324c6490ddd) (w 0x13346354c99806a 0x326e250866e98d7 0x2f3a64ec4e70d35 0xb1c3764c9f9446)))) (q (q (q (w 0x328e07b81c49943 0x329624584810b0d 0x106a653c7b10b79 0xe1c36d4ca9890a) (w 0x32b618e83ae9957 0x16aa657c07b0159 0x1a9c5e786eb07a2 0x32ce32386ea9963)) (q (w 0x2e063498b810d29 0x109a30dc28b0c35 0x1c0c3c487830816 0x15bc011805b0186) (w 0x8e28c85170ada 0x1d2202dc26f1339 0x118a205c2eb0e6a 0x1a8a3a4ca290f0e))) (q (q (w 0x1e0e33c867f065a 0x300a3c4c6410dd5 0x227c20d4c038a8a 0x32d637086d6913f) (w 0x30465118c110835 0x162a65bc2890091 0x13340114cb998ee 0x318459d855e8047)) (q (w 0x17043874cbb8c72 0x1b4432f83e68e1f 0x1f763ee85b8997b 0x1c1265fc4110b55) (w 0xeb2660c2e305ce 0x19dc1a04cc38796 0x331e08381c8998b 0x2c82664c4a1139d))))) (q (q (q (q (w 0x63c5ce4ccb88fe 0x33363548692973b 0x18e46308b3b0835 0x333e4bf87b49677) (w 0x334620784150abd 0x2da2669c21507ed 0xc841d94cd58c16 0x1f1e23f87c699af)) (q (w 0x1eb43c987a10045 0x1de43ea40238b72 0x336e1b08b1099b3 0x162266ec5430b79) (w 0x14042774cdf89be 0x338e13f85fa99c3 0x30625eacbd50b79 0x1b72672c4150c8a))) (q (q (w 0x339e359860f071e 0x1462674c4150c95 0x133428b4ceb899a 0x33be4de83ae99db) (w 0x2d8a678c11d03bd 0x3ec54f4cf381ee 0x33de06d84ec99eb 0x19aa67cc38b0db9)) (q (w 0x33ee32286e90da6 0x1bda67ec2c30dd5 0x44c0f14cff8d6e 0x340e24180809a03) (w 0x1b72682c1650add 0x35411b4d078d6e 0x84c3fa4d098066 0x19544554d0b9072)))) (q (q (q (w 0x333c2de4d0d9172 0xa941d84ccf86ee 0xcc406089f69a1f 0x9d415a813709f6) (w 0xf940d281a30ade 0x1dc439487a107c6 0x4de1dd87b50f5a 0x22c213ac1711431)) (q (w 0xddc45f4729840e 0x344615383b293ef 0x18da689c06d0471 0xbe416d4d158b8a) (w 0x346614a82d89a2f 0x22c213ac17304e9 0x84c41c4d1b840a 0x1fd268ec7f50b2e))) (q (q (w 0x5a43814d1f85fa 0x165c60e4d2182ce 0xedc1b883e29a47 0x34960c5858e86e3) (w 0x2862520c6f51481 0x349e45a80130022 0x194445c89cf1175 0x22ac22584510caa)) (q (w 0x34ae35c85fa9a53 0x2e12696c2fb05ad 0x346934d2f8b2e 0x1424280858c9a4f) (w 0x189c2e5841b02ae 0x19ac2fa87f50c76 0x22d45b5860705fa 0x1bd46868d290a7a)))))) (q (q (q (q (q (w 0x22dc2d788551162 0x16b465d88ab0cae 0x172c68f4d319a1a 0x16c4455885502be) (w 0x16a44588cbb1072 0x22d459d853d19ca 0x2acc60d8ae29a3f 0x347c60dc6070da6)) (q (w 0x2cec3378d31115e 0x343445a89cf0c72 0x18e460d8b3a9a3f 0x306e68688b5139e) (w 0x1bda698c6391a19 0x306c6988cbb185e 0x347c6868d29116a 0x30be32b88aa9837))) (q (q (w 0x1a4a68fc5ef05ad 0x18ca698c50b0a02 0x30bc45b4d33859e 0x19bc1668a549a6b) (w 0x17f4698841b0c76 0x306c69a86b90b8a 0x306e6868d29116a 0x34de45d86511155)) (q (w 0x26416d4c1b9836 0x34ee0b685ca9a73 0x25cc6268c7519c9 0x22ec32b88b7116a) (w 0x19b269ecc1b0ca2 0x215269fc5fb059a 0x16b42d888af1a76 0x18cc69f86070abe)))) (q (q (q (w 0x29344528d3d0dea 0x121c23e87f51162 0x34a429e84150972 0x22ec32b88b71836) (w 0x2b8c45d4d3d8ca2 0x34f420d850b0ca2 0x22d460d89731a52 0x34f615383b09837)) (q (w 0x34c260dcc1b1155 0x19a416d4d3f8b8a 0xbc416c4d418bda 0x2be657c866c9a87) (w 0xb7260dcc1b1a19 0xaa46a2cafd04d6 0x291e3038a469a8f 0x2b8a69fc6b91a7d))) (q (q (w 0x17ac3354d498a16 0x33b42668a5c9a97 0x3536513899294bb 0x29b26a7c3770d9d) (w 0x2ce41f24a6d81f2 0x83c2de87b50ee2 0xb7c17d87f5114e 0x19b425089730972)) (q (w 0x22c429e863b17d2 0x22ec32b88b70c0e 0x22ac32a88b90ca2 0xbf416d4b39916a) (w 0xb726a9c4bf1aa3 0xdc6a98be90c52 0x32042188bc90062 0x22d435986071672))))) (q (q (q (q (w 0x195445c8c1b1a52 0x194445d8657116e 0x96c2fb40379156 0x106c2848d489673) (w 0x195445c8d29116a 0x34a645586511176 0x334429285230ded 0xde01b8d291836)) (q (w 0x1b12292c50116f9 0x15b25bec5c70d32 0x28624f6c5b913da 0x11b260dc1870306) (w 0x34a631b86310902 0x158e2b184110ac9 0x349a2b2ccd90665 0x7d44584cd9916a))) (q (q (w 0xe241fc4d2790aa 0x2dda6a9c3051a93 0xc841d74b7785fe 0x1acc35f8a249aab) (w 0x151457388be9aaf 0xf4c66c4ae78a9a 0x6ec06681be9ab3 0xa4422a80269ab7)) (q (w 0xb0c3774027816e 0xa141354d5d857e 0x28644de8c9c9abf 0x358e10d83f89ac3) (w 0x33626b2c25b05ad 0x35c1d64d67878e 0xafc3374d698762 0x35b61c48cd89ad7)))) (q (q (q (w 0x1aba6b7c15f038d 0x20ca6b8c6830a0a 0x288c2c44d73840a 0x35de18a867a9aeb) (w 0x17f42ff82510f75 0x14242c44d798bea 0x9241788a849af7 0x35fe23e84be9afb)) (q (w 0x35d26bdcd7b0835 0x360629d8535088a 0x14e2564cac907c9 0x4944484ce199c2) (w 0x3616069823a9b07 0x295a6c3c3230d35 0x11142194a57823e 0x138c6c4c53b0a6a))) (q (q (w 0x3636270869a9b17 0x35ea6c7c2a518b5 0x9941ae4d7b96a6 0x8e411b82dc9b23) (w 0xeec10183e49b27 0x2b060c48ac09b2b 0x77a570cae1073d 0xecc4624d97823e)) (q (w 0x17ea6ccc30f062a 0x47c40a4d9b88a2 0x16944214d9d9042 0x36860c481e09b3f) (w 0x1bb4375848b0b55 0x369618a867c9b47 0xcfa6d3ca8d12b5 0x17345574da9862a))))))) (q (q (q (q (q (q (w 0x111c29c4dab8806 0xc42fe444788a2 0x10a46bd4dad805e 0x162a6bdc53b0a6a) (w 0x36c60bb8daf8b4a 0x36ce091811d13c1 0x2f6427685030b15 0x353e2a38d4e9b6b)) (q (w 0xd741ac81231b09 0x36e628184ec9b6f 0x10442ce8bff1ae9 0x36ee30385f697ff) (w 0x2e2a6dec4a116e5 0xe941914dbf8d4e 0x1ba4375847f0c6a 0xe9431a4dc18c7e))) (q (q (w 0x18d637486eb0af6 0x1bb26e1c5810ded 0x18dc1d286f70aea 0x32045c083231b86) (w 0x1a5434980db1b82 0x370e3588d310d4e 0x175c19186351961 0x36c6e08d311b86)) (q (w 0x1a9c35886950d26 0x19041e786ea8c6b 0x1b5c19185d50fca 0x1a4c06d8635169a) (w 0x18d635886a70d2a 0x370631884810c6d 0x1fe26e1c1070a31 0x3716471885903f2)))) (q (q (q (w 0x231442e815d1081 0x21b40ae884e9b8f 0xa1c36c4dc991aa 0x373631e86309b97) (w 0x79c05b89bb1b89 0x37460838b629b9f 0x255c008800d0f09 0xbcc176800c8f0b)) (q (w 0xbcc17687e49ba7 0x4400688789bab 0x27c0f14dd7919e 0x28da6edc1111bb3) (w 0x8dc16b4ddd830a 0x377e008800d0472 0x30126f0c7b10f99 0x301616c82d700ce))) (q (q (w 0x375a6f1c4cd1709 0x61c1d84dd78026 0x379e6b48c049bcb 0xec26efc0131bbd) (w 0x37a614c8de79bce 0x37ae2be850309dd 0x219c00680110ef5 0x1aba6f6c8670026)) (q (w 0x1bbc6f7c6eb0a1e 0x44009887c9be3 0xd7a6f9c8e7001a 0x21f26fac263022e) (w 0x8e26fbc09d013e 0xb5c16d829b013e 0x1f743674df985e2 0x60c0c3887c8fbb))))) (q (q (q (q (w 0xecc15c83ae9bf7 0x37fe62784309bfb 0x17da700c5c50bf9 0xa0416b4e038b8a) (w 0x37bc6454e05850e 0x17f2645c3cf0c82 0xf3c6474def883a 0x382628184ea9c0f)) (q (w 0xaf4586cb0d0d5d 0xfc0a64e0b9396 0x328665086e89c1b 0x2b0a707c0d706bd) (w 0x1ba2708c2dd053a 0x105c20c85d70b56 0x191c6be4e138bb2 0x385e32086309c2b))) (q (q (w 0x2bec1d84e19853a 0xa0416a4e1b8532 0x12d448a42d5850e 0x60c4484e1d895a) (w 0x20ea70fc8cb030e 0x19b2710c8cb0b2e 0xa041354e238c72 0x389616c82d7013e)) (q (w 0x3622713c1711b2d 0x60c6cb4e2989ca 0x27400a4d978b62 0x4a715c09f0136) (w 0x27c0f24e2d879a 0xd7a718c1251c5f 0x32719c6c304c6 0x12b42de4e358716)))) (q (q (q (w 0x38e619383ae9c6f 0x203271dc29f0761 0x1baa71ec919095a 0x1e5c6754e3f8d4e) (w 0x2d424480828f2f 0x1ac58e4e41815a 0x54c55b814a9c87 0x3916245864a956f)) (q (w 0x52a668ccd1029d 0x42c0ed4e478512 0xa9c6944e498306 0x39362a288e29c97) (w 0x2df2727c2a70c6d 0x38146ef4b7d8d72 0x17545e44e51878e 0x2bbc54e4e538826))) (q (q (w 0x3812577c00f0b5e 0xe2c1fc4e55854e 0xa9c35c85c69caf 0x3646b486990d2e) (w 0x39143764d559aaa 0x15f47044e458dd6 0x382634a86990d76 0x39666d6826705b5)) (q (w 0x1dea72dc2591a71 0x12f272ec099012a 0x198e243844d0cc6 0x397e016803305b5) (w 0xd741ac8e619b0a 0xbc46f64e638dea 0x143c6544e6585ee 0x399e1e783ac9953)))))) (q (q (q (q (q (w 0x2acc6e6c29d1b99 0x2f42734c31f0026 0x2f4636c86db08a2 0x39ae234817f0b15) (w 0x1306260840f0985 0x19b2261c415097d 0xb0c16b4e6d850e 0x12ac2dd4e6f857a)) (q (w 0xb6c03482ac9ce3 0xa041248e051ce7 0xc246f64e75850e 0x10c0a64e778606) (w 0x39ee1e583f29cf3 0x32a63758ca90ddd 0x30e273ec6070cd9 0x29da73fc64705e2))) (q (q (w 0x12fc6bf84851912 0x150c5ea4e819cfe 0x15c422c8a909d07 0x16ec3d687a114ee) (w 0x3a16103859702ca 0x161c6ba806f0321 0x204435f85ad0d4a 0x2f542a1854d10be)) (q (w 0x219c3368a850bfe 0x1ba4282869d10e2 0x3a144308c110b3a 0x12e4431841b040e) (w 0x215c41988591d02 0xf3c1ec82bf07aa 0x219c2508e7f1952 0x21a2740c6470492)))) (q (q (q (w 0x1b847364e858ca6 0x39b630a8b4d0dba 0x25cc30a82870ce1 0x1b843354e8790ce) (w 0x39b44b98e870db2 0x21aa736c61510ce 0x3a267118e878ca6 0x3a2e35988691cca)) (q (w 0x39ea736c6151cda 0x17dc53a4e8d8716 0x325c36e82810b86 0x185474586a70c2a) (w 0x341e1c28d069d17 0x1b7c43482871d11 0x3a2630a8e8b1796 0x37b2745c6390dd5))) (q (q (w 0x18546f64e899d12 0x39b67368dec9d1f 0x16f2748ce650ce1 0xed4431820f1402) (w 0x128429e88671952 0x199c3f888590896 0x3a4416f8e77060e 0x1b6435b88548ccf)) (q (w 0x1dc41f1836106d2 0x280610685bd0f6a 0x21641c58b711d09 0x1ab437683b51402) (w 0x321420d881110c6 0x19b4711864510d6 0x128429e88670cce 0x3a246f68e910896))))) (q (q (q (q (w 0x15c2333ce6d1d1e 0x12ec20d4a0188be 0x25fe16f897e9cdb 0x10ca73bc1810b11) (w 0x30a62778c290016 0x262a742c4510c3d 0x17da744c451088a 0xaa431b4e8f8c1e)) (q (w 0x35ee2d68d7a9d23 0x96c2fb860b1455 0xa742e286b91bda 0x3a5631c8a2a9d27) (w 0x3a4e2e28e930c62 0x19ba41bc547106d 0xf643794e819d02 0x151c40b46f39846))) (q (q (w 0x151c4124e97917e 0x15144a34e998a86 0x208274cce991062 0x237a74dc91d0a9a) (w 0x383c6784e4d9c9a 0x36c1944e0f823a 0x62411b468b8d16 0x3a6c4954e9d830a)) (q (w 0x15144834e9b9d32 0x15144164e9f903e 0xf541f94ea19282 0x1a416b4ea385da) (w 0x3a961768dec80d3 0xd741ac80d30651 0x3aa61e98dec9d4f 0xb6a4e2c2a91389)))) (q (q (q (w 0x123c040406980d2 0xc1c1808dec9d57 0x3abe1c58dec9d5b 0xb6a437ce9310dd) (w 0x1a6a758c28b050a 0x1aec6c64eb38d62 0x328e0f48ca29b1b 0x3a6a75ac65712b9)) (q (w 0x377a75bc53d0dba 0x3ae62e985c704b6 0xebc1d882a51b09 0x3af622480489d77) (w 0x26ec3f8820f10c5 0xbfc1828cd89377 0xeec10389f49d7f 0x42c0888a1893eb))) (q (q (w 0x3b0e20a85609d83 0x174c5754ec5881e 0x2bb62e98aec95d7 0x14922e4c5d30b91) (w 0x3646f545218a42 0x340e0328d028a4b 0x36ca4ffc5ad13fd 0x16c44df4db3824e)) (q (w 0x35b61bf8d6c937f 0x36c26e2c9bb1b89 0x88c6a94db18b5e 0x355e3608d569aa7) (w 0x3b02529c6b114a5 0x1b045fd4deb8226 0x2f763558bdc97f7 0x295a5c6c5af1719))))))))) (q (q (q (q (q (q (q (q (w 0x1af46df4a578b62 0x1f9600987e49b7f 0x37725f7c6b717dd 0x93470a4ddd8b5e) (w 0x3b0614e8d429c2b 0x36aa719c1291c65 0x100426a4235846a 0x31fe0058c7e89ab)) (q (w 0x1d22648c5451921 0x7046e7474987fe 0x2ffe20c8bfe9b57 0x1bca5e8ca8d17a1) (w 0x61457746f3849a 0x35561908d5495df 0x35f263fc6c118fd 0x3c6c74d7d849a))) (q (q (w 0x31c62078c709b1f 0x192a09bc165026d 0x1c4c0484dcf857a 0x1a143574ec7800e) (w 0x375e4678dd69d93 0x31f260bc02d182d 0x2c0c84ecb84c6 0x16442c44ecd8012)) (q (w 0x19b424384be9d9f 0x16c44ee4ed18ce2 0x165c0b28de29da7 0x2fde0048bf69bc7) (w 0x3b563f784ad1081 0x1c476bc2bd0559 0x1a476b4ed98c56 0x11f42364ed785ae)))) (q (q (q (w 0x3b762d786f69db7 0x2f7a761cec3097d 0x3b8620b8edf8bae 0x175c3364ee38ba6) (w 0x10cc29c4ee58baa 0x3ba62de88629dcf 0xb1c15c89fd1af9 0x99412b8a849dd7)) (q (w 0x3bbe35386d89ddb 0x33c2778c6a717a1 0x9945e84ef382e2 0xc7c1af4bd18d6e) (w 0x2f441ae4ef5823a 0x80441e4bd18d6e 0x3be60368c049def 0x187e2fb8c4f0c3d))) (q (q (w 0x31a608e8c6919e1 0x76a77dc17303c1 0x3bf604e82d900da 0x77a77fc3d51111) (w 0x3844ce4f018226 0x2e5e10a8b969e07 0x3c166db8263046d 0x12bc4854f078026)) (q (w 0x1b046c84f099006 0x3c2e75483f49b23 0x44786c0131b25 0x3c3e17682f31ba6) (w 0x3400880130f65 0x37fc2fe4f1192b6 0x24b4675891c9bff 0x379a4a2c9451e27))))) (q (q (q (q (w 0x191c7404f15854e 0x3c5e14e82d69d03 0x377a78cc0670141 0x1adc5e64f1b878e) (w 0x2c1e1838b06979b 0x19ba78ec6290cd9 0x191c3774f1f8c8e 0x19e626686789e43)) (q (w 0x3c8e3238b0d1965 0x3400880130479 0x4c11b4f258ba6 0x1cde39b87649e4f) (w 0x1b323b2c2f307e5 0x13845d646018c02 0x5643814f298d76 0x1af434b415982b6))) (q (q (w 0x2f662348bd882b7 0xb72795c2fd05b1 0xcc1ad4f2d8132 0x218a797c31d18e6) (w 0x11145904f318b72 0x33aa799c5350a76 0x33a43574f358a8e 0x17ea674ce451be2)) (q (w 0x264279bc5c7085a 0xb41ae4f39896a 0x112c36e4f3b805e 0x98c16e4f3d889a) (w 0x1b0413283589e7f 0x3b3e2628ece9e83 0xd6c1ae825f0fc9 0x97c6ff4f438d82)))) (q (q (q (w 0x3d1e1798d649e8b 0x30127a4c64f10d1 0x108c42e4f4b831a 0x3d3e35d8c8c9e9b) (w 0xdbc2a380fb0f75 0x3d461c58b708f77 0xd027a9c1271b21 0x38147924f55862a)) (q (w 0x3d667a88f249eaf 0x2c727adc3851e49 0x1b6a7aec06d00e2 0x4946ce4f5f8722) (w 0x194440f4d9d8a2a 0x4400988149ec3 0x3d8e414800d1052 0x1eda7b2c6f51cb1))) (q (q (w 0x253c0098011001a 0xe0c12b835c9ecf 0xa646b44f698dea 0x4c00682389ed7) (w 0xd7c1ad82811edb 0x16b44844f6f8dea 0x4400688849ee3 0x19ba7b9c90f0026)) (q (w 0x5744224f759952 0x3de60e389b71eef 0x3411b82391a59 0x369c696c0130022) (w 0x3dee52783d50d8e 0x1dfc56b86531ecd 0x3df61ea8f250472 0x347bfc2fb1dc9)))))) (q (q (q (q (q (w 0x427c0ca4f07aa 0x3dec3598f7d1efe 0x3dee7c08a4f07aa 0xf547bd8f7f0025) (w 0x1b8c5b44f7b949e 0x3bbe3588eee96d3 0x2da436f8a8f1da1 0x3dec30a8307149e)) (q (w 0x3df625c841a9da3 0x3dec30a8b69149d 0x244c21187c296d3 0x3d4435a895d124a) (w 0x20b40ae8b690db2 0xf2c4a088d3109a 0x199c1118e2307ae 0x185472b8ed10436))) (q (q (w 0x293c1ea8f7b060e 0x3e0632a89109da3 0x5b47bb4f838ca6 0x3e1632988d09eef) (w 0x3dec30a8f511f05 0x34b25b4cb691da2 0x2da41c585d70c8e 0x3b461e586ea9a5b)) (q (w 0x3d4617d8ee51bbd 0x1a27bdcb690716 0xb5a7c1c24704d6 0x32ca7c3c251052a) (w 0xc045b4866d0daa 0x2da66968f7b07aa 0x34b608380f71041 0x44009800d1121)))) (q (q (q (w 0x1eac10280149ef7 0x81410087ec9f13 0xbc15682d89f17 0x5b44194f8d8012) (w 0x3e341354f8f82ca 0x3e44634f918502 0x22b27c9c81910ae 0x34b6696881701f2)) (q (w 0x3e560f881f51005 0x16da7cbc0110029 0x24f47bd4f998a9a 0x4c006877e9ef7) (w 0x1e127cdc94b0022 0x13846c047858026 0x112c4ff4d818b5a 0x2624651444b8886))) (q (q (w 0x27fe0ae8ca29313 0x385a7cec21b07ed 0xa844d44e178542 0x3e8615f82d69f3f) (w 0xf8a7d1c02d03bd 0x8c27d2c36903e6 0x3e9e1ce839f00b2 0x369267cc60f19f1)) (q (w 0x175436b4da5899a 0xbe41fb4fa98bb2 0x3eb61c78f729f57 0x3caa0adc31d02b5) (w 0xbfc1fb4faf8136 0x3ece04282da9f63 0x30027dac1c10b65 0x249a7dbc8ad1a5a))))) (q (q (q (q (w 0x191c7dcc9250c9a 0x9947374fbb9926 0x24ac74d8cce9f7b 0x76a667c821123a) (w 0x30927dfc09f0222 0xddc6124fc18ee2 0x7840b989e09f87 0xbbc17a88889f8b)) (q (w 0x3f2623486369f8f 0x3a9a5d0c54b1741 0x9bc12a4fcb8cea 0x3e9c11f825484df) (w 0x3d5418a8da90042 0x9527e6c75b032e 0x3ac430f4fcf8042 0xd943824fd18bee))) (q (q (w 0x313c20d436586da 0x28de0b88a369fa7 0x7827eac5c51245 0x1cfc12a4fd78136) (w 0x3f6e01086ff1fb3 0xb627eec29d14a9 0x3f865698fdf8552 0x2cc27f1cdad1bfd)) (q (w 0x5a437c4fe582e6 0x2dc63038b709fcf 0x1714747c25b1d1d 0x3fae17888889fd3) (w 0x1d5c6d44fed85ee 0x1d0c3a28fcc9fdf 0x18ca7e6c0590e02 0x24727f8c63b08ca)))) (q (q (q (w 0x847e64ff383f6 0x36a41cf839d0186 0x1da40cb875b1eaa 0x76a010c31507c6) (w 0x13aa7e6c10b02e2 0xd127fac69b113a 0x195c0104ff784a2 0x10e426a40218caa)) (q (w 0x34660428d189ff3 0x22227fdc1c70742 0xfdc1fc83d30712 0x39cc6b24ffd843e) (w 0x1ccc3868ffa9fff 0x400e3288906a003 0x401617982ed1111 0x94437d4ffd9ffa))) (q (q (w 0x1bee16c82db052a 0x7d44218ffd1041 0x1954492500783de 0xe844f981caa013) (w 0x247474d8f38a017 0x40366268a7e9e73 0x249a807c4430861 0x2bc47d250118ca2)) (q (w 0x22b44108d2d06d2 0x405608186f8a027 0x24944918aa51c05 0x9fc493864d0c9e) (w 0x405e33a82f70516 0x3fea80cc3d91111 0x388a7fdc72b0eb6 0x1954483501b8c16))))))) (q (q (q (q (q (q (w 0x407e31c901d924a 0x12d4810c9e907cd 0x1bbc61c8c22a047 0x3f72813c647204b) (w 0x193c49289230c82 0x248481389270c9a 0x194c12d89229fbb 0x40a631c89251dae)) (q (w 0x249a812c921204a 0x405c7f5502ba006 0x40b616081b49fd7 0x29fa7f5cfeb2055) (w 0x40ac814866d0c16 0x11542278670a05f 0x3f767ee8888a063 0x3fac819d02f2032))) (q (q (w 0x40d62e28c4e9fd7 0x28c17e90110121 0x1ffc5f689068147 0x15437e87110146) (w 0x71c1d080fd0206 0x1da4395875b16fe 0xeec44388f507ca 0x237c45682df02ba)) (q (w 0x231c42f8feb1086 0x1c4661c8a228147 0x19ba81bc02f1abd 0x321431c8ae3090a) (w 0x1ac430386db0b8e 0x287c77786a714a6 0x1da281cc92106c2 0xeec81c83e31ff6)))) (q (q (q (w 0x237c463884302ba 0x17145298a1ea073 0x1da4492892307c6 0x237c7fd864d0c9e) (w 0x237c1dd9039124e 0x3fac463884302ba 0x2fca051c0a310be 0x405c80c4bf38d4e)) (q (w 0x1a9c3b1892a9fd7 0x16947f586ed0d3a 0x1cac4c2897d1236 0x24741f387690eda) (w 0x22b47f5c2df06d2 0x1da43958ca29ff7 0x210c1dd815d07be 0xda442f82df1ff6))) (q (q (w 0x40bc7ee43df915a 0x34b41ef90329fbb 0x237c051882110be 0x1da47d243df918e) (w 0xeec0ae8ca30e56 0x28c41083df1086 0x217c46f88ad118e 0xf7e32989248147)) (q (w 0x248c32789271c46 0x2d27fdc25b050a 0x3fac42f502f8086 0x165c6824feb915a) (w 0x193c7ea8924a073 0xbdc4444fd58c9a 0x40f67f68926a077 0x13dc351503fa006))))) (q (q (q (q (w 0x177c1398fda8d47 0x287c36689c11eaa 0xc54443891f1256 0xedc1dc88ad1252) (w 0x324c4924fdb91be 0xa2c53288890c9a 0x178c4918abb0bee 0x178e36385c104a2)) (q (w 0x5a41d18055038d 0x8d607e8103046a 0x178c6d4834506ce 0x2b7434e867b1fb6) (w 0x65c3ad87df130a 0xc543b4876d0e56 0xedc1dc88ad1252 0x8d41a24a6591be))) (q (q (w 0x1d6c3ef867b0bc6 0x24a418a872b032e 0x1ffc29e8b44846b 0xa2c17a89270dba) (w 0x3ee22f1c91d05ee 0x2aea56ec2f11926 0x178c4938fb98c9e 0x1eb456e888905ee)) (q (w 0xd9c376869d046a 0xf9c1b08a1f06d6 0xed416f88ad14ca 0x8d646f83b70772) (w 0x2b74328903b124d 0x249c81388888bc7 0xb5c7fd90032032 0x24843ad839d052a)))) (q (q (q (w 0x29964568929062a 0x1ba480c90292055 0x1854336503b8dda 0x2222820d0190dc6) (w 0x24848209027204a 0x41066738888a04b 0x248c4c98c930a7a 0x19343278661124a)) (q (w 0x41163298922a087 0x40ec8219025124d 0x1eb41f183e5143e 0x237c4638a650ed2) (w 0x410e31c8e7c94cb 0x299448e5047924a 0x3f6c812902a94cb 0x65c4c286ed0d3a))) (q (q (w 0xed446387690eda 0x1f6c1278ab49fb7 0x197c66086cd0f72 0x247c4958a1f07ce) (w 0x193c32688df110e 0x197c64290408cbf 0x193c49289230c7e 0x3eec80f89270c9a)) (q (w 0x22b449483151242 0x1bb4377869d118e 0x29941db83b51fb6 0x1b7232fc8c711be) (w 0xe3c3228615190a 0x217c81f865e956b 0xb7c1f2465f8146 0x1acc53f4fdb91be)))))) (q (q (q (q (q (w 0x198449350418dee 0x14f464289930c8a 0x1bba824c6db123a 0xb6444482b9057a) (w 0x1ba2825c2db1ff6 0x2222824c9212092 0x248455a904d8c8e 0x33043dc824e956b)) (q (w 0x413e493864d0c9e 0x3f6c0e380852095 0x1d84385875b0ed2 0x22b44948315073e) (w 0x237c42183bb02ba 0x217c32f8fdb918e 0x405c444465f8146 0xe7256ecadd202f))) (q (q (w 0x1d6c4e0904b9f0e 0x287c1f18769032e 0x237c45688c71256 0x3f543495051861e) (w 0xc8c55a80db124e 0x414435386b1179e 0x1ac48244a6594ca 0xf941b08a1f0d4e)) (q (w 0x1d6c3d8876907c6 0x3f6c0ae839f0ec2 0x231c81f8a651086 0x197c187885f11be) (w 0x8741648eaa94cb 0x35c06781b9037a 0x1a143458d87001e 0xc9437686ef0d12)))) (q (q (q (w 0x29941da83bb1086 0x197e46f88c70cbe 0xc3c18a80a31251 0x217a051c8ad118e) (w 0x3fac11a468ba026 0x210c410885f1a5a 0x8d646f868b0776 0xeec42183b51fb9)) (q (w 0x197c11a88df0d16 0x192a532c8c70146 0x120480f82d90c56 0x3edc04281570b1a) (w 0x25f448d8fbb16c6 0x19f426287550e16 0x3d543a887c90d3a 0x1bbc46388ad1a5a))) (q (q (w 0x8d453289290dda 0x1a2c1da83bb1086 0x231c32f882106d2 0x28c42f88df115a) (w 0x13cc23a8774846b 0x3f408180570c57 0x2f4c2b785b90b76 0x1e9c3d8897d136e)) (q (w 0x5b41cf87610e16 0x308c48d8435123a 0x248448f88f50b4a 0x197e2c8885f110e) (w 0x1ed233ec15d1551 0x13c37c468b967a 0x2dfc0e380fd0206 0x69415a86ff02ba))))) (q (q (q (q (w 0xe7c3b087270e16 0xf941f1836706c6 0x22b4443891f11ea 0x19f40ae859111be) (w 0x217c456865f1086 0x40c02a862a809f 0x15bc2dc85bb01fa 0x7140e383a317a6)) (q (w 0x1cac3ad87a10f62 0x18ae0b687690ede 0x15c1d189f117a5 0x3f408186f900aa) (w 0x1560b681c5038e 0x15bc2dc84cb0a9d 0x1cb43958a590f5a 0x1ddc51d892900aa))) (q (q (w 0xd9c2ae86ff0486 0x23d41b08a1f06d6 0x4cc4568887123e 0x153e46f816d086a) (w 0x249c10e84bb205d 0x1bfc17282e70ffe 0x23d40e38055010a 0xb7c0b68887123e)) (q (w 0xb9422f84b680ab 0x90c660878b0462 0x1de43be87390e8a 0x16ec02e84f308ea) (w 0xe8c5e9856f0b72 0x1cac3ae8a590f5a 0x153c1f380550e5a 0x10d448e816d0c56)))) (q (q (q (w 0x210c2d28c231236 0x13c1dc83bb076e 0x221c490891f11ea 0x164442f88df115a) (w 0xee4279805a809f 0x11d42b7833d0b72 0x1eb47d2837107ce 0x18ac62f8a590e0e)) (q (w 0x2d64396872f0e56 0x10d448e816d12fa 0x23d42d28c231236 0x16444438921123e) (w 0x1f144ff405586d2 0x15442183bb02ba 0x8d402788211a5a 0x237c45688c70146))) (q (q (w 0x407c493404f90be 0x13a02ac6ef0ca2 0x13e46f885f1fe6 0x16e37782c3202d) (w 0x22b418a8add1251 0x40cc49440a3918e 0x28c46388ad062a 0x8c62f189068147)) (q (w 0x844834235a066 0x6e2010c88711ea 0x3fec4f0901901ce 0xb6416b809f013a) (w 0xe7c1ce8157052a 0x413c33d433d8422 0xf9481d869d204a 0x1d7c3ad87cb0ed2)))))))) (q (q (q (q (q (q (q (w 0x8450f8363067a 0x28c1188887123e 0x24a446388df009e 0x278a051c8ad046a) (w 0xcf60ef81e10216 0x2b7425bc0211251 0x22b4051882106d2 0x12da2a7c8c711be)) (q (w 0x20841b4854f2066 0x237c45688c70146 0x153e107891c8147 0x178e410820d1239) (w 0x18ae7e68ddb1f89 0x5cc4f0826714fd 0xb6c37d80f103b6 0x24a418a85e31f9a))) (q (q (w 0x1ffc04d8231046a 0x231c05181e70a9e 0x28e46f804f115a 0xcf404e817113c1) (w 0x8c61088ddb0c56 0x28c1da8055120d 0x28e34e8ae280ab 0x8d602a82bf07b5)) (q (w 0x860109041143d 0xeec456805b1252 0x231c11a884311be 0x165c4fa45e380aa) (w 0x241c48d84ad0c57 0x24743ff85e30b5e 0x13c46f88c7042e 0x178e16f80551086)))) (q (q (q (w 0x2c0c494823500b5 0x22b46ed833d02ae 0x1da43ad85e3009e 0x15442183bb07ca) (w 0xcf616f88df118e 0xc4c26ac45b09a9 0x15c42dd84f30872 0x348c81c8b03073e)) (q (w 0x246c59f891d0b2e 0x1ec419e85af120e 0x1da43b7875b0f42 0x13c456891f07ca) (w 0x231c02a88430776 0x247219ec2df11be 0x237c19e85e3840e 0x12da19ec0551086))) (q (q (w 0x22b41b4823500b6 0xeec19e882103fe 0x237c46380551086 0x210c1dd802080b7) (w 0x24a445688df00aa 0x412c6d44021918e 0x868068020846b 0xc540cb875b0469)) (q (w 0xcf635386ec846b 0x210c46f85e30041 0x13cc26a402180aa 0x15c42dc8ba10626) (w 0x8d43d8839f2072 0x1da43b7875b0f42 0x247c4958a1f07c6 0x81c2cb83bb115a))))) (q (q (q (q (w 0x1954823423591be 0x16c421823514fe 0x246c02a8b3f120e 0x8448e88c70b5e) (w 0x241c3288927009e 0x2c0c1b5896e8043 0x1ed43b8870d07c6 0x247459f82070b76)) (q (w 0x1bdc61c84a11446 0x210c2c889210cde 0x16e738890680ab 0x287c1f1876f0f62) (w 0x3ee437b431391be 0x16c49344b78d8e 0xf9c3b787b11fda 0x2474106859105be))) (q (q (w 0x2a9202dc2311042 0x16e432987b51fde 0x2f2c7c886de89ab 0x94426a8e9b0c26) (w 0x191c37b89251dae 0x2a3c61c86e10c72 0x8344908c230b22 0x20841b4805b123a)) (q (w 0x13c01088ad0462 0x16e81588c711be 0xbf43ff84ad120d 0x2474010859113ea) (w 0x237c463805b1086 0x12ac483423185be 0x24744fa8231124e 0x16c42180210b22)))) (q (q (q (w 0x8c616f88df118e 0x19c47c685ef1abd 0x128431c86471dae 0x1ec42dd80550dee) (w 0xc4c1f189270ede 0x1644456891d040e 0x16c42183bb0042 0x287c11888df118e)) (q (w 0x15431c83de8627 0x12dc37b89271576 0x231c1dd8021115a 0x237c18986c70462) (w 0x2c0a02ac05b1086 0x408202dc7690eb6 0x4042118c54f095a 0xb7c11887ff05fa))) (q (q (w 0x18e48044313923a 0x308c18990111872 0x1ffa189c5911242 0x8d416f82fd0462) (w 0x210c59f8651124e 0x164446f8a1f0626 0x246c48e89070042 0x231c02780550b5e)) (q (w 0x8d67f690108463 0x184c5478cb51871 0xc4e4908c232022 0x40e4494830f17e5) (w 0x1d6c3d08b03073e 0x11ec15a87f2896f 0x16e41b3836309f6 0xf940d181a50b76)))))) (q (q (q (q (q (w 0x1da439187ad07c6 0x2cfc1dd8207096e 0x8c411a83131086 0x16bc483891b123a) (w 0x842c880550dea 0x247c47a88df009e 0x8645688c7110e 0x39d2027c64d1249)) (q (w 0x3ce202ac28f1c46 0x222402a892715ea 0x8841b08a930ffe 0xf5c7fe83f707e6) (w 0x8448e90071256 0x1ed44cd866e8463 0x5742cb90012052 0x40a43744235918e))) (q (q (w 0x11f40558ad0856b 0xd8e02a904c8627 0x13e4448641009d 0xe244108e9b1311) (w 0x1a741b18927009e 0x24ac45686ed0dde 0x231c118884302ba 0x13e01083f306c2)) (q (w 0x1a743718c9b1321 0x8645828e9b056a 0x247402a83f903ce 0x841ea88891256) (w 0x1c345814231915a 0x352225bc7b506cf 0x288c48d44d58432 0x8d64908c39046a)))) (q (q (q (w 0x25f44ff8d9f1235 0x3a6c2dc87b50e66 0x164445688211a5a 0x30e47ba44f3923a) (w 0x29fa2a7c9210c8e 0xad4371865f99aa 0x241c80883d51112 0x13e0109005009e)) (q (w 0x8480282312021 0x8c6027885f120e 0xd8c3ff8f39124d 0x79c10c8b050d3a) (w 0xfcc37686ef1f3a 0x13c42f823107ee 0x84802892b115a 0x241c3998bec809f))) (q (q (w 0x8c625a85bb0f6a 0x249c1fc82230ffe 0x1b9c44482350712 0x401c2c883b507aa) (w 0x231c7fe884302ba 0x153c1188926846b 0x88c1c487ff1112 0x57411a83f707e6)) (q (w 0x401c2798ffd1086 0x8402790050b22 0x249a118c91d118e 0x1b9c44486510cbe) (w 0x3a2a11ac90707aa 0x16fc49389250d3a 0x208425686510caa 0x3e740f382190ffe))))) (q (q (q (q (w 0x217c483823507ee 0x24ac456891d0462 0x8402790050b22 0x13c5b4902a809f) (w 0x122c20d40218042 0x2ac2027c66f151e 0x59c7f34231930a 0xad607e9014846b)) (q (w 0x12d633d86a30cfd 0x18d2279c7d7049e 0x183c7ac454f8b8a 0x197e06d83228b7f) (w 0x13ca33ec6ab0dd9 0x18e433744f38f72 0x17143558fd28d47 0x34b442f46df8d72))) (q (q (w 0x13e284804e8df7 0x1dde34c80d91c11 0x22223c5c5c51bfd 0xa7431947c5870a) (w 0xadc16186328fe7 0x25be25c8e6c9253 0x19bc61c8d7f0c65 0xa7431e8faf1313)) (q (w 0x278e03d80b29337 0x36441ac80691cc1 0xa3c44449ff84ca 0x29fc2e289d31b9a) (w 0x3baa4e9d01d0042 0xe0c4448f2305e2 0xb7c38886e894cb 0x12844c88ccf0d3a)))) (q (q (q (w 0x299474d8fb517e2 0x247449086f70c72 0x40741b0892b0042 0x398a4e9c85f13a6) (w 0x18e47f68eed138a 0x84532c9210dee 0x248c7f689fe954b 0x274c55289250ca6)) (q (w 0x1b0453f49d38042 0x1524e9c02113a6 0x3bb416b405585ee 0x18e444482f1053a) (w 0x1a47314aa59242 0x249a558c2571553 0x2a9480e49d393a6 0x4072552c02100aa))) (q (q (w 0x2996552802114ca 0x30e4758809b1afd 0x3fb43518e23150a 0x1b0449086390c5e) (w 0x248c1ef802115da 0x844e98a650d82 0x32821efc92711be 0x1dbc3d885bb0b22)) (q (w 0x1bcc42183bb07c6 0x19bc61c86d50942 0x1f147f683630cda 0xd8e01088c706c2) (w 0x246c55984d31821 0x317c29e85971476 0x5741ad80f11732 0x40644f088431cd2))))))) (q (q (q (q (q (q (w 0x18547318ca904c6 0x388c4e28c390942 0x18e47f689ff0d46 0x1adc46389210dee) (w 0x41123e2c3630042 0x249401086b713fe 0xd8c3e289d3a07a 0x185478347c5924e)) (q (w 0x3fb433689c51336 0x8435b89210c72 0xd8c3e2885f13a6 0x237c48e892707be) (w 0xf7e08689e086c7 0x186a1b1d00306c5 0x186e51d8eef08a2 0x1f16360828f1789))) (q (q (w 0x1b7a4cdc4bb1611 0x13e430246df8c7e 0x19c227cc6cd0da2 0x2e7a4e9c6090976) (w 0x3f1c16d4a658d82 0x5cc4f08263154b 0x44c04d8fcd03b6 0x217c42188210ffe)) (q (w 0x7ec103820d041e 0x2474010836303ce 0xa3c336436391be 0x2b7618f8c9c956b) (w 0x26da582c2571d4d 0x3bfc7d84b0993e6 0x841b1837d1112 0xfe41828efe967f)))) (q (q (q (w 0x2cfe1b18b3f07ea 0x26d64da8a8712b9 0x2a1e4b38655122d 0xc625acc36b1071) (w 0x98c554474d8e9a 0x2f161528c62973f 0x34008823706bd 0x2f2e37a87e50026)) (q (w 0x5be003872102dd 0x1c861fe84010a39 0x31611980c50e99 0x3d22119c2e507cd) (w 0x1d36537886d1d26 0x2fce0838a151771 0x18ca1e2c7370789 0x3a4c53a46438c86))) (q (q (w 0xa9c796473794ee 0x318e348863498bf 0x326e41985af1089 0x39f264ec2511345) (w 0x2db265ac2c7057e 0x129620f8541094a 0x333e39787071fed 0x24526afc64d126d)) (q (w 0x1226cfc6550c9a 0x12ac405445588aa 0x252a704ce1d0ffa 0x17544878bc90cae) (w 0x2d42730c5d30826 0x183c2fd4b5182be 0x142422885609cc7 0xb62734c6db0db2))))) (q (q (q (q (w 0x3a4e14c8e6d85de 0x27de56389f7102d 0x2b1e5638b1b1035 0x145469680fb1021) (w 0x3a9e25688009637 0x2e02755c0111ed9 0x165c5a74eeb8d4e 0x440c948819102)) (q (w 0xf3c7bd4b4f8026 0xc0c18487e49dff 0x25b431c89689e0f 0xd6c1c18bca9e5b) (w 0x165c5a84f398dea 0x3d665078cc696a3 0x18c23c2c9570f09 0x1a8a4abcf251d56))) (q (q (w 0xf3c7904f6d8942 0x20341b587f49eeb 0x3e4630b86709f1b 0xd627dac4690c65) (w 0x340088fb7846e 0x3eee184901a9f73 0x3f163bf86530f6d 0x3be066851301dd)) (q (w 0xeca7e3c0670325 0x14da7e9c7e51d56 0x2d3c1d94fd58866 0x1c443774fdb9d56) (w 0x166c2cc877c9fbb 0x3ce27f5c7031fcf 0x12845f84fef8fca 0x150c1b58c449fe7)))) (q (q (q (w 0x3c861ec8f20988b 0x3fde48481651081 0x3fee2e885cf0d95 0x1b724c4c6391311) (w 0xc0c4ab50018c0e 0x1e72802c6390d46 0xc0c4f14bb19762 0x401e03d81ba93c7)) (q (w 0x4026004800b0325 0x38ea7edc7e51fb5 0x4c7cb4e3b879a 0x1bd44eb4f97801a) (w 0x3f4e1e78fd2a01b 0x4046004800b0335 0x2292809c3b50595 0x1f40db501582da))) (q (q (w 0x401e1ec9006a02f 0x6da80cc6150db9 0x19222cfc59f01d6 0x3ee2324c3d90b52) (w 0x22127dcc6f50fca 0x3eda80fc17f02f6 0x1d40564fb78476 0x14dc0048432a043)) (q (w 0xe0c7a1502588da 0xf3c7cf50299fde 0x3ce618e8f38a05f 0x40ce32083d91c7d) (w 0x3d1637a85c51e89 0x18ca81dc5c11bdd 0xa84320903d88da 0x17da820c5ad0c92)))))) (q (q (q (q (q (w 0x411e37a828f0502 0x412642e85af1211 0x3f8a825c45f1099 0x16bc457504d8dea) (w 0x83c3f7504f90aa 0x4343bd5051840e 0x3ce67cf8f38a0a7 0x3e7e37a838f2031)) (q (w 0x1b425ebc63b17ad 0x53280cc36b0a86 0x76a82ac5090a22 0x32a282bc111012e) (w 0x388c3518639089a 0x41661e68dec889b 0x3aac0088f251a51 0x2d64428505b8b5e))) (q (q (w 0x22ac1b5891896b3 0x3400987aaa0bb 0xf646eb505f8022 0x156c075814ea0c3) (w 0x34009879ea0c7 0x81c42050658022 0xc54266867ea0cf 0x2544480899ca0d3)) (q (w 0x197c34a499d9136 0x41ae37a865f8d26 0x24fa62bcc570759 0x18c2836c90b0cae) (w 0x1d641bd506f858e 0x1d66187834486f7 0x37ba838c4c50b19 0x1ccc0e54def84a2)))) (q (q (q (w 0x15de2bb86eea0e7 0x23b283ac1ef1079 0x7bc5a850778ca2 0x2e9637a8ba496a3) (w 0x3aaa83cc17d10f9 0x41f6145907b856e 0x3c8a83fc1ef1075 0x2da44b4508187aa)) (q (w 0x39ea842c9652107 0x4c7fa508793f6 0x180446c50898fca 0x3c92300c8d111aa) (w 0x1d4c6b7508b87aa 0x9fc2fb4d6f8b2e 0x1bd41c483f90516 0x7bc0fc87eea11b))) (q (q (w 0x42461ea8f10a11f 0x4222849c7e51fe9 0x3c942d785b10dea 0x3f6c2d68888a113) (w 0x425e29e8536a12b 0x3ee284cc11306b9 0x88c63c4fb98026 0x423c6b987f098f3)) (q (w 0x423e0f78b7e9ae7 0x1e7a84dc6510f3d 0x3aaa3bfc77f0c9e 0x3b867928d291dc2) (w 0x9120f5c1eb108d 0x7bc440509d88d2 0x427e1e38fb09103 0x23b2850ce690dd9))))) (q (q (q (q (w 0x206a851c82f041a 0x2042852c1fb03ea 0x424a853c1fb041a 0x2232849c0131e4a) (w 0x42a60098011001a 0x7d43f682ff1ec5 0x7bc40750ab83f2 0x80441950ad83ea)) (q (w 0x3352856d0ad1022 0xc2c11250af8c72 0x4192858c3f507e6 0x153448c506592a6) (w 0x5b446c50b3903e 0x24c485450b59272 0x20342a687eca153 0x16e42dd90b3095a))) (q (q (w 0x42e617f8f9ca16f 0x1ffa85dceab1985 0x3e5a85ec8210416 0x82c3f74f97900a) (w 0x417a7c5cf8b101e 0x42e285fcf630402 0x3dc448350b987aa 0x207c6e38b54a183)) (q (w 0xc141108e56a187 0x42cc255897aa18b 0x2042863c5b90b76 0x1fb2864c1f90416) (w 0x432686487f103ea 0x20aa4f5c37d13d5 0x80442050cb8a8a 0x213a867c81f219b)))) (q (q (q (w 0x2122868c82f0402 0x42fe85f8f630402 0x6d40dd851101d9 0x43561108c30a1a7) (w 0x422c86bc7e514a5 0x4366353833d1942 0x28ec69886190ac1 0x283c4be46199dde)) (q (w 0x2ffc67b50db99d6 0x6042d28e77075e 0xf4c1f7902c97ff 0x2dde1108b7699ef) (w 0x39de09081290479 0x3c9a816c3d30021 0x3912793c011001a 0x14843494cfd99fa))) (q (q (w 0x1e2286ec6a71476 0x11142b3478987aa 0x1bda86fc5350a76 0x2c343c450e18d86) (w 0x2322871c3d50c82 0x149c5a04e219c42 0x7e47cb4527806a 0x2dfc4be8844a1cb)) (q (w 0x43a614585f6a1cf 0x2e8a875c6c104be 0x212482f4ba38446 0x20bc2a28926a0bf) (w 0x3a867508924a1db 0x43be40785451085 0x36da878c0931b41 0x30326dbcfb704d2)))))))))) (q (q (q (q (q (q (w 0x194486750f38246 0x61467850cfa1a2 0x2cc227804aa1eb 0xf4c534404b815a) (w 0x29a62d68f28889f 0x367267cc6b319f1 0xcec58d4d9d822a 0x38ee0be8e3a9637)) (q (w 0x3f32794c3d120c1 0x1acc7f44fcd8422 0x41865b490809fd3 0x43c27f2c2131fc9) (w 0x172479b50818b5e 0x360635d8d809e6f 0x4292820ce3b2081 0x3b9454250aba156))) (q (q (w 0x3dbe15c8f6e950b 0x437236fc5d90dbd 0x1ac477850dd8d62 0x35ee35f8d7a9de3) (w 0x3e0a5ffc3d117fd 0x9348134f838492 0x15967fd8564a04f 0x43c62e286b90d25)) (q (w 0x2e324efc5b113bd 0x1af479750f7842a 0x2e2e35e8b8a9e5f 0x13a4ffc6c113fd) (w 0x7bc6b7404f9dca 0x409e1ec90269adf 0x18c41d685d70fc9 0x130e20884c2a1f3)))) (q (q (q (w 0x43ee091811d0471 0x13b4281841518dd 0x33b447a44ed953a 0xeca481c3fd1206) (w 0xc46704c6f8476 0x165c3f74ce1982e 0xaf475550fd9002 0x42ee3f290ba857b)) (q (w 0x206287fc1651a5d 0x21a2880c7f70416 0x3e45bf4f4d9e9a 0x44167f28890a207) (w 0x213a1a5c34b0759 0x23d2883c86d03d2 0x8dc6ff51098e42 0x442e00680110026))) (q (q (w 0x250c886c6511215 0x444612b8a44a21f 0x187a889c31b0475 0x43e288ac6c104ca) (w 0x150c46550f9854e 0x195c48a48c7918e 0x258288bc97112be 0x24924b3c9670ca6)) (q (w 0x40c40245045a08a 0x200c0f58862a063 0x27ac7a841eb9ae6 0x212c881886893d7) (w 0x3d4649188d11056 0x234a50dc3d31435 0x194c4264f859f0a 0x194c49a51039096))))) (q (q (q (q (w 0x72477451199266 0x1f8c3f087330f62 0x446e0f488469dd3 0x447616c82950741) (w 0x341288fc29d05b1 0x1d6c3d0839f17ea 0x448e17683f2a243 0x27fa892c15d073d)) (q (w 0x4442893c37d05e6 0xf2c87190f905e6 0x377a87ccab3136a 0x44a658382fb1c2a) (w 0x28b4894873d21f1 0x1f9434a50f98796 0x1e243758f250bae 0x250c327893ea253))) (q (q (w 0xed414a839ca257 0x39ce73982d6a25b 0x3dea897c2f304ae 0x44c64448f110a86) (w 0x3f9e7f380870e05 0x250a861d0c310b9 0x44ce4b689270a86 0x236289ac37d1bbd)) (q (w 0xbcc1fc5137918e 0x3e3c7bb8860a273 0x1a8c189862ea277 0x2acc544912f0c72) (w 0x3b9439e8ddf13d6 0x43e488b82fb1c2a 0x27ae1ea8fb08627 0x2d12189cc0b0625)))) (q (q (q (w 0x34475d4a8983f2 0xa64755412d825a 0x3a7674e81e09d77 0xb627d8c64f12c5) (w 0x95c03450f980e2 0xb646028e42a25f 0x2547ef4e439eba 0x214e2ee88529fbf)) (q (w 0x44f616c82bb0095 0x44fe85290a710b1 0x38aa8a0c20b0ff1 0x20526fbcdf7041e) (w 0x84c6785143841a 0x44c6fb81e2a28b 0x26c5c4514783ce 0xd7c06d8c7c9713))) (q (q (w 0xec41e78010a293 0x45362cb8796a297 0x31ca8a7c09b0455 0x19c5a7825705aa) (w 0x26a41d983cf031e 0x425a7c31d054a 0x41e214fd14b053e 0x21640f7883d02f2)) (q (w 0xc6c11c4dfb9bf6 0xf7a83cc3b1075e 0x44c82943df8236 0x60c0ba87aaa0a7) (w 0x13142c88bbea297 0x206a5dfc58f0b16 0x3c045989151a282 0x8740a5515383ce)))))) (q (q (q (q (q (w 0x414c0ef515581ce 0x206a829c8150ef6 0x78c41e81130402 0x455e03381e702e6) (w 0x14d283ad07510b1 0x14f42a183630d86 0x6146d98a42a2b3 0x5cc089880e9487)) (q (w 0x456e32788e89b67 0x3f228aec0410021 0x136c34b4fc98552 0xa9c18d83b2a2bf) (w 0x1dc44c28cbca2c3 0x261a65ec7b50f5e 0x32f42de86610cba 0x8ec11c83b28cc3))) (q (q (w 0x2b7635e8adc930f 0x32f610381fb1065 0x7ec42e5075a0ea 0x16942c4516391ba) (w 0x23a40fd8868a2cb 0x414e1069052a2cf 0x2ae60a78ab90295 0x5e48b4c1fb0ef5)) (q (w 0x21f28b5d0751bf6 0x451c8a15169a2d2 0x1c3488e514390fa 0x26fe04e89bea23b) (w 0x451e0c181870f65 0x3c028b6c65311d5 0x1404773516f8422 0x23a2280c4ef0822)))) (q (q (q (w 0x194c4884ee7a2da 0x33b42b6849b1226 0x16e43d687930f42 0x195c489516d899a) (w 0x25728b9c65322e3 0x3caa7c0d1731f02 0x195c4845173812a 0xa9c63751759266)) (q (w 0x150c8224c6fa2c2 0x14062808d88a2ef 0x2b5a119c3750465 0x445c5598f810552) (w 0x225644a841aa2f3 0x44ba8bcc73d22f1 0x195c462512f85ee 0x3394236517b91a2))) (q (q (w 0x11b28bec6390c5e 0x18bc8be917f88fe 0x45e47c0863922fb 0x45e639e8ab3222e) (w 0x460617b825705ad 0x41e28c1c63d1af9 0x11a46da4d0f9a1e 0x398283cd16118de)) (q (w 0xecc16e87e506a6 0x1ac038912f1c36 0x1c42038c00f1b6a 0x339423743538dce) (w 0x44bc1a987118b16 0x36d64738df305ee 0x2d0c16f8ee506a5 0x1c438883b50b22))))) (q (q (q (q (w 0x1bdc36190791b6a 0x45e41898e151a1e 0x1b0c83c9177222e 0x2b8a038d1790dee) (w 0x1bdc2c48f811ae2 0x377a388d179222e 0x288c61c8ed704ae 0x440c60e82df1dca)) (q (w 0x16442d28ee71f0a 0xb3c04d8ad0983b 0xe82687d0fb03ca 0x23746e388410776) (w 0x29e454583a09ae3 0x343c6b8865711d2 0x2b5c7e4829522f6 0x1ed43868c1d0c72))) (q (q (w 0x16442d285a10b72 0x1b0c1b185430e22 0x2acc0388e150dee 0x1cf48bc91170626) (w 0x1b0c8b6904480e3 0x259c88186f70b2e 0x1c47e2817d2232 0x2b5c56682388e23)) (q (w 0x1c488b871114f3 0x133482247119566 0x1bdc2cb86c3170a 0x259e88c89672206) (w 0x18e456b83a91be1 0x5e44b38c1d9566 0x1c40ab91170e22 0x150c87090448e23)))) (q (w 0x1c488b8c1d0e22 0x63c53c8fc48e23 0x2acc0388711031a 0x195c46e4711a22e) (w 0x21a253cc8e912cf 0x2b348be4c1d9d0e 0x2acc0388f810c72 0xd0fa22e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,125355869667463),(8,125355869667467),(9,125355869667475),(10,657604719695413264),(16,117660227911766),(17,1282437145588709876344517400990511179273355296),(19,70427603630808318149271692),(27,14564114486),(34,954875282531164297),(37,435805674616520401644369838214),(39,1085489020795486384),(42,132503634911401),(45,11843327642267988451354),(49,6494024117452704669832),(52,11812520075),(56,5030607101225820730636286823243808),(81,132506923532405),(98,282270278373146871828672757766),(100,916177787583101432530488442964),(101,65289816507427531120648328),(119,134700644655253),(150,64684468167414377576849542),(155,58654213782778251633642296189116481565),(172,123615100178952994481725446),(173,1099011913835569335),(183,1825580289944514897476308764278790),(202,981886983952629915),(203,3383607),(217,121508719665298),(245,86871888756769),(278,80273610948643),(280,1896143544348737592),(281,11806461178465904492561),(282,117570471193471488694116358),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(295,194620672491619),(297,1751929944545746950),(298,1324114368224616454),(309,1035927981128999046),(311,1324114368828596230),(314,6715331001493094449206),(317,931039717331005828323848421448),(329,70124486732194071539032209),(331,13282160193960348811304),(335,1026923530653221003),(342,1053944578930204810),(346,117570471175457090184601610),(350,130307430113448),(362,101716235460750),(393,136354341593271),(396,11289920815357093109778),(401,102266796662930),(402,133053390700723),(403,133053122240658),(404,133053390676114),(409,113652751966364216383438932),(414,136905506914492),(421,9113538351959217987754),(425,8892357585753777610928),(433,117660630597718),(434,123617129618052973334986786),(435,15975398314778928013338),(440,11806208973589042167833),(445,2434136759790973803798492227059736),(482,247606446115881701997610811420),(495,6752197464743073595478),(509,869295894964732061),(517,277328793864097631546246447120),(518,14794739153262386675778),(531,12027736546106405347334),(544,124523196739434889154707464),(547,9076847545038497456278),(549,1094495120404390089),(550,1085496718114914480),(551,1085473624679514269),(554,1049431081818857606),(561,12175328513094859710474),(594,3579060206902842753046),(602,112443752355270242096021554),(603,13023919262985399754778),(608,16107839632),(609,14295900304),(615,2028466291749516060052333485178886),(617,1085496717980950733),(618,869291496448450713),(619,12470512453668838203410),(630,599233709365912283561411625098),(633,1010270902122921207444747485234),(636,113652751966364216383176756),(640,4990071994998751012456905913286790),(656,119861331779735),(658,133055739748507),(659,14564253847),(679,1121529913650503862),(689,136354006220952),(690,7626485626920758319577906935300162),(699,1062972122304438460),(719,66196547657538609962229900),(735,75264635322574957832405161),(737,16242262243),(739,15705358563),(740,16577749207),(741,3579064710499651502097),(753,963817603619627037),(768,931005871798895159290219675704),(770,1675403390463148084),(780,616568497468161227592729698456),(781,9187573055373639614641),(782,1117020816129196200),(783,74962477695182193261084838),(789,29319808793399880902377501),(794,1121529913650462902),(801,1058458625931321514),(804,13758734493),(805,1080994218401956012),(812,1819515829223211086),(815,9076897096180008698038),(816,36574175444400737622622240),(817,15906709713),(819,1121528809910419486),(828,13651113095330339184727),(830,133605428469948),(837,1589803657770450970),(847,13872496542212319518776),(849,132506923434160),(850,9076798001594171072659),(855,136355885498580),(879,9039999101135031689382),(889,1099008064873668765),(892,14351864145614343323654),(893,7896026205551489368087),(894,14499438098204019736582),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,3449143),(900,3481959),(901,3514655),(902,3547451),(903,1860111448459337810),(904,41210976781975996118430668450876366880),(908,3318037),(910,3514649),(911,3547417),(912,188022327369750),(914,3416349),(915,3514653),(916,819690869933482013),(917,3383583),(920,1116998272918749241),(921,3547423),(922,14499591230488700059682),(923,16308748318),(924,14499591248083033849922),(925,3187043),(926,16309272759),(927,3186983),(932,262473514573395310948597170186),(933,3186995),(934,133606770196510),(935,2892087),(937,1292586425543950368),(939,3547447),(940,1396214294466838550),(941,3383611),(942,3416379),(945,13872496542762679066649),(946,106115490054313),(947,80273610948675),(952,3547457),(953,3187015),(954,2028448957264014187361744988487686),(955,9003105606939358675099),(956,14942313105852063088706),(957,711649014735487006),(958,15052993570294320398402),(959,1080990364205138054),(961,112443752355270242096283730),(962,133052451061874),(963,3187019),(964,134156190752941),(965,74357904082392437474246790),(966,3187027),(969,3383639),(971,284755528881373903497283764246),(973,3514711),(975,1080944184179867760),(976,3383643),(977,2842911),(979,3514715),(981,702641815480746012),(984,3514721),(985,1116972981198831736),(987,1053922586415644778),(989,4464580488031405129753),(990,2271889873848535090615370251567138),(993,3579060201952221806617),(994,1040455771153162409),(995,1026942225236975816),(996,3416435),(997,3449203),(1004,837771247530205330),(1006,36574286124867380446691360),(1007,3383667),(1010,125356339462312),(1011,11806208973589243494429),(1012,1085489020191482032),(1013,3039553),(1017,129758144315565),(1034,684627416971264024),(1051,4464634531228745654297),(1065,15532703502249109282872),(1079,1058472916629209118),(1082,4503145590547870250863577975439414),(1084,837749804301860922),(1086,864771402066083904),(1088,29319808829440772280672285),(1090,80273610948686),(1092,117659288272982),(1094,981864992377716826),(1096,80273610948704),(1098,74962293182703809685225672),(1100,1108019114164330709),(1102,1108019114164265138),(1103,75264487762133718606119112),(1105,846779546229530781),(1123,963872582959571002),(1153,12618662935181008764995),(1172,129206173704365),(1186,103372086783084842814472214),(1195,1062978719977930920),(1203,12885745728),(1207,1085492868750647441),(1208,1884273),(1209,125359158403281),(1210,2629919),(1211,1445673074652561430),(1212,1292568831210160160),(1213,1117024659184681049),(1214,10551947470165694996502),(1215,1950155949793017888),(1216,1292568830941724704),(1217,102816283074587),(1218,3449209),(1219,842257802512646278),(1220,1085496714625106064),(1221,1094503917638443206),(1222,1026940026482163865),(1223,26599578134303431016497166),(1224,36574286124865180886564896),(1225,12986944725439260139551),(1226,2892063),(1227,1589788262728384526),(1228,1107986125593690169),(1229,1085497268072161425),(1230,594245071879327059109264850984),(1231,614092617278932528298211213510),(1232,8966117539901095993546),(1233,129205166981262),(1234,8966203116540420317386),(1235,103366643761179),(1236,1094478076094898346),(1237,8855419025868775497821),(1238,86441553801713007995387935),(1239,8855139778499468304443),(1240,12987016787981636935697),(1241,609135416291447883923727786119),(1242,16108044518),(1243,10551947470165694996494),(1244,86441775180659589822799886),(1245,86871082803233),(1246,1094477525801844870),(1247,968374535870169227),(1248,11437526296992653131814),(1249,109962371203209),(1250,129758144102539),(1251,132506923147403),(1252,10551974489564368805902),(1253,16375980203),(1254,2629947),(1255,132506923630800),(1256,8117436675131752792204),(1257,1085494517279621265),(1258,9187586566722344992951),(1259,1121531563454644402),(1260,19647258394216945615552526),(1261,9187586568372283441353),(1262,15503966423),(1263,968361891486441614),(1264,963850593868234838),(1265,72845455256526777952116878),(1266,6715330995444975190070),(1267,2892097),(1268,1445708812874547232),(1269,106114483224721),(1270,29319845736440270149992480),(1271,8117436675131752743052),(1272,2842939),(1273,2580767),(1274,29319845686888028321480733),(1275,1116992773347090489),(1276,120959232483488),(1277,869297544836251801),(1278,127005875372202),(1279,127005942538416),(1280,12765628834750780792858),(1281,36574286084320138514333728),(1282,2629943),(1283,2810167),(1284,1292563883072208918),(1285,1876188),(1286,3449175),(1287,2810143),(1288,26599578080260235488083990),(1289,3088727),(1290,1292563883072307222),(1291,1292563332980850710),(1292,819735405792378934),(1293,106114483224733),(1294,12953428128),(1295,9150548936445525671993),(1296,1108012514208530582),(1297,125359158419656),(1298,1117010367546597430),(1299,2892119),(1300,14315123807345938333762),(1301,16107421726),(1302,1876156),(1303,12885827648),(1304,16107700288),(1305,103366643728523),(1306,999887088878043275),(1307,8191075032089131950227),(1308,8191196629828960985235),(1309,136905506881720),(1310,1108019114365698226),(1311,106115422896282),(1312,9113677963545921372302),(1313,542282723722025335263817941078),(1314,129205167063206),(1315,1121528813870252237),(1316,999886538786652299),(1317,999901932284985483),(1318,129758144315579),(1319,132504104698040),(1320,2580791),(1321,136905506963634),(1322,1094504467595583658),(1323,986406526632845459),(1324,3416411),(1325,2842967),(1326,34760011924706101771681818),(1327,9076892588182670557362),(1328,12765664863547799822362),(1329,136905507012824),(1330,1085494518957400233),(1331,1108018014988058793),(1332,1094495120471548039),(1333,132504104575136),(1334,26599578080260235488075790),(1335,131957100101662),(1336,127558852591799),(1337,127005875323022),(1338,15436333086),(1339,15704768542),(1340,15436611648),(1341,19647110820264355939139598),(1342,136904835317790),(1343,15436791894),(1344,135256239546578),(1345,1121530462063894697),(1346,9150670557827942449320),(1347,16242262130),(1348,12987016787981636984849),(1349,8486340030308973068315),(1350,136905708314808),(1351,132505715417264),(1352,129206173802669),(1353,1116994424628682904),(1354,8191070527389791625366),(1355,8191322730068637335705),(1356,67103463635411935287623830),(1357,1116998273120780461),(1358,8634076146023963771018),(1359,2332704912893443004169322554933270),(1360,3039543),(1361,65289669010057027776749704),(1362,963861589454340182),(1363,1855518784631537696),(1364,1004403884255740070),(1365,19647258443769736931311642),(1366,58337054090517623562469515),(1367,2028404384168011861222355525255174),(1368,1004403884255740073),(1369,16242229475),(1370,1085497264984948905),(1371,55616491363022193669849224),(1372,455612715245090992391564951686),(1373,135797739929686),(1374,9150639008432972570679),(1375,828762947891413043),(1376,986375739971518560),(1377,1053944578527314058),(1378,1035927981263085710),(1379,1116998270905163831),(1380,19647258443765338347929626),(1381,8191345281055680061599),(1382,129207784136843),(1383,11806780951082884792352),(1384,1085497266260017296),(1385,129207784038539),(1386,11806461178466844147744),(1387,132506923581610),(1388,9529810983),(1389,129205167063182),(1390,1094498968963309715),(1391,103673506144330821719752736),(1392,18136064262251954405949466),(1393,134156593750236),(1394,7084261359569871495198),(1395,9113511280876987007001),(1396,13651108582383788974135),(1397,16712130787),(1398,16577749175),(1399,1053962720066658451),(1400,1445686270402904086),(1401,564567761230167837053526679699),(1402,14765490293),(1403,8191345281055680061587),(1404,1085495065357688974),(1405,12684992654),(1406,11409891470),(1407,1121523315976634537),(1408,1053944578527420558),(1409,11585073225236054728730),(1410,9076888057641853968553),(1411,1085473625686335657),(1412,11621858626440848990222),(1413,986391134678106271),(1414,1117027414004564156),(1415,12765628834750780817487),(1416,1693488158186602552),(1417,9113412235774139252814),(1418,1693481561116835896),(1419,134155184119995),(1420,1396207697464320022),(1421,711652309847171095),(1422,1094495120404332698),(1423,9076798001593969860743),(1424,1026942225639637192),(1425,74962293209726508034818248),(1426,1116998273120706712),(1427,13872496542762007986201),(1428,616568497505117774933978185928),(1429,9187586552975295127721),(1430,129203757637771),(1431,9150454358654328242328),(1432,8191075032088930558091),(1433,66498041301227763498385548),(1434,1094477526070509718),(1435,1094477526070542490),(1436,1108013067185963177),(1437,1085496718115152076),(1438,1950091627960090650),(1439,963872585577275478),(1440,119311374540934),(1441,29319845722916825407553568),(1442,12987016787981636993041),(1443,1058467972921270426),(1444,67103500276667713489895563),(1445,1040456869725134994),(1446,1121531563521802409),(1447,73450656099160080155639947),(1448,3579078226246335963158),(1449,999919527894032538),(1450,10551929440923711389721),(1451,1094498968359362743),(1452,9150404801458388541468),(1453,2028466290842674116885172300431366),(1454,1108012515953549478),(1455,1292566082363932698),(1456,8634076146574324023500),(1457,16926990841650492131688462),(1458,8228067599425534058550),(1459,8670992143371883397274),(1460,16712081601),(1461,1121528813870252208),(1462,29319698144468883111936022),(1463,869298094524833945),(1464,1121530463808970936),(1465,132505111232617),(1466,7626978365443625745080110658355225),(1467,106114483200145),(1468,1292586425275514912),(1469,29319698112917294823981070),(1470,5030649197838462411066895628681394),(1471,10551803340134145040406),(1472,74357941011906633402073300),(1473,68916704768357243251392650),(1474,29319845736440270149648410),(1475,129207784661197),(1476,999886538719543441),(1477,1099011914909311159),(1478,986376289995956366),(1479,5866758253904959512718),(1480,1544765462205054998),(1481,102815746965565),(1482,16926990841650492131721238),(1483,106115221414045),(1484,29319698112917294823981078),(1485,26599578080272879938953242),(1486,8966176086144348250251),(1487,1004403884255740039),(1488,12987052816778052313120),(1489,869295894494912657),(1490,8523400165387373060246),(1491,106115221397657),(1492,16309272791),(1493,16712098014),(1494,9076798002144061571207),(1495,1049444827861950624),(1496,1544764912113598486),(1497,74357424408491479600349384),(1498,29319845686869884500393998),(1499,1562802403186180128),(1500,10551929453568162258970),(1501,289712427268365160154757873716),(1502,9076622340315030012054),(1503,4503237210804313755287719671758870),(1504,74357461319975881103687815),(1505,262474119589653374185372729350),(1506,103366643654795),(1507,1855536378965327952),(1508,9076843046387410714824),(1509,8412719700945317200022),(1510,1121502422369616022),(1511,136905507045596),(1512,9187577558970179969174),(1513,12765561280205473407007),(1514,36574286156395326617550880),(1515,1085496716571312273),(1516,8670969634171383144587),(1517,11437373169657520209951),(1518,133606502260949),(1519,1062978719844090060),(1520,1697892797673570336),(1521,106114683740217),(1522,132506990280809),(1523,1585381974309797920),(1524,1121528814205984976),(1525,999887088878010507),(1526,10551893412126692425745),(1527,1121530462130938039),(1528,596758433233301074223644999712),(1529,26296202859679909463449626),(1530,1108019665059864627),(1531,981886983818403975),(1532,1107986123713880115),(1533,8523395679382683443335),(1534,1589806406616678432),(1535,8929224051203585302685),(1536,284744042757759830836367278102),(1537,12618009843415447429145),(1538,96768433021074),(1539,16617195862012337906097615151594356742),(1540,1085496717980942540),(1541,15503966391),(1542,8191075032088662122631),(1543,710650428004830577800832614425),(1544,9187541523578440220872),(1545,1085496718383251629),(1546,66498742345056558871937164),(1547,9076798001593969664135),(1548,1117025764334338260),(1549,6899902026121131114550),(1550,128658296782878),(1551,12986944727638820380743),(1552,16510541983),(1553,125359158263965),(1554,11806353092076122865689),(1555,106114684551325),(1556,40878669783029768294051512579830472904),(1557,9076883578784056942790),(1558,1085494518957662409),(1559,12214657078),(1560,1085473625686147217),(1561,1085473623807074449),(1562,8966203116541158547657),(1563,132506990485703),(1564,132506990485680),(1565,1085495067505336465),(1566,8966180598543021744346),(1567,133605831139541),(1568,1085473625417687185),(1569,9076843046386672410790),(1570,299610809352780439751368302624),(1571,8670969634721742667915),(1572,8670960626972128403595),(1573,1819510327235371014),(1574,16309346526),(1575,1108012517094400166),(1576,106115422830746),(1577,1103503417291456666),(1578,9076892589281846730962),(1579,8966180594142089273514),(1580,8523395679932774531207),(1581,8929066404872709161106),(1582,74357830295411194901184713),(1583,1058448727910523015),(1584,132506923507913),(1585,9187573052623585460403),(1586,1058449279075721355),(1587,1855518784363036704),(1588,74357129089431368774181011),(1589,103367400792108542938767439),(1590,73148535482366097423524041),(1591,8670811988389457379462),(1592,8929309628392866971849),(1593,1094477526137757862),(1594,16711999710),(1595,1026942225773822109),(1596,1085473625417654417),(1597,134156593627341),(1598,74357866968201516813566098),(1599,8929264565456209174663),(1600,1121521666105204940),(1601,9076843046387410739414),(1602,1121521666105114777),(1603,1121502421899804825),(1604,129207381868717),(1605,1117025764266959021),(1606,16510574807),(1607,1089974476467519658),(1608,3579060207452397232153),(1609,129207381631133),(1610,1121523315305275561),(1611,9187586566722613346473),(1612,119311374540951),(1613,1004388484850630684),(1614,129205166784551),(1615,9187573053174482428104),(1616,16376365229),(1617,10551785325185745502233),(1618,1067475172176052429),(1619,1932097572362125344),(1620,1062974870412394684),(1621,9187586568370605449369),(1622,1094478076094898330),(1623,53199119357155448965939336),(1624,75264598451599862023159995),(1625,134156593365165),(1626,1121528813870096557),(1627,900817241917956230),(1628,68916963058801972490772634),(1629,1117025214511390934),(1630,711654509541597217),(1631,995415378108162204),(1632,123616834470152191827386402),(1633,106115422896298),(1634,93696068076206599713513494),(1635,10551929453568162258958),(1636,132506923630673),(1637,1026942225639629000),(1638,9187586567821520969938),(1639,1292624905967648790),(1640,614082944580891819534363836564),(1641,869298093987979421),(1642,1085497268072095913),(1643,1094477525197996179),(1644,100067102228534),(1645,1693488162481840216),(1646,12987052816778589241376),(1647,8191345281055881117843),(1648,4990071992580751785728524608987271),(1649,9076843046385531363497),(1650,1117025764669882573),(1651,1121523315305160857),(1652,9150675063626861609132),(1653,12618090910408166268950),(1654,12618090910408166268998),(1655,8965964399367460831366),(1656,8191178615430451511443),(1657,16926990841650492131713038),(1658,2332704912893443004169322554933273),(1659,58337496888945382551404692),(1660,1121523315305357481),(1661,9187564037178396377293),(1662,1099010266178748593),(1663,16711925943),(1664,8191178615430451503246),(1665,111611974123661),(1666,12765561280206010277917),(1667,1121523865061089449),(1668,116009685147786),(1669,6715340009785081954320),(1670,15704965174),(1671,41210976781975997262128801020868567072),(1672,129205167079578),(1673,94018647244934),(1674,1094503917571096746),(1675,106114013339790),(1676,11811512335),(1677,819684821210210321),(1678,450658839430619424624453533712),(1679,1112517216568737962),(1680,123615100291544634567647238),(1681,29319808829428677921341469),(1682,8191340772507713495199),(1683,819741997224173593),(1684,1058470171877130378),(1685,1094502268303622310),(1686,963870386016215063),(1687,29319808829438021958082586),(1688,1108019114164297941),(1689,1062978718233141391),(1690,15436529718),(1691,16107618358),(1692,96768164503687),(1693,29319808829436374502596625),(1694,129205234262170),(1695,1094503917571219669),(1696,8892380109250009637006),(1697,132502762373262),(1698,1035927981263011974),(1699,8671005642622873198726),(1700,869291496448458905),(1701,8892393620048891740359),(1702,12654903332112488210463),(1703,13872496542762008059929),(1704,132502292406414),(1705,106114214731921),(1706,1099011912359174291),(1707,135805188907062),(1708,7121294492848293650486),(1709,8117414157133615882380),(1710,14765400237),(1711,131956025942106),(1712,4990074469669792943508653083770934),(1713,869295894964723857),(1714,127005405561001),(1715,7121294495598012334134),(1716,103366643761299),(1717,1085497266528559277),(1718,869296444452053046),(1719,3579078221848289452046),(1721,711654512695975969),(1722,8412715217139449528474),(1723,13651113095330338922551),(1724,4990044759108075033841701747089430),(1725,69823878784448976383066262),(1726,1117025214578606253),(1727,114912589840528),(1728,8966144560948835467414),(1729,7932816107058786025568),(1730,98416425255046),(1731,74357904041848494076903570),(1732,74357424408490929508499590),(1733,609136020754375711680917299334),(1734,1094498968963571890),(1735,1089973926375932043),(1736,127005942538390),(1737,80273879416966),(1738,11806208973588706598929),(1739,968376734960574611),(1740,6272586602631016144947),(1741,9076838535089524097190),(1742,968361341193633816),(1743,1966187),(1744,8191340745017036750987),(1745,1098998170074448028),(1746,111829918476942290041921591),(1747,135255299653752),(1748,11437499272096421175334),(1749,62871226962395530910769183),(1750,1108012517093924999),(1751,999919527356768410),(1752,120410080534685),(1753,55314223010125689078906904),(1755,74357461130824695478894730),(1756,1089992620221554834),(1757,9187586566722344992934),(1758,132502963167313),(1759,1121529913046163639),(1760,129207784546474),(1761,12617969311018801094687),(1762,105563720646689),(1763,837756402579128347),(1764,8855274911783164182555),(1765,9187586568371679142057),(1766,132506923581613),(1767,1080994218401956011),(1768,26296202859679909463449614),(1769,125357279027335),(1770,1026926829926490258),(1771,102266125484090),(1772,999887088878010503),(1773,999887088878035079),(1774,986376289995923603),(1775,125356138135720),(1776,3039585),(1777,284755528844466903999347687453),(1778,846779545692659851),(1779,103366643810474),(1780,103366643810477),(1781,716156463526002742),(1782,94569275572254),(1783,1108012517093335079),(1784,136355684122812),(1785,105564660367424),(1786,1107986125593714823),(1787,7084265876919165919265),(1788,1085462629093466258),(1789,58035339121917383789772833),(1790,102816283992218),(1791,9076838540038198575238),(1792,9076892588182670459046),(1793,9076892588182737838246),(1794,12416532649),(1795,1089973926376087722),(1796,131951059804241),(1797,1117025761112727723),(1798,65289410570967669760229511),(1799,74357129084918423297974419),(1800,837764649587949706),(1801,15369715868),(1802,136355616964781),(1803,129207784399021),(1804,15772434605),(1805,102815948292238),(1806,131947905556497),(1807,716157561896435770),(1808,981886983817895994),(1809,132506923630768),(1810,8486335539904827965599),(1811,8191322730618527391891),(1812,609139950058450875203970031750),(1813,87420973473808),(1814,8412566580756741333139),(1815,999886538786652295),(1816,999917325447807111),(1817,118209782366343),(1818,9187505475537685807239),(1819,12986944725439192760337),(1820,8929070911221920907410),(1821,102815948316811),(1822,1116971880478941265),(1823,136905507045564),(1824,435806883542358030672054009992),(1825,8966104026350548566155),(1826,1099010266178748588),(1827,55617118610871343442477204),(1828,6899802946929194852494),(1829,1058470171877269642),(1830,963875879346765849),(1831,129207784521915),(1832,68915893012529461171978410),(1833,1108012517295931606),(1834,129205167136937),(1835,1121502421899878560),(1836,1108012517094195335),(1837,96768365830279),(1838,711649015205322782),(1839,11812397191),(1840,16510656726),(1841,9187586561222571794598),(1842,132503030710302),(1843,102816283992234),(1844,75264709168094750700929176),(1845,8670969634721742692491),(1846,95119165497486),(1847,15906218150),(1848,12987016787981905813536),(1849,1053944579198648486),(1850,128655344214185),(1851,1022435325195247754),(1852,65289410570967669760229521),(1853,106115422945456),(1854,1121528814205984944),(1855,16174882989),(1856,1085464278830661662),(1857,36574286156395326550442016),(1858,1117024664621359272),(1860,1094503917571219657),(1861,134156593750204),(1862,1121502422638133417),(1863,1121531562649469097),(1864,129207784521867),(1865,102815948218510),(1866,130307899768862),(1867,9150404799260976144438),(1868,136349643120727),(1869,136353804386393),(1870,67103463414705313352368262),(1871,963853889651286094),(1872,1053959970750283865),(1873,12953518253),(1874,869292046137147422),(1875,8043428987816060264527),(1876,7121294485151041167390),(1877,125355869692072),(1878,1085473624947933214),(1879,9187347845151808798750),(1880,15637749902),(1881,1121529913046352050),(1882,128658296356943),(1883,9076843037038742798425),(1884,1053967119187017895),(1885,125356876325032),(1886,896308694488260742),(1887,869294795520090166),(1888,132506923147406),(1889,8006850813222590808208),(1890,119311374590104),(1891,193138594659002634868287946758),(1892,1117028513717321907),(1893,74357866968201515739791495),(1894,837756402579759239),(1895,999919524135018579),(1896,134156257861819),(1897,15503909023),(1898,702640713217220636),(1899,1067481767030948006),(1900,130305752514731),(1901,119860794843274),(1902,16510574751),(1903,1058471821681836236),(1904,1058465770743595146),(1905,15772459226),(1906,16175112368),(1908,113947088066166841755746318),(1909,75264709163593900121309396),(1910,74962293209725405503029415),(1911,136905507012792),(1912,9187573055373639614631),(1913,8191178615430451536019),(1914,9076892559591005741203),(1915,7084252339176946802713),(1916,96767426314379),(1917,8191075032089131860107),(1918,792721506018967691),(1919,103916399558752),(1920,8191178615430451511449),(1921,136125575894832257351907518491613175422997),(1922,9076626847212521013386),(1923,1085492866535792785),(1924,79172421288017),(1925,58337459954917691727519774),(1926,8412490009115970584710),(1927,125357279027342),(1928,136350985945208),(1929,103371201321300480420937750),(1930,129205234262192),(1931,129204428841126),(1932,711653962940539014),(1933,8412584596256037666984),(1934,8892389116999019921579),(1935,132505111232685),(1936,132505916514461),(1937,1117025764669620397),(1938,15235121320),(1939,125355869667495),(1940,103915124400186),(1941,132502560841870),(1942,1117023007769755754),(1943,1094477526137757831),(1944,12987219447216089595934),(1945,609135416291474911569611686038),(1946,103367622207080622914215958),(1947,8634121186418619629703),(1948,4929207434422819854418668634185878),(1949,1107986675684991111),(1950,1121531561172869304),(1951,100616723611783),(1952,127005942538418),(1953,8523422683936205406358),(1954,601709892007997355495731306630),(1955,127006546411689),(1956,126454441320478),(1957,986391134543888539),(1958,1035914781552861214),(1959,16309248215),(1960,5801338663746843266007961497813024),(1961,1040449723772100767),(1962,11437499272096421175318),(1963,124806986301610),(1964,12654858277971051143182),(1965,1121521114201645228),(1966,1094495120404078731),(1967,616568497505009667649112965272),(1968,10201473048),(1969,94569275523096),(1970,1040455773703241863),(1971,128654404550762),(1972,1004403333560213654),(1973,103366643785875),(1974,132506923171921),(1975,564568062502270437392521543818),(1976,122609975640142),(1977,11544100942),(1978,132505916629165),(1979,981870484633411611),(1980,86446239585456102966550542),(1981,11544100960),(1982,8892357580805304287377),(1983,16175112385),(1984,1917158),(1985,8486322025807209447558),(1987,11811512359),(1988,47153494062834282639663137),(1989,702645114417979425),(1990,9150404794861318774800),(1991,711654509138894875),(1992,1085481872895901865),(1993,7896044219949998620695),(1994,79167052046361),(1995,94569275457552),(1996,12987052816778924785689),(1997,126455381295206),(1998,869298093987979409),(1999,9187564038827596390553),(2000,103915460051110),(2001,8191075032088930541703),(2002,11806208974138932191257),(2003,94911671576630870917136428),(2004,136905708314840),(2005,106115489857681),(2006,1121498023584800846),(2007,132502560956561),(2008,136354877866097),(2009,11812519951),(2010,1062978719373934731),(2011,9076626847211648532614),(2012,8412719701495811244200),(2013,1085496718316085393),(2014,130307631538349),(2015,720663361889706119),(2016,15975317252734481530905),(2017,11806461196059701379097),(2019,8043492070650799079567),(2020,129207784661131),(2021,9076635854963142344819),(2022,716158662683549838),(2023,1324114368224616471),(2024,74962477695182193261068430),(2025,1026924631440031898),(2026,609136020532996765652469596294),(2027,999887088878043281),(2028,1751956332824813574),(2029,68916815340717699916611740),(2030,8892393618399087263920),(2031,129204428611723),(2032,129207784308875),(2033,9076838540038198575247),(2034,999886538987937931),(2035,1115169304938632429110081844723050369817632774),(2036,1121529913650503849),(2037,16617317571321613030285861654378921990),(2038,132505513893974),(2039,68916999790144038502604950),(2040,1085496717511073962),(2041,596758430023418982762189094944),(2042,74357904041852894002430098),(2043,981870485908709403),(2044,2312442309725920209139147519655954),(2045,206716307021912),(2046,963876433666711638),(2047,70730683680984159791423654),(2048,9187586566722344911032),(2049,14362222678),(2050,8892389114798721532049),(2051,8117346603139205382289),(2052,981871590655615111),(2053,18136064199188363872485390),(2054,1121529912845025458),(2055,117661771554950),(2056,981886983952621703),(2057,8707655931444491026493),(2058,6863008500583537827867),(2059,66498483964537087903039633),(2060,113643491624268673533354039),(2061,1085496718316142761),(2062,15705227350),(2063,986374640459890766),(2064,53198639728292136364368008),(2065,279803768724115271212572344337),(2066,40878426364402150031720384583534444694),(2067,132502963724445),(2068,69823878802445780156358806),(2069,16107880534),(2070,8412584596254762442891),(2071,1094503914618151085),(2072,8892123369431062618246),(2073,1121529913650028701),(2074,9076892588182670483622),(2075,1049465169229701263),(2076,12765583798204147130397),(2077,1108012513067032647),(2078,8707921668563799457930),(2079,14362746966),(2080,8670974135570443640989),(2081,1121528814138876080),(2082,128658297241686),(2083,1040455773703315625),(2084,122601586933790),(2085,8633778838071021232156),(2086,8523413698179507732623),(2087,1004402778501988382),(2088,702640713217089569),(2089,302201151161763801753320811776132677640222),(2090,8154420235271450837128),(2091,5903674260600472608903),(2092,6973711525362110013470),(2093,8670996657965620330655),(2094,1116992768381034553),(2095,94569275555868),(2096,133057081778349),(2097,75263491412736369298186390),(2098,131952939434096),(2099,702614873418768417),(2100,111829881506892948957519927),(2101,9003105606939492958390),(2102,1884256),(2103,1058470169930997930),(2104,990912328102002771),(2105,1950075682826665998),(2106,864778000343506977),(2107,131954280882240),(2109,125356205236392),(2110,128108406907051),(2111,6862891410292029530143),(2112,986376289995858059),(2113,1085496166009733226),(2114,1053948423730757738),(2115,869297544232272025),(2116,8966144563144973156511),(2117,124807523311784),(2118,69823805015474982675021977),(2119,10551974491763392094230),(2120,1116998823144915064),(2121,74357904050860093257121960),(2122,564568062428433916003351756886),(2123,9076766473646993752153),(2124,9076626847212990881945),(2125,1080944184179867727),(2126,8670956114573656211590),(2127,869297544030847121),(2128,75264709168090900665401496),(2129,8855301930079440609313),(2130,864774697848676383),(2131,711652310518341665),(2132,119858311528538),(2133,6530904090399973056543),(2134,711654513232846881),(2135,1085496718316282025),(2136,72844901921771755282858136),(2137,1116976276981882958),(2138,9150566947541339070491),(2139,106394622395774242019573792),(2140,106114483216529),(2141,1026926830463320232),(2142,7895891089862395871265),(2143,6346436651865592307745),(2144,122601586999374),(2145,708157923351723369901733822496),(2146,1121502421430018193),(2147,106394622792095407274688544),(2148,711652313672720417),(2149,8486186877131357364311),(2150,702614873418506265),(2151,1080949682677227553),(2152,8855139800492855271457),(2153,56825417187140972361957516),(2154,1085473625686122641),(2155,9187573048776301314216),(2156,9187573048775898833064),(2157,284753715345052498618726211606),(2158,9187573047676252913815),(2159,614092616614777675253462270102),(2161,1117025764267008173),(2162,6346436645264831029279),(2163,86446239585456102966550550),(2164,9076838540035715571878),(2165,1040455771018895529),(2166,8855401009271242760281),(2167,7895909108658951888924),(2168,1099011915513651410),(2169,8191178615430451437703),(2170,8191340757661487718547),(2171,986394431937814670),(2172,111612242542731),(2173,824252750724522122),(2174,8043483056850581823504),(2175,29319808829438023770046493),(2176,6862873421734660751393),(2178,67101249760372774411485280),(2179,8855148809891132743705),(2180,188030850195478),(2181,74357461329006722274394280),(2182,925792),(2183,1966176),(2184,1058448729051627689),(2185,842273747645841542),(2186,9150666051479267631272),(2187,1966310),(2188,128658297274458),(2189,702614320642777113),(2190,15975673079436241494042),(2191,129204428841102),(2192,68626385359346965059001263501881876506),(2193,106115490054317),(2194,11584825526706189361181),(2195,127006546518185),(2196,74357941011911579526463656),(2197,16108011616),(2198,1414234198319259698),(2199,132503433453707),(2200,1117010366876155993),(2201,1117024663345430617),(2202,8412584594056745975980),(2203,1117010367815032890),(2204,106115221495968),(2205,981871590654828571),(2206,435807186068978857755702050950),(2207,864778000075071521),(2208,7084198295981418356761),(2209,4503170356299979389727996321210401),(2210,67102135213101559642742929),(2211,9150427321111833264248),(2212,74357867080793157906251926),(2213,6899798441129537486876),(2214,284755528844466903997535723542),(2215,7084274891266119106703),(2216,7084234350619175419937),(2217,4503170356299979425757340612689953),(2218,55616380669045303061651592),(2219,4503170356299979430260940240060449),(2220,4503214924862473048370571058618457),(2221,126456723021888),(2222,8412490000869834711177),(2223,9076897096179270721714),(2225,864777996383928353),(2226,999919527893639322),(2227,8486367051903113371681),(2228,58034269170230913495998497),(2229,475425498197522270584937652257),(2231,8191178614880561479833),(2232,15704342631),(2233,132502560841867),(2234,15436824666),(2237,15436562490),(2239,121510666264714),(2240,132503433461929),(2241,1117025214511497389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290e28a81891485 0x8e4377817b07b5 0x2b343178d7d0afe 0x343c7c0863915ae) (w 0x445c1898ab30e22 0x1a6a038c73d00e2 0x1fb22bfc0d701b2 0x2cc4388c20f041a)) (q (w 0x343e0f391530226 0x35c653a81fb14f1 0x77c687905310f9 0x343e0f381c119e2) (w 0x452a6dac1fb1be5 0x37ee6fd8187040e 0x78c103820d1b65 0x36ce0f3806722ae))) (q (q (w 0x3a1e83a817d22d5 0x35c2773c2070f55 0x343e18980711a1e 0x414441e82050ff1) (w 0x5c40f1809b1f0b 0x79c6d9914301a2 0x1c41898d0f1ae2 0x219c0fd88e680e3)) (q (w 0x2cc0218f7c9a1f 0x1d404a80630b3e 0x258a031c2fd22e6 0x36026d9c9190cae) (w 0x2fe41cf4f7d8242 0x2fe63b7876107c6 0x3aea7e2c0711b65 0x414e16d82dd050e)))) (q (q (q (w 0xeca670c00b19c1 0x1aac8af5079854a 0xc7c272869aa1c3 0x61466f51038d7a) (w 0xd7c089839699bf 0x91411b823b1f6e 0x17542eb866aa287 0x1b0c0908d8aa297)) (q (w 0x454e2718af69b17 0x1bea8abc3b51605 0x49460646fb9636 0x202c104882e9637) (w 0x8dc122861e981b 0x311e0c48c46a2bf 0x320a81ac2512069 0x61c3cf51618c0e))) (q (q (w 0x110c298516b8306 0x2df65be8696a2db 0x229a8bbcad303c1 0x11fc2354ac7958e) (w 0x367c328896488d7 0x45f676b866ea2f3 0x4616018802d0a71 0x1e8c8c3c16d0add)) (q (w 0x195449a518992fa 0x20947ca8862a317 0x43947bd518da192 0x458e8b1890aa31f) (w 0x46464a081fb11d5 0x242c46e820f0ff9 0x46561078808a327 0x21628cbd19110d5))))) (q (q (q (q (w 0x7a641e881b03d2 0x20b28ccc1f3101d 0x35e28cdc8eb041a 0x1e8c5e9519d86de) (w 0x3dc4bb519f936e 0x174c76f49779f4a 0x3e968ca89409dbf 0x1c4441282091005)) (q (w 0x1c461838e568413 0x465646e865511d5 0x468649a86551211 0x468e256875317d9) (w 0x469618483032151 0x23a23f4c4850fd1 0x122c59151a78cae 0x2ebc33651a9890a))) (q (q (w 0x1c442278f7a975f 0x2c0698fd48e23 0x341e30a8d069fab 0x367c8d5d1791225) (w 0x46be8c38a76a35b 0x1f628d8c4e50645 0x3ea459447d981a6 0x121424680269653)) (q (w 0x1b5c2f58692804f 0x1a4c8d88694a367 0x395a8d8c6bb17de 0x14c2595c38b1656) (w 0x7b48cc51b5a366 0x46de5919116a333 0x44e2587cb0f10d5 0x286c79291398712)))) (q (q (q (w 0x10ac4d951b9843e 0x466e8cd89409367 0x242c48490391081 0x46f66268f80a377) (w 0x238c42381ed10c5 0x461c58751bfa0ea 0x242c32a8940961f 0x2ec27d8ff8a383)) (q (w 0x68c87385bb0b72 0x1d84393870b0f62 0x15c4312845d0742 0x346205dcf8f235e) (w 0xf947bc83a105be 0x1ea43b887330e1a 0x210448983bb0176 0x22e205dcf8f121a))) (q (q (w 0xf8c1b0836b13fe 0x106c28791210ed2 0xeec17e89d30fd2 0x468c42689691012) (w 0x1cdc8e080bb0caa 0x3e3c33a8591232a 0x16c470986bb0a2a 0x272c7d086ea8177)) (q (w 0x3c941af86891f7a 0x46c7b48265222a 0x2ec8d644fb8d76 0x28240e240bb9f02) (w 0x1c4c05280908c4b 0x1c1f389b70b76 0x1343b887330f5a 0x461c44287a90f42)))))) (q (q (q (q (q (w 0x40c29b84c509ca 0x99c31280f101fa 0x23cc35d905d1156 0x94442e816d1106) (w 0x1e35d85fb14e2 0x10a400386092359 0x308c7c0890b0b62 0x2ec2c8890f11ba)) (q (w 0xbf44e94007a37a 0x253c4048c23009b 0x1cdc32a816d2346 0x470400380bb235a) (w 0x3e042c891bd0b62 0x371402691ac800f 0xbf461c40918b62 0x39c087814c8c4b))) (q (q (w 0x308c0488f808d13 0x1c8df91c11a1e 0x1e8d091bd0b62 0x16aa048c6391871) (w 0x30f42e2848b187e 0x250a504d06d0e27 0x242c61a8a718ca2 0x24f45048c2320da)) (q (w 0x103c65f4a09800e 0x121424591b6997f 0x1bfa68cc5ab082e 0xc3c345437386e6) (w 0x32a487085bb076a 0x46a459185ab0942 0x32fc35d85910c72 0x45d43898f8f222e)))) (q (q (q (w 0x1a2e3898e130b62 0x24247bcc651126d 0x1a5414287e49f43 0x19043708c4f1316) (w 0x1aec61e85c50852 0x16a476f85a70836 0x1c5048ba90d16 0x460c17b8f24a1cf)) (q (w 0x445c31c809117be 0x16a476f85a70836 0x1c5048ba90d16 0x1c4c88b50e7a1ce) (w 0x46de04a9168a35f 0x41aa312c6390c49 0x171427d91bd8dc2 0x44fc3129117187a))) (q (q (w 0x169c76f841b1412 0x16c46e291bf0b52 0xe6400390e71752 0x13ee35d91b4800f) (w 0x2826104915111c5 0x3e3c1dd9121154d 0x46fc49688e3108e 0x14ac3ec900c954f)) (q (w 0xafc4e582d68a57 0x14dc2818da307b6 0x1aec83585ed0bd6 0x1aec8d985368fb3) (w 0x46ec58788e0a1cf 0x1eb43b887a107c6 0x9c70485bb0f6a 0x368c1da83db057e))))) (q (q (q (q (w 0x439c26285030b56 0x2a9c3ec8387044e 0x1a9c36b85910c0e 0x28ec29583610d76) (w 0x9e2d891bf0732 0x368c3f282bf0fd1 0x2ca461f86950b56 0x3ea465f80270b8e)) (q (w 0x9e35d86a7169a 0xf644e58cfd05ad 0x1a5483583470fca 0x308c309860d0b8e) (w 0x2d347d48399004e 0x1aec35386d71476 0x4092013cba9000e 0x255c548847f0f8e))) (q (q (w 0x1c4c59486391c7e 0x1a9c5a68fa9197e 0x183488b42278d76 0x9c1138c230c26) (w 0x3ea436b8ba90a56 0x1aec00386a71476 0x176489440078732 0x3b5c33640278496)) (q (w 0x34c29b85eb0be6 0x16ac44c90e10646 0xe6435d82fb0fd2 0x361c7ea869a8be7) (w 0xe6435d85f30b8e 0xbec3f445f3997e 0x17cc28187c78b56 0x3f5419145f3800e)))) (q (q (q (w 0x16ac28190e10fb3 0x1aec2f987132352 0x17ce65f8e130732 0x17cc553d1af2359) (w 0x409c02a8dde8be7 0xf5c17d8a4f1dca 0x2c3e1cc80070be6 0x3f560f38fab2319)) (q (w 0x2c3c8d65025a18e 0xc1c1808f24961f 0x431e31c809117be 0x30f42e284c518a9) (w 0x1e8439b9117230e 0x164488790250f5a 0x46f45ef4c3d8d76 0x16c41cc8c3d2372))) (q (q (w 0xf5c76f8c23218e 0x308c8638fa10b52 0x17cc2d48b0f1dbe 0x45f22f9cba9000e) (w 0x422c3f28e6f1952 0x43842e3912704ca 0xbec3f485ab1132 0xe6465f8e130d76)) (q (w 0x30f67c7839e961f 0x388c1be82851551 0x130c654830b2116 0x18e459185ab17be) (w 0x384c58787132352 0x2ea40038aa7197e 0x409c6ef4aa78be6 0xf5c58382fb1dca))))))) (q (q (q (q (q (q (w 0x2a9e0038aa70be6 0x16a476f90c71845 0x2c3e55391ac960f 0x4452110c2211f55) (w 0x2c3c88b85c5224e 0x17ce55380070be6 0x140c298852b0a6d 0x122c30685eb0836)) (q (w 0x422c3c48e3f0b8e 0x1b5c5a691b11e4a 0x17cc3538a3b1f52 0x1e1cc86bb000e) (w 0x46a2295d06711b9 0x253a2f9ccbf0e26 0x2cea553c90f0caa 0x26bc4764b0f9dbe))) (q (q (w 0x31567449116935f 0x19444a945678ace 0x1c4c2f99116a04b 0x1aec28f8a810176) (w 0x1c8df85090b56 0x462a05dcba90b62 0x2ec484892d0d16 0x2ee5d485b1237e)) (q (w 0x3c92345c9f707cd 0x1a4c2e385fb04fe 0x13c33586e10586 0x11448d68a8112e6) (w 0x147c54080bb1846 0x1c5d485230d76 0x419c6308566a0cf 0x16a44c68c230a12)))) (q (q (q (w 0x2ea428f8a810176 0x1f1a05dc6bb000e 0x159e05d80070a12 0x46b23e3c651109d) (w 0x30c48c645678ace 0x308c17d8a8ea0cf 0x159c05d83d7145a 0x34622b3d1ad000e)) (q (w 0x1c2848713197e 0x31546114d198ace 0x16a41eb8b0f004e 0x1c35d85671a32) (w 0x147c62640278176 0xc3c52986970b8e 0x28043d4870d073e 0x242c4a0884702ca))) (q (q (w 0x13a05dc6a70d76 0x368c1cc83db057e 0x14242d584850d4e 0x428a2b3c007004e) (w 0x16e42db852b0956 0x30f45fa856e9403 0x1e843da870d1f1e 0x412c8dd4b0f8f5a)) (q (w 0x1a4c2628d050ada 0x1eb43d08c4d0b8e 0x14f435d85671402 0x368c1da80bb0ab2) (w 0x1c01386a70a12 0x2fa450045678b22 0x16c43498b0f0b8e 0x14f435d85670a3e))))) (q (q (q (q (w 0x16ac24584850ab2 0x14246d183b50176 0x164400380270d4e 0x159e0b291208177) (w 0x2fd62e390dd17a1 0x1a4c3f285bf0b8d 0xf545d4851f201a 0x16ac20b86bb0176)) (q (w 0x9c35385091b46 0x121402740bb800e 0x8045a182df0b56 0x24b42c8853d108a) (w 0x1a9c2848da3076a 0x1c01385591046 0x27fc5fa45bf91c2 0xd841b488af0b7e))) (q (q (w 0xb7c3da8771184a 0x16444708b430b72 0x14246d183b50a7a 0x208c42282010d4e) (w 0x9c05d892d0ab2 0x2da47bc45bf800e 0x9c05d89090b7e 0x239c7e087a88177)) (q (w 0x117c1da83d70ada 0x20a451684c506c2 0x243c5408a8d129e 0x2ec611893d1262) (w 0x15542ac86bb0b22 0x3dea05dc007004e 0x16fe4e786151522 0x129c21086030881)))) (q (q (q (w 0xf8c66081350efa 0x3842df894307ca 0x1da439181a301be 0x238c0b281ff2242) (w 0x242c4128847127e 0x1aec49d88f9111e 0xed42ac86a70a7a 0x18bc5488f2481bf)) (q (w 0x2c3a070c9cf0c2a 0x37c0708a011842 0x1564353853d0d76 0x3dc80540df876a) (w 0x218c4588295010a 0x16c455486331d62 0x3bbc30d8ef10dee 0x211c7bd81650716))) (q (q (w 0x1e245b486bb104a 0x2c3c2dc40e18d4e 0x38437b85b1215a 0x1a9c29e86bb01be) (w 0x11fc8ba83b50ab2 0x368c23984850916 0x14242c887130b56 0x2ec00380270d4e)) (q (w 0x16a476f8c2281bf 0x9c2aa80bb01be 0x7fc4194007800e 0x9e0f491991022) (w 0x33ba05dc2990fc9 0x2ec1d740df978a 0x99c69c40bb8762 0xc0c1848dd681c3)))))) (q (q (q (q (q (w 0x9a40948b34826b 0x1b40bc823883d3 0x2a5a210c9a9195a 0x11ce0ba84418b62) (w 0x398a253c3cd1e49 0x99c2fe455584b6 0x8e41d645bf885a 0x2f1406f89bd02f2)) (q (w 0x3d6c12f835881bf 0xa9411c4603863a 0xb7c1da8de68c37 0x11fc526472387c6) (w 0x14245d949318916 0x143c0ad4a018a06 0x2d347af4a818a06 0x19544694a978a1e))) (q (q (w 0x30f60038bf5918a 0x17cc62ac65111a9 0x330600388c5119e 0x140c87085090fb1) (w 0x32fc3898cc10b56 0x1fda3eccc3d0d76 0x1ec42dd84ad0c4a 0x24416f83e70ede)) (q (w 0x40d430046259196 0xf141958337067e 0xf9c1f182e305ce 0x1ebc3b88757130a) (w 0x189446a8e710f6a 0x2ea42d8885703f6 0xdac3ec819d1846 0x233c35d85911182)))) (q (q (q (w 0x30f446688c510ee 0x1c46588d9114a 0xcde389917a8657 0x31521e2c007187a) (w 0x231419583c5160e 0x45ea195cc3d000e 0x1c61e832b0a9e 0x22c1748a7a8657)) (q (w 0x18062d88c4c878b 0xbc4312c2f71ee5 0x11747fc47d98fd2 0x15c42dd85b901fa) (w 0x1e843d881c50ade 0x11763b4876f0e56 0x2d2c3058f371379 0x1bac6f382bd054a))) (q (q (w 0xf9c1f182df076a 0x2264870832108ba 0x1f642d584f10a1e 0x244c82e885d02be) (w 0x243448488dd1082 0x2a9c33a85151216 0x18048df85910d76 0xa948b9445d8656)) (q (w 0x1fa42d590e1137a 0x468c40482fd01c2 0x470432a884d02be 0x180435d85910e6e) (w 0x11741958601237e 0x12b48d288008fb3 0xf9c3b787b10b76 0x2a9e2c887e905be))))) (q (q (q (q (w 0x10b48d280691379 0x3c425685371002 0x27041a085bb04a2 0x1da43b781970f62) (w 0x24e41b5892d0d76 0xa5c27c4b07861e 0x26443d7854b130a 0x1f5c25086050b76)) (q (w 0x182c38286710f82 0xf0465990a904da 0xf8c16f83b50786 0x43842848b0707ce) (w 0x16ac27885030a1e 0x2384496836b154e 0x24bc44588451272 0x18048df845d0fb2))) (q (q (w 0x1aec33a85910cb6 0x34348d685db0656 0x194445d43c19f02 0x117617e8fde8787) (w 0x2c8c52684c308da 0x32fc2f985ab0c72 0x1c8c1f344f19c26 0xcac278911689f3)) (q (w 0xf061e084f18e26 0x250a295c52b1215 0x3e022f9c84f040e 0x7ec438460193ba) (w 0x7ec42a4605928e 0x39bc62b47059162 0x3cdc308800d0532 0x1aec06f82670b7e)))) (q (q (q (w 0x308c7c083d1145a 0xcac1e88a2d0e47 0x71c79847d78782 0x1da43b7872b0f62) (w 0x21429e85570d16 0x13046e282dd08ae 0xbd413f828b0512 0x18e416f81570fca)) (q (w 0x379c1d883ad0856 0xf4415380df149a 0x262c3088ee088af 0x11b422b44c18852) (w 0x16443eb8c652082 0x28b461185b10b52 0xf0419583d11752 0x41042608a7888af))) (q (q (w 0x308c22b919518ca 0xf041e88ba9145a 0x2ac16d43c18656 0x1f9430582811876) (w 0xfbc3f485ab21c2 0x2a4c51686bb044a 0xfda22bc3cb2162 0x16c41e5845705f6)) (q (w 0x2ea419583c1235a 0x37a44fd44579f02 0xbb417990948983 0x18442608e7a8c23) (w 0xf2c516851508ae 0x2ea42d8832b0782 0xf041e58a2d0e46 0x122c31744578656)))))))) (q (q (q (q (q (q (q (w 0x130661f85ab08fe 0x1f92278c4f108ad 0xa9c6618de705e6 0x13c482083cb145a) (w 0xf041958ba908ae 0x77c8a781e48783 0x13c62848a9688af 0x171a308cf2521ad)) (q (w 0x147c29186930aaa 0x368c1e79095169a 0x1a9c35d851509e2 0x379a278ce130b62) (w 0xf3c14c8e3f0586 0x13c42ac8b4d1fb6 0x1aec5d485b11c26 0x13c61e086a70656))) (q (q (w 0xe945a6851f2019 0xf3c23f8633212a 0x14546d185ab0dce 0x11fe2d886a70d76) (w 0x2ca47ed83cf1965 0x32fc23f8509169a 0x18d42e98ba90b62 0xcac35d84f10e26)) (q (w 0x4aa23fc3c10d4e 0x13ec87385b12012 0x32fc6d18b290a06 0xe3415e8c511ad2) (w 0x122c6408a3b169a 0x2da41e58ed1145a 0x1a9c19586bb08fe 0x373c6f3447f8782)))) (q (q (q (w 0x320436b861319fa 0x1a9c35d83d1145a 0x18d43208f2489e3 0x1a9c2d48a8309e2) (w 0x32c41e88a2d1846 0xf0423f85a90b4e 0x29ec42e432b8656 0x1b44d443c191ba)) (q (w 0x1cf4195447f995a 0x182c178909489e3 0x14543f488950cd6 0x122c24285b11502) (w 0x14bc73b899e89f7 0x1aec1328b4f166a 0x147e65f8e130b62 0x1b94656847f0325))) (q (q (w 0x147c2e391031716 0x384c65f85ab09f6 0x30f454084f10b62 0x38cc21041938656) (w 0x30f418e819307a2 0x1c19b81938656 0x231461a8c54866f 0xcdc611917b000e)) (q (w 0xcde0c98007119e 0x16aa27dc3b513b1 0x147e1958a811262 0x2cd479c825d072d) (w 0x3b7c21081291e5e 0x2ea428f85a907a2 0x9761958193066e 0xc7466182a70325))))) (q (q (q (q (w 0x64e195825d066e 0x40cc6118a831bad 0x89a12ec8cf0d4e 0x1a8c4e289731cee) (w 0x13040c9832b05fa 0x64c12e88cf0c72 0x2a441ed4227800e 0x2ca42848ccb1b46)) (q (w 0x57c8d187f7044e 0x32fc3898857197a 0x20ec27885b11196 0x23144608c3d04ba) (w 0x1aec2c888cf1192 0x89e0c986a7000e 0x11fc1e786031e49 0x36fc35d81e9047a))) (q (q (w 0x7a6353815b09ca 0x3d6c51d852106b5 0x56c0f485c7205e 0x1a9c35d8dbf063a) (w 0x39dc4e285c683d3 0x2f4489382f321ba 0x122c71f83d51bae 0xe045b48bef1902)) (q (w 0x1a9c0f488cf044e 0x1e003832b0326 0x1c5d98a011851 0x246432a89688327) (w 0x12742498bb483d3 0x71c24c85ba844f 0x1ea43d087330f5a 0x8e2113c2270ae2)))) (q (q (q (w 0x1b0c1af8e330242 0xd841878aaa84bb 0xcae1328d9106be 0x2f2c12b8e0506b9) (w 0x8ec01682dc866f 0x3cfa210c31b06a2 0x1bec42a447f805a 0x283c28e44c19a5a)) (q (w 0x22ac6e8885c89e3 0x374445b451f920e 0x205a290c92310d2 0x9aa301c8111ba2) (w 0xe2c6ef46fb805e 0xb5c81b82d88e27 0x1f5e35a86f68e47 0x3aea3ecc3cb191d))) (q (q (w 0xf2c74687d9145a 0x225604581c88fb3 0x39f2498c02d19c1 0xa742e1499f8c8a) (w 0xbbc07082d71bfe 0x36544ba81c69353 0x5740e34a0182ba 0x2a0e2d68d8a9503)) (q (w 0x1dd254bc2871609 0x1dd2063c4f5018e 0x6ea27ec4fd017a 0x191c6b54775858e) (w 0x182c1c18292954f 0xb0c5b5429384be 0x18f473e4aab97d2 0x4ec05e81c4960f)))))) (q (q (q (q (q (w 0x27477d40bd81e6 0x25ac328891681e7 0x5344b980b69653 0x6be0d780ae969f) (w 0x3be25c5c09d1a85 0x18fc2484ba9801e 0x2f2e10c81de976b 0x190449482bf0aed)) (q (w 0x2f4667588e08aef 0xeca5f4c0951d25 0x17f25f7c31b01a2 0x35454e4c298d82) (w 0x19c14f4c35831a 0x275e35889d69877 0x4261ec6b90bf9 0x31461528e1b15fa))) (q (q (w 0x315e3ca8a590ad9 0xb72632c2651851 0x21f2658c35f0756 0x16ca65ec125023e) (w 0x2f02660c183031a 0x72a134c6f504d2 0x37bc28e41cb89e2 0x1bd43838a0d068a)) (q (w 0x108c2fd893e9783 0x19c2670c6f5083a 0x33be37a86151b96 0x346618a815d17e5) (w 0x3e7a696ca070a35 0x199c4384d39990a 0x1e8e3d185728ccf 0x3c32655c6b71955)))) (q (q (q (w 0x3b046b5c011001a 0x2be61788af89b17 0x45826d1c31511a9 0x2bb45be4dbf8d66) (w 0x229a5bec6990d2e 0x2b1a6e5c81b01f6 0x1ac47754ac793ee 0x2b8618a8ae09b9f)) (q (w 0x55c28c8a0f0389 0x1204652858b098a 0x37be007846c8903 0x398e35986071791) (w 0x1acc57f8c970b85 0x26da737c61514c6 0x39f273bc16d0f46 0x3dcc73dc64705e2))) (q (q (w 0xbc43374e8d9cde 0x106c5118cde9d83 0x232c3f3884699bf 0x11f45ef4edf91c6) (w 0x184c5114eeb8c5e 0x1d22778c6d70dd2 0x132c02e865308f6 0x40e42b88917034a)) (q (w 0x15a47fb85670742 0x1d6c4628841121a 0x3dc40c9405d8f42 0x10e474f805d1de2) (w 0x1c943d885bb0b72 0xf8c3b4876b0ede 0xed41e785911216 0x21040ff8cb30dd2))))) (q (q (q (q (w 0xd841c386f3103e 0x243c36b86db0c26 0x3dcc32386b71222 0x37347c0405d9a0e) (w 0x10e61788de88327 0x2acc68381931ee5 0x3a3446e805d0d4e 0x128458785ba80bb)) (q (w 0x2a9c2958e25118a 0x242c4e582bf079e 0x164479286f31212 0x2f3c3098ef1076a) (w 0x28ec53186a71c7e 0x243c5758ab3192e 0x3a347c0863900ba 0x185417b8e2280bb))) (q (q (w 0x3e0402e81931ee6 0x7cc4bb405d9d1a 0x1b5e1c28ab088f7 0x17d2379c2a709f1) (w 0x40a23a4cbc90886 0x417446e4977821a 0x151c07c8518961f 0x413475885f6992f)) (q (w 0x445a683c6f50c3e 0x39b2746d1ad0b8a 0x3c3c16d4e6d853a 0x260c0f98b549de3) (w 0x7cc3b8873307c6 0x7cc16f83c09307 0x207c04282d701f2 0xe1c539826511ba)))) (q (q (q (w 0xf061b0885d0702 0x183462783470db9 0xa7483743478dea 0x1d961be8764989f) (w 0x3be640780f91129 0x882786c15f1945 0x326436e4f2f8792 0x39441fc4c9986ba)) (q (w 0x394615382fb1bce 0x19a4798c5ed05ad 0x12842dd891c8cd3 0x17b460988889e6f) (w 0xa9c7f682d71aca 0x26401d80b49827 0x3cfe6a48f1a9e73 0x247259fc1e7167d))) (q (q (w 0x210c1c488210402 0x178e2f188de9ebf 0xfdc1fc83c91ebd 0x2cfc84f8889060a) (w 0x178e2f18b3f83ce 0x3f340888c5113c1 0x217c0ba809b03b6 0x247410681fb1042)) (q (w 0xd8c46f85e31086 0x178e0f38921167e 0x42f446f8ffd1085 0x1ffc48e820f040a) (w 0x182c33845e38bc6 0x1f425c80b6967f 0x3d7e07381b68973 0x18f414c8c130c61))))))) (q (q (q (q (q (q (w 0x29fc32a8927124a 0x2f9a7e0c9070ca2 0x22245318cef0a7a 0x2f9e2f18f750d4e) (w 0xa641e382ed1bcd 0x3fde01884309eeb 0x10e27fcc3910db9 0x32147344ffd996a)) (q (w 0x944552500d9476 0x65c0e48343010a 0x3592552c5e30e56 0xb5a814c25b21d2) (w 0x323a37dc2d90df6 0x12ac2de4e0b9c16 0x18fc2328a4ca05f 0x40d62cb8570a067))) (q (q (w 0x2b5a81bc09f10bd 0x9e43de5041854e 0x17e42218ff684f3 0x182c12d8b3f05b6) (w 0x249c820901c8f7b 0x2aca825c0212006 0x8482585c31826 0x39ba609d003124e)) (q (w 0x18e43778df112e6 0x170c559860b139e 0x8c6118876ca097 0x1ccc4f089c9206d) (w 0x16f434e87b51aaa 0x178c48e8e9b1322 0x128404288211256 0x2da416d80690ce2)))) (q (q (q (w 0xa04147838906c2 0x22241e5830707e6 0x249c0108c13115a 0xf2c21c4d55a006) (w 0x355480189270042 0x379c153901c9aab 0x400c49380211fda 0x2d344b98ceea06f)) (q (w 0x24745fe8be6a0df 0x1bdc777906f06c2 0x24842f186b10c2a 0x40c0ac4be791be) (w 0x2a920acc1c70392 0x22c04687ff056a 0x3b7442f890702b2 0x152c3be8a291236))) (q (q (w 0x16f42cd85970b32 0x23d4443891f0b76 0x56637a872b0bc6 0x171c20d83a51139) (w 0x19c459f86170e46 0x12840ac891c8b37 0x248445686f50b36 0x3fb41e888431826)) (q (w 0x24ac80189270042 0xf8c3b787b10ed2 0x237c2f183b5143e 0x313482241599aaa) (w 0x2f9c5718c7b02b2 0x8480189271826 0x19ba0accd55076a 0x5642c886e71e6e))))) (q (q (q (q (w 0x287c1f1876f0f62 0x237c60985e317ce 0x847f683b51aaa 0xf8a0acd003124e) (w 0x24ac50f866d0462 0x56434e86a70dc6 0x40dc1da88891fda 0x304c80189270bc6)) (q (w 0x10e20accd5511be 0x249c0ac8231879e 0x13aa010c0212006 0x566281857d01b2) (w 0x299c16d8b5d1fed 0x377a2becddf1d72 0x1b246d2459b879a 0x1d5c0838dc31eaa))) (q (q (w 0x1e943e58a0d0f52 0x37ac0ef4617899a 0x14fc2a0877c8fff 0x1da43ed8b748a7f) (w 0x229c1078b428efb 0x13416f82fb0fea 0x288c1da83531162 0x18e457186eb0b22)) (q (w 0x195445d88b71172 0x221e45a86510cae 0x222645b86b3117d 0x268c68880331b09) (w 0x22b61598278913b 0xfdc1fa828720f5 0x287e32b88b69243 0x2b12552c0210d7e)))) (q (q (q (w 0x2dd61528d8f0d72 0x2f9e35c85c30bf1 0x33aa5fec5450b79 0x1514609c5bd144e) (w 0x22ec32788b69aab 0x3fde3d685ba9e6f 0x2222801c1652069 0x133428e8f350846)) (q (w 0x2b1c10486f29113 0xa9c7288faf114e 0x194435988b91176 0x22d432b88b70caa) (w 0xf5c6694e519156 0x12944564f3585f6 0x3f0c368837107ce 0x3cd44538ac7041a))) (q (q (w 0x22ec81c88bf1072 0x22dc32888a50d66 0x21cc45986571ca2 0x1dc426688b115ce) (w 0x1f6c3ca8a590f3a 0x22ac40b88890f26 0x45342568d0a894b 0x33ac51381e70b7a)) (q (w 0x165c24d89ec9113 0x79c10a88ad9072 0xed46124d0b899a 0x1a742b685910dda) (w 0x3d434f8b2716b6 0x21cc4598817158e 0x3d645388bf099a 0x342c07a82111159)))))) (q (q (q (q (q (w 0x22dc20f84250d66 0x1e844c28c6b19da 0x1eb43d787710f26 0x222426681e70f6a) (w 0x16e42568d1c81eb 0x3d60f380f50b7a 0x3d4444cd57143d 0x22aa07ac8b11156)) (q (w 0x1b9444348899112 0x344419380db0b12 0x22e437a818b1a7a 0x229a456c8ab0caa) (w 0x24416f82fb13ea 0x16448b28d751072 0x31ae37a88b50b12 0x337c31c8d330121))) (q (q (w 0x1bd445a857b168e 0x27c4f288b118d6 0x342e31c8c188af7 0x27c4f284df0af6) (w 0x131428c80f103ca 0x22e43c986f518d6 0x229432888bb0caa 0x195c45b86b3115a)) (q (w 0x12b40f385bd0f5a 0x22bc44488ab1162 0x229a2bdc67501ea 0xb6c16f82fb1b2a) (w 0x61441c8a1904ce 0x15ec0c481cd02ee 0x194445d88ad114a 0x1ed43b88657116e)))) (q (q (q (w 0x22c445584ad0b7a 0x3d445781e70cea 0x1a74443457b9112 0x22fc41c83bb1406) (w 0x227461a84ec910f 0x1bd40c58a411b1e 0x229c563888689db 0x221c3598a1e910f)) (q (w 0x26c10984ed114a 0x15ec3fa82170436 0x79c07a88af1112 0x3d628a86751156) (w 0x286472f82fd0785 0x3f5c84081e301a2 0x15ee45586f50136 0xbec80d90e319b1))) (q (q (w 0x195445c8675110e 0x22dc35986511176 0x2cb2443c8ab0cae 0x376c4f28a191d3a) (w 0x279244ec6f51bba 0x77c635809f01aa 0x22744438177171a 0x195432888b91176)) (q (w 0x15ec3fa84ad0dea 0x221e45888ab01ea 0x37746ed89e51719 0x82c10288171072) (w 0x286244ec8b10dea 0x37746ed89e51b42 0x22744438ae7102e 0x22c437a857b0fea))))) (q (q (q (q (w 0x12545e3457b81ea 0x165c81c8a5d0f42 0x13340ab82751072 0x221c51a87fe910f) (w 0x22c445586f51bb6 0x3d42bd88af1112 0x77c04f88868fff 0x1ffc25280f103c6)) (q (w 0x1bd42bd88af1112 0x15ee07a88b11156 0x12946888aef115d 0x77c4f280f11b0a) (w 0x1bd460d81e1146a 0x1ffe2bd88a501ea 0x13b407884a5115d 0x1bd43ff809f03c6))) (q (q (w 0x229407a85150cea 0x306c51a44a58af6 0x22942528ddb10ea 0x2a9437a80f50af6) (w 0x1ae450f40f59156 0x3d607a88ab117a 0x2aba252c2fd0d45 0x9dc00c82b3066a)) (q (w 0x4f41f380bd0276 0x18e452642778392 0xb841728372866b 0x145a1b9c3e507c6) (w 0x171469444cf899e 0x213c79788ec89db 0x7e40f781fb1016 0x1b04510457b9286)))) (q (q (q (w 0x21d60f687e68fff 0x26d2443c265222d 0x5f43cf4889854e 0x364488b489d82f2) (w 0x381415f9064915b 0x381461d48bd85ae 0xa94456895305ba 0xd2c1af49e5910e)) (q (w 0x3dd489a434b86ae 0xc6c6ea83131552 0x221c5e68953110e 0x288622c86369407) (w 0x1da439589a717d9 0xb5c45e82df07ce 0x21b40fb891506c2 0x414c04c880b013e))) (q (q (w 0x1e7c4a988ad110e 0x280c47689e50636 0x22b415391ac915b 0xd5c45e834a915b) (w 0x1ffc4448887115a 0xe0c832434b915a 0x9de13b83e286af 0x48c3cf916b20f1)) (q (w 0xeca443c34b023a 0xb5615282d500ce 0x1074493854714d9 0x38142fd808504ba) (w 0x7cc16a89b520a6 0x23b4888888710da 0x41941be8287051e 0xd241a6834f12a6))))))))) (q (q (q (q (q (q (q (q (w 0x25b41ab882f0696 0xb541c2906485ab 0xb5414c8e6685ab 0x1e7a16ac34b0692) (w 0xd2c16e847f00ce 0x254c57d8d6a869b 0x95c131879f00ce 0xd2c5f783b3069a)) (q (w 0x21b40fb89d8869b 0x375404e880b11da 0x1084042809505be 0xd341a882dd05ae) (w 0x2fbc0788953076a 0x19c210434d8696 0xec41a7c35105ba 0xd361a5834d075a))) (q (q (w 0x26d21abc1fb1285 0x221e37b84218d82 0x1bd41ac82571fa5 0xea41d282d512a6) (w 0xd341538887069a 0x34242e38b56910f 0xa941538c7304ca 0x974086812c9113)) (q (w 0xb4c0168d850f3e 0x4b61a582a521f6 0x10861a682a70841 0xd643f290eb1369) (w 0xa644a982db0842 0xd2c16a88890b86 0xd34443812d054e 0x4b413289b4825b)))) (q (q (q (w 0x1e7a096c34d054e 0x155216ac1210252 0xd2e35b8c950a4e 0xd3667684cd18ad) (w 0x108646c836b1181 0x2352293c15f1099 0x238a443c93702da 0x1acc8004889a14a)) (q (w 0xebc3728588915b 0x1a0e37a86850d06 0x3c8a189c6b70625 0x191c54246858cea) (w 0xbdc6b248bd8492 0x279635c8e02934f 0x280e28d8a071ea9 0x28d62a38a0781f6))) (q (q (w 0x171c76886291985 0x1a3e35c86810d1e 0x3552520cb3b00b9 0x206446b8a4d81f6) (w 0x2b3a46bc8c91196 0x65c3d887690b7a 0x127c28d4a5d8eaa 0x90e1db8242954b)) (q (w 0x2dc557c05f0105 0x87473c4acf816a 0x12f657184bc95cf 0x273e351828b139d) (w 0xf441d882151241 0x9fc4d14aef82ea 0xec25e3c2a705b2 0xf7a5e6c3d102ea))))) (q (q (q (q (w 0x2acc72543df822e 0xa9c17a80951aca 0x35c7e34c1b978e 0xda40f98cf2986b) (w 0x53c2298b209877 0x2a40a744538296 0x1ac76d40a982a2 0x31ae0bc81b49643)) (q (w 0x3792451c3d11145 0x1e4c60142ab8556 0x6a60d481ae98e7 0x2da0d7c41d16d9) (w 0x13c46634cc38446 0x25cc0274d1d820e 0x34a617887e4809f 0x19ea699d18105ae))) (q (q (w 0xbdc4da4d578f96 0x11fc2e1907b21d6 0xd4418e89a3173e 0x1adc54691131e76) (w 0x7d44154b9f8692 0x22226d0c869127e 0x209443181f383e6 0x15143f64889a27e)) (q (w 0x2e7e5cf8cfe9bab 0x23bc5e8cbd111bd 0x2a341528d3291df 0xd445cf83490d6e) (w 0x2b2e2d78aca9bcb 0x2acc701cad71f01 0x399e87689429ca3 0x28ca73cc50509dd)))) (q (q (q (w 0x445a1a8cb9f06a2 0xd441d3829f0696 0xd2435b8a8d1bca 0x343c49e429f973e) (w 0x382478489428693 0x79c0568dc48697 0x28ce153863086a3 0x1a5cfcea31f71)) (q (w 0x1a743ee4de59e9e 0x422274ecb9f06c2 0x3a740f38fd5143a 0x2e7c1bf8de51d36) (w 0x1bac3778591161a 0x2e021bfca2d0eca 0x1bd444c86930aea 0x95c1be8aa88aeb))) (q (q (w 0xfa47dc437d85e6 0x3dfc81243e99bbe 0xfa448783d507d2 0xdfe1bf83d506fa) (w 0x175c1ea837d07d1 0x8dc30f877e87d3 0x377c0088f2505f6 0x1dfe37a800d0026)) (q (w 0x1dfa44cc797126d 0xdfc1f485d70eca 0x191c32089b487d3 0x235432888c48eff) (w 0x1dfe7de877e961b 0x24621bfc37f07d2 0x2e7e4b683e98ca2 0x3f742d54e9d86fe)))))) (q (q (q (q (q (w 0x143c74e90270fd2 0xf543bf86eb0dde 0x1dfe1bf895b05da 0x3c4274ec37d2121) (w 0xdfc3bf8e9d0eca 0x1d961328f1686ff 0x1dfe1bf83811d45 0xbb483687652381)) (q (w 0xdf47bd47658efe 0xdf47dc477f8eca 0x1bd436383811b4e 0xdf63bf876506fe) (w 0x38421bfc2811d55 0x9946ff80091b5a 0x142c54785608703 0x2f9a285cb71115a))) (q (q (w 0x299c6b285f90c52 0x17e666a825b0c16 0x15143b2c0fb0a35 0x2dc607a86f68eff) (w 0xc4e37b86f50625 0x35ba5f3c6a719f9 0xc4a67ec0850942 0xa7c1ae431386fa)) (q (w 0xdfc7928a3c853f 0xc7435e8b370572 0xd6c1af8cad0502 0x3d2a1afc31d0d7a) (w 0x1684672437d8752 0x28f62a185b88753 0xa7e35b829f06b1 0x32b620884d91ae9)))) (q (q (q (w 0x25a26d3c6b31d1d 0x175c15e4e8f8a86 0x3a762d291be857b 0x1e72768d165237d) (w 0xe241f84f09a0e6 0x42043db4f23860a 0x3cd62d790f49e5f 0x15524d0c5ad1341)) (q (w 0x1afc2df45558d66 0x1765b4805c8b7f 0x7ca79dc5ad22a5 0x37942ba41f38266) (w 0x3c8e1118f228aeb 0x2a0a7a7c1712289 0xc241494a838016 0x2e2e14d8b8a8527))) (q (q (w 0x349251bc211146d 0x103c4d94d258b5e 0x92e1258d389367 0x32b2027cee5009d) (w 0x452c59144198832 0x32a65168ca89647 0x468a656c9cf2009 0x103c8d44d3983f2)) (q (w 0xcde37a83369eff 0x9e2500c1ed1401 0xdbc51a42798b9e 0xd3e1d5834e946b) (w 0xe02520cb691481 0x100406343818d82 0x31460c38c50818f 0x412a3dec2f70f79))))) (q (q (q (q (w 0x1ac430c4fc78ba6 0x3f76124913c8c33 0x382a031c21d00c5 0x1adc64c4e0b879e) (w 0x120624584809933 0x1c2800c6bb21c1 0x104c4d940718d8e 0x10662d684189367)) (q (w 0x3dfa6dbc6c11b6d 0x7dc1e24f7f882e 0x390e0078e42878b 0x337a628c09d18a1) (w 0xbbc7ee4cdf8b5e 0x18e0bf80629fbb 0x71a195c6c10655 0xe24006497992f2))) (q (q (w 0x1a6c3418698a00b 0x1a660888e2e8d07 0x2a52717c60f0b8d 0x772812c5af02ee) (w 0x14626d8cdb100d6 0x1a3c34b4adf95be 0xebc58b877702b2 0x150c3ee41598796)) (q (w 0x1dde1e78f248d1f 0x38fa81ac18f20f1 0x1ddc20d86ed0916 0x122e353860f0c1a) (w 0x109a306cae510a9 0x28144e045e18bc2 0x2b9616f8fb2940b 0x447a7d9c165108d)))) (q (q (q (w 0x22c6f65037810a 0x2bec1fb50459f2e 0x28b485d504b85da 0x3b8c00850538796) (w 0x17c869506f9dc2 0x42b488d8824a0e7 0x89c32a8526a0f3 0x57c1134527a342)) (q (w 0x42565698bc6a123 0x295416c82c30fc9 0x8ec12d82a915a6 0x14a434a85bf187a) (w 0x3b8c87885c509ca 0x392a272c6bb0b5a 0x44e46d04695a12a 0x30f649f81e722ce))) (q (q (w 0x37942728ae3222d 0xc472f90969b43 0x3ac4050868717aa 0x1284775896f0bfe) (w 0x273c61e8e23138a 0x18e4355906f05ee 0x16b477185b10d76 0x445c8c1893f0d3a)) (q (w 0x42566d0865712c6 0x3734837860b1671 0x7d41b78cf2a12f 0x33c054830f105e) (w 0x14a43cf80a10d36 0x21445d852f0a46 0x3ac455485fd00d2 0x2ce412d90470516))))))) (q (q (q (q (q (q (w 0x16fc2d887370d76 0x386483740a98ca2 0x2a44a145bf8b8a 0x171484b896d0b7e) (w 0x19442d686bb212a 0x19bc76d86328153 0x18f414e89c705e2 0x2a43538da0a12b)) (q (w 0x7bc50d884c8153 0x37a26d0c1e72322 0x149c0b688d3079a 0xbc432a91a1044e) (w 0x409c4264527a35a 0xbc46d085270b2e 0x470432a91a1235a 0x26f4800841a8a4f))) (q (q (w 0x10b476b80690c8a 0x299c12d866d0852 0x10a635d860b05ee 0x3d9a6d0c5972121) (w 0x3e044a785270852 0x16b432a80a9235a 0x3dca054c5b10e6e 0x2a44878f810852)) (q (w 0x2146b74429a35a 0x19bc67e8afa929f 0x409c32388410dde 0x37948d6842905e2) (w 0x16b448485b10e6e 0x3ac2214c0a91216 0x273c71184a1129e 0x4254484906f05ee)))) (q (q (q (w 0x464c58483a0929f 0x25bc1da83d7052a 0x18e435586ef0c66 0x2c840b6890f15c6) (w 0x41ba584c0851212 0x2c2684a8b09139e 0x41bc17b8eb11c45 0x253c4208b09212a)) (q (w 0x2a421488c51216 0x16b42d88de50e6e 0x2c263918e22929f 0x41bc17b9111134e) (w 0x16b484a894f054e 0x54440f494f8852 0xa5480580cf01ee 0x22ac34d8d87076a))) (q (q (w 0x14a43778a55010a 0x27fc0b6852f0a46 0x1b7c75882910516 0x2ce482388c50bfa) (w 0x3864837869504b6 0x16c439b8de50d76 0x17142d680a91212 0x10a44a7911709ca)) (q (w 0x19bc83e866a8153 0x10a66e0863b1dd6 0x1840df44e59812 0x286a0cac19b032a) (w 0xf4406f4529843e 0x24240b688c481bf 0xa74276452f90ba 0x253e14e86fa8dbf))))) (q (q (q (q (w 0x66a13fc27f1779 0x3c0504bbd80ce 0x15ec4364cfd8016 0x35be08d8f688af7) (w 0xcf45e782c70fc9 0x6ec8df4a5394a6 0x18144784de583ce 0x3b5e30688708c0b)) (q (w 0x25b2210c4211149 0x400645d88ed06d6 0x19144b78443097d 0x25b2805c66d0ce2) (w 0x79c50d507d8ca2 0xcf41638bcea14b 0x21b417487f0979f 0x42ee17a8e5aa163))) (q (q (w 0x1a2285ec10f22a9 0x18a455a50c7931a 0xbdc12b91811552 0x155429186dc9553) (w 0x171c75c8ffe8a47 0x22544014ab58492 0x6540dc4f959f2a 0x34a617b8d28832b)) (q (w 0x163a7ffc21321e5 0x18da2c5c58b1b72 0xe8a317c62f057a 0x133418a857313e2) (w 0x17742f287ba8c6f 0x19fc18787fe8bcb 0x1eee33a85c11566 0x19b26dcd15b11d9)))) (q (q (q (w 0x41c4344ed99db2 0xc4c01050d3916e 0x80c401436386c6 0x3e167c2884711c6) (w 0x435e47684ab11b9 0x38fa86ec5590a69 0x1a6a870c6411522 0x16246c280d1047a)) (q (w 0x13845d684690a6a 0xe2873c0a91342 0x2ac201cc111013e 0xbd46f64ab185ee) (w 0xf4401350e985de 0x3eac44440278796 0x29da013c1e7004e 0x43a48df83d11e2a))) (q (q (w 0x9248748027210e 0x43ae1e58f22a10f 0x37b2878d0ad10c5 0xbe487583f7078e) (w 0xf1e0f38027237e 0x32ba875c0e718d5 0x1dec87ac0990076 0x2f148748ded1ed6)) (q (w 0x9c84383c720b2 0x27c4581402783ce 0x416632b881e878f 0x23ac45c8ad512d1) (w 0x1aec35786ea95ab 0x440e32a884ca10f 0x30d61d88c350759 0x20ea888c06b22fd)))))) (q (q (q (q (q (w 0x3ddc464815f1f1e 0x283e5078c969eef 0x2b3a557caaf0169 0x2d32022c305008a) (w 0x1bcc40d4acf8d4e 0x445688188409f1f 0x446e42083bb11b9 0x19c288fc08505b1)) (q (w 0x182c59c82f70afa 0x1df22bec2491f02 0x2f8c581477d8a8e 0x1c1c396875d1eaa) (w 0xf5c5974be38e5e 0x15f48d651218626 0x208c1b488e08afb 0x41bc32a8f66a24f))) (q (q (w 0x33c0db51299ee6 0x22ba194c32901ae 0xbdc80d5015a02a 0x24e46a78822a26b) (w 0x213a48dc91b11c2 0x264a0f6c86d03da 0x1cbc506851b092a 0x18c26a7c72b0f5a)) (q (w 0x19a6336866f0cd2 0x13346758a5b1a09 0x2c0548e2894b7 0x3fbe7b48fee9c53) (w 0x1e4c0cb8cc50a31 0x238c50088caa27b 0x1842500c84710c6 0x15fa308cacf1f52)))) (q (q (q (w 0x154c29a4fa98b8a 0x19f28a2c0a909b6 0x134c214467d8b4e 0x197e358865e8853) (w 0x203c41282071035 0x453e0ff8846a297 0x23028a8c3a91675 0x16f264ec085193a)) (q (w 0x33260f9854d1992 0x27241a18f551939 0x327607b87330eae 0x1b442ff8cc921ad) (w 0x32743da87e30b7a 0x2b1c45388f10a9a 0x13f20f9c81b03e6 0x46443e4c9d887a))) (q (q (w 0x42c6894cc9821e 0x2e247eb8faf1bb6 0x29e435c8e009a27 0x305a700c02f0062) (w 0x435e2d684e10d76 0x37ca8a9c9bd1a21 0xb4c12d8a550c82 0x23a435c85c51bfe)) (q (w 0x259e700851512ce 0x21f40698fa91b01 0x239c2e28ad31b1a 0x259c46f86bb1c02) (w 0x18d4478496794f2 0x1aec05486f68c6b 0x18465e786109c03 0x45560ef817110f9))))) (q (q (q (q (w 0x403635386b12019 0x53222ac29108a9 0x185c8c3515b81ce 0x3a2420d5161899a) (w 0x12142c34d3f9a7e 0x112c27084bf1afe 0x161e77682da8897 0x5dc2d78fa31719)) (q (w 0x255433c891e971b 0x19e62e885cd125e 0x1bca48fc5430a2d 0x337449f49558ee2) (w 0x21b2744c92312c6 0x2c765435786ae 0xf8c16f90129d97 0x2aa44ab4eed87ce))) (q (q (w 0x36406a835e9f47 0xc7435e8b571fea 0x45ce31e8632a027 0x36b66d682671fa1) (w 0x3f462fb828f0c3d 0x27c1318cb103c9 0x45d608b8eca9963 0x45fe0b981710f65)) (q (w 0x528c3c1151795 0x47c0928d9d0416 0x3c9c7928dbaa317 0x2ece8b68bb2a333) (w 0x2cca8b6c0f712f9 0x4a599c21500fe 0x432c49f51a387a6 0xd46588c7ea197)))) (q (q (q (w 0x1b041328c651bfe 0x8f404f8ac29963 0x46a613f907aa34b 0x27c0888bf703b5) (w 0x3ea45668198a35f 0x389a8d8c5c50d72 0x8545fb4e278b62 0x16c409281e303ca)) (q (w 0x2fde35d8e28824b 0xfda714c2151c4d 0x1ae476e4f3f9e7e 0x328c1b78a14a367) (w 0xed47454a1581ee 0x46d629e805c9947 0x46ee21185430a35 0x27628dec5f10ded))) (q (q (w 0xb44d151c385be 0xdbc1a151c58066 0x46f68de8dcca38f 0x2b8a3b2c5470ec9) (w 0xbdc3c251c986a6 0x32a433751cb85e2 0x39ca8e7cc39239b 0xd6a8e8c249050a)) (q (w 0x2ca21adc3870d6e 0x18f433451d385e2 0xa744b5896123ab 0x245c54386510cae) (w 0x406c3c251d3a3a6 0x19444b58a8723a6 0x1e1648b865712c2 0x1ef44d3860b1e39)))))))) (q (q (q (q (q (q (q (w 0x2ca48e58784922f 0x258624a8b988f0b 0x25ae55586070e91 0x364248bc2f7122d) (w 0x328c1f14a878226 0x328e1e88f149653 0x472e131826500e1 0x11328e9c6290f79)) (q (w 0x47661f191d7876a 0x338a8edc4951735 0x99c62f4ce38516 0x477615f8f5698bf) (w 0x477e20786451645 0xc4c4d382f11be5 0xeb28f0c26505ae 0x99416b8f4123ba))) (q (q (w 0xa9c8f08a30a3bb 0x24a46f951e18626 0x381413282d70626 0x21f4539806b1e82) (w 0x5b478451e38626 0x41da477c8e111de 0x47446e80a105fa 0x29cc16b91e3001e)) (q (w 0x3c263ff831304ca 0x238c44489971479 0x18b4478858d0b22 0x3d043608dff1eb6) (w 0x97446f829d01e2 0x43406880d504ca 0xaa487d885910fa 0x265e18987ff1e12)))) (q (q (q (w 0x23ba726c3131c99 0x1b044cb8e4d14be 0x97407891e11182 0x43ec42c80d504ca) (w 0xaa443e810d1036 0x21418987ff1e12 0xb6c1438eaa91df 0x239c784829d11de)) (q (w 0x23be7a0831304ca 0x127c3fc81f10391 0x1e4c476851b05fa 0x1f8c3ed86510e66) (w 0x237447885470da2 0x206c46f85ff1eb6 0x38442fd8c2910b2 0x48c01681171c66))) (q (q (w 0x23bc0048e5f006a 0x1ffc7a080f106c2 0x478413286c10626 0x239c6948a30806b) (w 0x302a08bc313006a 0x18a432888ed1f46 0xa743f287c511ba 0xd408b89ff05ae)) (q (w 0xd6189826511ce 0x27fa08bc313232a 0x7820f8cf411a52 0x59441e47c5a0e6) (w 0x196c08b8db891df 0x297e328882e932f 0x140c34b4db9903e 0xbf46dc4e4d8a1e))))) (q (q (q (q (w 0x78c06888151cbe 0x3c260798fd70136 0x198e3318d4117bd 0x2d43318f1d1791) (w 0xbf46a88bd71386 0x20bc04d804d1f5e 0x195c328882d1056 0x16bc2d8881f0caa)) (q (w 0x3a62331cf090dea 0x8e2784c53d1ff2 0x28a27d1c17302e2 0x452a839c5930b2a) (w 0x209485383dd0cc6 0x2052331c1e70412 0x429e7f28b1b1c4e 0x27428a5c0d522c9))) (q (q (w 0x36343c249d18b4a 0x47865b4882e9b1b 0xf5c1fb83052155 0x416441550ab83ce) (w 0x429c8558810a3c7 0x198c40d882503ce 0x17c4e850ab8b5a 0x295c87b8177102a)) (q (w 0x206c855918d171a 0x205202fc1e70cc6 0x3e2c8408b1b14ae 0x79c2d6805f215a) (w 0x1954416405f904a 0x1bdc35f8ac493a3 0x78403681e30626 0x2b1658d88150126)))) (q (q (q (w 0x47c855c09b03c5 0x79c8568ac521ef 0x2b1641286631036 0x47968628b771ec5) (w 0x33a482389dd0f79 0x382e2e18e0b072a 0x73404f89bd147d 0x402c2fc8f80839b)) (q (w 0x5643558395051e 0x3dd438983131c02 0x379c1d583f3145a 0x3c548d683cb1e2a) (w 0x264445841598796 0x391445d869d095e 0x79c1f983610626 0x1482257c3cb07ee))) (q (q (w 0x12bc2fc8a6d0846 0x33cc74b88bf0fea 0xc3c3018a2d0e26 0xfdc0f38e010042) (w 0xc4c1e583f306c2 0x146c6958f4c895f 0x151c1a087550f36 0x180c257887110aa)) (q (w 0xa3c72d80310a3e 0x28fc05d830f137a 0xd8404282d302b2 0xa9478a83f703ce) (w 0x3dd438980211bce 0x13041e583f3145a 0xdfa0acce010626 0x5621bfc3cb145a)))))) (q (q (q (q (q (w 0xa941bf82db039a 0xfdc1f98f751bce 0x22c45541598796 0x22c48c41cd8fea) (w 0x27ec0ac437f901a 0x5661e583f31eea 0x56417982ed20a5 0x12be179905282b3)) (q (w 0x323c15389fb1c15 0x12bc1f983130fb2 0x38e2290c3cb02b2 0x16cc1128cfd0302) (w 0x19c416d81d30156 0x1bdc6ef828f0502 0xa9c67485210d8a 0xfdc3ec8c8f13f6))) (q (q (w 0x28b418984af07e6 0x381a055c1590796 0xc4c0ac80ab0532 0x20bc07d88ba8157) (w 0x108c2568b6c82b3 0x12be89e87ac8303 0x14865a290fd0b71 0x151e41280fb1289)) (q (w 0x151c2dc85211355 0x2262290c79b0f62 0x180e4a181591356 0x1f92355cc4d0f09) (w 0x1a6c3c245d98bb2 0x1f665f181c48d37 0x1e1244cc6751be1 0x3acc3c2494597ce)))) (q (q (q (w 0xef4188839e93f7 0xef64eb87848623 0x14ca4ebca17198d 0x1e1229bc5370dea) (w 0x57442846818d02 0xec41e78f10942f 0x1ddc76d89ce947f 0x3d2c78a8be7866a)) (q (w 0xa9c1f4896d05fa 0x28fe1538a3e87d3 0x36cc51f89a720f9 0x34a251fc2a71232) (w 0x28fc1d38f1512b6 0x25e21d3c91920fa 0xb7c6e988f103ee 0x21c40508cfd180a))) (q (q (w 0x19c0ab895b010a 0xe9c1d683b5147e 0x451a1d3c80d054e 0xfa4725495b813e) (w 0xe9c04c87b3031a 0xe9e51f895b00ce 0x7a21f4c5ad0155 0x335c3c2495b874e)) (q (w 0x2fde5fb878492f3 0x18d2626c28f02a9 0x171405488df0a86 0x1e4c5528cc68c6b) (w 0x41c3da87ad0e66 0x12b465687f8954b 0x19442de88ed0942 0x32b647388dd154a))))) (q (q (q (q (w 0x229c656863514f1 0x18d605488e311be 0x465431a803514f1 0x2f7a31ac859237e) (w 0x13ac6d684150cca 0x3fd46c389e518c6 0x1bd40058e5904ce 0x320a275c5c50152)) (q (w 0x282c3088a530c1e 0x2a437a86a70aea 0x41346678cc68ccb 0x37a24f2c107010a) (w 0x3c943bb86eb0586 0x294e331881a9417 0x3c2a40ac20b1029 0x43148f281f51d5e))) (q (q (w 0x79c856918d214a 0x318e17c8c8697bf 0xbbc17a8db521d1 0xbd41778d6a995b) (w 0xb0415f8c14999f 0xbdc2ec8e8a982b 0xed421c8f15075a 0xa9c7284439854e)) (q (w 0x195c88b865512ba 0x11b41be91529a57 0x3c547278dc115a6 0xa9c16b8adb005e) (w 0x6cc0a8882a95a7 0xa0c61d8131009e 0x377c45b8e431892 0x2cdc8a9830f0d22)))) (q (q (q (w 0x7041be8d1119ae 0x21478a894b222e 0x3d5c16b8adb005e 0x195c4ae82a715a6) (w 0x2cdc58441b38caa 0x195c4ae82a7222e 0x2ea45f346918caa 0x3c5488b81b30d22)) (q (w 0x195432b895d15a6 0x1af45f789988367 0x46fc776823d137a 0xf3416289c70df6) (w 0x2b4c0d98249058e 0x3c5456d82d7005e 0xa9c1ee876f222e 0x34ac32a865712ba))) (q (q (w 0x7dc403402f8382 0xbc16f82fd07ca 0x195c4ae91170872 0x445a017c76f0caa) (w 0x42547cd41b3a3ae 0x95c32a895d222e 0x12645b641f78cae 0xb166a781c9093e)) (q (w 0xd6a21cc0f90a8a 0x18f46be8ab3063e 0x20ac0868f9b1b9a 0x2a0c53f906d0872) (w 0x19544ae911703ee 0x8dc12b831311d2 0x3c5a0fbc65704c6 0xbdc7cd469185e2))))))) (q (q (q (q (q (w 0x445c32a895d0d22 0x1dc41b948e98cae 0x172c74482350f6a 0x45ec40381b3095a) (w 0xb5c16d82a70132 0x1c42a1801711d2 0x224c4a58cff12c6 0x41b453f894911fa)) (q (w 0x6ce32a865712ba 0x3e6c11ac3831561 0x445c0fb86910366 0x10e4415865512ba) (w 0x6ce32b8a7f20da 0x6cc4e3912f1f35 0x195c32a895d222e 0x12b43a988948367))) (q (q (w 0x1d4e52a878483ef 0x1e12449ca510745 0x1af43c244e189c2 0x1aee35d87848d7b) (w 0x1e12358c6b10f09 0x1a5c3c246938d26 0x17162e287848d2f 0x1e12357c6750d5d)) (q (w 0x19d42e148e9937a 0x1a3634687848b87 0xc9a343c6870f09 0x19d427743278cea) (w 0x1a9e353878489df 0x13a226dc4db0f09 0x139c3c244e98cea 0x1ae635c878489cf)))) (q (q (q (w 0x1e12362c6750d89 0x19d4192431d863a 0x1aa63548784864b 0x1e12190c3210f09) (w 0x2c743c2431f863e 0x252e33a8ab29293 0x1e124cccb570f09 0x2cd43c2473d8e7a)) (q (w 0x294633a8c18937b 0x1e1252acc3f0f09 0x2f743c2498b9316 0x2ace33a8c6c9563) (w 0x1e12569c67518fd 0x2e043c249a5934a 0x2c7633a8c709613 0x1e1259ac67519c9))) (q (q (w 0x19d463e4b579a62 0x2f7633a8d8e9703 0x14925f3cd610f09 0x19d464545258cea) (w 0x29a6534878497df 0x33a260cce3f0f09 0x56c3c24c3f8cea 0x3126777878482b7)) (q (w 0x1e12636cd870f09 0x327c3c24c719eba 0x31fe6c0878498fb 0x1e1219ec33d0f09) (w 0x3fd43c24a3b9476 0x153e2a787849917 0x1e1264fcd150f09 0x1cdc3c24cd79fd2))))) (q (q (q (w 0x1d363a687848e6f 0x1e12647c675191d 0x3d143c24ce5a0d6 0x3456844878499d3) (w 0x4182695c67521c5 0x19d44814d318cea 0x358686c87849207 0x2c1230cc6190f09)) (q (w 0x19d45ff4b058cea 0x2b7656e878497ff 0x24c21d4c6750751 0x19d48a449318cea) (w 0x140633a85009b03 0x1e126c3cf7d0f09 0x1c3c2457f8afe 0x26864d08784800f))) (w 0x2b3c5670f09 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,121510666362994),(6,125355869667463),(8,125355869667467),(9,125355869667475),(10,657604719695413264),(16,14362787926),(17,1282437145588709876344517400990511179273355296),(19,842260001467932702),(23,15791448857819310727199),(26,129208119910464),(27,14564114486),(28,7305658338148569120903),(34,4300385880692834866341770484220049),(37,435805674616520401644369838214),(38,132506654941329),(39,132505983983792),(42,132503634911401),(45,11843327642267988451354),(46,136905372663886),(47,986406526094942232),(49,72846193333453659657347211),(52,11812520075),(56,8486502173637977514081),(72,132506923376816),(81,132506923532405),(84,16309280983),(85,14362878139),(93,1026924081684218010),(94,708186330525489717430808944659),(98,282270278373146871828672757766),(99,2028471242300489109506482273075206),(100,916177787583101432530488442964),(101,65289816507427531120648328),(111,133603213418630),(112,127005405356167),(119,134700644655253),(121,999887088878067851),(122,135801901146166),(139,15503646784),(146,65894390138245978464043143),(150,131953946189936),(154,1085469776657129530),(155,58654213782778251633642296189116481565),(172,8855256894083166822423),(173,1098993770350174322),(183,1825580289944514897476308764278790),(192,255044967790932804960025493521),(201,132506588037293),(202,4462669911486872350414054800654482),(203,3383607),(212,66800826086393288456257672),(215,60147638590542702428028950),(217,69521130658506892114133023),(229,26297162157915291007500302),(230,819734300642762767),(244,16644915320),(245,86871888756769),(246,8855148809891133005857),(248,1085494519091626167),(249,5030619471559233034823523358998559),(251,29319845682366284872990737),(260,83572547919905),(272,106115489833105),(275,29319845736435318991872026),(278,80273610948643),(280,16174768301),(281,11806461178465904492561),(282,1085490118025093273),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(289,1000285777286429109445917474850),(290,92918531571846),(291,95117554827398),(293,9187564038826791084185),(295,194620672491619),(297,1751929944545746950),(298,1324114368224616454),(302,7932924208294927843466),(308,8523413698177427456135),(309,1035927981128999046),(311,1324114368828596230),(314,6715331001493094449206),(315,239478555724302879372056982676053456799775627191435274),(316,277330306866150144393750085666),(317,931039717331005828323848421448),(319,1107986125526737046),(329,8892371075658583056529),(331,13282160193960348811304),(335,1121499123901980838),(341,1058449279075737739),(342,1053944578930204810),(346,117570471175457090184601610),(350,15906201768),(354,240186967199484584104573526038),(362,8855405529915917942896),(392,11585073224685896048666),(393,1581239),(396,11289920815357093109778),(398,102816619585650),(399,100617327632498),(400,102816350888050),(401,102266796662930),(402,102266796662899),(403,100067571810419),(404,73148129491845444992737420),(405,571983612040409045366091284506),(409,113652751966364216383438932),(410,132506923385019),(411,8412719700945317216406),(414,136903963148402),(419,616563963369134864528970277043),(420,125906967576609),(421,16107307089),(422,34760011924706101771714630),(423,842273747645980823),(424,58034933307062961994530849),(425,8892357585753777610928),(427,1080950779504238625),(429,1121496924475826326),(431,1094477526070411414),(433,14362820694),(434,123617129618052973334986786),(435,15975398314778928013338),(440,11806208973589042167833),(441,7870367244415686452791706793541649),(445,2434136759790973803798492227059736),(446,986392234793762971),(447,1116971880478400527),(448,8523413693229826498733),(467,1117021912754675832),(468,1117025213437550707),(478,136903291977842),(480,616563961856321681208038318158),(481,131953609793590),(482,34155069282441684479819793),(483,12802558334100885135386),(495,824242854582894678),(500,122610244919483),(509,869295894964732061),(517,277328793864097631546246447120),(518,14794739153262386675778),(524,120410953392282),(528,9150449853955188408377),(531,12027736546106405347334),(532,1085496718115225805),(540,29319661214943689786515481),(544,968361341596418201),(547,9076847545038497456278),(549,8966117539351071694992),(550,1085496718114914480),(551,1085473624679514269),(553,564567458592767445992035500180),(554,128102769434758),(555,67102467254494336658899094),(558,132506922918027),(561,12175328513094859710474),(565,128657693294795),(569,968376734893449369),(573,2398346975798534291481),(575,100616723685511),(576,4807480787639140784653320109416470),(581,616567590404884160844261916859),(594,132506923434129),(595,1022421031812661405),(599,874021033058849703535061688342),(602,112443752355270242096021554),(603,13023919262985399754778),(604,72845344589573134576918664),(606,9003069574842999734472),(608,963870386419859479),(609,14295900304),(615,465522895143708307142464802077541291606022),(617,1085496717980950733),(618,869291496448450713),(619,12470512453668838203410),(621,118211795902578),(624,120410953375858),(626,1085496718115225818),(627,120410684416114),(628,981902380739747955),(629,601709892007997357694955995271),(630,8966176092743498285194),(631,981901281160478835),(632,1292580927314640918),(633,1010270902122921207444747485234),(636,11806758473767282212896),(637,57124143269711187126960142),(638,16617236399593237087901235419493253126),(640,4990042282019808936601927029932147),(645,75264524642103368145567896),(655,529893348768457662137108791310),(656,4783839278297260101018606896936193136886472736),(657,616568497062355380919139238057),(658,121510196109427),(659,1053962171182604319),(660,106114483200153),(661,105563585888289),(663,981886983951990811),(667,972895731106496662),(671,123314123386405015691821122),(675,6937183313322238469103774650261559),(679,1121525515335155826),(682,136904701427881),(689,136354006220952),(690,7626485626920758319577906935300162),(691,8377244306556149560707848109252637),(698,1099011914909606109),(699,1058468522676854957),(701,1080966725510234145),(702,1108014166496166057),(703,1108009763550158962),(707,74962293209725405503029390),(709,73148203427459771806204050),(717,8412566580757278294173),(719,66196547657538609962229900),(735,1094503917571227816),(737,15705333875),(738,129208120270962),(739,15705358563),(740,16577749207),(741,3579064710499651502097),(748,134702188298408),(752,98531328466168114862940166),(753,14362001441),(754,4464575984432851640345),(761,1080949679992610849),(764,8892371083906531066025),(768,15705293015),(769,39881261889498400266438196853694193696),(770,1116998271308333089),(774,7084369466306188484638),(776,1121531563454726360),(779,859166961513258265664530341919),(780,75263971163203469512474738),(781,102815814008966),(782,1117020816129196200),(783,74962477695182193261084838),(786,132503030825038),(789,29319808793399880902377501),(791,129207784521896),(794,8966122028103466451008),(795,284753715308100463677694885914),(801,1058458625931321514),(804,13758734493),(805,1080994218401956012),(812,1819515829223211086),(815,9187577560622266007734),(816,36574175444400737622622240),(817,83567246057496),(818,1121529913382027487),(819,1085462078800461854),(820,8892393622248183169194),(828,1666464917665529957),(830,133604958503069),(832,135806129561714),(833,73450582456313818746601626),(834,1117025211356913779),(835,134705409843314),(836,65289927079803932852248712),(837,96723215973969593341706272),(838,135804921471090),(839,36574286124867380379582496),(840,132506923147430),(841,1108019663920054386),(842,1058470171877269673),(843,1108019662846050418),(844,999886538786676871),(845,1108009767241400434),(847,13872496542212319518776),(849,132506923434160),(850,9076798001594171072659),(851,16712114290),(852,136905641074802),(853,15503966322),(855,136355885252723),(856,16712130674),(860,16577781874),(861,16577650802),(862,16577388658),(866,9150697576126098096243),(875,1121518915044114601),(879,8966176092743498309770),(889,11806974655895244832800),(892,14351864145614343323654),(893,1035927981665894568),(894,14499438098204019736582),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,819741997962543137),(899,3449143),(900,3481959),(901,3514655),(902,3547451),(903,1860111448459337810),(904,9187564022331163779168),(905,9187505475537685840044),(908,3318037),(910,3514649),(911,3547417),(912,188022327369750),(913,1049465169229775018),(914,3416349),(915,3514653),(916,819690869933482013),(917,3383583),(920,1116998272918749241),(921,3547423),(922,14499591230488700059682),(923,10604134430),(924,14499591248083033849922),(925,3187043),(926,14899667058),(927,3186983),(932,9076843046387410714833),(933,3186995),(934,131951999467550),(935,2892087),(937,1062978720179241074),(939,3547447),(940,1396214294466838550),(941,3383611),(942,3416379),(945,13872496542762679066649),(946,12618117929805699014681),(947,80273610948675),(952,3547457),(953,3187015),(954,71636972158769917806723212),(955,124807254859944),(956,14942313105852063088706),(957,711649014735487006),(958,1020135437826175645975857856537),(959,12618009843414642122777),(961,112443752355270242096283730),(962,1982578),(963,3187019),(964,134156190752941),(965,74357904082392437474246790),(966,3187027),(969,3383639),(971,284755528881373903497283764246),(973,3514711),(975,1080944184179867760),(976,3383643),(977,1292583126337929242),(979,3514715),(981,702641815480746012),(984,3514721),(985,1116972981198831736),(987,1053922586415644778),(989,13651613032275862511698),(990,1085494518957654185),(993,3579060201952221806617),(994,4503160445828341693450072576114827),(995,131951864963100),(996,3416435),(997,3449203),(1003,16711925975),(1004,3914940843157395123115444261830678),(1006,36574286124867380446691360),(1007,3383667),(1010,125356339462312),(1011,11806208973589243494429),(1012,132505983885488),(1013,3039553),(1017,129758144315565),(1023,127005875388566),(1034,45944568216195854193926161),(1051,4464634531228745654297),(1065,15532703502249109282872),(1079,1058472916629209118),(1082,11806208973589243486237),(1084,837749804301860922),(1086,864771402066083904),(1088,29319808829440772280672285),(1090,80273610948686),(1091,8855419042361449373723),(1092,105563720712225),(1094,981864992377716826),(1096,80273610948704),(1097,1400651923061030938),(1098,10551893412126692392977),(1100,136355281076339),(1102,8855279414832968810608),(1103,75264487762133718606119112),(1105,102816283877533),(1110,1121528813870317752),(1118,1117025214175510701),(1123,963872582959571002),(1131,4908882922161491482530907096014880),(1140,842271545871089778),(1143,7084252335878412132379),(1153,12618536779965616816195),(1163,1085496718316454057),(1165,931005870987166365753912754266),(1167,12618117935304398225478),(1168,1026926830530420896),(1172,129206173704365),(1176,74357129242571347149774963),(1186,9187559541273403990130),(1188,986406529451376754),(1189,15436898419),(1191,8671005642625155178664),(1194,15975938816553603498016),(1195,1062978719977930920),(1197,136351992373368),(1200,240186966904300631986192728086),(1203,8966176086144683466816),(1205,75264709154589450182508717),(1207,1085492868750647441),(1208,1884273),(1209,125359158403281),(1210,2629919),(1211,69823878802445780156358803),(1212,842266599142613106),(1213,1117024659184681049),(1214,10551947470165694996502),(1215,1950155949793017888),(1216,1292568830941724704),(1217,1072112597870639041122626953241),(1218,3449209),(1219,842257802512646278),(1220,1085496714625106064),(1221,1058473471284658290),(1222,1026940026482163865),(1223,26599578134303431016497166),(1224,36574286124865180886564896),(1225,12986944725439260139551),(1226,2892063),(1227,105565398114368),(1228,1017928977057505394),(1229,1085497268072161425),(1230,594245071879327059109264850984),(1231,1121528813870227632),(1232,990912328974811250),(1233,129205166981262),(1234,8892389110400876626034),(1235,132506654687401),(1236,74357867170880542945362065),(1237,8855419025868775497821),(1238,86441553801713007995387935),(1239,8855301932278463569979),(1240,12987016787981636935697),(1241,9076798001593365766279),(1242,16108044518),(1243,10551947470165694996494),(1244,86441775180659589822799886),(1245,86871082803233),(1246,842273746773524594),(1247,968374535870169227),(1248,11437526296992653131814),(1249,109962371203209),(1250,129758144102539),(1251,132506923147403),(1252,10551974489564368805902),(1253,16375980203),(1254,2629947),(1255,132506923434153),(1256,128653061644312),(1257,1085494517279621265),(1258,9187586566722344992951),(1259,215418191410521430734661664782),(1260,19647258394216945615552526),(1261,9187586568372283441353),(1262,15503966423),(1263,968361891486441614),(1264,963850593868234838),(1265,72845455256526777952116878),(1266,38386042755045811436402874698680238111),(1267,2892097),(1268,1445708812874547232),(1269,106114483224721),(1270,29319845736440270149992480),(1271,8117436675131752743052),(1272,2842939),(1273,2580767),(1274,29319845686888028321480733),(1275,1116992773347090489),(1276,120959232483488),(1277,1121520566123511922),(1278,127005875372202),(1279,127005942538416),(1280,475425195966071847431755145230),(1281,284752808613717738307371589654),(1282,11843354666614263267366),(1283,284752808613717738307371589657),(1284,105563317993505),(1285,134155653832872),(1286,3449175),(1287,10588976081698453446681),(1288,26599578080260235488083990),(1289,3088727),(1290,36572035410387666330664985),(1291,9150287688076464742427),(1292,819735405792378934),(1293,106114483224733),(1294,12953428128),(1295,126456051654710),(1296,129207784259659),(1297,125359158419656),(1298,1117010367546597430),(1299,2892119),(1300,14315123807345938333762),(1301,16107421726),(1302,1876156),(1303,12885827648),(1304,16107700288),(1305,129758144512187),(1306,36574249186331140179812377),(1307,999886538988003475),(1308,8191196629828960985235),(1309,136903694680178),(1310,12987052816778924843040),(1311,1117021912754765944),(1312,9187564045425471750222),(1313,8080642278820653785222),(1314,129205167063206),(1315,1121528813870252237),(1316,999886538786652299),(1317,999901932284985483),(1318,284755528844462396551161184281),(1319,132504104698040),(1320,1117022464725647475),(1321,105563317084184),(1322,124259244089458),(1323,986406526632845459),(1324,3416411),(1325,284754017687192385712879280150),(1326,94001066421122474233430048),(1327,131951596527640),(1328,12765664863547799822362),(1329,136905507012824),(1330,1085494518957400233),(1331,1108018014988058793),(1332,986407080079450226),(1333,132504104575136),(1334,26599578080260235488075790),(1335,131957100101662),(1336,16106913871),(1337,127005875323022),(1338,15436333086),(1339,15704768542),(1340,15436611648),(1341,19647110820264355939139598),(1342,136904835317790),(1343,15436791894),(1344,10551803340134145040398),(1345,1035948325248360595),(1346,9150670557827942449320),(1347,1040432681274564761),(1348,12987016787981636984849),(1349,8486340030308973068315),(1350,136905708314808),(1351,132505715417264),(1352,129206173802669),(1353,1116994424628682904),(1354,8191070527389791625366),(1355,9076888057641786810537),(1356,67103463635411935287623830),(1357,1116998273120780461),(1358,8634076146023963771018),(1359,2332704912893443004169322554933270),(1360,3039543),(1361,65289669010057027776749704),(1362,106690950599804599530684447),(1363,132505111339181),(1364,8892389114249972474025),(1365,1121528813870252205),(1366,58337054090517623562469515),(1367,4219246330294658346999938901188744),(1368,129757070663794),(1369,69823657419017042332819571),(1370,1053967119858139305),(1371,55616491363022193669849224),(1372,455612715245090992391564951686),(1373,135797739929686),(1374,9150639008432972570679),(1375,828762947891413043),(1376,986375739971518560),(1377,1053944578527314058),(1378,67103315791208728787951640),(1379,1116998272919207993),(1380,19647258443765338347929626),(1381,990912328639144095),(1382,129207784136843),(1383,1121531563454693545),(1384,1085497266260017296),(1385,8523233532200489115763),(1386,792356587177400500631468638240),(1387,132506923581610),(1388,9529810983),(1389,129205167063182),(1390,1017933924591100018),(1391,4462429720892452689616495507144726),(1392,34758831188952601950732314),(1393,134156593750236),(1394,11140472847),(1395,65289410557456870878118033),(1396,13651108582383788974135),(1397,16712130787),(1398,16577749175),(1399,1026926830463213725),(1400,1445686270402904086),(1401,564567761230167837053526679699),(1402,14765490293),(1403,8191345281055680061587),(1404,132506721820814),(1405,12684992654),(1406,11409891470),(1407,1121523315976634537),(1408,1053944578527420558),(1409,11585073225236054728730),(1410,9076635854963142369395),(1411,9187564045425672847533),(1412,74357940935341041421811826),(1413,986391134678106271),(1414,16107651130),(1415,1116998272918601785),(1416,1693488158186602552),(1417,9113412235774139252814),(1418,1693481561116835896),(1419,134155184119995),(1420,1396207697464320022),(1421,8191322730618527293575),(1422,8892389109301163663475),(1423,9076798001593969860743),(1424,119860794843279),(1425,9150670557827942711496),(1426,1116998273120706712),(1427,13872496542762007986201),(1428,96723068665775011412770848),(1429,9187586552975899041952),(1430,129203757637771),(1431,9150454358654328242328),(1432,8191075032088930558091),(1433,66498484113164672034906260),(1434,1117025213504659571),(1435,1094477526070542490),(1436,1108013067185963177),(1437,1085496718115152076),(1438,1950091627960090650),(1439,1085494517749383337),(1440,119311374540934),(1441,29319845722916825407553568),(1442,12987016787981636993041),(1443,1058467972921270426),(1444,67103500276667713489895563),(1445,1040456869725134994),(1446,1121531563521802409),(1447,37887480728195765903539943364824760456),(1448,3579078226246335963158),(1449,999919527894032538),(1450,10551929440923711389721),(1451,1108009767711449202),(1452,9150404801458388541468),(1453,2028466290842674116885172300431366),(1454,1108012515953549478),(1455,1292566082363932698),(1456,8634076146574324023500),(1457,16926990841650492131688462),(1458,8228067599425534058550),(1459,8670992143371883397274),(1460,16712081601),(1461,1121528813870252208),(1462,29319698144468883111936022),(1463,869298094524833945),(1464,122058005798966),(1465,132505111232617),(1466,74658069263226723621781643),(1467,106114483200145),(1468,1292586425275514912),(1469,29319698112917294823981070),(1470,74962403921718345767469234),(1471,10551803340134145040406),(1472,74355800919345115539062899),(1473,68916704768357243251392650),(1474,29319845736440270149648410),(1475,129207784661197),(1476,999886538719543441),(1477,132502762283147),(1478,986376289995956359),(1479,5866758253904959512718),(1480,1544765462205054998),(1481,102815746965565),(1482,16926990841650492131721238),(1483,106115221414045),(1484,29319698112917294823981078),(1485,26599578080272879938953242),(1486,8966176086144348250251),(1487,16644964472),(1488,12987052816778052313120),(1489,869295894494912657),(1490,8523400165387373060246),(1491,106115221397657),(1492,11812429963),(1493,16712098014),(1494,9076798002144061571207),(1495,8892393599154747941024),(1496,1544764912113598486),(1497,74357424408491479600349393),(1498,8670960620924479029388),(1499,1562802403186180128),(1500,10551929453568162258970),(1501,289712427268365160154757873716),(1502,8043618172539877081231),(1503,4503237210804313755287719671758870),(1504,8539466439748039542110470267093014),(1505,262474119589653374185372729350),(1506,103366643654795),(1507,129205167005838),(1508,9076843046387410714824),(1509,8191223650876633850006),(1510,102815747006621),(1511,136905506914477),(1512,846816881224440323224990384150),(1513,12765561280205473407007),(1514,36574286156395326617550880),(1515,1085496716571312273),(1516,8670969634171383144587),(1517,11437373169657520209951),(1518,842273196212314227),(1519,9187347830307059146785),(1520,1697892797673570336),(1521,710635919714376543991970873366),(1522,132506990280809),(1523,4990032377591656442090800385245238),(1524,102815948218507),(1525,999887088878010507),(1526,10551893412126692425745),(1527,1117021912754921587),(1528,596758433233301074223644999712),(1529,26296202859679909463449626),(1530,15704997946),(1531,1035946121862733938),(1532,8681480432176133911903036615426074),(1533,8523395679382683443335),(1534,12986944724889504055321),(1535,8191340774705729871987),(1536,284744042757759830836367278102),(1537,12618009843415447429145),(1538,96768433021074),(1539,16617195862012337906097615151594356742),(1540,1085496717980942540),(1541,15503966391),(1542,8855121781696299016225),(1543,710650428004830577800832614425),(1544,9187541523578440220872),(1545,284755528844466904000756973590),(1546,66498742295524109997809816),(1547,9076798001593969664135),(1548,136905036890226),(1549,8929282597447173218449),(1550,128658296782878),(1551,12986944727638820380743),(1552,16510541983),(1553,125359158263965),(1554,11806353092076122865689),(1555,106114684551325),(1556,1040455772025577638),(1557,9076883578784056942790),(1558,1085494518957662409),(1559,12214657078),(1560,1085473625686147217),(1561,1085473623807074449),(1562,65893393987035604224016527),(1563,132506990485703),(1564,132506990485680),(1565,2398324455051618361358),(1566,1035920833631797281),(1567,9150666053125984845939),(1568,1085473625417687185),(1569,9076843046386672410790),(1570,299610809352780439751368302624),(1571,8670969634721742708875),(1572,136904768422002),(1573,1819510327235371014),(1574,70427898747188300177637512),(1575,129207784415405),(1576,125356876226699),(1577,1103503417291456666),(1578,131953878229050),(1579,1544785255830536266),(1580,8523395679932774531207),(1581,8929066404872709161106),(1582,74357830295411194901184713),(1583,1058472918575620231),(1584,132506923507913),(1585,1121502420826005649),(1586,127008761233591),(1587,1855518784363036704),(1588,74357129089431368774181011),(1589,56826413324833400558870668),(1590,74357276780479199505956978),(1591,8670811988389457379462),(1592,986406527370879090),(1593,15237447501882203758617),(1594,16711999710),(1595,1026942225773822109),(1596,1085473625417654417),(1597,134156593627341),(1598,9187541523578440188018),(1599,8412701704137785655410),(1600,1121521666105204940),(1601,9076843046387410739414),(1602,1121521666105114777),(1603,1121502421899804825),(1604,129207381868717),(1605,74357276816523389419274354),(1606,16510574807),(1607,846779546498056307),(1608,3579060207452397232153),(1609,129207381631133),(1610,1121523315305275561),(1611,12618117929806504124441),(1612,75264192524140601371189414),(1613,1004388484850630684),(1614,136128400686889749762659555718424179056646),(1615,1058472919582457970),(1616,16376365229),(1617,129205167063197),(1618,1067475172176052429),(1619,1932097572362125344),(1620,129756399468732),(1621,1121530462130856089),(1622,7084346948309662572577),(1623,53199119357155448965939336),(1624,73148535500382694821781663),(1625,134156593365165),(1626,1121528813870096557),(1627,900817241917956230),(1628,68916963058801972490772634),(1629,1117025214511390934),(1630,7932964730244871307328),(1631,121510666248348),(1632,1004420377198420115),(1633,62871263855890825760309384),(1634,93696068076206599713513494),(1635,10551929453568162258958),(1636,7932964726946336424000),(1637,1026942225639629000),(1638,9187586567821520969938),(1639,125356205023374),(1640,614082944580891819534363836564),(1641,869298093987979421),(1642,1085497268072095913),(1643,1121525515335049330),(1644,100067102228534),(1645,1693488162481840216),(1646,12987052816778589241376),(1647,8412701698093558784147),(1648,70125925533155687133732935),(1649,1108012515215155369),(1650,9003029044094077157490),(1651,1121523315305160857),(1652,581901642158423201848801411186),(1653,12618090910408166268950),(1654,12618090910408166268998),(1655,9187577559522553233577),(1656,8191178615430451511443),(1657,16926990841650492131713038),(1658,2332704912893443004169322554933273),(1659,58337496888945382551404692),(1660,1121523315305357481),(1661,9187564037178396377293),(1662,86871284777103),(1663,16711925943),(1664,8191178615430451503246),(1665,111611974123661),(1666,12765561280206010277917),(1667,74962256293718163120111782),(1668,116009685147786),(1669,9150675064176684794068),(1670,15704965174),(1671,1031429878388105249),(1672,129205167079578),(1673,8892330530616881914001),(1674,8412719694897734738034),(1675,106114013339790),(1676,284752505349182113926925770781),(1677,819684821210210321),(1678,26297162157928485549760526),(1679,1112517216568737962),(1680,123615100291544634567647238),(1681,29319808829428677921341469),(1682,986403780672577695),(1683,819741997224173593),(1684,132506453434545),(1685,1117021913157574771),(1686,1400667868462891030),(1687,29319808829438021958082586),(1688,132504104575091),(1689,8892357564860372172966),(1690,15436529718),(1691,16107618358),(1692,3579082724898160984081),(1693,29319808829436374502596625),(1694,129205234262170),(1695,8966176092744169758924),(1696,8892380109250009637006),(1697,132502762373262),(1698,1035927981263011974),(1699,8671005642622873198726),(1700,869291496448458905),(1701,8892393620048891740359),(1702,12654903332112488210463),(1703,710606902247952746125117874198),(1704,132502292406414),(1705,106114214731921),(1706,284755528844462396549617623062),(1707,1896079222515712050),(1708,7121294492848293650486),(1709,8117414157133615882380),(1710,14765400237),(1711,131956025942106),(1712,9187505490381629620338),(1713,869295894964723857),(1714,127005405561001),(1715,7121294495598012334134),(1716,103366643761299),(1717,125355869667470),(1718,869296444452053046),(1719,1004420926685913241),(1720,1035933478015475745),(1721,711654512695975969),(1722,8412715217139449528474),(1723,13651113095330338922551),(1724,4990044759108075033841701747089430),(1725,69823878784448976383066262),(1726,1117025214578606253),(1727,114912589840528),(1728,74356723270068946821365875),(1729,7932816107058786025568),(1730,98416425255046),(1731,68916852360312683276427378),(1732,74357424408490929508499590),(1733,1085496718114750606),(1734,1017933926738837618),(1736,127005942538390),(1737,80273879416966),(1738,11806208973588706598929),(1739,968376734960574611),(1740,6272586602631016144947),(1741,9076838535089524097190),(1742,968361341193633816),(1743,1966187),(1744,3579078221298600763421),(1745,8855274888140710928435),(1746,111829918476942290041921591),(1747,136904701657257),(1748,11437499272096421175334),(1749,62871226962395530910769183),(1750,9150693078025170075783),(1751,999919527356768410),(1752,549711572035007005252333518987),(1753,16644882552),(1755,8523224525001234464906),(1756,16107372568),(1757,9187586566722344992934),(1758,132502963167313),(1759,9187564043226314383574),(1761,12617969311018801094687),(1762,105563720646689),(1763,837756402579128347),(1764,8855274911783164182555),(1765,7084369463005371957271),(1766,132506923581613),(1767,9187573047676253159636),(1768,26296202859679909463449614),(1769,125357279027335),(1770,5608458770086332391440),(1771,102266125484090),(1772,999887088878010503),(1773,999887088878035079),(1774,986376289995923603),(1775,125356138135720),(1776,3039585),(1777,284755528844466903999347687453),(1778,66498004475292510776819745),(1780,103366643810477),(1781,716156463526002742),(1782,94569275572254),(1783,119860459298963),(1785,105564660367424),(1786,1107986125593714823),(1787,7084265876919165919265),(1788,1085462629093466258),(1789,58035339139943329654644769),(1790,102816283992218),(1791,9076838540038198575238),(1792,1990871),(1793,132506588037290),(1794,12416532649),(1795,1089973926376087722),(1796,131951059804241),(1798,65289410570967669760229511),(1799,74357129084918423297974419),(1800,837764649587949706),(1801,15369715868),(1802,136355616964781),(1803,129207784399021),(1804,15772434605),(1805,102815948292238),(1806,131947905556497),(1807,716157561896435770),(1808,981886983817895994),(1809,132506923630768),(1810,8486335539904827965599),(1811,968361891486474387),(1812,968380033428332691),(1813,87420973473808),(1814,8412566580756741333139),(1815,1121524965713928361),(1816,999917325447807111),(1817,118209782366343),(1818,9187505475537685807239),(1819,12986944725439192760337),(1821,102815948316811),(1822,1116971880478941265),(1824,435806883542358030672054009992),(1827,55617118610871343442477204),(1828,6899802946929194852494),(1829,1058470171877269642),(1830,1108019113828720818),(1831,129207784521915),(1833,1108012517295931606),(1834,129205167136937),(1835,1121502421899878560),(1837,96768365830279),(1838,711649015205322782),(1839,11812397191),(1840,16510656726),(1841,9187564043226314358984),(1842,132503030710302),(1843,1080981568514555993),(1844,75264709168094750700929176),(1845,8670969634721742692491),(1846,129204227285134),(1847,1121528813870317737),(1848,12987016787981905813536),(1849,1053944579198648486),(1850,128655344214185),(1851,27506087995559712257204238),(1852,1103514964244193426),(1853,136905372786861),(1854,1121528814205984944),(1855,16174882989),(1856,1085464278830661662),(1857,36574286156395326550442016),(1858,1117024664621359272),(1859,58035339135439730027274273),(1861,134156593750204),(1862,16309420259),(1863,9150638961153368858711),(1864,129207784521867),(1865,102815948218510),(1866,130307899768862),(1868,136349643120727),(1869,136353804386393),(1870,995415927058317345),(1871,963853889651286094),(1872,1053959970750283865),(1873,12953518253),(1874,869292046137147422),(1875,8043428987816060264527),(1876,7121294485151041167390),(1877,125355869692072),(1878,1085473624947933214),(1880,15637749902),(1882,128658296356943),(1883,9076843037038742798425),(1884,1053967119187017895),(1885,125356876325032),(1886,896308694488260742),(1887,869294795520090166),(1888,132506990543021),(1889,8006850813222590808208),(1890,119311374590104),(1891,193138594659002634868287946758),(1892,1117028513717321907),(1893,9076888057641786589319),(1894,837756402579759239),(1895,999919524135018579),(1896,67103463608377689448333345),(1897,15503909023),(1898,702640713217220636),(1899,9150449851754554531870),(1900,8892375590254467743915),(1901,119860794843274),(1902,16510574751),(1903,96721149956649937485103136),(1904,1058465770743595146),(1905,15772459226),(1906,16175112368),(1907,47153494035810483368894497),(1908,113947088066166841755746318),(1909,1062978719844090065),(1912,125357278937230),(1913,8191178615430451536019),(1914,9076892559591005741203),(1915,7084252339176946802713),(1916,5801155429879026014521381324292113),(1917,8191075032089131860107),(1918,792721506018967691),(1919,103916399558752),(1920,8191178615430451511449),(1921,136125575894832257351907518491613175422997),(1922,9076626847212521013386),(1923,1085492866535792785),(1924,609136624110314215548329336919),(1926,10551947467966604615705),(1927,125357279027342),(1928,136350985945208),(1929,103371201321300480420937750),(1930,129205234262192),(1932,711653962940539014),(1933,8412584596256037666984),(1934,8892389116999019921579),(1935,132505111232685),(1936,132505916514461),(1937,869298093518168209),(1938,15235121320),(1939,125355869667495),(1940,103915124400186),(1941,132502560841870),(1942,1117023007769755754),(1943,579422132977856125801994436714),(1944,1049465722005487786),(1945,609135416291474911569611686038),(1946,986388934446801043),(1947,131956831862838),(1948,7674638256168789745799),(1949,990912328974688403),(1950,1121531561172869304),(1951,8412584595155787710617),(1952,127005942538418),(1953,8523422683936205406358),(1955,127006546411689),(1956,126454441320478),(1957,986391134543888539),(1959,8191178614880561422481),(1960,5801338663746843266007961497813024),(1961,1040449723772100767),(1962,11437499272096421175318),(1964,12654858277971051143182),(1965,1121521114201645228),(1967,66496823744058005826723980),(1968,10201473048),(1969,94569275523096),(1970,1040455773703241863),(1971,128654404550762),(1972,1004403333560213654),(1973,103366643785875),(1974,132506923171921),(1975,564568062502270437392521543818),(1976,122609975640142),(1977,11544100942),(1978,12953542829),(1979,8043618172539943247899),(1980,131956025802831),(1981,11544100960),(1983,1117025214175879373),(1984,1917158),(1985,8486322025807209447558),(1986,105563586428961),(1987,11811512359),(1988,47153494062834282639663137),(1989,702645114417979425),(1990,9150404794861318774800),(1991,792352656618937716400881664024),(1992,1085481872895901865),(1993,7896044219949998620695),(1994,86443509197128211359801366),(1995,94569275457552),(1996,12987052816778924785689),(1997,126455381295206),(1998,869298093987979409),(1999,9187564038827596390553),(2000,16107913306),(2001,770202957992124550),(2002,1053921484755968033),(2003,94911671576630870917136428),(2004,9076892588182670106771),(2005,106115489857681),(2006,1121498023584800846),(2007,132502560956561),(2008,136354877866097),(2009,702614324535320603),(2010,1062978719373934731),(2011,9076626847211648532614),(2012,8412719701495811244200),(2013,1085496718316085393),(2014,130307631538349),(2015,720663361889706119),(2016,117660294946902),(2017,11806461196059701379097),(2018,9150621010532305518689),(2019,1090003616210059433),(2020,129207784661131),(2021,9076635854963142344819),(2022,716158662683549838),(2023,1324114368224616471),(2024,74962477695182193261224102),(2025,1026924631440031898),(2026,869298092779962401),(2027,999887088878043281),(2028,1751956332824813574),(2029,68916815340717699916611740),(2030,6383294109016499798150),(2031,129204428611723),(2032,129207784308875),(2033,9076838540038198575247),(2034,999886538987937931),(2035,1115169304938632429110081844723050369817632774),(2037,16617317571321613030285861654378921990),(2038,132505513893974),(2039,8412719700945317077142),(2040,1085496717511073962),(2041,596758430023418982762189094944),(2043,1855536378965262368),(2044,616568497062287809880083726488),(2045,206716307021912),(2046,1121528813870080173),(2047,8191178614880561406087),(2048,9150666030035837517881),(2049,12765583798203610259485),(2050,8412584594056007590023),(2051,8117346603139205382289),(2052,981871590655615111),(2053,8892375604000108110000),(2054,75264598415572714405855416),(2055,117661771554950),(2056,981886983952621703),(2057,8966135553199758074039),(2058,8043618185727237677083),(2059,66498483964537087903039633),(2060,113643491624268673533354039),(2061,1085496718316142761),(2062,15705227350),(2063,986374640459890766),(2064,53198639728292136364368008),(2065,279803768724115271212572344337),(2066,986375740105891990),(2067,132502963724445),(2068,1108012517094146217),(2069,16107880534),(2070,8412584596254762442891),(2071,12987016787981637378080),(2072,8892123369431062618246),(2073,129207314784443),(2074,120409074057355),(2075,129204428840975),(2076,12765583798204147130397),(2077,1108012513067032647),(2078,8707921668563799457930),(2079,14362746966),(2080,132506923581627),(2081,1121528814138876080),(2082,6346436652964566917135),(2083,1040455773703315625),(2084,122601586933790),(2085,106114483224718),(2086,8523413698179507732623),(2087,1004402778501988382),(2088,702640713217089569),(2090,8154420235271450837128),(2091,5903674260600472608903),(2092,10201391128),(2093,8670996657965620330655),(2094,1116992768381034553),(2095,94569275555868),(2097,75263491412736369298186390),(2098,131952939434096),(2099,72844901921758561143291937),(2100,111829881506892948957519927),(2102,1884256),(2103,129207247405224),(2104,990912328102002771),(2105,117269494288334069109948482),(2106,864778000343506977),(2107,131954280882240),(2108,711654513232322591),(2109,125356205236392),(2110,136355548954703),(2111,6862891410292029530143),(2112,986376289995858059),(2113,1085496166009733226),(2114,1053948423730757738),(2115,9150697579424700334268),(2117,124807523311784),(2118,69823805015474982675021977),(2119,10551974491763392094230),(2120,29319845736435318991872029),(2121,74357904050860093257121960),(2122,132506923516077),(2123,9076883580983415947482),(2124,9076626847212990881945),(2125,1080944184179867727),(2126,8670956114573656211590),(2127,869297544030847121),(2128,75264709168090900665401496),(2129,8855301930079440609313),(2130,106114483200033),(2131,549710363109187390623024554008),(2132,119858311528538),(2133,999887088878010513),(2134,711654513232846881),(2135,1085496718316282025),(2136,8855148803290908991518),(2137,1116976276981882958),(2138,9150566947541339070491),(2139,106394622395774242019573792),(2140,106114483216529),(2141,11342585991),(2142,64986551913254707258335368),(2143,6346436651865592307745),(2144,122601586999374),(2145,708157923351723369901733822496),(2146,1121502421430018193),(2147,564565645203929936007949082760),(2148,711652313672720417),(2149,1035911484024758359),(2150,702614873418506265),(2151,1080949682677227553),(2152,8855139800492855271457),(2153,8486322015906839584791),(2154,1085473625686122641),(2155,1094495120403849351),(2157,284753715345052498618726211606),(2158,75264709069012260095205526),(2159,614092616614777675253462270102),(2160,1121529913650266285),(2162,6346436645264831029279),(2163,74357904082386390496248023),(2165,56826413324833400894414988),(2166,8855401009271242760281),(2167,7895909108658951888924),(2168,711654513232322590),(2169,8191178615430451437703),(2170,53199119357155449502834823),(2171,8191322730618527309969),(2172,111612242542731),(2173,824252750724522122),(2175,29319808829438023770046493),(2176,6862873421734660751393),(2177,128653330079772),(2178,67101249760372774411485280),(2179,8855148809891132743705),(2180,188030850195478),(2181,74357461329006722274394280),(2182,925792),(2183,1966176),(2184,121510666264719),(2185,842273747645841542),(2186,15704752156),(2187,1966310),(2188,128658297274458),(2189,864776895597092923),(2190,15975673079436241494042),(2191,11812552719),(2192,1116998821198667928),(2193,106115490054317),(2194,11584825526706189361181),(2195,8043645190834743615543),(2196,14631141544),(2197,16108011616),(2198,1414234198319259698),(2200,1117010366876155993),(2201,1117024663345430617),(2202,132506923622569),(2203,1117010367815032890),(2204,106114214789273),(2205,981871590654828571),(2206,1022573837773095336522956595222),(2207,864778000075071521),(2208,7084198295981418356761),(2209,614092615507828886501460099206),(2210,9076892577186345853078),(2213,8191340743367433838739),(2214,284755528844466903997535723542),(2215,702614322790277145),(2216,74962330125735402369933529),(2217,8966176068549947244678),(2218,4503170349348655976490071806230592),(2219,11585406521845049909274),(2220,4503214924862473048370571058618457),(2221,65287897924442826694877320),(2222,8412490000869834711177),(2223,614092617278932527193330368646),(2224,299616249518986732075724759071),(2225,105563720106017),(2226,999919527893639322),(2227,8486367051903113371681),(2228,58034269170230913495998497),(2229,8855279415932480438384),(2230,86441553675610017862246425),(2231,8191178614880561479833),(2232,15704342631),(2233,1085496716369961130),(2234,9076888057641786613895),(2235,71032730830567869609361547),(2236,16108044367),(2237,15436562490),(2238,8892384600202501554342),(2239,9150301219222755262584),(2240,132503433461929),(2241,1117025214511497389),(2242,9076798002144061022343),(2243,8191322748760469225625),(2244,27808651527885493341773846),(2245,64985629549024475609833505),(2246,86871620321313),(2247,774711504548405279),(2248,1053947873034772511),(2249,105562780581921),(2250,15705047104),(2251,1053947876525031457),(2252,75264709154589450316382376),(2253,1053947876122378273),(2254,4990044759108075033841701679734806),(2255,27808651491856696322809870),(2256,15705260122),(2257,8412584596254762442899),(2258,70730536107026071684268170),(2259,126456722743360),(2260,9076825005597333479574),(2261,16108044394),(2262,1966314),(2263,65893320078456071998611591),(2264,73450914551754739026198683),(2265,133606166716575),(2266,136905371623502),(2267,475416733042563173506897158177),(2268,124807523049625),(2269,103367622153040725921095702),(2270,8892389116448928538791),(2271,105563720744993),(2272,1917024),(2273,53497365864910495131287566),(2274,129205166858375),(2275,11437526291493953937430),(2276,73753367385607179116978352),(2277,999899733798363233),(2278,1085497265991680176),(2279,132506990379184),(2280,1053970418393022633),(2281,72846525446945266491285673),(2282,8892389116445841531050),(2284,792354471594271789463131062304),(2285,217903744039531901117022855194),(2286,8523418181985845526698),(2287,1117025214175772877),(2288,1121502420288798744),(2289,15436283928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a59bcb370f09 0x424c3c24a978cea 0x36d66e787849b1f 0x1e125becb7d0f09) (w 0x19d44d44a6394c6 0x13b627687849353 0x342a60dc6751835 0x19d446b4d0b8cea)) (q (w 0x370633a8fc691af 0x1e122bac5750f09 0x2eac3c2448b8916 0xd7e1af87849757) (w 0x1e1262dc67518b5 0x19d473c46838d06 0x379e33a8e069b9f 0x162a666cccd0f09))) (q (q (w 0x2f3c3c2458b8cea 0x1b7e36f8784979f 0x1e1206fc0df0f09 0x439c3c24df1a1c2) (w 0x16fe2df87849c0f 0x1e12567cacf0f09 0x19d419440a98152 0x380670087848653)) (q (w 0x1e1233ec67d0f09 0x3ea43c24e0ba01a 0x34fe69f87849c73 0x1e1271fd1b10f09) (w 0x19d433c496792ce 0x390e33a8eca8cf3 0x32c2722d1b30f09 0x19d48ba4cb18cea)))) (q (q (q (w 0x184630887849ca3 0x1e1272cd1530f09 0x45143c24b9d973a 0x112e22587849cf3) (w 0x1e1232fc65f0f09 0x19d48a84e89a026 0x3abe77a87849d2f 0x1e12759d0d70f09)) (q (w 0x39343c2478b8f16 0x151e33a85469c9b 0x1e12290c6750a41 0x13ac3c246358c6a) (w 0x1996332878489d7 0x1fe233ace8d0f09 0x17542fb47859f1a 0x3a3637a87e51e4a))) (q (q (w 0x4502765c9af11a9 0xe0c22b4eed841a 0xebc1d98eff1ede 0xc4c18d81831146) (w 0x274448811d127a 0xa7481e4457813e 0x29c2777c6490c82 0x242c2d78f7b212a)) (q (w 0x386457686f69deb 0x2bb68e08ef51ef6 0x115c576805514e1 0x364483644579216) (w 0x274448811d08ae 0x392c7c04457813e 0x2461086bf0b92 0x17262d88e310316))))) (q (q (q (q (w 0x392c3db86551109 0x17240c1823d0316 0x17244c3818b830e 0x252c56b91168b93) (w 0x18024c3c5b113ba 0x261e4c38a718b62 0x261e4c382a714e1 0x47c4c389dd17ed)) (q (w 0x3e022e4c5b10b92 0x1bda4c3d1ad0c0e 0x16c4525809d16ea 0x62e0c585c9137e) (w 0x172617a82ef0021 0x26fe0c284e31af5 0x292e004809d1a8d 0x16e416f911d0f69))) (q (q (w 0x292411b4a719686 0x3d52524c5b11c62 0xb62576c769032e 0x170c6ff4b439696) (w 0x3ae46454b758552 0x4dc2dd4bf78646 0x23c4428859721fe 0x23644ac88a1128e)) (q (w 0x28f45138cec826f 0x24d2450c5970a86 0x66c0dd4a279abe 0x193445d419b9ab6) (w 0x8343314c219172 0x351e58d88909917 0x21aa6adcb1b2209 0x283a6afc84d03de)))) (q (q (q (w 0x1aea507cb55099a 0x149629b85390a4a 0x14de66c8a1d0725 0x17ea718c2991bcd) (w 0x229a130c42d04c2 0x51c0574eb98156 0xbd404d82da828f 0x8044584ef584b6)) (q (w 0xf5c1104eff9072 0x229c3fa88391e17 0x22c4106820b0402 0x3afc6b14f17902e) (w 0x1fd27a2d0b91ada 0x346e78b8f451a36 0x21527a6c1ef1161 0x1ca44538f4d1a36))) (q (q (w 0xe341c485369a37 0x83c42a88a7172e 0x22c478b81e703f2 0x37aa29bcd1b1072) (w 0x6a405781db00ea 0x6a425d83c28353 0x308c02188ab0136 0x2ddc6b641a9916a)) (q (w 0x1c1445383d707ea 0x20e429b87f50352 0x6a60f38f171a36 0xf0e3828f0b114d) (w 0x10413a900719b1 0x40846f547058076 0x346e04d81db199e 0x22d46678caf19b1)))))) (q (q (q (q (q (w 0x26c68d82752176 0x6a40f383c30e0a 0x3d1442a41a9916a 0x20e43948f4d114e) (w 0x3bfc40b41a98352 0x3afc7ce43c38352 0x834458470587ae 0x6a440b8705114e)) (q (w 0x6a440b8d270786 0x6a429b87f48353 0x26c8258d6a8353 0x427c7ed43c39aa6) (w 0x2d2c7c145379aa6 0x1ca626286928e0b 0x4452657c5c5116d 0xd4a68dd1a10b2e))) (q (q (w 0xd4e5e78c19057e 0x288a693c647049a 0x16da6f5c24d1cfe 0x1ae445e4e7f8942) (w 0x3bfe15f88bc9d7f 0x3c2e3238deb0dde 0x848e08e8303d1 0x35fc2ff8f851342)) (q (w 0x2a9c33684a112de 0x1a7478587531872 0x32841ea82bf0572 0xcec6f586ef1e42) (w 0xd4c3238ab1049a 0x41c21a9c647049a 0x252c7014e8382ae 0x37ac3778cb50572)))) (q (q (q (w 0x232a6f5c3530c8e 0x3bfc3424e03840e 0x46fa77fc3531bd6 0x82785cf851f5e) (w 0x2d842d68afb13ca 0x14147858edd1d02 0x347c5118ca114a2 0xea4698824d0676)) (q (w 0x19b461c82b907b2 0x1a1477f82bf0c8e 0xd4c18a85c31bd6 0x37ac34283cf17ea) (w 0xae43344d1f86a6 0xafc68f8eff0c8e 0x347e1a98deb0d0a 0x22626f5c5ad0a61))) (q (q (w 0xae47854edd879e 0x3bfe0f38a6b07b2 0x3c2e3238303239d 0x3e1432482f115a1) (w 0x191c5358eff1e16 0x5cc0ef4eff83ce 0x2304701883a9e17 0x3c5e17890269c07)) (q (w 0x4732615cc371855 0xc0432386ef197e 0x220442b4c3787aa 0x20ec46488cb118e) (w 0x30da463c33b0042 0x7a261bcf171a3e 0x43fa7a2c7e30da2 0x1bea7a6c4cd0a86))))) (q (q (q (q (w 0x64a7abc2490532 0x1cc476f41939296 0x23be47788e09ebb 0x1ba42c885bb1195) (w 0x26143d886cd0d3a 0x23041f1876d0ede 0x19b42ff88d90842 0x3df67d9892c9edf)) (q (w 0x1d6c3d88b030b76 0x12da7c1c7690ede 0x238441e85bb02ca 0x12de7c183e31dbe) (w 0x2d641b581651271 0x1ed43868b0311de 0xcec25b87310b76 0x12847b78591096f))) (q (q (w 0x1a141da82bf154e 0x347c78b8e7b1dba 0x191c77f8c370326 0x2f843664b598676) (w 0x2c3c48c88dd0d9b 0x1d7c2e08d5697c3 0x44ec2938b031812 0xae42618faf1d02)) (q (w 0x2a9c2508f6f062a 0x3b7434283b5057e 0x191c5288eff186e 0x3c5c0c98e7b166a) (w 0x328434e833b1a3e 0x328434e8be116b2 0xafc33685ff16b2 0x64c73d8685076a)))) (q (q (q (w 0x30dc77f86470676 0x1b361b586cc8327 0x2f3c027865700b9 0x7a43669194809f) (w 0x19b42ff8c371dfe 0x22f48e782b90ea6 0x306259ac1930c8e 0xc8a5acc647154e)) (q (w 0x171c7268df11bde 0x2d64242865f0b56 0x39f43588bcf0d4e 0x347c323833b166a) (w 0xbc41cc81931e2e 0x1b341788be48647 0x3bfc323823111b2 0x8c4460465f8646))) (q (q (w 0x8c61918c370cbe 0xf3c15f804f11a1 0x8c460c865f996a 0x8c60c986470646) (w 0x19bc1f184a113d1 0x2304465865f0842 0xc8e15f83cf0c8e 0x26141cf901911dd)) (q (w 0x1ed43d781e90e1a 0x30dc2c883230b76 0x1a5c18784a11dfe 0x1d4c33685ff0a06) (w 0x22f400380211396 0x3c5c33784850b56 0x1ba465982bf1d7e 0x8c434e8d1f0c8e))))))) (q (q (q (q (q (q (w 0x1d4c8e0833b0326 0x191c15f89cb117a 0x64c118869d1966 0x3b7c1b08a3a8cbf) (w 0x159c5ac876912e6 0xc8c126892d108e 0x1ac432386e90b22 0x3fda126ccb3079e)) (q (w 0x24cc55385670942 0x32d4126804f1096 0xafc191865f0d62 0x1a743748cb30b22) (w 0x347c323833b0462 0x64c61b8f171dfe 0x16ac2428ec0809f 0xed437786eb0a1e))) (q (q (w 0x191c68f8f17009e 0x118c31184b4809f 0x1c5438c87870faa 0x132c1b5836901c6) (w 0x11dc02883310182 0x68c68285710fce 0x1e9c3e58769034a 0x1d843af875b0e4e)) (q (w 0xc540b283bb073e 0x30617d844c80a3 0x38e1a08fcf067d 0x458c53b86552321) (w 0xc0c03d80b68347 0x4c1848f90834b 0x308c4b78043034a 0x79c6e283491112)))) (q (q (q (w 0xe2400942318b4e 0x344516824d88a6 0x463404080e7036a 0x8c41eb8eff1866) (w 0x20600781e70b52 0x24f443381ef1091 0x106c0218cc28463 0x2a12191c30b12de)) (q (w 0x2df46a986b90c72 0x20ec198d1610d2e 0x43c06a88430156 0xc2c007800b1b0a) (w 0x9321a4cb6910a2 0x1674422834901d2 0x164404183230a1e 0xc2c3f44349801e))) (q (q (w 0x2ac19888c688c7 0x9346c2810f0bc6 0x143c2ce892d128e 0xc8c0f780e90a06) (w 0x2c2c890790692 0x118c04182310616 0x3bfc00781e703d6 0x46fc18981a916d2)) (q (w 0x187471143318102 0x296c5be886f1aa6 0x178c05588c70a86 0x21840788d85021e) (w 0x140c287859d049a 0x42b4191841101d2 0xcc433388631066 0x3bfc11884630106))))) (q (q (q (q (w 0xc4c5b4830b0352 0x3c04091bf03d6 0x2062c881e70016 0x3a6802803b02a9) (w 0x552198c3890021 0x3a43bd833122ba 0x2aba074c5090a22 0x25bc20d83230086)) (q (w 0x20443190ad01d2 0x7ac231830b0462 0x3a68df8eff03ce 0x1eaa1a4c33107f1) (w 0x390223bc89103de 0xec1919055005a 0x41e41a4808308ee 0xc2c2318eff01d2))) (q (q (w 0x79c8df81eb0462 0x7e400a40e98102 0xc1c1f842319122 0x30c41189005001a) (w 0x3a41eb808103ce 0xcc41fa430b9dfe 0x3a41eb81e70616 0xf5c833430b9dfe)) (q (w 0xc2c191c1e701d2 0x274c8d391628617 0x371417e81fb1b8a 0x6941848f7a88c7) (w 0x6960f380e90086 0x1d40a6802d1121 0x6946d580b50362 0x118c444804303ce)))) (q (q (q (w 0x20420d8dc512de 0xc2c07485a70b52 0x69417e8a8e834b 0x169c1858dc50836) (w 0x2d20d2c0e90b52 0x25bc02182fd1cba 0x2040f38dc51112 0x169c2d481a50836)) (q (w 0x40143bd41b181d2 0x3bfc756834907e2 0x6940d883d70646 0x206074808103ce) (w 0x24f468783d71459 0x37b2040c0e90102 0x286c7ea80e9a272 0x366a0d2c3d703ce))) (q (q (w 0x70483c41b1888a 0xc8e1eb8fd48617 0xd260e0830b1112 0xf5c1fb82fb1b71) (w 0x334a222c1e714a6 0x118e1eb808105f6 0xc5467583611721 0x235449b8e67172e)) (q (w 0x200223bc0ab10da 0x1ec47898ceb1362 0x440446544b58f36 0x12d42a28f7a8a23) (w 0xd842888f550eaa 0x3eac1fb83f5050e 0xf5c0f384771436 0xc4c0d480fb0156)))))) (q (q (q (q (q (w 0x111423184778bc6 0x250a231c3490b4a 0x242c8368651009a 0x24f4471841b0412) (w 0x23ac4b78b1c896b 0x237432886552146 0x322c25a456791ce 0x12d62d385a908c6)) (q (w 0x238c20d85671dd9 0x111423184b511ce 0x11162d485a50b4e 0x389c7f28b1b10f9) (w 0x238c77684638b62 0x11140f3888914a6 0x159e1eb8faa896b 0x224230ec313165d))) (q (q (w 0x4940f1865fa316 0x1872092c5b103ce 0x197a333c3d70d6a 0x4943338f33182e) (w 0x13bc2d885a915de 0x159c2d285a71c52 0x20122d3c1e7088a 0x197e49e88290416)) (q (w 0x197c2d381730f89 0x79c2d88e290ace 0xd240d283d7088a 0x159e08f8d82834b) (w 0x3cc71385b11a8d 0x8342d3c5b103ce 0x222452984b50412 0x453a0d2c445034a)))) (q (q (q (w 0x3bdc4714209841a 0x694104ca530412 0x33d409c8a5a888b 0x433a09cc16501f6) (w 0x79c85f804512de 0x104420782011092 0xd240d290f12172 0x79c87b44b5888a)) (q (w 0xa346b1465f8b62 0x42fc1828667815a 0x1eac04981e100c2 0x79c2d88b1b0cbe) (w 0x358a32fc2012172 0x42fc7aa830506c2 0x20ec675879d0eae 0x178c05590ef01f6))) (q (q (w 0x12d451188450cbe 0xc4c0d482011092 0xd240d290f12172 0x12ec88744b5888a) (w 0x288c2d08f7b008a 0x232c09c892d0b3a 0x16440f385e30156 0x43c485c83130352)) (q (w 0x211c49e84450692 0x42aa09cc1a5096a 0x1ba62d8865f8ace 0x78403682f905b1) (w 0x4e42d886e90126 0x69487881e7096a 0x2b1209cc4450692 0x1c348ab44b58b62))))) (q (q (q (q (w 0x34140b287a91f56 0x3a6c73f46e9899a 0xc1472b80450f62 0xed458190bf0ec2) (w 0x11618981a903ce 0x3eac02281571fad 0x208c2ce85a10b5e 0x178c05588190dd2)) (q (w 0x4e4412880f096a 0x6a42c881e72172 0xd240d290f10626 0x7f44234045888a) (w 0x1147c58803104a 0x81482f4045834a 0x287407441399f2e 0x3be077814e834b))) (q (q (w 0x106a1a4c6e715ed 0x1ae431c8ab11856 0x22d4222c5c509a6 0x1a9c63089da8dd3) (w 0x1c6631c86b118fa 0x194445d86e9143d 0x1c9e17e899e8dd3 0x3ce40598075046d)) (q (w 0x35aa3c3c2fd1aa2 0x37dc44847d59d62 0x18ba3f4c09d013e 0x1a742e08913169a) (w 0x369483484590c46 0x1bd452c87c90ada 0x20162d78909099a 0xb6416d90f50e09)))) (q (q (q (w 0x3ac47e68d6b199e 0x1c1637a86dd0136 0x3be10b80ef171d 0x32e289813f0195) (w 0xaec15e8ca90165 0x35ac6678afb05b2 0x10c36e8eb1151a 0x26c07780cb02aa)) (q (w 0x32e10b86f50db6 0x242444188f30045 0x3be6cf86030ca2 0x4fe87686511d3d) (w 0x4192077c02101de 0x183c7b982bb8ca2 0x210e73486d91942 0x1bac424c2bd05b1))) (q (q (w 0x210c1f783eb0716 0xa74165484396d2 0x2f242468f250b86 0xb2e65f86e10b56) (w 0xe2c16588490ddd 0x1ab41f783eb0daa 0x3c3c1f942cb9086 0x442a1f7c6e307d7)) (q (w 0xfbc37783d52116 0x1f346bb43ef8dea 0x320c29088d70b82 0x33e4307853d006e) (w 0x12361a583130042 0x12341f786e507d5 0x2da4421869d0596 0x86410d81e70dea)))))))) (q (q (q (q (q (q (q (w 0x8542d78e1303a6 0x2d0a165c5b10156 0x144c06e8ef11e1e 0x73c0e986af0a0a) (w 0x8542d78e1303a2 0x16c405583250596 0x272c6b542cb8626 0x3bc478782d904b6)) (q (w 0x16bc70981d30596 0x378c48542cb842a 0x2c3432888411212 0x43fc41c43eb8c06) (w 0xfbe8278b651162 0x36e2246ca1d2251 0x39842be90af2272 0x16bc37a8a1d2252))) (q (q (w 0x1232289c5b10596 0x2e5c890838b8716 0x3bd4288448d8b5e 0x34dc1f5841d140e) (w 0xa0414790af0bf6 0xe2c1ca8e9b0afa 0x2ac189802106c2 0x16c424686f51cc2)) (q (w 0xb2c28981330b5e 0xf5417991288717 0x16bc1c583f507f2 0x3ec7aa42cb8596) (w 0x31521c5c8b11196 0x22944628dd70326 0x231402a8c5487d7 0x170c3488c54891b)))) (q (q (q (w 0xfac6eb82650702 0xfae2d888c5091a 0x28343d68c1f19d9 0x3dea246c7a50f42) (w 0x14464a19095122e 0x144e6d48aa120d1 0x144632885112381 0x3f344d482ef1685)) (q (w 0x14862d886f50136 0x20bc84a805520dd 0x16ae32a8651105a 0x11345b585c30e91) (w 0x271477746ad8c0e 0x19448d68ecb0c82 0x413414e85c28dc3 0x377a371c2db05ae))) (q (q (w 0x28b416585af0dc2 0x170428946e1876a 0x24dc45d8e190a27 0xd8c2d78651235a) (w 0x24a42e147a58b62 0x94416e85f72222 0x1bac37786d50f4a 0x41ec2d786f50586)) (q (w 0xe3c1b083870dc2 0xc3236ac3b5145a 0x1b8436a8d6b0136 0xe3c16583b5145a) (w 0x1b862d791288dab 0x22ec1f087eb1b49 0x1a7432888ed126e 0x1b8416182bf0dd6))))) (q (q (q (q (w 0x1e9616585af05be 0x1b8c70c82510a25 0x44a48d689371176 0x16bc36a87a50ca2) (w 0xe1c2d8836306c2 0x32d48cc4513871e 0x394a356cee50d5a 0x1ab417891991e4a)) (q (w 0x16ac1c785130dab 0xfac2d885af0dea 0x3ef415f88988a27 0x44c13287ff1d1a) (w 0x1e9616582870726 0x1fae13286e31bbd 0x18a444c48438706 0xe4c8238d651cea))) (q (q (w 0x456a433ca2d1086 0x27c0ec82391682 0x84416d80690bf6 0xa04147828d1aca) (w 0x1bd454d839307b6 0x1b8c746428d8b62 0xe0c08982650ffe 0xb2c2d88867051a)) (q (w 0x144c2d587a5051b 0xe6c33f45138b5e 0x188c3b887df07c6 0x8c4f687b50f5a) (w 0x150c2668a3d170a 0x3bd42908d6a8047 0x8c8c9852b0136 0x243c1b085db0b22)))) (q (q (q (w 0x23cc44185af1212 0xe6e16588dd1216 0x44c3ff82110651 0x3dcc1c988410582) (w 0xa3416f82871a46 0xd8c48c85430736 0x242c2d789090b62 0x2012146c2cb11ba)) (q (w 0x46b43b58c930b22 0x464c3fe82e907ce 0x243c3248521190a 0x64c48a82cb11ba) (w 0x21042cb80508653 0xe1c45583290a56 0x237440f828d1f5a 0xfac28989091216))) (q (q (w 0xb2c2d785b106c6 0xa9c2e1405186c2 0xa3614390471aca 0x323c1d881d714e5) (w 0xca67b98299079e 0xe6e3ff83ab14e5 0xe6c7098e311ad5 0x16bc0ba81d503ae)) (q (w 0x384c7e9439b851a 0xe6c14683b10b5e 0x3c9472980128757 0x1bd419383ab079a) (w 0xec41d9828d0b62 0xafc74643ab8736 0xec41d5826513fa 0xe6e1cd828d0766)))))) (q (q (q (q (q (w 0xa647928e531d55 0x16c437a828d0736 0xa8476d91728737 0x25ac65a85c30556) (w 0x16c42d786f51556 0x1461cd80508543 0x297c15083cf0d09 0x183c7b1439b903e)) (q (w 0x1b721e7ceb70757 0x297a1d5c6f50756 0x1b4c7b18c831b82 0x207c37a83ab2142) (w 0x323c6b48db687d7 0x2f242e186290556 0x1bd444c86af0822 0x34bc40742ab8b62))) (q (q (w 0x144e1d788a302ae 0x1dc44168ac71f1d 0x3c43da845f1e86 0x20a43cb85b913da) (w 0x182c52f445f899a 0x164437687e50556 0xfac74d851308be 0x208c2668829104a)) (q (w 0x294c40f839b1042 0x16bc2d880510596 0x301c563869e8557 0x1ebc2128f43130a) (w 0x27b445080f10186 0x20c48a68b850b72 0x204c4148a531d36 0x165c41084cd104e)))) (q (q (q (w 0x1a7438743eb904a 0x16e436c8c830f5a 0xfac1e783ab0c1e 0xf444078f630b2e) (w 0x2084266839b0556 0x294c412881f1046 0xb2c2d785b10dea 0x126c67642ab80a2)) (q (w 0x16e44f687ad0f26 0x3c9c2fe439b899a 0x10343e987830b82 0x19e420e841f0aaa) (w 0x1e4c3ef8ced1206 0x164c01084cd0d8e 0x3bd41a543ab8b2a 0x32146418a471e4a))) (q (q (w 0x1bd454685b10dba 0x183c83243cf8942 0x40bc2de83cf0c0e 0x16bc1cd83ab0f5a) (w 0x2a342d88a870042 0xeae5438e310dea 0x170c1e7c91720dd 0x16bc15088ad1b7e)) (q (w 0xeac49b42a18b62 0x194415085af1286 0x85c38280ca8757 0x4192065c6f5151a) (w 0x14f467386511c62 0xa861508a870756 0x2f1a1d5ce311ee5 0x369c5a085c3013e))))) (q (q (q (q (w 0xfae2d88ce70aaa 0xa8654382a10756 0xeae48b85c30f79 0x150c33089150652) (w 0x242c46e8b0f1232 0xca62d880210596 0x37e2212c18717b9 0x117e005800d04ce)) (q (w 0x37f462d80cf0295 0x40c40eb81d303b2 0xa641788faf1a86 0x394c22f8dff1e4e) (w 0xeac54386f50b86 0x425483745138b62 0x16bc1d585130a43 0x268c2e145138b62))) (q (q (w 0x1bd404f8dad04ce 0xafc723830c8a57 0x268c16b809b03a6 0x74c66845ab854e) (w 0x3c9c5488e1b08da 0xecc06785ab04b6 0x8f4660810b1ad2 0x16bc77182a71c96)) (q (w 0x3f4c6b445ab8b62 0x16c466082d30bfb 0x188c70d8d6a8c47 0x341c12d82371982) (w 0x14ac2d585c31ca6 0xb2c37a82a10a26 0xa8654384250b62 0x79c2128e49046d)))) (q (q (q (w 0x3e142cd8d688a27 0x26c16982d10fd2 0xb2c12d82670a26 0x1bd42d885c31ca6) (w 0xb741f5907a8a27 0x144c8268d0705b6 0x2a1c37a85c31ca6 0x129a289c2a10b62)) (q (w 0x16ac7c28d3d07d6 0x268c04f809b03ae 0x144c72582a10596 0xfae54384250b5e) (w 0x99c11b8cc10bf9 0x3b8c15383eb04b6 0x10942d885af0a26 0x16bc29043eb950e))) (q (q (w 0x316c71683b0894f 0x144e7d78f8502ea 0x144a295cee710f9 0x129c2e18e531d76) (w 0x2a1c15083eb0756 0xb2c2d886f50556 0xe745fa42a180a2 0xfae1a287510eba)) (q (w 0x54448820f10f9 0x99c1698fcd094f 0x1334246856e8a27 0x4240808bc2891b) (w 0x1e6c3e5851d20d2 0x1d843af84610936 0xc5426683a30c6e 0x16ae6f0906888c3))))))) (q (q (q (q (q (q (w 0x24dc2fed095079d 0x16c4311c6512342 0x19260e090490b5e 0x213a311c6232091) (w 0x118233cc8d521fe 0x22c47be84618caa 0x223c47c890b1196 0xc541dd88a68da7)) (q (w 0x1ea438683a30742 0x213a1d0c1652072 0x1954328884d0bfa 0xeac6eb45fd9082) (w 0x2fd4328829d11aa 0x13342fe83a1118a 0x1c16369829506c6 0x2a1c2d785db052a))) (q (q (w 0xd8c32482cb00a2 0x1c3e2d881330542 0x17b470c475f8422 0x22b436e830d235a) (w 0x126c462476b8dea 0x22842a190ff13da 0x4da3c1c597099a 0xe6c46247a59c7a)) (q (w 0x1e943b5853d21fe 0x165c16c84cd0f06 0x1442d787a58bfa 0x4cc15083630596) (w 0x8440f386490b62 0x74c3af8afd05ba 0xeec02d8d948f53 0x22c440188471efa)))) (q (q (q (w 0xb7c3d488e31196 0x74c108875f05b2 0x2a1c15082cb0b5e 0x242a3afc13300a2) (w 0x16bc2d887a98a22 0x33ac29e876a8f97 0x3c41a287550f36 0x8dc0b981db0fa7)) (q (w 0x2bf47e6825104ce 0xd8c165805105ba 0x19242d881330542 0x418c27448058ebe) (w 0x16bc08580e701ba 0x8f46ff48138b62 0x1bd404f809d05a2 0x9443e948278b62))) (q (q (w 0x209c16e8afd03b6 0x19242d883631026 0xa8454383250ebe 0x1f4e165813300a2) (w 0x1f4e3e981d71009 0x16bc16e8afd0f49 0xa8402885b106c6 0x3e143e586490266)) (q (w 0x40e42fe47a58596 0x170483487cd0f4e 0x46bc3d282d11bfe 0x192426685af0dea) (w 0x16c409982a106c6 0x32da2fec7cb0ebe 0x39c0a7814b0362 0x27c0ec82d1104e))))) (q (q (q (q (w 0x12b452e42d18dea 0x150c1b589c1041e 0x45fc00a888510fa 0x194479647a582e6) (w 0x7a448c86210c62 0x33ac83485430b82 0x1d543a8879b0f92 0x1e940ed80f1068a)) (q (w 0xb747e6825104ce 0xc542fe87d305a2 0xd8c32482cb00a2 0x1d7c2d881330542) (w 0x304a2fec7cb05be 0x1dac3d2c1a9144a 0x99c13a81db01e2 0xb2c16882dd15fa))) (q (q (w 0x19242d882a106c6 0x22ac25680370ebe 0x4cc0288a870fea 0x18ac41c47d38f96) (w 0x229c3fa84ad0fa6 0x2a1c16585fd1156 0xb7c324813300a2 0x14f41cd45fd8f96)) (q (w 0x1e0c46a8137115a 0x133441d8e210ca2 0x1fdc10788c5095a 0x1dac89b41379182) (w 0x83c1b187970a7a 0x3c9a315c8c10fee 0x164479486ef0586 0x5cc0ed80f10c56)))) (q (q (q (w 0x2bf47e68267046e 0x233c09b82d105ba 0xd8c2d787cb0bfa 0xa8416580510b62) (w 0xb463af86490266 0x52a2fecb751b25 0x41ec0d5862b807a 0x183c186476b8dde)) (q (w 0x18a431c85f71a0e 0xb3437a85910ed6 0xadc00482ad119e 0x17dc5db856e8bef) (w 0x17f408881db02ae 0x4dc256820f1f9a 0x230446288cb0fee 0x14416585af0dea))) (q (q (w 0xa841b18649099a 0xb343af85b10266 0x41ea09bc2d1059e 0x19fa01ec153007a) (w 0x1e743e78ced2076 0xdc18a83a30e1a 0x17f22b7c4cd0a7a 0x15bc0a780cd007a)) (q (w 0x55c03682ad1dc6 0x2a1c2d786f503b6 0x4cc150836300a2 0xb3414a86490b62) (w 0x17f201ec2b7059e 0x4dc01e810b0222 0x1bd416882cd059e 0x4201ec75f0b62)))))) (q (q (q (q (q (w 0x44408582370536 0xf40ec82db04b6 0x33ac18a8bb0826f 0x394a166c53d006e) (w 0xaa488142d18ba6 0x1b4c1d088410f56 0x7a22b7c295099a 0x41ba2e9d1c10a86)) (q (w 0x1e6c67585d3053a 0x17de18a83450eaa 0x1e9469b84a10f0d 0x4dc06585f71162) (w 0x16bc2ed82cd0ade 0x19241b182cb05a2 0x2a1c15081d101e2 0x96c128813300a2))) (q (q (w 0x42c0ec81110bfa 0x2fd2065c6f50b62 0x44406588790552 0x32e09982a10216) (w 0xf410b803b02a5 0x14404f826705b6 0x39c38241378266 0xf40a78efd0472)) (q (w 0x2a1c2d785db0ebe 0xa841b182cb00a2 0xa5432485b10266 0x8e2166c0cb026e) (w 0x2e3c0a7806d019a 0x4dc16682170136 0x4de065813300a2 0x2214116876708c1)))) (q (q (q (w 0x20d4230422d90f2 0x18dc1d083ff1082 0x38845c242cd899a 0x5c436982cd1c06) (w 0x13340ab806d045a 0x11542fd42cd852a 0x39c04d82d30296 0xe8637a82111f9a)) (q (w 0x232c7018e210735 0x26c5c7439b918a 0x3bf41d0823c88c3 0x76c169904d0e1e) (w 0xb34230875f007a 0xb2c2d785db1682 0x19242d882a106c6 0x4dc01b853d0196))) (q (q (w 0x32e0998051150e 0xb6c09bcccf0079 0xb44065809f04ce 0xb72065c6f50b62) (w 0x40e2166c09f04ce 0x213c45d8ecb078e 0x4dc16c43a191aa 0x32c2d886f505a2)) (q (w 0x377c0738246826f 0x74c0ec8ab9013a 0x43fc88743c78136 0x17de3e388408adf) (w 0x267c20d456f8ade 0x15bc547855f8abe 0xb4429e850d0736 0x170a2fec363099a))))) (q (q (q (q (w 0x11b42fa80131912 0x103c65f8449046e 0x17f40a984550092 0xb5c55c83c71f0a) (w 0x74c0ec803d1aca 0xb3409b809d0136 0x14415086490196 0xb4416585af0266)) (q (w 0x3ba01ec6f50b62 0x15bc88790ef0b2e 0x4122024c021099a 0x12658680491ef2) (w 0x3ec1dd8af11849 0x208c8938845062a 0x2932028c8af11c2 0x43fc40788391daa))) (q (q (w 0x1e72028c051099a 0x211c7be83bb06ce 0x14447188b10a8e 0x3c22028c0211412) (w 0x8474d86071cde 0x1fdc25688d68197 0x14446288cb114a 0x1bd42ed80490196)) (q (w 0x4122028c0211412 0x3be76a914d1d4e 0x238489389552341 0x3bc2de8d550f6a) (w 0xa9c4c440ef81f6 0x3bc45586551172 0x25543ce41379412 0x22c42a391c106d2)))) (q (q (q (w 0xa860108a0911c6 0xa8407781371a6d 0x399a077c0211412 0x3bc0658545221a) (w 0x70401080510556 0xb2c2d785b10dea 0x32543564051807a 0x4de74f890a81df)) (q (w 0x4da155cdd51005 0x3a6c0778e670ca2 0xb443f540ef8dea 0xf6c44c43678dea) (w 0x377c2e18629051a 0x27f416d86e3209a 0x16c4168826513fe 0xf1e02882cb0dea))) (q (q (w 0x16c41e38c9506cd 0xa341b3405180a2 0xa362d8836313fe 0xeac1e3c5b106cd) (w 0x133431144558b62 0x1a468390fb0f76 0x16c40e0826513fa 0x16f43d687df0b5e)) (q (w 0xf450484550696 0x115c16d44558596 0xf1a22ac45504ca 0xa340778455192a) (w 0x4132077c03d0b62 0xb5c16d82a70b86 0x166c69e8986851b 0x5d4146825b1ff2))))))))) (q (q (q (q (q (q (q (q (w 0x14401e86f505a2 0x14616580ef0b62 0x2f046018f6102b1 0xc543d687af0f26) (w 0xd2c5868d370b7a 0x96c7fc86070bda 0x16f222aca090dea 0xd2c5868d370b56)) (q (w 0x413431485c11cfa 0x1a416b82db055a 0x282426684550dc6 0x1d3c2de44558042) (w 0x200407d84ad1eaa 0x412441191271192 0x7040288455115e 0x8401e8a090b5e))) (q (q (w 0x14616580ef0b62 0x3d8a09fc0cb027d 0x205c41783ab0326 0x476445c44558ca2) (w 0x13346aa8c031b96 0x1e4c3da87710caa 0x115e25685bd0f5a 0x22bc48d80fb2279)) (q (w 0x26143d68ac70042 0x115c0ac456f8f5e 0x12b42de856f1aaa 0x115e0108651158e) (w 0x1e5c2b7c59115bd 0x1fd43fc84cd01f6 0x115422b8801101a 0x2b1c01086f505a2)))) (q (q (q (w 0x3ec2b7802288af 0xca448c88c5099a 0x23cc46e881f1156 0x2b1c22b89091106) (w 0x1bd42ed813f00a2 0x8401e8a090b5e 0x8e16580ef0b62 0x1e7415087570715)) (q (w 0x22c447183690a8e 0x399a028c8250042 0x144065813f8ca2 0x16bc37a80231216) (w 0x16c407782cb007a 0x12845b5834a8047 0x3d5437988c88197 0x35545e891272342))) (q (q (w 0x1ed43ab877101f6 0x3be2de87ad0f26 0x1440778455103d 0x28242d78021006e) (w 0x158c065853d0596 0x14601e85b10046 0x2a3c5b584c30abd 0x27fc1c283c68197)) (q (w 0x16c4011856300a2 0xbc48cc4023807a 0x4dc09f805185ee 0x1bd42d882d11d36) (w 0x40aa09fc023007a 0xd841f342a18b62 0x564194c7711b22 0x16f46aa87b501e2))))) (q (q (q (q (w 0x250c49b882f11da 0x3c419488aa8717 0x16f46aa80ef0f6a 0x242448588dd103e) (w 0xd2c150838b0ca2 0xf450485b10b5e 0x4fc01182df0596 0xbc417b86e081df)) (q (w 0x122011c02301de 0xb4466740498412 0x8c04d86f50b62 0x4fe7498eaa81df) (w 0x16c42d781c10092 0x2232024c09b05b2 0x5d40b88275045a 0x84c0ed8efd02ae))) (q (q (w 0xa542d880210b5e 0x151a116c09b05b2 0x9d63cd87b10b72 0x346a150c39b1191) (w 0x9d42a385bd1eda 0x36a43aa879b0f62 0x8474d8ac70542 0xaf473e43298412)) (q (w 0xfbc150438b85b2 0x16bc0e08e9b0652 0x26c16d82510042 0x38411680490412) (w 0xf40118ef501de 0xb2c37a85b105a2 0x1241c5813f0bb6 0x3bc07082d9045a)))) (q (q (q (w 0x1bd416882cb0bb6 0x3bd404d85b1007a 0x103c4e140498046 0x3f740258e410106) (w 0x3aaa041c0e105b6 0x3bc07082d91fba 0x26c77a804903a2 0xf437a85b105a2)) (q (w 0xc0c28540498046 0xe147ad910a81df 0x26a46b5413f85a2 0xb44132809b1dea) (w 0x12401186f50b62 0x1bda024cc0b0047 0x19547b941d18046 0x175c793422d9ece))) (q (q (w 0x96c2f8822d1466 0xc343bb8ad68543 0x1a541a48a328597 0x19fc2668fa085a3) (w 0xdac1f087690fbe 0x2942194cd251462 0xd262369111082a 0x1dbc3d885b9221d)) (q (w 0xe2c1f28a308717 0x164411581510a7a 0xca4313834915ee 0xbdc14482d10b82) (w 0x77c0f382cb050e 0xc3c6c280cf01b6 0x60c6b48d11076a 0xa9c5e682df084a)))))) (q (q (q (q (q (w 0x392a0a8c3a70136 0x54411d823d1616 0x291415389a3059a 0x3d435984250046) (w 0x8b20a8c2a10092 0x46b2115d1ad05ee 0x170c7b382a18f7a 0x19541508f728597)) (q (w 0xf8a150c5c30596 0x54415042cb86d6 0x74405580490042 0x46b43de822c8093) (w 0xb647d1808282a3 0x26c77a80e11fbe 0xbf425f408385f2 0x175433584170826))) (q (q (w 0x19820e8cee50bae 0x390a116c36b0a86 0x194448742a18252 0xfda0e8c1d112a6) (w 0x45a444843298792 0x146450986d08693 0x25f40b687a28717 0x19403781b68737)) (q (w 0xe9e0bf8dae80cb 0x18421e3c1fb11d9 0x193c49943c98d62 0x353428c43e1926e) (w 0x104e10f81b687df 0x2162118c2310ef5 0x7d440c41f383e6 0x27c42b9441790ae)))) (q (q (q (w 0x2292212c16d1606 0x46fa22ac8af0736 0x3ca032c1e700ca 0xf5c0ca44578422) (w 0x5f40bf81d11846 0x6d2236c557043e 0x263403c821f07ae 0x4c40a1846d03a2)) (q (w 0x1e618980090256 0x51410f828907f5 0x4c618980090256 0x1a0a1c1d12059) (w 0x50c5b743fb89de 0x2409581450262 0x2ab419841318626 0x4ac10f813102aa))) (q (q (w 0x74403c83130012 0x87c17683f080f3 0x4c417980108263 0x1e40a0821f07e2) (w 0x74418980090256 0x4ae03590f880f3 0xb6203cc3d700f1 0x19c03681d11e1e)) (q (w 0x87c613406d80f2 0x7442948dde80f3 0x50617d80788263 0x50e20a85a307f5) (w 0x106a0a2c1d10851 0x7444c6415583a2 0x106e0e88a2287f7 0x2e0a214c1d115e5))))) (q (q (q (q (w 0x7445a5446d83a2 0x4e0e880128a8f 0x32008c1d10021 0x744608400d83a2) (w 0x15be0e88c808ac7 0x2cea2d5c1d1113d 0x7444b945d583a2 0x17d60e88c768baf)) (q (w 0x308a2fec1d11909 0x7443f2461183a2 0x18de0e88d748c47 0x374a324c1d11af5) (w 0x744665466b83a2 0x1b4e0e88e348d5b 0x3c3a370c1d11bbd 0x74478d470583a2))) (q (q (w 0x1d7e0e88f328e1f 0x31fa3b5c1d118f9 0x7444ab478383a2 0x1e8e0e88eaa8f0f) (w 0x3ee23d2c1d120b5 0x74468a47ab83a2 0x1f2e0e88cb88f8f 0x361a3e9c1d11ac1)) (q (w 0x74403147e583a2 0x2ee0e880ba80c7 0x362a3f5c1d11e0d 0x7444b7480183a2) (w 0xcde0e88336900b 0x35aa409c1d1169d 0x7446c7481983a2 0x1c4e0e887129053)))) (q (q (q (w 0x337a418c1d118a1 0x7442cd483583a2 0x20ee0e889768b37 0x41ea422c1d11241) (w 0x744229486783a2 0x21e60e88a4088a7 0x34ca446c1d11e4d 0x744245489983a2)) (q (w 0x227e0e890048917 0x402a450c1d11fdd 0x74469448a383a2 0x15f60e8857c916b) (w 0x382a272c1d109c9 0x74469f48bd83a2 0x23460e88f3e919f 0x468a46bc1d12331))) (q (q (w 0x7442c348e783a2 0x23be0e891a88b0f 0x3a5a481c1d12391 0x744667490f83a2) (w 0x11360e8844c9237 0x17220f8c1d103e1 0x7444df45c983a2 0xf0e0e883c29243)) (q (w 0x30229bc1d10a6d 0x74486340c183a2 0x9360e8824c927b 0x1112198c1d10661) (w 0x74438c444583a2 0x1f560e887d48e33 0x117a421c1d11085 0x7442af445f83a2))))))) (q (q (q (q (q (q (w 0x32e0e880ca8abf 0x471a028c1d100a1 0x39d437041d181f6 0x854227895387f2) (w 0x255634e8696842b 0x4f2245c48b0b8d 0x255e23c813b193a 0x3a24b5cf4910d9)) (q (w 0x26ea074c21f0a52 0x1ad46464027804e 0x25ce32a88f292df 0x23e24bbc9dd0155) (w 0x44e409849878a86 0x7d446d881d05f6 0x2ce2098c1e703f6 0x1bd43058d651e3a))) (q (q (w 0x18e417b87869313 0x23fc027844d131b 0x269c83749b192e6 0x230a4ddd095054e) (w 0x16cc05489bb084a 0x23fc20083ff0ad2 0x26c41da81c112e6 0x34740428800884b)) (q (w 0x23dc2d688f5122e 0x10041fe8131084a 0x109647c897311fe 0xbf45bf8adb1185) (w 0x22c3ce87fb0e66 0x41c68e8721010a 0x23da4d8c40107fa 0x26c447a85ad1b42)))) (q (q (q (w 0x23fc212883f03de 0x277447c88f312e6 0x7bc4d888f5084b 0x23e44b988ff107e) (w 0xb7c1da844c9363 0x26ee1b583e70596 0xed430880a30d99 0x19b422680910bfe)) (q (w 0x100c57440a38c72 0x1114461866d8802 0x2b6c46189ad11ee 0x1ccc3e487fb05fa) (w 0x1e743ca80850116 0x23d408387211a3a 0x23e44d88131084a 0x25cc47f840107fa))) (q (q (w 0x16bc272413191e6 0x23fc2e286ab084b 0x1b36098885b12e6 0x1acc673819311ad) (w 0x207447c8543120a 0x145c390853d01f6 0x1f343cd840107fa 0x23d20c9c6cd0cda)) (q (w 0x4c442d81931da6 0x20fc10388f88327 0x23dc3b88bff1376 0xff428b834d0f3a) (w 0x31d4482840107fe 0x277405588db11ea 0x4c442d86cd0046 0x25cc47f81931186))))) (q (q (q (q (w 0x1f6c588434d8b22 0x145c1a6879315c6 0x2ac46d836b130e 0x31d4482840107fa) (w 0x1b3401189dd11ea 0x64c461813110b6 0x236a098c97311fe 0x19c416f82fb07ce)) (q (w 0x16f436884a10bfe 0x1e4c3b887ad0fb6 0xff42a185170f3a 0x195c47e41938802) (w 0x19b632b88f2869b 0x4c609886cd91fa 0x247a390c65311fd 0x187a3cac40107fa))) (q (q (w 0x153c70b9029111a 0x187e2e286b9054e 0x1f36480865111e5 0x327c47f41318262) (w 0x1bc32b865511fa 0x11a432a88fe80df 0x23cc638806f1292 0x381c23285d480df)) (q (w 0x4c445487cd0d7a 0x1fac058491f9342 0xac23e84830ff6 0x23cc2378d8d0b96) (w 0x4a42e3853d0a76 0x1af47598bfb14d2 0x1bc47c81311152 0x55c4d087cd10b6)))) (q (q (q (w 0x247c05484e10b12 0x329423e8d4a8163 0x2b74541846f0a76 0x247c05887670242) (w 0x4c445486bd1342 0x1bc27080a90f9a 0x1d7c2d181908163 0x2c7c0948783137a)) (q (w 0x4c445486bd0ece 0x2c403784e10152 0x4842d0875e80df 0x22a435e80b100de) (w 0x1be27080a90262 0x1e0c5218bfb0d99 0x2a4270806f024e 0x1cf2037c1311152))) (q (q (w 0x2c609888a90b5e 0x1fca094c5af188d 0x17144ea41918c7a 0x22a4479834d0d7a) (w 0x23fa1a6c7cd0262 0x1b321a6c34d12e6 0x1f340c9836103e2 0x216c03788f503f6)) (q (w 0xc4c46d88f90162 0x2412037c1311152 0x2952037c06f069a 0x20fc79088291e4a) (w 0x22a435e85910b2e 0x2c603788f70262 0x22a20c9c2f705b5 0x425a1a6c1311816)))))) (q (q (q (q (q (w 0x1af432a88ff0b8a 0x23cc03781311152 0x1f441ba825288df 0x1f6c2f383330da2) (w 0x1e543cc87930e12 0xc20183fd0a86 0x22a418988db0812 0xffc62b42538262)) (q (w 0x32ac40e43338802 0x4c4454853d0a8a 0x2c419984ce86eb 0x184c0aa83750c2a) (w 0x17fc12989050d4e 0x21fc47d840707fa 0x23dc20280050006 0xe23788fd00de))) (q (q (w 0x17542e38b571611 0x16da002ca630d4e 0x1c8447e40b18b22 0x94c4c68e2284a7) (w 0x1af400180051c2a 0x23e447a846f00de 0x43fa001c1311152 0x20fc4618375040e)) (q (w 0x171c554877723be 0x2c2437584850c22 0xc4c46d840118f6 0x11bc03788f70d7a) (w 0x22a439e88f911ea 0x191420a840f0262 0x2aa477540058006 0x38548ef882904a6)))) (q (q (q (w 0xc32280050d4e 0x11bc03786bd0e7a 0x1cf2001c1311152 0x4c445480030152) (w 0x8c1a640038f9a 0xe33688fd0006 0x2074002c3871b21 0x1e540788545120a)) (q (w 0xff447a91090a2e 0x1be09888a90802 0x1622129c3bb2249 0x188a199c46508da) (w 0x25cc47f86910c16 0x4c445486cd04ca 0xd3445a8e22869b 0x25cc47f86511202))) (q (q (w 0x2b940e4434d91e6 0xdd63b8873307ce 0xff616f808514f5 0x1d9c154806914e6) (w 0x1e740378e330242 0x3d04078836106ea 0x216c0fd834d0ffe 0x23e418988db0006)) (q (w 0x1b3409888a904ca 0x8da001c97311fe 0x98c7e48c6f031a 0x48605588e280df) (w 0x22ec45b84451171 0x22ac32886570caa 0x88c05041318626 0xb1c234826707ee))))) (q (q (q (q (w 0x1d4c64f82d705b2 0x2a4c176829d0df6 0xb1e18985af0492 0xd36046816b038d) (w 0xffe042891b223d 0x21f20c9c25b0325 0x10067a78fff1fca 0x16ca201c8050cdd)) (q (w 0x25d41f144058152 0x26040e34407838a 0x11be09688d48813 0xd741f2834f1725) (w 0x1cac1b0876906b2 0x21416f81c70812 0x45c15389a305ae 0x9e21a7c6c104ca))) (q (q (w 0xd6636886cf0d42 0x342423686090bf5 0x1afc5d6842d18b2 0x11f626c815488db) (w 0x120e7118eb11509 0x2062267c0851b25 0x1d7a26ccbc71c36 0x31d480045178d6a)) (q (w 0x79c6438bde8a77 0x3840098d928b43 0x21481b90c51fbe 0x22540e48dc91016) (w 0xb5a2f3c651038a 0xd8412883f3225a 0x1d743838f55068a 0xe642f3872d0e5e)))) (q (q (q (w 0xc4c32888bb062a 0x87c4d582268c13 0x25bc6438887126e 0x41c07b8363105e) (w 0x184e18986511176 0x1604128875913f5 0x1c1c7b2862f0f16 0x19d42028cd70152)) (q (w 0x184c2f386090e5e 0x19444a188bb0b42 0x28ac88b83990626 0xb6418789e48b43) (w 0x842c0829d13f6 0x335c054862f1ee6 0x22ac88b8675080a 0x94404289d68bcf))) (q (q (w 0x182614e86e305b2 0x184e38983d707e5 0x5b47b886092181 0xc543ec8dc70c26) (w 0x445c2d088ab0bce 0x168637a83990626 0x7122f3c249129d 0xaa45fb461396be)) (q (w 0x3f3412c861b1b26 0x2a437a82db15fa 0x75c72c461b8492 0x75c4bc82368c8b) (w 0x2b6c52282a7013e 0x1bd412b90988cdb 0x1bac07383da8d9b 0x74c31f82450296)))))))) (q (q (q (q (q (q (w 0x1354336803903b2 0xa14758842f0bfa 0x31242ae82910516 0x335c5258acf0d4e) (w 0x1b3412480a90dea 0x122c8e84039871e 0x31242ad8b090516 0x2a437a8acf0d4e)) (q (w 0xe62028039071e 0xe1412f8c990bf5 0x312212fc60f0dea 0x12fa142c6191c5e) (w 0x16ac67785b31dea 0x3b140d885610a12 0xa0437a86a7159e 0x6c60548039050a))) (q (q (w 0x2a437a8b571b69 0xa140d885c6850b 0x445a0d8c6f5159e 0x3b140d885d5119e) (w 0xe405486f5159e 0x6c62e28afe8073 0x2eea148c20f2045 0x10be00185950b26)) (q (w 0x20a2245c09f0c89 0x2a437a8e170d2a 0x15860ff87e68a13 0x257a2d5c9ab1285) (w 0x186648a80230cae 0x19161d78e1b0c45 0x1b362e290470f49 0x171c22886ad0c85)))) (q (q (q (w 0x312451d89cb117a 0x11463538bcf0aea 0x19ba321c0231961 0x1ab61788d43057a) (w 0x179a371c02320d9 0x11ac0dd46eb8aee 0x8440b98afb00e6 0xa6c03b8405013a)) (q (w 0x1de865892280e7 0xc7c0aa86a90d2d 0x8dc5428c391296 0x11942c0826504c6) (w 0x373434882f1212a 0x92437a89c70322 0x32c36e429b8c7a 0x280476f82df06c2))) (q (q (w 0x41b44a18b690c0e 0x22c2d686f50ca2 0x5745f6872b0ed2 0x16bc43188471196) (w 0x3dea065c90b1006 0x293c5f185c5189e 0x27fc4588f5d020e 0x211c465815d06c6)) (q (w 0x1cac3b485af10c6 0x242c3288943122e 0x11ae8e085ad20da 0x22c47bd8d19058d) (w 0xd843f38edf006a 0x232c2d7886306c6 0x19444a18917108e 0x47042d6906d1216))))) (q (q (q (q (w 0xb7c17d8a00858f 0x19444a182c708d6 0x2fb439587690116 0x218c42388cb02ba) (w 0x200c065890b0b5e 0x2dea065c5af03d6 0x195c4b18a8b0a86 0x2c1454b8842858f)) (q (w 0x202a235c5ad0dea 0x18f63288dc90b96 0x18f4354c6512265 0x446c1b9463d9456) (w 0x1be44558313022e 0x21c08380ff0ee2 0x2dec5cc87b50112 0x246448a8543168a))) (q (q (w 0x220c4628dc70ffa 0x28ac88b863d121a 0x16bc0f585ad06c6 0x226001834b0196) (w 0x1e1c35784c3154d 0x2b8c22289170dde 0x16b432a85d31e5a 0x1644163863d8cb6)) (q (w 0x5742568d390b96 0x21c4428880d06fe 0x7ac2d6836311b2 0x1c2604480cb0b5e) (w 0xb7c17d8d9510b1 0x18e41d48ad08e43 0x21ac3acc7370e42 0x22442b88330fe2)))) (q (q (q (w 0x7ac2de87b50ee2 0x16b41b185430b5e 0x3a343ff47678196 0x99414d8ba50f0f) (w 0x1e1a3cac839109a 0x229448b82650536 0x3c43ca8a8117ea 0x16bc0458895058e)) (q (w 0xb1e32a85ad06c6 0x45c07883bb0655 0x1fd4847815d0f0f 0xb1c3fb87ef100e) (w 0x195432b8767154a 0x7ac2de87b50e66 0x32c2a180890b5e 0xb1e2d683630e12))) (q (q (w 0x2e6c50887870fe9 0x57432b8495100e 0x3b5425687f70fe2 0x1c242a182c70ecf) (w 0x16bc0f585ad06c6 0x3f9c51e42c78196 0x2fe438587b11502 0x22ac18988dd2236)) (q (w 0x3c4083810501fe 0x24342d683630dea 0x23142b490491106 0xc2d78dc71082) (w 0x1e1e4e78f728e13 0xe7a3cace151f02 0x135c3768677076a 0x109c13d80010d3a)))))) (q (q (q (q (w 0x1e3c3c087950bb6 0x1de420687390f7e 0x146451e85910b32 0x1d744c28a0d0f5a) (w 0x2844396872f0e56 0x12c42598709038a 0x22432d81eb0942 0x23142b49049121a)) (q (w 0x1ff42d78dc71082 0x32c16389190a86 0x600185ad06c6 0xc4c46e911b17f1) (w 0x1ec407881071156 0x150c00085bd1732 0x41244628dc71232 0xd8c2b486f5058e))) (q (q (w 0x32c2d781eb0b5a 0xc3c12988dc8003 0x3c4455835b0626 0x1ccc386908f1772) (w 0x109e8da85bc858f 0x164402e8cfb0bf9 0x109c25091b50b72 0x99c67e8236884f)) (q (w 0x15dc7da82d705b2 0x46b4384c29d0c82 0x25c429e8ce71ee6 0x109c1a589150b7a) (w 0x21046e382c70f6a 0xd8c2b49049118a 0x32c2d781eb0b5a 0x1c2483242c78002)))) (w 0x445c8bc865119ce 0xd2c2de853d0b5e 0x213c5af03d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961629050354466737561744),(1,67),(2,1121523313090437270),(3,121510666362994),(6,11544100999),(8,11544101003),(9,11544101011),(10,657604719695413264),(16,14362787926),(17,127008559587443),(19,842259996099223582),(23,15791448857819310727199),(26,129208119910464),(27,14564114486),(28,1121518917392867442),(30,1040454120140644467),(34,121506236358689),(36,8523359635189951357043),(37,435805674616520401644369838214),(38,132506654941329),(39,16174653495),(40,1121531563320598705),(42,132503634911401),(45,11843327642267988451354),(46,136905372663886),(47,986406526094942232),(49,8892317018168329642123),(50,66498410321676530493775905),(52,11812520075),(54,7121154867514808877195),(55,8670987648568349089959),(56,8486502173637977514081),(57,579423344043561109424111181938),(59,1035945572240769113),(60,106114684526745),(64,132505983500321),(65,581901641051375349851271397521),(68,74962256257685515326947472),(72,132506923376816),(81,596758129821416697577467207712),(84,14967038066),(85,14362878139),(88,1585388571379564624),(93,103366643744922),(94,708186330525489717430808944659),(96,132506923311292),(98,282270278373146871828672757766),(99,2028471242300489109506482273075206),(100,916177787583101432530488442964),(101,8228234247457905705056),(111,102814874386546),(112,127005405356167),(113,93702598165047054264844328),(116,869281600038445086),(119,616566985868110791848290877585),(121,999887088878067851),(122,135801901146166),(139,15503646784),(144,117660294316096),(146,36225824081104818727260977578952966177),(148,1058466873409265803),(149,13624541323),(150,131953946189936),(152,120409476186166),(154,1085469776657129530),(155,117657945448526),(156,6346436651865055436833),(159,75264709109544105308250284),(160,132504104444057),(161,8154429270511741804690),(162,132506923581645),(163,537328847096122236276697055372),(168,1053969321566060716),(170,14228750536),(172,8855256894083166822423),(173,1098993770350174322),(183,1825580289944514897476308764278790),(192,255044967790932804960025493521),(197,14429937823),(200,132506923385005),(201,132506654679182),(202,4462669911486872350414054800654482),(203,3383607),(205,4462669911486872350414054800588938),(209,128655746646049),(210,869282699617181726),(212,12214255649),(215,60147638590542702428028950),(216,9187537021627878678642),(217,69521130658506892114133023),(229,26297162157915291007500302),(230,819734300642762767),(232,11437526309087280939033),(244,16644915320),(245,86871888756769),(246,8855148809891133005857),(248,132506654802103),(249,5030619471559233061865463296565312),(251,29319845682366284872990737),(260,105563586494497),(266,72846414577304898322555037),(272,106115489833105),(275,29319845736435318991872026),(277,15704924332),(278,36574175444400187866800160),(280,5829828732011913723937),(281,11806461178465904492561),(282,1085490118025093273),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(289,1000285777286429109445917474850),(290,92918531571846),(291,95117554827398),(293,9187564038826791084185),(294,4482917660280064795871778228568211),(295,194620672491619),(297,11584848044704326213661),(298,1324114368224616454),(302,7932924208294927843466),(303,9187519002831188582569),(304,9076843046386672148615),(308,8523413698177427456135),(309,1035927981128999046),(311,1324114368828596230),(314,71284273369143989987072704177043333152),(315,239478555724302879372056982676053456799775627191435274),(316,277330306866150144393750085666),(317,931039717331005828323848421448),(319,1107986125526737046),(322,9187496484833320444018),(326,69823694294474845706305651),(328,34155733486830477442940945),(329,8892371075658583056529),(331,13282160193960348811304),(333,1085496717779329197),(335,1121499123901980838),(336,9076766460451847463027),(341,684626314170916880),(342,1053944578930204810),(346,117570471175457090184601610),(349,131952939434063),(350,15906201768),(354,240186967199484584104573526038),(355,67405694955175164140191822),(357,11806461178467179749408),(358,127005002817671),(360,581900130964237184316147572883),(362,8855405529915917942896),(389,85772107784223),(392,11585073224685896048666),(393,1581239),(396,11289920815357093109778),(398,102816619585650),(399,100617327632498),(400,102816350888050),(401,869281600038436897),(402,102266796662899),(403,100067571810419),(404,869297544232173725),(405,571983612040409045366091284506),(408,869296444452053131),(409,4766915968734585979564082393727114),(410,132506923385019),(411,1004403333761679510),(414,136903963148402),(419,616563963369134864528970277043),(420,7084261373319203307553),(421,16107307089),(422,10551947481160811274251),(423,71032915140395255606796314),(424,58034933307062961994530849),(425,1085487918330298423),(427,1080950779504238625),(428,511804786755282129721090455014657052999714),(429,1121496924475826326),(431,842273745968218226),(433,14362820694),(434,123617129618052973334986786),(435,69823694294472646683066483),(440,11806208973589042167833),(441,7870367244415686452791706793541649),(442,130872344585080843985477654),(445,2434136759790973803798492227059736),(446,986392234793762971),(447,1116971880478400527),(448,8523413693229826498733),(453,36573843362474465589395478),(461,27506087995559712257204246),(464,326702977488978606511650112342177929117722),(467,999919527356768395),(468,1117025213437550707),(469,1085494518151979123),(478,136903291977842),(480,616563961856321681208038318158),(481,869282699684290705),(482,34155069282441684479819793),(483,8855301908088200896543),(484,136903963377778),(487,8892389116448660439212),(495,824242854582894678),(496,131956832157786),(500,122610244919483),(501,579412155650027063224675123222),(503,240186967199498103152007438358),(509,119311441690777),(510,53500243579517186164908054),(511,11409694735),(512,67102467362582377184501824),(513,1085497266796888209),(514,122610177523826),(515,19647258430245742634549270),(516,19647110820264355939172366),(517,277328793864097631546246447120),(518,14794739153262386675778),(521,66498041229166870657138828),(523,6862900447730471485473),(524,120410953392282),(525,14832853192),(528,9150449853955188408377),(530,1085496717980983455),(531,58491082728806232225505670994932277327),(532,67103316034431699526033555),(535,289712427268423716297037643828),(540,29319661214943689786515481),(544,968361341596418201),(546,1085496718316494962),(547,9076847545038497456278),(549,8191340775256961974386),(550,132506923270320),(551,1085473624679514269),(552,75264118777704949516443762),(553,66800678634040638034854036),(554,4422025862299828705672540457263126),(555,999886538988003467),(558,132506922918027),(559,1085494515064889479),(560,716157013416132753),(561,64986847074673984699244608),(565,571995703844800877012016373875),(566,4888632709881555368296136372732039),(567,131953677172794),(569,968376734893449369),(571,39881261968737745529168045335988387865),(573,2398346975798534291481),(574,986406530055766216),(575,100616723685511),(576,4807480787639140784653320109416470),(577,74962293209729256947843214),(581,71032619992476889564397682),(582,284755528881373903497284149274),(594,132506923434129),(595,7084207329024163233825),(599,874021033058849703535061688342),(602,64985629571546872262434840),(603,2765589162746997141186881557770097843444834336),(604,72845344589573134576918664),(606,9003069574842999734472),(608,963870386419859479),(609,14295900304),(615,80273610948623),(617,1085496717980950733),(618,869291496448450713),(619,12470512453668838203410),(620,129205166882958),(621,118211795902578),(624,120410953375858),(626,132506923581658),(627,120410684416114),(628,981902380739747955),(629,581901642158441217897450758258),(630,8671010166015588909170),(631,981901281160478835),(632,1292580927314640918),(633,1010270902122921207444747485234),(636,11806758473767282212896),(637,57124143269711187126960142),(638,16617236399593237087901235419493253126),(640,4990042282019808936601927029932147),(644,8670987650769452753010),(645,75264524642103368145567896),(648,1040451375052095567),(649,38385353024359318906159556224825245729),(651,75263823620793122409775254),(655,529893348768457662137108791310),(656,132506923516072),(657,616568497062355380919139238057),(658,67103537422388229118845078),(659,1053962171182604319),(660,106114483200153),(661,58034195383254618657792033),(663,981886983951990811),(667,539800194699025152093338149009),(669,72544072572544486902464569),(671,123314123386405015691821122),(675,127005069992082),(679,1121525515335155826),(682,136904701427881),(687,72846304004942242701181104),(688,11806208973589243469849),(689,1121526064285843656),(690,7626485626920758319577906935300162),(691,968361341193633888),(695,136903762043084),(698,1099002568859426930),(699,1058468522676854957),(701,1080966725510234145),(702,135255635443881),(703,1108009763550158962),(707,9150670557824788332686),(709,67103463626397585247453299),(717,851283145722757277),(719,66196547657538609962229900),(720,338961119060046693538536814365040917602326),(723,7932816110357253455905),(725,1080983767806247005),(735,1058472920656183410),(737,15705333875),(738,129208120270962),(739,15705358563),(740,11879456907),(741,3579064710499651502097),(745,136355146047575),(746,132506923507916),(747,14832836817),(748,134702188298408),(752,98531328466168114862940166),(753,14362001441),(754,4464575984432851640345),(755,1058472368484516013),(761,1080949679992610849),(762,121510733349021),(763,16107405340),(764,8892371083906531066025),(766,136903761952921),(768,15705293015),(769,39881261889498400266438196853694193696),(770,1116998271308333089),(772,21468381337935498610586276521025255709665195712534),(774,7084369466306188484638),(776,14832697501),(777,18136064199188913963876374),(779,859166961513258265664530341919),(780,1080986516786667632),(781,37056652398461499293003161629575200882),(782,1116998823077740696),(783,8855495628299160698994),(785,12013895848),(786,132503030825038),(789,55616823422429918951276679),(791,129207784521896),(794,8228112634874803667008),(795,999919527893991578),(798,337600155664732782546396386587637472485455),(801,8523413693229624975475),(802,846779545558401166),(804,8523382168583801094294),(805,1080994218401956012),(812,1819515829223211086),(815,67103315809226975588991072),(816,36574175444400737622622240),(817,83567246057496),(818,1121523315976691826),(819,477898054135939990069863104652),(820,8892393622248183169194),(821,12953460871),(822,71032619992486236486975602),(826,16107987058),(828,4868238865723254535751849076211744),(830,117110606110834),(832,135806129561714),(833,68312389427989571186147442),(834,1117025211356913779),(835,134705409843314),(836,65289927079803932852248712),(837,96723215973969593341706272),(838,135804921471090),(839,36574286124867380379582496),(840,132506923147430),(841,1108019663920054386),(842,1058470171877269673),(843,1108019662846050418),(844,999886538786676871),(845,1108009767241400434),(847,13872496542212319518776),(849,132506923434160),(850,9076798001594171072659),(851,16712114290),(852,1117024663345242191),(853,15503966322),(854,1085481871016788110),(855,136355885252723),(856,16712130674),(860,16577781874),(861,16577650802),(862,16577388658),(866,9150697576126098096243),(870,71032915302525951100051570),(873,1121502422503882887),(874,75264709154589449376825459),(875,1121518915044114601),(879,8671010166015790235762),(880,11812569256),(881,122606217748576),(884,8670956103025092583478),(885,8671005665168029302957),(889,11806974655895244832800),(892,14351864145614343323654),(893,1035927981665894568),(894,14499438098204019736582),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,12953460878),(899,3449143),(901,3514655),(902,3547451),(903,869298644482130088),(904,9187564022331163779168),(905,1121502422503915692),(908,1121528814138777714),(910,3514649),(911,3547417),(912,792354469454134160615127883793),(913,1049465169229775018),(914,3416349),(915,1121528813870227601),(916,1108019663919267923),(917,3383583),(920,1116998272918749241),(921,3547423),(922,14499591230488700059682),(923,10604134430),(925,3187043),(926,14899667058),(927,3186983),(932,9076843046387410714833),(933,3186995),(934,131951999467550),(935,2892087),(937,1062978720179241074),(939,3547447),(940,435602640615313178118214660011045631008785),(941,3383611),(942,3416379),(943,74357129256082150528745622),(945,13872496542762679066649),(946,12618117929805699014681),(947,30907755908997488174549985137091272736),(949,1121526064285810802),(952,3547457),(953,3187015),(954,71636972158769917806723212),(955,124807254859944),(956,14942313105852063088706),(957,711649014735487006),(958,1020135437826175645975857856537),(959,12618009843414642122777),(961,986406526230118514),(962,9150449851753615007760),(963,1085496716772606030),(964,134156190752941),(965,74357608916463510541615218),(966,3187027),(969,3383639),(971,284755528881373903497283764246),(973,3514711),(975,1080944184179867760),(976,3383643),(977,11544125608),(978,1058468519522664607),(979,3514715),(980,127008224493664),(981,1004403884255707304),(984,3514721),(985,1116972981198831736),(987,1053922586415644778),(989,13651613032275862511698),(990,1085494518957654185),(993,3579060201952221806617),(994,4503160445828341693450072576114827),(995,1004397286179201138),(996,3416435),(997,8191340768109532520602),(1001,1121517266447695986),(1002,15637774478),(1003,16711925975),(1004,3914940843157395123115444261830678),(1006,36574286124867380446691360),(1007,3383667),(1010,8080642278820318175346),(1011,11806208973589243494429),(1012,864778549428609057),(1023,127005875388566),(1024,132506923106446),(1026,132505379938449),(1033,4482848325663525781442146834940040),(1034,45944568216195854193926161),(1036,11544101006),(1043,8523400162088167030927),(1044,9076779986643154436210),(1048,12550660235),(1050,986400482003247251),(1051,4464634531228745654297),(1053,8523400165387574386835),(1058,106115489947808),(1060,130303940427918),(1065,15532703502249109282872),(1075,11879669928),(1079,1058472916629209118),(1082,11806208973589243486237),(1084,1121528814138654798),(1086,864771402066083904),(1088,29319808829440772280672285),(1090,80273610948686),(1091,8855419042361449373723),(1092,105563720712225),(1094,11544101031),(1096,80273610948704),(1097,1400651923061030938),(1098,10551893412126692392977),(1100,1085468127524110502),(1102,8855279414832968810608),(1103,869296444452053127),(1104,1004403333761540246),(1105,1085495067773821104),(1110,1121528813870317752),(1114,16174702769),(1123,539806541522675632447970295863),(1127,1058472920589369458),(1128,869297544232173721),(1131,9187586566722344550568),(1139,869298643206906003),(1140,842271545871089778),(1143,1107986125526753430),(1153,9003096604687772131504),(1159,9150670557277448773747),(1163,1085496718316454057),(1165,11879456910),(1168,8523382168580378509459),(1172,129206173704365),(1176,74357129242571347149774963),(1182,64987289796530653948436616),(1186,9187559541273403990130),(1189,15436898419),(1193,8633945523490546614432),(1194,1108000969000394866),(1195,209530010150096005081521412084636491548285924710367238),(1197,136351992373368),(1200,240186966904300631986192728086),(1203,8670956108524597166144),(1205,131956831666206),(1210,2629919),(1211,127008492757179),(1212,842266599142613106),(1213,1117024659184681049),(1214,10551947470165694996502),(1215,1950155949793017888),(1217,1072112597870639041122626953241),(1218,3449209),(1220,8892389116448995672233),(1221,1058473471284658290),(1223,26599578134303431016497166),(1224,36574286124865180886564896),(1225,12986944725439260139551),(1226,2892063),(1227,105565398114368),(1228,1017928977057505394),(1229,1085497268072161425),(1230,594245071879327059109264850984),(1231,1121528813870227632),(1233,129205166981262),(1234,8892389110400876626034),(1235,132506654687401),(1236,74357461265927187211624563),(1237,8855419025868775497821),(1238,86441553801713007995387935),(1239,8855301932278463569979),(1241,9076798001593365766279),(1242,16108044518),(1243,10551947470165694996494),(1244,86441775180659589822799886),(1245,96722957958226299228446752),(1248,11437526296992653131814),(1251,132506923147403),(1252,10551974489564368805902),(1253,16375980203),(1254,2629947),(1255,132506923434153),(1256,128653061644312),(1260,19647258394216945615552526),(1262,15503966423),(1263,968361891486441614),(1264,963850593868234838),(1265,72845455256526777952116878),(1266,38386042755045811436402874698680238111),(1267,2892097),(1268,1445708812874547232),(1269,106114483224721),(1271,8117436675131752743052),(1273,2580767),(1274,29319845686888028321480733),(1275,1116992773347090489),(1276,120959232483488),(1278,127005875372202),(1279,127005942538416),(1280,475425195966071847431755145230),(1281,284752808613717738307371589654),(1282,11843354666614263267366),(1283,284752808613717738307371589657),(1284,105563317993505),(1285,134155653832872),(1286,3449175),(1287,299616249482075199291347124249),(1288,26599578080260235488083990),(1290,36572035410387666330664985),(1291,9150287688076464742427),(1292,819735405792378934),(1293,106114483224733),(1294,12953428128),(1295,126456051654710),(1296,129207784259659),(1298,1117010367546597430),(1299,131957100593242),(1300,14315123807345938333762),(1301,16107421726),(1303,12885827648),(1304,16107700288),(1306,36574249186331140179812377),(1307,999886538988003475),(1308,8191196629828960985235),(1309,136903694680178),(1310,12987052816778924843040),(1311,1117021912754765944),(1313,8080642278820653785222),(1316,7932852140254388469906),(1317,1058472368484376715),(1319,132504104698040),(1320,1117022464725647475),(1321,105563317084184),(1323,986406526632845459),(1327,131951596527640),(1328,12765664863547799822362),(1329,136904768684146),(1330,1085494518957400233),(1331,1108018014988058793),(1333,132504104575136),(1334,26599578080260235488075790),(1335,131957100101662),(1336,2880342351894699334834249099640858),(1337,127005875323022),(1338,15436333086),(1339,15704768542),(1340,15436611648),(1342,136904835317790),(1343,15436791894),(1344,10551803340134145040398),(1345,1035948325248360595),(1346,9150670557827942449320),(1347,1040432681274564761),(1348,12987016787981636984849),(1349,8486340030308973068315),(1351,132505715417264),(1354,8191070527389791625366),(1355,9076635854412983902323),(1356,67103463635411935287623830),(1358,8634076146023963771018),(1359,2332704912893443004169322554933270),(1361,65289669010057027776749704),(1362,106690950599804599530684447),(1364,8892389114249972474025),(1365,1121528813870252205),(1368,129757070663794),(1369,69823657419017042332819571),(1370,1053967119858139305),(1371,55616491363022193669849224),(1372,455612715245090992391564951686),(1373,135797739929686),(1374,9150639008432972570679),(1375,828762947891413043),(1376,986375739971518560),(1377,1053944578527314058),(1379,1116998272919207993),(1380,19647258443765338347929626),(1381,990912328639144095),(1382,129207784136843),(1384,1085497266260017296),(1385,8523233532200489115763),(1386,792356587177400500631468638240),(1387,132506923581610),(1388,9529810983),(1389,129205167063182),(1390,1017933924591100018),(1392,34758831188952601950732314),(1393,134156593750236),(1395,65289410557456870878118033),(1397,16712130787),(1398,11843327641718031310870),(1402,14765490293),(1403,8191345281055680061587),(1404,132506721820814),(1406,11409891470),(1408,1053944578527420558),(1409,11585073225236054728730),(1411,9187564045425672847533),(1414,16107651130),(1415,1116998272918601785),(1417,9113412235774139252814),(1418,1693481561116835896),(1419,134155184119995),(1420,1396207697464320022),(1421,8191322730618527293575),(1424,119860794843279),(1425,9150670557827942711496),(1426,1116998273120706712),(1427,13872496542762007986201),(1428,96723068665775011412770848),(1429,9187586552975899041952),(1430,129203757637771),(1432,8191075032088930558091),(1433,66498484113164672034906260),(1435,842273747041992818),(1436,1108013067185963177),(1438,1950091627960090650),(1439,1085494517749383337),(1443,1058467972921270426),(1444,67103500276667713489895563),(1448,3579078226246335963158),(1449,999919527894032538),(1450,10551929440923711389721),(1453,2028466290842674116885172300431366),(1454,1108012515953549478),(1456,8634076146574324023500),(1457,16926990841650492131688462),(1459,8670992143371883397274),(1460,16712081601),(1461,1121528813870252208),(1462,29319698144468883111936022),(1463,869298094524833945),(1464,122058005798966),(1465,132505111232617),(1467,106114483200145),(1468,1292586425275514912),(1469,29319698112917294823981070),(1470,74962403881174953736159346),(1471,10551803340134145040406),(1472,74355800919345115539062899),(1474,29319845736440270149648410),(1475,129207784661197),(1476,999886538719543441),(1477,132502762283147),(1478,986376289995956359),(1482,16926990841650492131721238),(1484,29319698112917294823981078),(1485,26599578080272879938953242),(1486,8670956105778502656114),(1487,16644964472),(1488,12987052816778052313120),(1489,869295894494912657),(1491,106115221397657),(1492,11812429963),(1493,16711925874),(1494,9076798002144061571207),(1495,8892393599154747941024),(1497,74357424408491479600349393),(1498,8670960620924479029388),(1500,10551929453568162258970),(1502,8043618172539877081231),(1503,4503237210804313755287719671758870),(1506,103366643654795),(1507,129205167005838),(1509,8191223650876633850006),(1511,136903963025522),(1513,12765561280205473407007),(1514,36574286156395326617550880),(1515,1085496716571312273),(1516,8670969634171383144587),(1517,11437373169657520209951),(1518,842273196212314227),(1519,9187347830307059146785),(1523,4990032377591656442090800385245238),(1524,102815948218507),(1525,999887088878010507),(1526,10551893412126692425745),(1527,1117021912754921587),(1528,596758433233301074223644999712),(1529,26296202859679909463449626),(1530,15704997946),(1532,8681480432176133911903036615426074),(1534,12986944724889504055321),(1536,284744042757759830836367278102),(1537,12618009843415447429145),(1538,96768433021074),(1540,1085496717980942540),(1541,15503966391),(1542,8855121781696299016225),(1543,710650428004830577800832614425),(1546,66498742295524109997809816),(1549,8670951602177935810675),(1550,128658296782878),(1552,131957100298294),(1556,1040455772025577638),(1558,1085494518957662409),(1559,12214657078),(1562,65893393987035604224016527),(1565,2398324455051618361358),(1566,1035920833631797281),(1567,9150666053125984845939),(1568,1085473625417687185),(1569,9076843046386672410790),(1570,299610809352780439751368302624),(1572,136904768422002),(1573,1819510327235371014),(1574,70427898747188300177637512),(1577,1103503417291456666),(1580,8523395679932774531207),(1581,6899902032168378056819),(1582,74357830295411194901184713),(1583,1058472918575620231),(1585,1121502420826005649),(1586,127008761233591),(1587,1855518784363036704),(1588,74357129089431368774181011),(1589,56826413324833400558870668),(1590,74357276780479199505956978),(1593,15237447501882203758617),(1594,16711999710),(1596,1085473625417654417),(1601,9076843046387410739414),(1605,83569393803297),(1607,846779546498056307),(1608,3579060207452397232153),(1609,129207381631133),(1611,12618117929806504124441),(1613,1004388484850630684),(1616,16376365229),(1617,129205167063197),(1619,1932097572362125344),(1622,7084346948309662572577),(1623,8670992131822111735862),(1626,1121528813870096557),(1629,1117025214511390934),(1630,7932964730244871307328),(1632,1004420377198420115),(1634,93696068076206599713513494),(1635,10551929453568162258958),(1636,7932964726946336424000),(1638,9187586558474799693938),(1642,1085497268072095913),(1644,100067102228534),(1645,1693488162481840216),(1646,12987052816778589241376),(1648,70125925533155687133732935),(1649,1108012515215155369),(1650,9003029044094077157490),(1651,1121523315305160857),(1652,581901642158423201848801411186),(1653,12618090910408166268950),(1654,12618090910408166268998),(1656,8191178615430451511443),(1657,16926990841650492131713038),(1659,58337496888945382551404692),(1662,86871284777103),(1663,16711925943),(1664,8191178615430451503246),(1665,111611974123661),(1667,74962256293718163120111782),(1669,9150670557277515841651),(1670,15704965174),(1672,129205167079578),(1673,8892330530616881914001),(1675,106114013339790),(1676,284752505349182113926925770781),(1677,1053962170041901149),(1679,132505849405495),(1680,123615100291544634567647238),(1683,1121528813064659058),(1685,1117021913157574771),(1686,1400667868462891030),(1688,132504104575091),(1690,15436529718),(1691,16107618358),(1693,29319808829436374502596625),(1694,129205234262170),(1696,8892380109250009637006),(1697,132502762373262),(1698,1035927981263011974),(1700,869291496448458905),(1703,710606902247952746125117874198),(1704,132502292406414),(1705,106114214731921),(1706,284755528844462396549617623062),(1708,7121294492848293650486),(1709,549710363109187390622621900896),(1710,14765400237),(1711,8633787881006215995425),(1714,127005405561001),(1715,7121294495598012334134),(1716,103366643761299),(1718,869296444452053046),(1719,1004420926685913241),(1720,1035933478015475745),(1721,711654512695975969),(1724,4990044759108075033841701747089430),(1726,1117025214578606253),(1727,114912589840528),(1728,74356723270068946821365875),(1730,98416425255046),(1732,74357424408490929508499590),(1734,1017933926738837618),(1736,127005942538390),(1737,80273879416966),(1738,11806208973588706598929),(1739,968376734960574611),(1740,6272586602631016144947),(1742,968361341193633816),(1745,8855274888140710928435),(1746,111829918476942290041921591),(1748,11437499272096421175334),(1750,9150693078025170075783),(1752,549711572035007005252333518987),(1753,16644882552),(1756,16107372568),(1757,9187586566722344992934),(1758,132502963167313),(1761,12617969311018801094687),(1762,105563720646689),(1763,837756402579128347),(1764,8855274911783164182555),(1766,132506923581613),(1767,1103501769634365555),(1768,26296202859679909463449614),(1771,102266125484090),(1772,999887088878010503),(1773,999887088878035079),(1774,986376289995923603),(1778,66498004475292510776819745),(1779,842273197487636595),(1780,103366643810477),(1781,9076784491345179459782),(1782,94569275572254),(1785,105564660367424),(1786,1107986125593714823),(1788,1085462629093466258),(1789,58035339139943329654644769),(1790,102816283992218),(1791,9076838540038198575238),(1792,1761394),(1794,12416532649),(1796,131951059804241),(1798,65289410570967669760229511),(1799,74357129084918423297974419),(1800,837764649587949706),(1802,136355616964781),(1803,129207784399021),(1804,15772434605),(1806,131947905556497),(1807,716157561896435770),(1809,132506923630768),(1810,8486335539904827965599),(1811,968361891486474387),(1812,968380033428332691),(1813,87420973473808),(1819,12986944725439192760337),(1820,9076856557181527548018),(1821,102815948316811),(1823,71032915280008501645238386),(1826,127008291151986),(1827,55617118610871343442477204),(1828,6899802946929194852494),(1829,1058470171877269642),(1831,129207784521915),(1832,9076635854411373011059),(1834,129205167136937),(1836,8670811972445465002098),(1837,96768365830279),(1839,11812397191),(1841,9187564043226314358984),(1842,132503030710302),(1843,1080981568514555993),(1844,75264709168094750700929176),(1845,8670969634721742692491),(1846,129204227285134),(1848,12987016787981905813536),(1849,1053944579198648486),(1850,128655344214185),(1851,27506087995559712257204238),(1852,9076766475293241294962),(1853,136905372786861),(1854,1121528814205984944),(1856,1085464278830661662),(1857,990912328101421083),(1858,1117024664621359272),(1859,58035339135439730027274273),(1860,8338910223695779127410),(1861,134156593750204),(1863,9150638961153368858711),(1864,129207784521867),(1865,102815948218510),(1866,130307899768862),(1868,136349643120727),(1869,136353804386393),(1870,995415927058317345),(1871,963853889651286094),(1872,1053959970750283865),(1873,12953518253),(1874,869292046137147422),(1876,7121294485151041167390),(1878,1085473624947933214),(1879,9076622334267044814962),(1882,128658296356943),(1884,963873136808820790),(1886,896308694488260742),(1889,8006850813222590808208),(1891,193138594659002634868287946758),(1892,1117028513717321907),(1893,8855301948774091194429),(1894,837756402579759239),(1895,999919524135018579),(1896,67103463608377689448333345),(1897,15503909023),(1898,702640713217220636),(1899,9150449851754554531870),(1900,8892375590254467743915),(1902,1117022462510735475),(1903,96721149956649937485103136),(1904,1058465770743595146),(1908,113947088066166841755746318),(1913,8191178615430451536019),(1914,127004935708817),(1916,5801155429879026014521381324292113),(1917,8191075032089131860107),(1919,16174653473),(1920,8191178615430451511449),(1921,136125575894832257351907518491613175422997),(1922,9076626847212521013386),(1925,8191075032089131925643),(1926,10551947467966604615705),(1928,136350985945208),(1930,129205234262192),(1932,711653962940539014),(1935,132505111232685),(1936,132505916514461),(1937,869298093518168209),(1938,15235121320),(1941,132502560841870),(1943,579422132977856125801994436714),(1944,1049465722005487786),(1946,986388934446801043),(1947,131956831862838),(1948,7674638256168789745799),(1949,990912328974688403),(1950,1121531561172869304),(1952,127005942538418),(1954,15939103901042480971832),(1955,127006546411689),(1957,986391134543888539),(1958,299616249703454172812820086813),(1959,8191178614880561422481),(1960,5801338663746843266007961497813024),(1961,1040449723772100767),(1962,11437499272096421175318),(1963,1035930730847666349),(1964,12654858277971051143182),(1967,66496823744058005826723980),(1968,10201473048),(1969,94569275523096),(1971,128654404550762),(1972,1004403333560213654),(1973,103366643785875),(1977,11544100942),(1978,12953542829),(1979,8043618172539943247899),(1981,11544100960),(1983,1117025214175879373),(1984,1917158),(1986,105563586428961),(1987,11811512359),(1988,47153494062834282639663137),(1989,702645114417979425),(1993,7896044219949998620695),(1994,86443509197128211359801366),(1995,94569275457552),(1996,12987052816778924785689),(1997,126455381295206),(1999,9187564038827596390553),(2000,16107913306),(2001,770202957992124550),(2002,1053921484755968033),(2003,94911671576630870917136428),(2005,106115489857681),(2007,132502560956561),(2008,136354877866097),(2010,1062978719373934731),(2011,9076626847211648532614),(2013,1085496718316085393),(2014,130307631538349),(2015,720663361889706119),(2016,117660294946902),(2017,11806461196059701379097),(2018,9150621010532305518689),(2020,129207784661131),(2021,9076635854963142344819),(2022,716158662683549838),(2024,74962477695182193261224102),(2027,999887088878043281),(2028,1751956332824813574),(2030,6383294109016499798150),(2031,129204428611723),(2032,129207784308875),(2033,9076838540038198575247),(2034,999886538987937931),(2037,16617317571321613030285861654378921990),(2038,132505513893974),(2040,1085496717511073962),(2041,596758430023418982762189094944),(2045,206716307021912),(2046,1121528813870080173),(2048,9150666030035837517881),(2049,12765583798203610259485),(2052,981871590655615111),(2055,117661771554950),(2056,981886983952621703),(2058,8043618185727237677083),(2059,66498483964537087903039633),(2060,113643491624268673533354039),(2061,1085496718316142761),(2062,15705227350),(2063,986374640459890766),(2066,986375740105891990),(2067,132502963724445),(2072,8892123369431062618246),(2073,129207314784443),(2074,120409074057355),(2076,12765583798204147130397),(2079,14362746966),(2080,132506923581627),(2081,1121528814138876080),(2082,6346436652964566917135),(2083,1040455773703315625),(2084,122601586933790),(2085,106114483224718),(2086,8523413698179507732623),(2088,702640713217089569),(2091,5903674260600472608903),(2092,10201391128),(2094,1116992768381034553),(2095,94569275555868),(2097,75263491412736369298186390),(2098,131952939434096),(2100,111829881506892948957519927),(2102,1884256),(2103,129207247405224),(2105,117269494288334069109948482),(2106,864778000343506977),(2107,131954280882240),(2110,136355548954703),(2111,6862891410292029530143),(2112,986376289995858059),(2113,1085496166009733226),(2114,1053948423730757738),(2115,9150697579424700334268),(2117,124807523311784),(2118,69823805015474982675021977),(2119,10551974491763392094230),(2120,29319845736435318991872029),(2122,132506923516077),(2123,9076883580983415947482),(2125,1080944184179867727),(2126,8670956114573656211590),(2129,8855301930079440609313),(2130,106114483200033),(2131,549710363109187390623024554008),(2132,119858311528538),(2134,711654513232846881),(2135,1085496718316282025),(2136,8855148803290908991518),(2137,1116976276981882958),(2138,9150566947541339070491),(2139,106394622395774242019573792),(2141,11342585991),(2142,64986551913254707258335368),(2144,122601586999374),(2145,708157923351723369901733822496),(2146,1121502421430018193),(2148,711652313672720417),(2150,702614873418506265),(2152,8855139800492855271457),(2153,8486322015906839584791),(2154,1085473625686122641),(2157,284753715345052498618726211606),(2158,75264709069012260095205526),(2159,614092616614777675253462270102),(2162,6346436645264831029279),(2165,56826413324833400894414988),(2166,8855401009271242760281),(2168,711654513232322590),(2169,8191178615430451437703),(2170,53199119357155449502834823),(2173,824252750724522122),(2175,29319808829438023770046493),(2177,128653330079772),(2179,8855148809891132743705),(2183,1966176),(2185,842273747645841542),(2187,1966310),(2188,128658297274458),(2189,864776895597092923),(2192,1116998821198667928),(2193,106115490054317),(2196,14631141544),(2197,16108011616),(2200,1117010366876155993),(2201,1117024663345430617),(2202,132506923622569),(2203,1117010367815032890),(2204,106114214789273),(2205,981871590654828571),(2206,1022573837773095336522956595222),(2207,864778000075071521),(2209,614092615507828886501460099206),(2213,8191340743367433838739),(2214,284755528844466903997535723542),(2218,4503170349348655976490071806230592),(2220,4503214924862473048370571058618457),(2223,614092617278932527193330368646),(2225,105563720106017),(2226,999919527893639322),(2227,8486367051903113371681),(2228,58034269170230913495998497),(2229,8855279415932480438384),(2230,86441553675610017862246425),(2231,8191178614880561479833),(2232,15704342631),(2235,71032730830567869609361547),(2236,16108044367),(2237,15436562490),(2238,8892384600202501554342),(2240,132503433461929),(2241,1117025214511497389),(2242,9076798002144061022343),(2243,8191322748760469225625),(2244,27808651527885493341773846),(2245,64985629549024475609833505),(2246,86871620321313),(2247,774711504548405279),(2249,105562780581921),(2250,15705047104),(2251,1053947876525031457),(2253,1053947876122378273),(2254,4990044759108075033841701679734806),(2255,27808651491856696322809870),(2256,15705260122),(2258,70730536107026071684268170),(2261,16108044394),(2262,1966314),(2267,475416733042563173506897158177),(2268,124807523049625),(2269,103367622153040725921095702),(2270,8892389116448928538791),(2271,105563720744993),(2272,1917024),(2273,53497365864910495131287566),(2274,129205166858375),(2277,999899733798363233),(2281,72846525446945266491285673),(2282,8892389116445841531050),(2285,217903744039531901117022855194),(2286,8523418181985845526698),(2288,1121502420288798744),(2289,15436283928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b562d686f50da9 0x3e6c4a58dcd12b9 0x1b567cf83c90daa 0x1b5429e87670b79) (w 0x16b41b186550cae 0x406585af03d6 0xb1c2138591058e 0x3c7a36ac0cb0002)) (q (w 0x12b47cf8f9705e2 0x16e42dd853d0942 0x16bc0f584270daa 0x109e16380010196) (w 0xd6c3fc830f04a5 0x2ee407881cd0626 0x1fbc0ae908f1502 0x2a2a36ac7f70fe2))) (q (q (w 0x195c07888a5000a 0x2fb444a8cc71502 0x1c8471147098116 0x16bc5158a7714fa) (w 0x1dc4163870910ae 0x1ed4399870d0daa 0x7ac0658001084e 0x1c262d785ad06c6)) (q (w 0x2a2c07880051071 0x2fb444a8cc70cae 0x1b543848c9b0116 0x109c3da87330e1a) (w 0x15a40658001058e 0x16bc0f585ad06c6 0x1677c8c9a8003 0x22c44a8a811f25)))) (q (q (q (w 0xb7c1b0850a8197 0xb1e6ca87e72162 0xb1c42c8b691455 0x1ed43b886571ea2) (w 0x204425685450b7a 0x14065886310ae 0x16b41b185692186 0xb1e2d7800103d6)) (q (w 0x412440884ad17f9 0x2da44a1442790c6 0x142c4a145458ca2 0x3b7c16f82e906c2) (w 0x24fc2a288e31402 0xd8c045865717fa 0xb9478181a08dab 0x36541b880a705c2))) (q (q (w 0x1da439687250776 0x238a053c0030e56 0x232c0ae80a70a8a 0x12a4251888f1276) (w 0x1eb43b486d5095a 0x4fc1c841a18e56 0x1445b48917160e 0x1dc41690ed115a)) (q (w 0x195c32a86510a7a 0x68441284ad0b7a 0x1cac3d684270dea 0xd8c0f58001058e) (w 0x6862b485af0b5a 0x12cc0538b6911b9 0x371c5fe8e090962 0x207c4868883118a))))) (q (q (q (q (w 0x16b41b181a11216 0x1eb400085af03d6 0x203a0d0c2c70e56 0x6844238ed517fa) (w 0xd8c163872b0f5a 0x42d781eb0b5a 0x238c1bb8ede8343 0xc544aa8b26858f)) (q (w 0x22c450a836f061e 0x1da426282c70626 0x574395898f1dd2 0x211c7ca89470116) (w 0x1bd45fe890b1196 0x109c07c81a11d36 0x15a42d781eb0002 0x2842163c5ad06c6))) (q (q (w 0x211c0ae82e1892a 0xd8c07c890b1196 0x3d1401285e086e3 0x22ac3c381d106de) (w 0x1c1c3b9831314d6 0x1ccc5088a2911ba 0x24642cc80a70e5e 0x220c4628dc72186)) (q (w 0x3b5425884b3121a 0xd2c1b884ad216e 0x109c07c82c70942 0x8940f583630ad2) (w 0x40d08e9b0b5e 0x29da053c0030b5a 0x16bc51585af0eb2 0x430c00280cb10ae)))) (q (q (q (w 0x15a43da87710e66 0x6842d781eb06c6 0x207a002c5ad0002 0x1405388251c6e) (w 0x7ac2d681a11d36 0xd8a002c0010b5e 0x57407c8b9905c2 0x1fb43fb87f10fde)) (q (w 0x1440187fd0556 0xd8c2d781eb0002 0x12543bf40058b5a 0x28aa053c72f141a) (w 0x318a065c5bd154a 0x2b345ee41a18446 0x139488b42259c96 0xb1e4a58f810557))) (q (q (w 0x2f9c6c68add13c1 0x55c26c42e191d2 0xdc66638bb9010a 0x109e2c88a3d1285) (w 0x111e35f84471885 0x128e2fd853d1629 0x3b82254c35711d9 0x306c1d88bdd079a)) (q (w 0xa9c62f85ad113a 0x23b2258c12d13ba 0x1ae471c44b385f2 0x21b40f789428a8b) (w 0x3b2c23d4599909e 0xbe4002447b91da 0x25b435987d90dee 0x441c07b847b142a)))))) (q (q (q (q (q (w 0x235418a884f10da 0x68400086f688f7 0x27e483245e18d66 0x142bc82231aa6) (w 0x2e6417c834a8dab 0x249c89981070fb2 0x17844a186d513ba 0x20bc46a886d0b32)) (q (w 0x6340bd815708f6 0x16b486e46d5830a 0xb2c49390011576 0x1c2c3b48bb910ea) (w 0x7b412987610eb6 0x20bc36a88ed1d96 0x364068815708f6 0x5ec427818510da))) (q (q (w 0x63446a83150bb6 0x1aac88b46d59176 0x3443ff86d48e13 0x46b236ad11701ae) (w 0x151688b86d50a8a 0x25b44a1897b0fb9 0x20bc4b6836f0b22 0x21b40fa89428dab)) (q (w 0x1c341de86d48e1b 0x34c41786970d3a 0x1aec3c1811f021e 0x34e27385450b12) (w 0x1b56273854522c9 0x16645bf89951479 0x16444a186d5109e 0x235427385450b12)))) (q (q (q (w 0x249c436810712da 0x391488b40d381a6 0x34e5d588bb01a6 0x445c34783611e81) (w 0x16441de896d1286 0x15143f289270b12 0xc7c35e86970d3a 0xd5a1dec4e701a6)) (q (w 0x23b41de81e71e6a 0x1a0a069c0d30626 0x34c00588e916ce 0x3c2a284e70b1e) (w 0x1ae4629869686af 0x23a434183570b8e 0x3c005858901a6 0x1a0a069c4e70a8a))) (q (q (w 0x3c00588e90cea 0x1a6a1abc4e70a8a 0x34c37a84e70cea 0x1a9c33a8692877b) (w 0x139e06986f509ce 0x107c1b687c1052d 0x146c36786cb06ca 0x41943cd87db055e)) (q (w 0xd1412d8755032e 0x33946ff869d04a2 0x44cc32b895f0cea 0x22ec08384e712da) (w 0x2c1de830f063e 0x245437a89511136 0x16bc43685ad124e 0xc92069c35701a6))))) (q (q (q (q (w 0xcec069900107d2 0x23b484581b8855f 0x96c0f385990b22 0x125466385b71326) (w 0x17fc6bc85fb093e 0x146c368895f083a 0x1e6c3d887db2376 0x2f6c3aa81970e16)) (q (w 0x15144b69133055e 0x245437a80cf061e 0x16bc43681071286 0x2ff2067c5ad124e) (w 0x2f7c4e4877f092e 0x1e6c385886d105e 0x195427942af8f62 0x9b4120826b0bb6))) (q (q (w 0x1c0c16d874705d6 0x14c042808f0df2 0x22541f182df0566 0x7ec1f38bf31ba2) (w 0x34c44d80b90016 0x41c19d8943122a 0x1d443e487550e16 0x21b45ed81970ed2)) (q (w 0xc2d689270b5e 0x202c0fc8894811f 0x23c47682af0342 0x24545ed87550e16) (w 0x16bc43681071286 0x23e36385ad124e 0x16bc069857b0649 0x26a42f689e48343)))) (q (q (q (w 0xd2c30790651d26 0x1bd432b80cb12be 0x250c2d7886d124e 0x33c06985ad122a) (w 0x14f40d08325061e 0x23c1b086db0db2 0xc3c069833b019e 0x10e4417408f8dea)) (q (w 0x33e4a181fb124e 0x9941778cfd1c21 0x68688b800f06ce 0x23b40678f6920ca) (w 0x23c45d83132226 0x16b42d7891510da 0x2c0078d8501a6 0x37241959116811f))) (q (q (w 0x23b446a85991d96 0x36142a291650626 0x90606d800b001e 0x37fc16f862d05ad) (w 0x445c4fa86c104ca 0x163c2c48a9d0b22 0x85c42789430696 0x23b41208f3522de)) (q (w 0x2c00785450626 0x34a120c8d501b6 0x906120826b864a 0x1d543d88f991285) (w 0xdbc51a8341092a 0x16242c88c7512da 0x249c48a88d5222e 0x151445d8159105e))))))) (q (q (q (q (q (q (w 0x249c06980db061e 0xe5a157c08f0482 0x37fc3168e0518ea 0x1b046c882650b1e) (w 0xc4c48a9179222e 0x3c6c2854505d7 0x23c12080db0016 0x192454142af855e)) (q (w 0x36c005800f1b0a 0x192488b431f8a8a 0x36c005800f1b0a 0x34f2157c545055e) (w 0xed416542d185a2 0x2fbc16890648657 0x3c324894b153a 0x15145a9851701a6))) (q (q (w 0x3c0058d8515ee 0xb46157808f01b6 0x18c437b8aeb12d9 0xa9c1da86e7188a) (w 0x250c47682071a7a 0x16448b280ab109e 0x2a7418d88bb15ee 0x23c2a280db001e)) (q (w 0x23e1688927055e 0x239a168cd1122f1 0xd5e10f8b6f2272 0x3b221b2c10f0ebd) (w 0x19246c4850f0d6a 0x3c6c285ad1e76 0x46b21b6c0db0016 0xb421dec5451a7a)))) (q (q (q (w 0x202a1f4c9150a8a 0x279224bc08b07fe 0x1f2426c867b0b82 0x331c3969117235a) (w 0x249c4368915092e 0x22ec2c48acb0af6 0xe9434e86e506da 0xc3c06d808f2226)) (q (w 0x3c00583bd07d2 0x1762047c0d30a8a 0x24540678f690342 0x3c6c2886d01a6) (w 0x23b418f82af0016 0x36e047826b0626 0x23b406d8241019d 0x24541358313063e))) (q (q (w 0x445a06dc86d011e 0x12644e441a18ffe 0xc4c45d80cb014e 0x33c73381f511da) (w 0x249c4368915105e 0x324c83240a79286 0x9ae8d680cf8b4a 0xabe84789f304a5)) (q (w 0x9ae88b8ce704d5 0xc7e88b8c752265 0x7ec0e484990195 0x146a1b6c1071a9e) (w 0xef624a84991eb2 0x4192065c1070196 0x87c1fc43e98712 0xb5c14e83e90b32))))) (q (q (q (q (w 0x32c0fc880b05f2 0x94418f836d11da 0x250c493886d122a 0x162218fd1ad014e) (w 0x146c26284950162 0x9ac89940b18a32 0x423c42780b10a7a 0x1d54385879b0f62)) (q (w 0xc54083831f068a 0x21b446a89150a8a 0x23c0538943124e 0x4340d0426b81a6) (w 0x29c135831f9176 0x372423d426b81b6 0xb5441788bb22ca 0x16245a9864906ca))) (q (q (w 0x9ac27191170d7e 0x23c0698545001e 0x42941f4835684d7 0x24541b680cb11da) (w 0x29c4a1892710da 0x33a16ac26b0b5a 0xb5429e913319ce 0x16b48d69117014e)) (q (w 0x178489942d584d6 0x166415780cb11da 0xc5408382d5109e 0x249c43688d5122a) (w 0x23c2d680a71286 0xc7c88b826b01a6 0x9ac2d680a701b6 0x564490892681b7)))) (q (q (q (w 0x9ae88b80db01e2 0xacc21a897b06b1 0x25b4345883507c6 0x226c0f38c75168e) (w 0x46b488b85af0a8a 0x1f6c06d89150cae 0x9ac7aa81970ed2 0x22ec1b480d30266)) (q (w 0x77a159c08f11aa 0x158442782b32296 0x9ac7aa81970ed2 0x34c2a2813306d2) (w 0x36c2d7808f11aa 0x2bb43f342b39176 0x5842a08fea85ab 0x1ec458185bd0b76))) (q (q (w 0x1da43b781090eb6 0xd2c29d87e705aa 0x213c76589271286 0x1184812892103ce) (w 0xacc417810b1bba 0x254444d80b91176 0x34c04788d50a8a 0x23b406d91170b5e)) (q (w 0x90417541618006 0x9940d089211b02 0x1514005811d0d82 0x445c2d7808f01a6) (w 0x2c4493424181b6 0x151449089431cce 0x1d543d8879b122a 0x23c46a826b1eaa)))))) (q (q (q (q (q (w 0x31d44b6882f06de 0x34c06d85af222e 0x109a058c2411176 0x47c2c48927008a) (w 0x1d543d880b101aa 0x20bc135836f1eaa 0x23c46a80d30a8a 0x90463a896d1176)) (q (w 0x11606d85af222e 0x584022810b1795 0x151406d85af0482 0x84416a884e808b) (w 0x2f2c47681df03ce 0x5941d0408f9176 0x84442789430163 0x2c442740d38732))) (q (q (w 0xc9406e40b18732 0x2c483184e901ce 0xd8480080d31286 0x42c5e58399011e) (w 0x11449b8927099a 0x16ec5c4834a811f 0x2f2c47689ab040e 0x42c0228943109e)) (q (w 0x400a058c10b152a 0x1e2c46a82d31442 0x1ae48d68e590b8a 0x213c4a1865712be) (w 0x24540ef81e50422 0x11449b800f0016 0x34e3d687a10216 0x26ac2b6849b1229)))) (q (q (q (w 0x235451c82111286 0x34c266808f0a3a 0x2c43d687930f42 0x23e4938045126e) (w 0x116c381853f19d9 0x29842b681630936 0x34c3c987a1099a 0xd2c4d585bb0f5a)) (q (w 0x79c108884f1286 0x4245c4891503be 0x226c05c8927011e 0x42c022893712a2) (w 0x12da047c0031176 0x26ac88b8e0118ea 0x26bc0f389430696 0x2e2446a81df0882))) (q (q (w 0x42c5e580450316 0x2cf2047c08f1176 0x1ed47658165061e 0x16ec096846f0342) (w 0x250c42789ab0696 0x33c48b781e7042e 0x11449b8bcb011e 0x1ec45fc408f8216)) (q (w 0x445c8ac86c10b72 0x213c46a89ab040e 0x25b41898ecb11da 0x55c085835b1286) (w 0x2c8b580d901ae 0x2c60478171008a 0x23c0b880450b55 0x44cc1c6814e8173))))) (q (q (q (q (w 0x38fc8d640d38a7a 0x34c24680d5a22e 0x250c0ab89370a2a 0x277488b40d3922a) (w 0x42c10c80d3124e 0x114005916b019a 0x34e05c808f02e2 0x1ec480184930b75)) (q (w 0x35458187610f4e 0x34c4768ecb0be6 0x22ec05c8943122a 0x5c446a884f0162) (w 0x2c047815722d6 0x3aba047c045126e 0x96c89440b184ca 0x46b43c586df0173))) (q (q (w 0x1bd42d88619222e 0x114007800b011e 0x249c8768b6c811f 0x153c8ce896c81a7) (w 0x1ae441780d3083a 0x249c0ac85c51176 0x239c7d5880a81a7 0x79c85190d10416)) (q (w 0x399c6ff825b01a6 0x46b42e28e011286 0x2c4047882f0016 0x3bd440c40d38d72) (w 0xd2c06ac09b1cda 0x34e88b80d3235a 0x20bc0e084772145 0x4b61098fd681af)))) (q (q (q (w 0x5643ef87bb0c85 0x2ff46aa87ad01e2 0x20bc88b812d0696 0x35c4938619099a) (w 0x11449b80d3011e 0x68206bc94302e2 0x19e430180f10636 0x399c4d590d10f2e)) (q (w 0x249c266808f1286 0x35c022893701a6 0x23c7699116811f 0x35e0f38e26811f) (w 0x5861658975198d 0x30020b1c7c91b49 0x10ba120c8d5110e 0x1eb436785b9065a))) (q (q (w 0x1cbc3958437130a 0x2ee45cd8b9917e6 0x10c308426b820e 0x7ec13542b39026) (w 0x22ec4a888ed2002 0x10ec217426b92da 0x1b3c36885b9065a 0x1cbc39589850f5a)) (q (w 0xbae0e28b99172a 0x1c0218dc5a913dd 0xc381431f8006 0xd66001840c86af) (w 0x28a21adc0030ef1 0xc37c43658006 0xe8600186fc86db 0x15921f4c0031a41)))))))) (q (q (q (q (q (q (q (w 0xc15a440d8006 0x5be001816e856b 0x13f2062c0030189 0xc13b44278006) (w 0x10d60018ec684ef 0x255a22dc00320e5 0xe3451d40038006 0x11ee187834088ef)) (q (w 0x46b2101c203109d 0xd8a246d1170c3e 0xc4c4cb44938732 0x12de1898d58892f) (w 0xd8a273c3131acd 0x1acc6dd44e99f82 0x13f60e08f7689e7 0x1b2287c6bb1cf1))) (q (q (w 0xc2c878406d801e 0x145e3588ccc8617 0x2c6a28ec6b311ad 0x37ec743453b8b62) (w 0x7de0fc81f68a7f 0x1002028c6b300a1 0x7bc84844018626 0x151635c878a8a83)) (q (w 0x153a21cc1f50871 0x1af405845618046 0x2a60548ce88163 0x450a2b2c31322b1) (w 0x1ad4843456d8626 0x112e2d6844a8af7 0xc2a09fc6b7027d 0x1bd484b44b5896a)))) (q (q (q (w 0x16ae8de86908b33 0x1b320a8c1511f01 0x3c3e245b78046 0x9d628a82748bb3) (w 0x13c608384f11771 0xd922f0c36f0005 0x1a7c18b85ed86da 0x331436743178682)) (q (w 0xa9c19b45f386d6 0x13a680e84e9238a 0x180e54586571b8d 0xf8c1cf8361157d) (w 0x1cb4395875d0ed2 0x180c5644619838e 0x1ca230fca7922f6 0x1641cf46318d3a))) (q (q (w 0x16c1f24059873a 0x23b47658dc903da 0x3dc120405b91aa 0x3b3c2dc41ed86d2) (w 0x1dbc3c987b10a32 0x640b7439f8ed2 0x2f6029813d017a 0x10f400c8595084d)) (q (w 0x4f409d85b90b7a 0x14c3aa871d0f62 0x7d46798341172a 0x5ac001416f81ee) (w 0x27242dc85bd0032 0x1c2c3d8813d038a 0x6607b81f50e3a 0x5ac2ca86771709))))) (q (q (q (q (w 0x1d2c1b683590632 0x13fc07287150e2e 0x4ec21f801b017e 0x2fe19681f5027a) (w 0x165421d83170189 0x16e42de816b003a 0x1cac3da81c51392 0xcb405f871b0e3e)) (q (w 0x1d543b186d10686 0x3dc0b780190fc2 0x20aa00cc54d03ea 0x5205fc8070416) (w 0xdbc40f40c5902a 0x18a459c40e59232 0xe541478f4719aa 0x20ac17d86bf07f2))) (q (q (w 0x5ae32a8657105a 0xfe4338828f0729 0x27c864416f85f6 0x113c7cb43179cb6) (w 0x194405f880b04b6 0x28247c587fd0cae 0xc66105813303ce 0x29e48518ef51001)) (q (w 0x26c1068133232a 0x31044af432d8ca2 0x45e21acc28104b6 0xd64370844f053a) (w 0x26c0f382d9065a 0xcb632886570632 0x7821acc2fd0965 0x20c1fc904b0b6e)))) (q (q (q (w 0xcb441e884b109a 0x195432b865106b2 0x834100813303ce 0x4352196c3190136) (w 0x445c05681db035a 0x26c13380290066 0x1c4c1ca41db85f2 0x76c7ee83f90502)) (q (w 0x237404d831305f2 0x79c18c832d219a 0xd620edc20d0266 0x26c16d82f9145e) (w 0xa0410587fc8503 0x403a18cc20d03b6 0xc5c71585f91c52 0xbec0b782db0dc2))) (q (q (w 0x2fc405869116d2 0x195432b86511012 0x28247c583130632 0x4cc0f381db0502) (w 0x435205fc20d0416 0x46341858a2b07ae 0x7d409980bf1112 0x64c2278f62817f)) (q (w 0x195c328882b105e 0xaa411c416f903e 0x1c1416d82d904ce 0x46b40a091171f9a) (w 0x22120b7c16f0282 0x44e489441dba136 0x28dc6ee803d0dbe 0x27c8d6911703b6)))))) (q (q (q (q (q (w 0x3352105c141013a 0x5ac1ca8e0523a6 0x20ac17d8b6907f2 0x20bc32a8657105a) (w 0x5bc1058f61103e 0xa0618980bf03ce 0x3e5a18bc3071a91 0x79c0fc8a1b2272)) (q (w 0x46340748281231a 0x29ac09c41f98502 0x79c0fc8f8b062e 0x202c32887fc8273) (w 0x17da18cc1390503 0x7e409c8319040a 0x28c410782808273 0xb4c2a241f98272))) (q (q (w 0x389c0ef803d09da 0x37747e6810b02e2 0x16bc1e74015802a 0x271c0b984570882) (w 0x268c47784ea8503 0x44437a803d05b6 0x27c1338b8d059a 0x201c14080151bb6)) (q (w 0x464c32a86571012 0x294c7c28dc503ce 0x560fc8139017e 0x376c0ef81710479) (w 0x3e142e280230502 0x4552169c1e71b8a 0xd427543199bb6 0xf427685131bfe)))) (q (q (q (w 0x392c18c86f50b62 0x37140f38281204a 0x21f201ac2d31f0a 0xd4088810b0502) (w 0x541078a79232a 0x294c6e28f8503f2 0x364a00ac0bf0272 0x35400a40358136)) (q (w 0x7e61e3886c81ab 0x7e2107c099236d 0x3548b1865108ba 0x38406a9169002a) (w 0x458c32881f905fa 0x215a140c0d5002a 0x3c92169c8c103f6 0xc662088e630aaa))) (q (q (w 0x2cc79c807522d1 0x83c83a913f03ce 0x3c9431740b39b8a 0x17546268e22841f) (w 0x41d425c80eb065b 0x79c89f8dc50082 0x201405943c785ee 0x39c19643cf9b8a)) (q (w 0x10425c83c7079e 0xbdc6e2913f20ea 0x150c5bc432d83ce 0xf3e1548fb4878f) (w 0x22ea213c11f1241 0x974455443f9b46 0x16b4202830f062a 0x16c451544418b62))))) (q (q (q (q (w 0x113c2d88e64889f 0x12ce74a8a7688bb 0x29d453b901b20dd 0x16c42d6844f1d02) (w 0x15bc456444f88ba 0x328c443445d933e 0x19442a08227109e 0x2c3465188408973)) (q (w 0x1ccc40f916d1e1a 0x156401b85b90f6a 0x3e848d6844f0a7a 0x3cc470c44ed8b5a) (w 0x1b743078f73053a 0x113c37a84b909da 0x11747d089ff235a 0x252c155445d8b5a))) (q (q (w 0x101422e82c68557 0x223222ec5b10b5a 0x13cc82384ed8c8e 0xb1c73e90430b86) (w 0x16b42d8840508ba 0x207c2208c3a89e7 0x12e404288ab11ba 0x395415482db161a)) (q (w 0xe141c78d6504b6 0x1014227845d058e 0x16b47d091ad0b62 0x3dc5ca438589e6) (w 0x1c4c1c2912881ef 0x2c321c2c5ad08ba 0x18cc22c8de7233e 0x27f416c80850c82)))) (q (q (q (w 0x113c1638385053a 0x3e848d685b1080a 0x11021c2c4f30b5a 0x1d741d1843f0ca2) (w 0x1b5c04289b70e5a 0x96c14a82a905b6 0x445c2d884051aca 0x3e84586816d235a)) (q (w 0x3594153844f0b5a 0x16b488b91ad2252 0x26244a586948883 0x170c59c8f8088bb) (w 0x1bd430a8e230973 0x16b420284412252 0x409c68d44418b62 0x324c2fb44f3a12a))) (q (q (w 0x13cc8d68fa10b2e 0x16b41c285910882 0xa1c1458522870b 0x3574894428b8dea) (w 0x445c14585ad0b22 0x2c340ab8d3c8883 0x1eb43d08bd30ae2 0x24a470484590b76)) (q (w 0x11668d682bf05de 0x3e8414584412252 0xe1422785ad222e 0xadc15f83b08517) (w 0xa2c0288384856f 0x11064a584e4870b 0x10141c284f39f02 0xa2e14585b10b5a))))))) (q (q (q (q (q (q (w 0x425402889891ef5 0x242c83686511286 0xa2e2d6828b2382 0x44a207bc36f01ed) (w 0x13fe84a83859312 0x470484a838520d9 0x242c32889430b5a 0x144e17b9128870b)) (q (w 0x19444a19095070a 0xe162d691c11216 0x148e4e08ad90745 0x2141bf81cd062a) (w 0x1cac0cb875b038e 0x15c617885128aab 0xbb489445b78b5a 0x155463345d585e6))) (q (q (w 0x10222aac8dd161e 0x202c47690010116 0x44a22aac5550ca2 0x17542aa82f505de) (w 0xb7c14585b1080a 0x16b42db8fa102da 0x2142044555889e 0x3f2c433836114e6)) (q (w 0x45c1328a9705be 0x445c7d0816d0aaa 0x16b420286f50b6e 0x15561cc844f0b62) (w 0x303a07bc31501ed 0x16de5bd89b90942 0x161c13286391f01 0x24542db808505b6)))) (q (q (q (w 0x207c85983770cc2 0x16de18988dd1232 0x188a2c3c8490b0d 0x46b40d089fd053a) (w 0x409c89441a1a22e 0x26e43858bf92236 0x35bc0d08587010a 0x430446e85b70236)) (q (w 0xa2c1c285550dea 0xc4c28a85ad089e 0x149c1328e728b0f 0x14840d045b79f02) (w 0x161c2db811b1ade 0x16b422783990aaa 0xee469d840a8343 0x25ec4a8889b076e))) (q (q (w 0x361430c84091f42 0x9b4147898904c2 0xb6c3d1825d010a 0x45c1b08b250552) (w 0xaac4ff89fd04ca 0x161c32885b70342 0x15541cc84050dea 0x16b4227828b070a)) (q (w 0x1e8a0d0c3130b62 0x425449989fd1312 0x14bc8d08fa10cae 0x15541cc81a102da) (w 0x6862d885ad089e 0xb1c84a89892151 0x5b4130d1a11f42 0x2c0c4e682ca84db))))) (q (q (q (q (w 0x20bc03c89aa8553 0x504416407991da 0x1e427f9195109a 0x149c05c8e7280f3) (w 0xad422d40b98b5a 0x27047c383a28557 0xaaa205c7550ec2 0x2e8422689511136)) (q (w 0x102c38587b1069a 0xaa45ca83b50172 0xc5407b807906d6 0xb1c32a86510732) (w 0x9b413082270b2e 0x16c4202844f0aaa 0x336203cc3850b5a 0x22ec45c90951312))) (q (q (w 0x7a427f896c8173 0x195416380b900f2 0xa2c2aa81a10ca2 0x1e62d885ad080a) (w 0x94414a88931b51 0x71c04282db05b2 0x2c3c46e840b0e16 0x2e645583151232)) (q (w 0x15c265854b0bd9 0x40e42dc85bb08ea 0x1e9c3d881c717a6 0xcfa02bc5970e16) (w 0xfcc16b836104a2 0x2c0c1d183b5052a 0x98618a87550ec2 0x14a488b908d1031)))) (q (q (q (w 0x2140a0821f2372 0x1c2c02b81c71082 0x1f6408180fd04c2 0x22ac07b881f0172) (w 0x430448688831232 0x15540d0826d00f2 0x16c42d684050a2a 0x15e1c2828b089e)) (q (w 0x3e0412d82992251 0x21456d82db05b2 0x113c2d6870b038e 0x12e203cc057118a) (w 0x359415391ad0c16 0x2c3c27c88dc8173 0x445a0d0c2991eea 0x1bd405c8f8108ba))) (q (q (w 0x1dbc0d091288173 0x231405c828b00f2 0x16b42d8840500ae 0x37a489440798676) (w 0x43040af88410b36 0x16c420280b90a2a 0x188c12e415f8b5a 0x27f41328299054a)) (q (w 0x252c7f08e4a8343 0x22ac0d0825d9f02 0x101405c815f00f2 0x231422785b10b5a) (w 0x1ddc112407980ae 0x44a20afc0b91e2a 0x113c0d0815f0a4e 0x16c420280790172)))))) (q (q (q (q (q (w 0x16b4202825d0b5a 0x13fc5fa40798b62 0x16b403c8b0d22f6 0x15c4586407980ae) (w 0x55c15b85128173 0xe1402b80b9044e 0x57e03c85ad089e 0x13642588cfd064d)) (q (w 0x57c8d6884f05a2 0x2e42d88405058e 0x19442d6805700f2 0x113c11381570a82) (w 0x144c237415f870a 0x89c0ab82b702be 0x15c03c80b90ca2 0x57e2d6844f070a))) (q (q (w 0x6862d6857100f1 0x21469e80f109f5 0xa9c4d18157066e 0x46b422c8265069e) (w 0xc4c46e81a1222e 0x15c03c80b905be 0x57c2d6844f070a 0x1ff417a877684bb)) (q (w 0x9b616f905d0522 0x245413685d511b9 0xa9c64791ad044a 0x2e42d88405235a) (w 0xa2c1c2805700f2 0x6840af825d0b5a 0xbc417b90a882bf 0x1e40af82259f42)))) (q (q (q (w 0xf44647415f8b5a 0x46b44d5846f054e 0x16c420286510342 0xe1402b80790172) (w 0xd3a0d0c15f0b5a 0xa9c69e8c8f02ae 0xb0c3129117235a 0x68442083d10dde)) (q (w 0x57c2c882250b2e 0xe1402b80790172 0x113c2d885ad080a 0x1e61848b3e80af) (w 0x371205cc5570c21 0x24f20afc2ef05da 0x1040738c6b00fa 0x21143d191bf1b8a))) (q (q (w 0x79c2d88d691ed6 0x43d400641a180ae 0x37148b48cad2176 0x323a112c1e7237e) (w 0x79c1128313108a 0x15c2d885ad080a 0x7aa0d0c1a1070a 0x6845e291bf0a6e)) (q (w 0x15c0f385ad0b62 0x35cc87280e88343 0xfdc0afc2f902be 0x371212ec1e72272) (w 0x16c412e826d995a 0x24f2145c057070a 0x1ec03e86e10082 0xa2c6e291bf03ce))))) (q (q (q (q (w 0x15c1c2825d044a 0x43c15942c38b62 0x66c6e280e70516 0x16b40f381a10586) (w 0xe1412e91bf044a 0x5520cdc5b100ae 0x3794242804301d6 0x2ea40598351036a)) (q (w 0x66c0078075012a 0x9748df8dc50516 0xe1402b81e70b62 0x66e83f88568167) (w 0x9440cd913b15c1 0xd841e982b905ae 0xed446883f90dc2 0xc4c0d481e72272))) (q (q (w 0x57e0f3913902be 0x10141c280b304da 0x66e2d880570b5a 0x465c19690950dc1) (w 0x458c328865503f2 0x1014059815f0336 0x16c42d68057070a 0x207c0b58a5e8167)) (q (w 0xe145ef81e703ea 0x16c405988890626 0x2fc408416b80ae 0x15c1c280b302d6) (w 0x79c89040578b62 0x78c77d918a8167 0x17620b5c1e700ae 0x24c4062806707ae)))) (q (q (q (w 0xf5c0f38faa8337 0x89619190ac8343 0x66a136c4b51f15 0x389c02f80b30d6a) (w 0x79c02b90a702d6 0x2ce11280bf04da 0x3141e980670bb1 0x389c59591851ec6)) (q (w 0x79c02b90a702d6 0x89413680b30d76 0x6b418d416b817e 0x462c36981df07ea) (w 0x3b45a48b33018a 0x1c0b585510ade 0x429c713805f0166 0x8940f3805704da))) (q (q (w 0x2fc1369121017e 0x15c6ad405f83ce 0x17642b340b39c4e 0x3161eb805703be) (w 0x492076c9dd127d 0x5dc0b98891013e 0x79c0598e2702ea 0x17c0f380c500be)) (q (w 0x387c5988890818b 0x14ec02b83991b2e 0xc1417f8f7a824b 0x5ac333804a82d7) (w 0x15c04981e100c2 0x211c0fe88030a76 0x79c02f8825018a 0x211c0fe88030cbe))))))))) (q (q (q (q (q (q (q (q (w 0x20940f38057018a 0x4314890404b80be 0x1c441ca8c40818b 0xc2c062910f0626) (w 0x12c02f81e7231a 0x17e5bb8f7a8097 0x417c6f681ef1ef5 0x68479189eb018b)) (q (w 0x5ae1ea804b03ce 0x12c0b58d530189 0x18ac00640c58342 0x8c20b5c119113e) (w 0x7ac025810f00da 0x463c754406d818a 0x66e0f583d30712 0x5ac80882c10651))) (q (q (w 0x52c14483f08343 0x3af421441ad8712 0x6b4009807f127a 0x684036823101b2) (w 0x15c0dc81bf00c2 0x3140f5804b03ce 0x18606281eb07ae 0x7ac0bf817b0461)) (q (w 0x104c68187ca82ff 0x2ae40a5804702fe 0xf4c0b5806d0336 0x7ac02581e700ae) (w 0x552023c061018a 0x53401f802b1532 0x4640b5807f07f6 0x11c0dc81bf02fe)))) (q (q (q (w 0x12c0f3805700c2 0x3832015c0c503d6 0xcc201fc5570232 0x138c1fb823119ee) (w 0x5340cd84490a66 0xfc036817f08a6 0x15c2fa85a30aae 0x3140f5804b03ce)) (q (w 0xb2412640478056 0x6d435d857b09de 0xf5c29285390a66 0x103c20885570892) (w 0x12c0f3861100ae 0x11c01580c503d6 0x2e40a6404780da 0x12c0f3806d008e))) (q (q (w 0x11e01580c503d6 0xac023803f0c21 0x3140f5804b03ce 0xc048c78eac8057) (w 0x44118403f860e 0xfc41c48047801a 0x7ac0f383d71dfe 0x12c01580e7007e)) (q (w 0x3b2015c0c503d6 0x277201fc0570c9e 0xfc4a1406180ae 0xae06281390056) (w 0x4c26a83891c8d 0x3e24560403f819a 0x376c01f820b0332 0x19c08a818b143a))))) (q (q (q (q (w 0xac02b918713be 0x4545c481e70096 0xae02580570056 0x15c35a85592309) (w 0x79c02b8dda807f 0x2d424480ac8097 0x79c29d8a0880db 0x2ba025c04b0056)) (q (w 0x79c1fd807d0132 0x22246e2803b237e 0x2a8a03fc02b0096 0x1ec0aa800d0856) (w 0x1b0c1c940b580fa 0x2dc01f9185050e 0x54c07580b5015e 0x46401d807f029a))) (q (q (w 0x15c44491bf1b8a 0xfe025802b03ce 0x232a03fd167127d 0xac6e240b585a6) (w 0xec44440b78096 0xee025802b016e 0xb6c16e828710cd 0xe4c1438e5a816f)) (q (w 0x4640a986c30d6a 0x3714444803b03ce 0x1bba05cc02b0096 0xa1c00682bf090e) (w 0x26cc0aa806d02a6 0x53407580b9230a 0x46fc444803b0232 0xac6e28057007e)))) (q (q (q (w 0x5540a1804b03ce 0x15c05c89b3175a 0x4640a680eb0016 0x46fc444803b03ce) (w 0x12a201dc02b0096 0x2e6402806d8ca2 0x222401d855322c6 0x12c015803f1b8a)) (q (w 0x138c0bd8ed08077 0xfe01591bf00ae 0x15c01f83a70691 0x12e01591bf0076) (w 0x55402185c90159 0x194035846701d6 0xfc1a485a500ea 0x46fc444803b03ce))) (q (q (w 0xfe025802b1b8a 0x8345298d9d2049 0xec015889110fa 0x12e01f81e714ae) (w 0x15c0f381151b61 0x79c8408a0880cb 0xfc015804b00ca 0x24c29588908097)) (q (w 0x8247c2811503ba 0xec01580570096 0x12e01f81e714ae 0x6240bb852b1581) (w 0x79c01f8a570096 0x3e1201fc03b0056 0x82408a80571712 0x1962d3804b8056)))))) (q (q (q (q (q (w 0xac08a8c8b1979 0x1ac02b8b8880d7 0x1ac645846280d7 0x194025802b03ce) (w 0x19602580571fca 0xac01d80d7094d 0x4540f380571e16 0x12c032802b1412)) (q (w 0x12247af84ee8097 0x12f2032c415090a 0x1ae2778dcf082a 0x13ba056c3d90021) (w 0x10ca032c06501b2 0x316221803b00c2 0x3712066c02b00d9 0x22242a991630172))) (q (q (w 0x1aa05cc02b0096 0x201425d84db0a06 0x1afc14085311286 0x195c32a807f232e) (w 0x458c01f80570ca2 0x12c6e280b9018a 0x1940aa406b8056 0x14cc02186bb09ba)) (q (w 0x1ac08786890a72 0x79c02b80c50172 0x37148df8889007e 0xdea021c02b0096) (w 0x195c03f406584e2 0x12c015806ba2c6 0x2bc02080ac80ff 0x55406c9016815b)))) (q (q (q (w 0x43c07386a50a6a 0x155c57340af80ae 0x33431d91968173 0xac8b1802b0caa) (w 0x11c425280cc818b 0x1f48b180c50922 0xac05c81550c22 0x3c021804b007e)) (q (w 0x1fc35f86a5021e 0xac6e280e700ae 0x12c01591bf0096 0x1c55986108173) (w 0xac01f91bf00ae 0x458a062c04b00fe 0x1b6025802b00da 0x1dd2066c65122c5))) (q (q (w 0xc0c4f1866f177a 0x35c03c801081af 0x1d402181e700da 0x46fc01d80b90692) (w 0x314015804b1b8a 0x51a008c07f007e 0x79c6f281bf177a 0x10c3088dc5237e)) (q (w 0xd2403a803f0aae 0x37148df803b0172 0x46015804b0022 0xec05c80950691) (w 0x2b4015804b1b8a 0x37141a480750022 0xac0f380b9237e 0x2224021804b0076))))) (q (q (q (q (w 0xd22008c02b0096 0x1ec1e690eb1c76 0x2224008803b03ce 0xfe0158dc5237e) (w 0x5f41e883b10021 0xa94008802b237e 0xa1c40940438022 0x6dc0098041217a)) (q (w 0xd240bc810f01ce 0x4401d81e70086 0xac6e291bf1112 0x1040094043807e) (w 0x1d403e8349127a 0x46fc6e2803f0086 0xec01581e71112 0x49429f81de807f))) (q (q (w 0x15c1048f85022a 0xfc01d802b03ce 0x834231403b8022 0x11cc5298a090166) (w 0xac008803f0076 0x2e34797401183ce 0x1edc04d8e488057 0xee0ba90571062)) (q (w 0x3bd401180731ecd 0x1edc7f2865712ba 0x244c230810b0056 0x5cc0b887b68057) (w 0x99c75a402b8056 0x2404b89131586 0x81c426803b0056 0x23ac8cb919b1f4a)))) (q (q (q (w 0xee1eb802b83ce 0xec7918b771ecd 0x2fc416403b8056 0x20b201dc0150076) (w 0x81410088090786 0xac01d884d1abe 0x13c7b3403b83ce 0xc5c18988b9007f)) (q (w 0x2492020d1ab0432 0x10e35f86b31d1e 0x26d2025c0570fad 0x1afc7c0406d96d2) (w 0x1cc02b86f680e7 0x9ea03ac0ab00e7 0x25a434e840d0cba 0xf5c3df833d0dda))) (q (q (w 0x13d42c8859506b6 0x1eb421b85190b72 0x2e645cd8985141a 0x26b40b6872f0e56) (w 0x2d44426807511a6 0x2494083803b129a 0x21ac18988b900e6 0x25a203cc9350082)) (q (w 0x14f403fc54308ee 0x1cc49285db00f2 0x22042a1908280f3 0x1e44da8141109a) (w 0xc4c45c8073124a 0x1e649a804110d6 0x165c1b08ba71099 0xc540b6918917e6))))))) (q (q (q (q (q (q (w 0x1e4266807511a6 0x2494083803b126a 0x21ac18988b900e6 0x22424040758082) (w 0x150c5b782f90c96 0x9847518a4f0d8e 0xac413886ef06f6 0xe8c1a283b5065e)) (q (w 0xd843ae87071606 0x2fcc396872f0e16 0xec4a688971772 0x2494083813307ba) (w 0xc54020886b00e6 0x1d418988b911a6 0x1abc5b4864a80f3 0x1bb407582c9091e))) (q (q (w 0xf5c0dc81bb0dde 0x55c0ae884d043e 0x234c020886b00f2 0x28f41df806480f3) (w 0x1eb45818311068a 0x1cbc395875d0e0e 0x5748478d190e5a 0x1e42c885a5109a)) (q (w 0xf7401d894d112e 0x1cc49281070266 0xc5403a804110d6 0x19618988b911a6) (w 0x16f421b801f018d 0x14c0838a031b86 0x1ec43cd8bf31ba2 0x14e18a8bdb0eaa)))) (q (q (q (w 0x19603980ab00c9 0x87c50e91391ecd 0x32842a18cda80f3 0x1f4c7b389691d46) (w 0x1cbc4c2859100ca 0x234c03c884d211e 0x1cc49281070156 0x10443583131172)) (q (w 0x2568b8895c8113 0xe245d180010d56 0x1e403a80650112 0x3d9a03ac0730156) (w 0x20241118d532096 0x2494083891303ee 0x21ac18988b900e6 0x331c04280750082))) (q (q (w 0xec2dc87b50e66 0x21ac18988b900ea 0x1d603989250082 0x194039807f1249) (w 0x14d2032c0750a7a 0x3a8203ac4e3023e 0x20b42a689690fae 0x4ac2c5407980ca)) (q (w 0x257417d86b91752 0x3c328865712ca 0x1fe30086f71226 0x1284044c7b117f9) (w 0x1c3c38983f2812f 0x1acc03640ad9eea 0x11ec5be406d8dee 0x1a3c3da869d0eae))))) (q (q (q (q (w 0x3dc43540b38b72 0x2bdc0ab818511a6 0x3d5446940b98b12 0x1a743ce8b170eae) (w 0x3ec1b788371806 0xc4c45c8065105a 0x3dc04f886a818b 0x2ac0ab88d31602)) (q (w 0x162405c87b704ce 0x1fc01d80c5098a 0x25a43558601124a 0x22e4032882d00da) (w 0x12bc347407f8626 0x1aac03f85910b72 0x25a41b780790076 0x180449280fb00da))) (q (q (w 0xc4c45c8065105a 0x1264536406d812a 0x1e65528bfd092a 0x2494750886b1226) (w 0xec03685ad0b5e 0x19441683131172 0x16e43a781d080db 0x8547398d1b04a2)) (q (w 0x1fe17d80ab009e 0x19444b2807910d6 0x194416892500da 0x421401d83131172) (w 0x177c7ec406d8ca2 0x10f400d827d08b6 0x4f40e88a3d0da2 0x1c7c3ab87ad0fb6)))) (q (q (q (w 0x1d945b6879d0f26 0x244a04ac36f01f6 0x25a2036c07300da 0x3a842a680570fae) (w 0x196032882d00da 0x1a743b8832b0dd9 0x1b62de89910f6a 0x13c33882f71ecd)) (q (w 0x1b442de85ff0942 0x1db43b789850f62 0x23ac01d866112ca 0xfc4b2407380ca) (w 0x194475803b0cc2 0xb7c59f8f80807f 0xec363833b15aa 0x128403640b980ca))) (q (q (w 0x25942c8803f0172 0x23ac01d80730cc2 0xc541a2403b80ca 0x1ce5b49116807f) (w 0xf243538a0b0ae9 0x14458386e08173 0x399c03b8ea1122e 0x4dc32886570caa)) (q (w 0x13c203bc0571d36 0x13340b6839b0936 0x238a062c9391232 0x15c2d940c783e6) (w 0x22648ee8dfe81af 0x29fc13284e9054e 0xddc3308927203a 0x24ac1b1891d11be)))))) (q (q (q (q (q (w 0x36618980570dea 0x1dc4399871f04ed 0x2ff45cc87b502d2 0x3b620e8c6481d7) (w 0x43e06b8023058d 0x23c448c843910e1 0x170c0768f80822b 0x2fc43c986390a36)) (q (w 0x12076c3770efa 0x1bb42ce85a5100a 0x1a743b88fc3076a 0x12845fe89910f6a) (w 0xeba08cc37701da 0x3a2c2bc857d0c46 0x3f0c1da86850dda 0x26443da869d0ee2))) (q (q (w 0x1bd407684a117fa 0x16bc08a811906ee 0x37b2076c0570626 0x29d408cc29b0756) (w 0x29c07680f914ee 0x45402b83770cc2 0x1dc06c810f0b5e 0x45c53c40ed8626)) (q (w 0x17fc670411f8626 0x1e743f1851b0da2 0x3e41bb826506ea 0x218c4a3890b20da) (w 0x43c2d7811f01da 0x1df206cc07701b2 0x3d5407581970942 0x4963c9877c81db)))) (q (q (q (w 0x173c22a88770031 0x283c1c5856b02da 0x4ae2668797229a 0x9d45fe847900a5) (w 0x23247aa87550f62 0x4ac445892f115e 0x21c403c891880a7 0x25843e1412b917e)) (q (w 0x139c41c88a502ba 0x22dc1d58a4f096e 0x22ac42a8d370cae 0x13041b0836f158e) (w 0x8408785af0256 0x4ce03b805701b2 0x220c45580ed1189 0x198421c80a7121a))) (q (q (w 0x15c260802100ee 0x229403c88c481db 0x50e6988cd8826f 0x229c32b88b70756) (w 0x51e02b88ab1a6e 0x7c5fe80030b71 0x2d8c0b4871d0f62 0x3dc48688830eaa)) (q (w 0x1e45038f55062a 0x13040768137028e 0x8408785af0256 0x4cc03b805701b2) (w 0x2fc404b876e81db 0x1dfa04bc6391376 0x49620e8443024a 0x347c04b857d1ee5))))) (q (q (q (q (w 0x29c45580570dea 0x16bc09586610872 0x15c06c8021021e 0x3ae209bc13300ee) (w 0x2ac46e414780ae 0x3b409b814700f2 0x15c06c802100ee 0x1254044875481db)) (q (w 0x3c52044ca071eaa 0x25c42c83cb05f6 0x28ac53b808910ae 0x4cc076885510ba) (w 0x130401080770256 0x36402b810f0b5e 0xc5424f8b6281db 0x1bcc0904133940e))) (q (q (w 0x232c1b8872b0ed2 0x4704485836f0266 0x3b443189471162 0x8408785af0982) (w 0x36602b807701b2 0xbe44a1898900bd 0x4704485906d0ca2 0x1b8c444830b231a)) (q (w 0x36606c805f817e 0x223432082a30ea5 0x2402b85450152 0x3b62e285988153) (w 0x43e6d981e9173e 0x56a090c0d90809 0x325c593869d098a 0xc744c1879d0fc6)))) (q (q (q (w 0x25fc542413386ee 0x12845fe8aa90f6a 0x139431c85c517e2 0x36b40ed413786ee) (w 0x34c88b86750152 0xddc33086f5026e 0x3e041cb81f08153 0x1bd4054857d235a)) (q (w 0x2a6189807700ae 0x15c2e280ed1a0d 0x407453f80d384ca 0x48408f80a900ae) (w 0xb82054c0d9021e 0xcec37a85c504d2 0x15c1b18b9d063a 0x43e08a892a81db))) (q (q (w 0x15c80e80ed14fd 0x13d427b868e81db 0x7c1ab879109ae 0x5a40b38c970a36) (w 0x1df45aa81c90f26 0x245407584a1181e 0x4cc4868883118a 0x198407680f90872)) (q (w 0x47c39b810f06ee 0x15c05485690b5e 0x2a618980d900ee 0x10744c28b151315) (w 0x5b44be8a110e5e 0x34c8e040ed81f2 0x2a406c810fa0da 0x19442228942822b)))))))) (q (q (q (q (w 0x4548e0890b20da 0x43a054c0d90152 0x222408f820d0b5e 0x2a606c80a90626) (w 0x1392087c5c51af1 0x2e7c6d981158b8a 0x4ce06c81e9023f 0x215c00cc19d0031)) (q (w 0x229443b88cd118e 0x467420e8094826f 0x139432b8cae828f 0x56e69b814d9156) (w 0x445c33a8951028d 0x8437a815b012e 0x56204bc66100ae 0x8404b80fb029a))) (q (q (w 0x25e03b866100ae 0x17148ce81250861 0x195c07d893309d6 0x25c48488af1f42) (w 0x8406c80770dea 0x4cc05489f700ae 0x1eb42628c72824b 0x2ce02b85b90166)) (q (w 0x3434099c04f1051 0x1bd4092857d235a 0x49602b80a901b2 0x1efc32e85dd052d) (w 0x131c2ca835b081a 0x1eb421b85190b72 0x1f0c5cc8985141a 0x25f40b6872f0e56)))) (q (q (q (w 0x22cc45788a510aa 0x22da0a3c36f06f2 0x3b439787c310a6 0x229442a897d02da) (w 0x3fea076c147115e 0x5b439782eb130a 0x179404a414d92fa 0x534432886f10d2)) (q (w 0x840768147026e 0x16e400d85e0812b 0x1d5c3d6813d0686 0x1e743c981690e3e) (w 0x6e3bf8b9b1922 0x24ca087c6f5021d 0x6c20e810f0bca 0x222c49788611192))) (q (q (w 0x13040a380ed012a 0x25602b802100ee 0x22dc84a891719b1 0xdbc69b88ab0cae) (w 0x10ba076c0570152 0x3fec5938339087a 0x1f6c09d813d0b72 0x1e743c9871f0f5a)) (w 0x4f607d877f16da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8228234247457905778832),(1,25577393817150391245278141298661327990851740188678),(2,1004423125910388880),(3,121510666362994),(6,11544100999),(8,1761313),(9,11544101011),(10,9664471073),(12,213717433028266750145567800494174752727065),(13,90552084902863351710459217417332447690902122260537366),(16,14362787926),(17,127008559587443),(19,842259996099223582),(21,1053947873035296801),(23,15791448857819310727199),(26,716152614832652422),(27,14564114486),(28,1121518917392867442),(29,579392512302747955108801609783),(30,1040454120140644467),(31,11437499272096353927190),(32,1053948426348339306),(33,9113745541726030536793),(34,131956093378672),(35,6346436652964701667361),(36,8523359635189951357043),(37,2040023),(38,132506654941329),(39,16174653495),(40,136905372786865),(41,163143958738434756716927394128416786034158370822496278),(42,132503634911401),(43,1827031),(44,1414163272303001611),(45,4868253730072366973605221719531568),(46,136905372663886),(47,1004386287505121305),(48,1892567),(49,8892317018168329642123),(50,128655813328993),(52,11812520075),(53,126456723390497),(54,4462429723612572668230359314784288),(55,8670987648568349089959),(56,8486502173637977514081),(57,16711991489),(58,74357129247075501364994195),(59,14966521945),(60,240186967199484578607015387161),(63,22016477896246738007194904122339998167897326485529),(64,132505983500321),(65,581901641051375349851271397521),(68,156546007458148055864755836975851614969878),(71,131952066846832),(72,132506923376816),(74,2620641128923877560223025452622002752546144281),(75,21468292128143739750785224891804930131670576922649),(81,596758129821416697577467207712),(83,1080981568917536880),(84,1117015315416547353),(85,14362878139),(86,1121502422638133416),(87,40878223535354050572792192319597207697),(88,1040432129908039794),(89,185597008849872498642230590181382296490850001285750806),(90,864793393640194081),(91,12416499854),(92,9187482970184066859122),(93,103366643744922),(94,214036185039945389884543622185169514101459907418177551),(95,6509830169),(96,132506923311292),(98,41210489731766357379974837376227991574),(99,614089290961820442122248937536),(100,916177787583101432530488442964),(101,4868169523248513226382540781387807),(102,105563720392737),(103,8855495621700815659120),(105,74962071826275776421355634),(106,1058472916696178721),(107,14967062686),(108,1117015313335869465),(109,1080984317696565360),(111,102814874386546),(112,127005405356167),(113,93702598165047054264844328),(114,1116976275706552375),(116,869281600038445086),(117,9135466939254122107373613117001444179679960571926),(118,614089292105680700978210742297),(119,616566985868110791848290877585),(121,999887088878067851),(122,135801901146166),(123,299616248301339463385859964953),(135,39050758164981451116393315537441447958),(138,1085496718316486770),(139,15503646784),(140,4888642616122210995373135622987806),(143,1117021914834862194),(144,9150589483134213095449),(146,5030589768856455587134707339624473),(148,1058466873409265803),(149,5030488239636911673812072498724889),(150,999886538988011665),(152,120409476186166),(153,74357830218845600034471991),(154,1085469776657129530),(155,296761784576924430850207835536502039183385),(156,106112536551457),(158,164715609056293214608402239853931062886425),(159,9187518997881440100524),(160,132504104444057),(161,8892199938322919743542),(162,132506923581645),(163,19915034025688833434291163847892609296730515775510),(166,164715609056293214607369159134857245483030),(168,128658028806316),(170,14228750536),(172,8855256894083166822423),(173,1058465771414241334),(175,539800194772803118437390622753),(176,299607786041985620508739362830),(177,126034796857414182844719159),(183,7121163875813977866264),(192,255044967790932804960025493521),(197,14429937823),(200,132506923385005),(201,132506654679182),(202,4462669911486872350414054800654482),(203,3383607),(209,128655746646049),(210,869282699617181726),(212,12214255649),(215,60147638590542702428028950),(216,9187537021627878678642),(217,69521130658506892114133023),(229,26297162157915291007500302),(230,819734300642762767),(232,11437526309087280939033),(237,131951194357894),(244,16644915320),(246,39881261899389527615105451885873848345),(251,3579082724898160951313),(252,8855301933377975492641),(257,8855139778499468075025),(260,105563586494497),(263,129206173663400),(272,106115489833105),(275,29319845736435318991872026),(277,15704924332),(278,36574175444400187866800160),(281,11806461178465904492561),(282,1085490118025093273),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(288,39881261899389527615064919489227513878),(289,1000285777286429109445917474850),(290,92918531571846),(291,95117554827398),(293,9187564038826791084185),(295,194620672491619),(297,11584848044704326213661),(298,1324114368224616454),(302,7121289976053519622177),(303,9187519002831188582569),(304,129362183934674533876162586),(309,2765619107595204950145381918234197714673066010),(311,1324114368828596230),(316,277330306866150144393750085666),(319,1107986125526737046),(322,9187496484833320444018),(326,69823694294474845706305651),(328,34155733486830477442940945),(329,8892371075658583056529),(333,1085496717779329197),(335,1121499123901980838),(336,9076766460451847463027),(340,299616248522722925113529073690),(341,16617317571327355649384538369299767306),(342,1053944578930204810),(343,29318849468124207614500886),(346,14351814606019314769930),(347,102816216883354),(349,131952939434063),(350,15906201768),(354,240186967199484584104573526038),(357,11806461178467179749408),(358,127005002817671),(362,284745856257174233466464870422),(389,86871888822305),(393,1581239),(396,75264524642103370091905196),(398,102816619585650),(399,1823976541990764550),(400,102816350888050),(402,102266796662899),(403,100067571810419),(406,72846451466280099056984097),(409,4766915968734585979564082393727114),(410,132506923385019),(414,136903963148402),(419,616563963369134864528970277043),(421,16107307089),(425,1085487918330298423),(428,97316510761024),(429,1824012830304206920),(431,842273745968218226),(433,14362820694),(434,1747451636638908488),(435,69823694294472646683066483),(438,1751918947952836614),(440,86446866914381592246091807),(441,7870367244415686452791706793541649),(442,130872344585080843985477654),(446,986392234793762971),(447,1116971880478400527),(448,8523413693229826498733),(463,6511203194343999572902320936321046),(464,1769933346462318598),(468,1117025213437550707),(469,1085494518151979123),(478,217903744039531901117022855190),(480,616563961856321681208038318158),(482,34155069282441684479819793),(483,10588976087196347531296),(487,129758144454795),(495,824242854582894678),(496,131956832157786),(500,15089702383366206349318),(501,579412155650027063224675123222),(503,240186967199498103152007438358),(509,119311441690777),(510,53500243579517186164908054),(511,11409694735),(512,8191178614880561406016),(513,1085497266796888209),(514,122610177523826),(515,19647258430245742634549270),(516,19647110820264355939172366),(523,6862900447730471485473),(524,120410953392282),(525,14832853192),(528,9150449853955188408377),(530,1085496717980983455),(531,1040451924875534483),(538,23575307942155871548686342),(540,3579060206902305873945),(543,8855274924974552252467),(544,1085496718249377907),(546,1085496718316494962),(547,8523395679382079324310),(549,986406529921056882),(550,132506923270320),(552,75264118777704949516443762),(555,999886538988003467),(557,14315123814493904920648),(559,1085494515064889479),(560,716157013416132753),(565,571995703844800877012016373875),(566,4888632709881555368296136372732039),(567,131953677172794),(574,986406530055766216),(575,100616723685511),(577,74962293209729256947843214),(581,71032619992476889564397682),(582,131953946181746),(585,14362001467),(587,12281847872),(593,931005267003885418454130303032),(594,132506923434129),(596,1080969474289303585),(601,15906095134),(608,963870386419859479),(609,14295900304),(615,80273610948623),(617,1085496717980950733),(618,869291496448450713),(620,129205166882958),(624,120410953375858),(626,132506923581658),(629,581901642158441217897450758258),(630,132507057324199),(631,981901281160478835),(633,132506587971699),(636,11806758473767282212896),(638,981886983817388059),(640,4990042282019808936601927029932147),(644,8670987650769452753010),(645,75264524642103368145567896),(647,968391028141899890),(648,1040451375052095567),(651,1121520566325100658),(654,1121528813869957288),(655,529893348768457662137108791310),(657,6369444181292312450041462837887002),(659,1053962171182604319),(660,106114483200153),(663,981886983951990811),(674,8671010163816297185394),(675,127005069992082),(679,1121525515335155826),(687,72846304004942242701181104),(688,9187537021628348547231),(689,1121526064285843656),(690,549708852911251646710138282073),(694,74962477438437426713411718),(699,1058468522676854957),(702,135255635443881),(703,1108009763550158962),(709,67103463626397585247453299),(719,66196547657538609962229900),(720,338961119060046693538536814365040917602326),(725,1085496718316519597),(735,1058472920656183410),(737,15705333875),(738,129208120270962),(739,15705358563),(740,11879456907),(741,3579064710499651502097),(745,136355146047575),(747,14832836817),(753,14362001441),(754,4464575984432851640345),(755,1058472368484516013),(761,7626953570371634206016490975977494),(762,121510733349021),(764,8892371083906531066025),(766,136903761952921),(769,1035930179481075739),(770,1116998271308333089),(772,21468381337935498610586276521025255709665195712534),(774,7084369466306188484638),(776,14832697501),(777,18136064199188913963876374),(779,859166961513258265664530341919),(781,37056652398461499293003161629575200882),(782,1116998823077740696),(783,4665429634035850269335508341833760),(785,12013895848),(791,129207784521896),(792,1108009760999751763),(794,8228112634874803667008),(795,999919527893991578),(798,337600155664732782546396386587637472485455),(801,8523413693229624975475),(802,846779545558401166),(812,1819515829223211086),(816,36574175444400737622622240),(817,83567246057496),(818,1121523315976691826),(820,8892393622248183169194),(821,12953460871),(822,71032619992486236486975602),(826,16107987058),(828,4868238865723254535751849076211744),(830,117110606110834),(832,135806129561714),(835,134705409843314),(838,135804921471090),(840,132506923147430),(844,999886538786676871),(845,1108009767241400434),(847,13872496542212319518776),(849,132506923434160),(851,16712114290),(852,1117024663345242191),(853,15503966322),(854,1085481871016788110),(855,136355885252723),(860,16577781874),(861,16577650802),(862,16577388658),(866,9150697576126098096243),(880,11812569256),(884,8670956103025092583478),(885,8671005665168029302957),(889,11806974655895244832800),(893,1035927981665894568),(895,14315123789751604543522),(899,3449143),(900,16107946098),(901,3514655),(908,1121528814138777714),(910,3514649),(911,3547417),(913,1049465169229775018),(915,1121528813870227601),(917,3383583),(920,1116998272918749241),(921,3547423),(922,14499591230488700059682),(923,10604134430),(925,3187043),(926,14899667058),(927,3186983),(932,9076843046387410714833),(934,131951999467550),(939,3547447),(941,3383611),(942,3416379),(945,13872496542762679066649),(946,12618117929805699014681),(949,1121526064285810802),(952,3547457),(955,124807254859944),(957,711649014735487006),(959,12618009843414642122777),(962,9150449851753615007760),(964,134156190752941),(966,3187027),(969,3383639),(973,3514711),(975,1080944184179867760),(977,11544125608),(978,1058468519522664607),(979,3514715),(980,127008224493664),(981,1004403884255707304),(984,3514721),(985,1116972981198831736),(990,1085494518957654185),(995,1004397286179201138),(996,3416435),(997,8191340768109532520602),(1002,15637774478),(1004,3914940843157395123115444261830678),(1007,3383667),(1012,864778549428609057),(1023,127005875388566),(1024,132506923106446),(1036,11544101006),(1043,8523400162088167030927),(1044,9076779986643154436210),(1048,12550660235),(1053,8523400165387574386835),(1075,11879669928),(1084,1121528814138654798),(1086,864771402066083904),(1090,80273610948686),(1092,105563720712225),(1094,11544101031),(1096,80273610948704),(1098,10551893412126692392977),(1100,1085468127524110502),(1104,1004403333761540246),(1105,1085495067773821104),(1110,1121528813870317752),(1114,16174702769),(1123,539806541522675632447970295863),(1127,1058472920589369458),(1140,842271545871089778),(1153,9003096604687772131504),(1159,9150670557277448773747),(1163,1085496718316454057),(1165,11879456910),(1172,129206173704365),(1186,9187559541273403990130),(1189,15436898419),(1193,8633945523490546614432),(1197,136351992373368),(1203,8670956108524597166144),(1205,131956831666206),(1210,2629919),(1211,127008492757179),(1212,842266599142613106),(1213,1117024659184681049),(1214,10551947470165694996502),(1218,3449209),(1220,8892389116448995672233),(1223,26599578134303431016497166),(1224,36574286124865180886564896),(1228,1017928977057505394),(1229,1085497268072161425),(1230,594245071879327059109264850984),(1233,129205166981262),(1234,8892389110400876626034),(1235,132506654687401),(1236,74357461265927187211624563),(1238,86441553801713007995387935),(1239,8855301932278463569979),(1245,96722957958226299228446752),(1248,11437526296992653131814),(1253,16375980203),(1255,132506923434153),(1256,128653061644312),(1260,19647258394216945615552526),(1262,15503966423),(1267,2892097),(1268,1445708812874547232),(1269,106114483224721),(1275,1116992773347090489),(1278,127005875372202),(1281,284752808613717738307371589654),(1282,11843354666614263267366),(1283,284752808613717738307371589657),(1284,105563317993505),(1285,134155653832872),(1286,3449175),(1291,9150287688076464742427),(1292,819735405792378934),(1294,12953428128),(1295,126456051654710),(1298,1117010367546597430),(1299,131957100593242),(1301,16107421726),(1304,16107700288),(1306,36574249186331140179812377),(1307,999886538988003475),(1309,136903694680178),(1310,12987052816778924843040),(1311,1117021912754765944),(1313,8080642278820653785222),(1316,7932852140254388469906),(1317,1058472368484376715),(1320,1117022464725647475),(1321,105563317084184),(1327,131951596527640),(1329,136904768684146),(1330,1085494518957400233),(1331,1108018014988058793),(1334,26599578080260235488075790),(1335,131957100101662),(1336,2880342351894699334834249099640858),(1337,127005875323022),(1338,15436333086),(1339,15704768542),(1340,15436611648),(1343,15436791894),(1345,1035948325248360595),(1346,9150670557827942449320),(1347,1040432681274564761),(1348,12987016787981636984849),(1351,132505715417264),(1359,2332704912893443004169322554933270),(1362,106690950599804599530684447),(1365,1121528813870252205),(1368,129757070663794),(1369,69823657419017042332819571),(1370,1053967119858139305),(1371,55616491363022193669849224),(1372,455612715245090992391564951686),(1374,9150639008432972570679),(1380,19647258443765338347929626),(1382,129207784136843),(1384,1085497266260017296),(1385,8523233532200489115763),(1387,132506923581610),(1393,134156593750236),(1402,14765490293),(1404,132506721820814),(1406,11409891470),(1408,1053944578527420558),(1411,9187564045425672847533),(1414,16107651130),(1415,1116998272918601785),(1417,9113412235774139252814),(1420,1396207697464320022),(1424,119860794843279),(1425,9150670557827942711496),(1428,96723068665775011412770848),(1430,129203757637771),(1435,842273747041992818),(1436,1108013067185963177),(1439,1085494517749383337),(1453,2028466290842674116885172300431366),(1454,1108012515953549478),(1456,8634076146574324023500),(1457,16926990841650492131688462),(1460,16712081601),(1461,1121528813870252208),(1462,29319698144468883111936022),(1464,122058005798966),(1465,132505111232617),(1469,29319698112917294823981070),(1470,74962403881174953736159346),(1472,74355800919345115539062899),(1475,129207784661197),(1476,999886538719543441),(1477,132502762283147),(1482,16926990841650492131721238),(1484,29319698112917294823981078),(1485,26599578080272879938953242),(1487,16644964472),(1492,11812429963),(1493,16711925874),(1495,8892393599154747941024),(1497,74357424408491479600349393),(1498,8670960620924479029388),(1500,10551929453568162258970),(1503,4503237210804313755287719671758870),(1507,129205167005838),(1511,136903963025522),(1514,36574286156395326617550880),(1515,1085496716571312273),(1516,8670969634171383144587),(1517,11437373169657520209951),(1519,9187347830307059146785),(1524,102815948218507),(1525,999887088878010507),(1528,596758433233301074223644999712),(1529,26296202859679909463449626),(1530,15704997946),(1538,96768433021074),(1540,1085496717980942540),(1541,15503966391),(1542,8855121781696299016225),(1546,66498742295524109997809816),(1550,128658296782878),(1552,131957100298294),(1556,1040455772025577638),(1558,1085494518957662409),(1559,12214657078),(1562,65893393987035604224016527),(1565,2398324455051618361358),(1566,1035920833631797281),(1567,9150666053125984845939),(1570,299610809352780439751368302624),(1572,136904768422002),(1573,1819510327235371014),(1580,8523395679932774531207),(1581,6899902032168378056819),(1582,74357830295411194901184713),(1583,1058472918575620231),(1587,1855518784363036704),(1588,74357129089431368774181011),(1590,74357276780479199505956978),(1594,16711999710),(1596,1085473625417654417),(1601,9076843046387410739414),(1607,846779546498056307),(1609,129207381631133),(1619,1932097572362125344),(1626,1121528813870096557),(1629,1117025214511390934),(1632,1004420377198420115),(1635,10551929453568162258958),(1636,7932964726946336424000),(1644,100067102228534),(1646,12987052816778589241376),(1649,1108012515215155369),(1651,1121523315305160857),(1653,12618090910408166268950),(1654,12618090910408166268998),(1662,86871284777103),(1663,16711925943),(1664,8191178615430451503246),(1665,111611974123661),(1667,74962256293718163120111782),(1669,9150670557277515841651),(1670,15704965174),(1672,129205167079578),(1673,8892330530616881914001),(1675,106114013339790),(1677,1053962170041901149),(1679,132505849405495),(1683,1121528813064659058),(1685,1117021913157574771),(1686,1400667868462891030),(1690,15436529718),(1691,16107618358),(1696,8892380109250009637006),(1697,132502762373262),(1698,1035927981263011974),(1703,710606902247952746125117874198),(1704,132502292406414),(1705,106114214731921),(1706,284755528844462396549617623062),(1714,127005405561001),(1718,869296444452053046),(1720,1035933478015475745),(1724,4990044759108075033841701747089430),(1726,1117025214578606253),(1727,114912589840528),(1728,74356723270068946821365875),(1736,127005942538390),(1737,80273879416966),(1740,6272586602631016144947),(1748,11437499272096421175334),(1753,16644882552),(1756,16107372568),(1758,132502963167313),(1762,105563720646689),(1763,837756402579128347),(1764,8855274911783164182555),(1766,132506923581613),(1771,102266125484090),(1772,999887088878010503),(1773,999887088878035079),(1774,986376289995923603),(1779,842273197487636595),(1781,9076784491345179459782),(1782,94569275572254),(1785,105564660367424),(1786,1107986125593714823),(1788,1085462629093466258),(1790,102816283992218),(1791,9076838540038198575238),(1792,1761394),(1796,131951059804241),(1799,74357129084918423297974419),(1802,136355616964781),(1803,129207784399021),(1804,15772434605),(1806,131947905556497),(1809,132506923630768),(1810,8486335539904827965599),(1829,1058470171877269642),(1831,129207784521915),(1832,9076635854411373011059),(1836,8670811972445465002098),(1837,96768365830279),(1839,11812397191),(1841,9187564043226314358984),(1842,132503030710302),(1844,75264709168094750700929176),(1845,8670969634721742692491),(1848,12987016787981905813536),(1849,1053944579198648486),(1850,128655344214185),(1851,27506087995559712257204238),(1853,136905372786861),(1857,990912328101421083),(1858,1117024664621359272),(1860,8338910223695779127410),(1861,134156593750204),(1864,129207784521867),(1865,102815948218510),(1868,136349643120727),(1869,136353804386393),(1870,995415927058317345),(1871,963853889651286094),(1874,869292046137147422),(1884,963873136808820790),(1889,8006850813222590808208),(1894,837756402579759239),(1898,702640713217220636),(1899,9150449851754554531870),(1900,8892375590254467743915),(1902,1117022462510735475),(1913,8191178615430451536019),(1914,127004935708817),(1920,8191178615430451511449),(1922,9076626847212521013386),(1928,136350985945208),(1932,711653962940539014),(1936,132505916514461),(1938,15235121320),(1941,132502560841870),(1947,131956831862838),(1950,1121531561172869304),(1954,15939103901042480971832),(1955,127006546411689),(1957,986391134543888539),(1958,299616249703454172812820086813),(1959,8191178614880561422481),(1961,1040449723772100767),(1962,11437499272096421175318),(1963,1035930730847666349),(1969,94569275523096),(1971,128654404550762),(1972,1004403333560213654),(1977,11544100942),(1981,11544100960),(1983,1117025214175879373),(1984,1917158),(1986,105563586428961),(1995,94569275457552),(1997,126455381295206),(2000,16107913306),(2001,770202957992124550),(2003,94911671576630870917136428),(2007,132502560956561),(2008,136354877866097),(2011,9076626847211648532614),(2013,1085496718316085393),(2014,130307631538349),(2015,720663361889706119),(2018,9150621010532305518689),(2020,129207784661131),(2021,9076635854963142344819),(2022,716158662683549838),(2024,74962477695182193261224102),(2027,999887088878043281),(2031,129204428611723),(2033,9076838540038198575247),(2034,999886538987937931),(2038,132505513893974),(2040,1085496717511073962),(2041,596758430023418982762189094944),(2045,206716307021912),(2046,1121528813870080173),(2048,9150666030035837517881),(2052,981871590655615111),(2055,117661771554950),(2058,8043618185727237677083),(2060,113643491624268673533354039),(2061,1085496718316142761),(2063,986374640459890766),(2072,8892123369431062618246),(2073,129207314784443),(2074,120409074057355),(2076,12765583798204147130397),(2079,14362746966),(2080,132506923581627),(2082,6346436652964566917135),(2085,106114483224718),(2086,8523413698179507732623),(2088,702640713217089569),(2092,10201391128),(2095,94569275555868),(2100,111829881506892948957519927),(2102,1884256),(2107,131954280882240),(2110,136355548954703),(2117,124807523311784),(2122,132506923516077),(2126,8670956114573656211590),(2130,106114483200033),(2135,1085496718316282025),(2137,1116976276981882958),(2138,9150566947541339070491),(2139,106394622395774242019573792),(2141,11342585991),(2146,1121502421430018193),(2153,8486322015906839584791),(2157,284753715345052498618726211606),(2159,614092616614777675253462270102),(2169,8191178615430451437703),(2173,824252750724522122),(2175,29319808829438023770046493),(2177,128653330079772),(2183,1966176),(2185,842273747645841542),(2187,1966310),(2188,128658297274458),(2189,864776895597092923),(2192,1116998821198667928),(2193,106115490054317),(2196,14631141544),(2197,16108011616),(2200,1117010366876155993),(2201,1117024663345430617),(2202,132506923622569),(2203,1117010367815032890),(2204,106114214789273),(2205,981871590654828571),(2206,1022573837773095336522956595222),(2223,614092617278932527193330368646),(2225,105563720106017),(2226,999919527893639322),(2231,8191178614880561479833),(2235,71032730830567869609361547),(2236,16108044367),(2237,15436562490),(2238,8892384600202501554342),(2240,132503433461929),(2241,1117025214511497389),(2246,86871620321313),(2249,105562780581921),(2250,15705047104),(2256,15705260122),(2258,70730536107026071684268170),(2262,1966314),(2268,124807523049625),(2271,105563720744993),(2272,1917024),(2273,53497365864910495131287566),(2277,999899733798363233),(2282,8892389116445841531050),(2285,217903744039531901117022855194),(2286,8523418181985845526698),(2288,1121502420288798744),(2289,15436283928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5414781d307f1 0x13940608e232116 0x29e40b5c2fb212a 0x4f420e810f222e) (w 0x5e602b802101f6 0x5e4470816b1f41 0x47c04a80ed02b6 0x49405480d900ee)) (q (w 0x19bc276917c812b 0x2e6420e84a114ce 0x25b44b182fb1736 0x21c4326865302da) (w 0x22fc47888d912d2 0x15c01086f51272 0x12845b986d081db 0x1cbc5cc82fb130a))) (q (q (w 0x2154610897d02da 0x47e45788a5114e 0x299c0adcf211e49 0x29bc60e88331af2) (w 0x4f40a68597083a 0x51c08f86f5026e 0x4de2c880570042 0x299c02b86f50265)) (q (w 0x289c88c801b083a 0x222c49788611192 0x51c08f80b3026e 0x1dc37a84c101da) (w 0x15c054802101b2 0x4652076c095024a 0x7a48d68d0d00fe 0x1dc092809501da)))) (q (q (q (w 0x1fe02b80a90042 0x36cc04ac5c50a11 0x3b44fb809681db 0x25e05480d900fe) (w 0x242432b80951265 0x25e03f80d9012e 0x2ea076c26b0e99 0x346c6bc81750eee)) (q (w 0x4f407d80b3083a 0x7a47c0857d1a1a 0x27dc04b81212342 0x8406c80770dea) (w 0x25e03f80570152 0x23c2059c0ab11c1 0x3ae205dc0570156 0x25c03f80570152))) (q (q (w 0x18d400c8858823f 0x2ac1b7887b11ca 0x19b200cc0570732 0x445c53c82fb1496) (w 0x4f420e810f0032 0x2ec08f80fb06de 0x2a401080d900ee 0x6604b807f00ae)) (q (w 0x15c00c80ab2329 0x25c059809700fe 0x151200cc05700fe 0x1d5c0e884eb04a2) (w 0x43c20e87650f3a 0x15c01080fb20da 0x1fe8e088b106de 0x25e379897506e1))))) (q (q (q (q (w 0x1fc8e0809520d9 0x36403b8019128e 0x15c05540198152 0x10e409888a680ff) (w 0x1cdc02b80211156 0x179448840958b5e 0x2ce1b7841d021e 0x4ec05e819f0b71)) (q (w 0x1e4c399871f0f5a 0x2e6c536801b0f3a 0x3dca00dc36f0efe 0x2cc2be91ad06a6) (w 0x1e448688830036 0x1bd439b812b012a 0x15a401080d900ee 0x15c00c85af0982))) (q (q (w 0x37347bd40198152 0x19442e289430f7a 0x6448591c120da 0x2fc00cc05701b2) (w 0x242c288906c80f3 0xc2a03cc07900ae 0x16bc4448095a242 0x6600c81e700f2)) (q (w 0x9940428d510fd9 0x6cc6a781c9112a 0x208403b8651105e 0x64331882500ae) (w 0x1e600c881f1022 0x2a940e484990b79 0x17cc28c40a99a9e 0x2ce4c28707141a)))) (q (q (q (w 0x1dc0548079102d 0x207c40880571042 0x1e600c8663104a 0x128425584a5105d) (w 0x108c0c08b6d0fda 0x6403c881a8177 0x20446c881b280f3 0x15c33184c101e2)) (q (w 0x406a05ec019103e 0x2f41cb81b304fe 0x204437a8651105e 0x6440d8663103e) (w 0x15c03c84c101e2 0x2f632b882a80f3 0x207c32b80231055 0x13942e280bc81b3))) (q (q (w 0x207c2d78651105e 0x1e600c807901b2 0x2fc43b784a1194d 0x5ac41740d99376) (w 0x15c03c85b30ca2 0x42bc7b1410f8032 0x47e6958651105e 0x20ac08f844514bd)) (q (w 0x43c2d784c10176 0x2094189882100ee 0x207c00c805700f2 0x16bc04a40bb8032) (w 0x43c40f409583ce 0x6403c80bb012a 0x6440f801913a2 0x1e62e291c08033)))))) (q (q (q (q (q (w 0x25602b813f0f55 0x305205dc34702a9 0x1411484c30bae 0x3bc555850b115a) (w 0x3b0a087c01900ae 0x2aac07788ad1e7a 0x3be00c80570dea 0x183c2e28c830361)) (q (w 0x35a08fc0570dea 0x2c641ba41218382 0x387400f8434824b 0x3ac503816902ce) (w 0x242c61d836917e6 0xc54486888311ba 0x29c69b8b0d0ca2 0x3ae1b180f90382))) (q (q (w 0xd9c1b083fd016d 0x45c132825f1f96 0x43a095c0570dea 0x3ac1d5851d0722) (w 0x70400c80770256 0x15c1b180f90242 0x3e67fe851c81d7 0xa7a087c0570756)) (q (w 0x13e2095c2650782 0x22ac1b4837112ea 0xa9c48388dd0256 0x43c05391ad0ca2) (w 0x3ac0e0801900ae 0x252c269887881d7 0x41b421c8f810032 0x445c53c805714fe)))) (q (q (q (w 0x153a075c12101d6 0x233c28b869b0176 0x171431784650b02 0x147205dc6f5023e) (w 0x2ec8d6857d1a4e 0x48400c80570dea 0x1c6400c410f81d6 0x3ac0878f81222e)) (q (w 0x2c1c6f640eb8242 0x29dc51583ab1cca 0x3ac011801900ae 0x4ae2129116821f) (w 0x252c0758a751f02 0xb7c4fe410f821e 0xd843da877107ce 0x272c2c88e690b72))) (q (q (w 0x15c37a86a7179e 0x199203bc01900ee 0x45a03cc01900f2 0x3a241c0407780ee) (w 0x4c601c809500ae 0x32d453185d70679 0x4c433a86071556 0x1cdc2d78039012a)) (q (w 0x15848d640958032 0x44a41c880ef0263 0x1cdc2d78039012a 0x25608780eb0032) (w 0x16bc01c90950f8d 0x25453a8f81222e 0x25608780eb0032 0x25408b820d00f1))))) (q (q (q (q (w 0x22248e080230ac2 0x1e604a80bf0032 0x3ae476835916d5 0x25403c80bf20d9) (w 0x35c5b4813080f3 0x25603c83130032 0x43e7b9851d0575 0x28ac58682f30b41)) (q (w 0x1bd42be8b690156 0xc4c02b84c10032 0x168405688c48263 0x28ac053865105da) (w 0x4c40878b69235a 0x2542d784c10032 0x25603c831300ae 0x15c37a811f0af9))) (q (q (w 0x2b617685e6814f 0x25403c80730031 0x645b48078812b 0x42948628f7a823f) (w 0x645ef830b231a 0x252098c09500f2 0x25141fb405f80be 0xc4c056413387aa)) (q (w 0x1e43538788815b 0xe402b86f51052 0x4c42d7805f0032 0x2540f3811f0266) (w 0x15c37a882900f2 0x16bc02f80190072 0xbc4583405f8262 0x195441683ab1ec6)))) (q (q (q (w 0x17c40f801900ae 0x478c02f881f14be 0x256202807980be 0x1f1c07780770721) (w 0x17c5298825012a 0x36e400c80790072 0x1de02f91e300be 0x6432a80bb1059)) (q (w 0x17c03c8077103e 0x1de02f881f017a 0x17c40f865123c1 0x8da00cc01900ee) (w 0x268c0c6818f04ce 0x73202fc95b147e 0xa9c0e4837107fe 0x95418f874280ef))) (q (q (w 0x1443a48b6a80f3 0x25602b86f50c0e 0x14404a8b071e49 0x37b2028c01919ce) (w 0x1bd4132846b1352 0x2ee011801900ae 0x194446a829b1bad 0x16cc5fa88c508d6)) (q (w 0x2f600c802300ae 0x241c3288fed2265 0x150c02f40ef80ae 0x3be077805f8ba6) (w 0x411208fc057207d 0x11bc0e483ab05e2 0x8c02b86511a9e 0x4ce7de8edc8263))))))) (q (q (q (q (q (q (w 0x245c671834b035d 0x15c37a8f730456 0x45c0988133026f 0x994146811f01de) (w 0x8c02b85b3017a 0x26441d81da823f 0x246c2e489a905fa 0x15c14680190dea)) (q (w 0x55c5bd413184ca 0x22d415b80850696 0x36443ff88a1016e 0x3bc098811f01e2) (w 0x15c2d980bd051a 0x2f600c82650046 0x3ef417783cf0141 0x3f2c1b38f25016e))) (q (q (w 0x11ac7288dff0b86 0x6402b86f50732 0x4772077c2650046 0xa9c4a1904d1132) (w 0x470446586511346 0x99407780bd1216 0x2f601180570b66 0x3364178829d23a9)) (q (w 0x2f46868d370756 0x2a4460411f80ae 0x4c60839137118a 0xed40ab80850c89) (w 0xf8c0e281c90756 0x8b43b6872f122a 0x2a448c8b0f0166 0x4ce02b8021020e)))) (q (q (q (w 0x337450684950a35 0x465403b8aa50e5e 0x17c09988f111ba 0x47c08380230b66) (w 0x4ce02b80bd0042 0x20340fb85910c79 0x2464328896d020e 0x1824898413b8a86)) (q (w 0x25b41d5813b05fa 0x174c2a189190ca2 0xc5408380230b66 0x2f401081330262) (w 0x10d209dc11f00ae 0x5a41f38cdd014a 0x1db43d7801f02ce 0x147c0598a03172a))) (q (q (w 0x2a44418919161e 0x29618a8021020e 0x4f655283bd19b9 0x4ec05288f111ba) (w 0x41c01181330262 0x15c05e8021023e 0x1dc4ba86f28263 0x26ea03bc0570042)) (q (w 0x232c7aa81970ed2 0x4704328894300ee 0x251c471890b0e62 0x8408f81070262) (w 0x3f2a03bc057017a 0x1bd41c38265053e 0x14f402840bd8032 0x41c32882c511aa))))) (q (q (q (q (w 0x22945fa88c51182 0x22ea08fc0570042 0x316a098cd0d00a2 0x323c06d82bf180a) (w 0x8c1538051021e 0x45e2099c01919ce 0x4cc09dc5c3012a 0x366430441338ca2)) (q (w 0x43c64782bf1e96 0x339c02b8021054e 0x4fe09988ab0032 0x4cc09f805d2359) (w 0x170c73191ac80bb 0x15742fe9033027f 0x17602b801900ba 0x4ce01b81331155))) (q (q (w 0x47c099810700b9 0x17602b80bd0042 0x8c02b80ef0b65 0xabc067884e817b) (w 0x339c328805111da 0x15c24981070032 0x4c409d805d062a 0x4c2067c6510a7a)) (q (w 0x3ac3fc40ef806e 0x2a942de84a1095a 0x33c07781070152 0x15c02e84930ca2) (w 0x43c2bb86088153 0xc5402b8493020e 0x46b2067c01919ce 0x25606785c3012a)))) (q (q (q (w 0x3a0c1f740cf8a7a 0x64409b40eb9732 0x15c249855f0e4e 0x17f4232855b0aba) (w 0x1f45da40ef8032 0x3bc07584a10696 0x15742fa80cf08ca 0x41c18a82af1082)) (q (w 0x16cc04a85fd0926 0x4fc00c802300ae 0x237445580950aba 0x6402e80bd0152) (w 0x1dc01180570b66 0x3fc449487a280bb 0x156c2fe855f08ca 0x250c1d580510aba))) (q (q (w 0x17448591c10ca2 0x15c2d9801900ee 0x15c08c405d8046 0x1db44dd40778046) (w 0x12cc06c407d8166 0x217c2a18a2b14ee 0x1dc76b885500ae 0x28ac53b885910e2)) (q (w 0x39942af40778046 0x1dc028855d0ab6 0x17453b8a2b10c6 0x146011801900ae) (w 0x17600c83df1141 0x1bd47e583831bad 0xbdc4c440778032 0x2a61168936812b)))))) (q (q (q (q (q (w 0x2ce313862d0cd1 0x5ec2cf807b0dc1 0x2f5c43e80bd82aa 0xeac026806301c2) (w 0x640fd81f906b2 0x458c32885b303ce 0x1446e291bf00ae 0x2f444840cf8046)) (q (w 0x13403180e117ae 0x33c4a183ab05fa 0x648b185b30ca2 0x37148df805703ce) (w 0x1440d180510046 0x150c6bc40bd8046 0x3743028ed701e2 0x1ec19280b30632))) (q (q (w 0x5ec26f859f0b1a 0x17d43bd815501ce 0x6a40708bd70862 0x2ec17e804d00c6) (w 0x79c37a85b31456 0x37148df80570bc6 0x2164028802710c6 0x29dc00c8023017a)) (q (w 0x82013c023017a 0x1da028c05700ba 0x268a02ecdd704ae 0x1bc450847f0142) (w 0x3f2400c805d054e 0x136467e8c5a80bb 0x45ec1538e4f0b0a 0x70402e81c11296)))) (q (q (q (w 0x4347b4405d9296 0x28400c8d931002 0x3f2400c86f51ca2 0x150c0528d3480c7) (w 0xe640318a791b66 0x3f248c1805100ba 0x252c02b81c10b66 0x41b40139117004e)) (q (w 0x8d4370405d804e 0x41c01f40638032 0x150c86982c4807f 0x9c53c8db30cae) (w 0x41c03e40778382 0x237448c88ab0a86 0x18c7e4805100ee 0x16cc02e82fd2306))) (q (q (w 0x9c4a580570382 0x9c88b802720da 0x195c1258f9a80a3 0x373426988790032) (w 0x15c0e085b300a2 0x9c88b80271296 0x176013844080a3 0x9c02e85af14e9)) (q (w 0x146013911700a2 0x1762a18fb12265 0x21c476b866110d9 0x41c86d406390b2) (w 0x1440138f8080ef 0x1ee1788f5680a3 0x9c4a5812b1ae1 0x41b40138f8100a2))))) (q (q (q (q (w 0x31446c4027804e 0x27ac3704051820e 0x1f617c8d530446 0x9c059c0190002) (w 0x344468dfe8177 0x87c8dc9139001b 0x6402b86f50a52 0x2f405580ba817b)) (q (w 0x2ee01380570242 0x32023c013008d 0x448a006c0570dea 0xaf415c8a85071a) (w 0xbec18986fb0dc2 0x646a980c58032 0x33c0028120819f 0x6405d80270282))) (q (q (w 0x33c05d9116819f 0x1bec15c86e08177 0x9c05580ba819f 0x339c75240bb80ae) (w 0x150c3d3887104c2 0x44ec87f90390a7a 0x3a442b8833099a 0x8c431886110aa)) (q (w 0x15c01383130042 0x21c2011c0190176 0x218442b88331e9a 0x31426a8b6910c6) (w 0x9c189802105f6 0x8c00c80bb00ae 0x364011911681b3 0x1e9432a80408047)))) (q (q (q (w 0x3a410891391ee6 0x2ec01380230a52 0x88c0d240238032 0x8c2d780e90002) (w 0x8e00c80bb004e 0x9c431815f04b9 0x445a020c0190176 0x9c0f39139018a)) (q (w 0x640118041007a 0xf42d781a4807b 0x2ec013802303ce 0x9c02b80ab0032) (w 0x229446388d88047 0xf611a8018804f 0x20a2020c7570249 0x99401e80b11bf2))) (q (q (w 0x2ee01180570dea 0x440a062c0230229 0x346c622911b0776 0x46546868bf503d2) (w 0x2ec02b8363018a 0x36602b87a901ae 0x3504085857f08c1 0x35443568af90a8e)) (q (w 0x3bd404d8f2b0f8e 0x6406b80d91f0a 0x1ef206cc6f50046 0x37602b82f7156a) (w 0x3f34073809b1571 0x117c5c582470216 0x31406e87c70726 0x8c05d80d90422)))))))) (q (q (q (q (q (q (q (w 0x2da062c0d70032 0x3f448d28069104e 0x34c1328a870162 0x1a601180190dea) (w 0x16fc275825b0a89 0x1a48d6802300ae 0x1132034c0d7018a 0x42543d283db05ee)) (q (w 0x2c60348f8101ae 0x53c1418cbb1ce5 0x76412280e70296 0x15430d809f013a) (w 0x3854414803d05ee 0x84401180570dea 0x1a4058801901ae 0x1f1a034c069222e))) (q (q (w 0x86489c8023143a 0x1a600c80d700d2 0xe406b8e7b0f8d 0x1992058c02300d2) (w 0x2c401180690cea 0x389417891168163 0x1f1c4e58451070e 0x35c02b80190d4e)) (q (w 0x2c401180690072 0x2c617e840280d3 0x52c547850d0abd 0x40c40e981d902a6) (w 0xa641788faf1a86 0x1bd41c9882908be 0x2ec034802300ae 0x27c80740bb8032)))) (q (q (q (w 0x64c17b8a67167e 0x35c02b86f50176 0x91c0c189788177 0x1bd44148299059a) (w 0x316418802300ae 0x31412d86751a0d 0x1a401180570176 0x282c14240bb81ae)) (q (w 0x8c01c80b90d4e 0x2e603480bb0073 0x37d459b81830479 0x15c37a8e89063a) (w 0x2ada05dc0230032 0x73c6a282dd0052 0xadc0c181d703aa 0xa6405d83930df6))) (q (q (w 0x6402b86f51052 0x2f1a014c8310046 0x2ee01185c70916 0x20c405d850902a1) (w 0x15c01482490046 0xe403480b901ae 0x3efc00c402980d2 0x35c108817501be)) (q (w 0x1a400c80230052 0x32014c06900fe 0xe601185c51c32 0x191c034cab10161) (w 0xbf437080290046 0x2e6792800c80ff 0x401c807f2359 0x39ca03fc0290032))))) (q (q (q (q (w 0x96c17a90bb0a8a 0x1fc01180570492 0x1fe01480190002 0xa42d28f212359) (w 0xe603f80390172 0x15c2e280951a0d 0x46b203fc25b0046 0x25601c807f01ba)) (q (w 0x2541c7860f1891 0xe600c80230072 0x25631c82fd1509 0x188c10785810d35) (w 0x2ee01186f51e4a 0x640008095222d 0x2ea000c0390052 0xa400085a51926))) (q (q (w 0x3ac2a18db28003 0x371453c834b12d6 0x401e9116812b 0x6ac0a740018072) (w 0x2842c6802d034e 0xf3c6bf87d5134a 0x273c0488e23089a 0x32ec17b80550c72)) (q (w 0x2ec2d7801900ae 0x8c00285a51926 0x1ba4455402d8052 0xba43c2403d820e) (w 0xdfa050c3e507c6 0x1cac3d881c919ba 0x29e2062c7690ede 0x6f41da80c50142)))) (q (q (q (w 0x4274681804501ce 0x6401e80950b0a 0xe402b83630046 0x142d78dc50002) (w 0x1b2050c0290696 0x21c442a8ed70a86 0x470c4b340c590b2 0xb7416b83b5010a)) (q (w 0x31b4313862d0dde 0x25400582590b02 0x1bd4062803d0142 0x401c805706c6) (w 0x324c05d85af1b8a 0xd2c01180050b4a 0xf12002c029005a 0x1cc44018943007a))) (q (q (w 0x1447188631216 0xa42d78023005a 0x6000805706c6 0xa4011863900d1) (w 0x2e3758028800b 0xb67388a3d1231 0xe40008005222d 0x17f431f876a8003)) (q (w 0x8c00c8a3b0aba 0x400c8387000b 0xe3c05d40698052 0xa400c800b000a) (w 0xe40008069000b 0x2cda000c0391f02 0x8f411c89990b06 0x33041af400b8046)))))) (q (q (q (q (q (w 0x40d46fa800b021a 0x8c02b86f5063a 0x2ea005c0290032 0x46542e2807f1c2e) (w 0xe600080290046 0x171403f8e170019 0x22d45be400d8046 0x1314250869d0ce2)) (q (w 0x14642de86cf0bfe 0x1e743da87e31e8a 0x7a4083836b0082 0x17c24680391a1a) (w 0x15c01080290046 0xe6000800d0016 0x1fd425683c71129 0x8c39b405f917e))) (q (q (w 0xa401c80698b5e 0x36000800d2382 0x2647a588e91bf9 0xa645f48e9305de) (w 0x123201cc0290046 0x2c01180a701f2 0x287a006c001001a 0x1fe00680010016)) (q (w 0xdc4385802f14f1 0x2c010807f001a 0x347c080570002 0x146431886ce805f) (w 0x1042e3879d0fc6 0x2c3c2a18107012e 0xbc46e89191156 0x3401080230dea)))) (q (q (q (w 0x1a4000800b00ae 0x14006906d0052 0x3e04000800b001a 0x42ec06f4005801a) (w 0x46fc6e280390172 0x8c01485af000a 0x16bc002806b0002 0x2cc01440018052)) (q (w 0x2f405580058002 0x445a005c00100ae 0x400580190282 0x15c00080ab000a) (w 0x167fd89588003 0x1392005c0010e79 0x302a006d01b02b6 0x36042b240198002))) (q (q (w 0x44d46eb40238236 0x229432a88d3009e 0x44d40278f108053 0xe60f488bf005f) (w 0x56c82f804f1071 0x10611385910b2e 0x104458804f1e49 0x1060b684e5226a)) (q (w 0xad4262808d1ced 0x10c5ad845b0a6a 0x40c1b1853d0a96 0x2fcc01d80f101fa) (w 0xc541b58593172a 0x225c4a68d0d044e 0x5b432a80412382 0x44d46f9403b8002))))) (q (q (q (q (w 0x229c8ca8041809e 0x6401480390076 0xb5c4d487a28053 0xbf436082650526) (w 0x127424d81ca8077 0x6a408386170ae6 0x1814266816d0076 0x178c6e28889016a)) (q (w 0xa60e080290022 0xa432a811511a5 0x20b4078850e8077 0x174c2a6840706c6) (w 0x128433e806d076a 0x182c5338b3f1146 0x164468d8f670456 0x46546868227157a))) (q (q (w 0x45401c85272382 0xa400586b90caa 0x250201cc03b02da 0xa401c81150056) (w 0x44d479240298caa 0x6445784e5009e 0x42ca014c0292342 0x8e00089190046)) (q (w 0xd8a015c0010ded 0x2c3c18a8bf300c2 0x704462852f1156 0xee412140398052) (w 0xdb418f83730466 0xe600c80388077 0x1aaa021c0010d55 0x458a01cc0010072)))) (q (q (q (w 0xa601480390382 0x10242a582e51339 0x65201cc08b0b96 0x2acc05784ef0a0e) (w 0x410e86bf0a6a 0x18fc35786f080af 0x202c02b83fb0aa6 0x16442c985950072)) (q (w 0xedc0788363044e 0x20bc1da89af0772 0xaa48d6824117e6 0x22ec800843f03da) (w 0xa483e816d0382 0x21c15540398ca2 0x1ff417484090522 0x3c4559861100ae))) (q (q (w 0x446c1b1853d0a96 0x19845ca881f076a 0xc5407b82a9045a 0x220c48c88ab161e) (w 0x70401c8915121a 0xa400c8b0d02da 0x3e84014910f0002 0x70425440398052)) (q (w 0x33202bc0390052 0xe602b80390382 0x2fcc39686c902c5 0x28c202bc077135a) (w 0xa602180290072 0x18da01cc41914a1 0x2440aa89030a0a 0xb7c00083a9089a))))))) (q (q (q (q (q (q (w 0x44d468f8dd680d3 0x1ae00c8029114a 0x20e476a89e91375 0xeec37785910b4a) (w 0x3e5a036c639076a 0xe41b1407f895a 0x1fc2dd8cdd0b22 0xd0201cc1c702ae)) (q (w 0xc541b582a90386 0x40c18f407f839a 0x5a444186591156 0x27640e380390186) (w 0x1cac0cb87b100fe 0x1b41f287690ede 0x18e432d86210bb6 0x44d41788f7b1e22))) (q (q (w 0x2b4416f806b0032 0xe601483a90c72 0x347c09a901b1bad 0xe400c8029114a) (w 0x347c89a8f1080d7 0x28945ea407f917e 0x17ac2f48deb1162 0x336425085ff1c32)) (q (w 0xbf489a86a31c46 0x16240ab807f0552 0x1bbc34e8505076a 0x266c20d815515c6) (w 0x41d48639121e 0x39ac19987ca80ff 0x1fc035408d8002 0xe601480190072)))) (q (q (q (w 0x10b4251406b961a 0x3c41b18c590d7e 0x26141338f5517b6 0x1da43b6879f032e) (w 0x16c1f385a51cd6 0x16e00080450382 0x1f3c3ab826f1381 0x1ee43a1824f0cfe)) (q (w 0x1e7c00b83e9063e 0x45942d28e6b098a 0x55c0b481671b92 0x11444d86210382) (w 0x396c40540178002 0x17ec29e8e850b96 0x1e7c133842d18b2 0x3c42d28e6b0d7e))) (q (q (w 0x2fcc5ca89af06c6 0x16c16f80170552 0x11421f88bb2002 0x42ed907d0052) (w 0x1ac01c80190ca2 0x16e1b08fca802f 0x24642a1802306c5 0x8c02d86608047)) (q (w 0x1b0448c891504ca 0x169480f808c8047 0x3c44208c59088e 0x36a47aa825304a2) (w 0x418a81970eb6 0x1f2457a80c880b7 0x1e3412780e30ea2 0x1bfc2d2873b0e7e))))) (q (q (q (q (w 0xb9c1da83b72236 0x1da41f382cb05c6 0xd8c29e854900b6 0x2c3c18a822d0cc2) (w 0x220c48c80231156 0x176c00b8915121a 0xe401486210ad2 0x10c01c910f00d6)) (q (w 0x55c8ed8b98802f 0xd8c2a18107177e 0xa408b88a700c2 0x5c46e88e311e2) (w 0x138c43e40398002 0xfec664846d0a6a 0x4f202dc0010d7e 0x16c1b18543020e))) (q (q (w 0x11a408b88a7018e 0xa40e0803908ca 0x5c46e88e311e2 0x237483b8029088a) (w 0x44d47bd4017802e 0x250c04080399e42 0x7ec8df91630ca2 0x37ca02dc0170382)) (q (w 0x16946e28f211f76 0x5c02d81c1237e 0x16c46e90770052 0x47042e980a4802f) (w 0x16e0e083631a1a 0x2fd402d8c2d0835 0x6401480170b86 0x25b202dc017235a)))) (q (q (q (w 0x16a016ca3d005a 0x16e01481c11d3a 0x2d82035c52d1b01 0x30b400083a908fa) (w 0x150c052407f8b86 0x343403f81c106c6 0x7a48e08bf50032 0x16c00b8029235a)) (q (w 0x465400b81c10346 0x9947e54029802e 0xa4355405b8d82 0x1fe27980298002) (w 0x446c5648ecd00d1 0x36cc0d9860300e2 0x2b5c14a81c120da 0xa44a586f70d86))) (q (q (w 0x396c11c40698002 0x459417b84bf02f6 0x104428287a31646 0x1a42d28d0b15c6) (w 0xf3c6e68ad70752 0x4014894b0c72 0x1fc014917b1a6a 0x1132034c0291f02)) (q (w 0xa48bd407f87b6 0x41b4036861e8103 0xb7c17b82fd1e22 0x13c19d81c100fe) (w 0x2b5c14a84e500d2 0x1fe04080291296 0x1e8c17b80a31b65 0xa44a58ad700fe)))))) (q (q (q (q (q (w 0xa47c08069009e 0x1fe39f836480d3 0x148a046c6c30541 0x445a04ac1970eb6) (w 0x29e2034c0690052 0xd72034c0690052 0x25e00086bd2396 0x2da01dc0870075)) (q (w 0x21e00080972396 0xbf422680a307b5 0x31745914097809e 0x138422580010c72) (w 0xdc5d940998d76 0xf6c17b89cf0146 0x2b8c3778f250d0e 0x139431c86bb000e))) (q (q (w 0x2c3a003c0011f02 0x2ca201bc36b143e 0x26443da869d0ee2 0xdc5f884a119ba) (w 0x35f400383630a86 0x1e7c0906d0c72 0x1dc4439803b0fe9 0x174408380ff020a)) (q (w 0x26445cc8b7b0f6a 0x150c5f884a119ba 0x1a400580068077 0x8b407640078052) (w 0x44ac700836300ba 0x3cdc0348db30382 0xf84040816d0052 0x1a46d9800b000e)))) (q (q (q (w 0x55c1cf40078052 0xd8c01e85430076 0x2c403683e30132 0xdc31c8ab120da) (w 0x2046d98f810016 0x403480070052 0xa453c8029222e 0x7ec014906c800f)) (q (w 0x1e0148a79000e 0xd8a014c00118e9 0x467f403793ba 0x18e45c38ad08077) (w 0x9c41178078807b 0xc547aa8167068a 0x11e41ad8c4a80bb 0x16e42648437004a))) (q (q (w 0x263c002851b0b7a 0x1e618988b080d3 0x17fc1a286770d95 0x12848be867104a2) (w 0x261438387ad19ba 0x331c4c7872f0e56 0x16f2040c543020e 0x1c743d890b70006)) (q (w 0xed43aa801f0442 0x3941f583450036 0x50414a8251103e 0x220c6e382d905b6) (w 0x20432a8085121a 0x7a40e080650a86 0xbec3ec8169062a 0x46b41898d0d020e))))) (q (q (q (q (w 0xe2b491c117ea 0x20e43fa815d0b95 0xc4c0a08d6d18f2 0x10c42fc81428037) (w 0x130402f804d01c2 0x34dc2d582fb0036 0x70418988ab144a 0x9c4034401b8002)) (q (w 0x1c1c50687ad007e 0x2d8c397872b130a 0x13618a8107198e 0x10d43aa87b11511) (w 0x1760b3816900ba 0x7400f8d2d0689 0x207c03e834a803b 0x245402e80f71732))) (q (q (w 0x740e080cb1106 0x41c18a85db009a 0x17bc76c8bbe803b 0x1f6416d82d902ae) (w 0x408382fb0dee 0x7c00e8b9e803f 0x762ed804d010a 0xbec0a08a170fb1)) (q (w 0x150c48c865112da 0x6c083801d1d32 0x16f2001c3630006 0x44dc5528107077a) (w 0xc4c00188c5114a 0xac439a400386c6 0x5a402c83a3065e 0x9c412a87410742)))) (q (q (q (w 0xfc28d822f004a 0x26143838a0d000a 0x1cb439784d10eba 0x41c663898f16c6) (w 0xd8463c4005862a 0x28d45018803104a 0x251c887849f0116 0x1608380051216)) (q (w 0x57474c8141108d 0x1488782fb0fb2 0x232c1b18079020e 0x10c4ee85db0006) (w 0xdbc02940038002 0x5b42a181411046 0xbec3ec90b509fa 0x20e2002c1070626))) (q (q (w 0xbec2c88597001a 0x34dc4579015044e 0x6e1898d0d1156 0x3e8400d8077006d) (w 0x14200ec0010006 0x6c00e80370a86 0x7658680010006 0xc00d8005006d)) (q (w 0x32002c001003a 0x277401380910c22 0x7417d800517ea 0x400181c10626) (w 0x142002c0010d56 0xdc0b6831500ae 0xc18988b1125a 0x144658001000a))))))))) (q (q (q (q (q (q (q (w 0xe0008c750086 0xbcc17c82ed008d 0x4e2002c1e707f2 0x36465841700fa) (w 0x36c328807d103d 0xbe40708fdf03b6 0x443c8d6813903ea 0x33aa00dc0030382)) (q (w 0xd843cd8a9f0b6a 0x442f1800504c2 0x7040b683130352 0x178c18981a9020e) (w 0x4e417c8fa10022 0xc00d8b0d221e 0x3d1c02786e08037 0x1d443ae839d052a))) (q (q (w 0xfdc1b083b51eaa 0x70418a82fb000a 0xc4c0d4810703ce 0x6c00180110bc6) (w 0x1aac00181c1001a 0x3688b80038002 0x30200dc0031f01 0x340e0860307ae)) (q (w 0x120a00ec0030036 0x71c042804b0c72 0x984083870b06c6 0x3417d801b0fb2) (w 0x184a00fc01d0006 0x388c1da8723052a 0x1aec1b181070182 0xc4c00e801f0dee)))) (q (q (q (w 0x3417d801b0006 0xc4c617401b8002 0xc189801b116e 0xfdc73a80ce8037) (w 0x70418982fb000a 0x6c00681e70006 0x30f41c49058803b 0xbec00280ad0dc2)) (q (w 0xc0fa801d0382 0xc836801b001a 0x240c340803c800b 0xbec37b80c10162) (w 0x3600086391562 0xe002800322f5 0xbec1fc80550dc1 0x377474f4005809e))) (q (q (w 0x2c4c74f8111110a 0x1488b401b8ad2 0x45669176803b 0x9604d8d16803f) (w 0x28aa013c00117d5 0x6140ed40378006 0x40ef80271bb2 0x19ac00981da804f)) (q (w 0x9441fc8b2d05e6 0xc547aa834506c2 0x6e354801a807f 0xd2c2c4807d0105) (w 0x6c28c85bd098a 0x1ec401685910252 0x3c401f87550f36 0x34ac1b18b0d004e))))) (q (q (q (q (w 0x31d401b86f713ba 0x6e8878001003a 0x3c0c484690b15 0x1400d400f8002) (w 0xf5c51b861c8037 0x24642a190ff1082 0x4266808f0ca2 0x6646aa816e804f)) (q (w 0x940f080f10696 0x76c133809f1bb2 0x2cb2016c0011f42 0x9c016801f0be2) (w 0x1bdc0018a2b1f42 0x277463a8b0d06c6 0x6c00e910f0002 0x768d6801b800a))) (q (q (w 0x6c02782fb12a5 0xc1c5d7401b803a 0x13943408e8b2116 0x437b8639001a) (w 0x400d8708801b 0x3e0200ec01b001a 0x7400fc0010d56 0xc4c5b8401b8036)) (q (w 0xc4c00188550002 0x1d8a00dc01b003b 0x207c07280fb227a 0x5641b78088804f) (w 0x26140138651105e 0x2e7c2de87ad0f5e 0x31d44ee83631d36 0x8641899117161a)))) (q (q (q (w 0x6c01b821b0696 0x445a013d10f0002 0x37b2013c0270086 0x9c0278a75215e) (w 0x51425f402d8006 0xde17d86a30122 0x3a2c7bf83ed15a1 0xdc4a5868115c6)) (q (w 0x9c5b486390dee 0x400d802d0436 0x42bc7928036807f 0xfc00d821b009e) (w 0x3e0400dc02d004e 0xde000858e805b 0x79201fc00103c5 0x429a40478002))) (q (q (w 0x13600081de8097 0x376a028c00103c1 0x470740538002 0x15e0008bd880ab) (w 0x3bca02ec00118d1 0x486f405f8002 0x1a60008fe480cb 0x1c203bc00121e5)) (q (w 0x428040718002 0x1f60008fc480f3 0x3d3a040c0011e01 0x48b740838002) (w 0x22e0008fd68113 0x1a6204cc0011711 0x468940a18002 0x29600080f28147)))))) (q (q (q (q (q (w 0x472a053c0011a01 0x422b40ab8002 0x2be0008976815b 0x1002058c0011755) (w 0x409640b38002 0x2de0008dd8816b 0x2232000c00100e9 0x6c17d8e7304b6)) (q (w 0x6e013804f005a 0x32013c23d22bd 0x79c189802b0d8a 0x1cc88b801b0022) (w 0x694408400d9f02 0xc43181e7017e 0x412c44640038036 0x9677a809b004a))) (q (q (w 0x9400a8005221d 0xc00d81e7001a 0x16085804c8007 0x362e090690b89) (w 0xaa001c0030039 0x1c53a401581ea 0x25ec2de401b8006 0xfc10882131c12)) (q (w 0x1eb41f382df1cbe 0xc53c401d8ed2 0xe74036906c804b 0x26ec04b87690eb6) (w 0x4456b82950006 0x139419d802b0d8a 0xc5488b80251296 0x364a016cdb322f6)))) (q (q (q (w 0x3fcc66e404d8fd2 0x1ec4836806d8a86 0x941b589bb0ede 0xac35d80210c72) (w 0xb619d802d222e 0x134002c1710009 0x198c051805320a2 0x41b4039c1e7041a)) (q (w 0x292c001802d004a 0x36cc19d801b222e 0x160028f84804b 0x79c02980a31122) (w 0x14e029879e805b 0x1d62e885cd0cf5 0x158c04882f710cd 0x94269863915ae))) (q (q (w 0x445c27291171296 0x85c05140919296 0x9404880b0812f 0x218c2a18062804b) (w 0x2a449c406390e2 0x1840124091925a 0x1e7c05081588147 0x26443d68045227a)) (q (w 0xdac2a18cdd045a 0x2d41a5910f173e 0xcec518806302ee 0x2860018025002e) (w 0x27c0ab80f1008d 0x213c3cf82a905aa 0xdac1168045135e 0x3c050910f173e))))) (q (q (q (q (w 0x2c340108a3100c6 0xc01280170676 0x55c04a801c801f 0x26c03480b5006a) (w 0x23c5cf836b221e 0xee420f8278803b 0xb2c1f38ced2032 0x1a843b88793130a)) (q (w 0x26443da87ad0f5e 0x245400e834b19ba 0xdac2a1822d1136 0xc542ed910f173e) (w 0x28c4007809100c6 0xc00b8b0d0042 0x19e200ec33b004a 0x443c5cf8543045a))) (q (q (w 0x3c04884cd003a 0xcec00180211462 0x5c515400f8146 0x443a00ec003004a) (w 0x94007801d01aa 0x26ec4f3806c801f 0x184010401d8c72 0x183400ec01d006b)) (q (w 0x218c42c833b10e2 0xcb40278dec808b 0x3e9a022c863008a 0x1d0c3a280e3047e) (w 0x5c0224063863e 0x5e0078003004a 0x108400ec33b0039 0xcec46588d91182)))) (q (q (q (w 0x1160078003004a 0x3c01280030081 0x24b40068c088083 0x842d285a90fbe) (w 0x18400e80390ed2 0x361b5833b1376 0x164084810100c5 0x65c3ad83bb05aa)) (q (w 0x1da4010888f108e 0xcec4dd8061003a 0xdac18a85db0c42 0x1140078025001a) (w 0x3c012802f0082 0x7606a88e2801b 0x3ebc04580e11f45 0x1cc0168a0905fa))) (q (q (w 0x760f380a5003a 0xb67c280970411 0x94001800d003a 0x92006c017001e) (w 0x94014800d0086 0x2822007d1ad001b 0x26c0f387e9000a 0x23c0528052800b)) (q (w 0x79c606880b0406 0x340019194802f 0x960068bf4803b 0x34001800714ed) (w 0xe60068f80805f 0x1ec47a28dbd19b9 0x9446d487550eae 0x34007804f1ce6))))))) (q (q (q (q (q (q (w 0x10600e836b004a 0x10ec23c807f01c5 0x1a7c2dc8cdd04e6 0x1ec47a289c100ea) (w 0x1dc40cb87df130a 0xf9c3b4876d0ede 0xc542e9804105be 0xe48e0836b0bb6)) (q (w 0xd4006801d004a 0x340f480390676 0x2b404b8f84803b 0x2c040198237025e) (w 0x1401f805101a2 0xbc00e81e70022 0x3c006833b0006 0x44006801e8023))) (q (q (w 0x170c59c851c8023 0x181c359804f001a 0xe4021800f0022 0x211a007c015001b) (w 0x46504889100d2 0x56006801910a9 0x7600180071455 0x3400e803b1a6d)) (q (w 0x23b424b88a6803f 0x34da012c00d0006 0x1944011402f801a 0x9945c0808f0047) (w 0xce3619117024e 0xbc0128023222d 0x170c32191168047 0x1e7c5699116806b)))) (q (q (q (w 0x25b404780ab165a 0xbc01980350046 0xbc01d8025003e 0x2a0c5218a488047) (w 0x44c04c4025824e 0x99401280788067 0x9604681271702 0xba011c023221d)) (q (w 0x34d2011c0230016 0x27c043402f801a 0x1b0c01240358246 0xe609180b6804b) (w 0x22c5398fa30411 0x79c03b80050066 0x20c034856c800b 0x445c00180048067))) (q (q (w 0x3401181a9003a 0xc3289192800b 0x20ba002c0050046 0x24c42780a703fe) (w 0x79c03b879f0066 0x445c3608017011e 0x1c00288ed10da 0x3401181a90006)) (q (w 0x1740338fb6800b 0x1adc1c38081014e 0x2cc1068010802f 0x294c104819d0106) (w 0x460f38077002e 0x2240b983871e09 0x447c28a0900be 0x6a435b81e70006))))) (q (q (q (q (w 0x8c002801f001a 0xc0038014800b 0xec01740078036 0x45c4534011800e) (w 0x4200ac00d0006 0x1392003c0070052 0x43ec11c8047030a 0x98c7d7894b1fbe)) (q (w 0x1c04d82db005e 0x11a008c00505fa 0xab45d4802b06aa 0x5e00282db1c2a) (w 0x5a00dcfa30169 0x26c17e802f0022 0x4600280071f5e 0xf416782f71031))) (q (q (w 0x1470a84e515ae 0x467c080111296 0x3c9401b862d2301 0x109c0c28d810c86) (w 0x1a44596856d023a 0x1c56986c1000a 0x5241cb401784ca 0x3d4c02a8001003b)) (q (w 0x170c5328643004a 0x3c3608265002e 0x1400880070006 0x165c0b28a708003) (w 0x205c41c854d0776 0x229445888bf115e 0x38400d8d5104ca 0x3ebc04d809705fa)))) (q (q (q (w 0x540038005001a 0x2d740328430802b 0x299431486730986 0x4604533860b0706) (w 0x1ffc6c08013116a 0x2cb402d856d023a 0x2b4c36080050d22 0x152009c265000e)) (q (w 0x3d4c035804b003a 0x30a43218127004a 0x99400985c314ca 0x400a800f0d82) (w 0x1400880070006 0x17c052804c8003 0x340d480390006 0xb2006c1e7000e))) (q (q (w 0x3400380050006 0xec00740018002 0x1c2000c0070002 0xbc6d9906d006a) (w 0x10a001c0070002 0x405880030002 0x2001c2a70003 0x6340004005831e)) (q (w 0x360c38000800f 0x2007c1830001 0xf440004011875a 0x561d980008027) (w 0x200bc2990001 0xe94000401b8642 0x7e7258000803b 0x2011c9a30001)))))) (q (q (q (q (q (w 0x3d2c000402580ae 0xbe59b8000805b 0x2019cc8f0001 0x410400040359a22) (w 0xe619a8000806f 0x201ecbc70001 0x1ddc000403f8de6 0x1161be80008083)) (q (w 0x2023cde70001 0x3964000404b986a 0x13e62f8000809b 0x2028c95b0001) (w 0x62c000405380f6 0x126024800080ab 0x202bc0af0001 0x444c000405980de))) (q (q (w 0x626c800080b7 0x3e0202ecafd1031 0x252c01b405f8006 0x10456b4063a22e) (w 0x229c5dc885880cb 0x19e3b8873307ca 0x5402282f700c9 0x1a3401540458022)) (q (w 0x13484e80251d22 0x188c16b8c0504b2 0x18c022801b116a 0x3e0402f911700a6) (w 0x22644a580588037 0x960018035005e 0xae31180650021 0x4604012802d05e2)))) (q (q (q (w 0x445c00d8f810006 0x96566801e8037 0x3c9402e8b21139d 0x14c0018ad70072) (w 0xbe7c0801b222e 0x2600f800900f9 0x244a580372255 0x2c017801b1296)) (q (w 0xbc01d8f81005e 0x2e1b5803e8013 0xd404f809d00b5 0x2ee40e640018002) (w 0x15c004401b838e 0xbe01a91ac803f 0xc00e8017187d 0x760048043005e))) (q (q (w 0xbc01ac0470c45 0xbd467e4037803a 0x96c6b2832705ba 0x740178009006e) (w 0x1e8a00ec0090086 0x2400b80610f7a 0xc2e1801d005f 0x269c01a8014806f)) (q (w 0x10c00e8009006e 0xc8d640158012 0x10c00185c3005e 0x4c01940038012) (w 0x840b0887c8027 0x4435f8057076a 0x28643bd823b004e 0xc00487b3099e))))) (q (q (q (q (w 0x1600a8005000e 0x22c4431816111c5 0x19c3da834b19ba 0xcc35f83b50042) (w 0x15c023830d19c6 0x5401682df02ae 0xc40288085009e 0x24001826705ba)) (q (w 0x3c6401e4005800a 0x2a003cd6505ea 0x34dc5cf8a31140a 0x12c187802304a2) (w 0x9402b80410022 0xc0038013000a 0x4022003c009002a 0x5400280070026))) (q (q (w 0xaa002d1ad0006 0xc00289a7008e 0xdac63340078012 0x6c68681e90e56) (w 0xbf4010919514ee 0x11c370806105be 0x269c00a815700ae 0x1c0048003000a)) (q (w 0x7c00991be800b 0x2402180050006 0x2401480090032 0x1540238048800b) (w 0xe00280090006 0x2400b82cd048d 0x1e002800f001a 0xe00480030085)))) (w 0x29cc00085c31fc5 0x1540248017000e 0xc13286c1000a 0x480430012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  intro h55 h59 h87 h90 h95 h97 h103 h112 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z790,(R u34 (R u1 Z1668 1) 34),Z2652⟩,⟨⟨(R Z296 u66 66),Z3991,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z2940⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,Z1223,(R u98 Z2145 98),Z3325⟩,⟨Z654,Z1427,Z2313,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,Z1752,Z2700⟩,⟨⟨(R Z348 u103 103),Z4013,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1058,Z2011,Z2969⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,Z1280,Z2200,Z3445⟩,⟨Z692,(R (R Z1471 u31 31) u61 61),(R u126 Z2363 126),Z3733⟩⟩,⟨⟨⟨Z184,(R Z3949 u103 103),Z184,Z184⟩,(R u18 Z891 18),Z1824,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z415 1),Z4050,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1114 82),(R (R Z2061 u103 103) u112 112),(R u127 Z3062 127)⟩,⟨⟨Z594,(R Z4136 u112 112),Z594,Z594⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3500⟩,⟨Z724,Z1512,Z2488,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3971,(R u65 Z225 65),(R u65 Z225 65)⟩,Z953,Z1867,(R u55 Z2869 55)⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1196,Z2102,(R u126 Z3220 126)⟩,⟨⟨Z626,Z4155,Z626,Z626⟩,Z1394,(R Z2271 u112 112),Z3595⟩,⟨(R Z774 u95 95),(R (R Z1628 u31 31) u64 64),Z2604,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,(R u34 Z1716 34),Z2679⟩,⟨⟨Z305,Z3996,Z305,Z305⟩,(R u82 Z1008 82),(R u98 Z1944 98),Z2947⟩,⟨⟨Z532,(R Z4104 u103 103),Z532,Z532⟩,Z1227,(R u98 Z2154 98),Z3335⟩,⟨Z659,Z1437,(R Z2325 u125 125),Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z828 u112 112),Z1780,Z2733⟩,⟨⟨Z384,Z4036,Z384,Z384⟩,(R u87 Z1065 87),Z2018,Z2994⟩,⟨⟨Z558,Z4121,Z558,Z558⟩,(R Z1286 u90 90),Z2207,Z3458⟩,⟨Z701,Z1481,(R u126 Z2375 126),Z3741⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3954,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z906 82),(R u98 Z1829 98),(R u126 Z2799 126)⟩,⟨⟨(R u1 Z426 1),Z4055,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1121 82),Z2067,Z3087⟩,⟨⟨Z610,Z4141,Z610,Z610⟩,Z1370,Z2235,Z3546⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,(R Z2538 u97 97),Z3835⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3975,(R u65 Z232 65),(R u65 Z232 65)⟩,Z963,Z1898,Z2904⟩,⟨⟨Z489,Z4073,Z489,Z489⟩,Z1202,(R Z2111 u97 97),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1400,Z2276,Z3614⟩,⟨Z778,Z1643,Z2622,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3919,(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,(R u98 Z1736 98),Z2683⟩,⟨⟨(R Z323 u23 23),(R Z4000 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1012 82),Z1955,Z2958⟩,⟨⟨Z543,(R Z4108 u103 103),Z543,Z543⟩,Z1242,(R u98 Z2161 98),Z3384⟩,⟨Z665,(R Z1441 u90 90),Z2329,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1794 u97 97) u103 103),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z402,(R Z4041 u112 112),Z402,Z402⟩,(R u18 Z1081 18),Z2026,(R u127 Z3045 127)⟩,⟨⟨Z564,Z4126,Z564,Z564⟩,(R u18 Z1302 18),Z2217,Z3465⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),(R u127 Z2427 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3959,(R u1 Z201 1),(R u1 Z201 1)⟩,Z917,(R u98 Z1839 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4059,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u87 Z1161 87),Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z615,Z4145,Z615,Z615⟩,Z1381,Z2252,Z3574⟩,⟨Z757,(R u126 Z1536 126),(R u34 (R u18 Z2561 18) 34),Z3842⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3979,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z972 18),(R (R Z1904 u97 97) u103 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u87 Z1212 87),Z2117,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z645,Z1406,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z782,(R Z1653 u95 95),Z2635,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3924,(R u1 Z89 1),(R u1 Z89 1)⟩,Z809,(R u98 Z1742 98),Z2693⟩,⟨⟨(R u87 Z332 87),Z4008,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1051 87),(R u55 Z1968 55),(R Z2963 u125 125)⟩,⟨⟨Z547,(R Z4112 u103 103),Z547,Z547⟩,Z1260,(R (R Z2193 u47 47) u59 59),Z3418⟩,⟨Z669,Z1447,Z2342,Z3721⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u126 Z2781 126)⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R u82 Z1107 82),Z2053,(R u127 Z3055 127)⟩,⟨⟨Z584,Z4131,Z584,Z584⟩,(R u18 Z1308 18),Z2221,Z3493⟩,⟨Z720,Z1502,(R (R Z2458 u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3966,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z949 87),Z1852,(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2091,(R Z3119 u128 128)⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,(R Z1389 u95 95),Z2259,Z3582⟩,⟨Z768,(R u126 Z1546 126),(R u98 (R u82 Z2587 82) 98),Z3854⟩⟩,⟨⟨⟨Z282,Z3986,Z282,Z282⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z519,(R Z4085 u112 112),Z519,Z519⟩,(R u87 Z1216 87),(R u34 Z2131 34),Z3317⟩,⟨Z650,Z1414,Z2306,Z3637⟩,⟨Z786,(R (R Z1657 u95 95) u128 128),(R Z2643 u119 119),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3909 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z791,(R u34 (R u1 Z1669 1) 34),Z2653⟩,⟨⟨(R Z298 u66 66),(R Z3993 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z999 82),(R u98 Z1938 98),Z2941⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1224,(R u98 Z2148 98),Z3327⟩,⟨Z656,Z1428,Z2315,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,Z820,Z1763,(R u55 Z2712 55)⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,Z1059,Z2015,(R Z2990 u62 62)⟩,⟨⟨Z555,Z4118,Z555,Z555⟩,(R Z1282 u90 90),Z2201,Z3451⟩,⟨Z694,(R (R Z1473 u31 31) u61 61),Z2364,Z3735⟩⟩,⟨⟨⟨Z185,Z3950,Z185,Z185⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2789⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),(R (R Z2062 u103 103) u112 112),(R u127 Z3063 127)⟩,⟨⟨Z595,(R Z4137 u112 112),Z595,Z595⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3505⟩,⟨Z735,Z1514,Z2511,Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3972 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z960 87),Z1875,Z2897⟩,⟨⟨(R Z483 u2 2),(R Z4070 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1197,Z2103,(R u126 Z3221 126)⟩,⟨⟨Z627,Z4156,Z627,Z627⟩,Z1395,(R Z2272 u112 112),Z3596⟩,⟨(R Z775 u95 95),(R (R Z1629 u31 31) u64 64),(R u55 Z2607 55),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u34 Z1719 34),Z2680⟩,⟨⟨Z309,Z3997,Z309,Z309⟩,(R u82 Z1009 82),(R u98 Z1948 98),Z2948⟩,⟨⟨Z539,(R (R Z4105 u103 103) u112 112),Z539,Z539⟩,Z1228,(R u98 Z2157 98),Z3337⟩,⟨Z660,Z1438,(R Z2326 u125 125),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z829 u112 112),Z1781,Z2736⟩,⟨⟨Z388,(R Z4038 u103 103),Z388,Z388⟩,Z1069,Z2019,(R u126 Z2997 126)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,(R u18 Z1293 18),Z2209,Z3460⟩,⟨Z703,Z1490,(R Z2377 u112 112),Z3756⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u98 Z1836 98),Z2802⟩,⟨⟨(R u65 Z434 65),(R Z4056 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1126,Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,Z1371,Z2240,Z3553⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1530 126),(R Z2539 u97 97),Z3837⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,Z967,(R (R Z1899 u97 97) u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z498,Z4074,Z498,Z498⟩,(R Z1205 u23 23),(R Z2112 u97 97),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1401,Z2285,Z3615⟩,⟨Z779,Z1644,Z2623,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,(R u98 Z1737 98),Z2690⟩,⟨⟨Z328,Z4005,Z328,Z328⟩,Z1021,(R u55 Z1961 55),(R Z2959 u125 125)⟩,⟨⟨Z544,(R Z4109 u103 103),Z544,Z544⟩,Z1247,(R u98 Z2163 98),Z3385⟩,⟨Z666,(R Z1442 u90 90),Z2330,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z403,Z4042,Z403,Z403⟩,(R u18 Z1087 18),Z2029,(R u127 Z3049 127)⟩,⟨⟨Z565,Z4127,Z565,Z565⟩,(R u18 Z1303 18),Z2218,Z3467⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),(R (R Z2430 u103 103) u112 112),Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3962,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z938 u23 23),(R u98 Z1840 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u87 Z1167 87),Z2086,Z3111⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1382,Z2253,Z3575⟩,⟨Z759,Z1540,(R u98 (R u82 Z2577 82) 98),Z3847⟩⟩,⟨⟨⟨Z244,Z3983,Z244,Z244⟩,(R u18 Z974 18),Z1905,(R Z2911 u128 128)⟩,⟨⟨Z513,(R Z4079 u103 103),Z513,Z513⟩,(R u87 Z1213 87),(R u34 Z2119 34),(R (R u126 Z3229 126) u128 128)⟩,⟨Z646,Z1407,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),Z2636,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,Z811,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2696⟩,⟨⟨(R u87 Z334 87),Z4009,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1052 87),(R u55 Z1970 55),(R Z2964 u125 125)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,Z1273,(R (R Z2195 u47 47) u59 59),Z3432⟩,⟨Z670,Z1453,Z2344,Z3722⟩⟩,⟨⟨⟨Z172,Z3945,Z172,Z172⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2782⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1108 82),Z2056,(R u127 Z3056 127)⟩,⟨⟨Z588,(R Z4133 u112 112),Z588,Z588⟩,Z1341,Z2222,Z3495⟩,⟨Z721,Z1503,(R (R Z2459 u47 47) u64 64),Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3967,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z950 87),Z1854,Z2859⟩,⟨⟨(R u65 Z452 65),Z4065,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2093,(R Z3120 u128 128)⟩,⟨⟨Z620,Z4150,Z620,Z620⟩,(R Z1390 u95 95),Z2265,Z3589⟩,⟨(R Z771 u95 95),(R Z1547 u90 90),Z2594,Z3858⟩⟩,⟨⟨⟨Z287,Z3987,Z287,Z287⟩,(R u18 Z985 18),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,(R u87 Z1217 87),(R u34 Z2132 34),Z3318⟩,⟨Z651,Z1420,Z2307,Z3639⟩,⟨Z787,(R Z1658 u128 128),(R Z2645 u119 119),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3911,(R u1 Z14 1),(R u1 Z14 1)⟩,Z792,(R u34 Z1714 34),Z2670⟩,⟨⟨Z300,(R Z3994 u103 103),Z300,Z300⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z2942⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,Z1225,(R u98 Z2151 98),Z3328⟩,⟨Z657,Z1429,Z2317,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3931 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z825 u112 112),Z1764,(R u55 Z2716 55)⟩,⟨⟨Z363,Z4034,Z363,Z363⟩,(R u87 Z1063 87),Z2016,(R Z2991 u62 62)⟩,⟨⟨Z556,Z4119,Z556,Z556⟩,(R Z1283 u90 90),Z2204,Z3452⟩,⟨Z695,Z1478,(R u126 Z2365 126),Z3737⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,(R u82 Z901 82),(R u98 Z1827 98),(R u126 Z2793 126)⟩,⟨⟨(R u1 Z423 1),(R Z4053 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1119 82),Z2064,Z3068⟩,⟨⟨Z599,(R Z4138 u112 112),Z599,Z599⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3524⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1525 u62 62),Z2525,Z3824⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3973,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z961 87),Z1886,Z2898⟩,⟨⟨(R Z484 u2 2),Z4071,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1199,Z2106,(R u126 Z3222 126)⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,Z1398,(R Z2274 u112 112),Z3602⟩,⟨(R Z776 u95 95),(R (R Z1630 u31 31) u64 64),(R u55 Z2613 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,(R u34 (R Z1729 u2 2) 34),Z2681⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,(R u82 Z1010 82),(R u98 Z1949 98),Z2952⟩,⟨⟨Z541,(R Z4106 u103 103),Z541,Z541⟩,Z1234,(R u98 Z2158 98),Z3339⟩,⟨Z663,Z1439,(R Z2327 u125 125),Z3697⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,Z830,Z1792,Z2745⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,Z1074,Z2020,(R u126 Z3003 126)⟩,⟨⟨Z560,(R Z4124 u112 112),Z560,Z560⟩,(R u18 Z1297 18),Z2211,Z3462⟩,⟨Z705,(R (R Z1495 u95 95) u125 125),(R u127 Z2420 127),Z3758⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,(R u82 Z912 82),(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1156 87),Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,Z1375,Z2242,Z3560⟩,⟨Z752,Z1534,(R u34 (R u18 Z2551 18) 34),Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3977,(R u65 Z237 65),(R u65 Z237 65)⟩,Z970,(R (R Z1900 u97 97) u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4075,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u87 Z1210 87),(R Z2114 u97 97),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,Z1403,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z780,Z1646,Z2624,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3921,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z806,(R u98 Z1739 98),Z2691⟩,⟨⟨(R u87 Z329 87),Z4006,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1023,(R u55 Z1964 55),(R Z2960 u125 125)⟩,⟨⟨Z545,(R Z4110 u103 103),Z545,Z545⟩,Z1248,Z2170,Z3412⟩,⟨Z667,(R Z1444 u90 90),Z2331,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z840 1) 18),Z1799,(R Z2751 u125 125)⟩,⟨⟨Z404,Z4043,Z404,Z404⟩,(R u18 Z1088 18),Z2031,(R u127 Z3050 127)⟩,⟨⟨Z579,Z4128,Z579,Z579⟩,(R u18 Z1305 18),Z2219,Z3488⟩,⟨Z718,Z1500,Z2448,Z3764⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z940 u23 23),(R u98 Z1841 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u87 Z1176 87) u95 95),Z2088,Z3112⟩,⟨⟨Z617,Z4147,Z617,Z617⟩,Z1387,Z2257,Z3578⟩,⟨Z763,(R u126 Z1541 126),(R u98 (R u82 Z2583 82) 98),Z3848⟩⟩,⟨⟨⟨Z275,Z3984,Z275,Z275⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2912⟩,⟨⟨Z516,Z4081,Z516,Z516⟩,(R u87 Z1214 87),(R u34 Z2122 34),(R u127 Z3258 127)⟩,⟨Z647,Z1412,Z2303,Z3632⟩,⟨Z784,(R (R Z1655 u95 95) u128 128),(R Z2641 u119 119),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,Z1746,Z2697⟩,⟨⟨(R u87 Z340 87),Z4010,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1053 87),(R u55 Z1974 55),Z2965⟩,⟨⟨Z550,(R Z4115 u112 112),Z550,Z550⟩,Z1274,(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R u126 Z2361 126),Z3724⟩⟩,⟨⟨⟨Z175,Z3946,Z175,Z175⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z2783⟩,⟨⟨(R u1 Z411 1),Z4047,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),(R (R Z2058 u103 103) u112 112),(R u127 Z3057 127)⟩,⟨⟨Z590,(R Z4134 u112 112),Z590,Z590⟩,(R Z1362 u31 31),Z2223,Z3496⟩,⟨Z722,Z1506,(R (R Z2460 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3969 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z951,Z1860,(R u55 Z2865 55)⟩,⟨⟨Z455,(R Z4067 u103 103),Z455,Z455⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2094,(R Z3122 u128 128)⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,(R Z1392 u95 95),Z2269,Z3591⟩,⟨Z772,Z1606,(R u55 Z2600 55),Z3860⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,(R u18 Z986 18),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,(R u87 Z1218 87),(R u34 Z2135 34),Z3319⟩,⟨Z652,Z1425,Z2309,Z3641⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),(R Z2646 u119 119),(R Z3906 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3912,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,(R u34 Z1715 34),Z2678⟩,⟨⟨Z302,Z3995,Z302,Z302⟩,(R u82 Z1007 82),(R u98 Z1943 98),Z2946⟩,⟨⟨Z531,(R Z4103 u103 103),Z531,Z531⟩,Z1226,(R u98 Z2152 98),Z3333⟩,⟨Z658,Z1430,(R Z2323 u125 125),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z826 u112 112),Z1769,Z2732⟩,⟨⟨Z369,Z4035,Z369,Z369⟩,(R u87 Z1064 87),Z2017,(R u126 Z2992 126)⟩,⟨⟨Z557,Z4120,Z557,Z557⟩,(R Z1285 u90 90),Z2205,Z3456⟩,⟨Z700,Z1479,(R u126 Z2374 126),Z3739⟩⟩,⟨⟨⟨Z187,(R Z3952 u112 112),Z187,Z187⟩,(R u82 Z902 82),(R u98 Z1828 98),(R u126 Z2794 126)⟩,⟨⟨(R u1 Z424 1),Z4054,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1120 82),Z2065,Z3071⟩,⟨⟨Z606,(R Z4139 u112 112),Z606,Z606⟩,Z1369,Z2233,Z3545⟩,⟨(R (R Z748 u31 31) u47 47),Z1528,(R Z2537 u97 97),Z3833⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3974,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z962 87),Z1887,Z2901⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1200,Z2109,(R u126 Z3223 126)⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,Z1399,(R Z2275 u112 112),Z3613⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R Z2618 u59 59),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,(R u98 Z1735 98),Z2682⟩,⟨⟨Z318,(R Z3999 u112 112),Z318,Z318⟩,(R u82 Z1011 82),(R u98 Z1950 98),Z2953⟩,⟨⟨Z542,(R Z4107 u103 103),Z542,Z542⟩,Z1235,(R u98 Z2160 98),Z3341⟩,⟨Z664,Z1440,(R Z2328 u125 125),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1793 u97 97) u103 103),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,Z1076,Z2021,(R Z3015 u90 90)⟩,⟨⟨Z562,Z4125,Z562,Z562⟩,(R u18 Z1299 18),Z2214,Z3463⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),(R u127 Z2424 127),Z3760⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3957,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u87 Z1158 87),Z2077,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z614,Z4144,Z614,Z614⟩,Z1377,Z2247,Z3572⟩,⟨Z754,(R u126 Z1535 126),(R u34 (R u18 Z2557 18) 34),Z3841⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3978,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4076,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R u87 Z1211 87),(R Z2115 u97 97),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z643,Z4165,Z643,Z643⟩,Z1404,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z781,Z1649,Z2629,Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z808,(R u98 Z1740 98),Z2692⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,(R Z1046 u23 23),Z1965,(R Z2961 u125 125)⟩,⟨⟨Z546,(R Z4111 u103 103),Z546,Z546⟩,Z1251,(R (R Z2191 u47 47) u59 59),Z3417⟩,⟨Z668,(R Z1446 u90 90),Z2333,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,(R u82 Z1103 82),Z2034,(R u127 Z3051 127)⟩,⟨⟨Z581,Z4129,Z581,Z581⟩,(R u18 Z1306 18),Z2220,Z3489⟩,⟨Z719,Z1501,(R (R Z2456 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z948 87),Z1850,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2089,(R Z3118 u128 128)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R Z1388 u95 95),Z2258,Z3579⟩,⟨Z765,(R u126 Z1542 126),(R u98 (R u82 Z2586 82) 98),Z3849⟩⟩,⟨⟨⟨Z281,Z3985,Z281,Z281⟩,(R u18 Z982 18),(R u34 Z1912 34),Z2922⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R u87 Z1215 87),(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z648,Z1413,Z2304,Z3633⟩,⟨Z785,(R (R Z1656 u95 95) u128 128),(R Z2642 u119 119),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3928 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,Z1751,Z2699⟩,⟨⟨(R u87 Z343 87),Z4012,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1057,(R u55 Z1977 55),Z2968⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1277,Z2197,Z3439⟩,⟨Z678,(R (R Z1470 u31 31) u61 61),Z2362,Z3730⟩⟩,⟨⟨⟨Z176,Z3947,Z176,Z176⟩,(R u18 Z890 18),(R u34 Z1815 34),(R u126 Z2787 126)⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1113 82),(R (R Z2059 u103 103) u112 112),(R u127 Z3061 127)⟩,⟨⟨Z593,(R Z4135 u112 112),Z593,Z593⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3498⟩,⟨Z723,Z1508,(R Z2461 u64 64),Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3970,(R u65 Z221 65),(R u65 Z221 65)⟩,Z952,Z1866,(R u55 Z2866 55)⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,Z1182,Z2097,(R Z3123 u128 128)⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,(R Z1393 u95 95),(R Z2270 u112 112),Z3593⟩,⟨(R Z773 u95 95),(R Z1627 u31 31),(R u55 Z2601 55),Z3861⟩⟩,⟨⟨⟨Z293,Z3989,Z293,Z293⟩,(R u82 Z997 82),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,Z1222,(R u34 Z2137 34),Z3321⟩,⟨Z653,Z1426,Z2311,Z3642⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2647,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
