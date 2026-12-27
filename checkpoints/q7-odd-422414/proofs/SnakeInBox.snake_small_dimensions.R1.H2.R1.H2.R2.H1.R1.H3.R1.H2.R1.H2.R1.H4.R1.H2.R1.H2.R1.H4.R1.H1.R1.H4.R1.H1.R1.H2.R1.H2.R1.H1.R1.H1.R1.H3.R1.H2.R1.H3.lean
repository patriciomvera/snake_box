import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 983141) (lf 90119) (lf 90119)) (lf 12684992683) (lf 7852433491) (lf 3350935)) (node (lf 1728661) (lf 12416622741) (lf 6241869853) (lf 3482023)) (node (lf 12550660251) (lf 12685058205) (lf 130307900137643) (lf 15369207836)) (node (lf 434217) (lf 120410416455883) (lf 15906611389) (lf 12482797626))) (node (node (lf 5033271307) (lf 96768768688294) (lf 1761367) (lf 3260743)) (node (lf 1237015) (lf 828762948696850582) (lf 193520221159456) (lf 3219847)) (node (lf 103914386137229) (lf 1876169) (lf 1657386792527921200) (lf 15369224222)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 3326217) (lf 1876032))) (node (node (lf 25840603766799) (lf 97318524526737) (lf 5973401625) (lf 3473751)) (node (lf 12282224791) (lf 101717040857256) (lf 1908965) (lf 15369109520)) (node (lf 87971601793174) (lf 127007486189767) (lf 134156727894194) (lf 15704342563)) (node (lf 7046897705) (lf 113813011087502) (lf 3408159) (lf 117661569302606))) (node (node (lf 113260302041231) (lf 16308953267) (lf 6241869851) (lf 3342691)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 66528037642343) (lf 15369175064)) (node (lf 2214830097) (lf 7047028745) (lf 942187) (lf 133052584837166)) (node (lf 129205167038635) (lf 1728595) (lf 3326251) (lf 14362280022)))) (node (node (node (node (lf 2617319431) (lf 133056342933606) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 7852499029) (lf 3473729)) (node (lf 1466523) (lf 1499191) (lf 14832853205) (lf 3178869)) (node (lf 1286173) (lf 1441187618913452080) (lf 129758144315562) (lf 133051376877596)) (node (lf 1482921) (lf 119860593524939) (lf 3195139) (lf 12483076154))) (node (node (lf 2885902347) (lf 1450033) (lf 1540279456911376406) (lf 3342667)) (node (lf 30238650327047) (lf 35737953558581) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 7852679267) (lf 133051511095326)) (node (lf 127005875314855) (lf 15906513101) (lf 3522833) (lf 16241279040))) (node (node (lf 43432789794827) (lf 1466419) (lf 5973385241) (lf 3318163)) (node (lf 1253401) (lf 1531963) (lf 57731273252903) (lf 133050571571216)) (node (lf 1318945) (lf 126457663258823) (lf 66528306159701) (lf 100067235512366)) (node (lf 15637749927) (lf 5436465225) (lf 3522847) (lf 126457662455886))) (node (node (lf 44532435656719) (lf 4094074931) (lf 121510733439179) (lf 3506535)) (node (lf 50029859676187) (lf 1548349) (lf 66528037642281) (lf 133051108442136)) (node (lf 4362346521) (lf 13490512009) (lf 876603) (lf 12214362166)) (node (lf 128655344107691) (lf 120410953392339) (lf 3506479) (lf 128657491050586)))) (node (node (node (node (lf 2617434119) (lf 15704457322) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 14832804051) (lf 3178821)) (node (lf 29139004497941) (lf 1396146674501828630) (lf 14832853149) (lf 3252619)) (node (lf 51131384569883) (lf 581699) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 1876149) (lf 6241755211) (lf 3318163) (lf 12483166266))) (node (node (lf 42333143932939) (lf 62125695688745) (lf 972895731106496662) (lf 3457359)) (node (lf 10256632915856673923078) (lf 66524816023607) (lf 133056343867619) (lf 95667175669776)) (node (lf 17044242358287) (lf 56630687899719) (lf 7718330451) (lf 12482723875)) (node (lf 126456052383911) (lf 1504246261309063238) (lf 3277079) (lf 14630469699))) (node (node (lf 43433863536647) (lf 11289920815357093109794) (lf 119311441764505) (lf 3473761)) (node (lf 84628054252200188107210760) (lf 3959840811) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 35736342749209) (lf 5436416071) (lf 16443662517) (lf 113261375242286)) (node (lf 12416524425) (lf 7583965261) (lf 3260709) (lf 13825409102))) (node (node (lf 6493974569610265067656) (lf 7852204085) (lf 120960977617098) (lf 3178861)) (node (lf 50031738740763) (lf 35738221977629) (lf 128108407095464) (lf 100066027552796)) (node (lf 88521357598865) (lf 15638012041) (lf 2007261) (lf 12214640694)) (node (lf 4094009387) (lf 14698586323) (lf 3309875) (lf 15435874405)))) (node (node (node (lf 92919001391241) (lf 1360113478899417102) (lf 14564368533) (lf 3293509)) (node (lf 10537345173) (lf 101717107859607) (lf 6241853521) (lf 3473785)) (node (lf 85837127663781805736280076) (lf 696397) (lf 1067481769849749676) (lf 113260301500446)) (node (lf 30239724199943) (lf 5436448781) (lf 3482023) (lf 13825065024))) (node (node (lf 112161729937549) (lf 62126769446957) (lf 1777753) (lf 3293523)) (node (lf 14429659287) (lf 66524816023593) (lf 860261) (lf 9664225296)) (node (lf 1288046537603203086) (lf 98530627489893313900199942) (lf 134706483716275) (lf 14362001443)) (node (lf 2751782921) (lf 113813078204559) (lf 3522841) (lf 15704342595))) (node (node (lf 113810124972175) (lf 133603213615283) (lf 1794139) (lf 3162467)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 127558852821158) (lf 10201096216)) (node (lf 4362346527) (lf 7047094345) (lf 1693419988130267192) (lf 15369355310)) (node (lf 32438747504683) (lf 114912858316945) (lf 3211559) (lf 126458199326806))) (node (node (lf 7674638256168252850312) (lf 12416622771) (lf 120410617757850) (lf 3285391)) (node (lf 120407194837147) (lf 12685107381) (lf 7315742763) (lf 113260167282716)) (node (lf 319523) (lf 43435877294091) (lf 1810621) (lf 12214730806)) (node (lf 7315267629) (lf 16309215443) (lf 3473719) (lf 917605))))) (node (node (node (node (node (lf 548875) (lf 1876088) (lf 548875) (lf 548875)) (lf 11611234445) (lf 6241853525) (lf 3375425)) (node (lf 1269911) (lf 16443187381) (lf 6241820701) (lf 3506545)) (node (lf 14698143899) (lf 12684992669) (lf 129207851638955) (lf 126454307012636)) (node (lf 434221) (lf 129206509478091) (lf 134156258083004) (lf 113262180548666))) (node (node (lf 1812062219) (lf 96768768688270) (lf 48934106488855) (lf 3342663)) (node (lf 30238650343447) (lf 101167352037526) (lf 193519952724000) (lf 3244411)) (node (lf 6936696433977169445004) (lf 1745101) (lf 1657386792527724592) (lf 126454441230366)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 3211535) (lf 15435874368))) (node (node (lf 43432789811215) (lf 97318524493969) (lf 66526426882121) (lf 3490135)) (node (lf 14429708439) (lf 101717040857240) (lf 1941733) (lf 126453501706256)) (node (lf 87971601793166) (lf 127008023060679) (lf 134156727763122) (lf 917539)) (node (lf 11879653543) (lf 1712209) (lf 3440927) (lf 119860592590926))) (node (node (lf 113261375783055) (lf 16308986035) (lf 6107586635) (lf 3359079)) (node (lf 1269787) (lf 103366643761306) (lf 62129454243913) (lf 126454038577176)) (node (lf 4362346525) (lf 14027399367) (lf 942171) (lf 11677925422)) (node (lf 129205167055019) (lf 50033618231379) (lf 3359023) (lf 14630559834)))) (node (node (node (node (lf 1543626759) (lf 15436021862) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 6241820693) (lf 3506497)) (node (lf 1728667) (lf 31339772698647) (lf 121510733455517) (lf 3277173)) (node (lf 33537051025429) (lf 1441187618913452064) (lf 129207784521898) (lf 10469965852)) (node (lf 1876137) (lf 128656686547147) (lf 3227907) (lf 15369453626))) (node (node (lf 5033517067) (lf 35737416622125) (lf 1540278906820018198) (lf 3391821)) (node (lf 47830836371463) (lf 66524279136309) (lf 106994141370980030466244642) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 1630279) (lf 7852679251) (lf 10604183582)) (node (lf 127005875364007) (lf 15906611405) (lf 3293461) (lf 983104))) (node (node (lf 43433863536651) (lf 32439284441139) (lf 8120901705) (lf 3375457)) (node (lf 31338296188951) (lf 4094124083) (lf 1612345848116297798) (lf 9664659472)) (node (lf 18144022470681) (lf 126458200129735) (lf 66528306159669) (lf 102266258800686)) (node (lf 12416589993) (lf 7583965263) (lf 3178789) (lf 128656685744206))) (node (node (lf 82209907429036952849072140) (lf 7852171315) (lf 121510733439131) (lf 3539303)) (node (lf 50031738724379) (lf 35738222026805) (lf 108807456308923179341512744) (lf 10201530392)) (node (lf 4362346513) (lf 14564335817) (lf 745531) (lf 113261912113206)) (node (lf 128655344124075) (lf 133605092925651) (lf 3522863) (lf 14630649946)))) (node (node (node (node (lf 4764917767) (lf 16241279088) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 16443416787) (lf 3195205)) (node (lf 46731190542357) (lf 1396146674501730326) (lf 14832803997) (lf 3375481)) (node (lf 51131384569877) (lf 614467) (lf 15906726093) (lf 102265185058846)) (node (lf 125356406571176) (lf 7315497035) (lf 3326211) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 35737416622097) (lf 118761685926038) (lf 3490127)) (node (lf 10256777044238889312262) (lf 66524279136297) (lf 133056612303075) (lf 100065222246416)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 7718199347) (lf 524323)) (node (lf 1384489) (lf 1504246261309063182) (lf 3375385) (lf 827459))) (node (node (lf 43433863667727) (lf 102816619602099) (lf 119311441666201) (lf 3490145)) (node (lf 101715631349909) (lf 3959840795) (lf 128108608643239) (lf 100065759117336)) (node (lf 2214846489) (lf 5973286983) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 15637881001) (lf 7583965257) (lf 3309861) (lf 119861129461846))) (node (node (lf 7674566190327676371080) (lf 4094074901) (lf 120960977617050) (lf 3244397)) (node (lf 10404369013426366930954) (lf 35738221912093) (lf 1925227) (lf 102265050841116)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 2007229) (lf 15369420854)) (node (lf 7315234859) (lf 16309199059) (lf 3326259) (lf 15436914790)))) (node (node (node (lf 110511187435657) (lf 1360113478899384334) (lf 16443482325) (lf 3342661)) (node (lf 14295441557) (lf 828762948696850582) (lf 5973352481) (lf 3506553)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 62129722695729) (lf 117658348077086)) (node (lf 56628540203047) (lf 7315628109) (lf 3514795) (lf 14362001472))) (node (node (lf 112161730035853) (lf 35737416572945) (lf 5973401685) (lf 3342675)) (node (lf 100615985504407) (lf 66524816023577) (lf 893029) (lf 113259361976336)) (node (lf 87421577519247) (lf 98531217785703672605851654) (lf 134706483585203) (lf 14630469667)) (node (lf 3825606697) (lf 114363102478534) (lf 3244315) (lf 917571))) (node (node (lf 113811198713999) (lf 16308936883) (lf 6241869907) (lf 3228003)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 127558852591782) (lf 113259898847256)) (node (lf 35736342732825) (lf 5436416009) (lf 1693419988130136120) (lf 126455514972206)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3326247) (lf 128657222615126))) (node (node (lf 7674638256168252833928) (lf 12685058227) (lf 1810525) (lf 3375473)) (node (lf 12550643867) (lf 103916399599773) (lf 7181262891) (lf 117658213859356)) (node (lf 352291) (lf 58829979639883) (lf 16443613405) (lf 133053121708086)) (node (lf 7315365933) (lf 16309248211) (lf 3506487) (lf 1876080))))) (node (node (node (node (node (lf 1161964990027087878) (lf 128658296356966) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 15906218155) (lf 7852466261) (lf 3408193)) (node (lf 1466519) (lf 12685058197) (lf 6241755165) (lf 3539313)) (node (lf 120409073901723) (lf 851282596235411612) (lf 129758144512202) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 3162371) (lf 117660227125306))) (node (node (lf 2885804043) (lf 96768768655502) (lf 1540279456911474758) (lf 3162443)) (node (lf 47830836387863) (lf 100617260679318) (lf 1859683) (lf 3342715)) (node (lf 8117288054694580748428) (lf 1876173) (lf 1657386792259289136) (lf 128653464518686)) (node (lf 100617059377319) (lf 13758980237) (lf 3457297) (lf 15704342592))) (node (node (lf 43433863553039) (lf 97318457409704) (lf 66526426882073) (lf 3539287)) (node (lf 14429905047) (lf 101717040758936) (lf 2007269) (lf 128652524994576)) (node (lf 87971601760398) (lf 127008023109831) (lf 133605831098546) (lf 16241279011)) (node (lf 12416524455) (lf 5436465229) (lf 3473695) (lf 13825253454))) (node (node (lf 113261375897743) (lf 1482805) (lf 6107586587) (lf 3424615)) (node (lf 17044376608779) (lf 846779546229620890) (lf 66527500755017) (lf 128653061865496)) (node (lf 35736342700049) (lf 14564270279) (lf 942139) (lf 102266795671606)) (node (lf 102266259734699) (lf 63228026216531) (lf 3440943) (lf 15369715802)))) (node (node (node (node (lf 2617368583) (lf 15704391786) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 7852433429) (lf 3522881)) (node (lf 1728691) (lf 30239992635415) (lf 14832853197) (lf 3309941)) (node (lf 51129237069845) (lf 1441187618913386528) (lf 1941613) (lf 10603487262)) (node (lf 1482925) (lf 128657491853515) (lf 3285391) (lf 126456320278586))) (node (node (lf 1155085) (lf 62125695688749) (lf 118211661586583) (lf 3359055)) (node (lf 47832447049751) (lf 35737953558569) (lf 133606435250403) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 7852679219) (lf 11677319203)) (node (lf 100067236446375) (lf 8707854109071898132620) (lf 3326229) (lf 13825065027))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 5973286937) (lf 3408225)) (node (lf 48930482233367) (lf 4094124075) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 35736342749213) (lf 126458200178887) (lf 13724904574675183108148) (lf 11677466670)) (node (lf 11879653513) (lf 5436465169) (lf 3195173) (lf 13825343566))) (node (node (lf 82209907429036952849072136) (lf 4094107701) (lf 121510733373595) (lf 3211625)) (node (lf 32437673615371) (lf 35738222026797) (lf 108807751456828358694338600) (lf 86871887822876)) (node (lf 88521357631641) (lf 15638077641) (lf 1702423338423107642) (lf 117659958689846)) (node (lf 1417261) (lf 14430150867) (lf 3162419) (lf 133055537627226)))) (node (node (node (node (lf 4765048839) (lf 983152) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 14832836821) (lf 3227973)) (node (lf 1243039680132481045) (lf 1396146124410372118) (lf 14832738461) (lf 3424633)) (node (lf 85835946946058649289785356) (lf 680003) (lf 15906726061) (lf 10603724830)) (node (lf 1368103) (lf 6241787981) (lf 3350935) (lf 12483231802))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 118761685827734) (lf 3539279)) (node (lf 10671562903) (lf 66524279136281) (lf 1876069) (lf 102264245534736)) (node (lf 1288047087694594062) (lf 47834057990151) (lf 13651113095330339110962) (lf 548899)) (node (lf 3288670247) (lf 1504246261309030414) (lf 3424537) (lf 1876035))) (node (node (lf 81605370651179753903570950) (lf 133602945179827) (lf 119311374647496) (lf 3514795)) (node (lf 119307817394325) (lf 3959775259) (lf 127008828350631) (lf 102264782405656)) (node (lf 35736342749201) (lf 4899528713) (lf 66527500640313) (lf 119858445107246)) (node (lf 15637749897) (lf 7583965201) (lf 3326245) (lf 14362124374))) (node (node (lf 7674638247921714299016) (lf 7852236853) (lf 120960977551514) (lf 3309933)) (node (lf 10671595675) (lf 11658617006051033448476) (lf 7315742819) (lf 10469507100)) (node (lf 88521290514584) (lf 1663051) (lf 1941725) (lf 126456051843126)) (node (lf 4094042157) (lf 133605361377491) (lf 3359031) (lf 15704342629)))) (node (node (node (lf 110512261177481) (lf 1360112928808026126) (lf 16443416725) (lf 3162439)) (node (lf 99516339658901) (lf 101167352135846) (lf 193520221225040) (lf 3539321)) (node (lf 103914654638229) (lf 1679561) (lf 62129454063665) (lf 119857371365406)) (node (lf 56628003266567) (lf 100344827939109294114947084) (lf 3547567) (lf 14630469696))) (node (node (lf 1171471) (lf 62126769446953) (lf 5973401673) (lf 3359063)) (node (lf 118208171548823) (lf 101717107974297) (lf 958565) (lf 117657408552976)) (node (lf 720663361889681550) (lf 98531217821732469624815622) (lf 133605898215603) (lf 1876003)) (node (lf 3288670217) (lf 114363102478478) (lf 3391773) (lf 16241279043))) (node (node (lf 113811198828687) (lf 12550856883) (lf 6241869899) (lf 3260771)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 127008761233574) (lf 117657945423896)) (node (lf 2214830105) (lf 7047159881) (lf 1693419987324829752) (lf 128654538260526)) (node (lf 102816082665643) (lf 114912791199944) (lf 3162411) (lf 14362214486))) (node (node (lf 1269909) (lf 16443154611) (lf 6241869909) (lf 3441009)) (node (lf 14698127515) (lf 12685107373) (lf 130307900334283) (lf 119857237147676)) (node (lf 417827) (lf 50033081278475) (lf 16443613373) (lf 12214796342)) (node (lf 7315234829) (lf 5973385299) (lf 3522871) (lf 16241279077))))) (node (node (node (node (node (lf 1006706695) (lf 15435956326) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 5973385237) (lf 3440961)) (node (lf 1728663) (lf 16443154581) (lf 12839352759550854397980) (lf 3359091)) (node (lf 14698373275) (lf 35738222010417) (lf 129758144512170) (lf 10469900316)) (node (lf 1417385) (lf 129207314800843) (lf 3187075) (lf 119859250413626))) (node (node (lf 5033287691) (lf 96218677297294) (lf 1540279456911474710) (lf 3244363)) (node (lf 47832447000599) (lf 1515577) (lf 63229100089443) (lf 3416479)) (node (lf 8117414157133615939732) (lf 1876181) (lf 1990771) (lf 10604118046)) (node (lf 127005338443943) (lf 14832771277) (lf 3490065) (lf 917568))) (node (node (lf 25840603750411) (lf 97318323159184) (lf 8120901717) (lf 3244381)) (node (lf 118209782210711) (lf 101716906541208) (lf 1892455) (lf 9664593936)) (node (lf 87421510402190) (lf 117661570236615) (lf 2007157) (lf 983075)) (node (lf 11342766217) (lf 62127843434573) (lf 3490079) (lf 15369617486))) (node (node (lf 1187857) (lf 3825639475) (lf 6107521051) (lf 3457383)) (node (lf 32437673631771) (lf 102816283967642) (lf 66528037642313) (lf 10201464856)) (node (lf 2214797329) (lf 15638012103) (lf 876635) (lf 12214337590)) (node (lf 128654538801323) (lf 12470512453668838203458) (lf 3457327) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 14564368595) (lf 3547567)) (node (lf 945853788618670228) (lf 1396146674501828646) (lf 121510733389981) (lf 3342709)) (node (lf 51129237069837) (lf 1441187618644951072) (lf 62129722712141) (lf 95668115193886)) (node (lf 1876141) (lf 1679437) (lf 3293443) (lf 128655343566906))) (node (node (lf 24740957888523) (lf 35737416622121) (lf 118761685926086) (lf 3440975)) (node (lf 47832446984199) (lf 35737953558553) (lf 128658297356515) (lf 86871082516496)) (node (lf 1302559) (lf 56630151028807) (lf 64329148424243) (lf 12214255651)) (node (lf 126455515512999) (lf 1695823) (lf 3211543) (lf 14362001475))) (node (node (lf 43432789794823) (lf 63225878470707) (lf 8120901657) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 4094124059) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 2214846493) (lf 1646665) (lf 16443662549) (lf 11677491246)) (node (lf 15637815465) (lf 62127843434513) (lf 3227941) (lf 133054732320846))) (node (node (lf 88520417992841) (lf 3825639445) (lf 120410684874907) (lf 3342697)) (node (lf 50029859659787) (lf 35738222026781) (lf 128108608430249) (lf 95667980976156)) (node (lf 88521357631633) (lf 15638143177) (lf 2007277) (lf 119858981978166)) (node (lf 3288703019) (lf 133605361361107) (lf 3277107) (lf 14630715482)))) (node (node (node (node (lf 9740205152083657170950) (lf 16241328242) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899417126) (lf 16443449557) (lf 3260741)) (node (lf 1243039680132513813) (lf 101717107957911) (lf 995415378645057692) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 811075) (lf 15906480301) (lf 10603749406)) (node (lf 30239724216359) (lf 7315529805) (lf 3449251) (lf 548928))) (node (node (lf 112711552868493) (lf 62125695688721) (lf 118211594469526) (lf 3178833)) (node (lf 12282175639) (lf 66524816023605) (lf 827491) (lf 9664200720)) (node (lf 1288047087694561294) (lf 56630151012359) (lf 134706483716307) (lf 13825064995)) (node (lf 3825541159) (lf 1504245711217672206) (lf 3490073) (lf 15435874371))) (node (node (lf 96217938927759) (lf 12550840499) (lf 119311240331416) (lf 3539297)) (node (lf 119309428072601) (lf 103916399648939) (lf 127558852821190) (lf 10201071640)) (node (lf 2214846481) (lf 5973352521) (lf 1693419988130267224) (lf 11677769774)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 3162407) (lf 15369683030))) (node (node (lf 7674638256168252850316) (lf 7852171285) (lf 990912328639266970) (lf 3342701)) (node (lf 102815008792731) (lf 103916399665309) (lf 7315742795) (lf 10469531676)) (node (lf 88521156264080) (lf 50033081294923) (lf 1941693) (lf 128655075131446)) (node (lf 3288702989) (lf 14698602707) (lf 3424567) (lf 15705350250)))) (node (node (node (lf 2885787659) (lf 96218744414351) (lf 9003002018649834406036) (lf 3211591)) (node (lf 954862087519273109) (lf 101167352135830) (lf 193520221224992) (lf 3187075)) (node (lf 103914654638221) (lf 1745097) (lf 1657386792527921232) (lf 10604027934)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 3383707) (lf 827456))) (node (node (lf 25839664226315) (lf 62126769446929) (lf 8120901719) (lf 3424599)) (node (lf 118209782161559) (lf 101717107875993) (lf 1876195) (lf 119856431841296)) (node (lf 720663361889681550) (lf 118211393167559) (lf 134156727894226) (lf 15435874339)) (node (lf 7046832169) (lf 114363102445710) (lf 3359007) (lf 983107))) (node (node (lf 95668115996815) (lf 133603213631667) (lf 51133398212635) (lf 3309923)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 1908841) (lf 119856968712216)) (node (lf 35736342732817) (lf 5973286921) (lf 13872496542763149099064) (lf 11677859886)) (node (lf 129204361732267) (lf 114912656949392) (lf 3309867) (lf 133055269191766))) (node (node (lf 1466517) (lf 12685090997) (lf 6241869901) (lf 3457393)) (node (lf 120409073885339) (lf 12685107357) (lf 130307900334251) (lf 10469810204)) (node (lf 811043) (lf 99740291233316286277107722) (lf 16443482301) (lf 12482773050)) (node (lf 11879686315) (lf 6241820755) (lf 3277117) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144240cc3f5085d 0x8fc3a6481b8976 0x8d435b481d846e 0xec240fc81d0d62) (w 0xdac19448218796 0xf041df83831047 0xf041b183bc904b 0x20a619584ca904f)) (q (w 0xcfc415c3f9085d 0x20be1c18329105b 0x202a418c81f0a49 0x10410c48338996) (w 0x1c8c3ad86c3106b 0x167c2f186630996 0x20de40f85250cf6 0x180c41cc6a90cc5))) (q (q (w 0x8cc187883b89a2 0x1b1c2aa81590336 0x201c3bc87270ebe 0x1aa42df483d902a) (w 0x4cc420c603107f 0x564078830f1087 0x13843f387230f1a 0x1a5c2f248458aaa)) (q (w 0x134410b8665108f 0x202c3be87630336 0x20f440f88451093 0x211605c8432907b) (w 0xca41c185050a6e 0x15bc262854f067e 0xf6441e484b8872 0xb840f28203075a)))) (q (q (q (w 0x2840eb80c30106 0x213622786e2907b 0x1aa4301484f89c2 0x205422786e690a3) (w 0x1424062883c90a7 0x20f61c18505094a 0x56442ac0f10265 0x215e3f7872b0f2a)) (q (w 0x17c1de83c3106d 0xb8241bc85303ae 0xdc0f288598106 0x20f441b83d9075a) (w 0x14240618505094a 0xf641de40378706 0x1a6241ec05b106f 0x216e33385590b32))) (q (q (w 0xc3c306c59d0c19 0xac411f866b10bb 0x1b4c35584cb02b2 0x217e22786e30d9e) (w 0x218633286970b85 0x20ce42f883310ae 0x182a426c84d1015 0x217e2e3830f0b36)) (q (w 0x215c0ac82af047e 0x1df439586eb0d96 0x20f4426883309c2 0x30c01b81e3018a) (w 0x11c4050884b10a6 0x129429b85390866 0xca41c185090a0a 0x13141958345067e))))) (q (q (q (q (w 0x153c2b985710ade 0x38c17040378872 0x212e34b86949067 0x218e2ac88578c0e) (w 0x219634a86970cf9 0xdc41548678a4a 0xdac22b40378872 0x14141dd8537085e)) (q (w 0x135a415c54f0ade 0x2e421b4869895a 0x21b6229832890d7 0x14dc2828383105e) (w 0x153c2b784c510d6 0x21be35485e2905f 0x13842ab82190d26 0x1d6a438c6e30da2))) (q (q (w 0x1a5410c855f09c2 0x181c2cf85970bc6 0x5a415d830f0c06 0x20fc349455f90e2) (w 0x21ce2ad813710e3 0x21d634a86970c9d 0x21e62ad88778946 0x1c9c158887b82b2)) (q (w 0x128a43ec8150ef2 0x8fc292487f82b2 0x21fc39186af09c2 0x155a440c64f0cfa) (w 0x2142a2488389c2 0x192a442c3f9086e 0x222609b8887907e 0x8d4387488b90fe)))) (q (q (q (w 0x220443f852500b6 0x1a542cb864f0cfa 0x1e52440c4e11106 0x223e3f7888d8ad6) (w 0xac42ad48919106 0x1a4c44888150ef2 0x56409b85bf0b3e 0x1c742b587129123)) (q (w 0x1a4a448c8911127 0xaec43948958d52 0x202c371872302d2 0xf406180c51122) (w 0x10dc16f88250142 0x14dc29c8503085e 0x20ac1c38885095a 0x15cc2a384c5105e))) (q (q (w 0x192a415c0370a9e 0x20e4349482f8d52 0x138444184cb10e7 0x22462b58790910b) (w 0x221444748978fd6 0x226e2b5878c9133 0x225c44c889d8fce 0x201c1ea86c29133)) (q (w 0xd141958898913f 0x186432485d29133 0x228e18d88a1830a 0x141425285471131) (w 0xe0c2b884710ade 0x2266262833f0652 0x22962ad8857061d 0x1c8c158823502b2)))))) (q (q (q (q (q (w 0x201c40587750eb6 0x22a62cc8666914f 0x156c0cd869909a2 0x22ae44282b10ebe) (w 0x20543b182351091 0x221445587789093 0x40445388491157 0x151c44c82e103c6)) (q (w 0x75c1a2832b0ae6 0xe0c28284a50a12 0x15bc262833f0652 0x64c0ef81ae9093) (w 0x2266152829f038a 0x14241a28849018a 0xcfc19483830ade 0x141429b8539098a))) (q (q (w 0x20ac19f83290706 0x153c2b784c5006e 0x15ac3c240378aa2 0x6b2424c2631057) (w 0x7240c981df04c2 0x22b61a084dd09ae 0xdc1c388490fa5 0x20aa424c56f0a0a)) (q (w 0x21242a2808b05c2 0x14141c387d30ae6 0x178a415c56f006e 0x874187884990a2) (w 0x22542fa4851846a 0x22c61c38470915f 0x1d4c3c281e305bd 0x198c266819b0ad6)))) (q (q (q (w 0xac42ac86930b3e 0x156443881329167 0x5a415d878501e2 0x30436e82e10e36) (w 0x21c605080b70106 0xa9c42dc85b0999 0x21c4152829f032a 0x22c43e988b30eda)) (q (w 0x14dc29c87d909c2 0x1f7441584a5095a 0x15c42a380370fc2 0xa9c14f40378ae6) (w 0x21c60e484f09057 0x11c2459c3f90a89 0x22423948b587ea 0x22e61cf8822916f))) (q (q (w 0x15ac3c748bb877e 0x22dc3f48263117b 0x22fe01b85710a8a 0x22fa460c6a90cf5) (w 0x22fe01b87db07f2 0x115c239831d0719 0x10dc21780b90106 0x1c940b5888a9187)) (q (w 0x115c1ec80bd0d8a 0xf41e1836b0652 0x28446183c10776 0xd1421784370872) (w 0x1f6c45f84af0a6e 0x153c2b884c5006e 0x6ac10d875c806f 0x137c3bb84db032a))))) (q (q (q (q (w 0x156c2ab88050562 0x165c2f186951106 0x128c325864f0b3e 0xca2445c16b047e) (w 0x1b1445fc3d907b6 0xeec01e83c31116 0x230e2a384c50782 0x174c0c981ed0309)) (q (w 0x186415185910352 0xadc273831b0eee 0x20140e082a70562 0x156c2ab83e30142) (w 0x1a5421284291106 0x193c2cf85970c7a 0x1b140b584a30c96 0xd8c194838f07b2))) (q (q (w 0x1d042a384c50786 0xcac21f87f50f72 0xd041d683288b23 0x220c0358805005a) (w 0x165c2cc86950b4a 0x8fc251864f0ca2 0xb62a384c502d6 0x18f409a84650849)) (q (w 0x192c2cf83ad8b7e 0x164392815910fe 0xcac21f802d0d8a 0x98414f402d807a) (w 0x1ddc463c0b7118b 0xa9c15d82b10dca 0x167c301830f1193 0x1c9411a8159075a)))) (q (q (q (w 0x1b1402d80590eba 0xef401e802d07aa 0x1fa4461832b0b22 0x153c2b8856f08e2) (w 0x204421f880d0aa2 0x264096402d806e 0x1b940b98329074a 0xaec36287050682)) (q (w 0x156c1ea8481100a 0x1a4c251849f1106 0x4b62a384c50c96 0xa9c15888c50eed) (w 0x151426a82a4875b 0x116c24f459184c2 0x156c34a85970c9e 0x10a40508547075a))) (q (q (w 0x4b42cf863d084a 0x20342a785730ae2 0xb401b8811087e 0x2242a2412d8656) (w 0xe041948341095e 0x3d40a148c388e6 0x5640b187250e0a 0x230c3f4812d0292)) (q (w 0x153c2b884c50772 0xeb443d412d805a 0x11cc08180830e4a 0x21ee1e1839f071a) (w 0x4dc2ad80a10759 0x167c2cb85bf0d2a 0x56443f864b0c9e 0x222c36280590e4a))))))) (q (q (q (q (q (q (w 0x232445243ad807a 0x1d74392823502b2 0xf54362805b00b2 0x4b443d83bf075a) (w 0x20342b88547005a 0xb601b8811087e 0x22c3f482e11179 0xb429d857307f6)) (q (w 0xf04413834a805b 0xeb62ce85c8825b 0x173c339c6910ce5 0x18522e7c1850a22) (w 0x19ce18d85110ce6 0x1a0c2d3c6550b4d 0x222e0f1822690f7 0x220a452c19b042d))) (q (q (w 0x138411f83d510ce 0x22f612f829e90cf 0xe1c23885370a09 0x19ea461c5710ade) (w 0x97c16f48c990de 0x44411a86ee9197 0x2c409a830f0616 0x163431b85b107ae)) (q (w 0xe5430e86210b0e 0x127c18880130676 0x10fc2518425084e 0x2c611a830e8027) (w 0xcee3f584810e0d 0x128c009849f07aa 0x18f4303864f087e 0x1a542cf85970b7e)))) (q (q (q (w 0x1d8a009c5590d26 0x524009881510a2 0xa9c16380c901b6 0x6b40958289053e) (w 0xefc0ef8203007a 0x21c040808b0326 0xdc41b7819507c2 0x151426f81c906da)) (q (w 0xd0445684d709ba 0x14141c18329069e 0x151c26284c7095a 0x153c2b98571075e) (w 0x75c2b788c30aa2 0x80e01e812c8027 0x2dc2a2855f0a06 0x13141308899010e))) (q (q (w 0x1c0a1ebc1d70a8e 0x58c3c6814301f6 0xc3c01e856b0292 0x165c2f186070432) (w 0x156c34986950b3e 0xf5c3ba88a70562 0x15442a3875b046a 0x1f9c405880703ae)) (q (w 0x98444c43d79186 0x78c44d455f816e 0x202c3f3843f07ae 0xf5e00988c30842) (w 0x16c636f855f0edd 0x2dc04182e10da9 0x1152310c2611132 0x37c01e882506ca))))) (q (q (q (q (w 0x20c00c82350432 0xb840c9874900fa 0x1b4c13181e103c6 0x15ac31087650d66) (w 0x220c349859f0bc6 0x153c2b9854710ce 0x154446185b103ae 0x157c373407d898a)) (q (w 0xaec158807d0ef2 0x10842a884c5087e 0x1f615383d70026 0x226404182e11119) (w 0x1fba2afc7ef04c2 0x1a042e246218ad6 0x2b409986378bce 0x1c2c395821702c6))) (q (q (w 0x3ec08082350336 0x78c170876301c6 0x20540eb86210f2a 0x2094131888e904b) (w 0x1f42afc55f0efa 0x230c2a88573098a 0x21f203ec3d70026 0xf041dd83c31102)) (q (w 0x209419588aa904b 0x151444c84a50a06 0xb8404580830202 0x151c262826303c6) (w 0x2152412c5510ae6 0x1c1a428c159015a 0x2942d8485585de 0xc2c1678133015a)))) (q (q (q (w 0x16c62b5871d02b2 0x109402d832b077d 0xf0c11a845b0e96 0x56443f830f093e) (w 0x16c43c386b50e26 0xefc19584248b63 0x127c1e1887d88b6 0x20c0a148818946)) (q (w 0x22040a4888d828a 0x22063c386b500b2 0x5bc18582ef0df9 0x1afc02c888d0292) (w 0x219c2d888810ad6 0x181c3278825112e 0x167c2cb85bf0c7a 0x10fc2ad86930d2a))) (q (q (w 0x151c262807d0abe 0x4c46185510ae6 0x404170401387ae 0xefa1ebc26300fb) (w 0x1ad42afc05907b6 0x10fc44288670656 0x16c63c687950f22 0xcac2b5855f0d7d)) (q (w 0x1f9a2afc88510ce 0x10fc2af88258ad6 0xc3a2afc5470c42 0x15ac3f548818c0e) (w 0x151c2d8855f1133 0xb7c2b78507094a 0x2dc14f455f8ae6 0xac437187750b63)))))) (q (q (q (q (q (w 0x220c2ad82a70576 0xb5411a82189137 0xf402d81350eaa 0x1c741ed8159077e) (w 0x2214195856b0d7e 0x16fc2f1882510ce 0x10fc44d86930b3e 0x8a444046218c42)) (q (w 0x6bc34a82230b2e 0xa7c15381c50ab6 0x1de4050803d054a 0x10fc4288133026a) (w 0x1de2412c0f102b2 0xaec15886e70b62 0x167c349855b054e 0x1c9c21f88250b7e))) (q (q (w 0x188631088150fd6 0xf424f84610269 0xf6c1df85bf0c9e 0x1ad4195859f0b2e) (w 0x219c44286930d2a 0x138421f81590aae 0x1e543c387910e26 0xca42af86210f1a)) (q (w 0x12b429c838305be 0x4c2838509094a 0x153c2b98547098a 0xb4461856f006e) (w 0xb62b5877e8027 0xde2a2808b05c2 0x15cc01b82630059 0x4c3d288c30f3a)))) (q (q (q (w 0x140c16f802c806f 0xb445f83ba805b 0x1c5402e8224805b 0x14940ab8229103a) (w 0xb435b83d50946 0x193c33e84cd032a 0xcac2cf85970cc6 0x220c44286930d2a)) (q (w 0x13842528547098a 0x1e6c42286d6805b 0xb421c843f089e 0x12b429b85390f46) (w 0x1eac461879d006e 0x15cc00987a50f4e 0x15a43c340138a9e 0x40c239402d8ace))) (q (q (w 0x14e60788134806f 0xa722afc8bb0781 0x16fe0d484db03a6 0x1bea310c4e11061) (w 0x1f4c36e848102da 0x128c250843f089e 0x1554292481d8292 0x19ec18784a30aab)) (q (w 0x1f9a412c6030c96 0x17b2418c7d3068a 0x31c0a345ed8d3e 0x219e158828e90a3) (w 0x8c611884e90a41 0x22061b1836b0869 0x147c44dc8c10cc5 0x22ae31b8134914f))))) (q (q (q (q (w 0xc2c09a82e91065 0x167c2cc86030b8a 0x4da2cfc5e30bce 0x1c122f1c1530146) (w 0x22b637e86f9070e 0x136245cc40f1171 0x210409b48bb8356 0xbfc3bf48c3861a)) (q (w 0x233e17f82e0919b 0x1c3c3a980bd0281 0x234e02e814291a3 0x23563a4805d0ed5) (w 0x182c46bc6550ca5 0x18c246dc4a111b3 0x195431946318d02 0x17da46ec5e90c67))) (q (q (w 0x221c25048df8b2e 0x3ec07e878691c3 0x236e46d830c91c7 0xeea472c5950c35) (w 0xe0423a48e7868a 0x114443648e9891a 0x1d5402e87c290db 0x179e2cc85e691d7)) (q (w 0x17d2476c6090436 0x22bc14948ef8d52 0x23ce42b855a91e3 0xa4c47ac8ef0c05) (w 0xa4c2cd85fa91ef 0x1a5c31f48f98b8e 0x10a447dc5c30c7f 0x23fe354863c91fb)))) (q (q (q (w 0x237c2e149018d26 0x14942ce86849207 0x16762ce85ea920b 0x18fc31749078436) (w 0x1db415887e09213 0x6ac152490b8f36 0x243e2468328921b 0x24463b6843f0ef9)) (q (w 0x171a489c8ff0c95 0x16342f7459b8b36 0x64a2c6c5d104a2 0x184418d45c78fae) (w 0x6142ca85d48bdf 0xc6c13788a08b2b 0xb8c04482de84df 0x502450c1dd0bab))) (q (q (w 0x245e0808915816a 0x12fc48cc4c50a81 0x86c437864a9237 0x247e46c830c923b) (w 0x1422490c3f70865 0x1740a3492383c6 0x249e2568506924b 0x502494c8ed0619)) (q (w 0x1aa4316492b8206 0xed4497c64b125b 0x24ce25685449263 0x133a49ac33f077d) (w 0x18c42e249378cca 0x165e2cb89369273 0x17da49bc8a90c81 0x23f409b45f7908e)))))))) (q (q (q (q (q (q (q (w 0x1e3c2b587e8908f 0x1a5c317493b805a 0x24fe0d584da927b 0x1c0a4a0c1ab044d) (w 0x1e4a4a1c78d05de 0x133a4a2c70905de 0x217c09b494789c2 0x12fc262853e9293)) (q (w 0x86c31b81369297 0x11441f68432929b 0x254612e829e929f 0x166433f4953816e) (w 0x1d4c21f876292ab 0xb140c482c292af 0xb16119830e8587 0x502343c6a90d0d))) (q (q (w 0x256e05e895982da 0x11cc23c83a10715 0x257e12e82e092bb 0x25863b7819b0fcd) (w 0x75c4b1c24905bd 0x259e07a814092cb 0xefa4b4c6930ab9 0x9fc170496b8786)) (q (w 0x17dc10e496d84f2 0x25be34f85848bef 0x25c60c280050b96 0x156a4b9c4df0ab1) (w 0x16435a49758a92 0x156a4bbc7830e26 0x21241864979889e 0x1614002497b8432)))) (q (q (q (w 0x22bc2ae45858b0e 0x7fc0f445878526 0xabc15886ea83d3 0x1d24158874c915f) (w 0x25fe082847292fb 0x25e24c0c2b50ab5 0x2840a34979856a 0x26160cd84d09307)) (q (w 0x17e2258c4bf0961 0xe1c1e049878b32 0xc3c47a88669313 0x2636158830e9317) (w 0x263e1ea82370a49 0x18b24c8c4e10ab9 0x264e29288c19182 0x88a2ccc5990c11))) (q (q (w 0x166433f499583c6 0x1c5233fc30f0b33 0x160428249978562 0x243e244890e9333) (w 0x40c23c499b88e2 0x41c1fb8478933b 0x26860438140933f 0xa424d1c4170aa5)) (q (w 0x269e18589a591ea 0x88a4d4c10708e5 0x199a4d5c201040e 0xf6c4874987930e) (w 0x23264648218935b 0x18924d7c10505cd 0x40c3f746258d3e 0x26ce1c384789363))))) (q (q (q (q (w 0x1b1a4dac4df0ab9 0x8d44dbc75f0466 0x207c4db49b98422 0x26ee0458474936f) (w 0x23fc33d49bd88e2 0x270615a87aa937f 0x11e24e1c33f0869 0x1a5c33249c587ea)) (q (w 0x27261a283c0938f 0xca2478c8f10ab1 0x220421989cb882a 0x225431649cd874e) (w 0x273e0818146912b 0xb1a45cc8b90869 0x11142ad49d1830e 0x2326464852293a7))) (q (q (w 0x6ba2f5c9050bd5 0x275614f8905838a 0x50404489d7854a 0x19f429249d98182) (w 0x144b7861093b7 0x12942a0496f8636 0x277e12f82a493bb 0x12ba4f0c25f05cd)) (q (w 0x7419444af897e 0x247c24f401d8316 0x278e1ea84a2923f 0x10ca4f2c6550d05) (w 0xe1423a49e787ea 0x106c29f49e9891a 0xeea4f5c3ef08e6 0x110424f49ed870e)))) (q (q (q (w 0x10dc1b2843293df 0x27ce02086b293e3 0x16340c249f58e92 0x27de135852d0b1b) (w 0x15ac40983f50fd5 0x23ec21349f98aca 0x221c24f49fb8266 0x11ca4ffc13313fb)) (q (w 0x1512500c4790742 0x13542584a0384be 0xdb41b184da940b 0x28261c58470940f) (w 0x282e1488903026d 0x14ee13e853b0aa5 0xb82479c8f30615 0x24bc24e4a0d820a))) (q (q (w 0x128a507c3cb0766 0x284e2148a119226 0x128a50ac3e312dd 0x39c0994a17910e) (w 0x113c43b855c9433 0x5bc446487789c2 0x28761a284369437 0x1d2a50fc0130a85)) (q (w 0x159c2b58a1f04be 0x288e28985049443 0x1641df4a258706 0x28a60b88144944f) (w 0x27943294a2b80b2 0x5ac4f1862113cb 0x18863a686b107aa 0x20da516c0b51455)))))) (q (q (q (q (q (w 0x97c2a04a2f8702 0x16407b81429463 0x28ce0a481590e1e 0xec251ac0f90285) (w 0x1bba51bc4a3125e 0xb843a54a398902 0x28f617482e29477 0xa4251fc4e10ebd)) (q (w 0x11942134a419206 0x1aa42e4863d0266 0x172632b864b0c1e 0x285c0994a43815a) (w 0x291e1e5851e948b 0x23f605688fd0265 0x14fa51fca3f0995 0x292e2568a498a9e))) (q (q (w 0x6ba526c3c90945 0x12ac2654a4f8386 0x54c3684a518cbe 0x13f627e8a4894a7) (w 0x1bba52ac56b0e95 0x29662408a5785fe 0x127a52dc2a711e5 0x5cc01d4a439486)) (q (w 0xc6a52ec07500f2 0x2fc368461b8c36 0x132c439855c94bf 0x29863ad875f09c2) (w 0x132a2fac82f0be9 0x98c52a482f914e 0x229e3aa854f0a86 0x298e05381691425)))) (q (q (q (w 0x20ba532c1490281 0x190a417c4e10796 0x122423846438caa 0x147a27ec4fd114e) (w 0x1d7c270888310ca 0x183c2fe48a78eb6 0x299e1e183ba8bfb 0x229e3af83cb114d)) (q (w 0x29a628f89e50939 0xf2c41088c10a3d 0x29b61a4842e94d7 0x29be35880590e1d) (w 0x148a1a5c34b0775 0x144c1944a718796 0x13f63ac84fd14e7 0x109253ac1590e1d))) (q (q (w 0xf2c199851f137e 0x29de0568132937f 0xc6c32c869f0c21 0x1864324868c8c23) (w 0x132a53cc31b0a9a 0x18fc2134a7b89c2 0x185418d4a7d8c9e 0x29fe3ac8a728c2b)) (q (w 0x29fa540c34709ad 0x137227ec4fd07e6 0x1c3a438c4d710e2 0x294e06180b914a6) (w 0x294253fc3851335 0x28542c784e30c92 0x10a41be800b000a 0x18f441083b5084a))))) (q (q (q (q (w 0x195435486690c5a 0xccc24e86530c96 0x244c24e463d8796 0x186418d46538852) (w 0x151c252853e8c33 0xc6c47285da94a3 0x13cc1318a1e91cb 0x11744104a8394aa)) (q (w 0x1a5c325862f093a 0xf2c33186650d52 0x1a5c0fc89da950b 0x229c33886950a22) (w 0x19642a3869f0aae 0x1d3c25284ab0a7e 0x13cc29387570e5a 0x1d7c1e5875b09c2))) (q (q (w 0x138454284ca8a23 0x21aa338c75f0eb6 0x115c28886710656 0x2a0c3a88a6d0872) (w 0x1d8c3ac8329071e 0xd2c1ec86208d2b 0x19c2435c75b0706 0x21ac3a883330a22)) (q (w 0x1d7c1c7875b12ae 0x29fc3a987550ec6 0x29fc3aa86950eb2 0x19ca288c7590652) (w 0x21d42ab469583f2 0x5640b58a6e90d7 0x10cc05c86d0914f 0x1bba4edc439089e)))) (q (q (q (w 0x58c468870f01ea 0x2346210814902b2 0x3c40748a570e95 0x24c649884a294af) (w 0xa42519ca330ddd 0x22544414a6f815a 0x28ac36848959042 0xf5406580a10d62)) (q (w 0x190424e849f0852 0x199c35486810c96 0x138453084cb0cc6 0x290a065c75b0ebe) (w 0xccc338466382b2 0x28843a446678eb6 0x21da331c74d0cc6 0x1b441e182bb02d2))) (q (q (w 0x164516832b077e 0x1d4c331870f0196 0x1d6c3af86210e9a 0x11ec03f841e8197) (w 0x255c33387510196 0x144429f8543094a 0x1412310c7530ec6 0x153c31046638712)) (q (w 0x296452a46218a22 0x160c33387510196 0x105c20a853f094a 0x13f43a986210872) (w 0x1d6a065c7630a22 0xaec52f4621947e 0x29b2333c74d12fa 0xc2a338c0cb1506))))))) (q (q (q (q (q (q (w 0x5a4510c55d10ae 0x160c36882e90576 0x19c421c841510da 0x153c3af874d09c2) (w 0xc8c27e87590196 0x32e3ad87630a22 0xf2c3778163146d 0xdd43a8811b0666)) (q (w 0x11cc45885830e9a 0x1d7c244841f08e2 0x1d4c4ab875b09fa 0x153c28880cb0eaa) (w 0x24f4332411b8a22 0x1884332c821083f 0x1d4419986718ebe 0x11c445884a506ea))) (q (q (w 0x46c20b84150a7e 0x1d8c288875b0ea6 0x29b208dc0cb0eaa 0x105445b493d9162) (w 0x32c3aa811b14da 0x22c2515c5430a22 0x1d542888a2b0912 0x106c49e4a2b8196)) (q (w 0x1d5408d8a2b082e 0x2672065c5110196 0xccc410411b870e 0xb5c10081e48a23) (w 0x255c26f8556927b 0x10ba4cec7631502 0x292c0654a2b868a 0x12740958a38945b)))) (q (q (q (w 0x26744ed808900fe 0x18b4354864b0d26 0x1d8c438832b1042 0x1d443af83cb0eb2) (w 0x151449e853f0a8e 0xe841c183a50eaa 0x1d645168329070a 0x249c256850506ea)) (q (w 0x1092065c4fd0196 0x10c09a44fd9202 0x1aa6157830e8c5b 0x14622a9c4c50aa5) (w 0x130427845198986 0x267626289a289e3 0x13aa29dc4c50a75 0x12f42a644eb8972))) (q (q (w 0xcf6188833c8a9b 0x76a1bfc31306fd 0x12e427641db82f6 0x9460be825089db) (w 0xf9a0cfc179033d 0x5e40d143e7862a 0x6860bc81a08347 0x12a219cc3110671)) (q (w 0x5fc25544a982fe 0x253e05c894e8957 0x28524d1c4bd13ed 0x110453149f7862a) (w 0x163e2c78004942b 0x122c9c5930009 0x162c00245898b12 0x162e2e58184800b))))) (q (q (q (q (w 0x6122e5c5cd0309 0x174c0c245cd8ba2 0x1746309831a830b 0xe7218dc6170635) (w 0x1a8c2b6439d8c56 0x15b6352856c8ba7 0xe722dec6a70b79 0x1a5c2da439d8d4e)) (q (w 0x169634085a48b6b 0x16a22dbc6550b6d 0x183c2dc45a98c1e 0x183e34f86588b73) (w 0x175a309c69f0c39 0x1a7c2ee45d78d3e 0x162635085888bbb 0x17422e5c6a10b95))) (q (q (w 0x1a4432d45d18d42 0x1634880048c2f 0x197230ac6910c29 0x19e42e6461d8cf2) (w 0xc6e33c831a8b9b 0x18e22d5c6490b55 0x19242c7462b8c92 0x186632486188b1f)) (q (w 0x16b22d0c6010b41 0x18042ed45ad8c02 0x178630085e08bb7 0x164a2f9c6010be5) (w 0xc5c25445938c02 0x12ae18b84aa8953 0x12aa254c4b70951 0x12fc25944ab896e)))) (q (q (q (w 0x12de209853a8967 0x220a29dc17d1345 0xbbc18544fd89fa 0x18e604389d68c03) (w 0xb84324c20103cd 0x1966045865585ce 0x17c232dc5990a45 0x240421345f18b1e)) (q (w 0x3a453b465d8ab6 0x150420985448cf3 0x1a4649c81348d03 0xe341dd4697876e) (w 0x1a8619588708d3f 0xc32351c5930cc1 0x215c2ae46a58cb6 0x65426d46a7861e))) (q (q (w 0x268e19584df1203 0xf3c348c6910765 0x9244ee4a2d8086 0x984060829e9473) (w 0x290e1f08426947f 0x1c3a32ec0a70cb9 0x21041854a4b818e 0x2986286850494bf)) (q (w 0x1972531c8710eb5 0x19b4275465d856a 0x41423a44eb8b96 0x10ca541c70f14ff) (w 0xccc5314a878106 0x11ca531c7590656 0x1492544c4330106 0x18e2545c30f0b32)))))) (q (q (q (q (q (w 0x1d640c94639811a 0x2a3e0b1891e951b 0x2084548c00f0679 0x1362549c3cb0766) (w 0x2a5e26f8a95832a 0xca254cc0bd0865 0x18d254dc493092a 0x5a41854a9d8c1a)) (q (w 0x234646886d0953f 0x10d4550c087085d 0x23460b488d09547 0x2a461d98a910761) (w 0x1412468c8d10e99 0x1a844104aa5895a 0x14143318375063a 0x1532350c3af095a))) (q (q (w 0x14fa553c55d04e2 0x155a554c54f07d6 0x15442a04aa7954e 0xec2556c2551557) (w 0x164a557c3950722 0xed41d880270016 0x10a41f3863b1563 0xe8c1c54ab3884a)) (q (w 0xca41f780ca956b 0x26842394ab78eb2 0x2ae60b1874c9343 0x121a55dc0fd08e5) (w 0x11d2243c6150c8e 0x9c1bf46158206 0x1d7a323c3b50762 0xe6c34a4abd8796)))) (q (q (q (w 0x1a56270851f0a4a 0x2a2255fc32b0869 0x16543374a8987ea 0x2b0646c849e8cdf) (w 0xdbc2174ac38616 0x2b16065834310d2 0x26a2563c343121d 0xa9c4a94ac988f6)) (q (w 0x2b36236895e9597 0x2b34567c10708f1 0x2b362b2874b0af2 0x14b426f890110cd) (w 0x1d244be855b0aba 0x1d344d48acd1203 0x193c42586570bfa 0x15943a58ac9093a))) (q (q (w 0x2b3a566c75f0796 0x2b34195882106ea 0x2b2424e864b125a 0x1d7c1e585650e96) (w 0x1c3c0828140959b 0x128c43f80a10292 0x23fc568c8d7084e 0x2a32569c6930d36)) (q (w 0xb9c2df827f0402 0x22c046895305c2 0x190e3218ad08b7f 0x16fc480c9010e99) (w 0x1d842b2874b0ec6 0xdd423d8a828b7f 0x193c410849d10fe 0x1094320863f0c62))))) (q (q (q (q (w 0x190c2fd85bf0656 0xf2c56683e115a6 0x1d8c3a989570ebe 0x1d842b2874b0e9a) (w 0xde4018839c8b7f 0xcd417a8585090a 0x61421285ff0c32 0x14ac273858b0b9a)) (q (w 0x9d40fa823d0a36 0xc3c2ad855d12ea 0x183447f884b0616 0x195c325864d0c9e) (w 0x1b440b482bb0946 0x1d7c1e5874d0b7e 0x1d8c396874f0eae 0x1d842b289570ea6))) (q (q (w 0x109429588828063 0x192c32788ff1096 0x14a44548620873b 0xf8421284fd0c82) (w 0xf2c1ce849d1592 0xc43ad83330ebe 0x1d2c4ab87530ec6 0x154a018c7610aca)) (q (w 0x137c434439d84fa 0x2554212851f0656 0x146e325865111fe 0x15122dfc2630a89) (w 0xfec2568643916e 0xd9c26c464d8062 0x15c429f48b789ba 0x19341fd8a83895a)))) (q (q (q (w 0x26a43a5464d8062 0xfec326875d0ad2 0x27f453b4a8d8062 0x38c082870f029e) (w 0x27f41c5847893fb 0x15c42a1825f0e92 0xc44ab8753075e 0x123423d85690e96)) (q (w 0x1d7454684910dde 0x15fc17049fd8c9a 0xb82566c5431593 0x2b4e12f8ad18af2) (w 0xc3a53eca7d093d 0x5c43a6897d136e 0x1b4438781410292 0x109c05080a7015a))) (q (q (w 0x195c325860d11fe 0x1d243af83cb093a 0x27f41f0846b15a6 0x15a43a58a8d08f6) (w 0x1d4c3b1864d0eba 0x2252326c03112ae 0xdd43af867114a2 0x1d6c199875b08e2)) (q (w 0x1d4c4ab80310c9a 0x100444148958ec6 0x23fc4258ab3084a 0x1274325864f125a) (w 0xb824fec3330796 0xbbc5474a5181fe 0x11ec4fe875e951b 0x1d8c396874f112a))))))))) (q (q (q (q (q (q (q (q (w 0xc4293845912ae 0x19363a9864d0eb6 0xc632683fb0061 0x12b429f856f0cc5) (w 0x2a9a326c0cb063a 0x116c1f1849d10ea 0x296424e43e38ac6 0x151c286864f0b06)) (q (w 0x109427e89bf0c7e 0x12ac307868907c6 0xccc2708a850996 0x1d7c1e5864d0eb6) (w 0x1d842b5874b075e 0x1d542b3875d0ac6 0xec422e849c87c7 0x190431f86310c9e))) (q (q (w 0x2342a044fd884a 0xc74331856f0c9b 0x1d841d784ad14c6 0x13f42b3875d0ac6) (w 0xf8c1f0875f0796 0x255c01887550ec6 0xccc3ad46898ea6 0x1d7c1e584fd0d12)) (q (w 0x1d4c3b183e307c2 0xf8e018875512ae 0x12b4350857b0a7d 0x18f41bb85108af7) (w 0x192c496857b0eb6 0x1d643af83cb093a 0x1d4c396874f0eae 0x1d742b1876112ae)))) (q (q (q (w 0x11ec01887550ace 0xe84331457b87c6 0x146a31ec4ad154a 0xccc3ad863d0a1a) (w 0x1d7c1e5849d09fa 0x1d4c1d7857b07c2 0x1d742b1876112ae 0x11ec01887550ace)) (q (w 0x28421b403187c6 0x53c51b8a450656 0x4141ba86ef0e1e 0x11cc23880e301fe) (w 0x13f61fb89a887c7 0xc43b085650e96 0xd9404184368a37 0x15ee2b4875d0196))) (q (q (w 0x2a2421c8abd07c5 0x11cc2bd874b07ea 0xc428d83f51512 0x206c18c8aa687c7) (w 0x9c42ca86770d1e 0x220c2ae81f90376 0x193c4aa884b0a4a 0x138424e8a690ca2)) (q (w 0x9c6470813283f3 0x2f438780e7029e 0x113c21986d10142 0x1d7c1e581f90872) (w 0x2a0c248875b0dde 0x15a43b0875d07ea 0x11ec39687570aca 0x15ee29682908a37))))) (q (q (q (q (w 0x1d6c5228a4b1201 0xc2c06788770216 0x114c05086670da2 0x234421784370e9a) (w 0x220a33bc75f0796 0xd0c310875b0a52 0x20e442586770656 0x193c30685b90bfa)) (q (w 0xf2c24e86570c96 0x1bbc1fb89db0ebe 0x1d643b0890f0922 0x1d8c01883e308f6) (w 0x1d2415a82908cef 0x150a344c24904be 0x17f434486a18ae2 0x28424e86d10cae))) (q (q (w 0x10bc21b843908a6 0x19c2344c3cb08f6 0x7e453484f709ea 0x13841e5872d0eae) (w 0xd0c4ed875f0eb6 0x1d7c48786890656 0x1d2c33b852707ea 0x1d641f1847b0a36)) (q (w 0x2a9a1f1c0310ec6 0x186433e868d1096 0x7e423f847d0d2a 0x1d7c1e589db09c2) (w 0x32c562834f0eb6 0x1d54396874f0eae 0x1502065c7610eba 0x32a12cc55104b2)))) (q (q (q (w 0x1d84018876307f2 0xf8c3aa85670ac6 0x32e044829e8063 0xf8e26f832b09ad) (w 0x2a8a27ac08d0cb1 0xdd423a451b8686 0x19c612f829c8cb3 0xca233bc0f90ddd)) (q (w 0x502245c48f0916 0x5243a9870f14a6 0x191c31285ee891f 0x225646085228d13) (w 0x230607c816f1341 0xdfa480c1ad09b1 0xe9c41149a18c52 0xe145114823882a))) (q (q (w 0x276e1ba8a60937f 0x15124fec25d0549 0x28c0994a2387f6 0x29661d383289497) (w 0xb8a530c25f05c1 0x18442554a63820a 0x1936326853e8c23 0x12ac541c60f0b15)) (q (w 0x1640b78142950b 0x1c3c33b848e9547 0x135a247c15302ba 0x294c0a24677868a) (w 0x59c38786b100b2 0x22c20b3c14902a6 0xe044de4abd881e 0x2b4e1c18328958b)))))) (q (q (q (q (q (w 0x22c256ac20503c9 0x10d256bc41b0826 0x286c3584a5394a6 0x5640b586ef0e1e) (w 0x148a453c8a702c6 0x122c23a4a1b93ca 0xd1404384348917 0x105455e4ad99456)) (q (w 0x2b6e25b8582957b 0x2b763b085630ea9 0x28aa56fc3f71161 0x243c4118881010e) (w 0xe1c473875915be 0x220656e80310ea2 0x142c102899f03c9 0x220425883870a0a))) (q (q (w 0x2206018875115ba 0x26ee1c389bb1161 0xeec56fc341121e 0x1d642b18755070e) (w 0x2b8601887510ec2 0xaec3a589530da1 0xc3c54682a712fa 0x12441ed86ef103e)) (q (w 0x1d3445389bb121e 0x1d5432b860d0eb2 0x1d441e1849d0ac6 0x1d84570875f0062) (w 0x14142ba89ba914f 0x158c3aa8ae1870e 0x22044ab88a70962 0x1d8c3b080310ea2)))) (q (q (q (w 0x26e04d808e9103 0x127a453c36f10e1 0x21b4529487590ea 0x1b443ac83bb0702) (w 0x187a247c421091e 0x15843ae4a538ba2 0x22063b0888115c7 0x1652572c31f092d)) (q (w 0x4d2573c239047a 0xa42574c70f01c6 0x2b409b452f8a5e 0x29d653a874c95d7) (w 0x127a576c3a11395 0x4c32648d191a2 0x12b427980310ea2 0x2bbc2b3875c95df))) (q (q (w 0x21a41b683ba95df 0xe1c4df8ab70682 0x98c5664ab7895a 0xfec2b4874b08e6) (w 0x1d742b4874b020e 0xc43a88ab7956e 0x1bbc2488aba95e3 0x1641fd870f029e)) (q (w 0x2bbc578875495e7 0x199c45e4af19102 0x15743a582a712fa 0x199e327884b0ad6) (w 0x1d7c3ad84e111a2 0xcac53381f891a3 0x12bc31084f3070e 0x220c2a3853f094a))))) (q (q (q (q (w 0x192c32788391096 0x1d7c293872d0eae 0xe0443641f98eb6 0x2bcc48783bd1512) (w 0x1b4424786b1067e 0x12740b383c307aa 0x1d7c3ac81f9093e 0x1d44468875507ea)) (q (w 0x28452141678062 0x25f412f829f143e 0x15ac2ae874b054e 0x193c47f884b0ace) (w 0x123e01887510c96 0x18863a681631465 0xf54358872d94aa 0x1d44247849f093a))) (q (q (w 0x1d7c3ad84e10062 0x7e20b3c1670ea6 0x7e6018875107f6 0x1d2c1c385690eb9) (w 0x1ac45798621077a 0x127c24e83c307aa 0x1d7c018875103f2 0x1d8c57881670eaa)) (q (w 0x31421941679102 0xfec56741f987f2 0x1d661c188368c43 0x1d7626680150671) (w 0x1b4441bc3f91089 0x1d8c21c8957089e 0x10ca0b3c88102ce 0xe0c1a5484587f2)))) (q (q (q (w 0x217432b434b863a 0xc7419184549103 0x23462a3854288ab 0x1a324abc26305cd) (w 0x3c451d497d8c32 0x128a519c0e314ae 0x290e28f8a3b93ca 0x26ea4b5c32b12d5)) (q (w 0xc43a8816708f6 0x299e1fd8aba94ab 0x1d2c3a4825d1465 0x14e609a85390bc6) (w 0x1d2e04580831439 0x295c04c8173024d 0x1c3c29c81350da2 0x1a5229cc03d00b2))) (q (q (w 0x21c224cc4990896 0x229c26b451b8a36 0x1c3e43584a28da3 0xf402c8ae90a71) (w 0x2b8c52a8adc8a73 0xea4194486b8ec2 0x1d763ae84ca8753 0x1264255867b1072)) (q (w 0x1266270844b087e 0x229e3aa8aef10d5 0x159c1df84ab1051 0x1a4c1d688390a72) (w 0x183c3468aa70d3a 0xf4c35885ef0c32 0x199c25189e30786 0xc43a8874f0eae))))))) (q (q (q (q (q (q (w 0x11fc435852708f6 0x1d5424086ef08fa 0x229c3ad84e102ce 0x1262333c7630ebe) (w 0x17bc30786130ace 0x126623e847f0896 0xeb447f853910f9 0x1a34553869d0d26)) (q (w 0xf0c1e986b10c32 0x1d4c24784a313c6 0x1d6c27084990cce 0x1bbc3b1875f114e) (w 0x1d5423f847d0902 0xc43a8874f0eae 0x21ac293816708f6 0x123c55b886a891f))) (q (q (w 0x149224cc0310ea2 0xf544f1853993ca 0x12bc1fd86428ccf 0x21ac0b3847b14aa) (w 0x109a247c499091e 0x5ac3a6449987ca 0x1cb424746438d62 0x123c32180310ea2)) (q (w 0x230453a40318eaa 0x123c0188ab90dde 0x123c321816708f6 0x59e13182e08063) (w 0x10ba247c0c10281 0x282a321c3f5067e 0x286c4f146b18146 0x1640a2472d87aa)))) (q (q (q (w 0x1d5625688708ea3 0x5a438880b50da5 0x27dc213475782b2 0x11e43b7837706fa) (w 0xecc196833506ea 0x192c49688ff076a 0xdde3b8872f0946 0xddc1bec3cb0ef1)) (q (w 0x2d43b686d30882 0x1643b580870186 0x1d5c050803d0276 0xdde17187648277) (w 0x1dda3adc2cd05d2 0x2204251475f8ace 0xaec3be48298576 0xdf61be876a90d7))) (q (q (w 0x7dc1cc840704dd 0x7de08c81170376 0x1bc4388875712cd 0x9be0a4816302b2) (w 0x5b43abc0f51229 0x229e11b877890fb 0x23061c383fb08f1 0x86418681d70eb5)) (q (w 0x209432b886f0c1a 0x24443bc83d513c6 0x229c210803d0efa 0x15ac3b2475b84de) (w 0x40c08088a78ede 0xdda3adc75b1437 0x86417482ef03ae 0x195c306859d061a))))) (q (q (q (q (w 0x1b4c37884410946 0xf2c0a0817102de 0x1de411a826f0276 0xf402c876b1436) (w 0x25c209dc75b0d66 0xadc15c81fb0042 0xc3c186806b066a 0x18342d483b50766)) (q (w 0x1cb44128657125a 0xf5411f826f0946 0x1cbc3b4877d0ef2 0x108401e89110ee2) (w 0x1d2402b86b311aa 0x1bc2010c7670276 0x5240b0814101ea 0x10dc1dc84788277))) (q (q (w 0x9b40c2433587ee 0x148c2c781fb0572 0xac00a830d061e 0xed41d9860d12aa) (w 0x195c32882190436 0x2094251886f125a 0x1cbc3b4876b0796 0x25c21bbc2350ee2)) (q (w 0xae4136801f0012 0xc34187806b00da 0x86c30685a903e6 0x278c43786570432) (w 0xf5411a88250e5a 0x9bc1bb80590d66 0x1da43be87790ece 0x7e01e87710e5e)))) (q (q (q (w 0x1dec1fb85630edd 0x10e4219826f87f2 0x7c010876d0186 0xdde05e86d2803f) (w 0x10dc21c832b1261 0x78c17345a98866 0x4ec13785a88eb7 0x1acc46a803d079a)) (q (w 0x7c3a480c300ae 0xdda00fc0210eda 0x863be8911089e 0x1dba09dc4ad0a15) (w 0x1bc423d8481006e 0x1acc325816f093e 0x284c21483d511fe 0x1b4c3b684410ef2))) (q (q (w 0x28405a80870186 0x286c0a18149028e 0x9be00f83bf0656 0x12cc1f283870edd) (w 0xf042a184d70ef6 0xcac26f85470eea 0x109c2ae855b10ee 0x23fc42582bb1426)) (q (w 0x192c32786d30eda 0x2d404380850186 0x1df401087790946 0x51c050826f0786) (w 0x7c50d81430292 0x14ac3bd426f8ece 0x109c2ad85470a86 0x192c32788ff1096)))))) (q (q (q (q (q (w 0x1de415d83cb0946 0x50c0a480a10efa 0x21c137876b0ece 0x2d43698021010a) (w 0x286c0a380c30eda 0xaec561401f803e 0x212410c4021889e 0xdde076859284df)) (q (w 0xf96115822f0b15 0x61246ac0ef0b1d 0x20f250dc22b045e 0x9ec173483d8706) (w 0x1dcc0c94a3385c6 0x295e15c859494ab 0x14fa53ac0ff05c5 0xb8a207c417081e))) (q (q (w 0x12b42074ab783c6 0x2ae605a8146881f 0x244c43f4acf8206 0x8940f4822695bb) (w 0x211e052884683d3 0x25a2571c1a709b1 0xe7c1c6496991fe 0x141c1d18388871b)) (q (w 0x24bc1d94ae98a16 0x25f64be8aa695df 0x2a9e17f80fb024d 0x1a9a578c05b0449) (w 0x133a353c23509c2 0x1384267c55d10e6 0x2bce1318a2290e7 0x4d257ac1a70441)))) (q (q (q (w 0x1a342a64af781d2 0xe4c28f468d84d6 0x19a431983c70762 0x1bb21c9c8390cf6) (w 0x243c2394af981fa 0x137c0ca858695f7 0x150a57ec4d709ba 0x2b444d44aff810a)) (q (w 0x2c0620a847295a3 0xca22f5c5eb0435 0xd9457d4b019602 0x273a581c4370866) (w 0xfa457d49cf8186 0x2c1e2b88472960b 0x2141704b098a86 0xc3a586c1471617))) (q (q (w 0x104452c48f791ee 0xd8e1b1847908ea 0xefa52cc34115f5 0x22e41df438d871a) (w 0x24ae061892a9173 0x10dc21983650691 0x1512588c3f7161f 0x7c44b84b1387ea)) (q (w 0x2c065008b00962b 0x1faa58bc1ab0545 0xabc47b4b1989c2 0x13740e481ac91ef) (w 0xac43f741ad89ae 0x2c760b486de9637 0x141258fc0c30281 0x137256ac50b15aa))))) (q (q (q (q (w 0xd8c1de4b21868a 0xd0c19443638782 0x2c961a281ac9647 0x162a593c3870a15) (w 0x294c19c4b298bba 0xe9c1ef4a538622 0x93e127828e87bf 0x12fc26086770fe5)) (q (w 0x1aa611a86a88cef 0xd144e488b91439 0x212642482169173 0xa3a4e4c34509b5) (w 0x2c02595c60311de 0x2c0621b84330686 0x2c02596c3430869 0x21c0a34b2f87ee))) (q (q (w 0x2040954b318206 0x3e424884749667 0x2cde042829c966b 0x19241734b398546) (w 0x2cee04385428c93 0x2cf619483ef15f5 0x175259fc03d028d 0xe8c2854b4183ae)) (q (w 0xf2c5214b438a0e 0xf2c57784a29487 0x2d16056842695df 0x55e38a81570d6d) (w 0xeca5a3c0ad1415 0x8d43cc4b498796 0x165e2cb862e9697 0x1c525a6c3330a22)))) (q (q (q (w 0x20825a7c79900a6 0x141c1ba850d112a 0x132a44ac3cb0a16 0x23fc41c84250a62) (w 0x40c48a44cb8666 0x2d463908192922b 0x64a5a9c2fd1141 0x1e840c94b5583ba)) (q (w 0x2d4080814696af 0x2d6e045814096b3 0x11e25aec8750ab5 0x22dc1a34b5f811a) (w 0x2d8e25684dc96c3 0x2d963d183330f35 0xb7a5b3c4ad09b1 0x7141104b6984fe))) (q (q (w 0x154c2c14b6b8396 0x2dbe41c84cc96db 0xb025b8c2fd0ba9 0x145428342c1838a) (w 0xb8a5bac1df16e7 0x2da24d5c1dd1356 0xf543e64b6984f2 0x1e2c0c94b77879a)) (q (w 0x2dee227879496f3 0x2df6385844f0d99 0x2dfe3f7844f0dbd 0xeca5c0c4810de5) (w 0x3d458f4b83925a 0x2e1e1fc8b0e970b 0xb9a58fc101163d 0xf2c3d34b898202)))))))) (q (q (q (q (q (q (q (w 0x2e36199876a9717 0x2ba25c7c2f905bd 0x78c2854ae983c6 0xc842608a809723) (w 0x233e08088ce9503 0xb7a5c9cb2b0611 0x2400b4b9585fa 0xf2c250400986be)) (q (w 0x2e5e2708520802f 0x6c06d4b99846a 0x109448483b09737 0x29d617f8a749213) (w 0x2e7639485630e39 0x13c25cfc0ff08e5 0x21a25d0c1d306de 0x20825d1c36f06ca))) (q (q (w 0x15ac38e4ba58c62 0x15141318713137e 0x144c5524ba7895a 0x13c44804ba98706) (w 0x29225d5c18703be 0xd045d4832907e6 0xe221f9c4ad0e42 0x29261f98459174e)) (q (w 0xd1c5248b010e39 0x2d440f281a7116e 0x29261f984ad0e42 0x77c48083671755) (w 0x2240428a49030e 0x12b4046825b04c2 0xfec3314a4984c6 0x15141fc8347063a)))) (q (q (q (w 0xfcc25685011492 0xe261fd83889493 0x14fa5d3c8dd0435 0x141c1f983890ade) (w 0xe262568a491686 0x1c8453984ad1551 0xfcc1a38389154a 0x1b3c222865c87e7)) (q (w 0xf84043808101be 0x1c4456a82630a8a 0x2d440e281a9034e 0x142c55282050aa2) (w 0x1c6c3268547095a 0xd941a18369116e 0x12b4395838907e6 0xfce2a8864c8713))) (q (q (w 0x13740e4820516a2 0x8161c48869095a 0x6b21f9c4ad07e5 0x4c331465d84c2) (w 0x81427984f1063a 0x19742a283fb0a82 0x7241f98b5103be 0xe2443484ad09ba)) (q (w 0xfce10881ac840b 0x96c32ec51516a1 0xe2443484dd0392 0x292625682050a0e) (w 0x29242a085510cb9 0x13740e482050a0e 0x816256838910d2 0x1b521c4c3870779))))) (q (q (q (q (w 0x1b4a32ec795088a 0x1baa524c77d088a 0x1b725d4c43f0882 0x113c3674bad889e) (w 0x2ec6220879a975f 0x2ece5d48bad0fc1 0x2ed636d84410f81 0x1b925dbc08b0865)) (q (w 0x11043744bb98882 0x2ef625785449777 0x892102c2050e51 0x292a5dfc1cf0392) (w 0x5ac3574a4b8296 0xf643b546af82b2 0xf663a4805313ea 0x1bc24fac0530ed5))) (q (q (w 0x11c2c94bc18922 0x58c46d4bc38c36 0x1abc0ab48db85de 0x1abe21f8bac82af) (w 0x1a32004c1b90011 0x5a401041b98a5a 0x1a3601e89828043 0xd8a4c1c34710d1)) (q (w 0x540cf4bad870e 0x1ab41e686f8978b 0x9ee13d829e978f 0x13321a4c3490869) (w 0x3d424749dd93ba 0x30413082a49793 0x2f360ae86f49797 0x2f3e26c88b709e1)))) (q (q (q (w 0x123a5e8c0870a89 0x5025e9c0c10196 0x7942834bd58176 0x67e2ec819e97af) (w 0x27da337c66f09d9 0x138440b43318662 0x138440849f79012 0x200c0c94bd9900a)) (q (w 0x2d865b084dc97b7 0x1752065c0c10195 0x21d42ae4bdd83c6 0x2f86209843297bf) (w 0x1b25f1c0bf053d 0x12fc0c9487b90f6 0x2f9e129819297cb 0x1db22e6c5cd0bfd))) (q (q (w 0x13842ac45ff9492 0x41c5af82e09493 0x2fa61fa853e96bf 0x11d25f5c0e50b25) (w 0x2b9c30d4bed81fe 0x2fc612e829c97df 0x272a5f9c08312d9 0x272e219843706ca)) (q (w 0xa7a0cfc5cb033d 0x6ac14e4bf5818a 0x2fde1998718853b 0x161a559c3331565) (w 0x2fe615a8445014e 0x2fee5b48b6b17c9 0x64a5fec2f905c1 0x1f1c0c94bff8fee)))))) (q (q (q (q (q (w 0x1f240cd876a9803 0x3c407386fc9807 0x301e02287ce980b 0x30262b285610f1d) (w 0x302e05680a30db9 0x1bb2606c0a10865 0x1db2075c0eb01e2 0x302e60586d3014a)) (q (w 0x303e0cd80a30dc5 0xeca3f9c7f30325 0x202a46ec21911ba 0x2c0a608c77d0336) (w 0xdbc40c4b0387ea 0x106c57f436786ce 0x280458183670652 0x22221b3c3f508e6))) (q (q (w 0xa4a1b7c01700a6 0x65459c441b815a 0x8d433f8b9895ff 0x156429484cc8cff) (w 0x305642589c71827 0x219c26685471471 0x212c46f89c70ab2 0x2dce0f08b729473)) (q (w 0xfec17385031405 0x232a60bc1070c42 0x261c2664c1983c2 0x306e11a830c930f) (w 0x307615781510615 0x307e1308b3b053d 0x253259dc0851675 0x1044a44c2180a6)))) (q (q (q (w 0x17cc3474c238466 0x26e440f87a6984b 0x309e0e582449373 0x1dc03981cd0489) (w 0x1de12f854280e7 0x73651884ff1195 0x91615789a50d51 0x274227fc3330769)) (q (w 0x2a4c3e049d1831a 0x1f845d988289527 0x2e643cd48298dba 0xe1c3e04c298fba) (w 0x30b615d8a9e9857 0xc225c9c2511725 0x184242bc55d10ae 0x1564292852907a2))) (q (q (w 0x181c304884b12aa 0x184622584470612 0x78c25585650f09 0x143430c85070cbe) (w 0x2554292852107a2 0x12943ea87af0c12 0x2f4c38d4c2f8fb6 0x30c6186814902b2)) (q (w 0x1844153890b185e 0x1f543d784470896 0x30ce3ee87e109c2 0x151c2948c1f0fbd) (w 0x1f74303884b1106 0x242c6188c358fc2 0x13846198857054e 0x2232618c7e10fba))))) (q (q (q (q (w 0x1c6c35e8c3380ae 0x30de0a4815902d6 0x2a1261cc1e314e9 0x1e12542c56505da) (w 0xadc61dca8512a6 0xc3c15382b91216 0x112c5d98c2f186e 0x30c439c87d5088e)) (q (w 0x30be3ee87e109c2 0x15741538c351215 0x1f7427086071096 0x2f743c24c358fc2) (w 0xc3c15c82b7150a 0xba46178c35186e 0x1f6c39c87d51862 0x276438d4a858fc2))) (q (q (w 0x502617c14902b2 0x30f607b8c319616 0x1f4a308c61110ad 0x197c1c384ab0ac6) (w 0x143430c87c10a0a 0x14945cc83d10796 0x1f6c25287d50f5e 0x2554225844709c2)) (q (w 0xc3442bc609186a 0x1ebc308890b185e 0x1f7427084c70faa 0x30d654287530fc2) (w 0x215e3ee88570fc1 0x12ac012800b0d45 0x305410b821b0526 0x1a1433e859d0bfa)))) (q (q (q (w 0x164446400b8336 0x2c29283cb0f82 0x1c6c35e8c2f0eda 0xc3c0a4815902d6) (w 0x131c39c87af10ae 0x1d4c3f087dd09c2 0x30ec36e400b950a 0xae448582bb056e)) (q (w 0x1f5461a800b054e 0x1282005c7e10e72 0x186c351c3d10d2a 0x186242bc4470896) (w 0x14a4255865f0d46 0x15742ac84470896 0x182c425895511ae 0x138418586070c12))) (q (q (w 0x197e2bb85d48a53 0x14a2351c1e30a0e 0x19842ca82b705d6 0x1a8c3c285650956) (w 0x8e411e8753186e 0x1f543d7800b046a 0x1f6c3f084a50e72 0x1d4a005c79b0fba)) (q (w 0x126c2ae45298d46 0x1a3a446c30f0937 0x9d4542c54d15ce 0xc2c2ae8559088e) (w 0x1c6c61e86fa982b 0xba40a4815902c6 0x280a61ac309061e 0xa9c48588bd010e))))))) (q (q (q (q (q (q (w 0x14842cc8c349877 0x2bce57987d28b33 0x12942b485670f0a 0x2e00584a70fbe) (w 0x564253c9170e35 0x30b418586dd0292 0x31062b983d6987f 0x30ba621c02503b5)) (q (w 0x310c10d4c2f986e 0x112c5264c43842e 0x31165e4876c949b 0x5a40ac84a70db9) (w 0x311437d44a78292 0x340d14c458e36 0x2c5a0d1c2170432 0x2f3c0e98b37966e))) (q (q (w 0x1294623c8bb0356 0x171a624c00b0fb2 0x92c555859503da 0x6540d388670492) (w 0x1f7c26f84e909b2 0x1f543d785650c22 0x1f743ec84a50e72 0x12a4330876d0fc2)) (q (w 0xc3c30188ef0016 0x7b661b8c491216 0x654223824f0a99 0x13a45e7855d0ab2) (w 0xbb417585950366 0x181c477884b03da 0x1ce43ea830f0c06 0x1f843ee87d9094a)))) (q (q (q (w 0x3124485876d186e 0x12a430e868b0cc2 0x440d041ed8016 0x23bc4338291049f) (w 0xbac125830b0c06 0x176c0f6823d15ce 0x1ce43ea84a90cc2 0x8443f087dd0016)) (q (w 0x3124485876d186e 0x30aa0f6c7850ad2 0x85c0eb850b112a 0x136426b81950656) (w 0x1f7400587d9094a 0x22560f9881a8c3b 0xae40d181d90b29 0x137c30882b70562))) (q (q (w 0x21bc2b587d30c3a 0x1f8439c87d50f5e 0x7b43a982350f0a 0x19842ed87db0fba) (w 0x3112615c00b0952 0x5240ac81630562 0x30ac301830d0612 0x7b43a982350fc2)) (q (w 0x22342924c2b8fba 0x21bc42586030cf6 0x65416682170bca 0x6cc15c84e9179e) (w 0x30ac17682eb0b2a 0x1ce43ea84a90cc2 0x1f8400587d9094a 0x7b43a982350f0a))))) (q (q (q (q (w 0x7b63c285690fba 0x732351c4a50d45 0x141c3b685770ade 0x60c0eb87df1726) (w 0x1f4c62182170ac6 0x137c26c861d032a 0x12943ea87af0c22 0x178416487e10fb2)) (q (w 0x2c25486610be6 0x1f6c351875310de 0x2f3a0e6c7dd03da 0x310c2ca81950366) (w 0x25cc26c45f38bc2 0x310c2f9819504ea 0x2a5c10b45e18bc2 0x17840fd81f10b32))) (q (q (w 0xc3c303884b039a 0x1f6425287390faa 0x198425382c90fc2 0x1a8c3a9800b0952) (w 0x21bc3ee81ed0fb6 0xaec4a986dc8017 0x12a6153890b039b 0x2e0f687e10016)) (q (w 0x180c254c4a91869 0x2e0f687e10016 0x1f6c00582350a51 0x2e0f687dd094a) (w 0x159c294caf30fbd 0x12940f6800b0ac2 0x5640b18c448017 0xbac52b41ed8292)))) (q (q (q (w 0x8d418680b105da 0x13645df8bce8bc3 0xacc15585948be7 0x1876029871a8c23) (w 0x13645e781d31671 0x2e005879a8d47 0xbbc1cd8447090d 0xcbc18680170946)) (q (w 0x1a0c410860d11ae 0x2094292892d0d0a 0x1f4c1c387c10796 0x78c1ba87850ad6) (w 0x1ebc28685070a0a 0x25ce61b84e10faa 0x133452bc2a715fd 0x19ec3068839061e))) (q (q (w 0x2c4b985210d0a 0x1f6461b87e109c2 0x151c4314a97988e 0x1f7c61d8a31186a) (w 0x1f6c2b485610f0a 0x311c3ec84e1152e 0x1492431c79b0fc2 0x1f041e5882107c6)) (q (w 0x15ac3ec87d3070e 0x78c1ba878512e6 0x24b428685070a0a 0xc3c30489550c06) (w 0x1f7a1f1c7db186e 0x1f4c12485630d02 0xd041c4828f0652 0x135c512805b032a)))))) (q (q (w 0x1f643e086bd09b2 0x13841e183cb07aa 0xf8c290852309be 0x180c47787d70fb6) (w 0x30dc187860912aa 0x159c294878487c7 0x14a62b484d78ac2 0x1db43f0890b07c6)) (q (w 0x7321f1c79b10c6 0x3ec17041cd854e 0x149426487d88d03 0x6541e588210d46) (w 0xdd41c382170f82 0x21bc283850503ae 0x4c9925a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(4,1188999232510689289),(5,14362107990),(9,134706483552362),(11,1585329197416046624),(14,954875282531164297),(15,12215115830),(16,544986136809275417),(22,14631256171),(24,1425454),(27,120960977617055),(57,62870562861605474578579596),(59,1099011913835569335),(62,103366643826847),(77,7859258829188887683222),(88,11806425149669892284448),(101,101167351980187),(117,711654509138894875),(141,1058466323049865375),(150,1035945575932575886),(157,1094503917571096746),(171,10604380193),(179,133603280773274),(194,14905419600110310195234),(207,2028374673607142817089751238328326),(208,10847144907794660253702),(209,747804643539490373091471999016),(214,1040455772025569454),(220,222109201236019),(230,64684431255891486253260857),(237,10994736881380184383498),(244,1053944579131490446),(246,963817603619799073),(251,212523165492200682788326650029407069528578917757329434),(252,133605160050871),(257,1035945575932575759),(258,1058472916629209118),(280,13577348635934796931113),(290,279794095952431733781381193750),(295,10847144907794660253719),(296,1378164162030895155),(300,133605830910133),(311,1445681871819456526),(312,3394561215127013769238),(317,851281496925184150),(334,1040432681274720431),(352,101717040857255),(353,12416630936),(354,11806208971939372072977),(397,14794739153262386675778),(408,17115838912022541379696567684838801414),(410,8080642292014457733263),(412,12027664488512367419398),(413,119857237327965),(414,12027736550504451858438),(420,8486475169637231820950),(421,8671005660219488985293),(433,8412701699742960402574),(435,8966167083895043580058),(439,34155548960833047976206358),(443,123615100291544634567647238),(446,113261912137782),(447,12175328519691929477130),(452,1058466322915647630),(454,8634058125027915120782),(457,13245271208861257801798),(462,134706416484531),(468,1067478470241165512),(470,3547423),(491,133603280773279),(492,63173938059685388611739663),(495,121510062260368),(497,8338892187851826053168),(498,117269494144196338226946082),(499,1522279352254496851),(505,1040455772025569327),(519,1094503917571219669),(525,11437373169657520111647),(527,2941263),(554,14564376781),(579,247616118703174372530829410332),(581,8412701696994047139994),(583,100616052662426),(588,12618090910408166268950),(589,13872496536164535566369),(595,963873130366378017),(596,96721961617873538208243760),(597,194621209395299),(599,15705358563),(600,16242229475),(601,16242262243),(603,16443400371),(612,4605604818357674101672314645582431705509527599),(613,124825834094778407486939215),(615,36573843430029008950460454),(619,1017931170711257146),(629,2271889873848535090615370251567138),(630,13282196222757367775272),(632,15638003880),(634,128657021952174),(638,120960977658043),(639,12322888959833724805134),(648,12322934004626561294410),(652,130307833036972),(653,8523422707028164534470),(660,124259176112214),(663,93696068076206599713513494),(668,1589832797848731696),(669,526953045662466088),(678,1675403390463148084),(681,134706416484532),(682,111225640025567413313937456),(687,8412692695292820635790),(694,1837531327244222522),(701,11437508310082001494038),(706,1751936541212622854),(707,36573843362457421347078166),(708,1769950939722104838),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,1823994135250550790),(712,8966158066798841749654),(713,1842008533760032774),(714,15089887040847405711394),(715,1508763056686546982),(716,4340898678912289572202364105326640),(717,3514655),(718,3547439),(719,750248187656341085507639566350),(720,3350793),(722,3481873),(723,3514641),(724,64987511112381206024683534),(725,3318037),(726,3350805),(728,101167352135833),(730,3449113),(731,3514649),(732,3547417),(734,3416349),(735,133605831098555),(739,963869287847886934),(740,106691061284777037918363670),(741,14499591230488700059682),(742,11695686131284848214050),(743,269902968788123804504984715298),(744,14499591248083033849922),(745,1783488131715776570),(746,12617998506),(747,3186983),(749,3350823),(750,3186987),(752,67963271955192637887850520033454473248),(753,1288059732078305294),(755,3481903),(757,34155991687194967395319822),(758,3186995),(759,14315123807345938333762),(760,1382641371768242182),(761,1040455770481934478),(762,2892087),(763,1400645325454360590),(766,3547447),(767,963870386016690230),(768,11806208973589243494429),(774,3547457),(775,3187043),(776,123617129618052973334986786),(777,3187015),(778,120960977551519),(779,3252579),(780,14942313105852063088706),(781,15052993570294320398402),(782,7895918079573114609679),(784,133605361270971),(786,3187019),(789,3318099),(790,10551893412126692425745),(792,3481935),(793,3514703),(795,2482463),(796,126457998663854),(798,73450951463264434129682638),(799,3449175),(801,8966104026902922125513),(803,827043686533867342118183862342),(804,8633927509641927180442),(806,16376553698),(809,3394597274163891191830),(810,1053945129088696474),(812,120960977158219),(813,1445717610041311280),(814,837753099548024890),(815,15906332842),(817,8707921672962785788108),(818,1616854393935183942),(819,4169432583401338306577),(823,2434149150677748454006948261855266),(824,1094477526137757862),(825,269902968788159846498022473772),(827,125908511481958),(828,86441553801710807428620317),(831,299615645646426766220542205984),(832,103366643826845),(835,3383667),(836,454634856505781752285016908601761049657410),(838,87421509361679),(840,24181431311140196295327758),(842,500915750973232424705161973518060919259202),(843,23879015370781403396653070),(847,8634058125577939419334),(848,133605495554226),(849,127008761110694),(850,34156139261156903793066016),(851,299615645461891771489036132384),(852,96718234826095207838384153),(855,117657945710681),(856,16926990841650492131713038),(872,1040456873416532166),(903,4464634540574997348384),(918,4169450597799847788561),(933,127008023109787),(936,932333094467453073),(938,8966176092744169619654),(939,87971601817753),(940,1058459725644046478),(941,1058448728716075162),(942,886463599420017561080559157320),(943,128655075008566),(1017,1035926881885814886),(1036,1094495120471548102),(1037,1639370194860736556),(1038,106393515870362346353270864),(1039,95667176218673),(1040,1504264403250921542),(1041,125359158403281),(1042,124523824041323385426673696),(1043,113813011112078),(1044,64683139546934621331914784),(1045,100617260548153),(1046,1094493471136932041),(1047,36574175493948582075686982),(1048,8043712770668483002454),(1049,103366643826715),(1050,11142049619144025038865),(1051,133605160050841),(1052,3383655),(1053,1445712111812001830),(1054,1058459725644292241),(1055,3383583),(1056,2629919),(1057,1445673074652561430),(1058,133605160050838),(1059,26599578080260235488075790),(1060,1445681871819456550),(1061,3449209),(1062,126454038577241),(1063,8486186887577791701081),(1064,968374535870169230),(1065,10201464921),(1066,702623118883528763),(1067,555401974442485474633341563492020441858080),(1068,103366643826839),(1069,36574286156398625823326246),(1070,1950094376537817120),(1071,1292568830941724704),(1072,2941215),(1074,3088753),(1075,11437526296992653131814),(1076,1094503917638443206),(1077,819690870134980633),(1078,1026940026482163865),(1079,3383599),(1080,1040456873416392902),(1081,36574175471422335722389542),(1082,207264116572192),(1083,36574175471417936736157721),(1084,4464634531778367258656),(1085,111526358554691710335696904),(1086,10671595673),(1087,1585315452715278367),(1088,1589806406348177440),(1089,13872496542763753201752),(1090,36574286196931022469922886),(1091,2892063),(1092,1589788262728384526),(1093,1058448728514674830),(1094,931027628072755621791659393072),(1095,14631256184),(1096,12483166299),(1097,119859250970654),(1098,1639370194860736555),(1099,14631256176),(1100,14630649915),(1101,3023207),(1102,126458468450406),(1103,126453501706321),(1104,103366643802285),(1105,2028448957264014187371642338213922),(1106,11142297321521979711530),(1107,119859251167286),(1108,3481959),(1109,1364608281359892494),(1110,7490080713748104462364),(1111,83567246254135),(1112,1058466873409683663),(1113,133605831139506),(1114,1094495670428688586),(1115,127008761258150),(1116,8523422700980246069390),(1117,1044962122311065775),(1118,1094477526137757846),(1119,1026937277300465809),(1120,1094503916765831322),(1121,19647258394216945615552526),(1122,133603012305046),(1123,133603012305049),(1124,34156139261147557071765518),(1125,1094478076094898346),(1126,103914385440826),(1127,102816283877533),(1128,133604757094517),(1129,932341340871843994),(1130,122407096840658888262115334),(1131,3514721),(1132,2892097),(1133,3394561233270834855965),(1134,24181431311148993462222862),(1135,3449143),(1136,157786093256736),(1137,86322065391674),(1138,10884029409635961733186),(1139,1040449725382910154),(1140,120410416455834),(1141,8043496567099238236206),(1142,1445681871819423758),(1143,3383607),(1144,36574286156372784414244886),(1145,36574286084320138514333728),(1146,2629943),(1147,19647073926779507122053142),(1148,1292563883072208918),(1149,2810143),(1150,26599578080272879938953242),(1151,3383639),(1152,8560329705972183711912),(1153,2547999),(1154,126456253759655),(1155,1950085030084919310),(1156,26599578134329822517215302),(1157,117659958689849),(1158,1040432131183337622),(1159,125359158419656),(1160,117659958714422),(1161,2892119),(1162,120407261962393),(1163,102815075917977),(1164,133606032556210),(1165,16309330098),(1166,1589797059895279630),(1167,3394597262067920928800),(1168,120411020517526),(1169,1062978718233223343),(1170,932341340804694166),(1171,1094504467595583658),(1172,19647258394225192422604814),(1173,120410952958111),(1174,3383631),(1175,2892111),(1176,3246987288378477903886),(1177,1094503917571162290),(1178,968388282987126926),(1179,2941271),(1180,2744607),(1181,15705260218),(1182,103915862737067),(1183,1044962120432017583),(1184,1040432130981970062),(1185,8486340029205837258813),(1186,8929061886975671803965),(1187,13208413754460270542886),(1188,19647110820264355939139598),(1189,16309330130),(1190,14508844000472858901004302),(1191,14430150809),(1192,102816686727318),(1193,102816686727321),(1194,3481969),(1195,133603213525146),(1196,716158662750707862),(1197,968361341596418201),(1198,1053962723422486682),(1199,103366643867802),(1200,8486484158686758821927),(1201,103366643761203),(1202,103366642786347),(1203,87971601817750),(1204,1544801199621603384),(1205,113808983597127),(1206,102816753819802),(1207,247613398103517356855681695750),(1208,247607957051759260403119505414),(1210,13872496542212319518776),(1211,6862832853051513225232),(1212,1693419988129865753),(1213,19647258394225192691040270),(1214,62476170255734852596722090179832643650),(1215,990912328639144095),(1216,13872496542762075086873),(1217,73450914556265487358607560),(1218,13208332681418425950255),(1219,1400676665629884454),(1220,1058466322848465038),(1221,299601136617913825975664427040),(1222,11806461178466844147744),(1223,1657386792259018769),(1224,13872496541113814548536),(1225,1508768004556062768),(1226,1058448728581857422),(1227,711635265403674654),(1228,1058470172078719165),(1229,1026941125658230984),(1230,134706416525492),(1231,120410953302203),(1232,15053020595190619529226),(1233,127000640020519),(1234,1445686270402904086),(1235,19647258430258388293386262),(1236,120960977617083),(1237,842269349196808334),(1238,8412710713539755106449),(1239,986391134678106271),(1240,87421577265242),(1241,1058466323049865370),(1242,1693481561116835896),(1243,95667175825457),(1244,95667175694383),(1245,129207382008015),(1246,14765744330),(1247,129207784661197),(1248,35188197744665),(1249,972895730905194646),(1250,1094495120404332698),(1251,3449191),(1252,1044962121573064870),(1253,8412710711340798935190),(1254,8412710711340798976150),(1255,120410952949902),(1256,12416557208),(1257,13872496542762007986201),(1258,8486326530506415726742),(1259,1035928531555958934),(1260,1035928531287408799),(1261,129207783759947),(1262,108207863961089854363459622),(1263,1094477526070509718),(1264,1094477526070542490),(1265,1585329197147226129),(1266,3023201),(1267,1094495120471548054),(1268,129207314784410),(1269,1094498968963555482),(1270,1058466322915647686),(1271,1585317652208025625),(1272,118211594494102),(1273,6715263390866586460175),(1274,7600878243190485016591),(1275,1089997561312190569),(1276,118211660873787),(1277,26599578134303431016529942),(1278,102816619479190),(1279,3394597243924032733206),(1280,120410617782426),(1281,1094498968359362743),(1282,133056142303399),(1283,127007620407462),(1284,8634067138824709456076),(1285,16926990841650492131688462),(1286,986391685037965471),(1287,4169378540207890579470),(1288,188572150399008),(1289,3247018814125625311254),(1290,3210093795282921119769),(1291,157785824821280),(1292,10551803340134145040406),(1293,122105197422654854925770786),(1294,1040449725517127830),(1295,1094490172064940138),(1296,36573843362462369485094944),(1297,133605831172274),(1298,129207784562893),(1299,936862535235395729),(1300,716156463458951310),(1301,1040450275608510671),(1302,34155069322960886986653713),(1303,986402131606118542),(1304,1099011914909311159),(1305,102816485294234),(1306,986376289995956366),(1307,3246987288378746650656),(1308,8539496118570289373311757392994342),(1309,202865801560096),(1310,102815746965565),(1311,133603012305055),(1312,1292563883072307222),(1313,4169450606598625550368),(1314,3246987262537337356310),(1315,1657386792527921231),(1316,13872496542763753201720),(1317,10551785325185745502233),(1318,1585333594590093344),(1319,126455716888743),(1320,986391685037965469),(1321,247614002861602096447494873094),(1322,819754099772031030),(1323,12281389095),(1324,69823878784446227403038874),(1325,55917283791708376690819104),(1326,515044718053547157649987059848),(1327,1292568831210225696),(1328,1094478076094898330),(1329,986391685037899935),(1330,87421510402081),(1331,133605428519069),(1332,4169450606598894059600),(1333,4169450606598021529670),(1334,8486475169637500305608),(1335,11437373169657520209951),(1336,1657386792527716400),(1337,1067482319605629128),(1338,120409073991837),(1339,10551929453568162258970),(1340,289712427268365160154757873716),(1341,13208413754460270772294),(1342,3394597274164025098262),(1343,990912328102273183),(1344,1040457423172321486),(1345,13097638680886774136866),(1346,2373324208112046637570627813646370),(1347,118761685926043),(1348,1094495670428696791),(1349,34155991687204313848217632),(1350,3394597262067853819933),(1351,3394597262067920928797),(1352,827042477460455760500823244872),(1353,6775132009210403906441484098420808),(1354,127558852821031),(1356,972895731106177177),(1357,125359158263965),(1358,2744641),(1359,1441187618913452057),(1360,118761685827735),(1361,932332544577454225),(1362,1094504467595583690),(1363,990894733097410708),(1364,133605831139541),(1365,133605830860978),(1366,133605830877365),(1367,1504253408134668358),(1368,1012735900393213761054998544407),(1369,3813882065134531181969828853543102339344777250),(1370,130307833053387),(1371,1058449279075868826),(1372,87421510426766),(1373,120960977617053),(1374,1058466323519676623),(1375,118761685434439),(1376,176477790994464),(1377,3394597262067920994336),(1378,120960977592525),(1379,8523422704279586791623),(1380,1103503417291456666),(1381,102816619372601),(1382,8966113030801762697370),(1383,120407194804366),(1384,986403779665871002),(1385,8670996651920655474888),(1386,1058470170803519662),(1387,1103511116020621519),(1388,127008090284239),(1389,1062970472500002995),(1390,1544783056068943903),(1391,8671010171516435947719),(1392,129207784661199),(1393,1044962122311000233),(1394,995415378108162204),(1395,123616834470152191827386402),(1396,8670987648019868377263),(1397,10551929453568162258958),(1398,1026942225639629000),(1399,4169360520861242884110),(1400,932341891634348177),(1402,1040428282691272873),(1403,10551947455322220896270),(1404,986375190214852636),(1405,1026941125658214554),(1406,571996609764109550677930729494),(1408,69823878784448976383066262),(1409,8966144560948835467414),(1410,8412701704141745488026),(1411,134704872964250),(1412,1094495120068591770),(1413,103366643630231),(1414,846779544954421390),(1415,1035946125889749142),(1416,1035948325248549014),(1417,1094498968963571890),(1418,2028404386888390116774549011906566),(1419,1040432681274695830),(1420,981851246267523162),(1421,981834201152561207),(1422,981868287690809377),(1423,118210050654367),(1424,1040455773166624934),(1425,8523422700980582056135),(1426,8523413693780991590574),(1427,1058470171944542378),(1428,11031603344631304355874),(1429,1445686270402904102),(1430,1040450275608436886),(1431,8523422703179806228630),(1432,120410684514446),(1433,8117517755318208249996),(1434,120410080534685),(1435,1040432681274695846),(1436,12349530278),(1437,16376553623),(1438,8966144560948097646746),(1439,87421510402063),(1440,12617998379),(1441,129207784546474),(1442,12617969311018801094687),(1443,26296202859679909463449614),(1444,1504264403250921486),(1445,927803650880184367),(1446,34155991790799201449361446),(1447,927828388952268815),(1448,810742502202261534),(1449,12550791341),(1450,8412557569709665771688),(1451,98967590600768),(1452,102815008759950),(1453,116009215451286),(1454,4464634533977927385120),(1455,120410080772283),(1456,1040455773099507878),(1457,1094503917571063974),(1458,1035945567341568064),(1459,1094503917638443174),(1460,102816753819818),(1461,101716571013289),(1462,8929287102147990094004),(1463,1860043827621675046),(1464,12550774954),(1465,129207784399021),(1466,129207784300717),(1467,13825089553),(1468,837768498281513018),(1469,102260554547225),(1470,85772108242972),(1471,119856968712281),(1472,837755298839748666),(1473,1860030631871332366),(1474,118208238706845),(1475,1094501167718318230),(1476,102816283967647),(1477,5436465216),(1478,7600878270131204579382),(1479,102816485359786),(1480,1058470170803527855),(1482,102816283992234),(1483,13577348635934797389872),(1484,111225640025577860217970735),(1485,65289410570967669760229521),(1486,133055537987614),(1487,990912328639144093),(1488,15638143161),(1489,1094503917571219657),(1490,1914091969341636678),(1491,1508732266602610702),(1492,10201276503),(1493,71032915316044996990574763),(1494,8670996655768945770638),(1495,711652312129151006),(1496,117653717385241),(1497,14362542169),(1498,963883580156223566),(1499,118761685475478),(1500,1053925882802675799),(1501,1089954680358510679),(1502,1094503367748239538),(1504,995415926386376732),(1505,16617053857906804222925970538349322246),(1506,10847005300604660940839),(1507,927827294809628700),(1508,100616052662429),(1509,133602945056927),(1510,85766202204185),(1511,127008760987814),(1512,133605830836375),(1513,101167351988383),(1514,824246703410593945),(1515,8707921672960638042284),(1516,1053968764226060393),(1517,98967590600824),(1518,129205234262191),(1519,4464580490782398939168),(1520,1103500670391722134),(1521,968375087236792473),(1522,124806650757288),(1523,8412557571359201657000),(1524,1099011914909573335),(1525,123615100178952994481725446),(1526,990912328102273181),(1527,18777373889419200718953653516160606242),(1528,102816686727334),(1529,102816753819799),(1530,118209849516210),(1531,7600770183740147687454),(1532,4464580488031405129753),(1533,8375664084311025746090),(1534,102816485359770),(1535,1053941280395296874),(1536,927840490828922958),(1537,8486430115490425069607),(1538,981870484633411611),(1539,8929151935873978343439),(1540,15704998003),(1541,963870386016215063),(1542,118761685925911),(1543,69518842685763405895426071),(1544,1035927977906790439),(1545,931039112868091513011654033446),(1546,4192975678860301862589501662301318392869830688),(1547,8966176086144348250290),(1548,8966176069101918019757),(1549,11806425149670160719904),(1550,11806208974138932191257),(1551,134156727550135),(1552,23878056036510077672480790),(1553,19647110815760756311769105),(1554,3055923),(1555,101716705263788),(1556,111229071156004367213707311),(1558,1441218405574606873),(1559,8486466144837736865825),(1560,846779545021571226),(1561,96218006151313),(1562,96721961617854295345397808),(1563,963866533296611361),(1564,1058466321506099357),(1566,846779545021571229),(1567,792346309573620025001932980280),(1568,134706483388575),(1569,747805852612901954708832616486),(1571,127008761110703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95435181a90b8d 0x15bc61485410fb2 0x1f7c264850d0a2a 0x1f842b585650fa6) (w 0x1a8c31c8a0290c7 0x85c2b181950fbe 0x141c26481d70fa6 0x1d4c431878510de)) (q (w 0x86c01e83888993 0x1f042b181950fa6 0xf0c1e587df0d46 0x30a42918a310fb2) (w 0x1e14264850d0ade 0xc34304895510c6 0x1f843a9828903da 0x2f3c3ec46a390de))) (q (q (w 0x85c0c381950336 0x1d4c28381d703ca 0x25cc2b7864c92e7 0x1db43c285650fbe) (w 0x289452e86bc952f 0x1f045d983c307aa 0x137c410855d0a4a 0x13640e781d50656)) (q (w 0xf43ec8bcf09ba 0x85c10c81950336 0x14140eb81e106ea 0x24b443787e10a0e) (w 0x6545a0821694bb 0x2bce3ec84df09b2 0x14342bb8c290a42 0x212c4aa8a9714ba)))) (q (q (q (w 0x242c18486070c12 0x1f843cd86a30eda 0x1a8e1f1875310de 0x2ec54bc1330e35) (w 0xaec15186dd0142 0x65430680b1054e 0xb3443182170d0a 0x21bc41f87e1059e)) (q (w 0x30d2431c28903da 0x736342860d039a 0x1f02264c7e10992 0x148c1e58aff9376) (w 0x1f7c2b187d3039a 0x14342ba856f1462 0x1d4c43187850992 0x22dc19441cd8fc2))) (q (q (w 0x66c1f787d90993 0x1f7c433853f032a 0xb2c289856f0fa6 0x1e144b9856b0aca) (w 0x218e3f087530fae 0x14342cc867f15e5 0x1824425895514ba 0x218c2538c350c0e)) (q (w 0xba40e6876d1216 0x1e6c43788ef0d46 0x7363f083e30ea6 0xe1c2ccc56b0fa5) (w 0x1b744a9878515aa 0xf2c15382bb0f82 0xa240f68825061e 0x1b7233fc6030fc2))))) (q (q (q (q (w 0x5a438d86fb0eae 0x2c40a4815902c6 0x734301867f1216 0x1f6c1f187530f36) (w 0x162c2eb81a2839b 0x13840cd84cc87c7 0x14a40e6467f8fb2 0x14a62b48784839b)) (q (w 0x9744fe80830eb5 0xf2c4f687c08d47 0xbb40cf46dd8786 0xc3c18682b70572) (w 0x1b7429286850c1a 0x29ec266832b002a 0x1f7c25687d909c2 0x1f542b585650fa6))) (q (q (w 0x1d4c61b800b0e72 0x1a8e0d586a2833f 0xbf40ca8bfb0ce1 0x12c427088cb099a) (w 0x1e140f186a30fb2 0x2c14487e1033e 0x67e3a987db1072 0x1af2431c43910fd)) (q (w 0xf0c1ea83bf00b6 0x1af402d838892e7 0xf0c1e583d50f82 0x149427087d894bb) (w 0x1f4c3ef8a5d095a 0x2a4a579c56b0aca 0x248c3098375070e 0x120c273850d0bde)))) (q (q (q (w 0x149429184a1090a 0x1f4c61c8a5d0df6 0x1f7c2588563098e 0x2bcc3c287d50f5e) (w 0xf2c5294a938fc2 0x54202844b07a2 0x13342ac855d0a4a 0x12b43ec84e114f6)) (q (w 0x212c4aa88d71526 0xc3c30386090c16 0x67c3f0890b186e 0x1e6c00587d50ea6) (w 0x1f6c41c892d039a 0x19fe256867e833f 0x21c529c90f1161 0x1f041a08a0513fa))) (q (q (w 0x12c43eb83cb0dba 0x19d444a81a2940b 0xe6c30d86190bb6 0x128427484e7088e) (w 0x235c29285230946 0x2256304860b12aa 0x20a444a8acb061d 0x131c3c287d3140a)) (q (w 0x1f7c25885650ac6 0x1f843ed87d50f5e 0x187244ac28903da 0x86415183390176) (w 0xb3415386230896 0xc3418785e10946 0x1a14341860d11ae 0x1f4c36e88290a4a)))))) (q (q (q (q (q (w 0x1f8439c87d50ad6 0x1786195828903da 0xa9c35380b71765 0x17843c289df0ce2) (w 0x29ec2668015032a 0x225425687d909c2 0x21bc005828903da 0x7b63f087db1072)) (q (w 0x3419e868915fd 0x7ec0f9897b042e 0x17bc33a86131036 0x111c23d839b0c32) (w 0x148c25184a109ce 0x21bc3ea87af0a4a 0x1f4c26387db125a 0x2b7c3e045e1894e))) (q (q (w 0x235c2f083cb0dba 0x30d4304860b12aa 0x15942b187850fa6 0x1f6c3eb87df0962) (w 0x1db4485867f0fc2 0x2c0cf87e103da 0x1f6c41c81cd0f36 0xafc5a985c6833f)) (q (w 0x151c59d41ed857a 0x212c0f686af0ab6 0x19c4153830f0c0e 0x12bc25981ab13be) (w 0x1e6c25387e1039a 0x111c47281a283db 0x143c27c84e909ce 0x235c29185250946)))) (q (q (q (w 0x68e304860b12aa 0x20a40d18acb1869 0x12bc26387d50f5e 0x1e1414484a70fc2) (w 0xefa0d1c4f30ad2 0x65426a821b007a 0x38c0828a968a1f 0x143c4ef80a10caa)) (q (w 0x68c1e183cb0f82 0x20fc12f81ed0ea6 0x13cc25784b310de 0x129c2b387d3039a) (w 0x1e6c0cf85690f0a 0x143e1fd89a88347 0x13cc25984a108f6 0x159c3e985690f0a))) (q (q (w 0xd040838b3c8bc3 0x1af44b9805b145e 0x17841e583d50f82 0x13cc25784b30fae) (w 0x159c3e985690f0a 0x98c08386548bc3 0x182c46b85e10966 0x129c0d1890b061e)) (q (w 0x15a42b387850fa6 0x7340cf84f30f36 0x68e0418654833f 0x30bc18682ed0b9d) (w 0x223448582b70572 0x1384292852107a2 0x15943ef84ad0fb2 0x7343cd87390faa))))) (q (q (q (q (w 0x67c349867b0c06 0x1e12253c7db0fc2 0x1e6c3f084a70952 0x14a4253c19f0c06) (w 0x7b412f81a28953 0x30d4153890b117a 0x67c301879b0952 0x73425384f30966)) (q (w 0x68e02b8142833f 0x138453d8bc50999 0x65457887c0839b 0x2c53d84cd065e) (w 0xe6c33941ed89c2 0x15bc0ef8926865f 0x92455585410b8e 0x13640ca81a710ce))) (q (q (w 0x112c197851f09be 0x235c25084a3088e 0x182430588ef12aa 0x1f6c3ea87af0c06) (w 0x124453344a7986e 0xc2c17786fb0953 0x1f4c3ef8a5d094e 0x1db4485856b0aca)) (q (w 0x30dc3f08239188e 0x1e6c11a87530fb6 0x111c19744a7833e 0x15742ed88568a53) (w 0x212c4aa88d7039a 0x181c304860b1072 0x7322edc4e10c06 0x1a4c2c588390bae)))) (q (q (q (w 0x176c1858c1505d6 0x138411e82350472 0x178642b84a28bb7 0x19a441c88d70cf6) (w 0x2b9c2c585d7039a 0x8d411c85db056e 0x14a425041cd847a 0x235c0f6855d0a3e)) (q (w 0x182c41c884b12aa 0x1ebc30186070c12 0x1782294c4e10faa 0x1a6c573895511ae) (w 0xc2c60a82eb0d32 0x29740e682b10a52 0x13842b2856b0fa6 0x1f543d784a70fb2))) (q (q (w 0x8e4114800b0e72 0x1f843ed823f0d7a 0x67c11a8753186e 0x15943ef44a78f36) (w 0x16622f0c4ad0bb7 0x8a4294859994ba 0x1f8411f86bd0472 0x67c11a8753186e)) (q (w 0x129c2f087d90f36 0xf2c19c461d8fb6 0x13340f684a3002a 0x235c311885714f6) (w 0x1a6c573883912aa 0x305417586930d32 0x1f543d7861d0616 0x1af4114800b0e72))))))) (q (q (q (q (q (q (w 0x8d43a98c37047e 0x1f84270879b033e 0x129c2f087d90aca 0x16640e640158fb6) (w 0x1f642b280150562 0x1f543d784a70bc2 0x1f843ed800b0e72 0x67c11a8753186e)) (q (w 0x14a461f400b8f36 0x6941e587d91216 0x16c2e387c1034e 0x88c17482fd05f2) (w 0x1e140f185d50442 0x8a43f08c370016 0x1af411a87530472 0x1f6c3cd819f047e))) (q (q (w 0x135c00ac5690017 0x2b34287419f8016 0x1f4c13183fb020e 0x12cc00a87850ace) (w 0x2e00584f3033e 0x1f7200ac3751691 0x3b42c2400b8016 0x67e1c1850881db)) (q (w 0xa520e6c3850a11 0xf411241ed832a 0x20fc3258016894f 0x14a6054858489af) (w 0x4ca2ccc3d117dd 0x162a2f0c83f05a6 0x15a43ed45d78bae 0x209c1ef83bc8c3b)))) (q (q (q (w 0x188e1e5887687bf 0x1532339c44b0939 0x11c2c746758d16 0x76410b458f809a) (w 0x12b42a784c88cff 0x1a2e605871a8993 0x2d82357c6370431 0x82428446bd895a)) (q (w 0x6ac59b46dd83fe 0x1d4e2568aac8e73 0x288a264c5130991 0x69459c476d84c2) (w 0x1f5e05082a28fab 0x94240dc2b10de1 0x8cc4c645f18be2 0x142dd80f29053))) (q (q (w 0x4dc31b821c81e7 0xc4418a842a8b77 0x215e11280308c6f 0x8a401e81950426) (w 0x17c60be85f0911b 0x29da11dc23b061d 0xbd244ac0ad1482 0x116c4fd42f58b9a)) (q (w 0x22f619989848b9b 0x2396024804f01e5 0xcb421e83c91425 0x170c46f81ec9217) (w 0x1aec1e586c692e7 0x3a44ff4a0596ee 0x235602688d493ff 0x269a511c5f50521))))) (q (q (q (q (w 0x2692517c2af014e 0x90411149a5814e 0x27d64fa87109483 0x21ae457886b0da5) (w 0x270645789c10dad 0x1b3a52ec73b01e5 0x2a4e2108c0b014e 0x29454bc053026d)) (q (w 0x90c0d282249597 0x67e289819e959b 0x2b7e2b18567101d 0x1422569cad30a09) (w 0x29cc5694af18a26 0x2b4e0268bc294e7 0x17c2579cb6f0c95 0x12044ff4aff84d6))) (q (q (w 0x252e4a587fe93ff 0x2cde3e585610f9d 0x64a59cc1e705bd 0x159c3e54b418ffe) (w 0x120448f4b6f8f86 0x1b2c15886b296ef 0x2ad62808ab49727 0x29c25dfc5611025)) (q (w 0x11435b4a71846a 0x15843fb4bc38f32 0x5c4f28a46978b 0x2fbe11a8b4e93cb) (w 0x30561e58539002d 0x30a600b88d90161 0x9b40f881b705e9 0x1fac2b188129857)))) (q (q (q (w 0x1214241861a985f 0x1ec42b387b8986b 0x186c1788594986f 0x164c61a4c3b8616) (w 0x1440258584987f 0x66c5d384fe988b 0x31261e1887e974f 0x12f625e84b90aad)) (q (w 0xc3c0ca82a70545 0x2b43b742a38436 0x23d420d45578fa6 0x173623085cc91eb) (w 0x312e0ac88f5061d 0x17262e485cd093d 0x2b7c3f485610fd9 0x4a601981288b9b))) (q (q (w 0x4923f4c0f10ec9 0x15943e74c4d806a 0x4a61818128989f 0x314604e8301024d) (w 0x2ca629c27505e9 0x17dc14a40b38b5e 0x17de2b087288b5f 0x31560b1816b0d59)) (q (w 0x219a1e4c3c90ce5 0x23fc559467392ca 0x10fc2ae4965925a 0x159c3f54c578562) (w 0xccc2684c59901a 0xc3446c801698b7 0x206e40d870a98bb 0x317e3b582b10fa1)))))) (q (q (q (q (q (w 0x318652a82b117b5 0x318e181830116f1 0x1f8c39d87b11145 0x1fe43dd88a298cb) (w 0x71c0d748a38e86 0x31a60e380e098cf 0xcc621383310851 0x1bd2635c14f0de9)) (q (w 0x15943bf4c6d8902 0x31c60ff819298df 0x31ce5bc856917fd 0x30243c98569101d) (w 0x1f7c2b087da98eb 0x1e0c2b487ca98ef 0x1e44524879498f3 0x238457b4c7b8f1a))) (q (q (w 0x15a44084c7d8902 0x15a43894c7f8f2a 0x159c3f74c818e4a 0x15a43bb4c839022) (w 0x14c3894c858eca 0x15943944c878f06 0x322e1e58c7c9913 0x2322646c14f1431)) (q (w 0x1e4a464c1d70a1a 0x1b5a647c5630ad6 0x1fb2648c15902a6 0x324e64787870aca) (w 0x32560ac81690d9d 0x325e36f856b0da9 0x326636f85630dd1 0x172605284410b91)))) (q (q (q (w 0x1f62180c30116ad 0x1fec0c94c9b814a 0x327e1e58a16993b 0xccc4034acb9596) (w 0x14c56588471943 0x1b6c22787d09597 0x322e0298c8a9947 0x64a2fbc5f70e49)) (q (w 0x1b040c94ca58fca 0x329e27087a28d83 0x214a5bdcb7b0da9 0x127c2508ca30796) (w 0x1b9c0ae87069953 0x20342b487909957 0x211e1998846995b 0x2b2e22081531595))) (q (q (w 0x2012423c053108d 0x10da657c78d0ad2 0x1b4421a4cb189aa 0x28741a286770a7a) (w 0xc8c22b4cb3898e 0x32de1e188e6996b 0x32e63e783cd0d91 0x146a65dc05315dd)) (q (w 0x131c1a286770da2 0x192c1e68b828a37 0x1b461a284348cef 0x1be230ec61d0f09) (w 0xcec1e587c313fe 0x1c0c4ff87e69707 0x1e0c2b587c2997b 0x1fbc645870a997f))))) (q (q (q (q (w 0x1e42645c7d1102a 0xd9422b49f993f2 0x157a660c433086e 0x2e043c3455f868a) (w 0x26745f085529703 0x128c265864a933b 0x3a43c344cb8796 0x263e270898e97c3)) (q (w 0x862333c2370ccd 0x1c040c948ab9156 0x1b9c22087dc9987 0x1ab41ea8706998b) (w 0x2ee65dc87da998f 0x1f42664c103091d 0x1b22665c6cb008a 0x8444dc4c07980e))) (q (q (w 0xd9e26083669373 0x318a549c2891525 0x21442c4c6385fe 0x305e1318c1690b3) (w 0x19ba13dc27f04f5 0x12ec197466f8972 0x132626284c8865f 0x308a52ec7b114b9)) (q (w 0x12f44be4c2382aa 0x3336256853e92fb 0x31f24ffc14f13fd 0xf341d94c7d829e) (w 0x334619589ec999f 0x26225fbcbf70e45 0x158c35f4cd38656 0x159435a4cd58d92)))) (q (q (q (w 0x1f3a66cc6c919af 0x159436a4cdb9162 0x1b5266fc6e919bb 0x1afa670c6e50ad2) (w 0x1e12671c6b50ad6 0x52c50c4ce58cba 0x18de31b87ae8297 0x339e3ed84450dc9)) (q (w 0x1e523c2c43f0f09 0x313c3c14bdf97be 0x171c21f8bda989f 0x3226644871299d3) (w 0x2de65bc85651681 0x1e42675c03d1311 0x33be4098ced8aca 0x33c640a843f0fb9))) (q (q (w 0x205c679c5650f29 0x10fc2ed878499eb 0x1e143ca45db99ea 0x31fc2b48ce699ef) (w 0x12043f74ce599ca 0x33ee58187ee99f3 0x2fd267ec84b12f9 0xcac53d4bf584ba)) (q (w 0x150c20b8cc099ff 0xfe40fc8261018a 0x340e06289209a03 0x1c52682c2bb0d4d) (w 0x1d2648cc91192a 0x87203ac079023e 0x123a08fc21717de 0x329c2ae4bef8202)))))))) (q (q (q (q (q (q (q (w 0x193c306884b0162 0x3242683c4a30cae 0x1b525f7c14917de 0x277a684c77f02d2) (w 0x123a685c25f13aa 0x3144eb4d0d82de 0x24144fe4d0f84ba 0x245a482c0b712a6)) (q (w 0x52448b4d1182e2 0x345602b8a289a27 0x27f268bc08d0549 0x2756060825d13aa) (w 0x2fba68cc05702ed 0x15cc59d4bef9a26 0x159c3ce4d1390b2 0x1e644d9879c9a37))) (q (q (w 0x19543cd8acb0b92 0x9740628083010e 0xc436b80c10e2a 0x40402c81469597) (w 0xe1c4cc89bc9a3b 0x1e74083865505c2 0x1e6468e87150b92 0x974687879b0996)) (q (w 0x2b2c68584b10f52 0x138401886670d6e 0x132e36b844f0f46 0x2b2e08082ff1861) (w 0x5240ae8c910dea 0x257a265c6d70996 0x24142654d1d85fe 0x199c15d86aa8997)))) (q (q (q (w 0x341a355c4e10d4e 0x1aac371889f0576 0x341e28685828d57 0xec1a58b830e31) (w 0x21c0ba89a900e6 0xf0c23d80a10182 0xb1c0e880788697 0x51c14d8175184e)) (q (w 0x6541e183cb0696 0x21bc46b82170946 0x25ec301860b007a 0xbfc355830d123e) (w 0xb840f081d705d2 0x343c32a82e717fa 0xc4265823504ba 0x1b344ff86de82eb))) (q (q (w 0x32f439141d18d9e 0x7460e882bb0d4e 0xaec3538c9b0e45 0x40468581d11932) (w 0x343c041810701f6 0x5d6265803102ea 0x5d60ba8d0f1765 0x5a46488acb0d99)) (q (w 0x132c0ba814902c6 0x75c174897a82eb 0xd2e17382e103a3 0x5d2265c333146d) (w 0x158c3e14175920a 0x2f143ff46ab8f9e 0xcec31c847293ff 0xc325c1c02108f6))))) (q (q (q (q (w 0x241437348499092 0x257c17482ff1706 0x30ba5c1c1750f4e 0x2e0c04181071a16) (w 0xaec64b417582ea 0x11ec53e4b838d4e 0x29f623c847507c2 0x247a51dca3b0a49)) (q (w 0x2f1623d84911286 0x2a613ccbb0f91 0x1adc333843f066a 0x1ea264dc0c100b2) (w 0x21dc1538565147e 0x1e640b883cb0dae 0x15ac3ce8c9b00c6 0xc424780c1028e))) (q (q (w 0x248264dc4e10efe 0x113c00586d7017e 0x1ea265ec439087e 0x15943d28d1f9182) (w 0xfec3d44d218ad2 0x2bbc1ba856508f2 0x32f46908b4f0f32 0xc464d856b0f3a)) (q (w 0xc040934c9b8efe 0x6400d8a9b0252 0xc0c09143018f42 0xaf415f81930066) (w 0x1bd404c830101b2 0x55c38a80b7029e 0x326c0a4848f1922 0xc060ba87a10f46)))) (q (q (q (w 0x10e421f81f90015 0x338c0b88bd49937 0x324c64d86671706 0x28fc66c4b8389c2) (w 0x1640b886da997b 0x3040a08147197a 0x28ec15382bb0796 0x138411a86a70cce)) (q (w 0x337c1fb8a98997b 0x10fc2278c9b0016 0x2e0e5c18cbd0872 0x6142ce858f0435) (w 0x127c48f82f30cae 0x1e043c48b810de6 0x5cc06c4cbd8e62 0x7646324d218132))) (q (q (w 0xbbc54688490906 0x348465e856b0dfa 0x2dc150819518ce 0x324c6718c9704c2) (w 0x33820ecc0311126 0x230636d8cdf1182 0x31d4632c38715a9 0x23164628c678962)) (q (w 0x293c1b980d500f1 0x23c00d81af0392 0xfec59e82a1069a 0x1f3c4f48b0304c2) (w 0x1aec2b485650f96 0x231403287830f8e 0xf4c0ec88c1016e 0xadc1e183cb07a2)))))) (q (q (q (q (q (w 0x28ec15382bb0572 0x138411a86a70cce 0x324a0d7c0311706 0x10fc0058d0303f2) (w 0x2f120d7c1af0872 0x20241fd84731936 0x1e342b585650fce 0xc0411a8175035e)) (q (w 0x123c44941af8062 0x7242548c888393 0x123c37681c9891e 0x6bc0a4816302b2) (w 0x2a0d7c1750602 0xa8621c843f0866 0xf2c19589ed0f31 0x151c38788850786))) (q (q (w 0x1ea42a28543094a 0x15a42b2879d0f4a 0x20c04582a10ad6 0x1e8c270877f0112) (w 0xd3663587148603 0x1e72460c10301fa 0xc0446088c58ad6 0x32c0ec43018efe)) (q (w 0xa9c15d82b9056e 0x28ec35383d107a6 0x22c27082a10cce 0xc411a889d0106) (w 0x151c66888848197 0x15142a184a5095e 0x33f430341d998ce 0xbbc546830d0906)))) (q (q (q (w 0x1e0c3d686f90aca 0x1384044808b03b2 0xf2c1e883d301fa 0x8d42708a3b0786) (w 0x1c8c1ba8c2683b3 0x22c08189bd1162 0x8d40ec8caf178a 0x22c15041d98062)) (q (w 0xc0406581d90106 0x224a065c175035e 0x58c0ac89d915f2 0x6bc18080cb0292) (w 0x27e458740cb82ea 0x7661fd8b08835f 0x1fac409830184c2 0x23063c8856b0aca))) (q (q (w 0x151c177882b11e5 0x204c07e85430e0e 0xa842b585650fd6 0x20ae04480830116) (w 0x5d43c887a71182 0x2f2439341758196 0x5240b181590e0e 0x32c3d3817513b3)) (q (w 0xaec3118cbe8197 0x27e61f5854282eb 0xb9a527c0c513f9 0x2c260f18af984ba) (w 0x13144fe81a50325 0x2cf65018a31010e 0x2e0e3d285610f51 0x2f1637285610dd1))))) (q (q (q (q (w 0x21c4d4847b0042 0xa9c5104c27816e 0x10fc12e8c270536 0x27fc0c981a51706) (w 0xbf459e85cd18ee 0x257c5fe84af05d2 0x1dfa613c25d1612 0x287c0ba4c67918a)) (q (w 0xb405b8087192e 0x27720bacc9304c2 0x1a4c65f88390026 0xa9c267855d0666) (w 0x5d4152829f032a 0x324c016826118ce 0x1ea20bac43f09c2 0x27763bf85650602))) (q (q (w 0x31ae257876d18e9 0x192c4968511189d 0xdd41c3847b093e 0x234130847908e6) (w 0x33641ea8a68997b 0x141423d805b0a1a 0x12c41c389bd025a 0x290c4ed8a3694d3)) (q (w 0x1e0a4edc3cb0666 0x276c6274cd18aca 0x7644edc4b114d2 0x10fc0ba8c6b197a) (w 0x5d62708c270016 0x6940c98b3d13fd 0x27f45fe84af05fa 0x31412e8b0912be)))) (q (q (q (w 0xfe450f8b0e83b3 0x314649802d04c2 0x11e41c38b0e94d3 0x76453483f718d6) (w 0x2cf44044a69818a 0x12bc40282fd0ac2 0x974584895f17fa 0x15941808808984f)) (q (w 0x5d4613878d113a 0x1e720bac0cb14d2 0x2dac14d430198da 0xbf42618193034a) (w 0x78c2ea850705f2 0x175214dc4b10b9a 0x1dc25781e30ae6 0x224083829b1406))) (q (q (w 0x216a14dc08b0106 0x151c0ca82a7094a 0x150c152829f0a8a 0x324c4ed800a90b7) (w 0x15d428249db98ea 0x276c58783871162 0x216c2588c9318ea 0x296a4edc2a109c2)) (q (w 0x250c2a1829f0a8e 0x22742b280fd1012 0xa844ed87a30f1a 0x224041808b0536) (w 0x1bb20bac0cb02ea 0xd344a1c16302b2 0x1e640ac8718869b 0x296e248847293b7))))))) (q (q (q (q (q (q (w 0x29a63d181590e45 0x216a613c0fb0699 0x216e649889d09c2 0x224041808b0206) (w 0x2fbe0a48bef091e 0x7240ac89dd18cd 0x7261a681491a3a 0x216a4eec15918cd)) (q (w 0x224041808b01fa 0x2fbc1a681c9184e 0x2cf45df41c982ea 0xbe417e84af101a) (w 0x32c460895f1612 0xccc41d485b8392 0xa6c41587909077 0x7243d380cb10b6))) (q (q (w 0x32e0e487a713b2 0x1c2c11a8bb316ed 0x34741748763120a 0x15ac3ca895f1612) (w 0x4b20e4c7ef1906 0x2abc4d0482b870e 0xccc00b85110b26 0x235c41587d10096)) (q (w 0x674301860b125a 0x2124279830d007a 0x1d8c0f382350696 0x1f8440587bf0e8e) (w 0x1d8e17381d708b2 0x158440b82f91679 0x1d8c58484af1022 0x97417482e70402)))) (q (q (q (w 0x20543d581c912be 0x24bc28847638196 0xdd41c387d1002e 0xfec239847908f6) (w 0x7243b18c7f19ea 0x1eac40588150fc2 0x76468741c98196 0x33d42b58cfa83b3)) (q (w 0x72406281d90f2a 0x24120e4c0cb1006 0x1f842e486eb0536 0x1fbc0e481010e56) (w 0xa6c68741d98196 0x72408381c903b2 0x1f4441d830a83b3 0xa9450f82a7032a))) (q (q (w 0x202c3d587e1053e 0x21b424688b08537 0xa6c0fc8d01161e 0x151438584a505de) (w 0x224041808b01fa 0x33d42b585690fde 0x7240ec879518fe 0x72606587ab1006)) (q (w 0x5643858bc90e55 0x1eac0e4814902c6 0x5b45ea40cb8196 0x76612e86548393) (w 0xe2a11dc2b90475 0xda406f429b924a 0x2d943cc436986ca 0x20242b088048717))))) (q (q (q (q (w 0x22404585448ec7 0x216e4ee88929077 0x315437a81610d6d 0x1c840ac87a09183) (w 0x26860628b02920b 0x2d524ecc1510db5 0x277611282270396 0x27e2428c10510a1)) (q (w 0x98445949f98a9e 0x2c411a88ec955f 0x1a2e549868a91db 0x30c2549c19b10cd) (w 0x2f468a4b3d820a 0x2d9622286da96ab 0x2a4e3bc8a93100d 0xda422c0c31089))) (q (q (w 0x2c8c40c4b7787f6 0x12fc26185049647 0x309e4e0876697df 0x313e38e85670e49) (w 0x1e9262ac0c70691 0x5643ce4c6b82b2 0x1afc0b5879c98db 0x31b6636871c997b)) (q (w 0x1e7267dcc6b0e49 0x5a43724b1d963a 0x2f44b34cfd8f4a 0x2bf2680c1491a12) (w 0x28c4214afd856a 0x19dc2504d0f983a 0x34761e680450cef 0x1faa54fc2af153d)))) (q (q (q (w 0x2402691c7c30796 0x349625f818b0982 0x4ca693c2c91275 0x2e406d4d2991f2) (w 0x15d431e4d2b8132 0xeac55484969a5b 0x2b9231ec63d095a 0x5c3f54ae5863a)) (q (w 0xac4185860b11ae 0x1e7437e876f05de 0x31542b587c30fde 0x349c31e8ae508f6) (w 0x9c4050834898ab 0x1c7460287eb0796 0x2b9462a856b0f86 0x3156693847b0c7a))) (q (q (w 0x1c9a5c5cb8b0f31 0x162a697c7190796 0xb3c076830b056e 0xcdc21a80a104e2) (w 0x198c2528a7b0656 0x8f411c851f0a1a 0x3054306883912aa 0x138432b864b0ca2)) (q (w 0x1c743f583cb002e 0x1f0c3f7879d0fce 0x15ac3d887e30e76 0x2114696849508f6) (w 0x1bf2076cd2718aa 0x15ac19bc79d02c6 0x2114482466381da 0x8d41844c559536)))))) (q (q (q (q (q (w 0x324400d8d2a9a4f 0x31540a4884502ae 0x1c8a076c0ed0cc6 0x58c383466394f6) (w 0x1e9a698c7a718ab 0x2c5c0ba485590aa 0xa9c158876f017e 0x195c018860d0616)) (q (w 0xbbc546849f046a 0x1e7437e87eb02c6 0x2b9422b856b0fde 0x3b420a843908f6) (w 0x1f9c5d1893a82eb 0x2c7436f82bb10ee 0x1fac54d886d0796 0x1f943e187ef0f3a))) (q (q (w 0xb240ba84950ad6 0x21ac18740ed81da 0x1b0c0cd86b282eb 0x1256131865488af) (w 0x1c4a546c0fb14c1 0x34063bf81591a02 0x3052699c0fb02cd 0x129456a4d35846a)) (q (w 0x34e617485d49a6f 0xe844914d3b8616 0xac451c43ab8756 0x104420a8a6c9473) (w 0x18b60aa862c8823 0x29b6403819b0ef1 0x111c225860d1875 0x2f7c32b8239047a)))) (q (q (q (w 0x1e442708017182a 0x1e0c398847b071e 0x58c3ca87810f12 0x3b431e878d0de6) (w 0x2f7c208849697bf 0xac449d8ae50c7a 0x3b43ca87650efe 0xc2c6298c7a97bf)) (q (w 0x8e411e860d1096 0x5c60a86570c9e 0x1e34680879109c2 0x1e0c398847b1a5a) (w 0x1dfc158893b0f12 0x42407687950eca 0x23e454b4bdf97be 0x30562b387a491f3))) (q (q (w 0xf5a61dc5b50c0d 0x162a629cbdf0af2 0xc2c11c823d05e2 0x1243068529061e) (w 0x5c1388c7d0cae 0x1c9440680e90796 0x159c3a087f50e0a 0xd3460a8c830562)) (q (w 0x223409a4c15986e 0x59c12880e310ce 0xba4178858b0bda 0xc3c1858239047a) (w 0x195c30683ad0bfa 0x1c743f582b1002e 0x1cec37e87ef0f3a 0x30541a685270fc6))))) (q (q (q (q (w 0x3b423d8c5316de 0x1d7c3b745ed97be 0x25ba2f6c5ed0ebf 0x127c028804b088e) (w 0x28e446b821b09ca 0x180c303860b10de 0x12e158819b061e 0x139638281630f49)) (q (w 0x300c0588a390c0d 0x1f343e484e10ed6 0x228a60ac7d118be 0x127c1e482f1088e) (w 0xf26303864f0616 0xd2421c853b0ab5 0x237c54982930142 0x8bc11583c91096))) (q (q (w 0x201c158819b0096 0x1fe43a187bb0e0e 0x30541c7847b102a 0xe3e1588c288097) (w 0x1caa1e4c0bd1451 0xf466583c91916 0x270432b859d0436 0xe3c6088c29002e)) (q (w 0x3b423d804b046a 0x34d2025cc1515ca 0x1df43ba877909c2 0x12e23d8c150096) (w 0x12c0a48b1f0699 0x104424b83ab0062 0x2f7c2f6863d15ca 0x10e406183488097)))) (q (q (q (w 0x167446b811f093a 0xf2c266866b0cd2 0x1d9c3d3819b09c2 0x12c3cc87a30f56) (w 0x141401881d7094a 0x125c1d083ab0a12 0x2f7c23d85750822 0x12e57285ed0c7a)) (q (w 0x1c42076c1590e55 0xbfc699434982b2 0x2bca025c04b17be 0x159c36f438f894a) (w 0x34640a343a18dca 0x252438c43ab8282 0xfe403b43c98f32 0x1046025893b0ae2))) (q (q (w 0x10440258d2d0195 0x10464208c1a8097 0x1c4224bc0c50549 0x10aa29dcc0b0d16) (w 0xccc21545ed91f6 0x1c8c5a387748c7b 0x113430d468b8fb2 0xcac1da44498892)) (q (w 0x23ee23e832e889b 0xc2514c8d90945 0x306c18582a70e72 0x2b9642081349527) (w 0x2d22579c0530769 0x39c09a4bdf9272 0x1abe35781369817 0x2a5a60ac2f307c5))))))))) (q (q (q (q (q (q (q (q (w 0x6dc10b4c37993e 0x102e205896e98a7 0x30ee0588c3b019d 0xa400881b71629) (w 0x4dc09a821b0432 0x6de13683ad0b3a 0x164a58ac3f71439 0x86c10c80110052)) (q (w 0x20fc4378a97026a 0x24bc250401180a6 0x18e631c8b0e98f7 0xf8a337c1c10cdd) (w 0x6dc18643e398a6 0xa8a0dbc60d061e 0x315a151c60d0b3a 0x259c3844c5389be))) (q (q (w 0x5240ac872902c6 0x5a439486e9016a 0x1ea4b3c7a902b2 0xe2645c0db1046) (w 0xe742c14c9f82de 0x63428a8b6c873b 0x332e05a86e896db 0x327e0958c9f024d)) (q (w 0xc32680c3cb1451 0x180c10d830f1856 0x22ac2e2883f0bce 0x30ae11a8053026a) (w 0x1fb2181c30316d9 0x235c24f84810206 0x1ba415d80b10c16 0x5140b781710e12)))) (q (q (q (w 0x2db602c8967028e 0x102413b83d114f1 0x156c251849f09ce 0x182c42588d70aba) (w 0xaec0588c3b0c0e 0x1ff45b680a11996 0x9de3b089670f7a 0x1dec374817117a5)) (q (w 0x2c415382b10576 0xf2c25186570c1a 0x205c4b382770f9e 0x113421842778ec2) (w 0x5c40a28b5b007a 0xf2c412892d017a 0x1f3a218c23512ce 0x2f40b884310ea2))) (q (q (w 0x10fc22787df0dd2 0x1d8440b82770872 0xfa44df832884ef 0x10c63ff890f08e2) (w 0x38c23384750fd9 0x203c28481d71156 0x14341ba896709ee 0x119c16a856c889b)) (q (w 0x4410c813509f6 0x1a1433d859d075a 0x1d143de844d0a46 0x24c2226c3b312ce) (w 0xba468344f78796 0x18344aa830d14e2 0x8d425186570ca2 0x309412844fb8796))))) (q (q (q (q (w 0x5bc38442518a9a 0x127c4f184810d92 0x1dec354860b11ae 0x8d4649834b04ba) (w 0x1ea43f689671026 0x30c0a3803d0282 0xd2c64946a98fbe 0x204c2198235011a)) (q (w 0x51c01e86a90872 0x1ea44b387df0186 0x1d4611a88128d53 0x10fc498cad90fbd) (w 0x237c20d4b5b8872 0xd944f64b6d8b86 0x8dc41a4bd386d6 0x30960d28bf0906b))) (q (q (w 0x1ffc5a08be7171d 0x126624c879c971f 0x2f9e12e808305cd 0x25721c6c38d0781) (w 0x32a665c107010e 0x6ac0654d07962e 0x34b627087a69a33 0x19da699c1a913f9)) (q (w 0x24944ae4677879a 0x34f615e829e9a6b 0xc269fc5ed0271 0x2ccc2394d418436) (w 0x29c3b34b3381fa 0x21ac6134d438dae 0x351623d84a0984f 0x2a2a687c1511a1d)))) (q (q (q (w 0x317c3cc4d47846a 0x111405284269a93 0x29060ef8a409a97 0x248a6a6c32b09b5) (w 0x217c09a4d4f8a1a 0xc3c28e84a290bf 0x212c301864b0aba 0xbd26a8c5c3107e)) (q (w 0x17526a9c1f5036a 0x14c1374d5583c2 0xa4a6abc2350162 0x6c41104d59911a) (w 0x35761ea84a09ab7 0x34ea6afc2690b19 0xf2c2514d3b83c6 0x144c1c289229ac3))) (q (q (w 0x13ae0df84ea9ac7 0x2faa6accd59026d 0x359609a81370152 0x4d22d0c5a11869) (w 0x4dc3884d67807a 0x35ae53d87a29ad3 0x35b63d485630f39 0x35be3be89910ee9)) (q (w 0x255a6b8c0850eb5 0x1ddc3bd8d7383c6 0x18a26bac5670ac6 0x259418c86471562) (w 0x192c2b58569125a 0x25c24b2c3330946 0x6f400381f504e6 0x4dc068830f019e)))))) (q (q (q (q (q (w 0xefc1b28aec837b 0x5343004273877a 0xaf415f8c9c95db 0x35e668c89fc9aef) (w 0x35e20dec1bd0615 0xba452f4d7b8182 0x277401e8859026e 0x54415380a10ff6)) (q (w 0x1e9c3738d7b0e4e 0x2fcc6bb8d790532 0x210c18549dd9af2 0x27740ee8b949087) (w 0x35e214bcd79052e 0x12bc50149dd97ce 0x78c33881ab010e 0x35e414b8bbf14bf))) (q (q (w 0xa5e4ee81e3101a 0x27763ca82b10efd 0x2e563f580f10f21 0x1ea440b82b10161) (w 0x8d410b4bbf8ef6 0x20244fb875c97e7 0x183c21f84ab16b6 0x1ef422385ef0c26)) (q (w 0x1f3c1e883570ffa 0x31d2307c8170796 0xf9a3aecc930712 0x2d6e214842b07fa) (w 0x2292245c3850915 0x18342ce830d059a 0x2b445c87de9aef 0x25ea6bcc7ff0142)))) (q (q (q (w 0xc326bdc8ab059e 0x35ec16682d515ca 0x1042572c23500a6 0x8d46bd8135059a) (w 0x41c27a895c9af7 0x284650884269afb 0x35fe2c18515193d 0x26f25f6c49117d9)) (q (w 0x360e6498d818922 0x324c07e83f714b5 0x1d840d58d169b0b 0x1ca40568ae50ef6) (w 0x23fc4048b31084e 0x2bbc3258333007a 0x1ea42ed84a31212 0xf843ef87931926))) (q (q (w 0x204c1e58813010e 0xe1c3e7837512ce 0x296c6c28c751b06 0x5cc5cd4d839926) (w 0x324c07e8d829737 0x2dec15d88789b07 0x323c4714d8599be 0xca447189e89b0f)) (q (w 0x361c1f88a5a9b13 0x36246c185651926 0x1e2c6498c75191e 0x337a6c4cd830aca) (w 0x15946c34d8b81b6 0x343c3b24d879b06 0x21c6878d8a9b1b 0x1d43b2812106d6))))) (q (q (q (q (w 0x90c01e8acd00e2 0xc466c8691003a 0x1e446158a2d0796 0x1cc43c4810902b2) (w 0xba46c4831f063a 0xdd452d8c63119a 0x361c23a83870f06 0x15946498c750922)) (q (w 0x2b346c6401d9b06 0x1a440b9803d19be 0x28b41e5803119b2 0x1e2408487911856) (w 0xba400e81490e62 0x1e0c1ba8c63119a 0x12446c38475070e 0x360c2b28c9318ea))) (q (q (w 0x30b446c887e803b 0x1c667a8cdf16f6 0xfdc47285db15dd 0x42400e879102b2) (w 0x23343988781191e 0xe1c3c1837514b6 0x31d42488d8708ea 0x766c185651926)) (q (w 0xf2c6848a291859 0x337c3c88cf516f6 0x1e0c00e8c8910fa 0x23346c38475070e) (w 0x324c2488c7505d2 0x327a00ecd830aca 0xf2c6c2407581f2 0xe1c01c878302e6)))) (q (q (q (w 0x31d423a812b024e 0x1d4644815919ea 0x361467a40759926 0xa1c47180748243) (w 0x1e442a3877f0aa6 0x1594647801d0b06 0xc7c181831d1b06 0x324c2488c751b12)) (q (w 0x1d61c38826803b 0xe2095c56f0039 0x204599812702e6 0x238c18e849114b6) (w 0x362418f8303191e 0x159463a8c930922 0xe600e85771b06 0x1c44ba8395090d))) (q (q (w 0x1e246478b7b0042 0x181c42585650f02 0x54467a82bb0616 0x8e4187407199be) (w 0x152c32b82f50c1a 0x290c09084a309d2 0xaec39887890796 0x15945bd8cdf19ea)) (q (w 0xe1c47184748243 0x56403881210f06 0x323c08480390efe 0x36241a78c930922) (w 0x31d400e87910a1a 0x35fa01ccd830aca 0x362418e84910102 0x322407c8a5b0256))))))) (q (q (q (q (q (q (w 0x15dc6498c750072 0x5bc66a401d803a 0x86401e80450286 0x8d453886850b3a) (w 0x2adc2808031166a 0x3dc17f82e303ae 0x14045f640398a1a 0x30ba038cb831ada)) (q (w 0x2ad459a85cd0072 0xbfc1718071075e 0x2dfa01cc01d01ee 0x32f43968c3102da) (w 0x26dc28686bf0fd6 0x173455b82e300e2 0x1aa2040c0f705fe 0x1cb40b686e91776))) (q (q (w 0x259c36488131862 0x2a8c4db80810ac6 0x173455b80310d56 0xbfc17180710a1a) (w 0xe601c801d01ee 0xe4248808d173d 0x7417f80f705c2 0xe7420985828073)) (q (w 0x1c617f8491173e 0x160c191841d193d 0x26940054081873a 0x330400f8c2702ea) (w 0x92442c808d04ba 0x5b46b68c99136e 0x124c618814902de 0x173455b81e10102)))) (q (q (q (w 0xb8c170803900e2 0xe600e82ff01ee 0x1c65a085631949 0x1284040c45d0765) (w 0x4ae0eb88dc8243 0x8d400b81b70cad 0x16042ea428780a6 0xabc05189488607)) (q (w 0x148c1ba8d4e86d7 0x6dc31a844c8927 0x1ff43de874500a6 0x70c445444d92ce) (w 0x141a274c1e30446 0x64c57a84b10aee 0x78c3ff8bdd05fa 0x1752280cc930b9a))) (q (q (w 0x31f4384856f85fe 0x90c40986c907aa 0x17340f187ed1682 0x324c2808b531926) (w 0x140417c8bdc8a03 0x262a280cc930b9a 0x1cb612486a98562 0x2e3c16f88170ef6)) (q (w 0x13a40ac818d05f2 0x6540f182230452 0x1734280803d1116 0x2dc40c948cd9926) (w 0x140401e84e9119a 0x324c2e681e30ffe 0x23360f18b708a03 0x204c114848118b9))))) (q (q (q (q (w 0xba417f8af50e12 0x2ba40b585d50962 0x15c02e86c90d56 0x17340f187ed09d2) (w 0x233403848dd9926 0x1752466c5cd1926 0x1ca446e88cd05f2 0x173464981e30a02)) (q (w 0x8ec4c78c148a03 0x18344aa830d1052 0x12046ae86570ca2 0x209443780390e12) (w 0x1d14364816b07aa 0x9da01cc7290ffa 0x23ec250423b8a02 0x139c4aa88d70a46))) (q (q (w 0x2c454586090c16 0x5ac1ea8183056e 0x205c11d86c90072 0x1d443f687bd09e6) (w 0x75c39485010062 0x1b2201cc8130b9a 0xc3211dc3d50476 0x1d4432b860d1a72)) (q (w 0xe464985010062 0x204c11d872884ef 0xbfc07b82e28477 0x9dc11d84a0919b) (w 0x2334384848102c6 0x1fb464987290072 0xba42ea8c928073 0x128432b860d061a)))) (q (q (q (w 0x140401884810ea2 0x8ee01c81590fda 0x1341cc840712dd 0x2bdc08c8117008e) (w 0x18141ab883f0b7a 0x564186891f0c06 0x8ec69c80e90902 0x1ff43de87451926)) (q (w 0x140401887510fda 0x15bc64941178072 0x204a08bc1170e12 0x2b4c45541198c1e) (w 0x1ef43a2846108fa 0xc43a887ed0ffa 0x75c01c81590a02 0x204c1e983d1022e))) (q (q (w 0x2efc52b82168477 0x9de306859d061e 0x19ac08c823b093d 0x5642e684f30cae) (w 0xc43a882770072 0x75c01c81590a02 0x27da08cc813022e 0x149421c843f1262)) (q (w 0x9dc32b86850946 0x1d4422688170d56 0xe40ac85010062 0x464409811703ae) (w 0x2bd425840399ada 0xbf42c08b410a0e 0x45e0f18bdd05f2 0x45c01887511ad9)))))) (q (q (q (q (q (w 0xe42e68c930452 0x235c307849e822f 0x466301860b1072 0x182c08c88d70941) (w 0x1dec4a986e88233 0xc3c15382b10576 0x204c6b688170232 0x17342798c93022e)) (q (w 0xe64b3803908f6 0x57c38e88cd0df9 0x4040d1411782aa 0x158c08b86bf18da) (w 0x324c2e681e30072 0x2ba208bcd6d0292 0x90c02d8af50962 0xeca08cc4e903c6))) (q (q (w 0x248a0aac3cf0926 0x24b45a483750cbe 0x35b40f183cb104a 0x1fac64985cd022e) (w 0xf401c85630fde 0x155c4368ad882bf 0x141c5b58c250962 0xbf42bb88c300e2)) (q (w 0x2e742ea82e905f2 0x57c35588eb033e 0x78c10887e5007a 0xe42b181171ada) (w 0x1c20afcc930b9a 0x1c664982f905fa 0x924354825d0edd 0x222c0ca807105be)))) (q (q (q (w 0x35b40f1815f09d2 0x1fbc64985cd022e 0x1c208bc0390ac6 0x8fc5ee86bf0232) (w 0x324c6b687eb022e 0x45e2e680390ac6 0x46435f823f0fd5 0x158c5ee80711ada)) (q (w 0x57e64985cd0072 0x2554301892d02a9 0x2c243b741558c12 0x2e7409a836b01c6) (w 0xf40af821111d6 0x46435f816509d2 0xe42b18c930b9a 0x55441f81171932))) (q (q (w 0x13a401e815f0c06 0x324c2e681190d7e 0x55601c85630fd6 0x55418782bb0fdd) (w 0x158c08c86bf02ca 0x326464985cd0072 0x175208bc15f022e 0x17340f1811700e2)) (q (w 0x1ac208bcd6d1926 0x28743f3411982a2 0x23b4505819b0aae 0x19463681558ede) (w 0xf408b8031173a 0x57e01c85631ada 0x2a6446b83d51039 0x5c406b860b0d7e))))) (q (q (q (q (w 0x5043f782c3061e 0x1fac11a815f14ca 0x158c044808d010a 0x9246b680310072) (w 0x324a0b2c117054e 0x5960b2823b84ba 0x9de461828b1251 0x5563b7823502aa)) (q (w 0x5240a880d91931 0x46615781188517 0x1be06f806f01b9 0x1fac3f782b102bd) (w 0x9246b6808d010a 0xe42b1823b0ede 0xf5450e881c81bb 0x245c35f80630fd6))) (q (q (w 0x13ec3f540df9a22 0x28742bc84390d56 0x28bc3e9899d0866 0x66c3f380df1932) (w 0x182c47788d7051e 0x1fbc158830b0c06 0x1dbc1248d6d0062 0x299404682570476)) (q (w 0x158c08b8089010a 0x3742ea82e90072 0x2c6c05840dd9926 0x8d410c886f0c06) (w 0x1dbc6b6803d0062 0x21453281d70476 0x45c64980dd05ba 0x158c3f580390ac6)))) (q (q (q (w 0x44424f40df8072 0x5540db88ab0cae 0x348437e87eb046a 0x1bc00c84390516) (w 0x1fc0c9805f00ca 0x1f9412b808d010a 0xc439d87b10fc6 0x7840eb8165022e)) (q (w 0x32642e68c9301ba 0x1dbc06f8b9d0232 0x92401c85630476 0x31b2037c03d1ada) (w 0x37e01c80dd8ac6 0xb7c07181d71155 0xf464981198696 0x35b411a8b9d00de))) (q (q (w 0x55606f81170062 0x20fc09a80e30695 0x5541748c1b0c06 0xc4649823501be) (w 0x1bc6b6803d022e 0xe42b187eb173a 0x55607d812281bf 0x38c17484110269)) (q (w 0x46611a834b0232 0x299435f82330695 0x57e01881011a22 0x128c1aa85a10011) (w 0x86c1da806d0942 0x21bc49685a511ae 0xf3430186090c16 0x158c05a815e8013)))))))) (q (q (q (q (q (q (w 0x35b401e81170072 0x1b664980df00de 0x1fac11a81010695 0x1bc06f806d163a) (w 0x158c649803d1ada 0x1b608b80310072 0x1fba037c1011925 0x28bc157852d13a6)) (q (w 0x30c06087d30ede 0x181c4258563028e 0x2c743f58235061a 0x158c0378ab91932) (w 0x1b408b80310072 0x109a037cd6d05d2 0x2140a340df8a56 0xafc15e8ca482bf))) (q (q (w 0x1b40808b0c82cb 0xeda037c06f1926 0xac1bf423b80a6 0x8ec1e38d570c52) (w 0x1044a640118022 0xc405887ea8057 0xe42b18d6d022e 0xa4c477860318da)) (q (w 0x45c018819b00de 0x158c3b78d6d0562 0x10e4353428b8072 0x155c63684350fd6) (w 0x1fbc158828b0142 0x1bc5ce81170062 0xe42b1876f1ada 0x10fc296855a8517)))) (q (q (q (w 0xefc35542c394de 0x1b603683c30796 0x7cc26d819517e5 0x100c225832f09be) (w 0x128443f85230a4a 0x21bc4aa88d700da 0x2c430186090c16 0x13cc3f78c6d0562)) (q (w 0x2e7401c85630f62 0x35b411a85cd00de 0xa2c3f381170062 0x1fac01c85630ede) (w 0x2172145c0390ac6 0xac44a3866b18da 0x66c11a828b0656 0x1fac03781170062))) (q (q (w 0xe42b1876f1ada 0xe42b187e70fde 0x1aac1e58af286ab 0x24b442582c31062) (w 0xc3c301860711de 0x2e743f78c6d0562 0xa2c195876f00de 0xe42b187eb046a)) (q (w 0x131c08b80311ada 0x44579428b86aa 0x8d41878603125a 0xd5634285248023) (w 0x297446b810d13dd 0x4cc3058047009a 0x354418789491876 0x110411a81510576))))) (q (q (q (q (w 0x1c46aa8164821b 0x158c2e68d3312a6 0x32c649828b0072 0xa2c05b80718516) (w 0x3264052810c82cb 0xc464982c902ca 0x35b40378b9d022e 0xe42b187ef0fd6)) (q (w 0x1b441886aa821b 0x182c46b887f0796 0xaec2278d05061e 0x1fac11a87ef173a) (w 0x31b408b80311ada 0x43401c856300de 0x326405f807080db 0xa2c08687d300da))) (q (q (w 0x32a01cc0390ac6 0x94c14f406d988e 0x8d442b406f857a 0x1a4c16140718452) (w 0x2fe32288ff0bfa 0x14ac239847b16b9 0x38c05f8b4507c2 0x2fe21f8d5114ee)) (q (w 0x436335869d1825 0x45e05685ed15d5 0x5963d484990f35 0x8ea129cb4b0f99) (w 0x1c8a145ca971272 0x38c51e42c380a6 0xf1e0f185068733 0x19ba203c0831219)))) (q (q (q (w 0x25b40c9441186b2 0x29c2144493838a 0x51227dc4410933 0x140602e88d30106) (w 0xefa2b7c5730a85 0x10921cfc3c1073e 0x31421b43c187c2 0xa922d0c34507f2)) (q (w 0x97c59d8c1f0926 0x22c53089e10402 0x12b427a45a580ee 0x97c4868a3100ee) (w 0x35f45b7460f8532 0x249a32fc25f121a 0x197c0f08c190416 0x32c30782830326))) (q (q (w 0x82e3e38299038a 0xa665f3820110b1 0x30446389d90e31 0x297c01882351092) (w 0x1f341748be703ae 0x82c14f81950f32 0x82c14f885904be 0x1114479420b84be)) (q (w 0x1c642a387c102a2 0x1f1c06085a5018a 0x1f4442c82e90f32 0x80460082bf0db6) (w 0xa9c42c827f17ce 0x82e10589df0ce2 0x124c307cbe51231 0x71412f89e10402)))))) (q (q (q (q (q (w 0x15cc2a0427f84fe 0x1692355c25f0cbf 0x1c5235fc4bf0ae6 0xd3409a872711da) (w 0xf410e85e90b36 0x342c26a838d054e 0x38c08381d70062 0x2a3445083d71832)) (q (w 0x2f9435f8a611196 0x65425f85a50506 0x97c152829f038a 0x1aac41d8a60871b) (w 0x1aaa1c6c38d07af 0xe361c688590d7e 0x9fc530420b8416 0x9fe12f829f054a))) (q (q (w 0x56c3928bd50dc9 0x220a26ac149029a 0x15f416f46ab887e 0x17f46ac830e8afb) (w 0x315c6a8869d0c1a 0x205c4fb843f0562 0x2b44b388131706 0x1d4602981188d7f)) (q (w 0x8440ecc10703b1 0x2c23e0c5cd18ea 0x22943b147d39656 0x2e6427c88a48fdb) (w 0x13d452c44f9846a 0x13e43b181ad1afa 0x180c304886f12aa 0x1f043bd8817177e)))) (q (q (q (w 0x204c40789ff0966 0x173463a810712ce 0x1d8a0d6c7a90422 0x21c448484f98666) (w 0x23a41a38b370796 0x204c4ff84b3063a 0x11d41ba847307c2 0x13f463b843f020e)) (q (w 0x1f0640b85cd18ea 0x203e06586bf0ef5 0x203c418c1a7116d 0x1f04194829b0bee) (w 0xb845fe82fd1682 0x2341f8808718ee 0x12cc239847509fa 0xc42e6810713fe))) (q (q (w 0x1afa3e0cc75035a 0x2d044e58c771062 0x1dec12b808d0bee 0x257c1708b5f0536) (w 0x12cc2bc8b0b1142 0x31d40d68031020e 0x17344ff890f091a 0x10fc24f41ad8f82)) (q (w 0x1afe21f84a28537 0x37a3e0c053036d 0x4142fb40df91fe 0x2e0c2e684d5029a) (w 0x6b42b082ff0e0a 0xc7c58244d598ea 0x8623d8020863f 0x203e63a81d90b99))))) (q (q (q (w 0xbf45ff81a5149d 0x15844078c7505f2 0xafc4a94831835a 0x6b42b082fd17fe) (w 0x2cda42ecc7505f2 0x41449288bb09f2 0x157405085f709be 0x212c21284271a96)) (q (w 0x14ac301860711fe 0x339c15d88f30616 0x20c463b885d178a 0xba42e684b309aa) (w 0x15844088c751706 0x109a26ac80f035a 0x28bc05385331772 0x180c47f80c918ee))) (w 0x13543bb82af0616 0x158417f870502b6 0x31d45c182e9035a 0x9f3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231586822),(4,436939176078906079817895900668374823346190),(5,1753174),(8,1260136398395972121675823779675341625254739999),(9,134706483552362),(10,1504313883555913742),(11,1585329197416046624),(14,16241868957),(15,12215115830),(16,995362042464927769),(21,14508844000472858901004305),(22,14631256171),(24,1425454),(27,120960977617055),(28,1982682),(37,1094496220117393614),(54,15168102575),(55,842273747780182166),(56,747675611052908593),(57,62870562861605474578579596),(58,1058466322848489614),(59,1099011913835569335),(62,103366643826847),(64,12322843926036474355726),(77,7859258829188887683222),(88,11806425149669892284448),(89,14462634693044667080710),(95,36390070840934478272930825984821952543),(101,1884343),(110,119857371570209),(111,15237537589268316872726),(117,711654509138894875),(118,86869472190497),(121,222849156487367541195838406662),(134,130568453148416927244681254),(139,26297162157928485549760526),(140,463043376060961994285355622414),(141,1058466323049865375),(143,91281500151093737711550502),(144,106397794961000157212311566),(148,8117346603139205382289),(149,51684530623402246461054990),(150,1035945575932575886),(157,1094503917571096746),(165,10551803339584254976022),(170,6936818032816577216652),(171,10604380193),(175,98416962257038),(178,103372086783084842277404694),(179,133603280773274),(186,11806735945873540644896),(194,14905419600110310195234),(207,129206509478058),(208,10847144907794660253702),(209,788217906391629969),(214,16242262130),(215,8486470661088459538544),(219,71946493676246668789299004826024402958),(220,222109201236019),(222,239478555724302879372056982676053456799775627191435274),(228,824246153520562329),(230,1062978719374221482),(232,57128054056024804384047118),(236,1053962721878794414),(237,10994736881380184383498),(244,1053944579131490446),(246,1396207697397170198),(251,212523165492200682788326650029407069528578917757329434),(252,133605160050871),(257,1035945575932575759),(258,1058472916629209118),(261,133603213631566),(280,13577348635934796931113),(285,12322780866295170981919),(290,279794095952431733781381193750),(295,10847144907794660253719),(296,4317051569788936421427),(297,113254932553775),(300,133605830910133),(311,1445681871819456526),(312,3394561215127013769238),(313,8412710712440176369806),(315,1318505194271295110744755803512846),(317,103916131229846),(319,1094477526070411414),(323,18777373909227147820519006505472884767),(325,23879015370789649801011222),(331,102816619552880),(332,102816619536535),(333,1585333595462623264),(334,1040432681274720431),(336,115458788237401),(337,1072111387911702669827462397966),(352,101717040857255),(353,8486213898727913283599),(354,11806208971939372072977),(378,247606446115881701997610811420),(384,119857237172288),(385,130306960482474),(397,14794739153262386675778),(399,1026941125993865370),(407,32947139713123221101887532),(408,465523393786755840861655188370248951742470),(410,8080642292014457733263),(411,119857237147681),(412,12027664488512367419398),(413,119857237327965),(414,12027736550504451858438),(420,819741997962543137),(421,463043377573595008880301309966),(422,10604478497),(426,1945617168411000880),(433,8412701699742960402574),(435,1094502817254269082),(436,7416487435122425118868),(437,19647073926776208520060942),(439,34155548960833047976206358),(443,123615100291544634567647238),(446,113261912137782),(447,12175328519691929477130),(452,1058466322915647630),(453,1035945575864393792),(454,133604555841719),(455,1589895470011703334),(457,13245271208861257801798),(460,102815746203675),(462,8929287102147990094003),(463,113813212414094),(464,128657491427352),(468,1067478470241165512),(469,6457076583911337951382),(470,3547423),(480,1540347076943732806),(483,1062978719843836079),(484,510079051633395754579089604622),(491,133605830910135),(492,63173938059685388611739663),(495,995409330659524750),(497,411078048925822023393198867443441444667426),(498,117269494144196338226946082),(499,1522279352254496851),(505,1040455772025569327),(515,1040432131183337627),(517,2028471240184721324206693374050310),(519,1094503917571219669),(520,297137347494756763937762803746),(525,11437373169657520111647),(527,2941263),(536,599234011744941140361359196274),(548,15052993573043099418649),(550,40213609284890992586139119821389160479),(554,14564376781),(555,8486322008206566809616),(579,247616118703174372530829410332),(581,71032804604058107328569498),(583,100616052662426),(585,8412557572458243481754),(586,1094503364862263450),(587,118209782366374),(588,12617969311017995788313),(589,13872496536164535566369),(595,96768768655375),(596,16309248157),(597,194621209395299),(599,15705358563),(600,16242229475),(601,16242262243),(603,16443400371),(606,206716307021912),(612,9039999101135031689382),(613,31133086873890827478319136),(615,36573843430029008950460454),(618,133056611983543),(619,1292595221636964384),(626,128653330300961),(628,1058448728514699406),(629,2271889873848535090615370587144226),(630,13282196222757367775272),(632,15638003880),(634,128657021952174),(635,4169360520860974448654),(636,1089999767046955033),(637,1540278906014588953),(638,120960977658043),(639,12322888959833724805134),(640,113811198836895),(647,133605428519099),(648,12322934004626561294410),(652,130307833036972),(653,127008761372879),(660,117570471175457090184601610),(663,93696068076206599713513494),(668,1589832797848731696),(669,963870386419859479),(678,1675403390463148084),(681,134706416484532),(682,111225640025567413313937456),(683,8043744286519219970071),(687,69823878775441777262977166),(694,1837531327244222522),(695,133604757184690),(701,11437508310082001494038),(702,1103512213384478890),(706,1751936541212622854),(707,36573843362457421347078166),(708,1769950939722104838),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,14942159963120948469775),(712,8966158066798841749654),(713,1842008533760032774),(714,15089887040847405711394),(715,1508763056686546982),(716,18777373889420711876228171802628988962),(717,3514655),(718,3547439),(719,750248187656341085507639566350),(720,1094501717474140343),(722,1099011915043528887),(723,3514641),(724,64987511112381206024683534),(725,3318037),(726,3350805),(727,16624574905800796888285198),(728,101167352135833),(730,3449113),(731,3514649),(732,3547417),(733,14206428078128464511811598),(734,3416349),(735,133605831098555),(739,963869287847886934),(740,409875396994261017),(741,14499591230488700059682),(742,16242262234),(743,269902968788123804504984715298),(744,14499591248083033849922),(745,1783488131715776570),(746,12617998506),(747,10884029392041627942946),(749,133055269781593),(750,3186987),(752,15237276345301798739990),(753,1288059732078305294),(755,3481903),(757,34155991687194967395319822),(758,1292580927314640918),(759,14315123807345938333762),(760,34456821090472030252384262),(761,1040455770481934478),(762,2892087),(763,133056611729438),(766,3547447),(767,963870386016690230),(768,11806208973589243494429),(774,3547457),(775,8966149043105503215784),(776,123617129618052973334986786),(777,3187015),(778,120960977551519),(779,3252579),(780,14942313105852063088706),(781,15052993570294320398402),(782,128657223270486),(784,133605361270971),(785,36574175471417386980343833),(786,3187019),(789,3318099),(790,10551893430268634284049),(792,3481935),(793,3514703),(795,188030850195478),(796,8486470661088258408598),(798,12618036865013211848726),(799,3449175),(801,8966104026902922125513),(803,827043686533867342118183862342),(804,8633927509641927180442),(806,16376553698),(809,3394597274163891191830),(810,1053945129088696474),(812,120960977158219),(813,1445717610041311280),(814,837753099548024890),(815,133605830926514),(817,886434587192676242981432901662),(818,1616854393935183942),(819,4169432583401271197713),(823,297137347494716231541116469282),(824,1094477526137757862),(825,767579650770084912868771586086),(826,1801504180029521972),(827,3394556734617197617166),(828,86441553801710807428620317),(831,11142099159290017587238),(832,103366643826845),(835,3383667),(836,454634856505781752285016908601761049657410),(837,4665484102188652763256395961466894),(838,87421509361679),(840,24181431311140196295327758),(842,500915750973232424705161973518060919259202),(843,23879015370781403396653070),(847,8634058125577939419334),(848,133605495554226),(849,1058472918575931567),(850,34156139261156903793066016),(851,299615645461891771489036132384),(852,36572404367797585294180384),(853,13872496542763753201751),(855,14508844018487257410486286),(856,16926990841650492131713038),(862,8966176092743230144678),(863,1585333595127021600),(864,810742502202146832),(872,1040450275608486038),(878,129206173704365),(903,4464634540574997348384),(918,54103894832584708849975328),(924,127005942538415),(933,127008023109787),(936,463043376061025054576750100511),(937,1094503917570941109),(938,8966176092744169619654),(939,87971601817753),(940,1058459725644046478),(941,1058448728716075162),(942,1089985472926007438),(943,128657491673142),(945,133056612319334),(950,133605831172279),(962,963872582959571002),(992,71946493708433412669367604883407241247),(1001,279794095989347741577211330592),(1002,101167352111273),(1003,101167352037399),(1012,6863008500583537827867),(1014,747788932374568455754297499690),(1017,1035926881885814886),(1031,133056611934382),(1036,1094495120471548102),(1037,819740898450939932),(1038,106393515870362346353270864),(1039,95667176218673),(1040,1504264403250921542),(1041,125359158403281),(1042,124523824041323385426673696),(1043,113813011112078),(1044,96718529974000387191210001),(1045,8671005662968670707854),(1046,1094493471136932041),(1047,36574175493948582075686982),(1049,103366643826715),(1050,11142342353119804121105),(1051,133605160050841),(1052,3383655),(1053,16309305499),(1054,1058459725644292241),(1055,3383583),(1056,2629919),(1057,19647258430245742634549270),(1058,133605160050847),(1059,255042247670909137507758366745),(1060,19647258394225192691089440),(1061,3449209),(1062,126454038577241),(1063,8486186887577791701081),(1064,8080642281021287686286),(1065,10201464921),(1066,85769423659067),(1067,96768164479022),(1068,12617998487),(1069,119859250970657),(1071,19647110820264355939172366),(1072,2941215),(1073,1585386371215269919),(1074,3088753),(1075,11437526296992653131814),(1076,1094503917638443206),(1077,100065759207481),(1078,1026940026482163865),(1079,3383599),(1081,36574175471422335722389542),(1082,207264116572192),(1083,36574175471417936736157721),(1084,4464634531778367258656),(1085,111526358554691710335696904),(1086,10671595673),(1087,1585315452715278367),(1088,1589806406348177440),(1089,13872496542763753201752),(1090,36574286196931022469922886),(1091,2892063),(1092,1589788262728384526),(1093,1058448728514674830),(1094,3288653839),(1095,14631256184),(1096,12483166299),(1097,119859250970654),(1098,26296202859679909463449626),(1099,14631256176),(1100,14630649915),(1101,3023207),(1102,126458468450406),(1103,126453501706321),(1104,103366643802285),(1105,33853022344527157685223464),(1106,11142297321521979711530),(1107,119859251167286),(1108,3481959),(1109,14508844018487257410519054),(1110,7490080713748104462364),(1111,83567246254135),(1112,1058466873409683663),(1113,133605831139506),(1114,1094495670428688586),(1115,127008761258150),(1116,8523422700980246069390),(1118,108202661326189092844003375),(1119,1026937277300465809),(1120,10470162465),(1121,19647258394216945615552526),(1122,14630256699),(1123,133603012305049),(1124,71635164107590728847581198),(1125,1094478076094898346),(1126,102815747006621),(1127,102816283877533),(1128,133604757094517),(1130,1002758937318736161087940681743),(1131,3514721),(1132,2892097),(1133,3394561233270834855965),(1135,3449143),(1136,157786093256736),(1139,1040449725382910154),(1142,34154552733070276633559054),(1143,3383607),(1144,36574286156372784414244886),(1145,36574286084320138514333728),(1146,11843201539279130247199),(1147,19647073926779507122053142),(1148,195611453197918226425913270294),(1150,26599578080272879938953242),(1151,3383639),(1152,8560329705972183711912),(1153,2547999),(1154,15369224225),(1155,1950085030084919310),(1156,26599578134329822517215302),(1157,391856603189739542),(1158,1040432131183337622),(1159,125359158419656),(1160,117659958714422),(1161,2892119),(1162,120407261962393),(1163,102815075917977),(1165,16309330098),(1166,1589797059895279630),(1167,3394597262067920928800),(1168,120411020517526),(1169,1062978718233223343),(1170,932341340804694166),(1171,1094504467595583658),(1172,19647258394225192422604814),(1173,120410952958111),(1174,3383631),(1175,2892111),(1177,1094503917571162290),(1178,968388282987126926),(1179,2941271),(1181,15705260218),(1182,103915862737067),(1183,1044962120432017583),(1184,1040432130981970062),(1185,86871888109601),(1186,8929061886975671803965),(1187,13208413754460270542886),(1188,19647110820264355939139598),(1189,15369650290),(1190,14508844000472858901004302),(1191,14430150809),(1192,102816686727318),(1193,102816686727321),(1194,3481969),(1195,133603213525146),(1196,716158662750707862),(1197,968361341596418201),(1198,1053962723422486682),(1199,103366643867802),(1200,8486484158686758821927),(1201,103366643761203),(1202,155185874911461141000776386106220859359255),(1203,16241279009),(1204,1544801199621603384),(1205,113808983597127),(1208,247607957051759260403119505414),(1209,1292624905967648790),(1210,13872496542212319518776),(1211,6862832853051513225232),(1212,1693419988129865753),(1213,19647258394225192691040270),(1214,7626485626920758319577906935300162),(1215,990912328639144095),(1216,13872496542762075086873),(1217,73450914556265487358607560),(1218,13208332681418425950255),(1219,1400676665629884454),(1220,1058466322848465038),(1222,11806461178466844147744),(1223,13577348635934461386769),(1224,13872496541113814548536),(1225,1508768004556062768),(1226,1058448728581857422),(1227,711635265403674654),(1228,1058470172078719165),(1229,1026941125658230984),(1231,120410953302203),(1232,8966144560948835704986),(1233,127000640020519),(1235,19647258430258388293386262),(1236,120960977617083),(1237,842269349196808334),(1238,8412710713539755106449),(1239,986391134678106271),(1240,87421577265242),(1241,1058466323049865370),(1242,1693481561116835896),(1243,95667175825457),(1244,9664077871),(1245,129207382008015),(1246,14765744330),(1247,129207784661197),(1248,10201014327),(1249,972895730905194646),(1250,1094495120404332698),(1251,3449191),(1252,1044962121573064870),(1253,8412710711340798935190),(1254,8412710711340798976150),(1255,120410952949902),(1256,12416557208),(1257,13872496542762007986201),(1258,1035930730914758815),(1259,1035928531555958934),(1261,113260301500449),(1262,102258474164279),(1263,1094477526070509718),(1264,1094477526070542490),(1265,1585329197147226129),(1266,4169450606598893985824),(1267,1094495120471548054),(1268,129207314784410),(1269,1094498968963555482),(1270,1058466322915647686),(1271,1585317652208025625),(1272,118211594494102),(1273,6715263390866586460175),(1274,7600878300365559554063),(1276,133605092925618),(1277,26599578134303431016529942),(1278,102816619479190),(1279,16242262245),(1280,120410617782426),(1281,1094498968359362743),(1282,13825605713),(1283,127007620407462),(1284,8634067138824709456076),(1285,16926990841650492131688462),(1286,986391685037965471),(1287,4169378540207890579470),(1288,3247018815225808027670),(1289,3247018814125625311254),(1290,3210093795282921119769),(1291,157785824821280),(1292,10551803340134145040406),(1293,122105197422654854925770786),(1294,1040449725517127830),(1295,1094490172064940138),(1296,36573843362462369485094944),(1297,1589801458478759958),(1298,129207784562893),(1299,936862535235395729),(1301,1040450275608510671),(1302,34155069322960886986653713),(1303,26296534923593984359268377),(1304,1099011914909311159),(1305,102816485294234),(1306,986376289995956366),(1307,3246987288378746650656),(1308,1042418959786412277015595376678),(1309,4169432583403485921312),(1311,133603012305055),(1312,1058442131310518414),(1313,4169450606598625550368),(1314,3246987262537337356310),(1315,1657386792527921231),(1316,13872496542763753201720),(1317,10551785325185745502233),(1318,1585333594590093344),(1320,986391685037965469),(1321,8670996655769147531464),(1322,819754099772031030),(1325,120410617389210),(1327,73449143452635238231269527),(1328,1094478076094898330),(1329,986391685037899935),(1331,133605428519069),(1332,126454441230369),(1333,4169450606598021529670),(1334,1035927977369919527),(1335,11437373169657520209951),(1336,13577312604387052888111),(1337,8670996659617572446408),(1338,120409073991837),(1339,10551929453568162258970),(1340,289712427268365160154757873716),(1341,13208413754460270772294),(1342,66196141802109452939427862),(1343,990912328102273183),(1344,1040457423172321486),(1345,13097638680886774136866),(1346,2373324208112046637570627813646370),(1347,118761685926043),(1348,1094495670428696791),(1349,34155991687204313848217632),(1351,3394597262067920928797),(1352,827042477460455760500823244872),(1353,96722588789153246367678496),(1354,127558852821031),(1355,10551893420373096783894),(1357,125359158263965),(1358,2744641),(1359,1441187618913443865),(1360,118761685827735),(1362,1094504467595583690),(1363,990894733097410708),(1364,133605831139541),(1365,133605830860978),(1366,133605830877365),(1367,133605831139511),(1368,1012735900393213761054998544407),(1369,3813882065134531181969828853543102339344777250),(1370,130305953980587),(1371,1058449279075868826),(1373,120960977617053),(1374,1058466323519676623),(1375,118761685434439),(1376,176477790994464),(1377,3394597262067920994336),(1378,120960977592525),(1379,8523422704279586791623),(1380,1103503417291456666),(1381,102815075917981),(1383,120407194804366),(1384,986403779665871002),(1386,1058470170803519662),(1387,1103511116020621519),(1388,127008090284239),(1389,1062970472500002995),(1390,1544783056068943903),(1391,16242262107),(1392,129207784661199),(1393,1044962122311000233),(1394,34155069282443334821085215),(1395,123616834470152191827386402),(1396,8670987648019868377263),(1397,10551929453568162258958),(1398,11806208973589243486237),(1400,129206375235754),(1401,12322785372643577421855),(1402,1040428282691272873),(1404,102816619511962),(1405,1026941125658214554),(1406,571996609764109550677863374870),(1407,35365286378646173804216326),(1408,69823878784448976383066262),(1409,8966144560948835467414),(1411,134704872964250),(1412,1058448729051619482),(1415,1035946125889749142),(1416,1035948325248549014),(1417,1094498968963571890),(1418,1040451924875927702),(1419,1040432681274695830),(1420,981851246267523162),(1423,118210050654367),(1424,1040455773166624934),(1425,601708682971479263127449272524),(1426,8523413693780991590574),(1427,1058470171944542378),(1428,11031603344631304355874),(1430,1040450275608436886),(1431,8523422703179806228630),(1432,120410684514446),(1434,120410080534685),(1435,133056612122702),(1436,8633923006042299809964),(1437,16376553623),(1438,986391685037818015),(1439,87421510402063),(1440,1089970077414260850),(1441,129207784546474),(1442,12617969311018801094687),(1443,26296202859679909463449614),(1444,1504264403250921486),(1446,34155991790799201449361446),(1447,927828388952268815),(1448,810742502202261534),(1450,968370137823649937),(1451,98967590600768),(1452,102815008759950),(1453,103375628089504463476801558),(1454,4464634533977927385120),(1455,120410080772283),(1456,1040455773099507878),(1457,1094503917571063974),(1458,7600743172038122463310),(1459,1094503917638443174),(1460,102816753819818),(1461,101716571013289),(1462,10588822942266880737311),(1463,128657491869774),(1464,12550774954),(1465,129207784399021),(1466,129207784300717),(1467,133605428519071),(1468,1089973376486047912),(1469,102264782659642),(1470,85772108242972),(1471,119856968712281),(1472,981886983817895994),(1473,16242262080),(1474,118208238706845),(1475,1094501167718318230),(1476,102816283967647),(1477,13825089600),(1478,7600878270131204579382),(1480,1058470170803527855),(1481,819734301381173264),(1482,981886980864598043),(1483,13577348635934797389872),(1485,65289410557456870878118033),(1488,15638143161),(1489,1094503917571219657),(1490,1914091969341636678),(1491,255041945181199821217651351566),(1492,10201276503),(1493,71032915316044996990574763),(1494,8670996655768945770638),(1495,711652312129151006),(1496,117653717385241),(1497,14362542169),(1498,963883580156223566),(1499,118761685475478),(1502,1094503367748239538),(1503,96722994613019821327376416),(1504,995415926386376732),(1505,927820692370874383),(1507,927827294809628700),(1508,100616052662429),(1509,133602945056927),(1510,85766202204185),(1511,127008760987814),(1512,133605830836375),(1513,1058466323519627465),(1514,824246703410593945),(1515,8707921672960638042284),(1516,1053968764226060393),(1517,98967590600824),(1518,129205234262191),(1519,1292595220764508174),(1520,8043618117555973234715),(1521,968375087236792473),(1522,124806650757288),(1523,102816619511959),(1524,1099011914909573335),(1525,123615100178952994481725446),(1526,120410080764061),(1527,15772459210),(1528,102816686727334),(1529,11142342363015744405542),(1530,118210050850999),(1531,8486430102296889712670),(1532,4464580488031405129753),(1533,8375664084311025746090),(1534,102816485359770),(1535,1053941280395296874),(1537,8486430115490425069607),(1538,981870484633411611),(1539,8929151952371149299727),(1540,15704998003),(1541,10551803340134145040398),(1542,118761685925911),(1543,69518842685763405895426071),(1544,1035927977906790439),(1547,1094503916765667511),(1549,11806425149670160719904),(1550,11806208974138932191257),(1552,23878056036510077672480790),(1553,2398328957001978265617),(1555,12215058489),(1556,34155548960842945191600160),(1560,846779545021571226),(1561,96218006151313),(1562,15052993575241854238749),(1563,34155401386880458299793430),(1564,1058466321506099357),(1566,846779545021571229),(1567,247616118039010497991362560006),(1568,134706483388575),(1569,747805852612901954708832616486),(1570,14351922710003631538191),(1571,127008761110703),(1572,1585381973705629727),(1573,26296534905579585715617823),(1574,66498483964537087903039633),(1575,128657491476510),(1576,8117382631936224346265),(1577,13873000948669052624951),(1578,85769423691809),(1579,13872496536164938293303),(1580,15705260144),(1581,13208332681419566997542),(1583,927841584031473721),(1584,6715425585332478287929),(1585,103915124400186),(1586,8670987648569691291822),(1587,14631256128),(1588,65288783422209257534333078),(1589,128649974259743),(1590,119857371365409),(1591,12483190848),(1592,1026919682966642856),(1593,1053944579467083944),(1594,16242262202),(1596,128656686399566),(1597,184174372323360),(1598,409871548636438542),(1599,15704998008),(1600,128655343992862),(1601,15705260152),(1602,128655344189494),(1603,7600896314764337471503),(1604,133053390503966),(1605,37887480728195765903539943364824760456),(1606,1288061931101593622),(1608,10604445729),(1610,86871619674145),(1611,119859250921496),(1613,133602944688217),(1614,98967590600816),(1616,1035889492785487943),(1617,113259898937422),(1618,981883686357368922),(1619,1035894442332856384),(1620,1585380328733376544),(1621,85772108431393),(1622,15704998000),(1623,128658297012326),(1624,8523418197380820164758),(1625,8966158069548157657238),(1626,119310770569368),(1627,1040449725315760209),(1628,1089984369185931345),(1629,34155401386895302713409567),(1631,119860593377358),(1632,968390482211307670),(1633,810742502202245148),(1634,117657945636953),(1635,85771571306524),(1636,120408805474463),(1637,1053962723153895575),(1638,1099011915513651410),(1639,1504245711217238030),(1640,113262180851790),(1641,1058466322848006215),(1643,102264246001680),(1644,133053390389264),(1645,73148683047312037197529166),(1646,102264782872600),(1648,128655343943704),(1649,119859250855952),(1650,1053959973032362073),(1651,8634040080387332194393),(1652,963869287847886937),(1653,1058466322848464911),(1654,12483190896),(1655,16241868912),(1656,14362214489),(1657,12483231859),(1659,117660227149882),(1660,119854821253149),(1661,128653464518689),(1662,128653061865505),(1663,13208765039629923311714),(1664,1445717608699125792),(1665,120411020517559),(1666,299615645461891771488432029721),(1667,101167352111254),(1670,824246153520562321),(1671,2398346975798534291481),(1672,102815008759953),(1673,16308986007),(1674,788217356233130129),(1675,116010759012502),(1676,12282355879),(1677,14630608960),(1678,3394556734618204373009),(1679,8670956116771672571968),(1680,6789108968389319205000),(1681,119860592590929),(1682,127008962429102),(1683,11806425149670160793647),(1684,16926990787607296603275286),(1685,7969961801733878521992),(1686,66527500755008),(1687,113260301525022),(1688,10469900321),(1689,1040434330542088342),(1690,70730241067212231190724758),(1691,1058456975590146147),(1692,12550750269),(1693,96722736381154319414001696),(1694,824258249557745814),(1695,26297162157915291007500302),(1696,1360182748199043086),(1697,819738700904136727),(1698,193528878202912),(1699,34155991687204313848209440),(1700,113261912113209),(1702,127558852329543),(1704,86744892178370621763682336),(1705,247606446115881704746322771996),(1707,279798327561762288056119066655),(1709,8486322025807343861928),(1710,1585329197415661585),(1711,282280554353321082217820389410),(1712,1585329197147611168),(1713,1058466322714157231),(1714,8296213649545309759541139105619982),(1715,1288108110657085466),(1716,86444911428887246354432014),(1717,108207346902780901425987648),(1719,113647513365766309310562358),(1720,1058448728514576535),(1721,1094503914618085530),(1722,6899902034917156675638),(1723,1072087206259336866963938205728),(1724,599232802117798418224710410263),(1725,279794096099992167325771186190),(1728,14698496157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e4408802109f9 0xba40d685610b9a 0x25fa010cc751706 0xcac00844f589ea) (w 0x2c8426d8b37101a 0x6540cd84df0ec6 0x2b4433855d0016 0x181c4d388ef1096)) (q (w 0x23cc185852d0c06 0x1d0456f84b3029a 0xbfc38282e90f72 0x158426a87770562) (w 0x4663a8b83035a 0xba423d81631585 0x31d417f87051706 0x17da27cc1ad0ac2))) (q (q (w 0x1734018801109ea 0x13543bb82b109f2 0x31d45c181ad0ac2 0x1b146678b368023) (w 0x51c68a8925007a 0x180c4d3892d0142 0xba4479830b0a5a 0x41400880210dca)) (q (w 0x13e42e68a7f06ea 0x158426a87770562 0x4663a8b83035a 0x164c04a802f0229) (w 0x30d42d6859517d6 0x157443f849f06b2 0x16f442588d70152 0x181c30585f7134e)))) (q (q (q (w 0x14b42a585490c0a 0x58c479830b0022 0x1d043fa88110562 0x1c145c182e90f72) (w 0xbf45ff81b305fe 0x13543bb8c7505f2 0x460d685610042 0x204421f84fd0015)) (q (w 0x31d42e680110af2 0x1fb2008c1ad0ac2 0x180c3e5886f0a36 0x2fc0588d570016) (w 0xac40eb85f718d6 0x12cc3bb85d509ea 0x20440088c750b9a 0x20345c18031046a))) (q (q (w 0x17340ec81ad0ac2 0xe8c28c402198ea 0x11d40ee84b70b06 0x41c17182e108e6) (w 0x4463a85cd0042 0x21641fb89ca8043 0x31d44ff80bf0016 0x58c246880d0022)) (q (w 0x173401084910e0a 0x158440887770562 0x34d2017cb83035a 0x414170808d10b2) (w 0x31d42e6802f0bee 0xbe259806d0022 0x22dc3b1406d901e 0x21bc10b88a5032a))))) (q (q (q (q (w 0xac40eb80b10c06 0x8d403687770baa 0x1c140b1802f0062 0x12cc010890f0922) (w 0x4463a89ff0b9a 0x1584408880d1706 0x41c1704011835a 0x33c089830a8043)) (q (w 0x1b652f829e805f 0x2ce403682830b49 0x6343fb80111196 0x339c213406d85f2) (w 0xb6c32a40bf8fb6 0x7145f389de835b 0x12bc32f41d98022 0x2ffc0ec86710352))) (q (q (w 0x1b400881ad05fa 0x20ec20384ae835b 0x2fa0ecc1ad0022 0x151c47f807707c2) (w 0x339c18588f30c06 0x1e9440886e502a2 0x124c15f8725092e 0x297c5ff80c1054e)) (q (w 0x9fc4f080a103ba 0x4417481ad03b2 0x277a03bc06d0fee 0x7745ff81a510b2) (w 0x4403b88cb00da 0x874635859e80db 0x75c3d2820b00a6 0x21644ef8195054e)))) (q (q (q (w 0x1dc03680311196 0x404392406d8022 0x4403b8a6100da 0x1b442c829e80db) (w 0xa640f3406d80ee 0x280c25781ab17ce 0x19c414f8011010e 0x344c00840778022)) (q (w 0x6b63078192834b 0x766029859f0439 0x440d2810704fd 0x2da417e8ca48533) (w 0x76410543a39196 0x1c740ca82a70062 0x277c0e283a303ae 0x1e7400881a500ee))) (q (q (w 0x76614c806d0ace 0x6ac0d684af1555 0x6944ef81c503ba 0x7620d6c0770022) (w 0x6b438e879d02b2 0x277c0e282990746 0x1b42b38077034a 0x69413f81010022)) (q (w 0x15a43d2406d8022 0xfec2a140778efe 0x6b621f800a834b 0x12ba0eccc9b0021) (w 0xa6658983f51962 0x442a18103160d 0x24ec1fd806d1276 0x3ca1d1c06d0022)))))) (q (q (q (q (q (w 0x1c08587310f02 0x34406782cf0046 0xeb42dc830b026e 0x27ec21386450c1a) (w 0x3ca203c0a502a2 0x8c003810b0e62 0x4dc06880cf059e 0x1a741d685b90266)) (q (w 0x151c63f855b11e6 0x101c1f083150a86 0x24ec22c8011014a 0x1b41d18c8102a2) (w 0x27e40628cc0814b 0x1dc052800b07ea 0x1b4670893b0022 0x7e4008410b854e))) (q (q (w 0x42c21c8ce5080f 0xaec052410b80da 0x31fc670861d19ca 0x32b2052c06d00ee) (w 0x183439c80310162 0x10e42a3855b0d3a 0xfd420384af0a86 0x54415d80a51626)) (q (w 0x24ec0088c7f00ee 0x1b467083a31902 0xfbc2a140a58216 0x12441a6410b8a9e) (w 0x12de52d834c880f 0x1da26ac5b10149 0x15a436244f582b2 0x76463f44f98d6a)))) (q (q (q (w 0x359c1df41d980da 0x11cc50480e30682 0x1ec06b83728a33 0xa944db84d30036) (w 0x834050832b121a 0x18742c18427084a 0x14641f083f50a6e 0x11ec25784bf0652)) (q (w 0xf0c47982e916ba 0x1a4c47f83ad10f2 0x1a74306830f0452 0x31cc27a81d90ab6) (w 0xa9c03b82bf057a 0x24ec63f80110216 0xe8c64080a509aa 0x24340f5401b80da))) (q (q (w 0xe94099820f0142 0x14dc57d899b01c6 0x6c18e85170b06 0x18341d6830f0452) (w 0x23cc23d869d05d2 0x12bc25f8b5d0ab6 0xafc15e8c7309ea 0x4426a82a700ee)) (q (w 0xe8c64080a518fe 0x6e0ec806d1276 0x24ec00d85470349 0x24ec3b6806d0022) (w 0x284200dc06d0022 0x4e2036c61d035a 0x320203dc645075a 0x24ec00884f516ee))))) (q (q (q (q (w 0x1bcc2b48704814b 0x338448a893a8217 0x5240a78c8102ba 0x42c24880a4834b) (w 0x2942052c93b034a 0x15e428741a585fe 0x6941a6810505c2 0x13920ecc0a50022)) (q (w 0x33ea0f5c3370ace 0x7ac4678c6d0ace 0x3432052c1d9014a 0x5441b541d981ea) (w 0x83e193831e841b 0x172215ec4b909d5 0x56c017431f82a6 0x56e0ac8286805f))) (q (q (w 0x18e2004c0450011 0x5840044287818a 0xf8446889d28013 0x108400880bf0dca) (w 0x3457f41619022 0x8c20d8a6f0ab6 0xcde68d87a4864f 0x440a380870add)) (q (w 0x35d43b7436b85c2 0x150c1f08427014e 0x320c222801b0022 0x23cc301854711fe) (w 0x320c22283370616 0x309c17480a50742 0x25721b9c2e10036 0xdac02e837307f6)))) (q (q (q (w 0x1034128436b8022 0x2604067829104d6 0x16e422280a7056a 0x23fc34986450bfa) (w 0xdae080836a84a3 0x116c34d88d713dd 0xad412880bf02c2 0x4429385671906)) (q (w 0x29c1648421014a 0x2fe1d0801b0ebe 0x16e446b802f13dd 0x156c34e869b0c1a) (w 0xcdc1f085430a8e 0x111415a8251084e 0x29400885271906 0x6c3af80a70592))) (q (q (w 0x2fc46786fd0742 0x2fe17e81e6805f 0x58608286491419 0x34d2017c36b005e) (w 0x4140b080b507f6 0x20720b0c02f0022 0xc2c30588d7140a 0x249417483370562)) (q (w 0x108405282e10282 0x584641801b0ebe 0x2d4080802f1a2a 0xbe03e80bf005e) (w 0x2e2203ec5671009 0x1e0430c402f805e 0xe542048359030a 0x5e40da82cb04d2))))))) (q (q (q (q (q (q (w 0x127c25e855b0aba 0x192c34982930522 0x109c32288ff0bfa 0x7d421f842100da) (w 0x1fd42b4878880db 0xc2c036830e817f 0xac421386450c1a 0x15a43c0406d887e)) (q (w 0x29e20f3c7b902c3 0x128c1a883950812 0x235c212855b093e 0x181c30588ff1096) (w 0x421b5c43f0c06 0xda1b9c93b07f6 0x150c2a38b5d08f6 0x294008843f06e6))) (q (q (w 0x321463f82b11276 0xbc03b801b005e 0xdce21f8b5c805f 0x2b405283e100d9) (w 0x6c642802f1902 0x10840d6406d80ee 0x5e413489708743 0x7d40da8023001e)) (q (w 0x2bac14982910852 0x17f447f830f14ee 0x1a74349860d075a 0x151c1d088f30ab6) (w 0x44158806d0a86 0x1dc0f380bf014a 0x32140178c81015a 0x2f92036cc7f0036)))) (q (q (q (w 0x320a0fac2fd05f2 0x421d0c01107f6 0xe8e64185710a1e 0x1b21d2cbdf026d) (w 0x441d085430746 0x134e4cb87108743 0xa6a15ec22b0579 0x2b431e44d591b2)) (q (w 0x44287806c89cb 0x188423486a089d7 0x13ae275806d0022 0xbc4011800d0be1) (w 0x2bac53b841b14de 0x18341d685fd0616 0x9a4179858c89eb 0xc2c18781b50a2f))) (q (q (w 0x237c301841b14de 0x146615885c3107e 0x9a46a945338cf2 0x20fc301830b061e) (w 0x2b444a8d2914ee 0x1c14134c2ff1066 0x29400885270a66 0x1d7c158806d0592)) (q (w 0x313c1d083370036 0x1fd43a0802f09d6 0x6d42c645338ace 0x14de446841a836b) (w 0xb2405282690df9 0xe8419b82b100da 0x6c3af802f189e 0x13ac29987e30e76))))) (q (q (q (q (w 0x23bc21f832684d3 0xb84174830b0c06 0x1ec413484f50d3a 0x1d7c1d082b10a66) (w 0x13ac62783370036 0x29403682c9005e 0xc9e07180110a4e 0x1cec193851915d5)) (q (w 0xe8429982690fc6 0x313c19b801b0ebe 0x1b4164802f09d6 0xc9e0088527014a) (w 0x9a4193851914ed 0x313c299873b0fc6 0xe84275875f066e 0x6c017806d0592))) (q (q (w 0xbe05280110a4e 0x1a3c2a68409093d 0x15742ad81bf0b2a 0x44293864b0d26) (w 0x22ca036c0a5061e 0x84c0d084c7095e 0x172c2c685d9051e 0x44017800b0a4e)) (q (w 0x316414c82248343 0x68411e822f0062 0x4d405080a9007a 0x1b441f88ef0266) (w 0xc3c17882f30452 0xbc00580a50616 0x1ec461f406d8022 0x12424f8a4d0902)))) (q (q (q (w 0xfd425788b916de 0xf42a385430a82 0x4d42ad80a10152 0x20fc42588d70266) (w 0x1b430186070c16 0xbc005891b014a 0x41c581406d8022 0x4cc109c0a10343)) (q (w 0x1f8c134c3ad045f 0x1e2425e85670d3a 0x246c052806d0fea 0x1b6008802f0016) (w 0x24ec47983f511a1 0x2c05282c905de 0x1a72193c011005e 0x150c2a3855b04d2))) (q (q (w 0x1b43b2875f07ea 0x2c48d80a5064e 0x1b6008801b005e 0x12bc1a1808315f5) (w 0xfd458988190866 0x44017800b1236 0x12e40df851684d3 0x1564148830b061e)) (q (w 0x20fc42588df0c06 0x129a0dfc1330b86 0x30340df43a18452 0x29429385430a8e) (w 0x1d7c008802f0016 0x9a449d82c90036 0x42036c06d0872 0x1b4017800b07f2)))))) (q (q (q (q (q (w 0x1cec0d0873080db 0x34a42b385690142 0x1b40bc872f0e82 0xbc005891b014a) (w 0x13f2036c0110036 0x1d7c1348453121e 0x246c61382b1190a 0x4400d802f0016)) (q (w 0xa4c0da82908343 0x1c7c38685fd036b 0x149c50687110426 0x84e0818b02837f) (w 0x1cc410980a10369 0x6fc64280bf1902 0xbcc30685fd061e 0x23cc34e82e905e2))) (q (q (w 0x10e42a383270ab6 0x149c1fa82690a86 0xbc005891b014a 0x68403680110036) (w 0xfe46208542817f 0x24ec017800b0022 0x68403680bf189e 0x1c142b386fc80db)) (q (w 0x6d649d88cf017f 0x84a0dfca5b0215 0x246c0da82138186 0x6d6008802f0016) (w 0xc9e00884a90215 0xc9c0d2822f0dd9 0x151c2ad869d075a 0xfd413485430872)))) (q (q (q (w 0xbc005891b014a 0x1b40da81a10022 0x24ec17f86808343 0x1b603681a1017e) (w 0x15cc01080bf866e 0xbc00583f50a86 0x1b403b80bf0022 0x31fc1d185428043)) (q (w 0x44017800b07ea 0x860108c8300db 0x2fe41383a90779 0x68649d88330041) (w 0x2c0d083f90add 0x2d720d0c011005e 0x11ec21c806d014a 0x9a401080e308e6))) (q (q (w 0x6841fa85430a8e 0x309c008802f0016 0xfd41348a0110da 0x246c01080e30342) (w 0x4400d802f0016 0x1b60d484c88043 0x6e00d825f1275 0x13fa052cc0517c1)) (q (w 0x1dba0d0c3330b2e 0x1e520dac6df0146 0x2bd2117c6d50576 0x1e0a134cae3039e) (w 0xc9e38c87c301e2 0x5a1d1c1df1ab5 0x16fa1d4cb49125e 0x99c2f844a787f2))))) (q (q (q (q (w 0x3b607687aa897b 0x1d92264c4d30e55 0xac440a44eb93ba 0x21da28bc7790f4e) (w 0x188c3d345198576 0x1e643d187ab0dae 0x153650b81348a67 0x34aa2a7c0b91a41)) (q (w 0x328c682459790da 0x1f243e686db0fa2 0x1c9c02987cc8b4b 0x16fe15a86228b63) (w 0x1fda2e4c3330849 0x25822e6c7e50ace 0x313a03ec19b00fa 0x5240f58159187a))) (q (q (w 0x7ac17f83371276 0x98c01041eb9276 0x17de01c893b0bb3 0x8412f807d0ebd) (w 0x251a03ec93b0072 0x82307c3b5083e 0x40c49289b3010a 0x187402e8b308c3b)) (q (w 0x18e665087cc8c3b 0x18f63ba80ad0e45 0x19263b285650ef5 0x6440c5818f16f1) (w 0x1dfc2b287a88cbf 0x1f942b5878a8ce3 0x1dd405386e28cf3 0x1e42340c5c9084e)))) (q (q (q (w 0x54c423468f8796 0xe4418986888d43 0x5a464b46e58762 0xdac185471d98ce) (w 0x2d145c6863c86d7 0x10945fb8427084a 0x1f245cb87d08c7b 0x1722392c5230796)) (q (w 0x29ea3a0cd611226 0x28d23b1cb971136 0xaec395478b82da 0x2f8c06387cb8d9e) (w 0x7da3edc2a7053e 0x124462741f786ae 0xbfc5ee8099154e 0xd5e0a48c91069a))) (q (q (w 0x2ef20aac09902a9 0x168613083f90b42 0x1f96270899309fd 0x2e9a2ffc5ff1add) (w 0x20423f6c045046e 0x1fd63d28777131a 0x36a1bdc37b0765 0x1bca06dc0e10502)) (q (w 0x30143c380e901d6 0x3ae124802081d3 0x201626d832b15e5 0xe2a3f4c7e90edd) (w 0x198a3aac32b0eaa 0x534383466397ee 0x119409c480f8e4e 0x18bc1d6863f0856)))))))) (q (q (q (q (q (q (q (w 0x8d429141398c6a 0x207615d86f49023 0xc2c25081f7093d 0x16f4301864b061a) (w 0x7de17785c1107e 0x1b2a2e0c9c50095 0x4f402b882782d6 0xa04163413d8292)) (q (w 0x714247808f01a6 0x34e51f80c1054a 0x162a140c81d0d99 0xaa415683e50cfe) (w 0x23bc2978426858f 0xd7419743e591fe 0xd7c43d85248cff 0x43c035435f86ba))) (q (q (w 0xf542d388d71aba 0x43e256883a80d7 0x11461f584510865 0x169e36681630dad) (w 0x207655e8bd30651 0x124a418c35b0815 0x1eaa419c2e703c2 0xfec08d48478536)) (q (w 0x2d243d3411b8f32 0x192c5c584a090bb 0x21c61d7885d125a 0x18a2e0c1030b81) (w 0x4ec25684dd043e 0xebc19585c10716 0x128459a88c08277 0x4ec1da892d0c96)))) (q (q (q (w 0x1adc1e6847b007a 0x19dc24888c08277 0xf435b813b06ea 0x283c3d3413b88f6) (w 0x214581879b087e 0x107c45e44dd8f42 0x2c0a20fc79b10ba 0x12b43d1841f0186)) (q (w 0x34c3b38545094a 0x11e41ba87ab09ba 0x15c081803107f6 0x11ec01e87a10276) (w 0x40c08d83fb08e6 0xdd41a6887081a7 0x11cc23c879908f6 0x34c01e83fb1366))) (q (q (w 0x11ec423411b8952 0xdd432589bd0277 0x1dfc6058697107e 0xf43cc838b069a) (w 0x1bd426384210e2a 0x20fc325813a883f 0x107c458834d1816 0x38c1fd81070efe)) (q (w 0xf425486f50236 0x2d5a08dc0d30e2a 0x87c0d389270a2a 0x15145b0806504fa) (w 0xfec08789b3199a 0x108408d87a3095a 0x43c581411b81a6 0x1e842568b13010a))))) (q (q (q (q (w 0x294a09dc11b0f36 0x20c4f38b0f17a6 0x46c3cd83f50f42 0x32445ae413b8276) (w 0x151c3d58c27089e 0x2144d086d70a86 0x2c0c239847b0172 0x46c3cd83f50276)) (q (w 0x23c2069c7a101a6 0x66c3d58c271a5a 0x34c6338d730062 0x2142a185470ece) (w 0x28405c80c507f2 0x34c633411b8f46 0x8740eb8af08277 0x1344194866b0b3a))) (q (q (w 0x150c252819b083a 0x129c3b38031011e 0x4ec1058d7304c6 0xcac19f83b9075e) (w 0xfe408d8437161e 0x46e3d187a1007a 0xcac3d388850f55 0x10dc25285470872)) (q (w 0x20c41d85430866 0x1e8c08d80890116 0x1414464850a8237 0x103c5d183288277) (w 0x841318010843f 0x160a1dcc99504fb 0x1040db440f8026 0x10fc212441d8466)))) (q (q (q (w 0x1f6435f880a883f 0x6e00d80388953 0xee0c783250075 0x103a26ec1590e4d) (w 0x31ca207c4f30a2a 0x28ea2e0c18b031e 0x28c433c4677846a 0x21c23c47d98072)) (q (w 0xe41c38be705b6 0xb6e42c838d0022 0x12c2423c10715f1 0x9ec0c989991a66) (w 0x7845f7847512be 0xe41c382db108e 0xe4083838d0022 0x241c018427b871a))) (q (q (w 0x24fc0ca8657047e 0xdb4503849d19b2 0x27b467783c3117e 0xf456c83410bb6) (w 0x243c03a8bd30196 0xe1c4de847b0912 0x4401c865f0ce2 0x243406542db84f6)) (q (w 0x15c4207436d84c2 0x844eb84ad0a82 0x9841b681e50402 0x32a0f2c2db04f6) (w 0x8061308021095a 0x14540c9806d0195 0x8042a08507155a 0x794130891b0042)))))) (q (q (q (q (q (w 0x14242ba89bc80db 0x1b40088039070e 0x23fc212406d83ca 0x12b40428bd083cb) (w 0x1b401c801b0196 0x21c04189b28037 0x6e00d806d0403 0x44036c2610041)) (q (w 0x1be200dc01b04f7 0x32c0d842db877e 0xcac01e811686db 0xfec583853e871b) (w 0x15cc0b3440f9076 0x15042b586f3084b 0x103c37e883b011a 0x98c2b586f28a7f))) (q (q (w 0x103c37e853f0a8a 0x15c611f8a8a8a7f 0x15d638386ad198e 0x74e26c81d3179d) (w 0xb6e1e183cb05b5 0xdc61b881d509e1 0x2e1a26cc5d90215 0x150c50f857310b2)) (q (w 0x1b32278c3f904c6 0x30c05c834d0b7e 0x1c0c38586f9170e 0x2c0c2b586fc8bb3) (w 0x4c50f8b3b0112 0x1bc427886f30bb2 0x1c1c38083f90196 0x13c629f84af09e6)))) (q (q (q (w 0x2baa1b6c1c706d9 0xeb42fe830f0a6e 0x231c40d45378c1a 0x176638582a70502) (w 0x1c2c21f84f10015 0x16c1a68574908f 0xccc37786f900ba 0x13c437886fb0336)) (q (w 0x133426386f50196 0x1574349883914f6 0x1c2c26384e1108e 0x1362278c53f094a) (w 0x13c438184d9895a 0x20dc00544f18a7e 0x1c2c21c843f16fa 0xb6c03885248aeb))) (q (q (w 0x29ec266832b032a 0x1a4c34c883912aa 0x1c2c27085750aba 0x13c437a853f094a) (w 0x136626c853e85b7 0x176426c82db0e05 0x164421b42db8dea 0xb6c38344d987f2)) (q (w 0xb6c1fb803885b7 0x2df400580b90542 0x27f2278c70b087e 0x25444e881010926) (w 0x9740ee82e68927 0x254415f81011986 0x1952037c0c100de 0x9744a989fd1066))))) (q (q (q (q (w 0x304380806f0202 0x77668080b080df 0x304380806f0925 0xafe2b286f280df) (w 0x1be16d870900de 0xafe16d82bf0e11 0x127c1ac83d1090d 0x235c4ba855d0946)) (q (w 0x158c303860b1096 0x1bf2249c235061e 0x5a436689150ac6 0x1bfc38384930292) (w 0xb6c384870b0dee 0x1bd4037881b09e2 0x52461988c08a7f 0x1c1a2bac53f0dde))) (q (q (w 0x195c306830f047e 0x1743568bc70946 0x51a2c8c4f100ae 0x159437981051ae2) (w 0xb6c38480390022 0x1bc40d85750b22 0x1be29f86ef0dea 0x35841e183890df1)) (q (w 0x34ec30588d70946 0xb6c15f80390022 0x14fe37a870709e2 0xa0440d80b71a0d) (w 0x1bd4385853f054e 0x206c4a982be8a7f 0x1c2c140c2a70502 0x124c38345758dea)))) (q (q (q (w 0x1c2438586f70dfe 0x15d4249c4f105b6 0x14fe37a853f0dde 0x15e46b088ad08e9) (w 0x38c3058ab711ae 0x158c2b081351a76 0xafc6a880390022 0x1c2424986ef0e0e)) (q (w 0x1bd4278870b05b6 0x14fc01e806f0dda 0xd3437a870b0502 0x12fc109406f80de) (w 0xa0629c84a08427 0xf9a15fc2ff1195 0xe216dc1b90c56 0x17a2249c0111366))) (q (q (w 0x8dc41a88ab00d6 0x24746ae406b8082 0x2e43684237846e 0x205c21c843f0fbe) (w 0x14e64dd87ce89e3 0x127c29fcd6108f6 0x2c4305801111ae 0x1ea415d81690ec2)) (q (w 0xaee3748813089e 0x205a2bac0a3152d 0x113215dc0390576 0x1d141e5815b08f6) (w 0x1ea411a87fd0f7a 0x26ec01c444d8ec2 0x1ffc4d645918022 0xf8408b87de8bb3))))))) (q (q (q (q (q (q (w 0x41c195849307ee 0x17641c489ed007a 0xe400889670b22 0x11343e7801b0ef6) (w 0x35446bc8c8c8bb3 0x35ec15884f1007a 0x319407388170962 0x259c15d87610f26)) (q (w 0x1dec01c80110f52 0x176422687cf0036 0xe42488590889b 0x11ec32c8b4889e3) (w 0x14c3e0815b0c6a 0x7407f84f10f9e 0x1d1401c844d0e12 0x8d44b387fd0f7a))) (q (q (w 0x10a2226c7610f52 0xeca278c333087e 0x11cc1ba847b18f6 0x3514238459188f2) (w 0x1a4441f83750c96 0x11c62c880e3026a 0x1aa226c44d1025 0xe6c197848703e6)) (q (w 0x3574408835f0806 0x10411983d513c6 0x107432b86851026 0x1d843fe87bd0e8a) (w 0x113436487a912ce 0xe4008845909e6 0xaec0b889148083 0x14e2035c0410e52)))) (q (q (q (w 0x100c1ae84870012 0x14944f1839b08f6 0x204c1ea86a51aba 0x182c4aa88d70022) (w 0x1b24119830d0c12 0x1ef401c845900d6 0xaec06487610ffa 0x19fa004c7a912ce)) (q (w 0x2044292840303f6 0x195c3428d5d13c6 0x25121afc3d50466 0x301c151441d803a) (w 0xaec5df80bb0036 0x8cc020872912ce 0x18343b087a90d92 0x1ef4279881306be))) (q (q (w 0x1ac364800912ce 0xe400887610f52 0x10641288168013 0x1e4a035c0b51a29) (w 0x41c55b4233956e 0xba401c841d0577 0x173a1afc0090f52 0xc343d4444d872e)) (q (w 0x173e15a82928a73 0x1ca2222c4450931 0x2401e805d026a 0xf0c1e587cf0eba) (w 0x124438481f711b6 0x1ff43de874508f6 0xe43d488130592 0x176602d875c8933))))) (q (q (q (q (w 0x7f42d680950229 0x35841978c35089e 0x182c2de88d7149a 0xc3435284830c0a) (w 0x74384894511b6 0x1ea440987fd0f7a 0xb2440b84f304ca 0x17643e783cb012b)) (q (w 0x45616488130012 0xfa4158836b0fbd 0x22c43bd835f07c2 0x2543e7801b117e) (w 0x205c24c81150786 0x1ffc3fe87bd0072 0x2d0400882650f52 0x1ca204ac229048e))) (q (q (w 0x154c5168413006e 0x12641c385830f9e 0x4428483750072 0x81c12082090d92) (w 0x2404a818d03fe 0x1ba201bc2291026 0x104c2ed82a10172 0x151c2a988f312f2)) (q (w 0x14342c182b11096 0x1a94182877b0c0e 0xd7c00e87d5061a 0x1ea40c381890012) (w 0x204c1ea8813102e 0x90c36481cb0452 0x8a424c82c90012 0x4da01bc011006e)))) (q (q (q (w 0xf4110824912e6 0x441dc81e30eb6 0x441678232812b 0x45617480e30012) (w 0x2412082431681 0x7f613c890c831b 0x240ffc7390195 0x2a44000837e8413)) (q (w 0x1a243098625067a 0x111c24286950bde 0x235c25184a1149a 0x1824305892d12aa) (w 0x1dea000c3cb0c06 0x180415382b103fe 0x270a0ffc9670012 0x12c44df8431103a))) (q (q (w 0xe41c387ff162a 0x4401c82010022 0x205c0ff80010f9e 0x1ef43c9801d0e12) (w 0x4427989670ffa 0x10843d4803908b2 0x4404689b283ff 0x2342c842338072)) (q (w 0x1d6c11987cf0796 0x7fc4ca8107007a 0x24008803912ce 0x1d0440441ff9026) (w 0x1dec00d87390f9e 0x1ff43de836b0562 0x1dea132c9670012 0x259c30082b10412)))))) (q (q (q (q (q (w 0x358423d8cda8413 0xe400889670536 0x195c306820884f3 0x204c13283e104f2) (w 0x743848793083a 0x235c13c4209902e 0xc2c1b5860b07c2 0x1ff43de8209054e)) (q (w 0x82640b841d12ce 0x182c46b853f0535 0x204c10482b70616 0x259c20e88170bb6) (w 0x1f7c3d480110072 0x2b404a420983fe 0x1dec65c80570e52 0x1f3c584808d0b22))) (q (q (w 0x41c01e82e70466 0x1f7c104899503c6 0x4401c896703fe 0xf2c40941ff8012) (w 0x7fc17c818c8413 0x81c0c48246831b 0x24b400a89228313 0xf435280410a1a)) (q (w 0x6245a084e90f52 0x8a400889670012 0x8240c6820705d2 0x1d6a00ac81303fe) (w 0x543e781070466 0xaec00480110072 0x5601c80110012 0x7fc11489670a71)))) (q (q (q (w 0x10fc00088128083 0x10430588d70946 0x259c3fe87bd022a 0xe422c801109e6) (w 0x5440b801d0e12 0x7fc4b380370412 0xda020c0150f26 0x1e4c0ff896701ce)) (q (w 0x5600a801d0e12 0x1ca402e81031759 0xe402087cf002a 0x2600487ff0022) (w 0x192c214896b0945 0x562e1883f0c7e 0xde0e781c309b5 0x2312020c63b16b5))) (q (q (w 0x45612080610402 0x1e740b280f100f5 0xa0c2a1867080f7 0x304043811516ae) (w 0x6ac4a0822116d6 0x243414e86a30efe 0x3244444829a81e3 0x140c3d5847708f6)) (q (w 0x1e6c05089b316c2 0x20c04381ab092e 0x3c40608715016e 0x24cc03d4115921a) (w 0x1a8c3bf81151762 0x21c0d584970142 0x2dc36b80c10e2a 0x19c203dc03d121a))))) (q (q (q (q (w 0x72c0c98283199a 0x77c043807b044a 0x1a8c0d587a101e2 0x19c4130829d121a) (w 0x311a03dc74d0d46 0x1b43a6807b0966 0x2d8c004406d80f6 0x11f423f85ee80f7)) (q (w 0x524565871c81e3 0x45622c85a7192a 0x22fc194833f144d 0x5040438a5a82cb) (w 0x169c64a80f90292 0x2208ac1150dbe 0x10c3b541899626 0x29c3bc40438d66))) (q (q (w 0x6ec10d418d8dce 0x170c46f81970836 0xcc20ddc5c50bce 0x220ffc5e50c7e) (w 0x154400442078a8a 0x141c1ba812a8413 0xf3c3f6412b8a0a 0xe42b38a1e848f)) (q (w 0x41c044808b0fde 0xe4499802084cb 0x255c11982e684f3 0xbf45ed426584ca) (w 0x2b41218094853b 0x13a439580610fc2 0x1eac4bf84fd02c6 0x2dc42c0870b17b6)))) (q (q (q (w 0xe4008850714ea 0x2344ab84b104ca 0x175412e877d04ae 0xa74171409585ce) (w 0x26ac5ed429d9466 0xaee0f18a3309d2 0xe214ec1e30539 0x214046813d0b22)) (q (w 0xaec01e82e700c2 0x69c0e78b670f56 0x90c3658815079e 0x1f4414e809515ea) (w 0x22409ec1e304ca 0x41c2b7803884cb 0x78c13282df0116 0x99613e813d827a))) (q (q (w 0x2214ec9570011 0x10942a042bb970e 0x1b5a182c2631076 0x5e42d7433d822a) (w 0x20320bec17b02fa 0x35ac3d3435f97b2 0xf3e49380088773 0x22209cbaf0e55)) (q (w 0x95400443f587ea 0x96e12d800884ab 0x2220ec5410011 0x12b400444258a86) (w 0x98e13180088863 0x2223bc5270965 0x4c00444978a7a 0xfae1f580088027))))))))) (q (q (q (q (q (q (q (q (w 0x221f7c3ef0011 0xfe400443fb87f6 0x97e12f800887f3 0x22130c2610011) (w 0x149c2584499938a 0x12c64f58008895b 0x22259c9df0011 0x2aa40044509943e)) (q (w 0x14f643480088a73 0x2229fcaa50011 0x193400445419032 0x7e60fc80088a87) (w 0x222a2c6210011 0x190c0044551905a 0x15be53380088aa7 0x220b3c1670011))) (q (q (w 0x2fa400445819306 0x16b651880088b4f 0x222d7caab0011 0x2c0c004436786ce) (w 0x96612c80088b7b 0x222eccc170011 0x143c00446058ea6 0x184e65980088a1f)) (q (w 0x22310cccd0011 0x1db40044625955e 0x190e4fc80088c57 0x176a326c5271911) (w 0x20ec00445db8a4e 0x12e02580088cb3 0x22338c8b50011 0x28e4004467f9646)))) (q (q (q (w 0x1a8e42280088d13 0xe7224ac4950011 0x2d9c004439d8a4e 0x82e10580088d4b) (w 0x2213fc27f0011 0x149c01c42998532 0x4629380108073 0x22356c91b0011)) (q (w 0x149c32446b39512 0x76293801c8c93 0x222d0c5a10011 0x149c32f44a7894e) (w 0x1b263aa80088cbf 0x2215fc2bf0011 0x1364004410f821e 0x87e10f800889b3))) (q (q (w 0x22069c0d30011 0x279c00446cd9ae6 0x114622880088dbf 0x22249c5270925) (w 0xf5c00442138426 0x103e207800887af 0x22374cbcb0011 0x149c119411b8236)) (q (w 0x149e35e80088467 0x3502004c3050011 0x2e4c35b4305903e 0x229c158888e8d7b) (w 0x1bee0f988a48ddf 0x230237fc8550f21 0x5140a0805901ea 0xfd44ae47098292))))) (q (q (q (q (w 0x1d162bc84fc8e53 0x106408e8285013d 0xfe4219808f01aa 0x30c58f826302ce) (w 0x2adc3a28038811f 0x27e080827d0d9a 0x1fba06ac103165d 0x1044290411d887e)) (q (w 0xf4c2cc42858a46 0x10661e58a368823 0x30a42cccd3b0061 0x1de43b58767184e) (w 0x1834487845317a6 0x127c32b80390022 0x1d163b9843908f6 0x1d143a6c1630ecd))) (q (q (w 0x13f43b747458de2 0x358c00847538902 0x1d563b9886d0072 0x1de440e80010ed5) (w 0x158c2b08d631a76 0x1da43b880390022 0x5343be84210ee6 0x21ac378809f0e22)) (q (w 0x7323aac7670eaa 0x21b40eb81cd8a26 0xbc4179817507c6 0x1d9c60d82350162) (w 0x44306859d0ef2 0x1dc424f86570072 0x1bc421c87730e5e 0x1d4c26387550062)))) (q (q (q (w 0x1bc43a687450de2 0x1b4c68287788e8b 0x1df421c877310da 0x29cc008474d8ece) (w 0x138451d83cb0ed6 0xc741918779046a 0x12b43b381630e9a 0xc43be87450eea)) (q (w 0x1bc421c87730eaa 0xc7465a43238c92 0x2b1440e80108e8b 0x1dcc3bc8d610ed6) (w 0x12043b7847b0872 0x139c197474d8de2 0xc34292852305e6 0x13dc1968c3489cf))) (q (q (w 0x88c15b803d0b2a 0x8e40188d3b03c6 0x139c1148235047a 0x20743bc876b0796) (w 0x1cbc3b8877d08aa 0x2c21c87730ed2 0x1d9c240876f0906 0xf427f8774865b)) (q (w 0xc40f1822315ea 0x4227fc229046a 0x15844aa8765065a 0x195c328860d0aca) (w 0xcb637883230e9a 0x57438889150da5 0x1dbc1968149029e 0x247a0aec6f10902)))))) (q (q (q (q (q (w 0xcb60f184391a72 0x13fc5ee82f914a9 0xc40f18b71065a 0x1dc43bc83cb02b6) (w 0x192c49687690e5e 0x58c0088649093e 0x1d9c21c83230016 0x26f20aec6f102ba)) (q (w 0x1daa17cc385091a 0x4417c881d02ba 0x7c388415d8ee6 0x57601c815d05f3) (w 0xc8e00f83490ecd 0x1562196c0890849 0x58c38543498a8e 0x209c3d544ff8f56))) (q (q (w 0x319c0b58ce28b2b 0x1dfc0b186f28e9b 0xa3c135858c8ea7 0x1d761e8849c8eab) (w 0x93e148824f051d 0x1d8619e81691799 0x1db63d181630e05 0x169a1d4c47b0751)) (q (w 0x29ec44184a50a8e 0x150433f832b0eea 0x309c6b7467f8ee6 0x1de433f821f10da) (w 0x20e43b98489091a 0x127c327884b0c96 0x19fe3be832308f6 0x62432c80850b79)))) (q (q (q (w 0x1d223bdc7730cb3 0x1a5c01e89f503d2 0xe041c2876b0532 0xcac1b284170652) (w 0x1c4421b86df084a 0x143c08180830112 0x19c4239837501c6 0xa661fa87730646)) (q (w 0x332a1b2c773121e 0xc744e584390cfe 0x1dcc1fa829906ca 0x1bc40a582f88703) (w 0x358432b83ad0922 0x1b4c19184390ed6 0xc744e580a108a6 0x1dcc1fa829906ca))) (q (q (w 0x52e3bc83810eca 0x35a217cca191781 0x11b42de80a10186 0x1dcc24f8657075a) (w 0xa6423d84390646 0x40c3884365807a 0xd9424c80e3026a 0xeb44118273007a)) (q (w 0xc8c3b9849f0cae 0x52c14c847b0872 0x28ac10084ae8297 0x52c36f877b07ea) (w 0x52c04186de8403 0x1242c9844884e7 0xedc24f83c5009e 0x20fc318864b0762))))) (q (q (q (q (w 0xbe43b243658b8a 0xd9454b87490d9a 0xc8c3b4872f0ee2 0x284195829908f6) (w 0xdd410085410ed6 0x30c38880b90da6 0x52c36f82730932 0x80456384ae8403)) (q (w 0x150414c877b0ee6 0x24440f2414b8296 0xe441f380170c96 0x18a431d837f0632) (w 0x20841da8ab1004e 0x116419187690e5e 0xf2c279814b0016 0x192c4888d6083cb))) (q (q (w 0x52c19181e5125a 0x8061ff85c883cb 0x18820f2c1e50ef1 0xf2c387854707f6) (w 0x108c19187790efa 0xccc3ba853d09be 0x794195814b0016 0x4440e803883cb)) (q (w 0x70413682f484e7 0x2c460d867703f6 0x195c30683cb14e2 0xa666b0865112aa) (w 0x30e43bc87490ece 0x4401c82730ed6 0x1dc421c86490aca 0x4243b983230e5e)))) (q (q (q (w 0x3fc245427382ba 0x1dcc32480110072 0x576139831d02ba 0x9ce58b82a7061d) (w 0xbd62f9805d16c1 0xeac1a38bfb06d1 0x21403f81f5006e 0x2adc11088cd00ba)) (q (w 0x11dc0f1888b0eb6 0xde018810105ea 0x17540fa8577078d 0xdc0d3801103c6) (w 0xea43d340378062 0xac418542f98f32 0x76a1a3c4d50633 0x12fc3ec436583e6))) (q (q (w 0xe1c2824369898a 0x21ca1bfc4c3097e 0x33a4630819b0666 0x16043b987f31006) (w 0xc842d385ad0b8e 0x62c5ab84c1098a 0xf1c018818f0322 0xdfc3e384c3097e)) (q (w 0x1cc565803a8703 0x14c370872102e2 0x2e9c3608a15007a 0x34943f982470666) (w 0xf1c01882350512 0xf745ab84c3097e 0x1f1c1e58321064a 0x63c2e387fb06fe))))))) (q (q (q (q (q (q (w 0x164201dc18b0322 0xf1c4ea4073807a 0x2bca123c4c3097e 0x24145a887c10c6a) (w 0x2d5c3da873d096a 0x91c0c781910316 0xf1c01887f30666 0xdfc3e384c3097e)) (q (w 0x62c0c8818f0b8e 0x8d401d87731502 0x130c25f83c70062 0x63c0c8818b16ae) (w 0x1fec1bf87c70796 0x14c42887208077 0xc411a812b007a 0x2d5c26184bf078e))) (q (q (w 0xf2c0c781910316 0x432095c37f0f8e 0x91e27088a50b3a 0x141c4018c6103ae) (w 0x1dcc69287f30336 0x8d41c0803b0256 0x130c25f83c70062 0x63c0c8818b16ae)) (q (w 0xfec4a5403b8ff6 0x241201dc03b0cbe 0xb5c16e81491862 0x66c40185070d52) (w 0x92401887f3046a 0x1ab41e387731a4a 0xec01c867906d2 0x62c5ab84c3097e)))) (q (q (q (w 0xee3fd818f0322 0x1f1c01881051249 0x1724050819b0e42 0x23fc148828f14de) (w 0x157434e86930bfa 0x200c6308ce909c2 0x6440c785c716ae 0x1fec3f987730316)) (q (w 0x17342d380210492 0x252c1f0818b031e 0x12fc26280110b5a 0x4ae0c8803b0b82) (w 0x6044778a950ea9 0x23cc1b586030306 0x318c38081630632 0x1cf426084b505d2))) (q (q (w 0x171c3fb85690f6a 0x4ac3b9894b07c2 0x16b45ab8c611006 0x169c0c88ce90b82) (w 0xec2e684c50022 0x4ae0c5818f097e 0x4ac2c1846b02cd 0x173400885c11296)) (q (w 0x130c26281910076 0x4ae4b484268077 0x109a0c0c9b70619 0x10ac005418395ba) (w 0xf84050832b085a 0x63e1fa8a5a8317 0x21b20c8c03b0651 0xec4e642d78076))))) (q (q (q (q (w 0xc9601d890e8643 0x208a0c9c03b0325 0xec54d43298076 0xd8e01d836286d3) (w 0x2bea1b5c03b1335 0xec580437f8076 0xea601d89ca8703 0x157a1e2c03b0b79)) (q (w 0xec64543dd8076 0xffe01d8c7087cf 0x2fa20bc03b117d 0xec5d640bf8076) (w 0x112601d86c88847 0x207210fc03b043d 0xec06a446b8076 0x11b601d859681ab))) (q (q (w 0x19620b2c03b02c9 0x29c2e7403b8076 0x33c41880d088ef 0x2b431b448b872a) (w 0x107c3d744b58f5e 0x13062bf8424897f 0x9c2261c8b70321 0xd22190c3210142)) (q (w 0x56438b434989be 0xc240a482e9167a 0x1eec3cb82350162 0x1eb430984be898b) (w 0xc5418983111042 0xa4405087bf0f76 0x924477892d11fe 0x12fc30184c4897f)))) (q (q (q (w 0x443df87970562 0x219c3df44c58042 0x66c268866b0bfa 0xc5c18884c50f6e) (w 0x13cc01082490f2e 0x2612262c5670f62 0x219a26ac3170622 0x2b643d6450792c6)) (q (w 0xf421187ac8abf 0x21bc49682191042 0x75c0a4830f0c06 0xc445318b3d020a) (w 0x31222b3c2350626 0xe1c56c88e70872 0x12d426a87ad0f6e 0x23fc41c88d70476))) (q (q (w 0xc3c301860b125a 0xe42b3871702b2 0x1eec11a83130622 0x12d22b3c7bf0562) (w 0xc4c188823b0abe 0x13543db88ff125a 0x273c31b455f9072 0x2fcc10c828d007a)) (q (w 0x157c38b89af03ae 0x14d42ad82490872 0x1eec11a8315062e 0x1a1c47f886f0562) (w 0xd2c11987ac851b 0x50401e8149076e 0xc4c1888105028e 0x26d44e445358072)))))) (q (q (q (q (q (w 0x12d42af87ad0872 0x28429a87170476 0x14b44338291032a 0x212c26a87b7051a) (w 0x23bc49688ff1072 0xc2401c86030c0e 0x1efc158856705d2 0x1eec11a83130622)) (q (w 0x1d3c26287b90f2e 0x22941748672851b 0x18342ce85fd1a4e 0xc440cd8a7b0cd6) (w 0xac43dd8235062e 0x148443285588a6b 0x1a942c584df04ea 0x1cd43d98195032e))) (q (q (w 0x71c03c41978f76 0x1ae435289010386 0x14841e1806909be 0x17e401e89550a46) (w 0x8d414485070436 0x14340a484310f76 0x1d3c29a87b7079e 0xa3c1188d5e8387)) (q (w 0x179443788df0cf6 0x14342ee81970386 0x75c0f883cf03b6 0xb2400187350f66) (w 0x1edc15887bb046a 0xba43a787b90a6a 0x1b640e28c688007 0x10e406686a51202)))) (q (q (q (w 0x151c2ac855b09be 0xa3c0508249083a 0x52421882890526 0x14920cbc8df1096) (w 0x65435284df0936 0x21bc425867b032e 0x1b620e1c7bb0bca 0x9240708291019a)) (q (w 0x10e4310841d0316 0x18fc2ac855d0a8e 0x524218884b11be 0x1a403c86b8819b) (w 0x33433e85250786 0x74c26f8371039e 0xf403d86a5179e 0x70c10b8219032a))) (q (q (w 0xac43dd82350006 0x1efc29a87b70862 0xe0a487b90e9e 0x74c26f83710199) (w 0x65c0ca807b0d4a 0x8d400183090c0e 0x1edc21882b10f76 0x1ee43a787bf0a6a)) (q (w 0x151c25f841c8007 0x1a621887bf0ab2 0x9241e7857d0839 0x6545f9828f03ae) (w 0x212c03484df0d4a 0x180c303886f11de 0x1edc2188003061e 0x8d43df82b10a6a))))) (q (q (q (q (w 0x13143dc87bb0f2e 0x1352001c28d0e9e 0xc4441040698cca 0x15ac3d840cd8626) (w 0x10c403487b68317 0xc4c188818b0076 0x1ee43c087bb0e9e 0x1e042b2800302c2)) (q (w 0x15943c040698006 0x107a0e1c003032f 0x1ebc0e7c3150622 0x8c65d28640842f) (w 0xc4403487bf042e 0x3192034c7bb0626 0x1edc3d8828d8862 0x70c26a87b90ad6))) (q (q (w 0xc3c0874f02c2 0x190445480690f5a 0x107e2188b248613 0xfd41c3807506d5) (w 0x15ac35c87b100b2 0x135441c867b131e 0x73c3d7841f0f6e 0x70c18487b90f7e)) (q (w 0x1eec3a7828902c2 0x1a43d680030f02 0xdac5e98552839f 0x1ec420fc3f5070e) (w 0xc243dc84b50ad6 0x73c38b81610386 0xc3c080690f5a 0xe1c2a9836a8007)))) (q (q (q (w 0x1a63c0818b07ea 0x1a43668083176d 0x12bc25340698006 0x1a6034816183ce) (w 0x98c0e1c08b0a11 0x73e27980030d9a 0x10942a388850f7d 0x1edc18b83110112)) (q (w 0xfe403484390f76 0x15ac3d883f91366 0x1a60b081cf0f02 0x1efc53d8937042d) (w 0x1edc3dd83170622 0xe1c5c8406980d2 0x65c00180110072 0x29ea034c069095a))) (q (q (w 0xc443df81618cca 0x1eec3db83170626 0x31ea034c0690f5a 0x1bdc41083cb02c6) (w 0xc4c188847b0922 0x1c5c11884b4832f 0x1eec1898311006e 0xc5b880690422)) (q (w 0x208454e8d3a839f 0x1e5c0ac87bf0562 0xc440e7809f0e2e 0x440f187bb0626) (w 0x73e00185650f02 0xe1c49183031375 0x1e040f181cf0f5a 0xc2b280110072)))))))) (q (q (q (q (q (q (w 0x2dcc1348192839f 0x8c621881e304b2 0x9a608783fb1365 0x190431880cd0f5a) (w 0x1efc3d8803b042e 0x10c411887810ad6 0x79a001c0030f76 0x1a40e7800304fa)) (q (w 0x1a6218803a8007 0x2424066c43f0f7d 0xc5418983110796 0x1da20f3c7af039f) (w 0x1eb410bc0030036 0x73e3dd87af039e 0x40c38b886303f1 0xf2c3cb819708e6))) (q (q (w 0xc4c410892d0c96 0xc3b487bb0622 0x18aa0cbc1cf07ea 0xf0c19042318862) (w 0x192c24f430388f6 0x4d40fc883f0872 0x5641818389007a 0x11ec07181030e2e)) (q (w 0x1da43cb88b11366 0x1eb40e783f50006 0x65c3d685a1032e 0x65e0018769039e) (w 0x79c00180c50ed1 0x82c3b441cf8f76 0x1da426c81cf0006 0x5843db41cf8006)))) (q (q (q (w 0xc5c1898311039e 0x1eec0f387bb0f7e 0x58600187690416 0x5843c081970315) (w 0xf342278a3682c3 0x1b6418983110f7e 0x5bc35c814912b6 0x1da406380f50282)) (q (w 0x6c3d6418b8006 0x62e00187690316 0x33448483cb0f75 0x62c3d782170f5a) (w 0x62e18a83130622 0x6c3d684190f75 0x1e5c0b183130622 0x33606680030ed2))) (q (q (w 0x5842b2825d0f01 0x64a0cbc0030ed2 0x4145068bfd05fa 0x5842b280390f02) (w 0x65c14f82a5038a 0x1bdc06687af018e 0x33600187690316 0x62e00180cb0ed1)) (q (w 0x65e15182350f75 0x73e56c832911cd 0xc4c18888210f75 0xc3c1d0813683cf) (w 0xc320fcc60d075a 0x8a430686970732 0x222c1108635007a 0xc440d581e303ce))))) (q (q (q (q (w 0x33438b81590626 0x4400d87ad0f2e 0x5842b287810316 0x65a0b0c0030ed2) (w 0xa2c02986350142 0x1eb40b0874f0476 0x33438b81590036 0x1da43cb83130622)) (q (w 0x41c58440038006 0x1d04295870e819b 0x6420b0c3cb09c2 0x164c020418b8706) (w 0x65e07781348083 0xa5c3c841e78092 0x217c1538bf0842f 0x222c110803d0452))) (q (q (w 0x6ac108806d03c6 0x183403882728443 0x291432b803d0142 0x8440368d610a9a) (w 0x176a11dc3cb0356 0x85c11d84391a06 0xe4065822119a2 0x85e00d85650022)) (q (w 0xf2c11a848309cd 0x7467686f302b6 0x1e243988cf30ac2 0x255430180030aca) (w 0x321c09a85c5107e 0x15940978c6f19a2 0x85e10b80310036 0x212c46f857b0ab1)))) (q (q (q (w 0x54415788f88443 0xfdc062838084e7 0x210460e4287850e 0x288a0a8c1510aea) (w 0x54c5ae849f0a5a 0x2cfa145c2b50146 0xea2181c0390206 0xe44de848d07ee)) (q (w 0xc4623483a88613 0x10dc150832b0831 0x33b46798cd107ee 0xc241ba801d069a) (w 0xc241c380390606 0x6c2150c0110072 0x300a0d8c88b09d2 0xc4427e42c38586))) (q (q (w 0xa840088039070a 0xa8601c82a1133e 0xe427e857910b1 0x113c14543038542) (w 0x19243898cdd08f6 0x31406180b908e6 0xe467983f70106 0xa2e15083030aca)) (q (w 0x73600881cd0071 0x317a150cab5133d 0x75c4bd82e912be 0x1f5c3b543038516) (w 0x24a413b88c3032a 0x8d418182e305d2 0x9de3cc82a70516 0x13a44d58a330325)))))) (q (q (w 0x9dc3e6430383c6 0x2fd428b42778e32 0xfdc2c84309854e 0xa2c01c83090796) (w 0xe4211803104ee 0xe408380110606 0x9be137830e84ef 0xe7409b80a10621)) (q (w 0x17a42cf859b127a 0x27a410781e30516 0x29b2184c0390022 0x8740ca88b70196) (w 0x140c11a87270612 0xe410789e90322 0x78c018828b03ae 0x107c2770022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436942665992095992666984216200495312928797),(1,67),(2,1787965338231586822),(4,15168135282),(5,1753174),(8,1917043),(9,134704066871402),(10,86748065148955690476503062),(11,1585329197416046624),(13,1695927),(14,12483534963),(15,12215115830),(16,1917106),(21,14508844000472858901004305),(22,14631256171),(23,15704932439),(24,1425454),(27,69823362131476081516896302),(28,1785971),(29,124259512541298),(32,56826809237355473647852576067941384198),(33,7600878292668978028559),(37,995415378846400626),(52,1058472920723677298),(53,96217938993297),(54,127005874454574),(55,1277980),(56,747675611052908593),(57,66196436950044868392640544),(58,1058466322848489614),(59,15704997952),(61,1058472919313989746),(62,1053968771272007719),(64,12322843926036474355726),(71,968376734893424754),(74,8486344543255389225080),(77,7859258829188887683222),(79,118210050777247),(82,8043618171432042995739),(88,11806425149669892284448),(89,14462634693044667080710),(95,1067469673812541582),(101,1884343),(102,1058466321506164911),(105,1058466318552809536),(106,1040451924875534486),(109,7969808679346279465096),(110,119857371570209),(111,15237537589268316872726),(116,8043618172539943247899),(117,1916979),(118,10604183585),(120,14315123812294747291714),(121,222849156487367541195838406662),(133,128655343976476),(134,130568453148416927244681254),(135,129208119681138),(138,83567246057496),(139,26297162157928485549760526),(140,463043376060961994285355622414),(141,8671005660764881961024),(142,119852807954519),(143,91281500151093737711550502),(144,106397794961000157212311566),(148,8117346603139205382289),(149,36573843362474465589395478),(150,1035945575932575886),(156,101250895091998261088796686),(157,581900130225930512271197724686),(158,129205167054968),(165,986406528108871734),(168,23878683284364725808521241),(170,6936818032816577257612),(171,10604380193),(173,2292159901028704567934449036312607),(174,119309226369078),(175,98416962257038),(176,299616250293804026918689431584),(178,7933054828629254725777),(179,103366643630194),(186,11806735945873540644896),(190,247723820377620494),(192,11806699912678475268128),(193,26599578134329821577338902),(194,14905419600110310195234),(196,1017933926738837618),(197,1058462474557808840),(198,819738702582046743),(199,986406526431477874),(200,14228750536),(201,12081004712),(203,10551947455322220773387),(207,129206509478058),(208,31435871731116696058249230),(209,788217906391629969),(210,120409074057373),(214,14362288217),(215,8486470661088459538544),(216,8671005645374336917646),(218,8043600154838469697559),(219,71946493676246668789299004826024402958),(220,222109201236019),(221,86743637538542289527496718),(222,239478555724302879372056982676053456799775627191435274),(223,8634062630275668721692),(225,932342989803372650),(228,824246153520562329),(230,13758709875),(231,1040453024387555530),(232,57128054056024804384047118),(233,127008761127078),(236,100615985537169),(237,10994736881380184383498),(238,34155401386890355515187232),(242,71032472395981558443851799),(243,10551947481160811274251),(244,1053944579131490446),(245,15705260065),(246,1396207697397170198),(250,124807254859944),(251,47688082817545139010342545629609435162),(252,1072108970650359255324858507286),(254,8523229028602338467990),(255,412439344547089440561368749610893110755334),(256,103366958025213128301256783),(257,1035945575932575759),(258,1058472916629209118),(259,124258908258418),(260,16443154546),(261,102816619053134),(262,2398324453952106733582),(263,2631780609995119164841168083349861212782731296),(265,1022437526366052466),(267,6863013017375828336666),(271,1058472920589369458),(272,127243907144476693860114454),(279,837753097937174585),(280,1058472920723415154),(281,113811467223155),(283,34155548816712912097910798),(285,4685689757392588285773312944234522),(290,279794095952431733781381193750),(291,20106906193156853304402915175497547814),(295,767611684168065468537604784168),(296,849263441162063704976221536281),(297,113254932553775),(298,100617462112370),(300,124257364779122),(301,12148170866),(303,102816619585650),(304,12282388594),(305,12550824050),(306,12550791288),(308,1058472920723611762),(311,19647110820272603014627342),(312,3394561215127013769238),(313,195614173281012359341489201174),(315,64986662598216699680858144),(316,127008224460978),(317,1917111),(318,1917115),(319,842273745968218226),(320,4169432585602509176864),(322,61146921975065661993044060364001869858),(323,8080642291466648273050),(325,14429347855),(326,71032915284523648158122098),(331,102816619552880),(332,18777373899323627469310950961469194268),(333,1585333595462623264),(334,102815746965618),(336,8744743097468047548587),(337,1072111387911702669827462397966),(349,1035946125620854898),(350,2271889873847502041422045460684834),(351,842273747042017394),(352,101717040857255),(353,569514684466311547505743290383),(354,11806208971939372072977),(355,64473683330876377718920003313610309666),(363,119311441690777),(365,4317051573089216389171),(378,8523413693229088161951),(380,8154388662789085593614),(384,119857237172288),(385,1058448728514576526),(386,11142617126028152455182),(392,8154447287109207810198),(396,11806461178467179749408),(397,14794739153262386675778),(399,50033617788953),(401,12214255649),(402,14832853192),(403,8043708259925788049435),(406,134154512719986),(407,32947139713123221101887532),(408,465523393786755840861655188370248951742470),(410,8080642292014457733263),(411,15705260096),(412,12027664488512367419398),(413,119857237327965),(414,10200817688),(419,36573400636101000828477472),(420,1693488165703065656),(421,463043377573595008880301309966),(422,10604478497),(426,1945617168411000880),(427,842269348189184030),(431,128658296356969),(433,986402131404865678),(434,10994750418568285085706),(435,1049459124130234482),(436,14832697501),(437,120410617757896),(438,15436406921),(439,34155548960833047976206358),(440,1908873),(441,4464634533977860276256),(443,123615100291544634567647238),(445,12322906976431257542670),(446,113261912137782),(447,120410617741466),(452,1058466322915647630),(453,1035945575864393792),(454,60149335686491133622616095),(455,1589895470011703334),(457,13245271208861257801798),(463,113813212414094),(465,71032878224385271357874344),(466,34155069322960886986620942),(468,995413729243398294),(469,6457076583911337951382),(470,3547423),(476,13208904651217364893760),(480,1540347076943732806),(482,986406526230118514),(483,1062978719843836079),(484,510079051633395754579089604622),(487,1062978720179241074),(491,124257364795506),(492,63173938059685388611739663),(494,8523373161384681005198),(495,995409330659524750),(497,411078048925822023393198867443441444667426),(498,1022573837773095336522956595222),(499,4482848325663525781442146834940040),(501,118211795902578),(503,120410819158130),(505,1040455772025569327),(506,120410953375858),(508,14430134386),(509,14698569842),(511,98967926169768),(515,121510733004833),(517,2028471240184721324206693374050310),(519,15168397426),(520,2292159898610926715681485860773922),(521,86871619870750),(523,116562259992721),(524,4169360520861243195424),(525,11437373169657520111647),(526,134155586650226),(527,1058466323385409650),(529,1058466322848104590),(530,134154512908402),(536,129208120270962),(546,12618117929805699014681),(548,71032288036674493754171456),(550,269902968788146322503121567778),(552,968391028141899890),(554,14564376781),(555,8486322008206566809616),(565,1058466323519627468),(566,7933018773990558343304),(568,66196436616743308373516302),(571,11437526309087280939033),(579,247616118703174372530829410332),(581,25577393817150391245302906748612852971103158616070),(583,100616052662426),(585,115462613713011),(586,1053945128820097138),(587,124808731189362),(588,986406529451376754),(595,124259243876466),(596,12987543773460409483296),(597,194621209395299),(598,15436898419),(599,15705358563),(600,1017933926604423282),(601,842273746773524594),(603,986403777719517217),(606,34456821090474779031453702),(608,995410979054829682),(609,1040455772965273766),(612,100066161795102),(613,31133086873890827478319136),(615,36573843430029008950460454),(617,819742001720664094),(619,1292595221636964384),(620,1040449723704721522),(622,86868935319585),(626,103366957998188231465033759),(628,1058448728514699406),(629,102266795671609),(630,13282196222757367775272),(632,12618117938602933084182),(634,589388002770738417019819339684221330645021),(635,4169360520860974448654),(636,128655343878160),(637,1540278906014588953),(638,120960977658043),(639,10469965857),(640,113811198836895),(644,945869733147590762),(647,120960977428594),(648,12322934004626561294410),(651,12214730809),(652,36574175471417937340137497),(653,127008761372879),(659,8671010163818981802098),(660,117570471175457090184601610),(663,93696068076206599713513494),(665,8486430098996811202592),(667,130869429999517199419834399),(668,124259244089458),(669,963870386419859479),(670,1058473471284658290),(671,1062978720179503218),(672,986407080079966322),(673,16376414322),(674,120410080764018),(678,3246987262537337356302),(679,7932928700348474990728),(680,972895730905194610),(682,111225640025567413313937456),(683,8043744286519219970071),(694,1837531327244222522),(695,120960977182834),(696,34155991687204313848086545),(698,86441110935733452277014553),(706,1751936541212622854),(707,36573843362457421347078166),(708,1769950939722104838),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,14942159963120948469775),(712,66196436950010233708871694),(713,1842008533760032774),(714,9664659489),(716,96722736381093845670412320),(717,3514655),(718,3547439),(722,69520835370989574557130784),(724,64987511112381206024683534),(725,3318037),(727,124256962101362),(728,927828392173494287),(730,3449113),(731,3514649),(732,3547417),(733,14206428078128464511811598),(735,36574175471417386913234969),(741,14499591230488700059682),(744,14499591248083033849922),(745,1783488131715776570),(746,12617998506),(747,10884029392041627942946),(748,1058466321506164850),(749,117660227362905),(752,15237276345301798739990),(753,1288059732078305294),(755,3481903),(757,34155991687194967395319822),(758,1292580927314640918),(759,14315123807345938333762),(760,34456821090472030252384262),(762,2892087),(763,1917146),(766,3547447),(767,931000430673260010152024014902),(768,11806208973589243494429),(770,1058472918307479666),(774,3547457),(775,299615645461855750389538013198),(776,123617129618052973334986786),(778,120960977551519),(779,3252579),(780,14942313105852063088706),(781,15052993570294320398402),(782,120410416210079),(784,1099007517198532722),(785,36574175471417386980343833),(786,124259243843698),(789,124259512279154),(790,10551893430268634284049),(792,3481935),(793,3514703),(796,1035941171509780551),(798,846820507706706249576388157522),(799,3449175),(801,118211795632242),(803,827043686533867342118183862342),(804,102266796138550),(806,102265185525790),(809,3394597274163891191830),(810,1053945129088696474),(813,1445717610041311280),(814,837753099548024890),(817,7261672152790878712977948169396254),(819,4169432583401271197713),(823,297137347494716231541116469282),(826,1801504180029521972),(827,34155991723241357808361504),(832,846820506821127387566534443087),(836,1042382087290659613793833115686),(837,4665484102188652763256395961466894),(838,87421509361679),(839,102260017848378),(840,24181431311140196295327758),(842,500915750973232424705161973518060919259202),(847,8634058125577939419334),(848,31133086873890275574669337),(849,118761685508210),(850,1058473471284396146),(851,299615645461891771489036132384),(853,13872496542763753201751),(855,14508844018487257410486286),(856,16926990841650492131713038),(857,990912329042026610),(862,100065222270992),(863,1585333595127021600),(870,1058448728514576498),(872,1040450275608486038),(878,129206173704365),(879,986407080079573106),(882,55497419007054343473973257905663180870),(884,100616455315570),(887,981886985562497081),(893,91277921235013572783104045),(895,102265051283517),(900,113810125013025),(910,119859250921505),(914,13577839579421807050800),(916,8634062633025789968498),(918,54103894832584708849975328),(924,127005942538415),(928,34155954829757059821068320),(930,14564303000),(933,127008023109787),(934,119859250855969),(936,463043376061025054576750100511),(937,102265050841121),(939,87971601817753),(940,1058459725644046478),(941,1058448728716075162),(942,1585329197416120397),(943,128657491673142),(944,10470228001),(945,36574175493948582075613232),(950,126454307012641),(962,963872582959571002),(965,986375740105891982),(992,71946493708433412669367604883407241247),(997,711652308370792478),(1001,279794095989347741577211330592),(1005,7932924208287813410846),(1010,299615645461887276137289482254),(1012,8043618185727237677083),(1018,11806970149549589790752),(1026,827014072463315075702471385119),(1031,711654510548230177),(1037,819740898450939932),(1042,124523824041323385426673696),(1044,96718529974000387191210001),(1045,8671005662968670707854),(1047,36574175493948582075686982),(1050,11142342353119804121105),(1052,3383655),(1054,1058459725644292241),(1055,3383583),(1056,2629919),(1057,19647258430245742634549270),(1060,19647258394225192691089440),(1061,3449209),(1062,126454038577241),(1063,8486186887577791701081),(1065,10201464921),(1067,96768164479022),(1069,119859250970657),(1071,19647110820264355939172366),(1072,2941215),(1075,11437526296992653131814),(1077,100065759207481),(1079,3383599),(1082,207264116572192),(1084,4464634531778367258656),(1086,10671595673),(1088,1589806406348177440),(1091,2892063),(1095,14631256184),(1096,12483166299),(1097,119859250970654),(1098,26296202859679909463449626),(1099,14631256176),(1100,14630649915),(1102,126458468450406),(1103,126453501706321),(1104,103366643802285),(1105,33853022344527157685223464),(1106,11142297321521979711530),(1107,119859251167286),(1109,14508844018487257410519054),(1111,83567246254135),(1112,1058466873409683663),(1115,127008761258150),(1120,10470162465),(1121,19647258394216945615552526),(1127,102816283877533),(1130,1002758937318736161087940681743),(1131,3514721),(1135,3449143),(1136,157786093256736),(1142,34154552733070276633559054),(1143,3383607),(1145,36574286084320138514333728),(1146,11843201539279130247199),(1147,19647073926779507122053142),(1148,195611453197918226425913270294),(1150,26599578080272879938953242),(1151,3383639),(1152,8560329705972183711912),(1153,2547999),(1156,26599578134329822517215302),(1157,391856603189739542),(1160,117659958714422),(1162,120407261962393),(1163,102815075917977),(1167,3394597262067920928800),(1168,120411020517526),(1169,1062978718233223343),(1170,932341340804694166),(1172,19647258394225192422604814),(1173,120410952958111),(1174,3383631),(1178,968388282987126926),(1181,15705260218),(1185,86871888109601),(1187,13208413754460270542886),(1188,19647110820264355939139598),(1190,14508844000472858901004302),(1191,14430150809),(1193,102816686727321),(1194,3481969),(1196,716158662750707862),(1197,968361341596418201),(1198,1053962723422486682),(1199,103366643867802),(1200,8486484158686758821927),(1202,155185874911461141000776386106220859359255),(1210,13872496542212319518776),(1211,6862832853051513225232),(1212,1693419988129865753),(1213,19647258394225192691040270),(1214,7626485626920758319577906935300162),(1216,13872496542762075086873),(1218,13208332681418425950255),(1219,1400676665629884454),(1220,1058466322848465038),(1223,13577348635934461386769),(1224,13872496541113814548536),(1231,120410953302203),(1233,127000640020519),(1235,19647258430258388293386262),(1236,120960977617083),(1239,986391134678106271),(1240,87421577265242),(1241,1058466323049865370),(1243,95667175825457),(1244,9664077871),(1245,129207382008015),(1246,14765744330),(1247,129207784661197),(1248,10201014327),(1249,972895730905194646),(1251,3449191),(1252,1044962121573064870),(1255,120410952949902),(1259,1035928531555958934),(1261,113260301500449),(1265,1585329197147226129),(1266,4169450606598893985824),(1268,129207314784410),(1270,1058466322915647686),(1271,1585317652208025625),(1272,118211594494102),(1273,6715263390866586460175),(1274,7600878300365559554063),(1278,102816619479190),(1280,120410617782426),(1282,13825605713),(1285,16926990841650492131688462),(1287,4169378540207890579470),(1289,3247018814125625311254),(1292,10551803340134145040406),(1293,122105197422654854925770786),(1294,1040449725517127830),(1296,36573843362462369485094944),(1297,1589801458478759958),(1298,129207784562893),(1303,26296534923593984359268377),(1305,102816485294234),(1309,4169432583403485921312),(1312,1058442131310518414),(1313,4169450606598625550368),(1314,3246987262537337356310),(1315,1657386792527921231),(1316,13872496542763753201720),(1317,10551785325185745502233),(1318,1585333594590093344),(1322,819754099772031030),(1325,120410617389210),(1332,126454441230369),(1333,4169450606598021529670),(1334,1035927977369919527),(1335,11437373169657520209951),(1336,13577312604387052888111),(1338,120409073991837),(1339,10551929453568162258970),(1340,289712427268365160154757873716),(1341,13208413754460270772294),(1342,66196141802109452939427862),(1345,13097638680886774136866),(1346,2373324208112046637570627813646370),(1347,118761685926043),(1349,34155991687204313848217632),(1351,3394597262067920928797),(1352,827042477460455760500823244872),(1353,96722588789153246367678496),(1355,10551893420373096783894),(1359,1441187618913443865),(1360,118761685827735),(1369,3813882065134531181969828853543102339344777250),(1370,130305953980587),(1371,1058449279075868826),(1373,120960977617053),(1375,118761685434439),(1376,176477790994464),(1380,1103503417291456666),(1381,102815075917981),(1383,120407194804366),(1384,986403779665871002),(1386,1058470170803519662),(1387,1103511116020621519),(1388,127008090284239),(1389,1062970472500002995),(1392,129207784661199),(1393,1044962122311000233),(1394,34155069282443334821085215),(1395,123616834470152191827386402),(1396,8670987648019868377263),(1397,10551929453568162258958),(1398,11806208973589243486237),(1402,1040428282691272873),(1406,571996609764109550677863374870),(1415,1035946125889749142),(1416,1035948325248549014),(1419,1040432681274695830),(1420,981851246267523162),(1423,118210050654367),(1427,1058470171944542378),(1428,11031603344631304355874),(1430,1040450275608436886),(1432,120410684514446),(1434,120410080534685),(1441,129207784546474),(1442,12617969311018801094687),(1443,26296202859679909463449614),(1444,1504264403250921486),(1446,34155991790799201449361446),(1447,927828388952268815),(1450,968370137823649937),(1451,98967590600768),(1452,102815008759950),(1454,4464634533977927385120),(1455,120410080772283),(1456,1040455773099507878),(1458,7600743172038122463310),(1462,10588822942266880737311),(1464,12550774954),(1465,129207784399021),(1466,129207784300717),(1469,102264782659642),(1471,119856968712281),(1472,981886983817895994),(1474,118208238706845),(1477,13825089600),(1482,981886980864598043),(1483,13577348635934797389872),(1485,65289410557456870878118033),(1488,15638143161),(1491,255041945181199821217651351566),(1492,10201276503),(1493,71032915316044996990574763),(1497,14362542169),(1498,963883580156223566),(1505,927820692370874383),(1508,100616052662429),(1514,824246703410593945),(1515,8707921672960638042284),(1518,129205234262191),(1526,120410080764061),(1529,11142342363015744405542),(1530,118210050850999),(1532,4464580488031405129753),(1534,102816485359770),(1537,8486430115490425069607),(1540,15704998003),(1541,10551803340134145040398),(1543,69518842685763405895426071),(1544,1035927977906790439),(1549,11806425149670160719904),(1552,23878056036510077672480790),(1553,2398328957001978265617),(1555,12215058489),(1556,34155548960842945191600160),(1562,15052993575241854238749),(1563,34155401386880458299793430),(1569,747805852612901954708832616486),(1570,14351922710003631538191),(1571,127008761110703),(1573,26296534905579585715617823),(1574,66498483964537087903039633),(1576,8117382631936224346265),(1577,13873000948669052624951),(1578,85769423691809),(1579,13872496536164938293303),(1580,15705260144),(1581,13208332681419566997542),(1583,927841584031473721),(1586,8670987648569691291822),(1587,14631256128),(1590,119857371365409),(1591,12483190848),(1596,128656686399566),(1598,409871548636438542),(1599,15704998008),(1600,128655343992862),(1601,15705260152),(1602,128655344189494),(1603,7600896314764337471503),(1608,10604445729),(1611,119859250921496),(1614,98967590600816),(1619,1035894442332856384),(1620,1585380328733376544),(1621,85772108431393),(1622,15704998000),(1623,128658297012326),(1627,1040449725315760209),(1629,34155401386895302713409567),(1631,119860593377358),(1632,968390482211307670),(1634,117657945636953),(1636,120408805474463),(1640,113262180851790),(1641,1058466322848006215),(1643,102264246001680),(1646,102264782872600),(1648,128655343943704),(1649,119859250855952),(1653,1058466322848464911),(1654,12483190896),(1656,14362214489),(1657,12483231859),(1659,117660227149882),(1660,119854821253149),(1661,128653464518689),(1662,128653061865505),(1663,13208765039629923311714),(1671,2398346975798534291481),(1672,102815008759953),(1674,788217356233130129),(1675,116010759012502),(1676,12282355879),(1678,3394556734618204373009),(1679,8670956116771672571968),(1681,119860592590929),(1683,11806425149670160793647),(1684,16926990787607296603275286),(1687,113260301525022),(1688,10469900321),(1691,1058456975590146147),(1693,96722736381154319414001696),(1694,824258249557745814),(1695,26297162157915291007500302),(1697,819738700904136727),(1699,34155991687204313848209440),(1700,113261912113209),(1702,127558852329543),(1704,86744892178370621763682336),(1707,279798327561762288056119066655),(1710,1585329197415661585),(1712,1585329197147611168),(1714,8296213649545309759541139105619982),(1723,1072087206259336866963938205728),(1728,14698496157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd421182f909f9 0xc24107826e8613 0x75c0f180310072 0x267c008828b04ee) (w 0xe421182a10072 0xfe4219420f8022 0x10dc19f82ba84df 0x9cc3d3427787f2)) (q (w 0xa861c3849884e7 0xe8a04dc3ed0135 0x8c25e4187830e 0x29dc57582950836) (w 0xc2600183ad0bfa 0x3572189ca2313dd 0x29e218ac16b1102 0xc5e001847f08fa))) (q (q (w 0xedc23184671a7d 0x107209cc0530272 0x8421886a50692 0xa441498249032a) (w 0xf12190c8df1096 0xca62fb80210112 0x10c436f89bf043d 0x64410f8b2c8693)) (q (w 0x7545d080d88703 0x2f5c0c9814915c6 0xcac44b8bab0832 0x10dc65f825b00fe) (w 0xfe42538625040e 0x1d1421c8375063a 0x14fc1c18b4304de 0x14e41c083490a26)))) (q (q (q (w 0x311203fc3290862 0x5bc0a240d98006 0x4dc46a813283ab 0x118424f426f8006) (w 0x15242a588a2863b 0x82610486208653 0x5e40bf8c5b0e7d 0xf407183028693)) (q (w 0xc4a1c0caeb14ee 0xc4e3bc86e7031a 0xe6614889030265 0x32b21cec47b0535) (w 0xe86008802104be 0x1fc12f829713ad 0x6c03f81af018a 0x41c14341af818a))) (q (q (w 0x6bc01c8ced052e 0x83c17241af8036 0x1b9c17c815105d2 0x2e4393834d00ca) (w 0xc4401887cd0186 0x1d6c52d849306ea 0x41c4cf84fd13d2 0xa2c01c81af0ef2)) (q (w 0x1422032c03907ee 0x1940a8c3f909e6 0xc45368272841f 0x2e4393875b0dce) (w 0xaec05080c30106 0x81c218820f0f9a 0x6bc3bc806507f2 0x19662c803904c6))))) (q (q (q (q (w 0x1c9a103c4dd0f4d 0xdaa0a7c707029e 0x41c676420f870a 0x1594087802084bf) (w 0x9ce08387910112 0x224041821113ad 0xe1c31687cc850f 0x88c52086dd0d8e)) (q (w 0x180c41f8c0b007a 0x7140c98aed03be 0xa7c15282a70506 0xa1c01841df8f4e) (w 0x18ac257842503be 0x22c044808301c6 0x1c1c08387910e4e 0x3f408187a7101e))) (q (q (w 0xe220efc10719da 0x12bc23588b1074e 0x20c0c486df0576 0x102111c08b0112) (w 0x1f3431c8049009e 0x192c40a839d1162 0x170c41f80210c7e 0x88c3ee80ad14ee)) (q (w 0x38c22c8743007a 0x40c393808b0112 0xc12f81df0ef2 0x22c427887cc8083) (w 0xdaa111c0ad073a 0x1f7415d8277070e 0x192c01088150446 0x4d42e1883f0c7e)))) (q (q (q (w 0x22404180e30082 0x201c08187270116 0x53c12f81df0ef2 0x10613980fd0206) (w 0x11ec40a885316b9 0x20e3738815056a 0x151c04181530e4d 0x2e404286e7084a)) (q (w 0x10423983c50186 0x1bfc0c0408387f6 0x296a0b6c17102da 0xa6a0efc3fb0082) (w 0x1c1c0a78a19110e 0x104239847b03be 0x2b440a879107f6 0x53e04187dd0e4e))) (q (q (w 0x1e9c1a38a5b0dfd 0x11cc23d88150ef2 0x20c3ee83fb0082 0x296c65540838ef2) (w 0x53c1fd8041122a 0x1de414480830292 0x32c21880208107 0x20e04182610c56)) (q (w 0x20c1318ac90849 0x20e1fd804108e6 0xea4239414f99da 0x23402080851402) (w 0xe7429b865683bf 0x27c440a85170fba 0x1e9c3bc837f096e 0x8cc04142238e4e)))))) (q (q (q (q (q (w 0x15e455b425f8082 0x5c428b831284e7 0x11ec12482230282 0x296c38387a702c6) (w 0x9cc0188d1d0d8e 0x296c38387a702c6 0x1f344ae81df0fba 0x11e423d837504be)) (q (w 0x2340a789a904ba 0x2b420a7c041010a 0xa920efc14f0082 0xd1c3bc80cb0352) (w 0x1f74043814f102a 0x23ca111c2e907ee 0x20546788329056e 0x3641a5822b1436))) (q (q (w 0x26ec30c85ef0f9a 0x88c23d8483090a 0xba43838c9d0366 0xb840d28bfd03c2) (w 0xc43fc874305ce 0xfdc3d3814f0eb6 0x77c1f88191069e 0x20c13e804113d2)) (q (w 0x69469840418006 0x27b2020c14f0082 0x33b20a7c423071a 0x2052020c0830082) (w 0x1e9c19d81630536 0x225a041c0410e0e 0x256404141b38082 0x1f341bd880c8107)))) (q (q (q (w 0x77c366889083bf 0x34540a3803d140a 0x2d402087eb124a 0x18c5ac41df925a) (w 0x88e02088971a22 0x59c38482e90301 0x1e9c02c81b3016a 0x5240b641818c1a)) (q (w 0x88c0c08b59027e 0x192c05a87a703be 0xe20b6c6570c1a 0x5b404141818082) (w 0x4fa041c7dd016a 0x20a0b6c17100b2 0x27c44840838302 0x77e04180410fd6))) (q (q (w 0xe435142238446 0x256c19d422b8082 0xb1430588d7093e 0x8ac21c851702d6) (w 0xc4111816d0d8e 0x1e9c020808303be 0x2fd437f4083816a 0x1e9c21c80d7151e)) (q (w 0x35e020833b0e0e 0x35e06b86d10195 0x2a3c174895f0dfd 0xcec38387a719e2) (w 0x24944db80d70082 0x123c0b880b50f4e 0x225a06bc0830392 0x51c06b8063052e))))) (q (q (q (q (w 0x104041848f02e2 0x40444b4083816a 0x1ba2041c0830082 0x30c03f40d78356) (w 0xcec655849e8393 0x88e0b781a283bf 0x77a115c0411131 0x104032425f998a)) (q (w 0x9fa139c22b0f22 0x40402080c10072 0x1e9a13bc22b0f22 0x97c32b860d153e) (w 0x98c0b382e9119e 0x9cc13b87790072 0x40404186e70082 0x11da041c22b0f22))) (q (q (w 0x22c13c41678336 0x127c13583168457 0xd44425864b0ab6 0x291444a85c3107e) (w 0x97e0568a7711fa 0x1fe43d3851702b2 0xc5a13bc8150ef2 0x157424f826b06b2)) (q (w 0x20fc425864b0ab6 0x4cc52283990b86 0x196032889684f3 0x164a002c0030009) (w 0xc34a42838006 0xa5e0018486850f 0x17ba152c0030635 0xc30d42c58006)))) (q (q (q (w 0xc4600185d085f3 0x1622189c0030b09 0xc1bb43178006 0xca6001897c8637) (w 0x163a19dc0031565 0xc29443478006 0xcbe001832e8697 0x3ca1a8c0031869)) (q (w 0xc2f840f38006 0x6de00181b686ef 0x35921bdc0030815 0xc0de43858006) (w 0x56e001815a837b 0x13d21c6c00312c9 0xc3e043a38006 0xea60018410874f))) (q (q (w 0x20fbc00303ed 0xc07840018006 0xe001848a81e3 0x192c0678113093d) (w 0x292c2e1883f0b6a 0x56415780a31a1e 0xc411482248227 0x29608480a4876f)) (q (w 0x1362074c12f01d1 0x11043504109818a 0x2b42f68a76879b 0x2bac1e188e087db) (w 0xfbc1b5414f829e 0xfc61fa847287df 0x25d4162c3130589 0x10462a388f28817))))))) (q (q (q (q (q (q (w 0x1066158852f0ab5 0xd6c003847f06f5 0x344067849f0946 0x8c2fd85b711ae) (w 0x54c35882910732 0x3bc001435b8146 0x178c24f84a3000e 0x166c46b80d10266)) (q (w 0xe05181530b6e 0x103404b85ab0371 0x1e1358153019e 0x11fc1ac840b06ed) (w 0x127c25180ef001a 0x20fc32b81330bc6 0x9ac00385b30b72 0x17ec4bc855d0526))) (q (q (w 0x28c1ad80030d36 0x1b6a001c44f02a6 0x1aea003c7d1056a 0x752006c05700ba) (w 0xf2c2384097816a 0x6e6050829482a7 0x19ba06ac0c301a9 0xc3c6b0826d06ba)) (q (w 0x756301864b061a 0xa3a0fec1fd162d 0xcbc523426b832a 0xa3e11e823909da) (w 0x3c1a9831301e1 0x79c22f83b10766 0x2ce18b80b2801f 0x187a078c3470309)))) (q (q (q (w 0x2e436f41e7862e 0xd661a1819086a7 0xffa196c3f90659 0x89611282270396) (w 0xd341fb80fd096d 0x89e20b83bc81fb 0x536379814d0e25 0xaea1adc3eb085d)) (q (w 0x740c742bb8172 0x324438e876101f2 0xec60a4892a86f7 0xaec02c875902c9) (w 0x1fc1d885f70e9a 0x5961bd80bd08a2 0x59400e85650ea5 0x15940a68c6e82cb))) (q (q (w 0x3f442d414d803a 0xbdc09140fd82ca 0xbec0aa409d813a 0x324407e81490066) (w 0xf9a019c157069a 0x64c00c854f0396 0x2e404c809d024a 0x324407e814901f6)) (q (w 0x2760198157069a 0x6440c982570135 0x2e404c8b9b0032 0xd416b846d01f6) (w 0xd340ab8033013a 0xce07e81491922 0x3f40198149163d 0xd60b78b848067))))) (q (q (q (q (w 0x1c1204dc2af0525 0x33ec67e81630eae 0xc204ec1490f4a 0xa1c00b40fb8a02) (w 0x48e050807e81fb 0x4961ca8409052d 0xd841ca82a50ce9 0x26042ae80930122)) (q (w 0x33c06884a3093e 0x23bc2db88d70d26 0x4412482910bf6 0x24622782b50042) (w 0xc2049c4e90061 0x37c32540cf952e 0xc32068c9ef06e6 0xe3450940df85da))) (q (q (w 0x58e190864e82ab 0x1a4c2fe85e10521 0x21041c041658d3a 0xc20e5c0311a76) (w 0xe0406742578606 0x18fc20c8426819f 0x6f2143c84b11be 0x6f62db859b0c06)) (q (w 0x4da14bc0ab0625 0x89458b42a5875a 0x61e1208186844b 0x79605681e50ed5) (w 0x90600b829b0fa1 0x198217bcb6d15d5 0x892141c4ab0506 0xbe20fec1ab03fa)))) (q (q (q (w 0x1fc0054225888e 0x7f217dc0a1015a 0x345c2d44303818a 0x6ac181803d018a) (w 0xc0e1a5858a818b 0xc3621c8ad919ed 0x14921b0c2a70e71 0xc20eac3cb03aa)) (q (w 0x10c4623437383fa 0x118422e869086f7 0xdec0188c8702b6 0x1e2439883cb1276) (w 0xc21c0c56b025e 0xe0465f439586f6 0x24ec57283948703 0xe061c087c30f0e))) (q (q (w 0x4cc00b800f1ac1 0xc842e1864f0c5e 0x1d9427583cb05f6 0xe43c487310f2a) (w 0xe444b83810ad6 0xb3c099400f997e 0xc8430385c30632 0x1fbc3b782b105f6)) (q (w 0xe41c0800f0f0e 0xe0600d800f912e 0xc8413c864f0639 0x1d94275830d05f6) (w 0xe0400787890f2a 0xc6213cc56b0072 0xc840998607059e 0x2c08e831d9aa2)))))) (q (q (q (q (q (w 0x1e1c21882fb0a36 0x24ec3f782b10fd6 0x3c1c082790ede 0x7a2007cc670072) (w 0x7a213cc1ab007a 0x56400741e98356 0x75c28a83ce801f 0x6540d48bf30326)) (q (w 0x111436b43818c0a 0x3e0078c66872b 0x7e21b0c361061d 0x8f4183858b052e) (w 0x6ac062800b06c2 0x56c32b80310c1a 0xbcc1788111002e 0x7437980e50796))) (q (q (w 0x1e243988791042e 0x446b86be818b 0x31454980018c16 0x13cc22c801d0de6) (w 0x1e0c1e587950f12 0xf2c00040c58f22 0x195c02782a48003 0x39400b834b0626)) (q (w 0x112c1a841118222 0x8920fcc271148a 0x1a442a683790896 0x4440fc834b0092) (w 0xbc411e8ae70b16 0x44618c830f05e6 0x13ac00e86f30002 0x3c22c80c50eca)))) (q (q (q (w 0x1e54398878909e6 0x3163c887830796 0x3a0eac67b03a9 0x159406241f98082) (w 0xdd431a8b48818b 0x321c11a813b036e 0xf2c3988789025e 0xbec0b186be8277)) (q (w 0x1d9427582178016 0x4ec018837b00d2 0x3c3ca87910796 0x3a09dc0c50862) (w 0x15ba112c0c50462 0x39c38582318922 0x180c06f81d4852f 0x92c15489a681bf))) (q (q (w 0x8f433685cb05d6 0x255406f828f0472 0x9c42e2883f0876 0xf2c14b8a77148a) (w 0x20043a3877d102a 0x92e48584f3098e 0x183452d83190de1 0xf8407180e7059e)) (q (w 0x35840c18a450cae 0x92c21f81f90796 0x3c218803b0016 0x89401d800b03ca) (w 0x4ec0628431001e 0x60e1c085268277 0xbec005843f0639 0x8943b58d490076))))) (q (q (q (q (w 0x4ec3c187d10f9a 0x31600780c50862 0x2b4143413b8036 0xc9401e807483f3) (w 0x1d9424886f11816 0x195c32783ad03f2 0x73c005843f0536 0x33cc4dd838708f6)) (q (w 0x9a400780c50276 0x2482062c00f018a 0x314637413b8172 0x1ec0ca811e839f) (w 0x195c19582d50b3a 0x10fc35f84f70a9a 0x1b40348b4f0016 0x1eac3bf800f025e))) (q (q (w 0x3143cc87a71716 0x7b403d4069839e 0x195c19582d30bfa 0x10fc35f8a13148a) (w 0x1d9c01d82fb0016 0x2e2c0e7843100d2 0x3143d5877f001e 0x34c087836280d3)) (q (w 0x3140348387039e 0x43c2584069801e 0xc84303406d8862 0x29da062c31900f7) (w 0x31419082cf0b86 0xf6c1dd41cf8562 0x101c2b741ed8682 0x4bc1a6800f03f3)))) (q (q (q (w 0x4bc0a6422580d2 0x2052034c22500d2 0x291a112c29b0482 0x42120c4b90976) (w 0x1a463f424b80d2 0x321c0f4803084d3 0x4bc1fa8471007a 0x9e401841e98f06)) (q (w 0x11c2138cc37026e 0x7f401e8b61092e 0x8d40db41ab8356 0x2840d5803100a6) (w 0x8432b83ad04e2 0x7a40058cf70d7e 0x1cc43c187910796 0x3c12580690f12))) (q (q (w 0x39c0df41ab84d2 0xe8424b823b01c6 0x2c21f8c790042 0xe82084cc470212) (w 0x4240188c7915ca 0x9a41258069001e 0x7e41a641098356 0x92c09781090357)) (q (w 0x2a409b4109801e 0x73e05681ce837f 0x2dea0f4c3c50015 0xc820fec43906a6) (w 0x358403f864f0142 0x13ac3b281fd0477 0x13ac3c883cb042e 0x92c00787830eca)))))))) (q (q (q (q (q (q (q (w 0x3120fec10904d2 0x9240508399059e 0x52c158802100fe 0x2c0e78c84842f) (w 0x92c00781fd042e 0x564034810904d2 0x5e45f987428213 0x85e00d810883fb)) (q (w 0x65424f85f50525 0xd9c1f889c908f6 0xac450e80a10e96 0x2b640a583f50872) (w 0x85c0348c8484e3 0x14743498c5684f3 0x29bc18786bf11de 0xc8412486070c9e))) (q (q (w 0xac40e787910042 0x9c40058279015a 0x9a410b810900d2 0x92c0d5800f0496) (w 0x1a403b812f001e 0x1d942758110801f 0x7437980010196 0x116427987830796)) (q (w 0x1cc43c4803919e6 0xc52084c00f0f22 0x16c35a8111847e 0x13ac23d8489017e) (w 0xe1c282801b137a 0x12b43c8810918ca 0x2fe2b2800f0072 0x42084c00f0195)))) (q (q (q (w 0x7ec22640bf817e 0xae41838b970a4a 0x31ba0e7c4e1056e 0x114c2a840bf817e) (w 0x11b2025c04b06d2 0x64c00c8099189a 0x5cc0258c510252 0xc08886d519c6)) (q (w 0x2fc065876509d6 0x1cc43c480a501c6 0x3a43c38461172a 0x1d9200cc00f111e) (w 0x1e0c47f801b168a 0x33dc14d87410c96 0x227444780190016 0x11842328b95001e))) (q (q (w 0x33fc21a40198f0e 0x157433084390956 0x2a441c884b0636 0x269c30186070142) (w 0x4243f486ef0632 0xb405f87eb09c2 0xb4c007889d111e 0x12e2b5873b059e)) (q (w 0x1fa42ab86ef134d 0x4746918154814b 0x29400d83270666 0xb3c39d804b0016) (w 0x227400c856b05a6 0x6605f800f025e 0x1e44002804f0749 0x13cc15085d30f06))))) (q (q (q (q (w 0x1bcc072803b095e 0x126452d80a106ea 0x38c22c83f5078a 0x192c14d404b8e62) (w 0x13dc0988a12814b 0x1e44072c43f0796 0x1e3400d87830666 0x643ca804b0016)) (q (w 0x1bca074c00f017e 0x1a741f083a314b6 0x2b421f8c570256 0x1d94275879109c2) (w 0x1e34025800b01d2 0x6405f800f0f2a 0x2b40f4404b81c6 0x206c37889a70142))) (q (q (w 0x476318851081d3 0x1f44199842b0c82 0x20543be8387015a 0x4a61ba880b18fe) (w 0xc64095c37d0d7d 0x191447f860d0c96 0x2882098c43f0c7a 0xe1c3bb835f0562)) (q (w 0x2c094843f0262 0x296c23a83f107c2 0xb3c08480e90922 0x12c2b480e705a6) (w 0x3c09780e30032 0x235c07e4019817e 0x182c223844b12aa 0x138418c8a210c12)))) (q (q (q (w 0x33dc12f404b8796 0x1b5415d80e98016 0x1d943c387890b7e 0x1e343ca87910196) (w 0x44c00140fd8f06 0x1cc43c486d516f6 0xf542b840038f2a 0x105c49a81908227)) (q (w 0x24ec41e805b129e 0x5ce34486068253 0xc40cd81e98162 0x13840898ce30252) (w 0x1e2400180e90253 0x3f43b287870f2a 0x1e3406584eb0f22 0xe00780bf0032))) (q (q (w 0x225a074c2551a79 0x156420282eb150a 0x180c58c855d0632 0x217c2e1883f1096) (w 0x1f8c39d888f026a 0xc0c1cc40fd8ad6 0xb2c17582ed047a 0x1cec691804b1516)) (q (w 0x225c270856b0fc6 0x223c0168cbf0092 0x32c45386ef01fa 0x64001800f113a) (w 0x5942ae4049817e 0x15ac09481b516fe 0x223c27086ef114e 0x210c165839881fb)))))) (q (q (q (q (q (w 0x32c07e889c8253 0x12444b81290aae 0x15ac06588a70dde 0x6405f800f0006) (w 0x1261fa8b0e8007 0x205207ec1f70e15 0x11ec359416582a6 0x6d66b080170872)) (q (w 0x1bac0fbc20f05ad 0x28405186df13e2 0x6d432b83ad0266 0x1e42107c3f5102a) (w 0x1240508129036a 0x52c15883af0c96 0x4cc0508b0e8093 0x52c1078049107e))) (q (q (w 0x1b92024c3af07ea 0xff4112890b0796 0x1df419983ed11fa 0x3c400880b102a) (w 0xebc084800308b2 0x20fc32585c50c62 0x201a107c0190266 0x83c21f84f11ac2)) (q (w 0x170c41f863f0c96 0x12400581e50266 0x42400c800f075e 0x12627980bf0006) (w 0x200423d849101f9 0x2c53b89bb0e8e 0x1e543be87d1083e 0x27c40fb86da81fb)))) (q (q (q (w 0x4a405080a30dbe 0x52c20f82b10f06 0x79409441f787ea 0x2fc3b587831a92) (w 0x7961ce89ba8253 0x195c1d682030269 0x2c094838703ca 0x3c02480fd03ee)) (q (w 0x2fc00181090032 0xac444a800a8093 0x84642803b0492 0x180207ec4af18fe) (w 0x12407e41298c1a 0x3c00c80030212 0xcfc0c54003817e 0xb5c4e181908033))) (q (q (w 0x4cc0718a7c8093 0x4260018c6681fb 0x1e64005838b01c9 0x38c07386f5031e) (w 0xcac1dc40e58efe 0x28401d8437094a 0x192c1d688390266 0x3941fa81b50cae)) (q (w 0x1e643d380bf0212 0x39e00187ab001e 0x62e21f838d1489 0x3940c580e70015) (w 0x2fc3cc87a71716 0x1e8c3d5877f0e66 0x3960018109001e 0xe1c56b832d0259))))) (q (q (q (q (w 0x26ea073c0d30846 0xe24073841707be 0x2fc07280d3070e 0x1dc084800f0006) (w 0x16c69b40038006 0xeec1de832b14f6 0x319c0ac8002801f 0xd340a6823080b7)) (q (w 0xe02d8003025e 0x1e0a02dc23d061d 0xab402d40bf8d1e 0x13e02781be80b7) (w 0xd62072c10f08e5 0x39e219843507d2 0xa9207ec88701f9 0x127c1ee8657007a))) (q (q (w 0x1d2c1f8847b082a 0x28740508ad90872 0x10fc07e410987ea 0x1f4207ec38703ca) (w 0xb5c073410f96ca 0x53622a821e825f 0xfba0bfc17f0505 0x20e4007841707b6)) (q (w 0x3e1c381e50c96 0x53e1f0847b029d 0x2b405481e70671 0xa4c13383768153) (w 0x8c0cd804d052a 0xb5c55080488047 0x14e4024c191067e 0x8c09b418b944a)))) (q (q (q (w 0x63e1d685fd0266 0x1f44003810f1321 0x1572087c7cd0f92 0xc5c2d141bf856a) (w 0x904372405580aa 0x10ec1e580170666 0xe3c01d41e7887a 0x79c00541f7836a)) (q (w 0xb6c14841e7836a 0x17f40b342038802 0x84c01d420f8c8a 0x29c1f289788427) (w 0x552003c6db000e 0x80c4bc41558666 0x1b8c40582b5014e 0x43c1a481550d02))) (q (q (w 0x17f447f88391096 0x128c32b864b0c9e 0x1e52087c00b1766 0x2fe20dfc6d5037e) (w 0x78c018420389c2 0x18e108806283c7 0xc202fc21100bd 0x174018405780ae)) (q (w 0x69e0d3803080bb 0x240210bc2430061 0x248c018421f8422 0x90e1088ad4847b) (w 0xc2125c2110ca9 0x2ba4018425595ea 0x99e492803084bf 0xc2134c21107b1))))))) (q (q (q (q (q (q (w 0x84463242719142 0xa0e1d5803084f3 0xc2147c2110929 0x2f7401841a38346) (w 0xa8655b8030852f 0xc2152c75b0061 0xf1c01842ad96ea 0xb3e5aa8030856b)) (q (w 0xc2169cd150061 0x187401842d586ae 0xbae366803085b7 0xc204ac0950061) (w 0x4f4018426584ca 0xbc61088304827b 0xc2179cd190061 0x27c01842f585ea))) (q (q (w 0x3360668030813f 0xc20d8c1b10061 0x88c01840d781ae 0x3600680308447) (w 0xa32035c06b0061 0x61c01842118422 0x61e019800a8063 0x11cc050847b0ca5)) (q (w 0x5061fd81030282 0x6fc22289a308ed 0xa363ca86d50cba 0x235c0f281f91285) (w 0x107c0058c570d36 0x224c39184e10e2a 0xc39587270c9a 0x61c100833a83f3)))) (q (q (q (w 0x23fc46b8d61093a 0x1574349869b125a 0x1244376420189c2 0x1c6c02586b305de) (w 0x80421c843f030e 0x1c6469788930ad6 0x13cc393864d03f2 0x1cac38f870d0e26)) (q (w 0xc26487150e46 0x12b457041f98512 0xbee0ca83b68403 0x68a100c2010071) (w 0x337466b81710206 0x42df80b10226 0x742b186f30ea6 0x1e443c184e10072))) (q (q (w 0x31bc15887890f1a 0x8040fc84f30aca 0x3c00541a399e6 0x21d40df400f883e) (w 0xd41678b8116f6 0x5bc1b68078806b 0x8a45c083c310ae 0x235c187849f0d7e)) (q (w 0x315c34e869b0c1a 0x3c01a800b0f0a 0x1dfc0d181130d6a 0x1e54270828909d6) (w 0xd60fc805d0f1a 0xd403cc14901f5 0x7a43bf403583f2 0x1e54270828909d6))))) (q (q (q (q (w 0xf0c29240fb8336 0x1a641958955077e 0x315c4bb81bf899e 0xcc0c3816b0f0a) (w 0xd40cd823501f6 0x1e543bf84eb09c2 0xc144878d0f22 0x319a01ac3af0346)) (q (w 0x10fc33341e985b6 0x107c007879b0d6e 0x4b2007c4e118ce 0xcc633838701a6) (w 0x1eac3d381e9001e 0x3e0fc81a30f46 0x30c009832d04cd 0x23fc1e0412d89e6))) (q (q (w 0x2624325836b0656 0x10fc1c381e500ea 0xa44050814483d3 0x1a7437e85fd02de) (w 0x315c17782cb19c6 0xac42708a210226 0x22743f5843f0ad6 0x15ac096800b03d2)) (q (w 0x17400780350346 0x1e60fc807903f2 0x22740f4c4e10d11 0x806144841f12c2) (w 0x79421f86a71139 0x182c46b82010016 0x20c15880b10c0e 0xd40fc81a30ad6)))) (q (q (q (w 0x133a100c079001e 0x13840cd805919a6 0xe1c59a876d1182 0x1640df855c8453) (w 0x258444e874d09c2 0xac414482350452 0x31541c38b34837f 0x10fc2b581bf112e)) (q (w 0x7e403c8201030e 0x20aa03cc00f006a 0x68c02e888f025a 0x24a2096c07903f2) (w 0x1344177832b19d6 0x19ac59a84a50e16 0x223c6bb838704f2 0x4520dfc815046a))) (q (q (w 0x13fc0b48059012e 0x4b460881bf0b2a 0xd400780791016 0x2b3a007c1f90512) (w 0x16fc36b8c6701a6 0xd63d187a70f32 0x44c36a806b0d69 0x1e3405f84e10a32)) (q (w 0x219c17d830e80f3 0x1a74165860d0bfa 0x2c21f8c571442 0x1642096c2b1139e) (w 0x28140dfc10307f6 0x4b401e8057001a 0x3615884e10226 0x1e2c32b81290e05)))))) (q (q (q (q (q (w 0x68c4e7810f0952 0xf2c2b581f90512 0x6fa094c00f0f92 0x1f241e58129007a) (w 0xd41588079001a 0x360fc800f0346 0x44c05a82d319c5 0x227431184e1192e)) (q (w 0xd4158800d197e 0x20c0fc81a3001e 0x504633400d83f2 0x5245c5838b087e) (w 0x1d3201ac1870066 0x45405a891505a6 0x3401a814902d2 0x360fc800f0346))) (q (q (w 0xf456789cf021d 0xf2c4d883fb0b22 0x15ac44788150fa2 0xa240fc81a3001e) (w 0x223a01ac00d0f2a 0x5a402b81150f16 0x1eac01a859509fe 0x552006c1f9001a)) (q (w 0x319c0fb879b087e 0x2e2c3cc84e10336 0x1dfc39987a30f4e 0x229416887d2806b) (w 0x21bc11a819b01f6 0x12a203cc0b10c06 0x1f2444e83cb036a 0x2c430588d700f2)))) (q (q (q (w 0x20c006800f0346 0x68c01a82b103f2 0x189a01ac00d001e 0xe4c3198647000a) (w 0x15ac01380510cd2 0x66c5a681a1128e 0x2e2c3cc838b09c2 0x1dfc39987a30f4e)) (q (w 0x349c1658866800b 0xccc30685fd0f06 0x66c62b84cf0d3a 0x9e21f82b109c2) (w 0x1463b682311139 0x7e402880270105 0xd40198187000a 0x13cc0d1800f001a))) (q (q (w 0x1a140f38d60800b 0x15ac6bb86350cae 0x1f443ca84f3111e 0x1eac40a82351016) (w 0x45401e8096804f 0x165427f8169174e 0xf2c11a8027030e 0x1eac3e888151016)) (q (w 0x7e4007800d000a 0x114402440058346 0x3e1c58394801b 0x1384058860d0219) (w 0x1ad407a8222804f 0xd63bf875302d6 0x26cc23a803d029d 0x29dc07183870846))))) (q (q (q (q (w 0xe4081842280a3 0x1594034871300ba 0x11ec068405d800a 0x337400584730142) (w 0x35459882831766 0x335c02b810300d6 0x1bcc000830f047e 0x1c4c01c801d0ac6)) (q (w 0x1dfc27587910f06 0x1a427987890f2a 0x1402e82890aca 0x14034864c80bb) (w 0x1ac2b2803480d7 0x32dc005403580ba 0xc340f283870946 0x1e2427980010f06))) (q (q (w 0x1bcc30588d70f2a 0x2c401c801d0ac6 0xa243bf84eb0f22 0xd62b28005006a) (w 0x159401a801d0ea5 0x1a40e48204806b 0x16ba02ec005006a 0x69c0c98209011a)) (q (w 0x72421882ad05ea 0xd40028069040a 0x1884046841c80d7 0x33dc425855b0a8e) (w 0x1e44058805d0c0e 0x1ac144877f09d6 0x17600280350862 0x25e218827918cd)))) (q (q (q (w 0x107445b824904d5 0x26fc2a385fd0322 0x319c43c865700da 0x25c3cc8b8b1ac2) (w 0x2c21f84310f4e 0x1a4102806b0392 0x1aa068c005006a 0x25e0028035012e)) (q (w 0x284214832b07e5 0x5c45e182f081eb 0x22dc0ca80f5028a 0x34c2ce88ff0322) (w 0x195c325806d137e 0x25c3cc8d6118ce 0x1e9c21f80d1184e 0x1ac0e4800b0862))) (q (q (w 0xa240028069040a 0xb444244097806a 0x34611a87d30596 0xa6c30081250ab5) (w 0x235c30186930946 0x1072086c5fb11de 0x219c12482cb0822 0x3443fc8cf1021a)) (q (w 0x6441a788b7032a 0x10c422c806d137e 0x81403581c90016 0x174002803500d2) (w 0x1a92086c0970562 0x181c0ca884b18a6 0x43444b80b101a2 0x72400580970562))))))))) (q (q (q (q (q (q (q (q (w 0xd4034820500d6 0x130a02ec05d000a 0x34403689bf032a 0x10c440a8795111e) (w 0x1eac0358005006a 0xb1c06c821a812f 0x37c45b886f032a 0x1b44df8d490322)) (q (w 0x8d404b888f0422 0x1eac3a38801102a 0x10c4263805d0f2a 0xa24002803500d6) (w 0x1e440ee878280bb 0x21c237813e80db 0x21e21880e50486 0x192c47f80f50289))) (q (q (w 0x2e2c043847b093a 0x1a4102821101a6 0x14218806b0292 0x61c21f80350512) (w 0x137c352408780ba 0x71c10f4097832a 0x34621883710d4a 0x21e3d5808718cd)) (q (w 0xb0206cc1c50325 0x81405a80e101b6 0x34402e814900d2 0xa24002803500d6) (w 0x74c05a80e081b7 0x524034820501b6 0x1ac21880d100ba 0xcf41448005006a)))) (q (q (q (w 0xcc0a6808702d2 0x16002803500ba 0x99a01ac2350a41 0x1434142405d8206) (w 0x1ae0ca8d4c80d3 0x7f2043c0051811 0x8d43fa40b582f6 0x26409340d1901a)) (q (w 0x65403840998922 0x18342fe830f10ce 0x1ad462b80570d3a 0x138401d81130016) (w 0x1dfc0438caf095e 0x1e3c0168c7f0f22 0x13ac00280210492 0x15e00187130512))) (q (q (w 0xa344f182d30d69 0x212c46b800b19ee 0x182c03f88ef11fe 0xc2c05086030c0e) (w 0x1463f877f018a 0xc389828909d6 0x21c042807e80e3 0x17206dc0050042)) (q (w 0x1760018713010a 0xc3c12782390bad 0x9d430685fd00b6 0x2fc6b088790cae) (w 0x36c67b805d0f06 0x13ac02b84c700e2 0x8463f802d0492 0x1e3c3c487310512))))) (q (q (q (q (w 0x21c3c8877f000a 0x176081816c80af 0x1b44f18ce10d6a 0x2c67b80a1014e) (w 0x182c06d832111ae 0x2c43c6802d0c0e 0x1e5427580fb0e26 0x143c782890006)) (q (w 0x21c3bf879100ae 0x1411881ea805b 0xb601680870ea6 0xbbc08580f90445) (w 0x44c0d686c51442 0xd7c04e803b00f2 0x24ec6578c810562 0x1dc63f8cad0ad2))) (q (q (w 0x21c0168005095e 0xb4c27c403b8006 0x235c0508ce113c6 0xbbc30580c5145e) (w 0x32b411887050c02 0x84124802d0ad2 0xac449d80db0016 0x15e043800500ee)) (q (w 0x278c670805d09f1 0xc8446b80a1014e 0x774303860b18f2 0x2c0d6805701a2) (w 0x3204158809d01b6 0x31fc65685691276 0xa24001803b00ee 0x16043802d000a)))) (q (q (q (w 0xc00280cb0e21 0xb4065801e805b 0x1400f402d800a 0x1400d87108077) (w 0x4c2a140578006 0x15a009c4f30862 0x17a02bc01b0076 0x26f4192807503da)) (q (w 0xc326405d870e 0x1c4410280ca80bf 0x17e02f80050006 0x1ae10d806b0769) (w 0xe001805f1901 0xe202fc0050c91 0x1ca038c0cb01aa 0x30408183731a2e))) (q (q (w 0xbcc05f81610f1a 0x159401c85db19a2 0x1c4005805719e6 0xc041800300be) (w 0x2c42aa8d6080e3 0xa8c00086570d0a 0xa2c3c480bf0de6 0x742b1856119a2)) (q (w 0x31bc11a8cf30aca 0xc063805700e2 0x15c668401d80be 0x5c40318ace80e7) (w 0xe402b8103091e 0x15942ed81dd045e 0x17c038800300e6 0x760d98c6f003a)))))) (q (q (q (q (q (w 0xa01dc03b0005 0x74016803b01ae 0x140a588a68077 0x17c063807e80bf) (w 0x17e016801d0006 0x319c038c431081d 0x1ce00e802d00ee 0x306c0ca82cd17e5)) (q (w 0x3214437860d0d4a 0x19dc412865709be 0xdf4488877d1ac2 0x7400287650ed6) (w 0x8d402f802d00ae 0x31e203ac03b00e6 0x103c65f407780ae 0x7403b843100ae))) (q (q (w 0x5140b886b480ef 0x195c151803d008a 0x1e14036822f0d7e 0x8d400580570f2a) (w 0x1d403b83cb0006 0xec016805f00e6 0x1c4130802e808b 0x17c03a800b003a)) (q (w 0x1d1c06f406d805a 0x60a03cc3cb104a 0x1e4437893b00ae 0x131c00e804500da) (w 0x1cc03a8077046a 0x7601d802d00be 0x9b417682cd07c5 0x18342ce8c1b016a)))) (q (q (q (w 0x19dc11786570972 0x2ec5d481dd1ac2 0x1d403b83cb003a 0xb42638003000a) (w 0x1cc11a805f0016 0x7600180830076 0xc8c0a48bc91181 0x8aa01dc005003a)) (q (w 0x1d845ea8cc90112 0xc016814903b2 0x16002801d0646 0xa00ec1a90325) (w 0xb24001c0050076 0xeb41458384800b 0x112c342838b06a2 0x290c5238a6b13ca))) (q (q (w 0x329c3cc879f0e66 0x1eac3b3834d0dea 0xdd41c387a70e2a 0xad4285850d14ea) (w 0xb600181e3095a 0xb400180d30361 0x15241d4402d8196 0x2924392851f0a96)) (q (w 0x181c304884b12aa 0x1cdc3e2859909c2 0x143462f87cd0fa2 0xee00184ad056a) (w 0x24b4005828b1691 0x291c535867b0666 0x41c04a404589c2 0xe1c020803b008a))))) (q (q (q (q (w 0xad4286850b06ea 0x78c2568a75069a 0x166201dc003005a 0x1c0c15880458002) (w 0x202c3f887c900af 0xd34020803b0eea 0x12b42858a75070e 0xb40f184f308b2)) (q (w 0xe1c2a2403b8006 0xf40d8405f8006 0x1664301883f070a 0x1dac38c87370df2) (w 0x1b6001805f1a92 0xccc21c85410015 0x13844178a430656 0x145c0e587dc80e7))) (q (q (w 0xc3bc82730e4e 0xac4022806e80eb 0xc27984590296 0x2c21f84ca808b) (w 0x12ec11e8375008a 0xc03983cb0a1a 0x1d40f18a75027a 0x1fc402b40458006)) (q (w 0x1d402287751016 0xd3430b84ab00da 0x116453a85d30ada 0xec01681e309e6) (w 0xc06680050006 0x296c55a8ada805b 0xbfc5f681a50922 0x4201dc00301fe)))) (q (q (q (w 0x7840014045805a 0x1b60f1800280af 0xa039c2630005 0x3fc0014077820e) (w 0x21e082800280f3 0xa044c2dd0005 0x3dc001409585b2 0x2d60808002813b)) (q (w 0xa05fc2df0005 0xb9400140c585c6 0x3361708002818f 0xa068c2ff0005) (w 0x140ed40d785ce 0x37e12e800281b7 0xa070c2fd0005 0x254c00140e5922e))) (q (q (w 0x3de259800281eb 0xa07cc9a90005 0x175400140fb853a 0x406125800281ff) (w 0xa081cb590005 0x29d4001410584be 0x42e4fe8002820f 0x310a086cb5f0005)) (q (w 0x2ff4001410f800a 0x45613880028227 0xa092c2590005 0x143c00141278bb2) (w 0x3ce00280f28253 0xa096cd110005 0xa3c001413d92be 0x50614b8002827f))))))) (q (q (q (q (q (q (w 0xa0a2c2a10005 0xad4001414d854a 0x24e0498002829f 0xa0aac20b0005) (w 0x2dcc001416183ea 0x5b613f800282d7 0xa0b8c0050b19 0x4640014183919e)) (q (w 0x64600282508233 0xa0d0c7510005 0xb5400141a396e2 0x69e2538002834b) (w 0xa0d4c2eb0005 0x9f400141ad87ae 0x2600480028367 0xa0daca330005))) (q (q (w 0x2b2c00141bf84ca 0x71e4d78002838b 0xd920e5c0050531 0x23c00141d3800a) (w 0x27e04f8002811f 0xa01bc0370005 0x6c400141d9857e 0x76e12b80028363)) (q (w 0xa0f0c0050611 0x140114003819e 0x16002818e8047 0xb4010804500e5) (w 0x202c27287d0805b 0x18f4488843f0e56 0x15dc0a740458016 0xb401c40cf828a)))) (q (q (q (w 0x53e03681b2828b 0x17da0c7c14501f6 0x1e9a0f1c06d005a 0x9043e2407580ea) (w 0x7ae044802083cf 0x6c20f6c073017d 0x70a0d8c135007a 0x63c01c84f300e6)) (q (w 0x25401041c3805a 0xb401c81c303da 0xd3204ac1e3031e 0x5c3cc41c381a2) (w 0xba406883190602 0x20fc301864b0282 0x2fa00bc0e30362 0xc40b08a5504b6))) (q (q (w 0x1b401e80430126 0x4d422e84d68063 0x1dbc3b580310d22 0x414071801706fa) (w 0x12c1748140802f 0x1c6439184c90e2a 0x13cc00b87110e3e 0x63c01681bf00ea)) (q (w 0xb42fb8145012a 0x190422e811c802f 0x69405684f10ca6 0x276c21f83cb0666) (w 0x3b45348c6d040e 0x25400b8323030e 0x45200bc0cb005a 0x33a016c19301c2))))) (q (q (q (q (w 0x5c2568011010e 0x2d40d440318072 0x2200bc031002e 0x5e00b84af0062) (w 0x3522018c1910889 0x17f420d81e1009e 0x261c14a4043815a 0x13e2ff87788097)) (q (w 0x82007c00f0f55 0xc6440a4075829a 0x42049c7790f4e 0x25603a807300da) (w 0x95410b823300c1 0x6d40ed8017005a 0x3ec0088075012a 0x23d4185402d812a))) (q (q (w 0xfec260812880c3 0x1b40f5802c80eb 0x25603c834c80db 0xb405fc0770071) (w 0x22c2b98424819f 0x33c036807303da 0x68c01b402d805a 0xb400b814f013e)) (q (w 0xb405a814f01f6 0x2d3c09887d0802f 0x1c540568aeb0006 0x191430683ad1836) (w 0x1daa016c00b008a 0xb43ba89110e82 0xe1c1f083f70016 0x15dc2bc850508e6)))) (q (q (q (w 0x3441a682e9095a 0xa2c10e402d802e 0x180c030886f0016 0x29b404987a70a2e) (w 0xd3401687270ef2 0x75c00b82e901a2 0x10fc0298a0e805b 0x304460185310cc6)) (q (w 0x23fc41c811f008a 0x89432b864b0b3a 0xdd423d8b0f0016 0x43425b89b301f2) (w 0x5c066808d010a 0x1d9a016c02d03ae 0x2d3c1c58715022e 0xb402040378016))) (q (q (w 0xb0a016c0110072 0x8d45f98219114a 0xb5c55f8946808b 0x179436b800b138e) (w 0x47c05080a3015a 0x1d9c5a7819b0b76 0x5c38a87a30f56 0x14c046816480c3)) (q (w 0xba46a482b1018e 0x21bc3018c1b0162 0x12b401c8b27008a 0x22e34281ce80db) (w 0x27d41d38d5712f6 0x1dc43ba877d0ed6 0x2c9c279806d0e5e 0x1b611a84ad0072)))))) (q (q (q (q (q (w 0x1cac269819b048d 0x8d403687230e22 0xe459381cd00c2 0x186256802d002e) (w 0x21bc17486030125 0x29b42d8821d018a 0x5c01c8b2700c2 0x35a030c4ad005a)) (q (w 0x2d3c3cc8153011a 0x5c01c8b270e2a 0x2036c4ad005a 0x66401480f30fe2) (w 0x23b442f8c030336 0x8d40bd82b10162 0xba407f4001802e 0x13cc0008c111252))) (q (q (w 0x5c11a84ad164e 0x2c6a48c4a8053 0xa4145821500a6 0xb401c8b270ac6) (w 0x1b411a8061095a 0xdf42924029802e 0x27d40db84e10d0a 0xa43b887750efa)) (q (w 0x12b40168039164e 0x1b411a806102f6 0x66c0134029802e 0x1c8c388872b09a6) (w 0x10400b806d0052 0x31a013c0110072 0xe425b808d0386 0x43a013c02d004e)))) (q (q (q (w 0x74a014c1f11652 0x262016c1f31652 0x5241a68c9101a2 0x2fcc0148c1a80c3) (w 0x196a014c23500b6 0x8d45f98029005a 0x9e05f8026805b 0x16e0bd81fd0e65)) (q (w 0xdfa036c4391ac1 0x136c1a1842d150e 0x39c050822109be 0x235c303803900da) (w 0x5c38a80b10c16 0x24e69786be80db 0x75c0e6806d0e36 0x65443788d70432))) (q (q (w 0x2c447686030c16 0x1c9c11a84c90e56 0x1c6400b80270e2a 0x21bc496806a80db) (w 0x2c46a3860309be 0x1740364099846a 0x9c00880170072 0x182c46b809280db)) (q (w 0x1c54264872b0162 0x5c393828b0e36 0x17401c406d80da 0x4400b806d00bb) (w 0x27a4097406d804e 0x6041e580988127 0x2240d0409f802e 0x22601c89e9039a))))) (q (q (q (q (w 0x22bc04482d70275 0xe400b809f0a2e 0x38c0508092813f 0x83442f83c90db6) (w 0x5c04f82531a92 0x9c008806d0072 0x156422182bc813f 0x14b412688150ab6)) (q (w 0x2b45a389490162 0x20fc30185c31096 0x7c40ea40bf95d6 0xac411a8c1b0d5e) (w 0x180c05f8c5f0a2e 0x2b4575817d107e 0x9c263809f0016 0x24a04fc01700da))) (q (q (w 0x28405186d700ee 0x137c28e88048127 0x2fe47c8221032a 0x2934223839105f1) (w 0x18441b78c37074a 0x1ccc00b822d017e 0x170c3d587a70f3e 0x20fc32585c50c62)) (q (w 0xf2c03540bf826e 0x179c2e1822109be 0x5c09b85c50c62 0x4ba035c02700da) (w 0x73403589c10172 0x24c05f86af03ae 0x1e6400b806d0072 0x4404f87ab0f4e)))) (q (q (q (w 0x2e2c35f406b804e 0x2bac41f864b0127 0x27c3d5806b0016 0x10fc143406b80da) (w 0xc3c0058607015a 0x94c3e88d490516 0x1b40358053169e 0x17400b406b802e)) (q (w 0x1ae03580270022 0x2844a4813b10d5 0xe411a808901ce 0x4ac005406d802e) (w 0x8d40db865700da 0x1dc4397815d0ef2 0x5c3b5877d0ece 0x44388801713ea))) (q (q (w 0x4402e806b004e 0x36a013c027002e 0xfdc0a9405d8bbe 0x37c08c87990016) (w 0x5c00581af0516 0x11d42bc810c80d7 0x32ec2a6837501c6 0x682036c3cb00a6)) (q (w 0x1b421f87ab01be 0x37c08c406d802e 0x41a044c0170f32 0xf4c162403b8076) (w 0x89435f84850906 0xba403b813c813f 0x27c32b860d1836 0x1f440448047009a)))))))) (q (q (q (q (q (q (w 0x1b43e287370f32 0x1ac01d806f002e 0x10601c8041004e 0xa2c04c80df0fb5) (w 0x1c5438c80171a5e 0x1ae0208727004e 0x77415380f50f95 0x1c9c38c872b087e)) (q (w 0x104035871b0e2a 0x9a020c017004e 0x862020c0410196 0xd43fc406b83ae) (w 0x9a01ac4b90976 0x18200dc0410036 0x31a013c01b012a 0x37400d40418a06))) (q (q (w 0x18c0a1401b804e 0x1860b781c4804f 0x1b600b806302bd 0x1be0e381d10199) (w 0x18c0c1810302ed 0x5c00d802700da 0x23401e806e804f 0x2304096876080db)) (q (w 0x1be00d8149038a 0x6c06180d51621 0x309c1f2887880ef 0x192c013812d1a86) (w 0x2e2c3d586bf087e 0x1a013c01b0ece 0x181c3e8876b1096 0x309c0ba81dd0c06)))) (q (q (q (w 0x40a003c2351752 0x9a031c12d00c6 0x6c0318083000e 0x1dc01c4007802e) (w 0x273a003c0070016 0xe400d80c3066a 0x16740354027800e 0x16432b81c71372)) (q (w 0x108c0f2808d007a 0x6c00b80110926 0x1eac013800b000e 0x1b421140278072) (w 0x6c00b80110926 0x6c00b8083046a 0x2d400380270072 0x38400e40078036))) (q (q (w 0x4f4060810b0226 0x1c065801b01be 0x1e037801b016a 0x46601809b0db5) (w 0x282c34583cd0da5 0x69c03a80408037 0x1c24c83c5010a 0x9e21881a6803b)) (q (w 0x104c5bf80530241 0x235c2d283cb03ba 0x2c4301860b125a 0x5c00e80270a66) (w 0x1c1398c91184e 0x104c029885e803b 0x14cc11a85a503ba 0x32446138017004e))))) (q (q (q (q (w 0x74071800704e6 0x10c4fa8136803b 0xcac2148645075a 0x81429383f3032a) (w 0x2c00380170862 0x1de453682f68073 0x16940ee87270b62 0xe46488c270a66)) (q (w 0x74005853b1766 0x4200ecc91002e 0x252447789f500a6 0xe605882350c06) (w 0x2600384310011 0x32a020c41303b9 0x7600e80438012 0x9b44aa8069079d))) (q (q (w 0x17140bc81d703e2 0x2a5c61086af1186 0x8d4263800700a6 0xabc3b54059802e) (w 0xc842e140698db6 0x1d9c3cc87ab0006 0x1de2001c007040a 0x170c11a88150642)) (q (w 0x5c0298a971292 0x1ec058406b800e 0x1ac3e6876b0fa2 0x1c10280170006) (w 0x1e8c107800e8007 0x309c148400f8dae 0x28c00e80210492 0x1c542ba85c311be)))) (q (q (q (w 0x5c36b87990ece 0x48c035406d9922 0x912037cc27000e 0x1de3e6807581d6) (w 0x1bc36d876b0146 0x309c035406f802e 0x1b6c03b876a80d7 0x74037853b00d6)) (q (w 0x1ae0368c91002e 0x9cc01c8c0f11d9 0x309c00b805300d6 0x17da01ccc9100da) (w 0x7400380390296 0x38c39485f68073 0x300c03480a31a52 0x1c01c86db0ed6))) (q (q (w 0x1b46488017003a 0x92400d403980d6 0x5c029886b005e 0x6f200dc53b0016) (w 0xbdc2fd88ef008e 0x300c0348bb50022 0x1f1439b86db0ed6 0xe4005853b0036)) (q (w 0x324400e801700d6 0x104139401180da 0xabc38c8c91002e 0x44367806d0e22) (w 0x14ec03a87268037 0x4436787110036 0x5c00e8c9100da 0x4400e827a8023)))))) (q (q (q (q (w 0xf1412481b88023 0x14ca00dc0870312 0xcc3cc82730476 0x309c36b87ab089e) (w 0x1d8200ec767000e 0x27409f4039838a 0x10600380170ec2 0x1a4c14980970ab9)) (q (w 0x13ec32288ff0bfa 0x11042188afd0656 0x1eac0b1809280d3 0x1eac00780690082) (w 0x740058d43184e 0x1b5c00b8011000e 0x1d84299400f8ece 0x5b414f809d054e))) (q (q (w 0x440d684310182 0x9ec003800f04c2 0xf40e8400f801e 0x5c0a380cd01ae) (w 0x1a60b4833c803b 0x1df2035c0070391 0xd74427832f0df6 0x1c94545884d0806)) (q (w 0x8d465483cb03ba 0x18244aa860310de 0x1b6058860b11ae 0xcc279806b0b4a) (w 0x3c008801704e6 0xc440a406b984e 0x1b43bc86e70c72 0x1a400b80070b4a)))) (q (q (w 0x309c279800f0012 0x1d2018c06b0016 0x18542fb4069814e 0xc4430f8a9106ea) (w 0x11ec1cd840306ba 0x30a45388d611516 0x24b411a84210796 0xd430588d70c06)) (w 0xcc058860912aa 0x6b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,21011383261132848087415751607389559785580979806222),(1,4766938247422687431927413860466710),(2,1072090532207275337998464704534),(3,115),(4,1925351),(5,1753174),(6,7933032308978427805810),(7,13825671232),(8,13825720472),(9,129208120107122),(10,86748065148955690476503062),(11,46),(12,8670938105125499658439),(13,767591136746386262609321451558),(14,53803065731103248261447712),(15,12215115830),(16,1917106),(17,6287829258592844106737360927113231),(19,129208120172658),(20,3568530311641635819797157393001582385713922080),(21,14508844000472858901004305),(22,225993552208042804088676229647350201509996499757694986),(23,15704932439),(24,129206442180760),(25,1761313),(26,4746616209530354345974628541202479),(27,4665484109443093376875582791737376),(28,87971601776673),(29,14698528925),(32,128653532004385),(33,1925303),(34,50183022305175722226365433067197554730),(36,968390482010407065),(37,31435871780642546117820438),(39,113647513509919434832543798),(40,708172734943746073946409402399),(42,23575307996199067077132294),(43,15772000427),(44,39050757909940111800190972420874821654),(45,20267261987),(46,1819512526527094794),(47,129207314800754),(48,10671595665),(49,113260369223727),(50,14631493744),(52,579390093749988314967940792345),(56,129208120205426),(57,1466482),(58,579390092938286535329393614870),(60,14698127515),(62,1053968771272007719),(63,127008022642802),(64,12322843926036474355726),(67,14698143899),(69,71780766223753988202122283558002696226),(71,118208171556978),(72,579392512081197841500873105430),(82,1855549573104853024),(84,193140409412957761349448032266),(88,11806425149669892284448),(89,25993897523210070901473286),(90,1302683),(105,1058466318552809536),(108,101716906573991),(114,10738720921),(116,824258247879999602),(118,10604183585),(120,247603725626923168463912689679),(123,100616455241842),(126,581898014790249660051473293334),(128,128654807089199),(132,69823546725036846611693599),(136,508957339790278673),(141,8671005660764881961024),(145,127008022347799),(146,15168086130),(147,129207314604146),(148,14765744242),(150,10671562897),(156,27506272485524495810158614),(159,128653196148783),(165,986406528108871734),(168,1058464123825045618),(169,66196436765362096076742670),(170,12281856078),(171,10604380193),(173,279804675418543037526971793439),(179,93696215596118192817561625),(181,15772434605),(182,100615649935474),(184,34458075442046894512341026),(185,794794079433583558814008270886),(186,11806735945873540644896),(191,513468638280368134),(194,14905419600110310195234),(195,704545),(197,8670987646370667765874),(198,819738702582046743),(203,10551947455322220773387),(207,129206509478058),(213,120407127375905),(217,234),(219,8782530966035846037480816169443342),(221,86743637538542289527496718),(229,2292159899819778743806323757154332),(236,100616723734642),(238,34155401386890355515187232),(239,12987489698382399537240),(243,202323964862565),(244,1042382087290700146190479450150),(255,412439344547089440561368749610893110755334),(257,36574175471421784959795225),(258,1058472916629209118),(259,10604118049),(265,120410952949874),(275,954876934013198478),(283,34155548816712912097910798),(304,12282388594),(308,63173938059619417444311055),(311,1002817873374779577945752330262),(313,1761392),(315,450644632818217985456140967962),(320,4169432585602509176864),(333,1585333595462623264),(349,1035946125620879474),(363,119311441690777),(379,26296202859673312393682958),(384,119857237172288),(399,50033617788953),(401,12214255649),(404,930967483754975380807849967688),(408,465523393786755840861655188370248951742470),(411,15705260096),(419,1823983689890258959),(422,10604478497),(426,1945617168411000880),(429,972895731307823218),(439,34155548960833047976206358),(446,113261912137782),(453,1035945575864393792),(463,113813212414094),(466,34155069322960886986620942),(467,8782530970267713599941270992846879),(506,120410953375858),(529,1058466322848104590),(536,129208120270962),(548,71032288036674493754171456),(552,968391028141899890),(555,8486322008206566809616),(597,194621209395299),(599,15705358563),(612,100066161795102),(615,36573843430029008950460454),(651,12214730809),(668,124259244089458),(669,963870386419859479),(670,1058473471284658290),(678,3246987262537337356302),(707,36573843362457421347078166),(717,3514655),(718,3547439),(722,69520835370989574557130784),(728,927828392173494287),(733,14206428078128464511811598),(757,34155991687194967395319822),(762,2892087),(763,1917146),(774,3547457),(775,299615645461855750389538013198),(776,123617129618052973334986786),(796,1035941171509780551),(799,3449175),(801,118211795632242),(827,34155991723241357808361504),(838,87421509361679),(847,8634058125577939419334),(851,299615645461891771489036132384),(853,13872496542763753201751),(862,100065222270992),(863,1585333595127021600),(914,13577839579421807050800),(918,54103894832584708849975328),(930,14564303000),(940,1058459725644046478),(942,1585329197416120397),(943,128657491673142),(945,36574175493948582075613232),(1010,299615645461887276137289482254),(1044,96718529974000387191210001),(1050,11142342353119804121105),(1052,3383655),(1055,3383583),(1061,3449209),(1071,19647110820264355939172366),(1072,2941215),(1079,3383599),(1086,10671595673),(1103,126453501706321),(1106,11142297321521979711530),(1109,14508844018487257410519054),(1112,1058466873409683663),(1121,19647258394216945615552526),(1131,3514721),(1135,3449143),(1142,34154552733070276633559054),(1143,3383607),(1147,19647073926779507122053142),(1148,195611453197918226425913270294),(1151,3383639),(1156,26599578134329822517215302),(1160,117659958714422),(1167,3394597262067920928800),(1188,19647110820264355939139598),(1190,14508844000472858901004302),(1191,14430150809),(1194,3481969),(1218,13208332681418425950255),(1223,13577348635934461386769),(1244,9664077871),(1251,3449191),(1261,113260301500449),(1273,6715263390866586460175),(1274,7600878300365559554063),(1309,4169432583403485921312),(1332,126454441230369),(1334,1035927977369919527),(1339,10551929453568162258970),(1345,13097638680886774136866),(1373,120960977617053),(1376,176477790994464),(1388,127008090284239),(1397,10551929453568162258958),(1420,981851246267523162),(1442,12617969311018801094687),(1447,927828388952268815),(1451,98967590600768),(1477,13825089600),(1483,13577348635934797389872),(1497,14362542169),(1529,11142342363015744405542),(1532,4464580488031405129753),(1537,8486430115490425069607),(1544,1035927977906790439),(1549,11806425149670160719904),(1552,23878056036510077672480790),(1553,2398328957001978265617),(1555,12215058489),(1563,34155401386880458299793430),(1573,26296534905579585715617823),(1579,13872496536164938293303),(1580,15705260144),(1590,119857371365409),(1598,409871548636438542),(1601,15705260152),(1608,10604445729),(1629,34155401386895302713409567),(1632,968390482211307670),(1656,14362214489),(1660,119854821253149),(1679,8670956116771672571968),(1700,113261912113209),(1728,14698496157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b6c3b5812300e9 0x3c00884c7006a 0xcc6138031002e 0xd2035c00704e6) (w 0x169400f801b0336 0x23bc03584af0bee 0xcc13980b10c06 0x5c0078011000e)) (q (w 0x1daa00dcc270062 0xd60ee86db00d2 0x1fe401d80910e0d 0x1b9c0c68c59102a) (w 0x1045d980350ef2 0xc4613801b0016 0x3e0078011002e 0x2d4080401b8086))) (q (q (w 0x3c1308011002e 0x542007c01b000e 0x1c0078073000e 0xef400c83be8023) (w 0x34c00a80508033 0x1d9c18f84410f3a 0x14ec00587150dae 0x1c00783af02aa)) (q (w 0x66c45887e68037 0xf84149847b08b6 0x235c213804f093e 0x182c47788ff1096) (w 0xc600586030c0e 0xc7c07e8b1917f1 0x1b9c40a880714da 0xc405887270ef2)))) (q (q (q (w 0xd65d9853b0016 0xd2009c0070025 0x55400b801b184e 0x3c0098007075e) (w 0x66c10140118022 0x1d9c3d387a30f56 0x4242fb401b8dae 0x4a434f40358e2a)) (q (w 0x128c24f83c308f6 0xd4058860b11ae 0xd1400b82730e8a 0x5546138ad90872) (w 0x44003800f075e 0x113c34e855c806b 0x1eac051800509c2 0x1c5436b87670f46))) (q (q (w 0xebc0aa8c27002e 0xa4201dc007001e 0xfd44778cc10142 0x17dc30182490296) (w 0x5c01d80b10042 0x3c1d78155184e 0xd42578539000e 0xd6003801104e6)) (q (w 0x2c0038073005d 0x4664880350022 0xbe00780130365 0xd600380871a3d) (w 0x6c00580b5011d 0xebc0aa8011002e 0x6e007802f000e 0x2d4476868d11ed))))) (q (q (q (q (w 0x1c0a01dc2351822 0x227c3f3848100c2 0x113c25186a7093e 0x2c430588d70076) (w 0x66c0f4403b802e 0x181c01d86eb0dc6 0x5c10980650162 0x554613802f0022)) (q (w 0x3c00d8007075e 0x106003805e8077 0x17d40ef404f801e 0x201c40a806102ce) (w 0xc40ba80b11372 0x13c00d8c27014e 0x5c0178bb30022 0xebc0aa803b0016))) (q (q (w 0x1b8a018c007001e 0xc437586e70d4e 0x309c01780171766 0x1c00783af02aa) (w 0x4400f803b0036 0x1c00783af02aa 0x6e043813e801f 0x42007c00f0365)) (q (w 0x3e00781490072 0x4665d84670a99 0x312c4a480531805 0x2bac4308984803f) (w 0x1c9c2d88639100e 0xdc1f08152805f 0xc600b8b4f0f32 0x12ac0f782a91505)))) (q (q (q (w 0x6ec2dd8c2111f2 0x1fe401780ad15d6 0x16c43a187cd14da 0x5c00387270f4e) (w 0x3c00382ba805f 0xac46088c20806f 0xc411a801f1a92 0x7e0058017015a)) (q (w 0xa630182a90051 0x1cac018c43f0d4d 0x1c5426487230e4e 0x8e0118a768073) (w 0x1c00b883f11de 0x1c038403b815a 0x2c00f802e809f 0x8d41be87e4803f))) (q (q (w 0x1de43b5877513ea 0xe2017c7670efa 0xdc005802f003e 0x17c2798017009e) (w 0x7e0038127000e 0x17a446f859b0045 0x2b400380170bca 0xdbc22e83a48047)) (q (w 0x5c03f80a1005f 0x10fc61b4037800e 0x1e6401b800b015a 0x1c1028017169e) (w 0x1eac3ce80130ece 0x9a01bc01f0f4e 0xac402c4027800e 0x81405680031a92)))))) (q (q (q (q (q (w 0x9c0058013000e 0xdf463e81ca8073 0x1dac3b789f51222 0x5c01c872f0ee2) (w 0xdc0038205003e 0xa01bc0270026 0xdc3bc8517015a 0x81400980270016)) (q (w 0x10e40084003800e 0xcac01780a1086a 0x2d3c3cc8b8b0c1e 0x343ac86b68023) (w 0x1433d80a1131e 0x1294266866b1072 0x3c008818b0236 0x1c3d1819b09c2))) (q (q (w 0x116c14d4011802e 0x143228657168a 0x4400580ad087e 0x1d9c3d587a30f3a) (w 0xc00b801f000e 0x304461087d08023 0x23bc6018292804f 0x2c44a4860300a6)) (q (w 0x9e11a80270562 0xcac16b835b0091 0x1b2c01e84d10eb2 0x14015894d0cd6) (w 0x3c00b880b1822 0x190c0244005800e 0xa4422b82490eb2 0x180c01e88ef0526)))) (q (q (q (w 0xac40588c231292 0x9c0c584a5000a 0x1c00b8235001e 0x56c31a8080800b) (w 0x1f4402983cb074e 0x8d440087470fde 0x1f0c0298000804f 0x11840ad4001802e)) (q (w 0x8d4476885f1806 0x2c4304895503ce 0x11c1a3805c8057 0x1c940f980010056) (w 0x21bc4aa805b008a 0xac405886030c12 0x600b8235004e 0xe7c054803d032d))) (q (q (w 0x1344266832b09c6 0x17942f489c70b36 0x1d1c60887ef114a 0x115a013c3af1016) (w 0x86441a803d044e 0x2c4301886f17e6 0xe0c0eb80270562 0x62c00684a5033e)) (q (w 0x1405084510002 0x7c279800f000e 0x5c00882350006 0xec01180288003) (w 0x1d1c608894d1896 0x5c11a88011016 0x118414d4005815a 0xec46b8a770fce))))) (q (q (q (q (w 0x2524301860b107e 0x2b400282b10162 0x7c27980010016 0x5c00882350006) (w 0xdf41d383548003 0x1dc439782350ed6 0x252404588c2800b 0x122011c235036e)) (q (w 0x1d8a013c00f129e 0x247c0bf802983f6 0xefc23081850656 0xadc1e1813304de) (w 0x1a9c33b80150572 0x1d64013800b1222 0xf402689f3008e 0x8d427980070046))) (q (q (w 0x13843b8872f002e 0x67405940158efa 0x22ac33580ef099a 0x3c0648017036e) (w 0xf413480188047 0x12940cf81d70046 0x10840c58451001a 0x1cbc0078007002e)) (q (w 0x3605087750ee2 0x1a7414d847d0651 0xcac01440198cae 0xd1c1df817f030a) (w 0x6dc60d803d008e 0xf4c1e880190c1a 0x19dc15c82b70786 0x2c48880ab0d4e)))) (q (q (q (w 0x13840028015001a 0x1dc43b787750efa 0x4411a80010e5e 0x5c00f84f3000e) (w 0x13840b940018006 0x1c8c39580b10336 0x438a87110992 0x600b8003000e)) (q (w 0xbdc230803b0149 0x201c536800b04ee 0x205467887eb0a2e 0x1c39382730ef2) (w 0x7c0018001002e 0x1c0d580018086 0x1124277853c8007 0xc63681390656))) (q (q (w 0x5ac09289db16ae 0xcc00b84310026 0x40c380ad000e 0x2e2c1c589088007) (w 0x108c1f0837513b6 0x1e42488abb1b02 0x61c21f803301a6 0x4003834d01da)) (q (w 0x12ac0b8804a800b 0xaac15986110cc2 0xca42008b44801b 0x1794425863f0d56) (w 0x17ac10d83d307a2 0x161c003800d045a 0x10fc00b819b09c2 0xacc078400d815a))))))) (q (q (q (q (w 0x5c0cd85870556 0x116c3ae4011815a 0x23fc46b8b450662 0x4e056867b0d06) (w 0x7cc1cb81ff1149 0x8b40098b970a4a 0x3402680470022 0x5c21f80ad09c2)) (q (w 0xc534800518da 0x61c27987330f3e 0x564000820701da 0x152001c0010646) (w 0x167410d88a5004a 0x133c34e80af0666 0x66c2708c570b0e 0x1c8c2648235087e))) (q (q (w 0xc3868715040a 0x1c00b80ed040e 0x61c191815700ce 0x2dc00740038002) (w 0xa7c07480d8800b 0x76402b800501ee 0xc007800704c2 0x60d98001069a)) (q (w 0x5a001c0090365 0x392002c0070036 0x4b400740098292 0x18c007400d8002) (w 0x3a008c001002e 0xc04140401390fa 0x1adc01a84e107aa 0x43d187ab0f4e)))) (q (q (q (w 0x7200ac0171372 0x1c05e8073016a 0x16740164019801e 0xfc32b81c10552) (w 0x8dc25081110502 0x304438586cb19f2 0x6e3be88010e8e 0x18343ba88290d85)) (q (w 0x1afc51d865709c2 0xc200dc01b087e 0x227c1ea86cb0d7a 0x2c27989b90036) (w 0x4c00a80190082 0xc00b800d1372 0x20a2005c0010022 0x205438384811582))) (q (q (w 0x1fac3bc8cf10d8e 0x5400c80410016 0x5c008800d1372 0x2e00080130006) (w 0x320c03e872d0ebd 0x26e400283370042 0x5c000800b001a 0x400780090006)) (q (w 0x2ec05a816c8007 0x3c00380010006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h48 h55 h59 h61 h67 h73 h95 h97 h112 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4149 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3613⟩,⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1328 82),(R u48 Z2333 48),Z3830⟩,⟨(R u73 Z656 73),(R u126 Z1545 126),Z2736,Z3954⟩,⟨(R u18 Z891 18),Z1880,(R u126 Z3223 126),Z4051⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1177 u95 95) u119 119),Z2170,Z3647⟩,⟨Z512,(R Z1391 u123 123),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3868⟩,⟨Z714,(R u98 Z1737 98),(R (R Z2881 u55 55) u64 64),Z3974⟩,⟨Z940,(R u98 Z1936 98),Z3359,(R Z4072 u96 96)⟩⟩,⟨⟨Z308,Z1211,(R u48 Z2230 48),Z3721⟩,⟨(R u73 Z550 73),(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3462,Z4103⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u73 Z1277 73),(R u61 Z2286 61),Z3774⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),Z2652,Z3933⟩,⟨(R u48 Z792 48),(R u34 Z1815 34),(R u63 (R u61 Z3135 61) 63),Z4031⟩,⟨Z1058,Z2064,Z3525,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3617⟩,⟨(R u73 (R u65 Z449 65) 73),Z1341,(R u126 Z2361 126),Z3842⟩,⟨Z671,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨(R u82 Z907 82),(R (R Z1900 u69 69) u97 97),Z3319,Z4057⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R (R Z2195 u47 47) u59 59),Z3670⟩,⟨Z529,Z1395,Z2511,Z3881⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),Z3978⟩,⟨Z952,(R u98 Z1943 98),Z3399,(R Z4076 u96 96)⟩⟩,⟨⟨Z315,Z1235,(R u48 Z2236 48),Z3756⟩,⟨Z565,Z1447,Z2604,Z3915⟩,⟨Z777,(R (R Z1795 u67 67) u97 97),Z2968,Z4017⟩,⟨(R u82 Z1000 82),(R u48 Z2016 48),Z3467,Z4108⟩⟩,⟨⟨Z362,(R u18 Z1293 18),Z2307,Z3791⟩,⟨Z622,Z1500,Z2665,Z3937⟩,⟨(R u48 Z796 48),(R u98 Z1829 98),(R u63 (R u61 Z3139 61) 63),Z4036⟩,⟨(R (R Z1074 u69 69) u81 81),Z2091,Z3542,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4160 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u98 Z2148 98),Z3632⟩,⟨Z471,(R (R Z1364 u31 31) u59 59),(R u126 Z2365 126),Z3854⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z3964⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z3326,(R Z4061 u120 120)⟩⟩,⟨⟨Z256,Z1189,(R Z2218 u111 111),Z3684⟩,⟨(R Z533 u9 9),Z1401,(R (R Z2538 u81 81) u97 97),Z3900⟩,⟨Z735,Z1754,(R u61 Z2929 61),Z3985⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1979 u47 47) u55 55),Z3427,Z4083⟩⟩,⟨⟨Z319,(R Z1260 u9 9),Z2253,Z3761⟩,⟨Z590,(R u61 Z1465 61),(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨Z783,(R u34 Z1800 34),(R u126 Z2998 126),Z4022⟩,⟨(R u82 Z1010 82),(R u48 Z2025 48),Z3493,(R Z4112 u124 124)⟩⟩,⟨⟨Z400,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3810⟩,⟨Z634,Z1512,(R (R Z2699 u120 120) u124 124),Z3944⟩,⟨Z808,(R u98 Z1841 98),(R u128 (R u126 Z3215 126) 128),Z4042⟩,⟨(R u18 Z1081 18),(R u73 Z2097 73),Z3560,Z4141⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3639⟩,⟨(R u73 Z486 73),Z1375,(R u48 Z2446 48),Z3862⟩,⟨Z695,(R u34 Z1723 34),(R Z2802 u120 120),Z3969⟩,⟨Z934,(R u34 Z1918 34),Z3335,(R Z4067 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1197,Z2223,Z3704⟩,⟨(R u73 Z542 73),Z1412,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨(R (R Z750 u31 31) u47 47),Z1768,Z2947,Z3995⟩,⟨(R u18 Z973 18),Z1997,Z3439,Z4093⟩⟩,⟨⟨Z335,Z1268,Z2276,Z3765⟩,⟨Z612,Z1479,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R u48 Z787 48),(R u34 Z1811 34),(R (R Z3093 u59 59) u64 64),Z4027⟩,⟨Z1025,Z2041,Z3500,Z4118⟩⟩,⟨⟨Z404,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z648,(R u126 Z1533 126),(R u61 Z2709 61),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),Z1856,(R u128 (R u126 Z3219 126) 128),(R Z4046 u120 120)⟩,⟨(R u18 Z1089 18),(R u73 Z2106 73),Z3577,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4150 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1108 82),(R u34 Z2128 34),Z3614⟩,⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1329 82),(R u48 Z2342 48),Z3831⟩,⟨(R u73 Z657 73),(R u126 Z1546 126),Z2745,Z3955⟩,⟨(R u18 Z894 18),Z1881,(R u126 (R Z3228 u125 125) 126),Z4053⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),Z2179,Z3651⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3869⟩,⟨Z718,(R u98 Z1739 98),(R (R Z2883 u55 55) u64 64),Z3975⟩,⟨Z941,(R u98 Z1937 98),Z3384,(R Z4073 u96 96)⟩⟩,⟨⟨Z309,Z1214,Z2231,Z3722⟩,⟨(R u73 Z551 73),(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R (R Z774 u95 95) u111 111),Z1780,(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z997 82),Z2011,Z3463,Z4104⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u73 Z1280 73),(R u61 Z2293 61),Z3784⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2653,Z3934⟩,⟨(R u48 Z793 48),(R u98 Z1826 98),(R u63 (R u61 Z3136 61) 63),(R Z4032 u124 124)⟩,⟨Z1064,Z2065,Z3536,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4156 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),(R u34 Z2135 34),Z3618⟩,⟨(R u73 (R u65 Z450 65) 73),Z1349,Z2362,Z3847⟩,⟨Z677,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u82 Z909 82),(R (R Z1901 u69 69) u97 97),Z3321,Z4058⟩⟩,⟨⟨(R u1 Z213 1),Z1184,(R (R Z2196 u47 47) u59 59),Z3672⟩,⟨Z530,Z1398,Z2513,Z3895⟩,⟨Z722,Z1746,(R u61 Z2918 61),(R Z3979 u124 124)⟩,⟨Z961,(R u98 Z1948 98),Z3418,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z316,Z1236,(R u48 Z2240 48),Z3758⟩,⟨Z571,(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),(R Z3916 u124 124)⟩,⟨Z778,(R (R Z1796 u67 67) u97 97),Z2969,Z4018⟩,⟨(R u82 Z1007 82),(R u48 Z2019 48),Z3488,Z4109⟩⟩,⟨⟨Z377,(R u18 Z1297 18),Z2309,Z3792⟩,⟨Z628,Z1501,Z2670,(R Z3938 u124 124)⟩,⟨(R u48 Z797 48),(R u98 Z1836 98),(R u63 (R u61 Z3140 61) 63),Z4038⟩,⟨(R (R Z1075 u69 69) u81 81),Z2093,Z3543,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4162 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1135,(R u98 Z2151 98),Z3633⟩,⟨Z472,(R (R Z1366 u31 31) u59 59),(R u126 Z2374 126),Z3858⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),(R u126 Z2787 126),Z3965⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1911 34),Z3327,Z4062⟩⟩,⟨⟨Z287,Z1190,(R (R Z2219 u111 111) u123 123),Z3686⟩,⟨(R Z536 u9 9),Z1403,(R (R Z2539 u81 81) u97 97),Z3901⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,(R u61 Z2931 61),(R Z3987 u96 96)⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),Z3432,Z4087⟩⟩,⟨⟨Z320,Z1262,Z2258,Z3762⟩,⟨Z603,(R u61 Z1466 61),Z2624,Z3923⟩,⟨(R u48 Z784 48),(R u34 Z1801 34),(R Z3015 u124 124),Z4023⟩,⟨(R u82 Z1011 82),(R u48 Z2028 48),Z3495,Z4114⟩⟩,⟨⟨Z401,(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3813⟩,⟨(R Z643 u9 9),Z1514,Z2700,Z3945⟩,⟨Z814,Z1850,(R u128 (R u126 Z3216 126) 128),Z4043⟩,⟨(R u18 Z1083 18),(R u73 Z2100 73),Z3561,Z4142⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3641⟩,⟨(R u73 Z489 73),(R Z1388 u95 95),(R u48 Z2453 48),Z3863⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),Z2872,Z3970⟩,⟨Z935,(R u34 Z1922 34),Z3337,(R Z4068 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1199,(R u48 Z2224 48),Z3706⟩,⟨Z544,Z1413,(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z761,Z1769,Z2948,Z3997⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3445,(R Z4095 u120 120)⟩⟩,⟨⟨Z336,(R u73 Z1271 73),(R u61 Z2282 61),Z3769⟩,⟨Z613,Z1481,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z789,(R u34 Z1812 34),(R (R Z3094 u59 59) u64 64),Z4028⟩,⟨Z1048,Z2044,Z3506,Z4119⟩⟩,⟨⟨Z405,(R u82 Z1319 82),Z2329,Z3826⟩,⟨(R u73 Z650 73),Z1534,(R u61 Z2720 61),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u126 Z3220 126),Z4047⟩,⟨(R u18 Z1094 18),(R u73 Z2109 73),Z3578,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4153,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1109 82),(R u34 Z2131 34),Z3615⟩,⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1331 82),(R u48 Z2344 48),Z3832⟩,⟨Z660,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z3317,Z4054⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3661⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),Z2488,Z3872⟩,⟨Z719,(R u98 Z1740 98),(R (R Z2884 u55 55) u64 64),Z3976⟩,⟨Z948,(R u98 Z1938 98),Z3395,(R Z4074 u96 96)⟩⟩,⟨⟨Z310,(R (R Z1230 u96 96) u120 120),Z2233,Z3724⟩,⟨(R u73 Z554 73),(R (R Z1445 u96 96) u124 124),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R (R Z775 u95 95) u111 111),Z1789,(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),Z3464,Z4106⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1288,(R u61 Z2295 61),Z3787⟩,⟨Z620,(R Z1498 u125 125),Z2655,Z3935⟩,⟨Z794,(R u98 Z1827 98),(R u63 (R u61 Z3137 61) 63),Z4034⟩,⟨(R (R Z1070 u69 69) u81 81),Z2076,Z3539,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4158 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3619⟩,⟨(R u73 (R u65 Z452 65) 73),Z1355,(R u126 Z2363 126),Z3848⟩,⟨Z678,(R (R Z1630 u31 31) u64 64),Z2753,Z3961⟩,⟨(R u82 Z910 82),(R (R Z1903 u69 69) u97 97),Z3324,Z4059⟩⟩,⟨⟨Z247,Z1186,Z2211,Z3680⟩,⟨Z531,Z1399,Z2525,Z3896⟩,⟨Z723,Z1751,(R u61 Z2919 61),Z3981⟩,⟨(R (R Z964 u67 67) u81 81),Z1955,Z3420,Z4079⟩⟩,⟨⟨Z317,Z1239,(R u48 Z2241 48),Z3759⟩,⟨Z572,(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z780,(R (R Z1798 u67 67) u97 97),(R Z2990 u62 62),(R Z4019 u96 96)⟩,⟨(R u82 Z1008 82),(R u48 Z2020 48),Z3489,(R Z4110 u120 120)⟩⟩,⟨⟨Z378,(R u18 Z1299 18),Z2311,Z3794⟩,⟨Z632,Z1502,Z2671,Z3940⟩,⟨Z804,(R u98 Z1837 98),(R (R u61 Z3149 61) u62 62),Z4039⟩,⟨Z1076,(R u73 Z2094 73),Z3553,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4163 u120 120) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,(R u98 Z2154 98),Z3635⟩,⟨(R (R Z483 u2 2) u9 9),(R (R Z1367 u31 31) u59 59),(R u126 Z2375 126),Z3860⟩,⟨Z692,(R u34 (R u1 Z1668 1) 34),(R u126 Z2788 126),(R Z3966 u96 96)⟩,⟨Z917,(R u34 Z1916 34),Z3328,(R Z4063 u124 124)⟩⟩,⟨⟨Z288,Z1191,(R (R Z2221 u111 111) u123 123),Z3688⟩,⟨(R u73 Z539 73),Z1404,Z2541,Z3902⟩,⟨(R (R Z748 u31 31) u47 47),Z1764,(R Z2936 u59 59),Z3989⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),Z3434,Z4088⟩⟩,⟨⟨Z322,Z1265,(R (R Z2270 u112 112) u124 124),Z3763⟩,⟨Z604,(R u61 Z1467 61),Z2636,Z3924⟩,⟨Z785,(R u34 Z1803 34),Z3091,Z4024⟩,⟨(R u82 Z1012 82),(R u48 Z2031 48),Z3496,Z4116⟩⟩,⟨⟨Z402,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3816⟩,⟨(R u73 Z645 73),(R Z1525 u62 62),(R u61 Z2705 61),(R Z3946 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),Z1852,(R u128 (R u126 Z3217 126) 128),Z4044⟩,⟨(R u18 Z1087 18),Z2102,Z3572,Z4143⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3642⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3864⟩,⟨Z709,(R u98 Z1735 98),Z2878,Z3971⟩,⟨Z936,Z1929,Z3339,(R Z4069 u96 96)⟩⟩,⟨⟨Z300,Z1200,(R u48 Z2228 48),Z3716⟩,⟨Z545,Z1423,(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨(R Z771 u95 95),Z1770,Z2958,Z4002⟩,⟨(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3452,Z4097⟩⟩,⟨⟨Z346,(R u73 Z1273 73),(R u61 Z2284 61),Z3771⟩,⟨Z614,Z1490,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R u48 Z790 48),(R u34 Z1813 34),(R (R Z3096 u59 59) u64 64),Z4029⟩,⟨Z1051,(R (R Z2058 u112 112) u120 120),Z3517,(R Z4120 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u82 Z1323 82),(R u48 Z2330 48),Z3828⟩,⟨(R u73 Z651 73),(R u126 Z1535 126),Z2732,Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R u126 Z3221 126),(R Z4048 u124 124)⟩,⟨(R u18 Z1095 18),(R u34 Z2119 34),Z3579,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4154 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),(R u34 Z2132 34),Z3616⟩,⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1334 82),(R Z2354 u62 62),Z3833⟩,⟨(R u73 Z663 73),Z1617,(R (R Z2748 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z906 82),Z1892,Z3318,Z4055⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3665⟩,⟨Z522,Z1394,Z2499,Z3875⟩,⟨Z720,(R u98 Z1742 98),Z2912,(R Z3977 u120 120)⟩,⟨Z950,(R u98 Z1942 98),Z3397,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z314,(R (R Z1234 u96 96) u120 120),(R u48 Z2235 48),Z3745⟩,⟨Z557,(R (R Z1446 u96 96) u124 124),Z2594,(R Z3914 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),Z2965,(R Z4013 u124 124)⟩,⟨(R u82 Z999 82),Z2014,Z3465,Z4107⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R u61 Z2296 61),Z3789⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2664,(R Z3936 u120 120)⟩,⟨(R u48 Z795 48),(R u98 Z1828 98),(R u63 (R u61 Z3138 61) 63),(R Z4035 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2089 u9 9),Z3540,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,(R u98 Z2145 98),Z3620⟩,⟨(R u73 Z455 73),(R (R Z1363 u31 31) u59 59),Z2364,Z3849⟩,⟨Z680,(R (R Z1631 u31 31) u64 64),Z2756,Z3963⟩,⟨(R u82 Z912 82),Z1905,Z3325,Z4060⟩⟩,⟨⟨Z255,Z1187,(R (R Z2217 u111 111) u123 123),Z3683⟩,⟨Z532,Z1400,(R (R Z2537 u81 81) u97 97),Z3897⟩,⟨Z724,Z1752,Z2922,Z3983⟩,⟨(R (R Z966 u67 67) u81 81),Z1958,Z3424,Z4081⟩⟩,⟨⟨Z318,Z1248,(R u48 Z2242 48),Z3760⟩,⟨Z588,(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨(R u48 Z781 48),Z1799,(R u126 Z2997 126),Z4020⟩,⟨(R u82 Z1009 82),Z2021,Z3491,Z4111⟩⟩,⟨⟨Z384,(R u18 Z1302 18),Z2320,Z3800⟩,⟨Z633,Z1503,Z2683,Z3943⟩,⟨Z805,(R u98 Z1839 98),(R u128 (R u126 Z3214 126) 128),Z4040⟩,⟨(R u18 Z1077 18),Z2096,Z3559,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4165 u124 124),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3637⟩,⟨(R (R Z484 u2 2) u9 9),Z1370,(R Z2377 u112 112),Z3861⟩,⟨Z694,(R u34 (R u1 Z1669 1) 34),(R u126 Z2799 126),Z3967⟩,⟨Z922,(R u34 Z1917 34),Z3333,(R Z4065 u96 96)⟩⟩,⟨⟨Z289,Z1192,(R (R Z2222 u111 111) u123 123),Z3689⟩,⟨(R u73 Z541 73),Z1407,(R u34 (R u18 Z2551 18) 34),(R Z3903 u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),Z1765,Z2946,Z3993⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),Z3437,Z4091⟩⟩,⟨⟨Z334,(R u73 Z1267 73),(R (R Z2275 u112 112) u124 124),Z3764⟩,⟨Z610,Z1478,(R (R Z2641 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨(R u48 Z786 48),(R u34 Z1810 34),(R (R Z3092 u59 59) u64 64),Z4026⟩,⟨Z1023,Z2034,Z3498,Z4117⟩⟩,⟨⟨Z403,(R u18 Z1308 18),(R Z2327 u125 125),Z3817⟩,⟨Z647,Z1532,(R u61 Z2708 61),Z3947⟩,⟨(R (R Z829 u96 96) u112 112),Z1854,(R u128 (R u126 Z3218 126) 128),Z4045⟩,⟨(R u18 Z1088 18),(R u73 Z2103 73),Z3575,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1167,Z2166,Z3644⟩,⟨(R Z511 u66 66),(R (R Z1390 u95 95) u123 123),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3866⟩,⟨Z711,(R u98 Z1736 98),(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨Z938,(R u98 Z1932 98),Z3341,(R Z4071 u96 96)⟩⟩,⟨⟨Z303,Z1202,(R u48 Z2229 48),Z3719⟩,⟨Z548,Z1428,(R u98 (R u82 Z2577 82) 98),Z3908⟩,⟨(R Z772 u111 111),Z1777,(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3460,(R Z4099 u124 124)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1274,Z2285,Z3773⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2647,Z3930⟩,⟨Z791,(R u34 Z1814 34),(R Z3097 u64 64),(R Z4030 u120 120)⟩,⟨Z1053,(R (R Z2063 u112 112) u120 120),Z3524,Z4121⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1325 82),(R u48 Z2331 48),Z3829⟩,⟨Z654,(R u126 Z1536 126),Z2733,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,(R u126 Z3222 126),(R Z4050 u96 96)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3602,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
