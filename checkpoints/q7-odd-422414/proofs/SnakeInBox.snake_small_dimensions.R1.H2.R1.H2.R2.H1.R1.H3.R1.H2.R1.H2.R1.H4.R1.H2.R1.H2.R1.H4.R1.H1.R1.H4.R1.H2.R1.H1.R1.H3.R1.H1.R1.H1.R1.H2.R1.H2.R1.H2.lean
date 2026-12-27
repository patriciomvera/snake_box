import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745411214) (lf 12617996333166656798742) (lf 3408183)) (node (lf 13892968591) (lf 136901614297257) (lf 16980353237) (lf 3506547)) (node (lf 119309428007049) (lf 56630687948871) (lf 130307900137643) (lf 10469810204)) (node (lf 319523) (lf 12322848423038629232654) (lf 1892567) (lf 128655343566906))) (node (node (lf 4765048839) (lf 8929043885775664726162) (lf 48934106505241) (lf 3293509)) (node (lf 5570256915) (lf 103916399583387) (lf 14765719712) (lf 3359103)) (node (lf 12550643867) (lf 7047028807) (lf 7315726417) (lf 14362001443)) (node (lf 1876141) (lf 14027399313) (lf 68727329235005) (lf 128656685744206))) (node (node (lf 2885804043) (lf 16443220149) (lf 52233044189267) (lf 3539287)) (node (lf 117108525703317) (lf 139100906021045) (lf 1876195) (lf 14630912090)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 16443662515) (lf 12215238710)) (node (lf 8486322021408760414342) (lf 120410953375891) (lf 3227907) (lf 133055537627226))) (node (node (lf 918828892453707914) (lf 12282388647) (lf 1810525) (lf 3506535)) (node (lf 12282159251) (lf 1441185969646010400) (lf 8121032807) (lf 119856968712216)) (node (lf 10738647182) (lf 1679437) (lf 139104933028083) (lf 117659958689846)) (node (lf 129205167055019) (lf 14295916693) (lf 3227941) (lf 138553901154406)))) (node (node (node (lf 1138823) (lf 63225610018867) (lf 119311441748119) (lf 3391803)) (node (lf 720655664502898824) (lf 1116994424628740264) (lf 16980353181) (lf 3375481)) (node (lf 7969822190145161576584) (lf 98531217821732469624815622) (lf 129758144315562) (lf 133051376877596)) (node (lf 1368227) (lf 114363102478534) (lf 2039929) (lf 13825065027))) (node (node (lf 13355835527) (lf 7852171315) (lf 12691900403601361141784) (lf 3342667)) (node (lf 12013707411) (lf 103366643761306) (lf 63229100089443) (lf 3473791)) (node (lf 120409073885339) (lf 14027399367) (lf 202317388120144) (lf 1876003)) (node (lf 56628540137479) (lf 63227757764691) (lf 1711436585126035516) (lf 119861129461846))) (node (node (lf 9597722763) (lf 31339772698647) (lf 12765570287955625000986) (lf 3440987)) (node (lf 1237015) (lf 139100905971869) (lf 1892455) (lf 15704653930)) (node (lf 8117288054694580748428) (lf 120410416455883) (lf 1099011914909499570) (lf 14362722390)) (node (lf 12416524425) (lf 1089988771796639890) (lf 3350935) (lf 15436914790))) (node (node (lf 113809185431691) (lf 1515577) (lf 51133398229021) (lf 3457387)) (node (lf 14429905047) (lf 811075) (lf 13282196222757368004680) (lf 133051108442136)) (node (lf 158331889221656) (lf 14027432139) (lf 9298276040563618513108) (lf 126456051843126)) (node (lf 8633913991695816810658) (lf 16443482325) (lf 3162407) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3375425)) (node (lf 936836693155233928) (lf 33539064487963) (lf 6376087631) (lf 3473785)) (node (lf 32437539397643) (lf 127008023109831) (lf 7315742797) (lf 1425571)) (node (lf 160535408967714) (lf 113813011087502) (lf 1693419988130267224) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 93091568025198314593337364) (lf 14564384921) (lf 3490127)) (node (lf 14161207443) (lf 4094124061) (lf 1053968771944571042) (lf 10470162460)) (node (lf 14698111115) (lf 14564335817) (lf 64329148424243) (lf 15704342563)) (node (lf 96218610196615) (lf 63228026183699) (lf 139104597409980) (lf 128657222615126))) (node (node (lf 13624270987) (lf 11437260579666835849238) (lf 121510733439131) (lf 3514795)) (node (lf 47830433718279) (lf 1135011022027194524) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 10805797015) (lf 129207314800843) (lf 66528306159669) (lf 15436464230)) (node (lf 1342104577679573002) (lf 5973385299) (lf 3514795) (lf 16242221170))) (node (node (lf 13892722831) (lf 8120639543) (lf 14832853205) (lf 3408241)) (node (lf 119307280507029) (lf 1745097) (lf 59930565173323) (lf 10940022812)) (node (lf 10805780625) (lf 15906513101) (lf 9298276040562678857908) (lf 138550679928886)) (node (lf 15906218155) (lf 52232775721043) (lf 3244331) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 1777753) (lf 3522881)) (node (lf 1812127763) (lf 11584834534455803985946) (lf 14832771233) (lf 3391869)) (node (lf 50031738707979) (lf 1035941177416278150) (lf 139104127639725) (lf 12483584058)) (node (lf 1417385) (lf 14027448525) (lf 16712114393) (lf 117661569302606))) (node (node (lf 900812294115631238) (lf 12685090997) (lf 14564270233) (lf 3408215)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 827491) (lf 12214992950)) (node (lf 8043618171440365453450) (lf 1663051) (lf 1666395641519685682) (lf 16643981347)) (node (lf 127005875364007) (lf 118211795902611) (lf 778303) (lf 14630559834))) (node (node (lf 86321394720907) (lf 12416639155) (lf 990912328639266970) (lf 3359079)) (node (lf 10268893331) (lf 499769) (lf 15504007335) (lf 102264782405656)) (node (lf 87971266216078) (lf 1053962173398221003) (lf 68727597867061) (lf 16912859260)) (node (lf 129204361732267) (lf 7852499029) (lf 3244315) (lf 16913309820))) (node (node (lf 113811198697611) (lf 8120639513) (lf 139103053766869) (lf 3539313)) (node (lf 119309428007063) (lf 1876181) (lf 1630362445917470762) (lf 10469531676)) (node (lf 10805813401) (lf 1695823) (lf 2039991) (lf 119859250413626)) (node (lf 96218677297294) (lf 48934106488855) (lf 3195187) (lf 96218677297294))))) (node (node (node (node (lf 548871) (lf 96218677297294) (lf 12617996332616565440534) (lf 3424567)) (node (lf 7600842263877932630150) (lf 136901614280857) (lf 14832803997) (lf 3277173)) (node (lf 6789122479188201341064) (lf 47834057990151) (lf 129207851638955) (lf 15369207836)) (node (lf 352291) (lf 114912858300615) (lf 1892535) (lf 133053390143546))) (node (node (lf 9597689991) (lf 3825639475) (lf 66526426882073) (lf 3342661)) (node (lf 5570453523) (lf 102816351084699) (lf 14765654176) (lf 3383707)) (node (lf 14698127515) (lf 5973352521) (lf 893033) (lf 14362632278)) (node (lf 1876149) (lf 941365585509941392) (lf 1711436585663037532) (lf 133054732320846))) (node (node (lf 2885902347) (lf 16443154581) (lf 51133398278219) (lf 3178841)) (node (lf 954862087250813074) (lf 103916399599773) (lf 1908965) (lf 1179749)) (node (lf 121506572230805) (lf 50033081278475) (lf 134706483716307) (lf 12483674170)) (node (lf 8486322024707295297670) (lf 133605361344659) (lf 3260675) (lf 136354072559706))) (node (node (lf 1171471) (lf 12282388631) (lf 68725718605909) (lf 3342697)) (node (lf 14429642899) (lf 581699) (lf 7047274569) (lf 15369175064)) (node (lf 10335993998) (lf 6241755211) (lf 139104664576213) (lf 119858981978166)) (node (lf 129204361715851) (lf 14832836821) (lf 3260709) (lf 133056611369066)))) (node (node (node (lf 1204359) (lf 63225878454323) (lf 14564384967) (lf 3506491)) (node (lf 7674566190327676371080) (lf 1116994424628740248) (lf 139103053717661) (lf 3408249)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 129207784521898) (lf 136349911810076)) (node (lf 1400995) (lf 936862535504150670) (lf 66528306077785) (lf 14362001475))) (node (node (lf 11208417415) (lf 4094107701) (lf 14564384981) (lf 3408207)) (node (lf 14161191059) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3506559)) (node (lf 12550627475) (lf 14564270279) (lf 1990771) (lf 1876131)) (node (lf 1324087979878400006) (lf 63228026200147) (lf 139104664395965) (lf 14362124374))) (node (node (lf 10403029131) (lf 30239992635415) (lf 12765570287955624935450) (lf 3473755)) (node (lf 30238247673875) (lf 139100905906333) (lf 57731273482311) (lf 16241524850)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 2007157) (lf 14631157850)) (node (lf 1044936279962468488) (lf 1089990970819895442) (lf 3416479) (lf 15704342629))) (node (node (lf 9731956871) (lf 3825655861) (lf 68725718605853) (lf 3506539)) (node (lf 7896026202252887867526) (lf 630857) (lf 1117020816129425608) (lf 136349643374616)) (node (lf 10805813401) (lf 14832738507) (lf 9298276040563618513076) (lf 128655075131446)) (node (lf 8633859947400709554314) (lf 14832803989) (lf 3211559) (lf 138554706460786)))) (node (node (node (lf 1335443) (lf 92487031301390908245950482) (lf 14430134423) (lf 3408193)) (node (lf 936836693155217544) (lf 33539064422427) (lf 6376054863) (lf 3187075)) (node (lf 50029725442059) (lf 118211393151111) (lf 68726792478797) (lf 12214255651)) (node (lf 1384611) (lf 1712209) (lf 1693419988130267192) (lf 15704342595))) (node (node (lf 92918464454791) (lf 12416622771) (lf 16711885013) (lf 3162451)) (node (lf 12013756563) (lf 8389107771) (lf 1089997568963535010) (lf 1179683)) (node (lf 14698373275) (lf 15638077641) (lf 63228563054643) (lf 15704809578)) (node (lf 127005338443943) (lf 102157552558725185994768402) (lf 139104597278908) (lf 133055269191766))) (node (node (lf 11476885643) (lf 11437260579116744491030) (lf 121510733373595) (lf 3162467)) (node (lf 47832447000599) (lf 516155) (lf 1612345848116297766) (lf 10939990040)) (node (lf 10805797007) (lf 120410416439435) (lf 68727329415253) (lf 15704899690)) (node (lf 1342130965958639626) (lf 6241820755) (lf 3547567) (lf 16643981413))) (node (node (lf 113811198713999) (lf 66524279136281) (lf 14832853197) (lf 3441009)) (node (lf 101715631349911) (lf 1876169) (lf 59930565173291) (lf 11678220316)) (node (lf 1319065) (lf 14027432077) (lf 2040051) (lf 12482797626)) (node (lf 12684992653) (lf 48934106587207) (lf 3309867) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 66526426882133) (lf 3547567)) (node (lf 3422740499) (lf 11584834533905444192282) (lf 14564335777) (lf 3416479)) (node (lf 10404224881745549475850) (lf 1035945575462789254) (lf 139104127393965) (lf 1335363)) (node (lf 1482921) (lf 14027448521) (lf 1121530463204868280) (lf 119860592590926))) (node (node (lf 900812294652559497) (lf 12416622741) (lf 16711884953) (lf 3424599)) (node (lf 29139004497941) (lf 8389107741) (lf 860261) (lf 12483428410)) (node (lf 1286173) (lf 50033081294923) (lf 1666395090623021106) (lf 16644333688)) (node (lf 127005338427527) (lf 133605361361107) (lf 25636356158) (lf 15369715802))) (node (node (lf 112710479093899) (lf 101717107859607) (lf 120960977617050) (lf 3408231)) (node (lf 10268893319) (lf 4094107681) (lf 15503777959) (lf 10201096216)) (node (lf 87971266216078) (lf 981897982156300426) (lf 112434528969722038816768052) (lf 102266795671606)) (node (lf 102815948431499) (lf 14564368595) (lf 3522845) (lf 128658296356966))) (node (node (lf 11745222791) (lf 101717107974297) (lf 121510733455517) (lf 3359091)) (node (lf 88520954912905) (lf 125358554317000) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 10805813393) (lf 12322848423588720623686) (lf 1990887) (lf 12483076154)) (node (lf 11745444006) (lf 52232641470487) (lf 3277107) (lf 11745444006))))) (node (node (node (node (lf 548883) (lf 1466419) (lf 119311441748167) (lf 3522871)) (node (lf 114908697059469) (lf 136901614182553) (lf 16980353229) (lf 3342709)) (node (lf 7969714099905612644488) (lf 56630151012359) (lf 129758144512202) (lf 126454307012636)) (node (lf 417827) (lf 114912858300559) (lf 1761463) (lf 136351925076026))) (node (node (lf 10134610055) (lf 4094074931) (lf 66526426865689) (lf 3162439)) (node (lf 10134659219) (lf 103366643826858) (lf 14497218720) (lf 3408255)) (node (lf 120407060603027) (lf 7047094345) (lf 893009) (lf 14630469667)) (node (lf 1026919682631073954) (lf 1728595) (lf 1711436585663037500) (lf 136353267253326))) (node (node (lf 5033385995) (lf 1499191) (lf 52232909905995) (lf 3359067)) (node (lf 954862087519248530) (lf 139100906021037) (lf 1941733) (lf 1876112)) (node (lf 121506572230797) (lf 58829174300683) (lf 134706483585203) (lf 1425475)) (node (lf 12416524455) (lf 1089990970954121427) (lf 3293443) (lf 138553095848026))) (node (node (lf 9731956875) (lf 12282290327) (lf 51133398294557) (lf 3359083)) (node (lf 12282159239) (lf 614467) (lf 66527500755017) (lf 126454038577176)) (node (lf 1318945) (lf 6241787981) (lf 139104933028053) (lf 12214640694)) (node (lf 129205167022219) (lf 16443449557) (lf 3309861) (lf 136355146301546)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 119311441649815) (lf 3522875)) (node (lf 936828446616682632) (lf 1116994424628641944) (lf 9298154428528259072156) (lf 3424633)) (node (lf 1269787) (lf 127007486189767) (lf 1941613) (lf 138548935098396)) (node (lf 1466531) (lf 114363102478478) (lf 66528305946681) (lf 14630469699))) (node (node (lf 13355901063) (lf 7852204085) (lf 14564384969) (lf 3440975)) (node (lf 10403111059) (lf 1548349) (lf 106994141370980030466244642) (lf 3539327)) (node (lf 14698111123) (lf 15638012103) (lf 64329148555347) (lf 15435874339)) (node (lf 1324114368157466630) (lf 63228026216531) (lf 139104127525053) (lf 15369683030))) (node (node (lf 10403045515) (lf 11437260579666835947558) (lf 12765570287405265141786) (lf 3490139)) (node (lf 47830433718291) (lf 851282596235411612) (lf 57731273482279) (lf 16644178040)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 68727597867123) (lf 1425509)) (node (lf 1400875) (lf 1089990970954113170) (lf 3449251) (lf 15705350250))) (node (node (lf 113809185431687) (lf 66524279136309) (lf 68725718556701) (lf 3285391)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1117020815994978472) (lf 138548666662936)) (node (lf 10805813393) (lf 15906480331) (lf 9150688575524852891828) (lf 133053121708086)) (node (lf 8633913990596238000266) (lf 9003002018649834406036) (lf 3326247) (lf 138555109113976)))) (node (node (node (lf 89070240874630) (lf 102816485367955) (lf 14430036119) (lf 3440961)) (node (lf 1204243) (lf 11584834534455804051498) (lf 14832836817) (lf 3219847)) (node (lf 50031738724379) (lf 127007486173319) (lf 8389501005) (lf 12215148598)) (node (lf 1417379) (lf 5436465229) (lf 1693419988130136120) (lf 16241279043))) (node (node (lf 92919001391241) (lf 12685058227) (lf 14564368537) (lf 3342675)) (node (lf 14161240211) (lf 68723570860085) (lf 1089999767986790562) (lf 1335440)) (node (lf 120409073868947) (lf 14027399305) (lf 1666395641519816786) (lf 16241279011)) (node (lf 100616656707719) (lf 102158438020455122562727954) (lf 139104060407996) (lf 136353804124246))) (node (node (lf 13624369291) (lf 101717107957927) (lf 120410684874907) (lf 3309923)) (node (lf 47832446984211) (lf 516151) (lf 1612345848116068390) (lf 11678187544)) (node (lf 10805764239) (lf 129206509461643) (lf 68727329415221) (lf 16241770610)) (node (lf 102816082665643) (lf 7852433491) (lf 3383707) (lf 16644874360))) (node (node (lf 11745222795) (lf 3825639449) (lf 16980353243) (lf 3457393)) (node (lf 101715094462601) (lf 1745101) (lf 58830516477995) (lf 100066027552796)) (node (lf 1319057) (lf 15906611405) (lf 2040039) (lf 113262180548666)) (node (lf 15906349229) (lf 52232775721031) (lf 3326251) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 133603213598867) (lf 48934106603545) (lf 3178821)) (node (lf 5570224147) (lf 103916399648939) (lf 14765719760) (lf 3441021)) (node (lf 10537361555) (lf 1646665) (lf 1067481769849749676) (lf 13825064995)) (node (lf 1876137) (lf 14027448465) (lf 2072701) (lf 15369617486))) (node (node (lf 1138699) (lf 16443187381) (lf 9150562459341049888920) (lf 3473751)) (node (lf 86321931657363) (lf 68723570810909) (lf 893029) (lf 13825605710)) (node (lf 51129505521691) (lf 58829174317131) (lf 16443662563) (lf 16912449571)) (node (lf 6715398561535624495238) (lf 120410819158163) (lf 3162371) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 12416639143) (lf 120960977551514) (lf 3424615)) (node (lf 12282175639) (lf 499745) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 10738679958) (lf 1053955576194228362) (lf 112434676543674628493180980) (lf 12214362166)) (node (lf 129205167038635) (lf 14832804051) (lf 3293473) (lf 133056342933606))) (node (node (lf 13892706439) (lf 136901614297269) (lf 139103053766861) (lf 3391859)) (node (lf 101715631349909) (lf 1630279) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 10805780625) (lf 12322848423588720623630) (lf 1990871) (lf 15369453626)) (node (lf 96218677297294) (lf 12617996333166656897094) (lf 3391797) (lf 96218677297294))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 14564384979) (lf 3359035)) (node (lf 114908697059465) (lf 833265998702641304) (lf 14832738461) (lf 3252619)) (node (lf 7969822190145161576596) (lf 98530627489893313900199942) (lf 129758144512170) (lf 128653330300956)) (node (lf 811043) (lf 114912858267791) (lf 1117025763931635894) (lf 138550948364346))) (node (node (lf 11208351879) (lf 3557187605) (lf 66526426767385) (lf 3342663)) (node (lf 10403094675) (lf 103366643826842) (lf 1859683) (lf 3441023)) (node (lf 102814874558603) (lf 7047159881) (lf 860241) (lf 14631067738)) (node (lf 1368103) (lf 50033618231379) (lf 1711436585662906428) (lf 138552290541646))) (node (node (lf 5033517067) (lf 31339772796951) (lf 12765570287955625001034) (lf 3391835)) (node (lf 954862087519273109) (lf 139100906021021) (lf 2007269) (lf 15436218470)) (node (lf 121508719763613) (lf 99739700883462732043010058) (lf 16309313747) (lf 13825851470)) (node (lf 15637749927) (lf 981902380739747986) (lf 3326211) (lf 15435874405))) (node (node (lf 96216999387275) (lf 828762948696850582) (lf 68725718605901) (lf 3391851)) (node (lf 14429642887) (lf 680003) (lf 8121032777) (lf 128653061865496)) (node (lf 2214830105) (lf 7315628109) (lf 139104664330421) (lf 15369420854)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3326245) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 14564384919) (lf 3350935)) (node (lf 936836693155233932) (lf 1531963) (lf 6376087639) (lf 3449251)) (node (lf 50029725442067) (lf 113812943986823) (lf 8389501035) (lf 1425443)) (node (lf 1859747) (lf 114363102445710) (lf 66527500640313) (lf 1876035))) (node (node (lf 13356032135) (lf 7852236853) (lf 16711885015) (lf 3457359)) (node (lf 12013723795) (lf 4094124085) (lf 133606435250403) (lf 10201727000)) (node (lf 12550627467) (lf 13490512009) (lf 64329148555315) (lf 15436374118)) (node (lf 100617059377319) (lf 50033618214931) (lf 139104597410012) (lf 126458199326806))) (node (node (lf 11476787339) (lf 11437260579666835947542) (lf 121510733439179) (lf 3318163)) (node (lf 30238247673863) (lf 1135011022429913260) (lf 56631493189671) (lf 16912613500)) (node (lf 8117414157133615890572) (lf 129207314784459) (lf 66528306159701) (lf 1876142)) (node (lf 58827831861259) (lf 1744981) (lf 3482023) (lf 16241279077))) (node (node (lf 11745239183) (lf 3825655833) (lf 68725718491165) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 1925227) (lf 10469269532)) (node (lf 1319069) (lf 14832771277) (lf 9298262528114529304756) (lf 136351656640566)) (node (lf 12684992683) (lf 1761367) (lf 3162411) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 133603213615283) (lf 972895731106496662) (lf 3473729)) (node (lf 3422724115) (lf 11584834534455804051482) (lf 14832836769) (lf 3375485)) (node (lf 50031738707987) (lf 1035945575865450695) (lf 139104127639757) (lf 12482723875)) (node (lf 1482915) (lf 5436465225) (lf 1693419987324829752) (lf 16643981379))) (node (node (lf 110512261243017) (lf 16443154611) (lf 16711885001) (lf 3359063)) (node (lf 14161436819) (lf 68723570860061) (lf 1876069) (lf 1425552)) (node (lf 120409073868939) (lf 14564270217) (lf 1666395641519816754) (lf 16241680498)) (node (lf 100617059360903) (lf 120410953392339) (lf 1139544861982818492) (lf 138552827412566))) (node (node (lf 13624500363) (lf 101717107957911) (lf 120960977617098) (lf 3342691)) (node (lf 47832446984199) (lf 4228341815) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 10403111055) (lf 129207314768011) (lf 68727597867093) (lf 16644423800)) (node (lf 96218878664843) (lf 7852466261) (lf 3522841) (lf 16912449637))) (node (node (lf 13892706443) (lf 8120639541) (lf 14832853149) (lf 3482023)) (node (lf 119307280507017) (lf 1876173) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 88521223381137) (lf 14832738445) (lf 2040023) (lf 117660227125306)) (node (lf 96218744414351) (lf 52232775720983) (lf 3162419) (lf 96218744414351)))) (node (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 66526426882121) (lf 3227973)) (node (lf 3422773267) (lf 103916399648923) (lf 120960776274080) (lf 3539325)) (node (lf 10537361547) (lf 5973286983) (lf 1135037413527748780) (lf 13825761358)) (node (lf 1482925) (lf 14027432081) (lf 68727329366077) (lf 126457662455886))) (node (node (lf 1812062219) (lf 12685058197) (lf 1794139) (lf 3490135)) (node (lf 117108257235091) (lf 103916399665309) (lf 958565) (lf 14362476630)) (node (lf 51129237069845) (lf 58829979623499) (lf 16443662547) (lf 16912769148)) (node (lf 8486285992611741450374) (lf 133605361377491) (lf 3187075) (lf 128657491050586))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 120410617757850) (lf 3457383)) (node (lf 14429659287) (lf 466977) (lf 1908841) (lf 117657945423896)) (node (lf 10738679950) (lf 1053962173263995018) (lf 112434676557187076642734132) (lf 113261912113206)) (node (lf 102816082649227) (lf 16443416787) (lf 3178789) (lf 136354877866086))) (node (node (lf 113811198697607) (lf 101717107875993) (lf 139103053766813) (lf 3424627)) (node (lf 119309428007061) (lf 47834058006599) (lf 130307900334283) (lf 119857237147676)) (node (lf 1335331) (lf 12322848423588720590862) (lf 1990839) (lf 126456320278586)) (node (lf 11745443982) (lf 12617996333166656897046) (lf 3359031) (lf 11745443982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe0c0818709a5 0xe323f8c33105f5 0x19623f9c3910652 0x1a8c30847f58d46) (w 0x18662e986188fef 0x1a323fcc10d054d 0x1ff630a87fb8d1e 0x1a343ffc68f0ce5)) (q (w 0x200e16a87409003 0x201603f806d0d6d 0x16ea403c4e10b21 0x1a842dd48098d56) (w 0x2036344880b8baa 0x1652407c6a30d11 0x204613885cd0d1a 0x1a22409c6a30d41))) (q (q (w 0x1a8c30348158fea 0x197e2e7865e8c0f 0x204c344481789ae 0x206640688069027) (w 0x115a407c80f0bfd 0xda43f8481b86a2 0x19ba40fc38f103b 0x80a410c6a10d46)) (q (w 0x4740af482383c2 0x16ec2e986ac904b 0x20a6158870a904f 0x582415c08103fd) (w 0xb543ad482d81b6 0x207c1c8482f85a6 0x20c61698742903f 0x20ce0c6821d0029)))) (q (q (q (w 0x17da41ac17502c1 0x64410985df0d26 0x17de07481628427 0x169241bc2710499) (w 0x1fe241cc559056a 0x181c30847f9855a 0x1bec1a887069077 0xf6c40e483d8dfe)) (q (w 0x117422d84a10946 0x210621c84a4907f 0x572421c0df02c1 0x2043cc484581be) (w 0x211e0ae815f01be 0x52424c08102bd 0x213603a884b8e46 0x213e21880df0209))) (q (q (w 0x21463a080810ebd 0x1c54429c0750029 0x214c3ac48558e82 0x175434b48538e7e) (w 0x216633b862e90af 0x18c242dc43b0b35 0x173430146318ca2 0x1a6434d86128c07)) (q (w 0x217e351864490bb 0x18222e8c5d10c15 0x1744326460b8d36 0x1c9e39380148ba3) (w 0x1eda430c85f0d2d 0x52431c7c5091e 0x1c6400a48658e7e 0x219e08e811f0e33))))) (q (q (q (q (w 0x179c17685c90c45 0x21ae1cd82fa90d3 0x128425284850902 0x21be188838890db) (w 0x16ea435c47310d5 0xe6425148718d4e 0x10e421a82fb090a 0x209c302487390da)) (q (w 0x121424082fa904f 0x11f41a4845c90eb 0x1eec439879a90ef 0x1d2c040879a90f3) (w 0x124424987a890f7 0x21fe439879890fb 0x220624784910f5a 0x52427c173109d))) (q (q (w 0x10541c8488380ee 0x221e1cc82fa910b 0x22263b0848f0ec5 0x222e3d6848f0f75) (w 0xbec395c72b0029 0x4b40988014911b 0x124c39187a9111f 0x1a8c2ff48918922)) (q (w 0x224e3fe85948bff 0x94444ac5ff0c21 0x131426385ae912f 0x128c22b881d1133) (w 0x1a3c31d489b88ea 0x227e3518636913b 0xdc42d748a18d12 0x52451c2fb0ada)))) (q (q (q (w 0x227431647158e2a 0x229e13887b4914b 0x11f417d48a98ec2 0x22ae34d869888fb) (w 0x57a456c08102c5 0x21e2457c12f00ee 0x1c8c0d2487988ea 0x187417647238f5a)) (q (w 0x1f6439f81a49163 0x6442e485e68e7f 0x179e058845a8b93 0x572459c07502bd) (w 0x22de09588b581b2 0x22e615380530549 0x1d1a45dc13302c5 0x1c9a45ec07700ea))) (q (q (w 0x22fe099812f0256 0x58a460c1e103f5 0x52461c12f00ea 0x1802462c12f0256) (w 0x232614b88c78c16 0x191a465c12d02b9 0x233631c86478d36 0x197426a48cf8892)) (q (w 0xdac17d48d18b9a 0x234e1cc84a30712 0x1ef246ac1b90405 0x23663ee88d7875a) (w 0x236e15982b10e19 0x23763bf82b10e09 0x237e38482b10f05 0x238637982bb0eb1)))))) (q (q (q (q (q (w 0x52471c4e109a9 0x50c06248e58e22 0x520a1c0a707d6 0x77c0ff471f8e3e) (w 0x6fa474c07911cf 0x194435541bf8312 0x173e2e786748d57 0x23ae0f781f50a11)) (q (w 0x23b626283710a3d 0x1a24477c6a30cc9 0x14a4400859691e3 0x23d618a838e91e7) (w 0xa2a47bc4db0401 0x1692145c28d0336 0x1a3c33f428d89e6 0x19fe351867a89e7))) (q (q (w 0x199247cc16b02b9 0xa9a332c2e10fee 0x97410047f78432 0x23ee28785a884bb) (w 0x169c42ec85d05c1 0x1a5a47fc2bb11fb 0x215c33d490191de 0x83415b85370b4e)) (q (w 0x240e189839090af 0x1a72482c6890b2d 0x173634685a70b9a 0x1b2c483c57d0d7d) (w 0x16042be87dc9213 0x1ebc2bd87b29217 0x1384479490d9216 0x8e415348f38a1e)))) (q (q (q (w 0x22ac34542338466 0x24462c985a3121f 0x244e170883b052d 0x165248ac6930b79) (w 0x1a6c33e454f8a9e 0x16541fb824e922f 0x17542e586890c02 0x172e2dc867b0cfa)) (q (w 0xfc4127880f0b29 0x16e42e5853907f6 0x15342ba87b487f7 0x172e48687b70f5e) (w 0x180633e869b0cb5 0x196e3ef85810f69 0x196c2ba85770f5d 0x19ee13887e48cb7))) (q (q (w 0x19f62b985770f65 0x19f43f4857d0f69 0x16fc2de80068cfb 0x16fe194831a8b7b) (w 0x3ac1c8838d0b06 0x203e004800f06a6 0x58a338c8ab0ce1 0xb41c7480f901e)) (q (w 0x4b42f381629233 0x203e098880e8bcf 0xe3248dc54d0a71 0x16922dfc3910b7e) (w 0x80a48ec2b30a1e 0x1baa48fc1890316 0xa62490c26f04e2 0x16e415982e11076))))) (q (q (q (q (w 0x248e13887409077 0x168a492c13308b5 0x240427e49278a1e 0x24a628784f69203) (w 0x24ae2dc820d0535 0x169a2e9c5d30c19 0x15dc3d2492d8a9a 0x1304259492f8f32)) (q (w 0x1f40b04931831e 0x14c02a850a9267 0x24de0e68298926b 0x142a49cc3510721) (w 0xfea49dc04f00a2 0x1af21fdc20d0a9a 0x13842cb493d80de 0x16e41588912927f))) (q (q (w 0x25060f081fe9227 0x250e2a582ad0b65 0x14ea4a2c20d1225 0x15cc2594947841a) (w 0x160c25949498aea 0x23140f3494b8afe 0x584029807d0102 0x11f24a6c18b02ba)) (q (w 0x2c40ae447d88f2 0x25461f2856c929f 0x254e1708895049d 0x19a24aac13508b5) (w 0x9042d746698cee 0x7bc0ff49578b6a 0x256e015820092b3 0x247e00a891f0e21)))) (q (q (q (w 0x16ba4aec20d052d 0x1a6c333495f8a1a 0x58c209845e8ccf 0x11e41dd845692c3) (w 0x152411a821e92c7 0xf224b2c57f0b66 0x12a433e496787be 0x174c14a467d8cb6)) (q (w 0x25ae1f485b492d3 0x1874319c6930c65 0x25be17683b312db 0x25c604080710d6d) (w 0x1e9a4b9c54b0b29 0x11c443549758a9a 0x25de25084a510d7 0x25e603e808111c9))) (q (q (w 0x1c62416c07d1059 0x734155497b825a 0x25fe347865c92fb 0xbea4c0c3110721) (w 0xf8c17d498388e6 0x261e040838c930b 0xbea4c4c3e505f5 0x128a4c5c42b085a)) (q (w 0x10dc17d498d82de 0x113c4c58416931f 0x11c44c1499186d6 0x265621185949327) (w 0x13ea4cbc1e30405 0xe6c44349998cd2 0x266e0408390910f 0x2676393848f1095))))))) (q (q (q (q (q (q (w 0x1eea369c6d30029 0x16a24cfc79d0922 0x18722eac5d50d2e 0x24561768007122a) (w 0x15c62d582410ae1 0x26863d284910f85 0x1c7a0c9c1930029 0x57a4d1c7270922)) (q (w 0x12443af49a580ca 0x124437049a78ec6 0xdbc25049a98dba 0xbd421e89ab894a) (w 0x123c3cc49ad85de 0x1e724d7c87d0f36 0x212a4d8c7ad0926 0x6424d9c71f0926))) (q (q (w 0xcc4250486990d2 0x26de23a89b58946 0x1af24dcc3e50b5d 0x1d224ddc6bf0926) (w 0x1bf24dec7470926 0x1ef24dfc7a9022a 0x1d2a4e0c7af091e 0x1b824e1c749091e)) (q (w 0x57a4e2c6df091e 0x12c24e3c06502ea 0x2c407544b18982 0x272e0ba86b69393) (w 0xe224e6c173116d 0x1d1c44389cf86a2 0x1d3c25787510602 0x11d42d949d185fa)))) (q (q (q (w 0x117c1b5845a93a7 0x16ec409859493ab 0x1a924ebc54d1027 0x16ec22389d98c8e) (w 0x15f42c084b293b7 0xcec1a189148967 0x115c02a835c8677 0xaec17049dd88b6)) (q (w 0x224e44982e093bf 0x1274250817b0745 0xa9a4f0c2f505e2 0x200c2dd49e38266) (w 0x111c2ea864493cb 0xebc1d389148bab 0x10e421a82fa875f 0x263e219898e93cf))) (q (q (w 0x27a602a804d0719 0x14124f5c1c90071 0x5c40b049ed8a2e 0x17962f2819093df) (w 0x16a41eb822f10d1 0x57a117c6970b46 0x209c12749f18246 0x1940b88158904f)) (q (w 0x30606086f293e7 0x24fa4fac17d0d6d 0x18dc35189f78d12 0x138426849f98802) (w 0x27f616a824e93f7 0x27fe347865d13f5 0x18fa500c5bb0d4e 0x16ea355c5bb0d56))))) (q (q (q (q (w 0x1a2c4034a038d4a 0x1a92502c6990d36 0x16ec503c6990d36 0xbb2505c5a31413) (w 0x20542cb46238c46 0x248c3a884e109a2 0x1a603486b6902b 0x14f428f81f10a15)) (q (w 0x412506c2f50ac6 0x2fc0b9810713d6 0x165c20c84230daa 0xe7435b40bf9246) (w 0x15f418d838913d7 0x28460b2815c941f 0x16a2509c6510c7d 0xe8a503c5bb140e))) (q (q (w 0x129c40a4a1582ea 0x12041178758902b 0x1adc0be849f08c2 0x19bc2948393072a) (w 0x138426886590d46 0x10643a6870f0e8a 0x11ac06083ec845f 0x129c11740c188c2)) (q (w 0x28363a78a0c845f 0xa7410f800f03cd 0x147c43a85b3046a 0x285e2a4850b03e2) (w 0xbd43a78711102a 0x1d5c1808a0d102b 0x1d1c2be87490ae6 0x28362bf8751141e)))) (q (q (q (w 0x285a50cc9f50941 0x14343a78711045e 0x174c356422f85ea 0x8ba14dc5bb0536) (w 0x108c36a8a1907d2 0x15fc5068419083e 0x1d2418085730eae 0x1d4450787470afa)) (q (w 0x201c4008528941b 0x283e3a884e11003 0x1d5c286849d0726 0xfa41f2854b0ae6) (w 0x28760b984a09437 0x286c50fc4230daa 0x15f43a483e507d2 0x165a50dc5730eae))) (q (q (w 0x2792510c6891246 0x138451086a30d42 0x15cc3ab857f0ea2 0x28960b2815e9447) (w 0x288e2be89c31445 0x57a302c61b0c09 0x9cc4134a2780a2 0xadc3794a2981a6)) (q (w 0xfb423084830b52 0x28b61c985289457 0xe4c517c1730949 0x28c63a3830106f6) (w 0x20cc0548a2b0e85 0x18bc5188355002a 0x1aa435186770d2e 0xce438885bb0d42)))))) (q (q (q (q (q (w 0x3f40e581a48153 0x1284275823501f6 0x21d428c85b307da 0x1b5440180a90eb2) (w 0x152451184190846 0x14343a789c31436 0x70c50684ff0ea2 0x15f43a487110afe)) (q (w 0x223a054c5730eae 0xadc50340fb8e22 0x1524419874305ae 0x118423d83e90de6) (w 0x70e20c8a1e81fb 0x26f407e80fb08b5 0x116c059854881f7 0x3ec3ac84790ac6))) (q (q (w 0x2a41a88357002a 0x13fc2bf857d0e82 0x2a62868711141a 0x3ee1c680290711) (w 0xa5a07ec06b0d6d 0x1aa42dd4479856e 0x13ae03e839088f7 0x205417e83010e8e)) (q (w 0x1d5c3a4857f0ea2 0x15f40548a1b0ae6 0x134417e84ea902b 0x14a433786a30cb2) (w 0x13ae27080fb0726 0x13ac3a38301045d 0x1d3c3888a17094e 0x15fc3a882f50a1a)))) (q (q (q (w 0x1b5420f80a91436 0x15f43a488150846 0x2882117c5730eae 0x112c32284eb8d46) (w 0x43409086f308d6 0x167428f81f50552 0x232322c74b0e9e 0x1adc1c9806d0066)) (q (w 0x1a3434786730a52 0xb1c49180610b2e 0x146443a81a50b66 0x1c4410b86450eb2) (w 0xce004850d0e9e 0x8d428f88750b65 0x1384019821f033e 0x2c3a8874f0e22))) (q (q (w 0x15cc3ab857f05ea 0x20b2019c57d1386 0x108c36a806d82e6 0x14041ad85490066) (w 0xbd4117833909fe 0x1d5c2be87490012 0xce0548a1b0ae6 0x87c4b2819f0a3d)) (q (w 0x1c44238845b0266 0x15242bf82f50e9e 0x286c019822f09fe 0xce2bd80a90016) (w 0x2361c480fb0635 0x1a6434d86a513c9 0x85e217849c8153 0x8be2dd84eb0d41))))) (q (q (q (q (w 0x128c275c1730879 0x15f42b98645893a 0xcc17d837106ea 0x86c41840338e9e) (w 0xdd41b8849c8437 0x1a6609987428cb3 0x16ea352c9f50879 0x5f436a48159042)) (q (w 0x223e35b82791043 0x18724b2c6890b2e 0x12b417686530d26 0x201c26883970aae) (w 0x19bc34486610a52 0x18dc31f86a30ca2 0x187618084e107fa 0x14a231bc9f50da9))) (q (q (w 0xff41ca863b0ffe 0x187627083010c3a 0x168a30fc61f05d9 0x280a31fc5290ce2) (w 0xa64304c6090d36 0x1ffe4f587468ce3 0x1d1c4de81c30c39 0xdd41b8808d0eb2)) (q (w 0x1c3c3a2836d0a2e 0x1d4428684ef0e9a 0x18da30ec7570e92 0x1a4449185970846) (w 0xe4c29486750cee 0xf6c1ee84a1093a 0x1d3c270861d05f6 0xcc1d2850d0a56)))) (q (q (q (w 0x1d242bf857b0ea2 0xce2b987570afa 0xd54285804f0721 0x16ba30ec31b002a) (w 0xb5c34c45618ac2 0x221c1a5808c8c6f 0x23842d3467585f6 0xd3c23984568d33)) (q (w 0x2836099883093cb 0x100406489cb02c1 0x18c353868f0c76 0x1aa433b862f06fe) (w 0x5ec35b462f8602 0x12741cf86b68cef 0x188631082ec8d53 0xb8250bc2790da9))) (q (q (w 0xbb250dc27902ce 0x194432642ed92da 0x86e10d88028c9b 0x1d42328c13708bd) (w 0x20643a8496d9402 0x9e447088929403 0xe8c0be86d50846 0x59424e82f513c2)) (q (w 0x25b250fc9eb0942 0x15c1ad4a218602 0xa5a511c5070a0a 0x27d424f46098c12) (w 0x11c440d4a2b8726 0x16ba519c9c31463 0x28de2b18a358902 0x288c253880312d9)))))))) (q (q (q (q (q (q (q (w 0x1d1c18082f5087e 0x81414a4a398ea2 0x141c2a4860d039a 0x25b435684a70c36) (w 0x1bcc3a182b70b76 0x116c31b81230266 0x1d0451c874b08e2 0x1d642b987570afe)) (q (w 0x1d1c1808033146a 0x18363a8857d0e92 0x57a51cc10d0891 0x220e46288b71106) (w 0x187434480af017d 0x1a8425386a30a92 0x1d0c16b85bb12da 0x1b4252839d1106))) (q (q (w 0x106421186d502e6 0x13843a487410e22 0x15cc3ab860d0ea2 0x200a05fc57f0afa) (w 0x92426a461d8afe 0x18ec32e85970802 0x1a9c351868f0d12 0x2fc30e85bb0d42)) (q (w 0x1d4427087490e82 0x15fc2be85730eae 0x16ec4ec8448817f 0x1bcc16b81150c77) (w 0x128444184830e86 0x1b54060817300da 0x1c4420c842307e6 0x128c1f184a48183)))) (q (q (q (w 0x30430e822e8cbb 0x1d242bf8741017e 0xcc51a87590afa 0x15cc3ab84e10c1a) (w 0x1834518874b0ea2 0x1b541b78a2e817f 0x30620c84230386 0x18bc34983971161)) (q (w 0x25b42ab84ad0ca6 0x1c3c3a285bb1402 0x8be3a883010e9a 0x8ba306c8750b5d) (w 0x13bc060822f9006 0x18343ac874706c2 0x15fc019852b0cea 0x15cc3ab857d0e92))) (q (q (w 0x2fe3a780bf05f6 0x1d3c4de8a330ce9 0x18be180837a8183 0x1a3c31689eb0e8e) (w 0xe4c49185930d1a 0x152c1f283e9093a 0x1272316c75109c2 0xda4346c4a30d4a)) (q (w 0x1d3c31682fb06d6 0x15cc3ab87490afe 0x2fc29e85050672 0x15ec019857d0182) (w 0x30645083fc817f 0x6f2258c18f0961 0x131c2b441bd8312 0x15a6263856c8a7b))))) (q (q (q (q (w 0x12d22b6c4c70add 0x63411044b5831e 0x79e0c581e68443 0x7b20f4c18b03d1) (w 0x62c0f541ed8316 0x7060c481c083d7 0x87a2b5c4c70ad5 0x131428e421f831a)) (q (w 0x13b626184ec8a3b 0x25e228fc4c50a3d 0x131c4a8456f80ee 0x1a3e0c789488c5b) (w 0x15c2350c18f1295 0x63c259457187d2 0x74e0c181d28967 0xc222aec4bf0ab9))) (q (q (w 0xb941a3430985c6 0x13a625d84e8868f 0x156a2afc4bf0abd 0x614108455b897e) (w 0x6ae0c081aa8423 0xeca1dac2e70769 0x60c0e843b385ce 0x6b60c081ac83a3)) (q (w 0x12aa183c2e3060d 0x61c25644ab830e 0x1a8e03a8996895b 0x203a352c2d5106d) (w 0x61410946a780ee 0x1c4624189e08427 0xeba19dc2e50675 0xbbc46943af85ce)))) (q (q (q (w 0x20de44c88a2901f 0x1a2e2c5c5000d 0x170400345c78b8e 0x1e2e180068b83) (w 0x6422e1c5df0321 0x178c0c845df8bc2 0x8c62fe82308323 0x8c22ddc6ad0b75)) (q (w 0x186c2eb42318d36 0x176e30d85da8baf 0x18922f0c6930ca5 0x1a4c2f445e38d26) (w 0x17be34985ee8bd3 0x17022fcc6950bf1 0x1a1c2ef45c18d0e 0x17f6343861e8bbf))) (q (q (w 0x642003c66d000d 0x193c2ee41918cda 0x171632785c48bbb 0x17b230dc64f0c41) (w 0x183c2fa45ed8c1e 0x171e30785c68beb 0x520c4c1890029 0x63c00a4197832e)) (q (w 0x5fe0bf8014831f 0x520c5c18b0029 0x65400a418d831a 0x183e38d8014832b) (w 0x5230fc72f0029 0x1bc400a46218e6e 0x193e39d80148c4b 0x52329c7330029)))))) (q (q (q (q (q (w 0x340d240158d6a 0x4600881a4801b 0x12aa009c0130349 0xba425641a585d2) (w 0x69625c81a48957 0x12d2255c4b90955 0x131c2b844ad8982 0x15c617b880e896b)) (q (w 0x1274336c9eb1445 0xeec1ee83db0a8e 0x2fc019874f05f6 0x107c20d861a8d0f) (w 0x1a5617e83888d27 0x8ba060c0c1100d 0x26f43a3836b0386 0x19d43ab85050eb2))) (q (q (w 0x15cc2a3860d0e92 0xd842bf853f0afa 0x14ac3a7868705ea 0x15ec05f803309de) (w 0x2fe1a0862e8067 0x1434287860d0eb1 0x1d4c3a784e10a52 0x2fc3a341c38066)) (q (w 0x11e608a8478845f 0x18be24e8a1f0e91 0x1694343c2d90b25 0x280c40588ab0d12) (w 0x44006818c8d37 0x70e1c981c28d5b 0x27da35ac6770de5 0xac417046f19016)))) (q (q (q (w 0x1cbe13c89de8e37 0x8be1c98399045d 0x21a2191c32310d1 0x9407544e589ca) (w 0x1cde0f782d08e67 0xaac15381ef03d5 0x184239dc00f016a 0x1fe4224480f9016)) (q (w 0xa4c27d47f98b4e 0x165445083fe8527 0x228e4e584a29107 0x1d5a45bc3490119) (w 0x277a462c5730386 0x231432e81651246 0x86c40586110cde 0xfa43ac86f30a92))) (q (q (w 0x12c4240848307ba 0x15cc3ab857f0ea2 0x15f44e1874f05f6 0x158c317421b8066) (w 0x1d5c2be854b07ca 0x814514462f8ae6 0xf6c21a85490daa 0x19bc31788c5093a)) (q (w 0x12c410d861d1016 0x1d242bf87410ea2 0x1d3c17d85730eae 0x86e019857d1386) (w 0x27da317c7fb0b2d 0x34c102824f0bfe 0x10d41f286d50a92 0x27ac24e89230832))))) (q (q (q (q (w 0x15f43a484b10ea2 0xcc4ee85730eae 0x11c41dd845b0c6e 0x1d0410d874f05f6) (w 0x22941c0421b8afe 0xe5c01f83ae8c6f 0xe0422584470352 0x216432684d50a52)) (q (w 0x11ec404897f0cde 0xc0430e88711016 0x1d1c28784e10682 0x21d41b7808d0eb2) (w 0x1d343a7846106d6 0x15fc3a087510e1e 0xd842b987570e92 0x1d2c2be89c30436))) (q (q (w 0x191230ec0330ea6 0x200c23d8859045e 0x1d242bf87510c3a 0x270c10d82f50ae6) (w 0xcc3a9874b0afa 0x14fc40a81c28067 0xda41cc8457137a 0x200c2b987570afa)) (q (w 0x11cc346857f08e6 0x15cc10d82f50066 0x1132019c7510afa 0x4340af41c3919a) (w 0xdf422580630437 0x11ec40488590c9a 0x19a4494422f8682 0x1441af461d88f6)))) (q (q (q (w 0x1a361c783890c8b 0x16cc462c1f50a39 0x1d4a491ca3511a7 0x172432b461d8c3a) (w 0x394070818e9293 0x25464f584a29297 0x26aa40ac8150a51 0x8fc06149799396)) (q (w 0x5740a4814d014a 0x22e645c81ea932f 0x128a4ecc5c70cad 0x2786243839f02f6) (w 0x23924fbc04f03d5 0x287e0088013001a 0x4e251ac2731025 0x143c5034a3b8016))) (q (q (w 0x4a43a14a078ea6 0x277c17086f30566 0x59c09186f28253 0x4a613c8129147b) (w 0x43451fc3a508b5 0x290e1b484569483 0xca522c3c30add 0x86c22540338af6)) (q (w 0x14145118339070a 0x1434336421b8e96 0x138431f850f0ea6 0x1d542a6847108c2) (w 0x1d3c17d84810eb2 0xe4c01989310ea2 0x285c2c9466d8eae 0x169c34e87fb02e6))))))) (q (q (q (q (q (q (w 0x13843ac854d11c2 0x292630c82e0948f 0x120c2308a470cb9 0xbec24080330eaa) (w 0x1122523c7510e9e 0x19b45234a4b90c2 0x2184223466d8eae 0x218628783410b46)) (q (w 0x200c523ca090b4d 0x120c230858311c2 0xcc3aa87570a9a 0x1d3c17d84810eb2) (w 0x16044e14a4d8cda 0x220e0698882949f 0x11c43368a4f1499 0x86a336c74f05f6))) (q (q (w 0x281c501850d0c8e 0x1d6447088030b52 0x118424c80a90af2 0x9bc4ef40a98af2) (w 0x202c30881730daa 0x2a432e81651006 0x1d6449885790e82 0x11c424186f30902)) (q (w 0x19b4019874f05f6 0x143c1a085d48153 0x19b42ba80a88437 0x2a42bb89c28153) (w 0x19b43a782fb08e2 0x111c32686608153 0x17561a0830109a2 0x169a336c80f05c1)))) (q (q (q (w 0x293615b81151496 0x111c29a84f10b45 0xaec50344f19156 0x11e42988448949f) (w 0x27ac50a44798b4e 0x39407088e4942b 0x294e0f8851e94a3 0x295e2828a558a16)) (q (w 0x1b5252cc9df0d69 0x1a7c0be86190e5e 0x11ac15d85a70d6e 0x1ad434fc1650a9a) (w 0x127450a84a08d6b 0x1434294472f8152 0x1d642e785af142b 0x3041fe854d0c7a))) (q (q (w 0x283a060c4e10602 0x622507c54d0a1e 0xfc2264a5b804e 0x170c19d85bd06fa) (w 0x139c3a380cd01a2 0x154429489eb07fe 0x19bc32386311426 0x202c50188091026)) (q (w 0xeb438787450e9a 0x16bc28682790726 0x9cc44149eb8eb2 0x1d4406087fe9107) (w 0xe4c1d688030b06 0x1ffe2c187408183 0x27aa441c8831402 0x197406088830a9a))))) (q (q (q (q (w 0x10643ab80a9079e 0xeb421a86d507ca 0xbec397842b0e92 0x30601987550e9e) (w 0xaec2e6c5cd0b29 0x302441c54d08d6 0xbfc19d40c19396 0x27664ec81a493d7)) (q (w 0x239252ec6690c79 0x57c1de80e500a2 0x283422e845b02ba 0x1d3c17d89cb1006) (w 0x1ac0b04a0d8152 0x201c478892894bf 0x1d2a478c54d0952 0x4a2506c0c1141a))) (q (q (w 0x14143a94129901e 0x27a407d88e494c3 0x28f43364a6388aa 0x4a43ac89d3055a) (w 0xe4c2514a3d84f2 0x28f651e845a94cb 0xf6c21a83e50daa 0x3043a58a0d0e5e)) (q (w 0x1d5c054874f05f6 0x1cbe0b988428183 0x582421c9cb0941 0x25444de4a0d81ca) (w 0x1d644af84f692a3 0x14bc308854d11de 0xac448982e11126 0x1d5c4a8816504f2)))) (q (q (q (w 0xce42dc80330eaa 0x48c3a987430de6 0x28cc36a810d0266 0x270c4de845708b6) (w 0x10ac1ed843507ca 0xbec06088430832 0x2932060c0a90e9e 0x3240b0484388d6)) (q (w 0x22741be83ff00c6 0x2546325864910b2 0x21a24afc54d0eb1 0xacc4494a338a2a) (w 0x143c2944a4d84f2 0x10cc05484a094cf 0x2a63a782fb0182 0x2a2534c3a30939))) (q (q (w 0x234c2d740a99396 0x295a2b2c56511a7 0x45423c4a5786a2 0x25e4054447988d6) (w 0x20de4ab883692f3 0xa9a4abc2410ad1 0x522535c10d040a 0x20c4090815d01e2)) (q (w 0x1414350880281e3 0x21843a94a6d8e9e 0x15343a483ad14da 0x11843ab80330eaa) (w 0x2186054836b06ea 0x14143a9834111e1 0x21842c084b30ea2 0x1d543a7837506d6)))))) (q (q (q (q (q (w 0x21863ab80a90066 0x1d4c1a08951088d 0x3c4379846b14da 0x10643a489ad075a) (w 0xdcc1b883690726 0x283c53040f18946 0xdc407885810966 0x2184251839306d2)) (q (w 0x2a401987550e9e 0x20da078c4190eae 0x1d6424284a306e2 0x2a417a803301e2) (w 0x3c64bc874b0e8e 0x13cc1ff82470a71 0x21c44eb8741113a 0xeb42a68a010b06))) (q (q (w 0x20de3ab80330eaa 0x161436a8a350e81 0x106441b87490862 0x1d5c01987550a9a) (w 0x16bc4ab85b4906f 0x1214251837110c3 0xcc07888370eb2 0x25e43a580a905ea)) (q (w 0x20de3a78a1e81e3 0xc224a8c34113b5 0x15442f2401b8036 0x255e1f189b88613) (w 0x199427b49b990c2 0xdf400d837a8ccb 0x100400c83808037 0x12bc2824a0f8606)))) (q (q (q (w 0x28d62bd8750943f 0x29861b2836306f5 0x1ffe29c82470ffd 0x14dc29a80a30765) (w 0xd9c1b184f68147 0x1ffe3ff83fe94db 0x28a331c5c90cc5 0x153449342ed85da)) (q (w 0x4dc1ab845c924f 0x16cc2a282a694df 0x29c611a82208a8b 0xaa2539c2ab0552) (w 0xf22093c1e5024e 0x279453ac45d016a 0x29de17a8473069e 0x127453cc3a10d6d))) (q (q (w 0x28f436a89e714f7 0x29f63ab80c10e9e 0x14e40d2820b1291 0xdec18083f30a6a) (w 0x106421186d51456 0xfce2a6870f0e9a 0x11dc37982b7148d 0x25263ab854d08c2)) (q (w 0xfcc50087ff1025 0x202444e84f30c62 0x2d422e833910e2 0x252453e83a50792) (w 0x29dc06082f10a7a 0x1d643aa854d0e92 0x3c2060c4ef0eae 0x19dc4da83790cee))))) (q (q (q (q (w 0x1d642a688430de6 0x1d5c3a4874b075a 0x112414885a687e7 0x13cc32388ab0a72) (w 0xfcc23088711406 0x1d24060874b075a 0x1d5c3ac87550a9a 0x1d542a6891c8183)) (q (w 0x1d4c50188ab0eae 0x3063a187590182 0x594159888f05c1 0x148c2c943f38eae) (w 0x18641f989b48a47 0x1d421f9c0330b76 0x155c51948439442 0x16a42d3888f8ab2))) (q (q (w 0xadc50188ab123b 0xfcc23084770de6 0x1d5c38787450e9a 0xcc18e87430eb2) (w 0x20e42e443f38182 0x12ac32b8a230a1a 0x13bc2bd8843094e 0x1d5c1bc870f0e9a)) (q (w 0x14ac3a187490eb2 0xfcc060803305de 0x112a4a4ca031156 0x281c1a0850f0526) (w 0x1d0c3ac89490ea6 0x199c32383f30e96 0x20e42f242939406 0x1c3c4a487530a1e)))) (q (q (q (w 0x280c45587430eae 0x1d143a684630c36 0x1d2c3ac829308ce 0x304019831d07e6) (w 0xa4e18083fc8183 0x127421e817911c1 0x4d41e443f38946 0xfcc1b4845708ba)) (q (w 0x29dc3a9850f0b4a 0x1d643aa854d08e6 0xfce05482f50eae 0xfcc07884eb12f1) (w 0x3041bc80a905ea 0x1a62078ca031156 0x28f21f9c46108ee 0x275c36a87ff074a))) (q (q (w 0x127420c84391402 0x153443884f3113a 0x153450188ab07e6 0x2dc39d43f38eb2) (w 0x1d2453c83f289d7 0x1ad43ab46998eaa 0x26d423087f88d6b 0xeb429c82050d6a)) (q (w 0xbc429e86990e96 0x13cc060874901e2 0x280c455864710e2 0x1d5c3ac87550a9a) (w 0x3c650b89d68183 0x18643ab827914b1 0x10e436a81650b76 0xcc3ac89b514f6))))))))) (q (q (q (q (q (q (q (q (w 0x238450d46998182 0x10e436a86b58de6 0x16ec30c8757094a 0x1a6423b80c10066) (w 0x1cee060803314f2 0x1fe635b86b51041 0x18643ab84770e76 0x28d239dc6990b76)) (q (w 0x1b5413c859709c2 0x1fec3ab84190872 0x12923ffc03310e2 0x30401987ff14f2) (w 0x1a6439d848d0cee 0x30401982f105de 0x1a6653c80328183 0x1fe20eec1dd0a3d))) (q (q (w 0x1ac47246778cee 0x142c0ee85048e77 0xe5428a852883bb 0x10c409486d48ff3) (w 0x19dc3a784a1107e 0x1d6406085bb0c32 0x10c407841298eae 0x238452340f18832)) (q (w 0x1534094846108ee 0x4a63ab87590eaa 0x3c430c86770941 0x1d643aa80c10b76) (w 0x24c451146778eae 0x238428684870b02 0x249c2d385a30ea6 0x19dc2308a031156)))) (q (q (q (w 0xde43aa854d0252 0x4a606087590eae 0x4a233bc6990949 0x2182060c0c10afa) (w 0x128c054837105ea 0xc0c19d4129936a 0x3241ff84030836 0x111c086810f02ba)) (q (w 0x280c44e86470892 0x1c3c3a683ad10e2 0x288a087c31d0eae 0x8bc2e78753142a) (w 0x24c41c984e108f6 0x10b42c084a50ea2 0x1bcc3a5810f0e92 0x21d4242848908ea))) (q (q (w 0xde43a7812908c2 0x43e3ab87550182 0x153c409861b0611 0x1d344b2827909ce) (w 0x1fec405870f0e8a 0x10c436a841910e2 0xc261ae845c8253 0x27741e4800f016a)) (q (w 0x43e4e5810e8a9f 0x17b40d546778cee 0x100432b827301a2 0xc04255859709aa) (w 0x15ec3a8884309c2 0x43c295875709de 0x21c43fd897f113a 0xe5408983ae89ab))))) (q (q (q (q (w 0x25441178a0f0896 0x1b5426a87530682 0x106421684390e92 0x227432388590cee) (w 0x1d344388a0308f6 0x1bcc230831d0e1e 0x26d423a874b0912 0x306060810f0066)) (q (w 0x42408580a50189 0x8be1628836821f 0x204c1d7c94305c1 0x3064e580c089ab) (w 0x294a2f6c5c90d09 0x19de282850b06ea 0x177e2ef85f103a5 0x30234cc5770e91))) (q (q (w 0xdbc3f848218aea 0x29d422b47f187c6 0x146447585b49073 0x23ae15982e09087) (w 0x14da092c12508b5 0x17240e885550416 0x82e387874d0bea 0x16d21a7c34f13d9)) (q (w 0x8822fac519058a 0x250e15282a90166 0xdec17883391071 0x1d2453b83010152) (w 0x1d4440486310aee 0x30424e83931042 0x154c29a49498e96 0x138c10583a50c46)))) (q (q (q (w 0xcf429484f908ae 0x13cc3338339068a 0x21c4501861d0cde 0x20843a884a91016) (w 0xe4c3aa87450e9a 0x25243a9850f093a 0x16a2105c74b0eb2 0x202c34b82bb0a4a)) (q (w 0xc0433b833906f6 0x11843ac85770e92 0x18c449884770de6 0x82c2ba87511012) (w 0x74219ec0c10e96 0x13e42a9c5c30bde 0x143c15e82b7068a 0x1c3c3a68a070c3a))) (q (q (w 0x11dc37984610eb2 0x1d4c2548a030cce 0x82c2ba87510eaa 0x82e19e80c10e96) (w 0x1d2c10584750d51 0xaf453c80a8857b 0x1d2c1058475093a 0x21c427985348417)) (q (w 0x20e440e88a2857b 0x1d3c4c784730866 0x304105842f0e96 0x906120856c8417) (w 0xcf617882f50151 0x28640ae84611471 0x32406986d502e6 0x2024509864d0806)))))) (q (q (q (q (q (w 0x15e43a887410602 0x1d5410583ad0aea 0x15b606086990182 0xa4a30ec8ef1251) (w 0x1a663558293875a 0x1d2434c85750ea1 0x82c2b68419085e 0x115a105c0c10eaa)) (q (w 0xbea2b6c37506da 0x4cc15446a986de 0x8be11c822e8e1f 0x30606085730415) (w 0x11e2105c3390d29 0x82c2234479856e 0x82e44f885f07fa 0x295c33b82f51071))) (q (q (w 0x206c1ed88388d2b 0xe24195808c8e9b 0x217e1ed881a9043 0x23124a4c3491071) (w 0xf6c4ab85b31036 0x79a4b2c2f507ca 0xf7c40d497983e2 0x159417d4a0787d2)) (q (w 0x285617a89488acb 0x1a5250bc0af054d 0x145c430469586a2 0xf8c42f4a1985f6) (w 0x117405a8a6290bf 0x93a40dc3511036 0x88c1094a1b8a62 0x28861b589848447)))) (q (q (q (w 0xe32515c5ed0ab5 0x4d422f4a3586aa 0x19141c74a398786 0x57a322c31110de) (w 0x87a51ec39100aa 0x874155421f846a 0x20364068596948f 0x13422fdc5fb0421)) (q (w 0xef422d4325864a 0x4961d28124877b 0x13f2529c20d12a5 0x15dc3ab4a59839e) (w 0x29d6509868094c7 0x231253cc12d0add 0x23162d985af06e2 0xffa53dc30f071d))) (q (q (w 0xeb41fe4a7d875a 0x2a062a68a0094ff 0x2a41958071071d 0xcf444384a513c2) (w 0x5ec3a780c10e8e 0x2a162a688929507 0x1d5a543c6971239 0x572078c42f01e2)) (q (w 0x23342014a8981c2 0x1aac53f4a8b888e 0x1ada355c38f05fa 0x2a043ab4a839506) (w 0x3043a3842f0622 0x15d44d643118832 0x11e43a1856f139a 0x190431c85d30c8e))))) (q (q (q (q (w 0xeb41058a7f0d2e 0xe341888749011a 0xbbc2b8836b05fa 0x12942518419091a) (w 0x3043a3833d110e 0x1d643a5846b0e9e 0x2802105ca830de6 0x1d5c2a687570b02)) (q (w 0xc4620c8759085e 0x1d2435b80710d55 0xcf444384190622 0x1d2c3a780c10e8e) (w 0x1d4c4938a628623 0x11ac50188ab0a0a 0x196437987590e96 0xdac437852b1262))) (q (q (w 0xc4424e8a83091a 0x1d1c3a7833d110e 0x174414c44798182 0x1a7c2ba87568ae3) (w 0x12341b582ef011a 0xcf44438311093a 0x82c06087470e9e 0x11e437987590e96)) (q (w 0x14f41f9420b9506 0x2a44c783118eae 0x1d1c19e888708e6 0x1d24295874f0182) (w 0x228c3ac820b01e2 0x3043a3833d110e 0x5544c840f18e9e 0x221c185838f0712)))) (q (q (q (w 0x1d3c0608747067a 0x293a1f9c4730152 0x2a0c37989310d2a 0x12741f984610a56) (w 0x1d3c19e8887094a 0x82c07880c10e8e 0x15d418844798eb2 0x14ac1f9874908f2)) (q (w 0x127423980a9094a 0x1d3c19e888701e2 0x3c610580c10e8e 0x1d5c36a880f0d69) (w 0x1274105c4370872 0x1d1c19e8887091a 0xbbc541874f0182 0xc4607887550066))) (q (q (w 0x1d540198a830415 0xfcc188420b81e2 0x221c105849d094a 0x3043a3874f067a) (w 0x3c42b9875487e7 0x129c4e8896c88f3 0xcc177857b14ae 0xcf407887550622)) (q (w 0xfcc3a480c10e8e 0x1d6452784790eae 0x12742308a830de6 0x82c3a7833d110e) (w 0x20e2078c0c10e8e 0x82e4c7842f08e6 0x221c07888751145 0x3043a3874f067a))))))) (q (q (q (q (q (q (w 0x21d450c4311886e 0xcf444388a287e7 0x11e63a780c10e8e 0xce423c846113b5) (w 0xcac3a48389075a 0xcf444383f3085a 0x3c43a780c10e8e 0x10f223cc7550622)) (q (w 0xd843ab81730252 0x3c443a84a30152 0x1d1c3a7833d110e 0x1a32094c3110182) (w 0x11e409482ef0656 0x3043a3833d110e 0x4a63aa874b0e9e 0x4a4188c9cb0949))) (q (q (w 0x1d1c3a7833d110e 0x10dc3ff41298182 0x221c18881290066 0x3043a3874f067a) (w 0x7d42b489d28253 0x263c430851d033e 0x29e41c5431188ea 0x21dc41c8457080a)) (q (w 0x206c24e83110692 0x221c078812908ea 0x3043a3874f067a 0x11e6522845a8623) (w 0xcc195838f14f2 0x4a423a849d0622 0x1d1c19e888701e2 0x21d2060c74f0182)))) (q (q (q (w 0x3c625284a3086e 0x263a094c6310cd5 0x3740b043118732 0x14f62a685cc894f) (w 0x173601580b10311 0xaa22e8c05703fd 0x47438a466b83be 0x1aae0b7815c8d3f)) (q (w 0x1dba35ac06f0d71 0x78415547ff84f2 0x21be0e681fe901f 0x1a7a43bc4e71465) (w 0x5d435c469f823e 0x25b60f282aa9147 0x1ae24e8c8a302bd 0xae417049db82e2))) (q (q (w 0x8b42d34a0184ee 0xbea116c2b905c2 0xb8250cc4870906 0x117a13ac2af04ea) (w 0x8d41554a458266 0x4438a4a4f8552 0x298e00687670026 0x16ca53cc1e10551)) (q (w 0xeb44674a81846a 0xd443a648cf94fe 0x260e1f189828e9b 0x29fe22e80b508ad) (w 0x484541c16f02bd 0x2a3e040838e951b 0x57a548c6b502c5 0x15242c34a938d6a))))) (q (q (q (q (w 0x227c4824a958962 0x2a5e1b4835e920b 0x58254cca8f0722 0x5cc0b04a9b9146) (w 0xc0431b8292953b 0xeb40e182928c6f 0x113446683fc8387 0x4bc0958714953f)) (q (w 0x141c1b6835a9543 0x13843174aa38a16 0x298e3b38a628c5f 0x3aa26dc4db0381) (w 0x70220ac02d082a 0x12bc52a41c7838e 0x2cc15244af943e 0x72401d40b38552))) (q (q (w 0x287e0d381fc8077 0x14da52ac47d08b5 0x180429a4aa5841a 0x2a9e11b82208c03) (w 0x2aa605780250319 0x2aae071812d02c5 0x254e2dc826f12a5 0x254a556c23505a1)) (q (w 0x97c1554aaf8562 0x2ace057818c9563 0x117c22e83dd0d51 0x7b255ac3290d53) (w 0x8040ff81c10332 0x2ae60ff8053156f 0xb8254bca97071d 0x225e158826f112e)))) (q (q (q (w 0x14c0ff4abb8b72 0x232e07188ca957b 0x7e255fc1df14e5 0x78c0ff4ac183be) (w 0x2b160db82009587 0x2b1e0c581890405 0x28f2564c5d10719 0x59c55d4a3d80ee)) (q (w 0x142c4bc85049577 0x2b2e071815c92f3 0x2b3636f80e30da5 0x2ad61c88ab50719) (w 0x14d2567c13102bd 0x83429c4ad18952 0x2b5626f84d295a7 0x93256bc9170a71))) (q (q (w 0x16ac1204ad9841a 0x16ae0fa851e8483 0x2b6e09680b102c5 0x11fe091847f08b9) (w 0x2b7607280e11095 0x2b7e1e483dd08b9 0x3c0754ae18ca2 0xad414a4ae38012)) (q (w 0x23a15ac2d7040e 0x1c40ad84a3028a 0x29c0ae4145873a 0x23d603e88f485af) (w 0x1f12572c51b0b69 0x128a573c7c10a9a 0x2aba574c4a10622 0xc6c1c54aaf841a)))))) (q (q (q (q (q (w 0x222c4c78437069a 0x12944d780770012 0xe6c18d8a3c869b 0x26bc0048575069a) (w 0x26bc1ce86c0869b 0xb43934a3d891e 0x2b451e838f13d2 0x123c43d816102be)) (q (w 0x1b0243dc9af10fa 0x21ee247887b02ea 0x142a43ec4a90a6d 0x30251ec50706da) (w 0x4840ae4aeb9006 0x2bbe0dd820095db 0x28f428385ab0551 0xacc4b485ba8b57))) (q (q (w 0x2bc62bf875492d3 0x17142f94af38e82 0x343104af583a2 0x1df257bc7d10022) (w 0x1c6257cc013139a 0x2bee3be8011001a 0x36c57ec07b02c1 0x2c0609688b495ff)) (q (w 0x340c5818903f5 0x13452d4b038022 0x2bea52dc1ff03f6 0x4bc1544afb8026) (w 0x2c1e0598a5a960b 0xaa2581c0131605 0x2c260ea8b07960e 0x2c2e22883dd0795)))) (q (q (q (w 0x2c362d883e90ad1 0x2c3e06c812b02c5 0x2c4603a807b032d 0x17d2589c6a11545) (w 0x2c361628519161a 0x192a58ac17114bd 0xb144a14b17902e 0x2754040835c9633)) (q (w 0x25ac2b44b1b88be 0x16c41ba851c92d7 0x5c435d4b1d8b66 0x1aea58fc2d302ba) (w 0x86458f4b2180de 0x7543628012963f 0xaaa591c6bb0556 0x20c441b87f703de))) (q (q (w 0x2c7c0ae81711646 0x5c613f827b05a6 0x7660ec85190a0d 0xaa258fc07b02c5) (w 0x524acc1d512b2 0x2c8e03d807500de 0x1cea592c17102c6 0x2c940b886b713e6)) (q (w 0x5c44fa815882e3 0x276c0ae4171964a 0x57a0b8c2d502e2 0x36c06c80f310aa) (w 0x3ce16a817101ba 0x2a8406d8b150d71 0x3cc16a82d30eb6 0x1cee4b5856a82e3))))) (q (q (q (q (w 0x7fc037812b0d75 0x1bc00a82d301e6 0x25ae0ff807b00ea 0x4ac4728b150d6d) (w 0x3cc4b58831025e 0x4a4b5c17101ba 0x2a724edc12b0efa 0x62c41b80dd00f6)) (q (w 0x276e02982d313b6 0x3f40b880dd1539 0x9fc4b589db03aa 0x3f6079817104f6) (w 0x6dc592c07b0401 0x5c407e8831164f 0x5c412e883081fb 0x97616988311642))) (q (q (w 0x97409581d511c9 0x9fc13d89db01fa 0x3cc4b5805302e2 0x3f61a0837a81e7) (w 0x2b2a0b8c34106f9 0x10642cb425d823a 0x4ac565427b8942 0x3cc2bb828a92d7)) (q (w 0x7dc15549db8b0a 0x117c4ea835c9597 0x2ca616a86b893ab 0x2aaa58fc0e7163d) (w 0x2c7c0c583c11636 0x2aae0f081df0266 0x215603d82d510a9 0xbd41ed83dd14d1)))) (q (q (q (w 0x19fc29c4a6985e2 0x2cae4ba87a29637 0x1b3c596c54d0d95 0x57c02782a8965f) (w 0x26ac2464b31825e 0x2aa41534b338942 0x57a554cb3102be 0x2a8a598c80310aa)) (q (w 0x256c0b04b3583c2 0x215416a88031542 0x142a42acb311006 0x15ec54a4b3183c2) (w 0x137626e8586966f 0x1dc259cc2d50ec5 0x4ac0af4b3b85aa 0x253c4ea485590aa))) (q (q (w 0x1bc594494f801e 0xbea42ac80310aa 0x256a59ec39f0742 0xd94191495b804a) (w 0x16942d185290456 0x2024318837c8647 0x112a1b2c4910682 0x18042684b3f8682)) (q (w 0x205628788148c03 0xe325a0c1b30401 0x1cc1c64b4386a2 0x205c23d4073873a) (w 0xeb454548178952 0x2d1607981069517 0x2d1e3c284230db1 0x16143ab84230e91)))))))) (q (q (q (q (q (q (q (w 0x2d263a086d50af2 0x2d2e36b85850dbd 0x2d363b784230dad 0x2d3e040806f0745) (w 0x193a276c33309d9 0xc25a8c6d30846 0x2d4e03d80e5036e 0x2d5617882f50745)) (q (w 0x2d5e09681310311 0x16da5acc04f03f5 0x16de17a84810a3a 0x2b225adc3350071) (w 0x2d641004ac980f2 0x29f453a853a96b3 0xd7c3f94a75875a 0x2b2c0b147f385de))) (q (q (w 0x239a565c0e10432 0x2c5c2264b5d80ea 0x2c5e2dc83410952 0x2d7e097812b0311) (w 0x77c5594b6182c6 0x1d825b1c2a70552 0x11dc41f4b6585aa 0x2da64c584a496cf)) (q (w 0x1d845b5c42d1305 0x1d9c1bc8493134e 0x36406d871496db 0x1a3e260868e96df) (w 0x12ca350c4c10d41 0xfbc43d44b38982 0x9061f4824090f7 0x2b72585c0b51615)))) (q (q (q (w 0xbc26d4add81d2 0x2dbe06e8b6e89b7 0x29f2356c0130d59 0x36c58a4a7d891e) (w 0x2fe24880be962b 0x9d2149c4910525 0x5b40a2427585a6 0x2c360cf8b0c828b)) (q (w 0x2bd234cc4910d31 0x59c5574af58306 0x253e096894e955f 0x22da507c493141d) (w 0x12f451948b785de 0x70e24881c29467 0x21da54fc48f153d 0x12f444748778976))) (q (q (w 0x25a61698968911f 0x82a272c4bb09c9 0x124c2ea420b8866 0x2afe0078abe8bab) (w 0x233a4a8c49112a1 0x124c31b48cf891e 0x2a660408a988c6f 0xd7a545c48f1515)) (q (w 0x2bea02ac05508a6 0xd440394afb8efa 0x2dc647f878680e7 0x134a5b9c02b02c1) (w 0x2451d4b758952 0x2dde1a88ab49477 0x6fe0cd8583037d 0xc6a5bcc11d1511))))) (q (q (q (q (w 0x16fa5bdca990fe6 0xc044fc4b7d80ae 0x118453249f98b72 0x1f8427087ec96ff) (w 0x2e0e02881fe9703 0x13a25c2c0dd02b9 0x39456344e98cc6 0xeb454f466381c2)) (q (w 0x20d60378834970f 0x147e2838a3d0a3d 0x2e263ee84e10fd1 0x193a5c5c013158d) (w 0x1f5400680110026 0x241aa85be971b 0x1ecc2a687b6971f 0x2e4e1a084fc9723))) (q (q (w 0x2d225cac3ad0a69 0x121c4c54b9782e6 0x1f442a687d89733 0x153457b4b9b8faa) (w 0x44009864f10ca 0x63a57bcb9b001a 0x130400680110026 0x2e7e0098188973b)) (q (w 0x1d825d0c54d0edd 0x13842c94b4d969a 0x2e960f08b069747 0x19425d3c2bb11f5) (w 0x1cec2d8465186ae 0x2ea62118a7c8e77 0x24b25d5c1b916b1 0xeb42dc846b1496)))) (q (q (q (w 0x17561d685d49497 0x232504ca091259 0x107c2c84bad86a2 0x166a5d7ca3310ee) (w 0x93a120c241092e 0xb041534497841a 0x202431883809763 0x28844c386d49767)) (q (w 0x1b8c4d489c5085a 0x2a3c36a4bb5892a 0x2ede36f84930dba 0x261c4c0886b1389) (w 0x7fc0e684fb0672 0x1a5c36a88ef0102 0x143c23086e3174e 0x271444386449303))) (q (q (w 0x1b4423b84870906 0x260637186e71302 0x1b8c43585811389 0xc344e789809773) (w 0x11cc23a82fb0dda 0x2ee42c089c508e2 0x5d435749818dc6 0x2eda5ddc4a51773)) (q (w 0x11c417d8bbb0656 0x24b25dbc4730dc6 0xaac15681cd1202 0x153442b86d9054e) (w 0x2acc5a585770dd6 0x26442298353004a 0x11841c4838f0672 0x11d437684770da2)))))) (q (q (q (q (q (w 0x15f437484a907de 0x273c37389810dca 0x11c417d8bb70616 0x2eea42bc4730dc6) (w 0x240642b89c5085e 0x153449088ff0da1 0x1294374816502de 0x1bac2dc8b4b0afa)) (q (w 0x27144808bb51303 0x2406230885710f6 0x21d42168bb910d9 0x215c4e289010dda) (w 0xe7435748578dc6 0x2cf4357485790ae 0x215c4d486e308e2 0x1b7c2bb89809203))) (q (q (w 0x1b7c4c586ed1202 0x26a4249847308ea 0x118437188570dba 0xfbc0738acc90af) (w 0x4400986d29203 0x2606371800d0dc6 0x4c008800d0ca5 0x75405949918f9a)) (q (w 0x4c006818a938b 0x2b3641880c0939f 0x7ea2eac4a90ba9 0x525dac1a7039a) (w 0x2ede0088013001a 0x1d7a56cc2d315b1 0x187a0b8c76b02e2 0x1f240088013001a)))) (q (q (q (w 0x2eee169847a9773 0x74a304c2d30c11 0xb4c14a82970086 0x2b4e1d68ad2977b) (w 0xe619a80870071 0xdf418083410fb5 0xc041bf408786fe 0x21060b98840977f)) (q (w 0x8022b8c5710895 0x2aa40ae4bc18362 0x2f0e1ab850a9553 0x2ef25e2c06f1519) (w 0x6b25dec607041a 0x9b42e44bc7803a 0x2f2e08e88b49793 0x2a963d98b911549))) (q (q (w 0x110622083d312dd 0x57a4b7c2771465 0x148c2d24b9180de 0x2f3633484f88a47) (w 0x78c5e7c07903fd 0x2f4e1e1845e97a3 0x26925eac07f0401 0x7dc5b049a5823e)) (q (w 0x2f6603d884a97af 0xf0c2a4850308bd 0x143c5e68bba8a07 0x2f761d9853a97b7) (w 0x10c2e285f31779 0x2ef61ce84a48be7 0x129425084831679 0x2f864f089e717bf))))) (q (q (q (q (w 0x1afa5f1c5731151 0x15d44544be5873a 0x2fa608688ac97cf 0x4344df816b108d) (w 0x26400e85f2908f 0x125c56c8297052a 0xb8430885ff0c0e 0x24da04cc20d05a6)) (q (w 0xb4c0af81ff021a 0x24de08681628be7 0x1afc03781750be5 0xb4c17086110c0e) (w 0x1afa2f9c7770566 0x14c4254beb80de 0x2b410081ff0056 0x2fac5f6c16102be))) (q (q (w 0x17cc5f8c16517df 0x2ed414a45f397c6 0x18442ff860715b2 0x83415982d305c2) (w 0x26725dac7610f66 0x18240368a9d01b2 0xde40408847171e 0x142c5c18aa2908f)) (q (w 0x211c4d78969039a 0x24c434a48478566 0x21be4378968933b 0x5cc57f889102bd) (w 0x2e0e3cc8beb10de 0x24c42ce8847133a 0x1b41a68ab6908f 0x1b6040886f02e6)))) (q (q (q (w 0xe042e183050b79 0x216408b811900c6 0xd0423d860910de 0x1ea40368799135e) (w 0xb4c39087ab0f16 0x1ec43d787770566 0x5cc21d897680db 0x1eb4423806d1706)) (q (w 0x1b7c13587b3041a 0x1d843bb8bb504de 0x1b63bb8bb51152 0x1b21a6c06f03fd) (w 0xa34552406d97e2 0x181c33f88ab052a 0x26417086110c26 0xacc16987210f16))) (q (q (w 0x16742e587b3041a 0x125a04cc65b04e2 0x57c064810d1192 0x2640b28beb02c2) (w 0xacc169865b04e2 0x1b426487b3041a 0x1b63bb87610be6 0x252204cc399116d)) (q (w 0xb82146c2f508e6 0x9c0e345cb97c6 0x17ce169880a838f 0x157a423c37113cd) (w 0x17a42e1455f87aa 0x22de03181fe90df 0x212a0fec1bb03f9 0x2c044f88aff00a2))))))) (q (q (q (q (q (q (w 0x16ea23fc16b08fe 0x1ea4440877705a6 0x1b43db816b08fe 0x232430c85ca9193) (w 0x1d8410687b305a6 0x24fc3da45cb8eee 0x15ec2b984190f5e 0x18543fd816f0942)) (q (w 0x172c36f826f05c2 0x1ddc169820d0f66 0x36442645cb8ec2 0x5c426c15d02be) (w 0xb8413585c30b7a 0x18640868119022e 0x1ea444085bb0c12 0x1eac3c5816b08fe))) (q (q (w 0x1d843bb82d30e42 0x11fe2e5806d0f6e 0xb4c14b810d0d55 0x1ddc169824f0192) (w 0x18442ff86070ec2 0x11fc36f826f05c2 0x1d843bb82d30b96 0x5b435f447f97e2)) (q (w 0x2f62355cbef0b97 0x1c860ae8161023a 0x1c8408e80a50295 0x2fb403d80751096) (w 0x29623f82ad0b96 0x25720a7c3e7029d 0x10d459e447f85a6 0x27222e5c4a10946)))) (q (q (q (w 0x5740af845b004a 0x1afa390c10d137e 0x1fec13d48c982ea 0x22a427082e10c2a) (w 0x15ec3d785730f6a 0x29437e82b105a6 0x21fa13dc8c90eee 0x213408686091122)) (q (w 0x1822426c7ad15fe 0x1b7c390826f128a 0x9ec3d9820d109a 0x1b43db87611192) (w 0x1ddc05286fd0562 0x1c860f782cc84f7 0x59c35f85cb0dbd 0x1bf43d6827b02ca))) (q (q (w 0x2b8c09c40a5814a 0xe840af80ad1082 0x21d423a8175106a 0x29403687b70f5a) (w 0x1b635586bf00de 0x296308860708fd 0x263a13dc98f0949 0x1aae25184a5090e)) (q (w 0x14ea036c06d0e91 0x14da2afc5370abe 0x19542f281a50aa2 0x21fe2b185b2909b) (w 0x128c25088471371 0x21d4250484788ea 0x252603782009123 0xa6414a809f0445))))) (q (q (q (q (w 0x12a429d409f85a6 0x165c1eb855c8447 0x5d45f642998b26 0x15763a486bf00de) (w 0x22024aecb2303fd 0x1c4459e488182e6 0x26764c784a08e23 0x172a4dfc39f131d)) (q (w 0x48c41f45cb82fa 0x2fbc3a449c982de 0x9c417049f182ca 0xa9c39b82aa954b) (w 0x16942368bae8e6f 0xb8c1738402956f 0x69c10080c09707 0x1fc5774baf80c6))) (q (q (w 0x2ed615d86fa95df 0x1b5a03fc07f0405 0x273a3ffc9210ffe 0x22e415249cf8022) (w 0x1b3413886b89173 0x1d54149875097b3 0x16425f1c74b0e8e 0x1ac25f6c4bf0976)) (q (w 0x8343044bef8562 0x17042ec811a97e3 0xf8c1f581048237 0x170618084d687c7) (w 0x2e322ecc50f0f41 0x1892531ca6304e2 0x4e008800d0026 0xb2616582c915f5)))) (q (q (q (w 0x14ea165c11f13e5 0x17124f9c20d075a 0x18fa08bc1170232 0x2e8c3c241198a1e) (w 0x1b145db4bf38efe 0x2fd62ec87a6976f 0x2fde3d385d90b51 0x2e7e008800d173d)) (q (w 0x15a428d83df13b9 0x282a28dc5b30b6a 0x1c0c0094bf98a1e 0x2b3e0328ace8027) (w 0x2a225fdc0e514bd 0x1dc0b14bfd825a 0x1561b5805497ff 0x240201cc0230071))) (q (q (w 0xb1c164490181be 0xa5e16982968593 0x2efa14ac2d30529 0x124407e4bbf8926) (w 0x26960b689a481fb 0x13a2491c4811245 0x60c2a944e98976 0x2b2e0958aca8aa7)) (q (w 0x11022b8c2d30ae1 0x5dc5f0444185ce 0xa6e169829a82ef 0x19c2043c48f010d) (w 0x12445d9467185a6 0x125e16984969767 0x248a59fc491167d 0x123c53a49238ac6)))))) (q (q (q (q (q (w 0x29d60288ae0891f 0x2f8607280e10315 0xf241ee82f50611 0x7c44e7430993aa) (w 0x300e254861e9803 0x29d2602c8ab124d 0x245c2784a75801e 0x132c29a44f18c8e)) (q (w 0x19243fd84f30b22 0x132e1d68449119e 0x2d52603c4750939 0x18b42b4849d140e) (w 0x123a604c47513a6 0x197421e448f8952 0x26b41d18c0b894a 0x1dde5a38776981b))) (q (q (w 0x303e3bc846b0ded 0x6fe11a81bf04cd 0x8d640689d71701 0x53e241814f0941) (w 0x3046251881d1071 0x29f4609c3010f79 0x2e0c3c54c158802 0x305e0fa851e9707)) (q (w 0x30663d884230dcd 0x63260dc4750945 0x1c2fd4c1d8432 0x203411a8b88800f) (w 0x1ebc21186e4846b 0x1ebe03c8b8e8bf7 0x2d6e2528b5b0215 0x2ee2033c06703f1)))) (q (q (q (w 0x307e57b859309c2 0xa52610ca330645 0x1e444344c23839a 0x2ec1184c258e5a) (w 0x8c60c5851e8177 0x1172613c2790da5 0x7e2614c3530262 0x99a615c2ab04be)) (q (w 0x2b2e10c80e11596 0x27ba616c1e10b55 0x8640c549ef80de 0x1892617c2a9054e) (w 0xa62618c12b0242 0x9d42e442998bda 0x17b60f18bc284eb 0x2f0e029800f14b5))) (q (q (w 0x30ce0f082190555 0x22b261ac06f0d99 0x4bc3274c3781c2 0x5ac5c24c398256) (w 0x30f618087a29877 0x30fe0c281870a75 0x88a0dfc233037d 0x6341554223875a)) (q (w 0x1f72619cc3303c2 0x30f653e8401187a 0x1356405861109a9 0x2a02335c66b185d) (w 0xb4c4bd4237846e 0x2a060ba8bfa92f7 0x5bc0b04c419376 0x31161a4898e9887))))) (q (q (q (q (w 0x1ada1e4ca690791 0x1f45624a699502 0x3104534ca691503 0x30261668c089883) (w 0x24e44bc83151261 0x18024bcc00906a2 0x2a121f8c3f107ea 0x238454243f58576)) (q (w 0x3102300c7550eb2 0x12443cf4c418b0a 0x145c3064c478f7a 0x1244360460d85de) (w 0x2cac2488ae69893 0x16e45b886f695cf 0x312e0408ac696e3 0x26ea626c1df0555))) (q (q (w 0x23f2627c131138e 0x12725b8cb7111b6 0x1e40344c5190ea 0xb845f786ba80d3) (w 0x314e03a8ac297df 0x2b8262ac2d90b49 0x117a570c00f026e 0x7d428d4adf95be)) (q (w 0xedc430851d033e 0x221a28dc47513ba 0x2dc262bc39d0d8a 0x164a5b8c5b904f2) (w 0x31662708279165e 0x1a4441085cf1459 0x106447888070672 0x2002348c4e10a1e)))) (q (q (q (w 0x1f343ec8b9b0a1e 0xacc35d480189c2 0x7d431689d2900f 0x7d623a89b9033e) (w 0x26e40fa874d0a39 0x2b1a146c28d08ea 0x1a9c35b80810bce 0x25dc0ba81731882)) (q (w 0x11d42bf828d1132 0xef609683bc851b 0xa362bc85850519 0xdb617a836d1071) (w 0x29fc56f81311365 0x1d360ba89ba8c5b 0xd5c4d98c5b97fa 0x26e40fa836d0a3a))) (q (q (w 0x15fc23a828d0c5a 0x1d3425041f59882 0x7d623a828d03ea 0xa363da84930f49) (w 0x7d62c2857903e9 0x187c310854d0d21 0x1476432864f0ca6 0x4b45fe8c371395)) (q (w 0x1a54620851d0c5b 0x30a42bf893103ea 0x309c5a888f28a3b 0x212c32786530c3e) (w 0xe142f3469190ca 0xe4c0b9869114fe 0x30a428e849d0942 0x24c40fa86951882)))))))))) (q (q (q (q (w 0xfc4502451d8afe 0x143c2d184e10952 0x194c30f86210a9a 0xfc6432884b0c9e) (w 0xfc4098835315bd 0x7d434a8c410c5a 0x1474230857f1262 0x313c4d941f58b0a)) (q (w 0x316a1f8c1f51882 0x15e42c283f103ea 0x7d443d855c83eb 0x1f7446e8a8483eb) (w 0x16140fa43f18fc2 0x14762dc8bee83eb 0x220a316c54d16e1 0xaec449469184f2))) (q (q (w 0x2fbe13182aa940b 0x1de25fec32d0631 0x1e9a613c7750922 0x116261bc7c50922) (w 0x28d222cc35313d2 0x1d3425149e980ee 0x4c4513845c946b 0x310662486bc944f)) (q (w 0x124437f4c4982ea 0x16e45264c4f8df6 0x262c1b889b8949b 0x31762508c5b885e) (w 0x26ea62fc87b0d7d 0x31242504c61967a 0x319659e8c4098c7 0x294a0fac58303e9)))) (q (q (w 0x21742d24a538b72 0xe9458d485d8b72 0x262c2ca89e50d12 0x290c4ee4b1b8832) (w 0x218432c851a9487 0x26e4203856c8a37 0x1c8232cc5771316 0xebc2c945678ace)) (w 0x19e433986190ff6 0x3af8b72 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,810742502202245148),(10,80274013634694),(13,6775131975356348764950071230414920),(25,16309092526),(28,114910240563337),(29,900821640501395593),(42,128657693171867),(51,788223404419457163),(52,13892706443),(54,117660227911766),(57,1058466322848276625),(63,932341341542989959),(67,827014676888993628745944915982),(70,8486466158589753508040),(76,1035948325181448397),(79,777460802746696892727100358698),(81,916177787583101432530488442964),(82,11843327642267988451354),(84,13691846830),(89,103366643761299),(93,1032477053826637493076628840473),(95,100949254004974105169363023),(96,11677712446),(120,1139547610224918688),(121,12416393279),(125,114363102478471),(126,12322906976431257542726),(135,534854176828936409132123234440),(139,122407096840672632358789126),(140,4612208494815015043152),(141,163425615864559321056148537350),(146,990912325082046547),(147,1058449279075721355),(148,2974031),(161,121508115734677),(162,113809990795409),(167,959370085461631116),(184,6774904225824438227951665614864398),(187,125354862911633),(191,80273610948643),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,220458792681506),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,194620672491619),(213,161631833481222),(214,161635054706694),(222,819750800968704134),(223,467997858884264306003884032134),(224,1035927981128999046),(225,284757342233196325944452268058),(227,1049465169229701263),(232,163831125205002),(233,163834346430474),(236,1139539913509036205),(238,9298217483320551882939),(243,837765199746654346),(244,1053944579064430763),(245,1053937981860438154),(246,1053944578930204810),(250,1499231),(254,1040427732599685255),(261,9187568545176204550346),(264,11289668611578937106450),(265,4206308038458818846738),(267,136903963369680),(269,309517352055422027111600873532),(271,851282596369686674),(272,1089971177462849682),(273,111829881547431942942285874),(278,114859759342597480827494432),(279,9334903784443359903912),(280,76170997623344365080494214),(281,102816753819802),(282,5111781311528204629397266617581624),(283,139102986346675),(288,75264561540098963818348705),(302,118208238690451),(314,123624471422195407838773273),(317,1121521665501135008),(325,136351858475160),(326,1117010369157464159),(329,103367400792108542938767439),(330,1414163272303001642),(331,1414163272303001626),(332,7626493056676983223133020365422626),(333,423370803921633306),(346,11585118260682304167978),(350,4280162592940142247998),(356,1139514620849135674),(357,707149264204210315),(363,87970997772435),(374,503637179181652529255754080857739783372866),(387,12027664488512367419398),(388,599233709255209296722970951818),(392,1121521666105155791),(401,4237642504136466479389822913818292476390613026),(402,13208332681419164295238),(413,2028466290842674116885172300431366),(414,1745070),(419,12175256455500821782538),(422,11745443985),(423,1139539913509396685),(434,3948013103325701980174),(438,8929291605748087439565),(471,913676221667813653338948829216),(473,12470404365078758055954),(474,12470512453668838203410),(478,120960977641619),(484,8929188018007982620816),(497,8154420235271450837128),(504,343044839668593234563306839876846297219104),(505,76473708765686172980248776),(506,309521584070535899066340212765),(509,309521584070567438007828676663),(522,896316391606640786),(544,247616723276773655335487995922),(556,8117553796213278105739),(572,8966108532151279632527),(573,28454928446),(574,1139536064883155144),(575,11585073225236054728730),(583,284758551601751309691830812694),(587,11437499272096421175318),(595,100616052613262),(597,194621209395299),(598,16242262243),(599,9298253517067185127626),(600,15705358563),(601,1859799),(602,136355885326525),(613,20106926480518218515334066652735791130),(618,626464155263016676288922845216),(621,109413622153383),(622,614091408057942482793086238886),(626,299613227610234533880162320418),(628,4427691511731091570722),(629,1053958323832209555),(630,136355079921832),(632,8458074324795659913752771180585042),(633,3449203),(641,604188190085763263703031169171),(653,42041866003513379386973345569864057038),(654,96720928460606467012493344),(655,1135036313881641130),(657,114861825377949682839814200),(670,37783396492987540009615416),(674,76473524199153047258488986),(679,599233709292125307270466224332),(681,450391852064268298),(685,13724918087124272185396),(686,1753174),(687,921139219441970303187357696050),(688,1139547611231781084),(690,76473745623141674552754376),(691,76473597954592049942847644),(692,1117027414004367540),(693,1135043461982863540),(694,130306826453197),(695,13892731023),(696,232760536037143348928926007322),(725,9298217483319410770074),(731,9335151508263267696812),(733,28991799358),(734,14351864145614343323654),(735,8486466158039661658246),(736,13208332681419566997542),(737,213311967100962),(738,14942159955973048975366),(739,15089733908562725388294),(740,224856839192610),(741,125359090770065),(742,116009685147786),(743,3481969),(744,111612175433867),(745,3547451),(746,284758551638698843234070356047),(747,3547417),(748,1053955570891857998),(749,3547421),(750,3318049),(751,3911160132179350274058),(752,3187043),(753,3187015),(754,222108060123170),(755,120960977100942),(756,3186983),(758,1058470171944280203),(759,3186987),(761,27716730939),(762,1139539913106481325),(763,118209782169742),(764,3219763),(765,8486466127797655748697),(766,14647165200672710262850),(767,3383607),(768,5111766435693264153259062564683808),(769,3449143),(770,3547447),(771,3383611),(772,423371354281492506),(773,3416379),(774,1139544861915775181),(775,80273610948675),(780,3547457),(781,14942313105852063088706),(782,1860055372762202186),(783,1035908187906162790),(784,1089951383434608754),(785,15052993570294320398402),(786,702641815480746012),(790,41874454781686204860700411545642074137),(791,1896081970489393208),(792,3514703),(793,3187027),(795,284757342233196325944452268046),(797,3468402267056396288026),(799,4612208495364770857040),(802,70730683825120790760251596),(803,3416411),(806,3514715),(807,1116972981198831736),(808,1058466323049701515),(809,1053922586415644778),(812,76473487341698646741295319),(813,8053899350),(814,14295892128),(815,3481959),(817,824254949210833034),(818,267427390867211969617019207712),(819,3416427),(820,3481963),(821,6936818045462168944774),(822,423372453860278304),(824,423371354281426970),(826,71032878431571747421151432),(827,1135036313882042570),(829,1117021357562339383),(830,65977879126102),(831,3383667),(835,1693419988130267197),(838,8634058125577939419334),(839,2040035),(840,37783396492986990253547545),(841,122408203798455938494070850),(842,76171255918323485374070991),(844,34760417753075723381891134),(845,37783396497499936804028478),(847,819741454247182390),(848,1859767),(849,129204361674891),(850,1396182408629731366),(851,986405980031090827),(852,8412701700842472407194),(853,1121521665500774557),(854,1026919683100868776),(858,100067303350326),(873,684627416971264024),(888,4464575988282283245624),(903,120409141239978),(904,8412688190043858378897),(906,819735405792378934),(908,837749804301860922),(909,11806195462790361382941),(911,927821796849270862),(913,963869287847886934),(915,981864992377716826),(917,125903880405126),(919,14429659278),(921,7896026202252887867535),(923,9298001285247925452954),(925,9335169527061367193780),(927,1135006073687965820),(934,117661569917023),(955,9150548933144977547322),(983,8671005660219421614219),(1015,196819561537571),(1016,125359158403281),(1017,8634058125027780444298),(1018,3383655),(1019,846779546565034131),(1020,1657393389329047629),(1021,3449209),(1022,3088705),(1023,136351656902713),(1024,5111781311528352689753460463829072),(1025,12215238719),(1026,13892706439),(1027,102264246083645),(1028,28723363902),(1029,27716730942),(1030,4464580491881910616120),(1031,1058448728716075162),(1032,1896081971361808439),(1033,4464634535077439062072),(1034,4612167960768430080062),(1035,34760565381074805980643366),(1036,4464634540025644253246),(1037,8670960626971994349742),(1038,1026940026280878283),(1039,8412692695292820635790),(1040,8486479672687237652682),(1041,1058448728514674830),(1042,87971467518094),(1043,3468267139824309649430),(1044,1116978477548412987),(1045,13892968618),(1046,113810192146567),(1047,12483739711),(1048,12483674175),(1049,1094477525801844870),(1050,11745280145),(1051,98967724851368),(1052,8929215044004330766538),(1053,37782437010074333683646490),(1054,7490080713748104462364),(1055,1026941676017680538),(1056,13960290457),(1057,1139539913106604205),(1058,118208238665881),(1059,76473708765682324085145753),(1060,113811198836890),(1061,963850593868234838),(1062,8195009592078595304595242908794914),(1063,118207768854664),(1064,100065155334198),(1065,1134987380043858044),(1066,102816552321087),(1067,121506236194840),(1068,3481935),(1069,1121530463204606105),(1070,37783211994023252910866464),(1071,1058466323519676623),(1072,9335169527061367455956),(1073,1135026967227105375),(1074,1134987379708313724),(1075,837755852756664378),(1076,30226244885683271100694562),(1077,1026942225773895887),(1078,1139536064547512480),(1079,162184676409378),(1080,28186492990),(1081,1139536063943147673),(1082,139103523545288),(1083,309521583849251543470790049826),(1084,9335047884785880612942),(1085,14630510679),(1086,13651113095330943262770),(1087,1139544311153205436),(1088,1139528363737342043),(1089,37783396492986990253768733),(1090,968387732895359118),(1091,125358554357967),(1092,981902378725531702),(1093,125908712865887),(1094,7822338331537795268742),(1095,37783396502004084039499810),(1096,1139536064547455136),(1097,36574286084318489246892064),(1098,2629943),(1099,153522398556539472355841482774),(1100,16980418780),(1101,9335038908926667669664),(1102,3449175),(1103,3383639),(1104,3088727),(1105,12215132214),(1106,2810191),(1107,1117010361103884343),(1108,1117010367546572857),(1109,3416445),(1110,113811198787734),(1111,113812004143243),(1112,14315123807345938333762),(1113,96218006110347),(1114,87971266240659),(1115,11745443855),(1116,8633923006042299809964),(1117,120409073827982),(1118,9597706318),(1119,102814740168794),(1120,129205167055014),(1121,102816082477195),(1122,1139544861848600785),(1123,2580791),(1124,14362615894),(1125,120410952958099),(1126,2842967),(1127,34760011924706101771681818),(1128,1896072624640409638),(1129,1139544861848600780),(1130,1040432130981970062),(1131,8486484121853924925523),(1132,8929260079443331440723),(1133,138548934582331),(1134,1035930179346415677),(1135,1089973374874959933),(1136,138550143320125),(1137,1612355193964904486),(1138,95667310641286),(1139,102816082411659),(1140,113812004266123),(1141,11806479191216354689056),(1142,138554371612844),(1143,3383659),(1144,37783396492995787353686090),(1145,37783396456964790304768056),(1146,127007553347719),(1147,127006949105806),(1148,86321998798998),(1149,1711436585058926652),(1150,37783211921947516931080224),(1151,37783211921947516662448157),(1152,118207634554904),(1153,968387732895285383),(1154,1544801199621603384),(1155,16308633686),(1156,9664610390),(1157,14429339750),(1158,7651246166),(1159,3121529),(1160,37783396497499936804012088),(1161,28714165183877209697525786),(1162,2028448957264014187361744988487686),(1163,3416435),(1164,936862532081139847),(1165,13651153631026661179442),(1166,7707625170971151912696707281289250),(1167,80273879416966),(1168,136349642858551),(1169,1139544312092729548),(1170,120960977617083),(1171,14020088512500852416604),(1172,1630371791766306890),(1173,94904920018759747295854618),(1174,14020088512500852293692),(1175,113257751429198),(1176,16242229475),(1177,113810192121991),(1178,129207784136843),(1179,10067492891),(1180,1058466322848465038),(1181,129207784038539),(1182,113261442883662),(1183,1693419987257720888),(1184,129205167054990),(1185,8929070911221921120426),(1186,284754923200821343185275166746),(1187,13651108582383788974135),(1188,11745411217),(1189,124806851911818),(1190,932339692342608022),(1191,1053962723153674387),(1192,3948017612972844769342),(1193,28714202072861757489225750),(1194,990912328639144083),(1195,139104060383445),(1196,842269349196808334),(1197,11745288327),(1198,11745443986),(1199,1135002771730112627),(1200,986406529451376782),(1201,1139544311086096586),(1202,9335043413626142236879),(1203,1103514963975757970),(1204,563001634427650090),(1205,118210050654355),(1206,1058448728715903115),(1207,309521583849156961281545543714),(1208,1695887),(1209,1693488158186602552),(1210,9298086821201158496334),(1211,1026941126060925088),(1212,599234011486632664189098901639),(1213,8080511659036887793727),(1214,102816283836459),(1215,3449191),(1216,810742502202212376),(1217,1026942225773961416),(1218,1026942225639637192),(1219,114363102478511),(1220,1103507267595632840),(1221,125358889951436),(1222,14765654173),(1223,136904500256972),(1224,1053941280395296874),(1225,125359158419656),(1226,13872496542762007986201),(1227,66498742218954119836795020),(1228,1914089222441615402),(1229,113813011087535),(1230,1121521666306441376),(1231,125908712800351),(1232,1117012568180719711),(1233,8043708237934213775455),(1234,10537279627),(1235,981897980679020598),(1236,981897978665754648),(1237,14497194144),(1238,1117010369090683032),(1239,119861130412127),(1240,125908444364895),(1241,7896134285344537362527),(1242,14765596832),(1243,139102919401632),(1244,9335169527061367455961),(1245,117661569777759),(1246,117661570023519),(1247,1121521666105155729),(1248,1035947775424774239),(1249,119861130149983),(1250,846779546028318867),(1251,10335953035),(1252,125359091310749),(1253,1425569),(1254,12550611091),(1255,1026919682631098536),(1256,100065894055990),(1257,139104597270716),(1258,8634062630277010899082),(1259,37783396492988639521259576),(1260,262474119589653374185372729350),(1261,14429921343),(1262,8634067138824709456076),(1263,11806479191216153165853),(1264,13758603409),(1265,120409141239986),(1266,129207314825421),(1267,125358889861273),(1268,129206576603275),(1269,16617195862012337906097615151594356742),(1270,1139539913509281994),(1271,96217536315537),(1272,14362001441),(1273,111829881506892948957519927),(1274,11678261401),(1275,1053937981860438159),(1276,299612622593935916802236678166),(1277,1612355193965133894),(1278,1396146674501828630),(1279,1896081970489475142),(1280,11806479223652149010464),(1281,27918057534),(1282,309521584107429387213759315997),(1283,1103511116020621519),(1284,37783396492988639789695036),(1285,4612208495364099768382),(1286,100616052523143),(1287,103375480398456633684475911),(1288,10335993889),(1289,3514711),(1290,8929215044004330725581),(1291,846779544618852499),(1292,125359158263965),(1293,767558189680284468151704805398),(1294,14765719705),(1295,96218677100583),(1296,1026942225639629000),(1297,8707921672962785788108),(1298,10335928353),(1299,120960977207435),(1300,36573474423075646063656985),(1301,36272091640017462015459362),(1302,202324166148200),(1303,14497218713),(1304,1058466323251216591),(1305,37782953631507185939152930),(1306,990909579726012511),(1307,139104530301141),(1308,1094495119531794579),(1309,981886983818403975),(1310,129207784546474),(1311,120960977158227),(1312,120960976576539),(1313,8634067138824709480654),(1314,120410617757883),(1315,1094477525197996179),(1316,1950092727538876448),(1317,2535600816705940878209742134288410),(1318,309521584107460926705003397145),(1319,102816485294234),(1320,100616992120970),(1321,284754923237728342682875723798),(1322,9335079442422691332250),(1323,9298217483321558556876),(1324,13355924648406880313355),(1325,96218677207186),(1326,2974039),(1327,87970997739655),(1328,12322848430735546228806),(1329,9150404814659709632569),(1330,14765260881),(1331,1657393389530579024),(1332,13893034119),(1333,103366642786331),(1334,1630361895557636173),(1335,1058466873409495179),(1336,1089975025887764626),(1337,8929066404872709161106),(1338,73148092724462484783751307),(1339,1090000317138518221),(1340,1058449279075868826),(1341,936862535436583047),(1342,12618090910408166268950),(1343,120960977551507),(1344,113811735830663),(1345,10537353358),(1346,309521584070535899066608844832),(1347,8356662278288005366263019322441762),(1348,100616052621459),(1349,34760011924705551143452694),(1350,12550643854),(1351,114363102445743),(1352,819751349784854582),(1353,819751350187540534),(1354,614092012594657280801826586802),(1355,70730204160228680669446282),(1356,8634058125027579388042),(1357,100065625620534),(1358,10268885134),(1359,27506309415048039130251290),(1360,842273196279382070),(1361,8670987648019868237962),(1362,11806461176817912307744),(1363,1103514961828012178),(1364,103366643679386),(1365,986406528444915883),(1366,1135011021960085660),(1367,34760122461037210118594582),(1368,6899906535768877908119),(1369,98416425255046),(1370,8412701699742960402574),(1371,4237653393172309381272387603001052294428246045),(1372,579425458483194356600140841094),(1373,28714165179367012799029270),(1374,96217670467723),(1375,8929066404873044705419),(1376,842269348726947979),(1377,129204361478283),(1378,100617059156103),(1379,788210208669253766),(1380,114363102257291),(1381,842274297670394003),(1382,12483674206),(1383,120407261847691),(1384,13651113095330943262802),(1385,111829918476942290041921591),(1386,1612416766616289318),(1387,1878064824006098994),(1388,11437499272096421175334),(1389,120410684416142),(1390,100615448510550),(1391,8929210537655118545042),(1392,8929210537655118815371),(1393,963870386017198219),(1394,1139531665762648237),(1395,76171255841751290015031391),(1396,1121521666306465952),(1397,12215238750),(1398,102815075901590),(1399,127007485976711),(1400,12282347634),(1401,11677876278),(1402,2435231450148756340742),(1403,76171477310752275358351477),(1404,6641602578040591900730),(1405,837768498281513018),(1406,96218006077575),(1407,96218006102151),(1408,120407261913235),(1409,1026919682832433320),(1410,103366643761291),(1411,103366643802282),(1412,103366643802285),(1413,133055739748507),(1414,9335169527061300076717),(1415,102814606057614),(1416,99517547561103),(1417,71032804599555056316268682),(1418,10268844167),(1419,19109822912278910582534009236425588762),(1420,76473487157030168680571050),(1421,39050697307854865712761597436983967794),(1422,1139544861848338604),(1423,118209245298823),(1424,102266326605882),(1425,11745247375),(1426,11745411207),(1427,12282355847),(1428,12214992959),(1429,9298248997517256466510),(1430,1089950283050459253),(1431,1135040156668993653),(1432,1058470170803527855),(1433,9298140916629864972444),(1434,71032730812578761746538634),(1435,614092012926716688527107997874),(1436,119858981978175),(1437,138550679928895),(1438,125358554357905),(1439,12765628834750780792858),(1440,127005338443918),(1441,1058466322915647630),(1442,7969714099905612644415),(1443,9150422813659485626426),(1444,95667712892982),(1445,83568655515672),(1446,9150548930945954291766),(1447,941364485729673359),(1448,74959009283906837427200087),(1449,891813343278465159),(1450,117112015798416),(1451,120407731691654),(1452,11745411211),(1453,534845713757813220527819587718),(1454,12550791307),(1455,102815545647238),(1456,842264949606695046),(1457,6936818041062713122950),(1458,117659958689855),(1459,1026941122302419098),(1460,1026938926500774048),(1461,1026942225773961431),(1462,8154438261760695328822),(1463,84122774093878),(1464,41874454781686204860704915145269444633),(1465,91819959500935),(1466,13208386729564038815782),(1467,8670996655768945770638),(1468,100616052646035),(1469,4746653365566915461932287771361414),(1470,69521130766643865874161798),(1471,10738180177),(1472,1135043460975263849),(1473,1540348726613663766),(1474,100616052621465),(1475,34759975017706604842237978),(1476,1117025763930816617),(1477,564555066033151200969620537478),(1478,1116991675178483832),(1479,8671005660219421343883),(1480,96218006110353),(1481,13355924648408021327914),(1482,13651113095330339184727),(1483,95668316872758),(1484,1026942225639727261),(1485,1135043461781430389),(1486,124806650757288),(1487,1026919682631073959),(1488,9150404784419448447030),(1489,1693419988130259000),(1490,129205234262191),(1491,1711436585058926621),(1492,103367622207080622914215958),(1493,127005875363979),(1494,71032878391039350506381512),(1495,51681207574543),(1496,1139513522210095258),(1497,3357663246472329019406),(1498,927827293534535741),(1499,98967590600848),(1500,1035926881885814886),(1501,28454928443),(1502,118761148645521),(1503,12322888959833724805134),(1504,96218609991815),(1505,11745321099),(1506,102816082534545),(1507,161635054706711),(1508,15089981642828732096546),(1509,87971467567251),(1510,1914089222441812010),(1511,113811198918795),(1512,129206509232267),(1513,1094495119531524243),(1514,113811198886023),(1515,6899870507521614725254),(1516,136351656837177),(1517,4612167957469895024682),(1518,7505328435577908255056601729613842),(1519,1026939473034977425),(1520,100616790794378),(1521,846824135369770964982606528599),(1522,117661771620438),(1523,1040449173881274425),(1524,113811198754843),(1525,117659489394774),(1526,206716307021912),(1527,842273747041992855),(1528,4243174508307478405146),(1529,113648177664765879021682744),(1530,1135035762783133774),(1531,114857251076358489888112700),(1532,4612208494814343954494),(1533,100616052547719),(1534,1049465170840576134),(1535,113809789468811),(1536,1067478468093370536),(1537,69518621698681124309262435),(1538,15385147573955359236188),(1539,139102919524560),(1540,42041866003513681581386122497939964048),(1541,9150548945242827260056),(1542,74961296950422041659637904),(1543,8043618171438351753274),(1544,599231895903395886976105873568),(1545,8486484108109022879815),(1546,6937153602757642903437406078885910),(1547,9298226495469085237418),(1548,8634040080387332194393),(1549,139102919458976),(1550,842273747645841542),(1551,62478827583202574231374084364131311672),(1552,34714767393885933318021884050347961804440849514530),(1553,1414224295265525810),(1554,69516998214038361620414516),(1555,981897980947456058),(1556,120960977592459),(1557,56524034363538295227605134),(1558,9298217483319410811034),(1559,6936818045460759527558),(1560,842258351731556380),(1561,71031291808897980798419078),(1562,136351187067000),(1563,1135026966690234463),(1564,1116995522328051832),(1565,100615851294873),(1566,6937183316948720518830955654995990),(1567,203417369329699),(1568,119860593033311),(1569,10537320590),(1570,9187505489833484738763),(1571,1035947774887903327),(1572,119860593172575),(1573,932341339932147846),(1574,842270998598467723),(1575,981897978934190108),(1576,1139536064547520712),(1577,15772016779),(1578,1711436585663037497),(1579,14228791503),(1580,113648325292738574818271257),(1581,76473487341698646607061201),(1582,76473487341698646472794272),(1583,119861129904223),(1584,8412679184494072807519),(1585,990911779286138975),(1586,8412697198892582289503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c339c2a10b69 0x1c861a4898a8cf3 0x2a2400c8010f91 0xd4c5704c678402) (w 0xd2e1a5898a98d3 0x10bc21687d505f5 0x307c487892698d7 0x1f643e887d50f9a)) (q (w 0x243e0d1819d0342 0x1f243e684e10231 0x4663ec87d51736 0x279c2ca827310ad) (w 0x78435b4c1f8832 0xfc43ef45ab8b56 0x31b60fa86b887e3 0xfd43f04c6f82ea))) (q (q (w 0x14721fac7dd0e0a 0x5bc0b2893f0ffa 0x25143c247fd82ea 0x1ff4638c7e90e16) (w 0x4cc35c892107e2 0x5940fa85b9021a 0x1dfa1f8c17502de 0x5943ee8705128a)) (q (w 0x2b9c5024c7382de 0x2aa2502c5b9186e 0xaec3c38c758266 0x224a63bc2ad11b6) (w 0x297a63cc5b9165e 0x59c5024a5f81ce 0x1ff63fe83f498f7 0xfcc4c583bf13c9)))) (q (q (q (w 0x281263ec42b1132 0x26a413984190af6 0x26840fa89a70862 0x18543fd893f188e) (w 0x10642dc816713be 0x269c21889a904e6 0x31fe61b89a103ea 0x277417b865907e1)) (q (w 0x16042be84310832 0xfc6203845b0946 0x59420c85b90ff9 0x31f44f28c6b02de) (w 0x10ac22d813307e2 0x1ffc20385810afa 0x31040fa84310946 0x1d7a1f8c4a302ea))) (q (q (w 0x224a3fec1f516da 0x2e6c38182bb02ce 0x260c4f2c5b90fb2 0x15f423b84750832) (w 0x10ac2398c6b04e6 0x1efa5b6c43110ae 0x17642878c7d8922 0x313c43a8c7e9903)) (q (w 0x2db44cf898b090e 0x1e821f8c3f10ffa 0x28bc3ff4c7d98fa 0xaec63c4a2f83ea) (w 0x1f8a63cc17502ca 0x18cc28781a50146 0x1384458885d0bc2 0x164a051c4bb0b16))))) (q (q (q (q (w 0x1e4c05144bb965a 0x17860ba86cc8147 0x5d40b28b2f10b9 0x2cb61f8849c8c67) (w 0x1292395c8cb0e55 0x320e47e8c7f82ca 0x1f643818b9b0576 0x11dc2be82fb0b72)) (q (w 0x2cb4230847308e2 0xfc460383f1145e 0x28cc10480ba945f 0x11ac3c687250f82) (w 0x28142d38425084e 0x184c45582bb15ce 0x269c13885b913be 0x129205dcc3703ea))) (q (q (w 0x2c2c0ae4a059892 0x15f45738c82990b 0x118450c8c4f0576 0x9c46288c37165a) (w 0x28bc4d3899f1342 0xfc60fa85b907e2 0x277617a83bb13b9 0x26bc4d889931469)) (q (w 0x124c3d343f187e2 0x28d621186dc945f 0x1b3a596c1670d61 0x1ffc4ef4c8382ea) (w 0x7d42dc816502e6 0x24462708910990f 0xaec38387050a1e 0x32262dc8b2f11fa)))) (q (q (q (w 0x59423085810d9e 0x5cc3ff817502de 0x23c43654c8b83ea 0x261c19c86c90d9e) (w 0x10642c083f50c02 0x5d43ff8c8b093a 0x16e40b2816f02e6 0xfd62be83f103ea)) (q (w 0x3222300c071011d 0x12341bb8601165a 0x1ffc3ac885708c2 0x288450c898703ea) (w 0x197425184310b02 0x15f41f883f5094a 0x1d5a2f0c5e107eb 0x12942518a21130e))) (q (q (w 0xfd61f883f50bc2 0x243a2f0c1750d89 0x10c4230885704e6 0x19142f084a50946) (w 0xfd417b87d50ece 0xfd62be83f103ea 0x2b1c456812b1571 0x2a3c5648313081a)) (q (w 0x1adc478c1f50102 0x314425181750b02 0xfd61fa83f110ea 0x178425288f10e9d) (w 0xfc41fa82f70c8a 0x191615d86b087eb 0x23c60af80550719 0x2cbc36788ff0d61)))))) (q (q (q (q (q (w 0x39c20b490f8b72 0x11844874ab98626 0x1ffc0ba816f02ca 0x1274252817303ea) (w 0x5d43668c510afa 0x12940ba86c5094a 0xd2c20583889593 0x514030434b87e2)) (q (w 0x1c41c7840d011e 0xbdc36289e902ea 0xfd4564834b0342 0x654118406187e2) (w 0x10140a9838a811f 0x260c251845708ba 0x2b2403083f10e42 0x2db42f084a2828b))) (q (q (w 0x7d456481450ece 0x5d462f806180c2 0x15ec0464145894a 0x27941028549089e) (w 0x34c21182bb12a6 0x1f543b387d90e06 0x264c26084c70f5a 0x1ffc42b8145180e)) (q (w 0x12940b2816f02e6 0x1841f881f5093a 0x8c63178614828b 0x5bc45386fd190e) (w 0x7d444481450832 0x1844e0887b0f6a 0x128c51088208697 0x222c0a288630696)))) (q (q (q (w 0xd2e1f880610af6 0x16cc156823105c1 0x10f40b288a70ac6 0xd2c43a88810946) (w 0x10642dc857b1382 0x1ea44458889028a 0x7d4030887b0f6a 0x229c44186fc8463)) (q (w 0x270a1a5c7b502de 0xd2c2518a21130e 0x22240a2841907e2 0x1ecc0fa87a91116) (w 0x8c6030887b0462 0x218c43a88c90945 0x18443d888b0462 0xc6c0178c668463))) (q (q (w 0x116c0a9838f0af6 0xf6c1f8823105ea 0x1842518173087a 0xfec57d434b828a) (w 0x64c43281970266 0x188438a81951096 0x1ffc47a83bd08b6 0x10f41ed845903ea)) (q (w 0x51403084a302e6 0x8c41f889930696 0xd2c0fa80610b0e 0x1e121c4c2311326) (w 0x1c2c0698aaf124a 0x1ed43b787e90dd6 0x10f41ed834b0712 0x264c251816f02e6))))) (q (q (q (q (w 0x8c40a2806103ea 0x5cc4b2843c8697 0xfc41a584750946 0xd2e118814500c2) (w 0x15244168ab302b9 0x2084227845306a6 0x128c26384c10af6 0x204434e438982e6)) (q (w 0xe243e88b9b124e 0x130420c8a570f9a 0x7d43b387d505ee 0xde443c87d908c2) (w 0x10f40b984a307e2 0x10fc0a2806105f2 0x1f02030c34b0462 0x28120a2c7a30922))) (q (q (w 0x8c603089af085a 0xc2c2528a8f1395 0xc2e0308231085a 0x270a1a5c87b1192) (w 0xd2c252832b151e 0x8c611880610616 0x1d52185c90f0d99 0x5d4487434b92be)) (q (w 0x5bc0fa87ff0afa 0x1274230817302ca 0x184118842d180e 0x23a1c4c1750d9a) (w 0xe24252408f831e 0x117a1c4c061085a 0xfc61ab893b0a8e 0x1bea1faca2f0f6d)))) (q (q (q (w 0x20a202c6fd0926 0x1d32205c0b7101e 0x1454612440d8712 0x22ac3fd85a9127e) (w 0x155c2ac86130c2a 0x59c44989df097e 0x15ec3ff88570832 0x7d42dc8841094a)) (q (w 0x10341468061063a 0x8c423b840508c2 0x11dc2028c770712 0x8c41c483f5081a) (w 0x1e8a216c40d0946 0x1ff222cc7b30926 0x129417982ef183e 0xaec496869d0ff6))) (q (q (w 0x1842308477080a 0xa342a6840d0462 0x10b422c84a30712 0x10b61c483f5081a) (w 0x10b2248c503148d 0x8c4030840d136e 0x2a5405788ac881b 0xd4c2278453158e)) (q (w 0x2045478987061e 0x1034118806103ea 0x23f42a586b70712 0x1ffc0ba81650b72) (w 0x5cc2bd846103ea 0x5d40b78644885b 0x54c5e9818e889f 0x2d0c52b89e901f6))))))) (q (q (q (q (q (q (w 0x103403082ef06a2 0x113c21640fb8462 0x1b3c118847501f6 0x3ee118847502ea) (w 0xcac40f815308f1 0xbcc17880fb093a 0x3ee206823100c2 0xc34216ca8f0d6d)) (q (w 0x161c0ba840d00c2 0x3ee07d838903ea 0x18421c4c2bb10b9 0x10b2227c4a90c3a) (w 0xbc4195881f00e2 0x25dc206806105e6 0x1034118806105e6 0x124c3af406181f6))) (q (q (w 0x1b7a07dc1f50ec2 0x182118c6dd0926 0x15dc4dd432b8ae6 0x10b60ba8061081b) (w 0x124c0698aaf0ee9 0x11e607d81f500da 0x18443d85770d7d 0x66426d450382ea)) (q (w 0x90226dc20103da 0xa9c4ac82d10472 0x2b1c45680af09b6 0xc3c196845303fe) (w 0x7d40408a8f130e 0x1a9c23a832b02de 0x1840b985030aee 0x13ac56f430f885a)))) (q (q (q (w 0x22b222fc13308be 0xc3c18d8453005a 0x10b44e58a8f130e 0x1842ba85770a06) (w 0x11d4239868f14ae 0xc3e21680610a06 0x9bc28784a90cc9 0x22643e4873f0576)) (q (w 0x1c0c37187cd0fa2 0x68c0ce81a10ece 0x15d441c8339188a 0x5940fa85b90a06) (w 0x10b4195817302de 0xc3c24e8433042e 0x15d433a44eb80c2 0xd4441c45039116))) (q (q (w 0x10cc21b84eb0a06 0x10b41878217093a 0x1afa10bc0610656 0x222c4c783770c02) (w 0x128c217887b135e 0xc3e0308217094a 0x10bc25189b11325 0x18410b84a5086e)) (q (w 0x264c03886c48657 0x128c187832b11e2 0x18410b84a5086e 0xcac2ba8bac885b) (w 0x10bc21b842d061e 0x1860308217094a 0x310210bc5b911fd 0x138431f430f8742))))) (q (q (q (q (w 0xcae03083931902 0x213c08381c90071 0x125424c80df0e5e 0x2b9c195442d80c2) (w 0x11844cf8875186e 0x1604623857d1342 0x321420b432b935e 0x13ae03084950932)) (q (w 0x15dc030830f0655 0x59c1c4432b935e 0x140e2158c648713 0xbb22f0c4311439) (w 0x144c235867f0f1a 0x18442138425097a 0x321c63d8389042e 0x21ec0b2816f189e))) (q (q (w 0x9cc5738c37028a 0x85e4d081f5134e 0x85c250841911e5 0x269c030839304e6) (w 0x51425489a103ea 0x19fc5ee4217986e 0x1c942e386110c6a 0x45408882e10f1a)) (q (w 0x251415880cb019e 0x21ec2dc820d155e 0x38c07389a285db 0xee420b4513935e) (w 0x85c62d8c628c03 0x160462385e11352 0x31f44d780610afa 0x318a10bc32b133e)))) (q (q (q (w 0x26bc10b861d885e 0x2cb418542178656 0x7d4195c7ff0617 0x3b40308217073a) (w 0x18fe362886c8c5f 0x1b04367846b0d61 0x85c1ce816f0c5e 0x2004635464580c2)) (q (w 0xe4c20c842b1316 0x199603085810732 0x85c1ce81730d5d 0x2264443469d80c2) (w 0x1a9e03083991246 0x31ca176c4a905d9 0x1ef4382877f022a 0xbb435d472182de))) (q (q (w 0x1c8436486cb0d62 0x5940308217073a 0xe740fa86b902de 0x2512176c061042e) (w 0x2f9410b4721822a 0x1a723dac06110f6 0x13f2322c57d0c8a 0x21f4222820512fa)) (q (w 0x12a4477867f15a2 0x143404081ff0ce6 0x164c29486b70d12 0x1b0436384e1075e) (w 0x21ec1c986c91212 0x234c2a58581073a 0x1b3403082170732 0x16042be839d05da)))))) (q (q (q (q (q (w 0x7d40b987ff02ca 0x191444c8887079e 0x1abc10b80610932 0x18410b839d02e6) (w 0x262c50c84a085db 0xebe030839b0732 0xfac317842d10ad 0x118408c8887075e)) (q (w 0x85c1c986650942 0xbb42c0857d00c2 0x1841ce863e8233 0x125444c898a875f) (w 0x4640308399075e 0x21b208cc21705da 0x46435f42ed9316 0x18410b839d10f6))) (q (q (w 0x290a08cc7b50aee 0x28a10bc4a1080e 0x139c28a850f08da 0x12ec63c8633125a) (w 0xaec0b28119087e 0x1b340ba816f0d62 0x22ac308867f0d96 0x321c30a87fb0c26)) (q (w 0x5bc0fa87ff0d62 0xaaa051c17502e6 0x28a1d7c70f14e2 0x201c2d240a387de) (w 0x15342ca868b1156 0x7d43ff86cd0a1e 0xcae1958856880f 0x1174513836906b9)))) (q (q (q (w 0xcaa222c11900c2 0x2cf419484eb01be 0x118423884771326 0x85c08c806103ea) (w 0x46403080a3042f 0x320c10b40a38afa 0x28c2be811900c2 0x2b3c52f872a8147)) (q (w 0xbcc17b83a302ea 0x28e08c80610146 0xefc1db8c5b0a35 0x28c23a88991486) (w 0x182051c11900c2 0x2ae400a421790d6 0x30a42be839d0cca 0xe6417d83bd076e))) (q (q (w 0x28c10b80610736 0x544176432b8232 0xe0c1958659082e 0xbec1db845708b6) (w 0xe6408c82170afa 0x1b1403080a30736 0x28e03080a3073a 0x1aec13782b314a5)) (q (w 0x15dc05142178d5e 0xcae4d88c608147 0x46423880610146 0xe74362886a88db) (w 0x18408c846d0977 0x146e028816288db 0x1d32317c3fb0ee9 0xf6c630463f8146))))) (q (q (q (q (w 0x26c4521863f0942 0x11b4051811900c2 0x1fc01589328c7f 0x1841cd81cd0066) (w 0x101c1fd87808067 0x18431f839d0d96 0x9c40fa80a300da 0x13842bd86c68c8b)) (q (w 0x1841c9850f0a52 0x147430b85cf0d92 0x18fc1ce816502de 0x20ea32cc27100c2) (w 0x2cb435d80150066 0x116c08681230d5e 0x1841ce83bd0776 0x1b1417d40339852))) (q (q (w 0xe741cc8033077b 0x9c432c80610736 0x1ae423681190c7e 0x18431f839d03ea) (w 0xe644f389768067 0x1966362817300c2 0x18fc1ce81190066 0x18fc1ce86cd00c2)) (q (w 0xfec365403380c2 0xe7432287ff168e 0x28c03680610c7e 0x101c3b543fb83ea) (w 0x7d41fd86cb169a 0x18431f839d0146 0xe7432c40338066 0xcc31f811900c2)))) (q (q (q (w 0x18431f839d0d9a 0x1841ce86ce8067 0xef2019c0330c7e 0x2f0435b43bd8776) (w 0x13721fdc06109da 0x17341fd83bd095a 0x58c56d817301d6 0x11741c2838302be)) (q (w 0x30a4019813308b6 0x11b4051811903ea 0x18fc1cd839d0732 0xfdc24b403380c2) (w 0x165436b86e90db2 0x1dba1dec1f5132a 0x17fc3fd83bd18e2 0x147403686110c2a))) (q (q (w 0x5cc08681330ffe 0x128452a816502de 0x1a9c2a583e507be 0xcc44c88d3110e) (w 0x18fc1cc839d0736 0x46403081f508da 0x34c10b40338146 0x7d4051806d0d5e)) (q (w 0x7d436586b902ca 0x1c340698aae842f 0x1dc437687870fd6 0x28c036816f042e) (w 0x11c44ee421783ea 0x46403089bb167a 0x11121dec0a31362 0x1bec0b2812308ee)))))))) (q (q (q (q (q (q (q (w 0xef422c847914a6 0x1dd4069826f0566 0x46407d823107ea 0x7d4051806d0926) (w 0xf7e2b98032877b 0xf7c030839d042d 0xa1c2cd4217877a 0x68c0ce84c70986)) (q (w 0x12542388887050f 0x184019811903ea 0x1b1457443df877a 0xef41ce821707be) (w 0x1cca10bc03300c2 0x7d40af815d129e 0xef608c81330146 0xda41ae8ae30a35))) (q (q (w 0x7d41de849908ba 0x46409980a300c2 0x2042b9845e877b 0x18424c815f070a) (w 0x46409980330146 0x1b1c22789de87bf 0x1b2c36485b90d62 0xce41ce86af04de)) (q (w 0x15cc2ba8165151a 0x11741c2803302be 0x4cc1de83df00c2 0x7d435c8119042e) (w 0x85c1de8061073a 0x85c1de839d0d9e 0x15cc22c421780c2 0xcc0b7840508f2)))) (q (q (q (w 0x1582051c0a30462 0x11544c7820b06e2 0x290c051883f0942 0x11d4019889900c2) (w 0x1592051c119042e 0x226403083990736 0x82e08c84750066 0x85c10583bd0145)) (q (w 0xe7436289768147 0x5cc21d863f0417 0x18408c80330146 0x28e2be89ae8067) (w 0x59c627830f1431 0xacc0518ae711fa 0x30dc23080610b72 0x269c1398c27133e))) (q (q (w 0x26ea08cc9a103ea 0x11c40308b3d0afa 0x85c2be89b0842f 0x101423c8458842f) (w 0x18459e830a861f 0x7d43ff885708c2 0x2dc2185c47108ee 0x1f645cd870302ce)) (q (w 0x118410b830b0faa 0x46642b811908ee 0x116424982730c5d 0x3ec1fa806d051a) (w 0x15dc4d7421783ea 0x11c42bb832a8617 0x46603081190616 0x26bc4cf850300c1))))) (q (q (q (q (w 0x19fc220891a8657 0x32c21384bd08de 0x31ec1c48b710c22 0x313c0b389df155e) (w 0x9cc61b887b0b72 0x269c0a2820d15ce 0x12820a2cc2703ea 0x26840a2816f0656)) (q (w 0x187408c89a90146 0x80a0a2c119135e 0x1c7c0e689bd00f6 0x43409681311076) (w 0x124c4d8874d107e 0x34c0b38abb034e 0xef614680fb04e6 0x10121efc9b11391))) (q (q (w 0x1dd41fa83df077a 0x5142be806d0926 0x15f411881f50232 0x141c1068c22877b) (w 0x18cc62c850d1216 0x184430381750066 0xacc17086150ff6 0x1b3425981650b72)) (q (w 0x7d43ff817518de 0x5d435d83bd042e 0x2a121efc1750d9e 0x1e1437b878318ee) (w 0x1faa1fac5b91076 0x1dc43868787128a 0x142459681cd07ea 0x262c40e8b3d06e2)))) (q (q (q (w 0x43409184190856 0x1841ef883f0942 0x85c08c81450066 0x85e0fa87ff077a) (w 0x244c31181110b8d 0x109c1b380cb019e 0x21745298703084a 0x5940b78a4d11fa)) (q (w 0x1e3c39484b70b72 0x7d43b3820d0566 0x116c05580c28197 0x10644f281230296) (w 0x1f4416780cb0942 0x1f543ec8b9b0efa 0x85c0d181a105f2 0x5141de81f50ffe))) (q (q (w 0x28fc48d40ab8232 0x1844489867f021a 0x5940b782e10da2 0x1ffc1598b1b0942) (w 0x153437180330b72 0x7d436b820d0dd6 0x8c437686d90dd2 0x4640a283bd0156)) (q (w 0xc3a067c5730157 0x29dc4c784a102de 0x26c2088c0330aee 0x44411842178aee) (w 0x2ac06782170aee 0x1242055c119028a 0x15f457180eb1066 0x5740af84b5004a)))))) (q (q (q (q (q (w 0x1840fa849918ea 0x3182067c0330266 0x15f422d89b10776 0x1840518133019e) (w 0x24ec0af40cf8156 0x14344884111926a 0x16042598c471446 0xcc030846106de)) (q (w 0x7d44d38273135e 0x313c05d83888233 0x30dc250816502de 0x2b9c0fa89a704e6) (w 0x268457381190656 0x2ee0678c371352 0x29c415581e50315 0x20a08cc03303ea))) (q (q (w 0x26c41558b3d03c2 0x46400780e3015e 0x31d40ae815f004a 0x4cc030849908e2) (w 0x12cc2d540af8066 0x5160ba80330266 0x514250840902b9 0x20fa0a2c13308b6)) (q (w 0x2bc0a289b10e9a 0x2ac06780bb0266 0x1032067c5730177 0x4cc057883f02ea) (w 0x2ec10b80cf0616 0xeec51840ab8156 0x295c25784c10cea 0x15f4036887b06a2)))) (q (q (q (w 0xe6c1cc803303ea 0x2a2057c0610156 0x11ac31640bb97a2 0x188432788650c4a) (w 0x2ec01940cf8e4e 0x184055839b0732 0x2ec06786d28177 0x2ee0b78165015e)) (q (w 0x1df437180cb0fa1 0x32e3ea87d91736 0x15ac282819f11d9 0x2d420b83ed0706) (w 0xcc09c8151014e 0x12640fa887b00da 0x33e030849b02de 0x516073807d02c5))) (q (q (w 0xee420b838702c5 0x51405d821781c6 0x7d443d806d0156 0x33a05dc0610936) (w 0xcc05580bb126a 0x32c17d40bb815e 0xe643ff84b30176 0x2bc03080ab0736)) (q (w 0x2ee0fa887b00da 0xd540b080e3011d 0xf7433b8ab9070a 0x18401984a1110e) (w 0x32e03083991316 0xd5407180e71119 0x131428f8505129a 0x12cc06581a105f2))))) (q (q (q (q (w 0xe6c1cc80330176 0x21ec03680610156 0x9bc39040bb83ea 0x188438a86250da6) (w 0x32e0fa87270e32 0x21ec03685770175 0xc5449c40bb83ea 0x30a453f808f00fa)) (q (w 0x295c26089311326 0xcc05780bb06a2 0x184055839b0732 0x2ee0718600815f) (w 0x7741c289410151 0x1841cd83990966 0x1afc05780330156 0x21ec03080ab073a))) (q (q (w 0x295c26086a8819f 0x2bc067813306a2 0x18405583990736 0xd6c33b40ab8066) (w 0x13425985e11356 0x5cc0198a9d02ba 0x2ac4d780df0862 0x33e2f080aa815f)) (q (w 0x105c0a18029032d 0x5740268451085a 0x37c0b98b01153a 0x131428240298862) (w 0xa406741dd8982 0x22cc35b40298156 0x5cc067c131159e 0x1ada167c0af0156)))) (q (q (q (w 0x5cc185cb1515fe 0xb3c38f430f8156 0xa40368493061e 0x2ac0b98b0103ea) (w 0xfc40af42cf815e 0x4644d980330262 0x31d44e6815d01b6 0x2bc01482cf0266)) (q (w 0x1782014c0ab02e6 0xe1c20b857d1616 0x10c406f872f02ba 0xa4055817300c2) (w 0x2734457808e815f 0x7d441680af00da 0xa401980ab02e6 0x29fc416808e815f))) (q (q (w 0x295c260886b1852 0xe64057887b06a2 0x18405581730052 0xba44ec40298066) (w 0xa462e80608157 0x13ac0888512815f 0x2bc43a84b30652 0xcc01480610146)) (q (w 0x28e624899f135e 0x1522088c57d0e99 0x258c27f89d3043e 0x10f451b85630776) (w 0x20fc099812d0ae6 0x15f408889b50942 0x28c23a889903ea 0x116a088c0290066))))))) (q (q (q (q (q (q (w 0xa423a81510826 0x2e2449586ba82a3 0x173c2858529039a 0x184430b84550c0e) (w 0x1841c9810d0a3a 0x5bc0ba81650066 0xa46048032843f 0xb3c58886b6859f)) (q (w 0x105c10f83c102c6 0x2184194850d0a32 0x316c5aa8c6f0746 0x16040ba816f00c2) (w 0x15dc3ff84b3069e 0x2264057815103ea 0x444014803308ea 0x14041d740af8146))) (q (q (w 0x116c1db83c110c2 0x15dc057813308ba 0x28c23a803303ea 0x179a057c1110052) (w 0x116c1e4800b0816 0x101423c813314de 0x11d4019816f02ea 0x54622c80290146)) (q (w 0x1dd424b88c708fd 0x9cc24980d3055a 0xf94146806d13a6 0xbec4c7810d0266) (w 0x5444da84a1107e 0x3ec118845914ee 0x11d444c81f5015e 0x44401480330146)))) (q (q (q (w 0x11d444c89c8815f 0x150c4f640fb8052 0xe8c44d881d0c1a 0x172c4da84a116aa) (w 0x2264030811102e6 0xa401980a308ea 0x128453b898e8223 0x2bc0b985e1108e)) (q (w 0x28c23a88990222 0x241a051c0330052 0x21ec03080a3073a 0x38c1508138815f) (w 0xe141aa894d02be 0x13142d885050a0e 0x21b426084c70342 0x18424c84950912))) (q (q (w 0x44601980a30052 0x2fcc294892b1711 0x185c30387fb0b9e 0xe4c28e86110c2a) (w 0x59403080a3073a 0xe74636415182de 0x54210fc0610146 0x14142a581cd0a1a)) (q (w 0x29c1c183ed0a16 0x24d409c83b90176 0x5bc44384b3021a 0x316c10f81f50ffe) (w 0x1841cc82ed015e 0x160405180331132 0xa408885e10aee 0x16d42b3850682a3))))) (q (q (q (q (w 0x7d601980290b5e 0xe0c1aa80bb0195 0x5bc0b288870bc2 0x316c051839905da) (w 0x18401980af1132 0x2212065c1110052 0x79a0aac0a302aa 0x5540b188ad00ee)) (q (w 0x7d428c80cb0a16 0x221c2598151028a 0x1841cc82ed02de 0xa401981111132) (w 0x19e401440cb8146 0x7fc05441518066 0xe6417681530736 0x28c014889900c2))) (q (q (w 0x1404481818a82ab 0x54c095815102aa 0xe6417684b3126a 0xa4019889900c2) (w 0xe0c05d41518146 0x184154850b0232 0x28c0a280330966 0x79410b818a8177)) (q (w 0x32c0a881450176 0x28c0308c5b110e 0xcc0888899015e 0xe7443d86bf0052) (w 0x25e2057c0610146 0x24e40cb802f0402 0x12844e98153059a 0x221c42f8a070776)))) (q (q (q (w 0x210c61488990266 0x3ec53f845d08ae 0x28c057835108ea 0xa603080330052) (w 0x1bda019cb2d0d5d 0xd62030c6d902ce 0xb4c47540a386d6 0x1b840b386fe815f)) (q (w 0x32e0b686ba8177 0x24a207dc0290435 0x5f425241118682 0x19404541198742) (w 0xa43ff866c828b 0x5565da87a682a3 0x2baa0f3c0291405 0xa456641f58052))) (q (q (w 0x30601480c0842f 0x79a10dc121163d 0x77c0c5421f8c8e 0x2c1a146c2ab0463) (w 0x2452167c2e1055a 0x5d425242ed867e 0xa431d430f8742 0xcae59587a48653)) (q (w 0x112a1a7c02907f9 0xa422443598052 0xdbe014844686cf 0x100a1b8c0290801) (w 0xa41ff43838052 0xe26014844c870b 0xdfa1bec02906f9 0xa41bd437f8052)))))) (q (q (q (q (q (w 0xe06014838086f7 0x209a1ccc02913ad 0xa4514439b8052 0xede014880a875f) (w 0x1a6a1dec0291025 0xa42dd43c18052 0xf7601488708793 0x11ea1efc0291011)) (q (w 0xa400d43f18052 0xa6e014829a8037 0x17ca1fac02914c1 0xa44b443f78052) (w 0xff6014881487f7 0xaf21ffc029102d 0xa440c42bd8052 0x5c601481708803))) (q (q (w 0x2822201c0291415 0xa430444058052 0x10260148570880f 0x2f6a205c0291775) (w 0xa45d7440d8052 0x10b601486708827 0x8d221ec02917e1 0xa437842358052)) (q (w 0x111601484ca8883 0x3052223c02917f1 0xa440644498052 0x11360148b828897) (w 0x30f2227c02909e1 0xa426a44518052 0x115650983708053 0x702204c1150811)))) (q (q (q (w 0x71c0ff4459804e 0xd0404387b0838f 0x11760bd86ca810f 0x1db222fc0af0f05) (w 0xe84365446d8b06 0x11ee59e86ca88f3 0x1d52248c1750d95 0x1c22249c6cb106a)) (q (w 0x1b2a256c7eb0576 0x47431044b380de 0xb2c58a84cb82ba 0x36c4d286208597) (w 0x36431044d581b2 0x1fc404944dd81b6 0x21543c14093820a 0x50c08244eb85a6))) (q (q (w 0x21dc2d441438942 0xef410386970aae 0x13b61cd83b70896 0x1b2a278c12f12d9) (w 0x1f4443a84390232 0xacc1db8a8689ff 0x1354165450385a6 0x9c420f84ec8597)) (q (w 0xe9c2d38a2b0a06 0x81c1db83290d2e 0x1e0c3b684eb080e 0x1f043d980c901ba) (w 0x1cbc0b0810d025e 0x1f3c03289c7159e 0xaec23087350f2a 0x59436582cb0e12))))) (q (q (q (q (w 0x1d52165c4ff0fd6 0x1b2c16584dd13de 0xe9e16e891c8597 0x172a26ac8ab03cd) (w 0xb2e36582cb0fa2 0x2b4275c95b0c41 0x1b2c0b288351722 0x1640a244ed8eaa)) (q (w 0x286424a833709da 0x1b2c0b3870917be 0x1f440b282cb0dd2 0x16408f8148828b) (w 0x2cf41f384ed09ff 0x1c245ef81450946 0xb2c37481670d96 0xc620a2c7d102ca))) (q (q (w 0x1882165c4170b02 0x98c27844ed815a 0x98e3508b351186 0xe42284c16f15d9) (w 0x2c44ea4513952e 0x22844ca4135826a 0x146e32f89fa8a33 0xaaa28ec47705a1)) (q (w 0x153428c425984b2 0x259c49245299752 0xa4a2a1c47513a6 0x2d82149cbbf114a) (w 0x31c05c45578376 0x6dc5b040b9878a 0xf1624c838e818f 0x12661898153071d)))) (q (q (q (w 0xe222b0c3ad0651 0xdac1ad4563875a 0x440068b8a8acb 0x2403c8b7c801b) (w 0x1ada03cc1e903da 0xa0c2cd45679056 0x7ac02b8ae08507 0x15243508b368ad7)) (q (w 0x70c03189368ae3 0x2cf425145ab8c6e 0x5ec25045b582ea 0xc3c44845b98912) (w 0x314082430f82ea 0x12240b784a0818b 0x171e01f85bc8b77 0xe0a0f4c56b03d1))) (q (q (w 0x13cc1ee456b875a 0x167c2d887a68bc3 0x17ce156850d0a96 0xf7a300c20d0735) (w 0x13542d246079426 0x21e043837c8c13 0xeb430bcad703cd 0x18b652483c88c3b)) (q (w 0xfc2317c58317cd 0x2f40a446339332 0xbc419880c4817b 0x18de33483f0818b) (w 0x7ea304c50f0c11 0x21ca22cc1ff08b2 0x2dc110463b82e6 0x46621c81188c7f))))))))) (q (q (q (q (q (q (q (q (w 0xb3a322c5cb10ea 0x2d941db465983c2 0x147e347851e8ccb 0x147c0cc862f08b1) (w 0x22a4036874903c2 0x196c33e8ad480db 0x152c62a44598b36 0x143c1ee897f08b2)) (q (w 0x9a45b2806d0f62 0x1a5c3b082711152 0x22a421d87b70cca 0x1b63b0826f0dbe) (w 0x1b43d686450d7d 0x1b63b0826f0dbe 0x180c12880c91069 0x2d9403686bf07ba))) (q (q (w 0x1fa036c7610e92 0x25243a4407f8376 0x1b635f806d034e 0x18ca22cc63107bd) (w 0xafc581451f8682 0xd041c442bf8586 0x1d8c3af876b075a 0x16a2317c76d0587)) (q (w 0x264c250463389aa 0xb4c42a875a8cb7 0x1dbc49f87688ccb 0x2fe22c80be8cdb) (w 0xe561cb83950c45 0xe5e3b485750edd 0x11f431c8c050ee1 0x1d9c17e830d06e2)))) (q (q (q (w 0x1dbc2bd876d08c2 0x1dac2c0806d0aea 0x3245b78b4d078a 0x1604229816302be) (w 0x21441b5835d0aea 0xc361b5835d06f2 0x57c1aec17315c5 0x114c186805102c6)) (q (w 0xac55940518b02 0x1c52186c823101e 0x15f407380e3157e 0x2dec25a892486d7) (w 0x2042bd85730ae2 0x2e9c23a877088fb 0x51c47786f50d2e 0x249419c84fd08c2))) (q (q (w 0x1da45bd85bf0952 0x1db415581cd02be 0x2acc38a80b108fa 0xc343b5836b16c6) (w 0x2a84456808111ce 0x1d9c0288ab4828f 0x14a443a877080a3 0x1d9c02887630fe6)) (q (w 0x2a62294c5750ede 0x1ffc294892511ee 0x11f43b681470aea 0x1c5455986d70162) (w 0x2d8c036830d16de 0x22b4064836b11ce 0x2a6a0a3c0811542 0x136a1b5c08112b6))))) (q (q (q (q (w 0xe3c1c6882b00ae 0x5cc20a438f8102 0x3c0298bff1166 0x51c040882b09b6) (w 0x1440e0441586d6 0xd7c0cc8b570bce 0x15c0f687150402 0x20420a839106d2)) (q (w 0x7fc1b58147071e 0x2b454d40518102 0x20ac0f187150102 0x2044e8836b00a2) (w 0x51e0b7882480a3 0xda608a82b10859 0x4540ff81cd0859 0x1d8c3ad82b106d7))) (q (q (w 0x18bc09f836e871f 0x18e42eb864701de 0x1ffc1d68ba90c82 0x15d43b6876f169a) (w 0xd0403686d70af6 0x3be3b1876b0ebe 0x2a541b8854b0a31 0x1b5c3b78b4d0ffe)) (q (w 0x29745c9413f80da 0x1db41d684a90706 0x1da4180813f0ae6 0x1b43b581cd01de) (w 0x38c058830d0556 0x58c51280c91566 0x1d8c1c78aa1139a 0x3be00780510ebe)))) (q (q (q (w 0x3be077812d13a1 0x7fc571805712c1 0x4c40af816302e6 0x4fc1b58762827f) (w 0x1d6c15880ef0e2a 0x256c077871511ce 0x20d435c40ef8dea 0x11541ef40ef81de)) (q (w 0x2752186c301027f 0x1ad4077436b8786 0x3bc0b78a9281df 0x1da45a6830c871f) (w 0x1056036857b0ae6 0xe0c5d48301072d 0x10543b68607075a 0x1b5c06480e700da))) (q (q (w 0x1ec57f876302c2 0x1d7c1c7869f0246 0x3bc0b7866500a2 0x3be159863280a3) (w 0x16aa1c7c54d0805 0x11ac38343978682 0x18dc27e44158fce 0x11f6138878488ab)) (q (w 0x116a26dc2df092d 0x150429f82a7096a 0x7341fd44fd8ae6 0xa6e106829a8a33) (w 0xb9417484f70f25 0xe0c1e883b48a53 0xf642ad43b586e2 0x1a5c15980ef0b4a)))))) (q (q (q (q (q (w 0x2b450b453f876e 0x156e0b789b48a83 0x26122d5c68f0a0d 0x175e0818107066e) (w 0xfce21a843907e5 0x1e62317c1e51609 0x1e8c3d0879f0446 0x5ec4ce46338f36)) (q (w 0x15aa31bca1913c2 0xc44078456b8602 0xb14572467190da 0x21f43df4673890a) (w 0x123c3a546798f82 0x1d543a487530ea2 0x14e41d68678891f 0x19e60f085068a73))) (q (q (w 0xe841ce879d05f5 0x1a2e11685c28cff 0x1a6e0e28233139d 0x1a763ba8a450f35) (w 0x582350c0d306e1 0x1a9e0408849015a 0xe3417e8339170d 0x99c21181c90062)) (q (w 0x20dc2bc81b50eae 0x1d0c16082c5053e 0x19d2018c10d05a6 0x2a20dac88714f6) (w 0x1d0c45c867314f6 0x1d3c19e888705a6 0xce4410849c853f 0x19341b3838908c2)))) (q (q (q (w 0xa7c102853b0d02 0xc40da87530952 0x58424c8749075a 0x1d2c528856f11ca) (w 0x434099812f0256 0x221c31d86d50eaa 0x160c3a8874f067a 0x123a018c2d30e86)) (q (w 0x150c3ab8b8f0846 0x3242bc8a510e92 0x8642b781630bee 0x18ec36a82a7040a) (w 0xb4c3a185830e9e 0x2fbc0b141b58062 0x86414e856f053f 0x1d5a14ec2d30e86))) (q (q (w 0xe0c2bc863d0a36 0x1d2c17e84a9075a 0x2e3c634838b0ea6 0x58c0648a5100ae) (w 0x1d443aa82d30e86 0x206a1b3c7490b06 0x27dc52880b908ea 0xaac1b388bd0ade)) (q (w 0xb1c162829d0b0a 0x221c01881b50582 0x1d3c3a3863b067a 0xc62bf82d30e86) (w 0x1d243ab834b0889 0x1d442c28579172e 0x1d540b0875908d6 0x15bc09086f30afe))))) (q (q (q (q (w 0x4ac3a5812f14a2 0x1d0c3a0810d0266 0x2e63a0858305a6 0x3842b789cb02bd) (w 0x5bc39b41b58e82 0x15bc6178219037e 0x5745ff816300fa 0x1d041698743036a)) (q (w 0x1d043a380310172 0xb54028803185aa 0x2e6063882280fb 0x198c3d781e311a9) (w 0x2dea0dac08101d2 0x22b4563812d0b0a 0x2a042c180810cc6 0xfb20dfc0810172))) (q (q (w 0x221c24d8bf30a96 0x192454783c50ff6 0x9e454f838905fa 0x1e143bb83ad0672) (w 0x16142bc855d0b7e 0x25ec05a80a70ef2 0x1e0c2c18a81158e 0x6fc3be86d90afe)) (q (w 0x20454e816105a6 0x22b45e188ad021a 0x2eac2e885be837f 0x3a4040866301ca) (w 0x6fe018807d037e 0x1dd40958ac5158d 0x6fc018807d05a6 0x24f401841e382c6)))) (q (q (q (w 0xc446181e3037e 0x78e16981bf0eea 0x22f41698ac10ee9 0x78c07280e10e3e) (w 0x2ac40df803100fa 0x38438f812f03be 0x6fc3ba81e301ca 0xc6169803100fa)) (q (w 0x67c58c407d8182 0x78e03786c8837f 0x1ec14ec0e502c5 0x316c60842c78266) (w 0xd2e2508c1b07ca 0x30021b3c54102c5 0x11d4250438b898a 0x1bc0f543c582e6))) (q (q (w 0x4bc61841eb80ca 0xfb61cf867e87cb 0x85a222c2f51245 0x12244c6422f845e) (w 0x12660b684fe891f 0xdb224dc2f70c19 0x3c09a436d86ea 0x13fe169871a826b)) (q (w 0xc21b5c00f06d5 0x60c2ef451b93f2 0x3be16980ee8a83 0xfca062c3350189) (w 0x2c5c01843f38876 0x15be0408b7a8a87 0x2f7a165c0df0595 0x1c41c645d182da))))))) (q (q (q (q (q (q (w 0x4dc53a4071873a 0x8d62c48234871b 0x23e227ec4fd0a91 0x6c40fc45498246) (w 0x20ac06041b180f6 0x17de09b8c4c8bbf 0x2e4a306c8950d49 0x1ea2299c3890a66)) (q (w 0x21e043837f1826 0x236233ac3ad1235 0x14e630b89170a72 0x19fe36c82790f09) (w 0x1d6a354c2730779 0x4a41c0447d88fa 0xaec3c341299726 0xd3a35ac8db0dee))) (q (q (w 0x5b45fd46bf8602 0x14141c5850a8dbf 0x1da406986e48717 0xe02378c6bf070a) (w 0x10c2a0471b80c6 0x2e9a2a0c297052a 0xfac085472189aa 0x1aac1d086368217)) (q (w 0x135626a88fa8c6f 0x2622395c4190895 0x1d0e24485b9136a 0x2da44c5839d0e21) (w 0x19e4060471193c2 0x1d365a6866c8e8f 0x27ea3a7c34106f9 0x4123b0c3010952)))) (q (q (q (w 0x21d211dc1090476 0x1b823cac4890e06 0x1d8430f47af84de 0xbc42b488d28f63) (w 0x100438242f185de 0xc0c1da47b58e16 0x19cc58480a88607 0x15e416285f505e2)) (q (w 0x1c42b340a9833e 0x7c416282a900aa 0xde403e40558152 0xbc62bc873a80fb) (w 0x156162819f00aa 0x1541dac5791619 0xb140cf82f080ab 0x1e642b087a285e3))) (q (q (w 0x17522b3c0310d3a 0x1d2c3ab85d589c2 0x2bcc3a887530e92 0x7ec2b38585048a) (w 0xa3c2bc858504c2 0x43415280a308c2 0x120405983cb0552 0xed402a82f103e2)) (q (w 0x15616280a908ea 0x1efc3d487610f79 0x29ac30b40a38f86 0x152054c3ad0ac2) (w 0x1b3202ac57f0b06 0x1f540b386eb0c8a 0x25c113821283e3 0x56204bc5db0282))))) (q (q (q (q (w 0x1b420a0c165186a 0x286c1c2421384f2 0xf12113c89f0bfe 0x122c43f426193ce) (w 0x1e04254877e858b 0xed650c898c85e3 0x264a1e2c833101d 0xfe412843cb8232)) (q (w 0x12ac32b8bc90896 0x18141f8865f09a6 0x1ec30f43f98792 0x1d4441a86c68917) (w 0x30c11f814c8957 0x110202cc00f00b2 0xf6c08240c384f2 0x1f3c5ca87aa829b))) (q (q (w 0xf6e25f84b90f72 0x8a404dc09b000d 0x1b3433a86ce89a7 0x14e40f345678d82) (w 0x1b1c11186c88a73 0x17d650983848bb7 0x24622ffcbd50181 0xf840a64673804a)) (q (w 0x19d65e8807c829b 0x12942e5837713cd 0x107c4b7832286ef 0x196a191c4e11746) (w 0x181c1c1465b8232 0x1bae47480c08d3b 0x1bca088c6670221 0x163c610473b80de)))) (q (q (q (w 0x394312458f84ee 0x894426479981c2 0x15342c98ba310ee 0x13cc28a861b0b1e) (w 0x10141c7866f0d2e 0x1bbc38083b707ba 0x8962a684470df2 0xaf41d485810df9)) (q (w 0x21dc2e48657034a 0x1c04202838f0456 0x153422386f90dde 0x153420085950b22) (w 0x8ac1db86888457 0x8ae385854d0f6a 0x1ac21c7c4e70d0d 0x111e3818b330cb6))) (q (q (w 0x1b44223817d0d61 0xe3c11283cf084a 0x10641db84050d12 0x1c2c2a6859d0456) (w 0x1c0c2e586b0844b 0x1bea115c22508c2 0x188c1ce83630036 0x28042e486b10c4e)) (q (w 0x184437c86ef0e02 0x109c21283df0c62 0x15341db86891746 0x12741c984a102ca) (w 0x89423086d10846 0x8ac10983990832 0x305c283401b8e16 0x47c08e864e8427)))))) (q (q (q (q (q (w 0x1b543488756844b 0x24b43ab422b8de6 0x3ee23580fa871f 0xb54212c0511005) (w 0x5b459444278b06 0x1424418416d90aa 0x265c0248a50888f 0xcf45468c3b02ba)) (q (w 0x163e418812102de 0x57c459807b0e31 0x165603d8a0c8b23 0x47c38c86df0d75) (w 0x1c62313c11d05a6 0x32c0ac429d853a 0x189c169829d01c2 0xa760b78b788197))) (q (q (w 0x20bc1698b210195 0x32c03a8a828197 0x2a32065c82f0c4e 0x1424065462780ea) (w 0x216438d8a8c8caf 0xd041d683830c7a 0x15fc18086530c42 0x3944a58add166a)) (q (w 0xde432b80c901c2 0x10fc06586270062 0x1a1e5eb82aa8caf 0x122a0b6c16d0195) (w 0x195c0b78a8d16f2 0x109c065816d0c4e 0xc415d80fa8197 0x5b60ba8b9081f7)))) (q (q (q (w 0x18aa245c1731709 0x58c03183810222 0xc41a083010952 0x189e1808a8a8223) (w 0x194c31083ad01f5 0x252c56e8b350afe 0x3840188379087e 0x4bc61540fb81ca)) (q (w 0x1e62315c07503be 0x3ee065862b01f6 0xd04340864d06dd 0x18843298223075a) (w 0x81410c861f1096 0x99c0fb81628c57 0x18ac15587370466 0x10fc2bf8931166a))) (q (q (w 0x18ae2c2803106f2 0x188452585790c9d 0x434095884b0afe 0x161406584270c56) (w 0xaec23580fb0b3a 0x444383462b964e 0x15fc4988709166a 0x1bf44618379087e)) (q (w 0x44601887050b0a 0x14ec02085550135 0xe045c983830a6a 0x2164334889d09e6) (w 0x12a41c4864b0c92 0x1c2438383ad0682 0x5c03d857f0172 0xc04088810d07ca))))) (q (q (q (q (w 0x1c1437786f90dfa 0x161407d88c30c56 0x109c16a803105a6 0xb54028409b8196) (w 0x1aea04dc09b0173 0x44616980fb82ea 0x4421f2c5790f09 0x15fc3c141118136)) (q (w 0x1e143bb867f0a7a 0x32c35a843f181e 0x26c169882f0b0a 0x2a242c8453d8b3a) (w 0x20bc2bc853c8aab 0x15fc417453d8136 0x157452583e48b23 0xf9616987830b0a))) (q (q (w 0xf940868b2102b1 0x44429e80dd0b22 0x26c41786f70d6a 0x26e2ce82d30196) (w 0x292c065c5790ead 0x16145c28749021a 0x15fc3aa88e10de6 0x27d404d81f50b3a)) (q (w 0x2d2411541118136 0x4440fa82d50af2 0x2bc40fa41118136 0x44604d811102b3) (w 0x8ae0fa85850e91 0x26c0fa84610b1d 0x15e41c743e58222 0x22ac3a98127055a)))) (q (q (q (w 0xe0c31386390682 0xc040fa80c914a2 0x8ac1d680310ea2 0x26c418811102b2) (w 0x44422383e5084e 0x1a1429f409b8136 0xfec2e4852f0223 0x19a428782b509f2)) (q (w 0x18241e485d30816 0x442093c2d30566 0x1572088c2d30b92 0x284c296834f0b02) (w 0xdfc00c837082b3 0x2841a383b30b8a 0x56429d89290886 0xc8419384e30fbe))) (q (q (w 0x1f4c3cb87390c46 0x19a41ef8a130c62 0xf640f389170816 0x3bc16982b30c12) (w 0x18a43c281cf0a1e 0x12a427440a18c6a 0x149c05082eb14da 0x1724077840b0cd2)) (q (w 0x17943c2850f0222 0x1e92050c7d30e72 0x2841fe83951056 0x3040e6820d08fe) (w 0x1ce409385c90222 0xf242e987d30f2e 0xb4c159860907b2 0x1e143f2850f01de)))))))) (q (q (q (q (q (q (w 0x32408681408143 0x1d5c057824f080e 0x1864050826b040e 0xacc16983c90c0a) (w 0x7341a640a18f0a 0x4463ab86cd01df 0x16da093c17b0e21 0x2cf43a1814f00ba)) (q (w 0x17624484a313c2 0x5060f082131749 0x146a0a7c12b0c41 0x58a0acc2790846) (w 0x17dc3b68be10966 0x1e0c155875505aa 0x1fac04d87c105a6 0x81e2598200839f))) (q (q (w 0xb543aa876d035e 0x7bc0e78bb1139e 0x1e0c3e882a70556 0x1d431041af85a6) (w 0x56437441cf80f6 0x15e406480dd0fd2 0x160c3ee81cf02c6 0x1db42c282190f66)) (q (w 0xb4c3c182d50eaa 0x73c5624159835e 0x4ac3aa876d0c42 0xb4c3c182d5025e) (w 0xb6404f415982b2 0x6be26e84ca813f 0xab44d2862f11bd 0x2e440b080ad09d6)))) (q (q (q (w 0x84e365875500de 0x237a10cc1ff0ea9 0x54c10c422b88ba 0x1d5411581e114f2) (w 0x1b2a109c213055a 0xb6414c42198c8a 0x8ae15787cf0e6a 0x13841158ba50f05)) (q (w 0x22ca115c2ad0eaa 0x2bfc0d782b5823e 0x1d520d7c75502d6 0x9441142eb92b6) (w 0x2f0c3aa40258056 0x97c03386ca8643 0x1d540ef8abf0556 0x9bc31640678642))) (q (q (w 0x384374876d0643 0xab40a2815909ba 0x19c31080ad16c6 0x942033c2eb0eaa) (w 0x18141e442eb84e6 0xd1e21186a0864f 0xd363e8845d00b9 0xdfe0ea8055037d)) (q (w 0xd3446f80671069 0xab43aa82130d96 0xe4402b8512869b 0x16fc02b87f2871f) (w 0x196422f431b8636 0x9c40a2875502b2 0xece138862c8723 0x243207ec45901f9))))) (q (q (q (q (w 0x86437443e58992 0x9c42ba87e88433 0x230c0a7816287f7 0x13b20a7c75500ce) (w 0x1ba2205c7551786 0x2a0c0b98709112e 0x124c064840b02be 0x5640fb814f0f06)) (q (w 0x1d540dd81a7028a 0x27340d788de829f 0x94431680d30dd2 0x7fc0e783c90c0a) (w 0x5140ac81a7029e 0x81c1fd83e50eaa 0x12b20a7c46d0eaa 0x6be3e888751432))) (q (q (w 0x18b41e782711455 0x6bc17d822d0b4e 0x1cd425089ab08c2 0x18440a287d10f9e) (w 0x73e0ac83b70d2e 0x299c5c489bf0d95 0x73c1c9814f0fa2 0x5641db866f0fc6)) (q (w 0x2e243ff844a839f 0x56421984350fd2 0x128423d8419029e 0x1f440e787eb10ea) (w 0x1faa0e7c491048a 0x21d450c87090e42 0x1f8c0ac87d108c2 0x8b624884a2840f)))) (q (q (q (w 0x1e0a0e7c1cf040e 0x277c0578709178a 0x9bc316834d0fd6 0x5143aa81190dd2) (w 0x5641db8611039e 0x8ac31641198d96 0x184434482710722 0x1f740a28159076e)) (q (w 0x1fa40e7c14f0232 0xbbc23c849104f6 0x5f436542078fa2 0x12841f5810682fb) (w 0x78451e82fb02fa 0x53c49887d100ce 0x10ec10387550232 0x7ea033c1cf0fd2))) (q (q (w 0xda42cd81cd038e 0xbec3e0870907d2 0x12844d589931432 0x5f40a787550fa2) (w 0x1ba421d80670f06 0x81c122826904de 0x18b2033c1cf0fd2 0x5140ac80670426)) (q (w 0x30c37440678232 0x1f444c789e70fd2 0x10640a787dd02b2 0x45404b82968187) (w 0x5143e7878311be 0x56403383c90ba6 0xd3431640978e12 0x9e421180288233)))))) (q (q (q (q (q (w 0x5140ac811882fb 0x1f4413c82188233 0x71c2bc87e8838f 0x466033876d0232) (w 0x23ec04b86790fc5 0xdd434b81af0f82 0xedc177848708e6 0x56411684610186)) (q (w 0x1fac0a789310eaa 0xe7c36540978232 0x1db204bc0970186 0x1c22061c0670af2) (w 0x1294230817b174e 0x2e241fe8393093a 0x1d540a087e30186 0x25c08c87eb1262))) (q (q (w 0x5640a783b70d2e 0x3bc04f40978d96 0x1b2c04b8783015e 0x1fac0a287550f9e) (w 0x174c1db86110232 0x19e0ac80670792 0x2d2a04bc54d0c11 0x240204fc3ef05aa)) (q (w 0x1abc41a816d025e 0x5b435740c38daa 0x19a04fc09f0182 0xac421e80ef8afa) (w 0x27c086811f0da2 0x161406186d90dae 0x1abc41a86d4813f 0x128204fc09f1202)))) (q (q (q (w 0xc9c12840c38912 0x5162bd80668233 0x53e08f811d0315 0x47c24c83e700b1) (w 0x5662b9806680b3 0x83414d8a410c2d 0x71e06d80c4835f 0xeb437084230f85)) (q (w 0x116a0e7c3710706 0x29f4036420788ea 0x22ca109c419085e 0xc9407e42198262) (w 0x2bd42f883050bfa 0x25fc1a0845503a2 0x30d44a040fd87ba 0x8ae1c6830883a3))) (q (q (w 0x1b3a116ca4700cd 0x196a14bc6c9012e 0xb7c22542ef8876 0x4181430589ce) (w 0xeb42a682bc8003 0x119c28a84028607 0x8341358540864b 0xda606d8194869b)) (q (w 0x19a1bac3bf00cd 0x14ac2b443918afe 0xf964198066877f 0x8821f4c54700cd) (w 0xeec03342218a56 0xf3629583cc8777 0x161a1e1c3c300cd 0x87403343fb8a56))))) (w 0xff62958930843b 0x201c44500cd 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(3,1338782651207984607975840436797446),(6,8412526041763293757582),(8,1026919682631073931),(9,810742502202245148),(10,80274013634694),(13,9150287690829002162204),(18,1058448728514551943),(20,76472675203001665087537184),(24,639039),(25,85772108693537),(28,114910240563337),(29,900821640501395593),(40,12215246902),(42,139100771770541),(44,66498926686394856798036107),(46,76473192193775871242510481),(48,837755302798901281),(51,1982578),(52,13892706443),(54,14362787926),(56,13893189777),(57,1058466322848276625),(60,70730646913613845308473515),(62,1695918),(63,1040445325121503367),(67,827014676889565655717609332750),(70,8486466158589753508040),(71,1135036308512653446),(73,4624936607492623158634518515122312),(75,4612231017211399487548),(76,1035948325181448397),(77,8389353535),(79,14429650968),(80,9150639005135713271863),(81,7261716727097430492021553269260367),(82,11843327642267988451354),(84,465521976333532556917394300990),(85,32040297801453765893636102),(87,1441220604195176480),(89,103366643761299),(92,12215246911),(93,981870490875019297),(94,66496823744058005826723980),(95,32342566113845914806902846),(96,1425470),(97,139102717739165),(98,517519691585273118271856623762),(99,6899906538517656944782),(101,12282347640),(103,14698152075),(119,1761394),(120,1139547610224918688),(121,12416393279),(125,12483567674),(126,9774940824157369249809953751065190918939457241098),(133,66801121486515990867157128),(135,534854176828936409132123234440),(136,16643981355),(139,122407096840672632358789126),(140,279253966913847318),(141,163425615864559321056148537350),(146,990912325082046547),(147,125358755258513),(148,264948790447315183715521740814),(154,8634062628076712550547),(159,396364600662540310),(160,1135036313881764015),(161,65288635807717673672032392),(162,1892466),(163,10537296014),(166,7859263322892843270280),(167,94018781536390),(168,9150404799259163983904),(170,1135020366264647741),(172,2039922),(182,11745312913),(184,827014676003959742973000204302),(187,125354862911633),(190,76472675203001115331526681),(191,80273610948643),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,220458792681506),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,194620672491619),(213,161631833481222),(214,161635054706694),(215,544759810254353795049513738282),(216,96218677321863),(218,1058459724167897239),(222,819750800968704134),(223,9335142475223409205418),(224,1035927981128999046),(225,284757342233196325944452268058),(227,517519691585273118271856590983),(231,846825948315481241548315213846),(232,1117021912754937976),(233,163834346430474),(236,1139539913509036205),(238,15772459210),(241,128654605672554),(243,3407934),(244,73148646149317538956542123),(245,1053936882281488527),(246,1053944578930204810),(248,1139547053219913757),(250,1491118),(254,1040427732599685255),(259,139102919475354),(261,986407079677386912),(264,11289668611578937106450),(265,103372345032980684209872918),(267,1523886),(268,120408268603531),(269,968376735967191175),(270,102816350888050),(271,2842686),(272,819754100241612915),(273,111829881547431942942285874),(274,1116979029653635192),(275,8376924879037196996799359030321174),(277,4908922546218674558772720516087951),(278,842266599142613106),(279,1139514621990125736),(280,842269349062525062),(281,102816753819802),(282,76171255895747754084253752),(283,139102986346675),(285,7969808679346279465096),(288,75264561540098963818348705),(300,842274847426166938),(302,118208238690451),(304,1139536064748814489),(305,8670951612624504545455),(314,123624471422195407838773273),(317,1121521665501135008),(321,9187577554574280925337),(323,1121522215793639576),(325,136351858475160),(326,6899884020518647644294),(329,284757342233196325944519417870),(330,1414163272303001642),(331,76170960360533008589504572),(332,7626493056676983223133020365422626),(333,517946396431958042),(334,12282208403),(335,842273747041992846),(346,96218006134923),(350,522480785270915134),(351,8412566580757211185309),(353,7018293144695921571928420030791706),(354,1139544310683238557),(355,986391135013691527),(356,1139514620849135674),(357,65289927305010855409819782),(359,96720965439677298788204576),(363,87970997772435),(373,93696215411453014768295958),(374,145657470238016244339653328211612732047366),(375,9187505489829659091089),(376,8634112156672665083962),(385,37783396492990838746046526),(386,544983938322907169),(387,12027664488512367419398),(388,599233709255209296722970951818),(389,10738671751),(390,3800425643785434152982),(391,139103523504273),(392,1121521666105155791),(397,4746653365566915461945483857084550),(400,279256165937053721),(401,34714856927622683814002476285144458014709600763938),(402,563013731203260478),(403,2547774),(404,414381199000584218),(405,9298276038911934242894),(413,2028466290842674116885172300431366),(414,1745070),(419,12618117929805699014681),(421,76473598085217881895428256),(422,777461105199692869803893530679),(423,1540279456911474758),(428,1558296054712582170),(430,963870386621177995),(434,3948013103325701980174),(435,846779544618819726),(436,779206858309255306),(437,8966171582545995710611),(438,1090001416650145997),(439,1558296054712647754),(440,1540279456911376406),(442,120410953375858),(443,8412652134305247666317),(445,1504246261309063238),(446,1504246261309063182),(447,1139543759182487725),(448,1504245711217672206),(449,1540278906820018198),(450,1540279456911474710),(452,1558295504352788506),(453,1058470170803470504),(454,8929210537654111821963),(455,8634058125027579355278),(456,1499250),(458,15052993570294656000066),(459,371416772350995155627658633295),(460,4612231017210124419128),(461,279253966913945622),(467,7707625170971151912696707281076257),(471,4464503913093844582425),(473,544969643799273504),(474,125358285848733),(475,3383358),(477,120410819158130),(478,544999332492329016),(479,1117027411990839411),(480,4612231017761222754366),(481,120410684416114),(482,73450914353572713774268550),(484,3539006),(485,1026942225773437073),(486,981902380672106611),(493,1666464917665529957),(494,3440702),(495,3506238),(497,8154420235271450837128),(498,842271545871089778),(500,15235440754),(502,116562259484750),(504,3473470),(505,9335142501614775640217),(506,1504253408134668358),(507,3383355),(508,1349350270884799217797039792347709666408841250),(509,1117019165787865203),(510,15436898419),(511,4243233078742872473638),(512,544999333499174974),(513,139103926132850),(514,4612231017210392854588),(515,32989308665882),(516,27808651491857247890653213),(518,563008783870550058),(521,4161069071),(522,9298212941231439978587),(530,12214329398),(534,32989308600346),(542,517946946456313882),(544,544992185666748472),(548,846820508149126327687409426454),(550,188030850195478),(551,1032479775976032704315389599826),(552,846824135369716858559388114966),(554,481939041164967978),(574,1116994974383554617),(575,11585073225236054728730),(581,12282183833),(583,16980246685),(587,11437499272096421175318),(589,139104597401805),(595,100616052613262),(597,15436267622),(599,9298253517067185127626),(600,15705358563),(602,136355885326525),(605,121510733422799),(617,2373205349243847972272472986828806),(618,563008783467921468),(621,11437499272096353886230),(626,299613227610234533880162320418),(632,129205167079563),(633,3449203),(638,73450582456313818746601626),(639,1441184320109936669),(641,309521583517151596751792594978),(644,12550643862),(649,8634058125027579117706),(652,94016633266226),(653,36573806468986316895223830),(654,9298154429076471185580),(655,3984978655114472964138),(657,114861825377949682839814200),(660,199027308986435),(665,60154584807748857885839356254906302490),(668,4908922549543367731301987044016178),(673,2332742054721546701964535277076506),(674,76473524199153047258488986),(676,120407060586646),(679,599233709292125307270466224332),(681,450391852064268298),(682,6863013050369768112186),(683,8523238031402606968974),(685,14765596829),(686,1753174),(687,921139219441970303187357696050),(688,4243165518152533000218),(689,12765664862997775466522),(690,995415378242396298),(691,916151800548384049514618216498),(693,103367400792108542871592982),(694,130306826453197),(695,579425459663930110099156189318),(696,74962403921718345767469234),(714,100617059303559),(725,136905037275306),(730,125359091253393),(732,139102717714577),(733,16980312221),(734,14351864145614343323654),(735,8486466158039661658246),(736,13208332681419566997542),(737,213311967100962),(739,117570471080877648846643206),(740,224856839192610),(741,125359090770065),(742,116009685147786),(743,3481969),(744,125358822367377),(745,3547451),(746,299616250072443100233466568783),(747,564567458592767445992035500180),(748,1053955570891857998),(749,916146359717779714712833548338),(750,3318049),(751,13892927550),(752,3039294),(753,3187015),(754,222108060123170),(755,120960977100942),(756,3186983),(758,1058470171944280203),(759,3186987),(761,927805851984052285),(762,1932092624492707862),(764,3219763),(765,8486466127797655748697),(767,113810594652222),(768,4243030392569445408790),(769,3449143),(770,3547447),(771,2809918),(772,563013732276879420),(773,3416379),(774,1445722004530806822),(775,80273610948675),(779,522480784197009458),(780,3547457),(781,14942313105852063088706),(782,4280162589091381624882),(783,1035908187906162790),(785,15052993570294320398402),(786,702641815480746012),(790,34088887451680),(791,129205234262155),(792,3514703),(793,7505090787060779112545627602010162),(795,1121521662279524497),(797,139103523430553),(799,1089987120515678387),(802,139103522988177),(803,3416411),(806,3514715),(807,1116972981198831736),(808,1058466323049701515),(809,1053922586415644778),(814,14295892128),(815,3481959),(817,824254949210833034),(818,100066296062006),(819,3416427),(820,3481963),(821,6936818045462168944774),(822,113648177664763678119362614),(824,1139547610224910496),(825,114363102060679),(826,15772278923),(827,1135036313882042570),(828,1062978719843836079),(829,1117021357562339383),(830,65977879126102),(831,1116994972370288697),(835,56523849896095908864639110),(837,7870515857365382719099762630737952),(838,8634058125577939419334),(839,2040035),(841,122408203798455938494070850),(842,76171255918323485374070991),(844,34760417753075723381891134),(845,68915671633577930871070874),(846,391858252256100374),(847,819741454247182390),(849,129204361674891),(850,1396182408629731366),(851,113811198836883),(852,4464634531777159290905),(853,1121521665500774557),(854,1026919683100868776),(858,138550948626493),(863,12618036865563303231567),(873,684627416971264024),(885,113812003971134),(888,846820506821127387566534443087),(903,120409141239978),(906,819735405792378934),(908,837749804301860922),(911,927821796849270862),(913,963869287847886934),(915,981864992377716826),(917,977347646572707896),(919,14429659278),(921,7896026202252887867535),(923,9298001285247925452954),(925,85771638923292),(927,1135006073687965820),(931,1062978719843835966),(934,931005871429888218025383362614),(935,12322906976431257542670),(944,108203325485547936780312655),(955,9150548933144977547322),(970,139103053611036),(983,981868287690743863),(984,59487618127104029553023029330584461391),(1015,196819561537571),(1016,125359158403281),(1018,3383655),(1019,846779546565034131),(1020,1657393389329047629),(1021,3449209),(1023,136351656902713),(1026,13892706439),(1031,1058448728716075162),(1041,1058448728514674830),(1044,1116978477548412987),(1045,13892968618),(1046,113810192146567),(1048,12483674175),(1050,11745280145),(1051,98967724851368),(1052,8929215044004330766538),(1054,7490080713748104462364),(1056,13960290457),(1058,118208238665881),(1060,113811198836890),(1061,963850593868234838),(1063,118207768854664),(1065,1134987380043858044),(1068,3481935),(1069,1121530463204606105),(1074,1134987379708313724),(1075,837755852756664378),(1076,30226244885683271100694562),(1079,162184676409378),(1081,1139536063943147673),(1082,139103523545288),(1086,13651113095330943262770),(1094,7822338331537795268742),(1095,37783396502004084039499810),(1100,16980418780),(1102,3449175),(1103,3383639),(1105,12215132214),(1109,3416445),(1110,113811198787734),(1112,14315123807345938333762),(1113,96218006110347),(1114,87971266240659),(1115,11745443855),(1117,120409073827982),(1119,102814740168794),(1120,129205167055014),(1121,102816082477195),(1122,1139544861848600785),(1125,120410952958099),(1126,2842967),(1127,34760011924706101771681818),(1128,1896072624640409638),(1129,1139544861848600780),(1130,1040432130981970062),(1131,8486484121853924925523),(1134,1035930179346415677),(1137,1612355193964904486),(1138,95667310641286),(1152,118207634554904),(1154,1544801199621603384),(1162,2028448957264014187361744988487686),(1163,3416435),(1165,13651153631026661179442),(1166,7707625170971151912696707281289250),(1167,80273879416966),(1168,136349642858551),(1170,120960977617083),(1172,1630371791766306890),(1174,14020088512500852293692),(1175,113257751429198),(1177,113810192121991),(1178,129207784136843),(1181,129207784038539),(1183,1693419987257720888),(1184,129205167054990),(1185,8929070911221921120426),(1187,13651108582383788974135),(1191,1053962723153674387),(1192,3948017612972844769342),(1194,990912328639144083),(1195,139104060383445),(1196,842269349196808334),(1197,11745288327),(1198,11745443986),(1205,118210050654355),(1208,1695887),(1209,1693488158186602552),(1210,9298086821201158496334),(1215,3449191),(1216,810742502202212376),(1221,125358889951436),(1223,136904500256972),(1224,1053941280395296874),(1225,125359158419656),(1226,13872496542762007986201),(1227,66498742218954119836795020),(1229,113813011087535),(1238,1117010369090683032),(1242,14765596832),(1244,9335169527061367455961),(1250,846779546028318867),(1253,1425569),(1254,12550611091),(1258,8634062630277010899082),(1261,14429921343),(1263,11806479191216153165853),(1265,120409141239986),(1267,125358889861273),(1269,16617195862012337906097615151594356742),(1271,96217536315537),(1272,14362001441),(1273,111829881506892948957519927),(1275,1053937981860438159),(1277,1612355193965133894),(1278,1396146674501828630),(1279,1896081970489475142),(1287,103375480398456633684475911),(1288,10335993889),(1289,3514711),(1290,8929215044004330725581),(1292,125359158263965),(1294,14765719705),(1295,96218677100583),(1297,8707921672962785788108),(1298,10335928353),(1302,202324166148200),(1305,37782953631507185939152930),(1306,7600743172038122463310),(1308,1094495119531794579),(1309,981886983818403975),(1319,102816485294234),(1320,100616992120970),(1323,9298217483321558556876),(1324,13355924648406880313355),(1325,96218677207186),(1329,9150404814659709632569),(1330,14765260881),(1332,13893034119),(1337,8929066404872709161106),(1339,1090000317138518221),(1340,1058449279075868826),(1341,936862535436583047),(1342,12618090910408166268950),(1348,100616052621459),(1350,12550643854),(1351,114363102445743),(1352,819751349784854582),(1356,8634058125027579388042),(1358,10268885134),(1360,842273196279382070),(1361,8670987648019868237962),(1362,11806461176817912307744),(1363,1103514961828012178),(1364,103366643679386),(1365,986406528444915883),(1366,1135011021960085660),(1369,98416425255046),(1370,8412701699742960402574),(1371,4237653393172309381272387603001052294428246045),(1374,96217670467723),(1375,8929066404873044705419),(1377,129204361478283),(1379,788210208669253766),(1381,842274297670394003),(1383,120407261847691),(1385,111829918476942290041921591),(1388,11437499272096421175334),(1390,100615448510550),(1391,8929210537655118545042),(1393,963870386017198219),(1399,127007485976711),(1403,76171477310752275358351477),(1404,6641602578040591900730),(1406,96218006077575),(1407,96218006102151),(1408,120407261913235),(1415,102814606057614),(1416,99517547561103),(1417,71032804599555056316268682),(1418,10268844167),(1422,1139544861848338604),(1423,118209245298823),(1425,11745247375),(1426,11745411207),(1427,12282355847),(1432,1058470170803527855),(1433,9298140916629864972444),(1434,71032730812578761746538634),(1436,119858981978175),(1437,138550679928895),(1438,125358554357905),(1439,12765628834750780792858),(1440,127005338443918),(1442,7969714099905612644415),(1444,95667712892982),(1446,9150548930945954291766),(1447,941364485729673359),(1448,74959009283906837427200087),(1449,891813343278465159),(1452,11745411211),(1453,534845713757813220527819587718),(1454,12550791307),(1455,102815545647238),(1457,6936818041062713122950),(1459,1026941122302419098),(1460,1026938926500774048),(1461,1026942225773961431),(1463,84122774093878),(1465,91819959500935),(1466,13208386729564038815782),(1467,8670996655768945770638),(1471,10738180177),(1472,1135043460975263849),(1474,100616052621465),(1478,1116991675178483832),(1480,96218006110353),(1481,13355924648408021327914),(1483,95668316872758),(1484,1026942225639727261),(1486,124806650757288),(1487,1026919682631073959),(1488,9150404784419448447030),(1489,1693419988130259000),(1497,3357663246472329019406),(1499,98967590600848),(1500,1035926881885814886),(1502,118761148645521),(1503,12322888959833724805134),(1505,11745321099),(1507,161635054706711),(1509,87971467567251),(1510,1914089222441812010),(1511,113811198918795),(1516,136351656837177),(1520,100616790794378),(1521,846824135369770964982606528599),(1524,113811198754843),(1525,117659489394774),(1526,206716307021912),(1527,842273747041992855),(1529,113648177664765879021682744),(1530,1135035762783133774),(1531,114857251076358489888112700),(1534,1049465170840576134),(1537,69518621698681124309262435),(1541,9150548945242827260056),(1542,74961296950422041659637904),(1548,8634040080387332194393),(1549,139102919458976),(1550,842273747645841542),(1558,9298217483319410811034),(1561,71031291808897980798419078),(1562,136351187067000),(1564,1116995522328051832),(1567,203417369329699),(1569,10537320590),(1573,932341339932147846),(1577,15772016779),(1579,14228791503),(1588,8929210537655454359691),(1599,14497218593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e2205c52b0a9d 0x28e403344278a56 0x110e2a28066886b 0x26e2222c52b14ed) (w 0x14ac34a44478a56 0x116625780668897 0x2bda22ec52b157d 0x14ac120445f8a56)) (q (w 0x11b62958be28483 0x8d223cc52b1285 0x14ac1c642358a56 0x11462958450871b) (w 0x31a21b6c52b06d9 0x14ac195447b8a56 0x7a629581e88657 0x19a184c52b0611))) (q (q (w 0x14ac55344918ae2 0xdae1b580668927 0x18ca24cc52b1429 0x14ac53944ad8a56) (w 0xd2e295834a895f 0x19a1f9c52b07e5 0x14ac0df44b389fa 0x132e2958ade837f)) (q (w 0x14e2162c2c500cd 0x14ac1ed44dd8a56 0x19e1e2806687b7 0xdfa1e2c52b0c7d) (w 0x14ac115437f8a56 0xf2e1e585ca8457 0x138e59c809b1675 0x2600483131531)))) (q (q (q (w 0x2e4a189c4a91725 0x139e3e1892f0cfa 0x1392274c3410a65 0x1bec5ba846908ca) (w 0x614274879f0f12 0x13942c944698d82 0xeac298879f067e 0xca4274835905ce)) (q (w 0x1a2427384690d82 0x197c1ef864d076e 0x1b240c283f10cd2 0x4341f782cf039a) (w 0x18440d385810aee 0x93410480ef076e 0x86c39781750ffe 0x1ec073816102ca))) (q (q (w 0x180c59281a70aee 0x161402882d507ba 0x2c7c099800901de 0x2572004c07b1282) (w 0x59c316421b8256 0x3bc60184548653 0x86c19fc1cd0b02 0x194c45f871f0682)) (q (w 0x63c0998c4b166a 0x4bc2c28aa105aa 0x12ba10dc0090256 0x91410d8341067e) (w 0xb540048c4b0e3e 0x1c9c55584ae867f 0x91410d8009067e 0x12bc033433f81de))))) (q (q (q (q (w 0x2419f865303c2 0x74219fc2450436 0xb5431682710aee 0x2cc156896b02ca) (w 0x15dc3f241d1867e 0xab40e8862d04e2 0x25ac0b282d50166 0x78c0b141d1867e)) (q (w 0x78419f821b01c6 0x9c461a41d183a2 0xd6616a85770c5a 0x12a45c985f309f1) (w 0x170c2f486c1035a 0x1a245f683bd0aa2 0x6041f88669076e 0x72c4e6828a8757))) (q (q (w 0xc64179832f0d5a 0x741d58419082e 0x81410a824f0d4a 0xa9c4e281cd03ee) (w 0xd6413882ad059e 0x25ac0b2824513aa 0x30d4077800900de 0xedc30881630aee)) (q (w 0x22b42c083dd0c06 0x13bc10d833f01c6 0xd620e5c2d503a2 0x74605b82a7055a) (w 0x58c4b581650396 0x72e10d833f01c6 0x742145c2d50765 0x38c0b1896b02ca)))) (q (q (q (w 0x9c439541d18436 0x15dc5fe8c35082e 0x58c16a80090b02 0x74426f821b115a) (w 0x72e19f80e30396 0x2a420e8c5850e29 0x7442c280e30436 0x265ae80090396)) (q (w 0x72e1f884a91799 0x746018879f0f42 0x1d2a10dc51f0ebd 0xb3e3ac80c10136) (w 0x1dfa10dc21b0ed5 0x2dd218cc78107fe 0x1ffc1cc433f89c2 0x15821acc76f0ee2))) (q (q (w 0x1443a043ab822a 0xffe00480c08767 0x1ffc1944469884a 0x10942178431013e) (w 0x11a43ad86f50562 0x1d9c32286b88653 0x1ae441a80c0885f 0xf7c5098a7d0192)) (q (w 0xca43b1806d0832 0x279c36b4469884a 0x1dbc223817d06da 0xca403684250ece) (w 0x16ba272c46908ea 0x1d9c4c7836d0b32 0x139e194846908ea 0x1b5c37a816709c9)))))) (q (q (q (q (q (w 0x11d4223836d13ce 0x139c3b384690652 0x249413a875a86db 0x12643af82ff0c46) (w 0x18443ae87130eca 0xea41d2813f076e 0x1b5c0b38361070a 0x1d9c4c784730876)) (q (w 0xf7c5098a7d0ec6 0xca40368419084a 0x16d435c413f8dea 0xbfe3b3847304eb) (w 0x5742de81650d15 0x11ac2b0810d0226 0x33406882ff0ec6 0x263c219843b0dae))) (q (q (w 0x1c4c3b2813f0192 0x184437a87670eba 0xdb43b883b70d2e 0x346212832900da) (w 0xaec13b8ab71259 0x1a5c37a875d0e26 0x1b45d083b70d12 0x3443b783990652)) (q (w 0x1064212836d0ee2 0x44e0b987fe81a3 0x3443b381770d71 0x5bc0918b66827f) (w 0x124042805e85ff 0x5240a5815b03e6 0x27ac499875e8093 0x124086869f0ac6)))) (q (q (q (w 0xe1400f80c9019a 0xeb4509864d069e 0x10ac1f3806d07be 0x1c4c3b282f5079e) (w 0x1d8c36b86650832 0x128c3b3813f05fe 0x29f200fc0d102de 0x7c13a40498c0e)) (q (w 0x1aac1ac401f8ece 0x4fc00f87f10912 0x5bc33284190ece 0x59c37a401f81a2) (w 0x2165c8874080bf 0x1b5a068c4410ed1 0x34202fc42f00be 0x7c3b787ff028a))) (q (q (w 0x1d9c2dc86370832 0x17c21781650cca 0xddc049405f8d72 0x1fc407c80ff0202) (w 0x212049c7670b96 0x2dbc03280890096 0x24c59985cb07c6 0x59c36b87670796)) (q (w 0x1bd435c816500be 0x2164f787408097 0x59c36b804b01ea 0x175a025c6f50d72) (w 0x1d02044c2f507d6 0x2dbc512805303fe 0x172c32e80890072 0xd4025876702ca))))) (q (q (q (q (w 0x1bd40b386d70d72 0x2ccc07b80848113 0x1ae41e581650112 0x1bd40b386d70ece) (w 0xb5c081408580be 0x1940358b6f0e2a 0x1ae40b386d702ca 0x226042804b0dea)) (q (w 0x24e3f8810b1679 0x22404983770115 0x1ae42e5804b010a 0x1d9c37a81670dae) (w 0x8e4144404b82ca 0x1d9c0bb804a810b 0x1d9c1da40898d72 0x73445b80c08117))) (q (q (w 0x223c22c821b02e2 0x11041de86310ed2 0xd6c3b1830507be 0x1c4c3ff805905fe) (w 0x17c3b886650eba 0xe4c00f84190112 0x18dc3b7839d073e 0x166025876702ca)) (q (w 0x12c02c855b0115 0x1c4c3b283a680b3 0x1dbc02f87710eba 0xc7421b83b70d2e) (w 0x1d9c02c84611432 0x1ae402581650cca 0x1d9c2e886b880b3 0x19b2025c0590096)))) (q (q (q (w 0x19941db86890ffe 0x5dc5a6801f028a 0x1744093817b0c6e 0x1a02cc6b90ece) (w 0x44414a40078452 0x2260f8870a80bf 0x292045c48505f5 0x1e0408a84ff0562)) (q (w 0x2f3a049c7bf0e0e 0x2f1c12640a583ae 0x59c38140d1849e 0x59c36a40f58dc6) (w 0x594048806f0e76 0x3d41878337167a 0x120407a88750066 0x27dc0af40918912))) (q (q (w 0x4bc22e84f1095e 0x21040e3819281ef 0x12040b2819d0116 0x2e1411080f681f3) (w 0x5944e680f9025e 0x7d207bcbb70122 0xb3407fcb1d0d46 0x3640a1815c8203)) (q (w 0xefc08080f90207 0x3dc13f81c5050a 0x22c21c8037021e 0x2440b28bb7033a) (w 0x2c4456140378902 0x2c7407f80f7837a 0x2160cb819b010a 0x3fc0cb819b01ed))))))) (q (q (q (q (q (q (w 0x2145ad823f163a 0x2d6a042c1970336 0x3de0cd823d0486 0x3dc06e80d90109) (w 0x210419a823b01b6 0x12040d1808b0872 0xa0c0b28091006e 0xcd411d80db01ee)) (q (w 0x10e4420833302ca 0xdc24081a30116 0x76c1b440378122 0x1544e681bf018a) (w 0x65202ac841033e 0x71a042c19f0206 0x75c0ff40c58016 0x314042821700ea))) (q (q (w 0x10e4420833500aa 0xdc0cf81a10116 0xde240809102ca 0xb6c0e68a1f0499) (w 0xf74301847f0536 0x15610681e70c16 0x7f2042c12f08b9 0x160c0fa408b80f6)) (q (w 0x2cc0fb8366818b 0x3d431640f78256 0x1a9207ac1f7161e 0x3d41558205064e) (w 0xb245318b9f171a 0x4ac07b82ad0582 0xb54042828f0312 0x15d40d981bb034e)))) (q (q (q (w 0x230407ac58300a2 0x194c1a0871e81f3 0x43409588bf0ac6 0x1272080c21f01ff) (w 0x14341c98461088e 0xeb428f836512a2 0x42e03786c08207 0x42c0f181030d79)) (q (w 0x1bc03181fb039a 0x160c03682d50102 0x42e30c8aa48207 0xa9c0b282ad0515) (w 0x275411580b7129e 0x20461a81010206 0x160c036808500f6 0xc5454c410385aa))) (q (q (w 0x802087c1331872 0x14407a80f90206 0x3d606285830aea 0xbf40e7810b0c81) (w 0x3e61bc80311532 0x1bb421182271329 0x185445587fb125a 0x118417086110c26)) (q (w 0x59406480f90bce 0x1a9c0b187ff055a 0x2040958b0f06ce 0x21402883790062) (w 0x40e5778c4a81f3 0x160c042857501f2 0x208c26c814081f3 0xab40a8410b8102))))) (q (q (q (q (w 0xc45638b63161e 0x57c0b2816306f2 0x160c0428575021e 0x42c07c8aef0102) (w 0x159a042c58300da 0xf144ea83dd09e6 0xb54080806f0336 0x160c036807500f6)) (q (w 0x153430e40f9840a 0x404429822b0e4e 0x85407c8bb68217 0x40415382050216) (w 0x15d40288c3505aa 0x7ec0f0858300da 0x1d403d80f5010a 0xb5414b40f980de))) (q (q (w 0x160c2ba8051186a 0x3e415681fb03c2 0x1cfa07cc06f01ea 0x4045278991012e) (w 0x402085c2ad0282 0x42c38782a9166a 0x14426c8c3505aa 0x6cc03a807b0aea)) (q (w 0x6e403681f70372 0x14607a808501f2 0x3e63ff8b0f032d 0x3e427182ad0c59) (w 0x17340af89d502ca 0x7fc0dd85570542 0x2141008b5d1282 0x42c54682d08217)))) (q (q (q (w 0x19e404b89908217 0x2e745c6800d098a 0x43e05c8b410e7e 0x3e40808a250c59) (w 0x2e41008b5d0376 0x3dc04581888203 0x4460f088230c5e 0x1b40428101021d)) (q (w 0x1c52042c10b0222 0x32407b81a70232 0x6ec05c855701f2 0x4bc1ae88b28173) (w 0x2e610080b91186 0x3415d8a8d0e05 0x21405c8b410e7e 0x3607a80510216))) (q (q (w 0x21606285830aea 0x2e609681310e31 0x10f42b085a10c2d 0x1f32062c20d075a) (w 0x13043ce8a23017e 0x3d63dd84c505ee 0x5940bc89df0e05 0x123416889e281ef)) (q (w 0x6840d182f905ee 0xf5c18f82ec81f3 0xe0c1b7844f008a 0x1eec1d685610092) (w 0x19e43e680f908ee 0x83c0d4877d0182 0xe6c1288497040a 0x1ca426284b70982)))))) (q (q (q (q (q (w 0xf24302873f0f1e 0x79c32383dd113a 0x11840d0819d0346 0x2a7401c814281f3) (w 0x128407c80c902ba 0x2ee414380f7094a 0x15e43b3857700da 0x131c261859b04d2)) (q (w 0x15d41e486190e7e 0x6840ce81a302b2 0x40616a876681f3 0xdc25781eb02bd) (w 0x18b457c817303ba 0x191c1b782870672 0xeac0f3810d0efa 0x11d43dd83ad0ac2))) (q (q (w 0x1e5424482ad08c2 0x9a407c85b11132 0x67417981a30b36 0x131426181a1098e) (w 0x4042bb806d02b2 0x1243dd40f98af2 0x43e23a88988217 0xce422b84950119)) (q (w 0x1f3428784a909ee 0x1e741c28a57074a 0x79c186889d0cce 0x42c087873f07ba) (w 0x106421d86e301a6 0x1b43b3810101f2 0x15d42bb85791772 0xbcc26081a302b2)))) (q (q (q (w 0x23617b81a1033a 0x101423b82bb0e05 0x3e6230808d0faa 0x2a448d82910ef9) (w 0x3e43dd83ad0ac2 0x10141ee82ad09e6 0x1cfc04687d508be 0x11840d181a1033a)) (q (w 0x28cc1368ba28153 0x1e3c394841b083e 0xef207cc08d0faa 0x2343ea80f904e2) (w 0xe443b381451772 0x168c1ee87fb0152 0x67439f81e71156 0x3e623081a30342))) (q (q (w 0x1b8c07b8a2d0949 0x1064211858d0b16 0xf2430c808d0faa 0x42e2cf83f10b9e) (w 0x4463ea8a630881 0x6740d08bb9011a 0x1cfc07c810b0346 0x68c0ce81a1028a)) (q (w 0x44207cc0a90722 0x6840a28bb90722 0x234085c1a3033a 0x1e3c394888e8223) (w 0x16a42d38111083e 0x1f540f388ab01f2 0x684230873f011a 0x2a605481a3033a))))) (q (q (q (q (w 0x1f5407cc2711745 0x117c1ee87fb011a 0x160407787671772 0x23405487ad0b0a) (w 0x2a60d181a1033a 0x68456980850ef9 0x91404683ef07f6 0x185c09287028223)) (q (w 0x22343be820d056e 0xab40e6807f08f2 0xd4c04b850f09f6 0xbcc260844b0f9a) (w 0x199c122873f05ee 0x6840ce81a303ce 0x46617c84270672 0x19e40e681af0ef9))) (q (q (w 0x1eec08c840b0a0e 0xbe417b84c10222 0x117c05487d5098a 0x6740d183dd09e6) (w 0x2341f783fb0342 0x2ee2088c0c1048a 0x4443d6858101f2 0x68c22f83dd0ff6)) (q (w 0x2343ea81a1033a 0x128407b86e281f3 0x298c22084190846 0x6740d183c90c32) (w 0x91404687d50342 0x5140778bb900da 0x67439f824501f2 0x2a605481a30342)))) (q (q (q (w 0x22ac2e7841b0645 0x79c1f884010ff6 0x117c5dc872307ba 0x1d9c1c885830b0a) (w 0x1e3c39484b70152 0x67439f808d0faa 0x19aa054c1a30342 0x19e4163840b0a3a)) (q (w 0x4cc1c88585106e 0x4043be83790f76 0x2a416980310136 0x67426081a30e7e) (w 0x131417c82f70342 0x1c8c2ea87cc8137 0x160c2c28a231772 0xc408083790722))) (q (q (w 0x6840ce84c10346 0x2343ea84c505ee 0x43c3dd889908c2 0xffc3be40a98136) (w 0x191c3d68b3f022a 0x1e544a881e7075a 0x1eec44c846105e6 0x1f3404d810f0152)) (q (w 0x1a341f686c481ef 0x2ee425489fb05fa 0x6840ce81a30b02 0x2343ea82f905ee) (w 0x3dc3ce83dd12fe 0x26c08780a90f9a 0xce403886c481f3 0x3e439183ad06de)))))))) (q (q (q (q (q (q (q (w 0x3dc3ce81e70c8e 0x11840d0819d0346 0x43c05487bb1132 0x1d1c3be40718136) (w 0x141c19c81cd0812 0x13040d180710716 0xab41798795033a 0x118426284c70b62)) (q (w 0x26c08787bb1132 0xe4c07a40718152 0x5945db84a5177a 0x1f540858aa50832) (w 0x131c2d882ad011a 0x3bc3918bb9098a 0x1d9c0ce81a30342 0x43c1e486190722))) (q (q (w 0x2a403881450136 0x23628781ca80e3 0xf3204dc0710c89 0x17fa054c39108f6) (w 0xac07ac3790062 0xde401886ea8057 0x3e662580c081ef 0x2c4080c3790062)) (q (w 0x1f6547807c8217 0x80405281b900f1 0x6d405480811056 0x3940588081158e) (w 0xde401880c101d2 0xde401885de80f3 0x42a054c057014b 0x7fc06040e981ce)))) (q (q (q (w 0x1dc085c3790062 0x15e074805701d2 0x15c058802b01d5 0xd241e3402b80f2) (w 0xd5407c405785ea 0x36c05883790062 0x2a41af40778056 0x2c401580df00ae)) (q (w 0xd4c07c405780ee 0xc401580db00ae 0x246a015c0b106f2 0x266c0604057841a) (w 0xac03bc3790062 0x104434e806c8057 0xde4018802b05fa 0xae03c83a50192))) (q (q (w 0xbea03cc16b0569 0x1c443940db80e2 0x3e6038887481d3 0x263a087c0711315) (w 0x1c44f3411180e2 0x460388010822b 0xc42078c07101e1 0x1c455a411980e2)) (q (w 0x4fe0388b3c824b 0x172a0a0c0711625 0x1c4355414380e2 0x52e03889928293) (w 0xc3a0a8c0711731 0x1c42e8415b80e2 0x5de03885b482e3 0x2da20bcc071057d))))) (q (q (q (q (w 0x1c431d419b80e2 0x6860388b66833b 0xd2a0d1c0710d35 0x1c433841af80e2) (w 0x6e603883f28367 0x18da0ddc07104c1 0x1c45bb41bd80e2 0x49e0388126838f)) (q (w 0xbba02ec07100b9 0x1c413d41cb80e2 0x77603882fe83af 0xbaa038c07116d5) (w 0x22dc1c041e381a6 0xf7c22a8631039a 0x7ae17482e505c6 0x7c617382e9128d))) (q (q (w 0xb9c1728be90711 0x7c62f081f083e7 0x1a7432680c903e5 0xc417382e307be) (w 0x3bc3c5878d06f2 0x32434e41f38e8a 0xc417382e3115a 0x1d14077878b06f2)) (q (w 0x9240b284fe83eb 0x186406484d702c2 0xf741e4869d12fe 0x48c09986f90ee6) (w 0xb8c04081f303ea 0x1d143c882e705d2 0x3bc3c583790062 0x92c2bb844c83e7)))) (q (q (q (w 0x27ec26b853b0f2e 0xf7444e897f09e6 0xc417382e905c6 0x7ce3c881f306f2) (w 0x1e5a0f8c2d303e1 0xf744bf89fb02b2 0x7c416982e905c6 0x14a20fac7730f22)) (q (w 0x69c03185211046 0x134426b838106f6 0xfc44bf88590cd2 0xba417282e307ba) (w 0x7cc3c487910e8a 0x7ea0f9c2d503ea 0x2f3c30741f58546 0x7f616a83de83ef))) (q (q (w 0x183c1c481370f19 0x784407807f021a 0x7da09bc2e705ca 0x1e4c22a81cd00fe) (w 0xb5417482e5026e 0x1d140fe864d03e6 0x8142f0853a80ff 0xb5417382e900fe)) (q (w 0x1fc0f8877280ff 0x4b41c4878c80ff 0x113406488ad021a 0x284c3a282e705ca) (w 0x1fc2c081fd0c9a 0x7ac3c9407f83e6 0x1fc3c4874505aa 0x7c403187731282)))))) (q (q (q (q (q (w 0xb8c03f87890702 0x7f4318874505ca 0x1d7203fc1f3028a 0xf7209bc07f0722) (w 0x7ae17482e313fe 0x273457f88c30c1d 0x1dcc3a2817301ba 0x7c603f875d05a6)) (q (w 0x15442f585f90421 0x135c29a853b0356 0x18f431c865f122e 0x7c436d8423069e) (w 0x7ac16985850f16 0xc17482e30f22 0x1fc3ae82e7000a 0x1d742c181370f2e))) (q (q (w 0x1fc3ae857900fe 0x1603581628007 0x13fa035c2370441 0x15e43ad407f82ce) (w 0x2e209bc2d505a6 0xb4c3ad85550b2a 0x1dfa0d5c83105aa 0x1c6402988d50a36)) (q (w 0x1ddc06480e101ca 0x157425381610cfe 0x1d6c2aa87850b0a 0x7ae169883105aa) (w 0x161420c8b450eed 0x1d438c80a702ae 0x1d6c2aa81eb00f6 0x7c6169883105aa)))) (q (q (q (w 0xc044678b7f0525 0x160c3bf81f10722 0x155408681eb00c6 0x16142ae88310062) (w 0x6ac3bc82d50eb6 0xb4c07d813705a6 0x4dc1c688ba826f 0x1d2c3348b928357)) (q (w 0x7340ed81e90c7a 0xc40648bef06e2 0x1d4c09b812f0e92 0x6ac1cb874a83d3) (w 0xc043a984a903d2 0xa7a0d5c0310e92 0x2d240d581e51276 0x4dc16a812f0916))) (q (q (w 0x160c1fe87510b0a 0x1435b41ab8722 0x160d588e514a2 0x118434489730b65) (w 0x11b446782a1113e 0x4cc167874b0282 0x2d2413c8005021a 0x4dc16a83790daa)) (q (w 0x1d442c287490602 0x15e43ab80310b06 0x1ada002c1ab0722 0x6ac4728005162a) (w 0x4cc11588ba800b 0x50609b803106f2 0x2e5c08480231539 0x1d2c1cb84191692))))) (q (q (q (q (w 0x239400287530282 0xc41c881ab14a2 0x1d442c2874905aa 0x5d404140058b06) (w 0x3840958a8902c6 0xde4002800b001e 0x1c9a002c1370062 0x2d443298141072e)) (q (w 0xc40a981731866 0x187c2c2884b0722 0x2b2c46185830af2 0x2e002807b026e) (w 0x5745af81f504cd 0x4dc002807b0016 0x80c15182668017 0x2c0b18005026e))) (q (q (w 0x1409b800b018e 0x2b2c1188bee8017 0x2c0728137000a 0x70c1a086528047) (w 0x2b7430f8b5104c6 0x4340978133117e 0x3741c885790046 0x14565800b01ca)) (q (w 0x4dc01883790b06 0x15ac46680fe800b 0x55c45f88230722 0xde406480e504b6) (w 0x4dc09780050062 0x10406680068017 0xe0c11185350032 0x227427983811726)))) (q (q (q (w 0x192c32488590cd2 0x3fc1d683410952 0x22fc0bf86d30ca6 0x4bc16a837905a6) (w 0xc418081370256 0x10426940078006 0x2e4c11183810a6a 0xb5416983410952)) (q (w 0xc1d680310602 0x30642bc87e48033 0x8e00280f313b6 0x216433484f30031) (w 0x158c0c0864b0c92 0xc418083410a86 0xec5a94019875a 0xcec18e8835062e))) (q (q (w 0x33446781c308ca 0x1cc437387070046 0x4344ed80190f96 0x5c00583010242) (w 0x13241fe8b35000e 0xde409b8133025e 0x1e00280f30062 0xe241a088350d91)) (q (w 0x1c2b586390c8e 0x2cd4005810d075a 0x4cc09784c907fa 0x1e0188379026e) (w 0x4cc00388350d81 0x1e1c8800b026e 0x118419e81770d6d 0x2e0188301119e))))))) (q (q (q (q (q (q (w 0x3cc36a84230195 0x1d2c1c8800b000a 0x4dc099810d000e 0x3942c184aa800f) (w 0x4bc2c1861e8017 0x1c00581370256 0x1d24593884a800f 0x4dc097812b000e)) (q (w 0x58c003c00513b6 0x38412b828c8017 0x2c9c00381370016 0x2fac00289db0e92) (w 0x2e00289db0e92 0x12a401883410251 0xc400583010d92 0x284c35f40198d82))) (q (q (w 0x1abc3b084230cc2 0x644ea83a50d92 0x2c079803106f2 0x15e461a806f00c6) (w 0x3842558005000e 0x144ed80510316 0x77c0ea8b27039a 0x8041c8813703c2)) (q (w 0x1a243fa87608033 0xc427085970722 0x2c211800504d2 0x3cc36a85830ea2) (w 0x4dc0f28753000a 0x9f4008400b8032 0x76c00587570502 0x2e00c8005026e)))) (q (q (q (w 0x1c0058a5102c5 0x272c0ae400b8032 0x2c0278a51000e 0xaac09b400b8032) (w 0x1c00582588023 0x1a1a005c137000a 0x2c12d8255164e 0x660038137000a)) (q (w 0x1c09b822f054d 0x140058255038a 0x7bc0d140238032 0x4401182cf13c6) (w 0x1c00582550032 0xb542128137000a 0xfc1fa8914800b 0xcec5d9836f0712))) (q (q (w 0xc1d6841f0836 0x171c3214007800a 0xcec21483810712 0x1704396400b8006) (w 0xf22008c181030e 0x141904019800a 0xb2c19784168047 0x1fa018c431109e)) (q (w 0x120c62b403b84de 0x942027c4a50942 0x141704051800a 0x31e00282528107) (w 0xe62065c00513bd 0x141cd40cd800a 0x3fe00283ae81e7 0xef2084c005076d))))) (q (q (q (q (w 0x141e04129800a 0x4de00283dc825f 0xf7a0a0c00503cd 0x141f84153800a) (w 0x5fe002895082af 0x186a0c5c0030d25 0xc45841a38006 0x70e00185bc8357)) (q (w 0x1a620e2c0031239 0x1406041db800a 0x79600282bc8183 0x45a0f3c0050825) (w 0xc08d41178006 0x7a600282348237 0xa20f5c0050881 0x142b04029800a))) (q (q (w 0x7c6001850283df 0x18220f9c0050619 0xc1ca41f5800a 0x7f6002845483ef) (w 0x18b205fc005017d 0x143544203800a 0x85600284dc8423 0xfe200dc0050035)) (q (w 0x140be4217800a 0x86e002832482fb 0x3f6001800501f9 0xc0a001c00310d1) (w 0x1404b421f800a 0x8860028304812f 0x232113c0051549 0x1434e408d800a)))) (q (q (q (w 0x8ae00286008453 0x152024c0050091 0x1426a4055800a 0x8d60028318845f) (w 0x312068c00501a1 0x140f140c5800a 0x16002861c83c7 0x320ecc1d91859)) (q (w 0xd4c092400d8012 0x2f0c060406980d2 0x702034c069024b 0x2f6404141c18332) (w 0x8e600c8619046f 0x3020d5c1c30355 0x250406041e183c2 0x6de0db80c08477))) (q (q (w 0x30211ec2ad0405 0x14c42fa41df83be 0x34c10880f302a6 0x284c0a9421184e6) (w 0x90e10080c0847f 0x2962124cb270181 0x9cc36e424d868a 0x70c2e1424f8f4a)) (q (w 0x9465b98c4a8387 0x302081c6a70205 0x70410042539722 0x133429b41c183da) (w 0x10ac0a8899683db 0x95613981ea82a3 0x31a00dc01b0e19 0x5940b04257834e)))))) (q (q (q (q (q (w 0x1ee03d80c084b3 0x7aa073c0e704b2 0x116a12cc41905be 0x4fc019425b88ee) (w 0x59425084a508e2 0x1c40bb803284c3 0x37c12d82610856 0x302038c16502ba)) (q (w 0x27c480817793de 0x48c3128167002a 0x232c07380710262 0xac421e407182ca) (w 0x161405c86250096 0x39c08681310246 0x1c41ba81651196 0x59c480815c80e3))) (q (q (w 0x59446580e70c4a 0x2114567803284b7 0x1c40d0816504b6 0xad4060407182ca) (w 0x96e35a843c8343 0x2f2130cb230181 0x59412e40bd823a 0x5940d080e7002a)) (q (w 0x66e0b2819a84c7 0x10c408f805b02a1 0x121c12e849f002a 0xca02dc0e702ca) (w 0x594252811f8862 0x54402d819a82a3 0x105c1c3803080b7 0x13409c80b5014e)))) (q (q (q (w 0xcc06f872f02ba 0x59402d8263023e 0xa22018c07101ce 0x41c01a8585032e) (w 0xb2c1f0814d0772 0x39c1ce83a1027e 0x37c21881650aee 0xd60b28431094a)) (q (w 0x103c026c8350181 0x5c4009405b98fe 0x65c0ca819302ce 0x38c0b0401381ce) (w 0x302009c1650026 0x27c009806f80de 0xd402d839f021e 0x2af45c840138062))) (q (q (w 0x4c060816500ca 0x2843f640138062 0x10f416d822a8063 0x16e0fc80c0806b) (w 0x302032cb590181 0x11740604071901e 0x2600480c0813f 0x234409b40138026)) (q (w 0x1140fe40a1842e 0x256406040438086 0x2d60ea80c0808b 0x30206fc2b30045) (w 0x1ffc07940e394f2 0x43e0ff80c081cf 0x7ca08fc1a700a1 0x11243cd414d81a6))))) (q (q (q (q (w 0x2cc406040498092 0x5c616c834c82a3 0x182c0848611015e 0x17740b441938282) (w 0x34643780d082d3 0x11fa03fc27900fd 0x65e3b787ed0566 0x66e11382af01a1)) (q (w 0x8e410181430ffd 0x50e02c86f50562 0x18d42f480010359 0x54c50985c90b86) (w 0x6bc4628c1a8003 0x25c3b841ad88ea 0x7561388030835f 0x1da410682710335))) (q (q (w 0x42430887c70e5a 0x12820cdc1370c06 0x26c36341f98372 0x1760bd805c83fb) (w 0x302a0ffc41903d5 0x49c0bd813f136a 0x1b92093c4890136 0x1064014417b83fa)) (q (w 0x7f604d87fe8053 0x85e25f84bd0b49 0x8ae3ef856b0f85 0x4c4f8841f0441) (w 0x9dc2ac85228443 0x1b6404d878684bb 0x96406142638d76 0x79c5df40c382ca)))) (q (q (q (w 0x1f2c0c987e683cf 0x234c2b685ae84b3 0x14dc29d854b074a 0x1cf2136c4a904cf) (w 0x60c0c38731081a 0x9d651a87a484e7 0x14dc3e2854d0f85 0x84610886d884ef)) (q (w 0x9e625189b50745 0x1e941278275127d 0x15ac3ba424f8f3e 0x8fc13dc77f0ef2) (w 0x1b6412a8784847f 0x2ac4f942558efe 0x94410040ab81ae 0x14c040c0810d4e))) (q (q (w 0x312a029c8491056 0x132a100c6a718a6 0x3e007813106ae 0x94610689f304ed) (w 0x1e7c3d2897510f9 0x2b640f6859284ef 0x21220f6c20d0a9a 0x95213ec2011476)) (q (w 0x2bfc04742558eee 0x1a10cc2191602 0x76c18080d501ae 0x18c43bc877504f6) (w 0x9ee0a9864d1426 0x1f7c46b80570fc1 0x8443c240578efe 0x9fe2ae82118eee))))))))) (q (q (q (q (q (q (q (q (w 0x62c066824714f9 0x86c00281a50caa 0x1e143bc854d043e 0x160a98a130f0e) (w 0x302066c02d02c1 0x1d4060418b83f6 0x7ee35180c080eb 0x30210dca990181)) (q (w 0x2cd4060421f94b6 0xa065b180c0848f 0x302141c8ad0181 0x256c06042858cc6) (w 0xa2658880c0850f 0x302145c56f0181 0x2d3c060407380e6 0xa3e45980c0851b))) (q (q (w 0x302148c5ed0181 0x2b2c06042939186 0x7660ec80c0852b 0x3020bcc1790181) (w 0x6c406042979092 0x6d60da80c08363 0x302033c0670181 0x5b40604025804a)) (q (w 0xa7e1bf80c082db 0x302151cc350181 0x1e406042318462 0x15602a80c080f3) (w 0x30215acc530181 0x34060408b8116 0x7060e080c0801b 0x30215bcafd0181)))) (q (q (q (w 0x20406041038206 0x80610080c08103 0x302029c0530181 0x864060427d84fa) (w 0x86600989f08183 0x57a15dc18f1545 0x59415ec15d0e66 0x25c412142bf8026)) (q (w 0x69c12142c7834e 0xb2600c860515b2 0xa62165c30b0401 0x4241018689055e) (w 0xa1c0b0429984e2 0x98448f42cd8402 0xb4e2ac8002859f 0x71e4b88123038d))) (q (q (w 0x106416ac15b0d75 0x1dfc23e82d783d6 0x122401442d9848a 0x7fc46e40298b76) (w 0x13fc01486b102b6 0x184416c82710406 0x140403b42d98212 0x315c016810f12ae)) (q (w 0x25c42dd848f1886 0x30216dc16f0402 0xa1c43342df82e6 0xb8635d804d02da) (w 0x1b3c14c806f0591 0x2bc39e87d71702 0x9c410186b505c2 0xb66084861105b2))))) (q (q (q (q (w 0x2412171c2870401 0xb9618083470846 0x7fe23a81ff0941 0x1af213ec2db04f9) (w 0x12941c980a103ce 0x10643f784bf02b6 0x9c40f584e11746 0x54c31881090d12)) (q (w 0x7fc13e813712fe 0x5ea050c27109de 0xa1c075416782ce 0x9e4146804d028e) (w 0x4a42a5849b022a 0x122416d84190662 0x59c38285bb091e 0x8640b282710142))) (q (q (w 0xb64009824507f6 0x17ec0f686ec8143 0x3fc344860509e6 0xfdc00c813703d2) (w 0x3043ff8255041a 0x8640098165048a 0x952075c0a105b2 0x20b408680c9006a)) (q (w 0x25c4100829702c2 0x3fe16c801302ca 0x1f12094c71704f5 0x35406b87a7000e) (w 0x2b640f68187099e 0x1a240948251092e 0x18c400c86050212 0x4dc27981530c9a)))) (q (q (q (w 0x7a427983db00ae 0x4c07580ff026e 0x9c405082d90432 0x71c039803280af) (w 0x3ae3fc82d280e7 0xb9420d84bf0dda 0x9c427081eb1746 0x4408486890cde)) (q (w 0x207fc13712fe 0xacc06981e304ba 0x3fc3e387e10dca 0x25fc12782210022) (w 0x4dc34486970c0a 0x95403981090032 0x4c0b2843f0182 0x15c05082d90432))) (q (q (w 0x5944b882cc8003 0xe4252401185b2 0x29c08281070392 0x7ac0ae81610832) (w 0xe6185808f01b2 0xe4127822101fd 0x28416c821902ca 0x4243448271056a)) (q (w 0x119c0d140118022 0x8840e285e508c6 0x1f843de82b304ba 0x443bf872d0f8e) (w 0x408486890d2e 0x2fca000c0a105b2 0x1b32008c7870a9a 0xab424782c5027e)))))) (q (q (q (q (q (w 0x184427f82030e16 0xa1c32740398212 0x1b34026816d015a 0x4039c2b500af) (w 0x2050c5770003 0x5dc36c40a782b2 0x69c02880c901a6 0x6430282430d76)) (q (w 0x5740a78aa28183 0xb3a07fc16b0a92 0x5ac18580ff01b2 0x12fc25c853681ff) (w 0x41e4b880c0820b 0x41c137819d0db1 0x914000857700da 0x18141638ad8820f))) (q (q (w 0x83408281710032 0x4dc27980190ba6 0x41e27781070253 0x306060806f0d75) (w 0x1674060826f04c5 0x51e12280a100da 0x1bc35780ff0d61 0x125c27f82c901a6)) (q (w 0x1814084861107fa 0x13bc0b882b50032 0x83408280190ba6 0x1b40a3813709e6) (w 0x28612281070142 0x141428b811105a9 0x1dd4180837b0672 0xe4c0d982190efe)))) (q (q (q (w 0x10f207fc16501e2 0x324508810d05ba 0x13bc0b88605092e 0x834083c1050ba6) (w 0x4dc31884f301fe 0xff4050801902a6 0x28600081590002 0x3fe164806f0d9d)) (q (w 0x25c414b810d00a9 0x324508405582ca 0x1b640b982ca828f 0x15dc03680c104de) (w 0x19da0b3c2450002 0x10ec50e82df0aca 0x30413786d902f7 0x40b3857700da))) (q (q (w 0x91415a83fd0142 0x59c277812882cf 0x9bc0bd86ec8253 0x13cc082819301fe) (w 0x59c1068129026e 0x28400084ef056a 0x13cc083400187fa 0x59c1068019026e)) (q (w 0x4640a440018002 0x29a027c16f009e 0x2ef435d40018002 0x2860b280610876) (w 0x264088820b03ad 0xc2c5e5861e814f 0x1ad401140ff82d6 0x41e0b9816f0dda))))) (q (q (q (q (w 0x2088c2e10d69 0x30403641198b02 0x466122847d0232 0x2b64157818101a1) (w 0x41400c86050406 0x346106813709e6 0x174c279810502e2 0x4641068019026e)) (q (w 0x46600084c909de 0x16ea081c6750205 0x9fc00281298372 0x4c26484ef03ba) (w 0x408c877b0432 0x26c05c80048293 0x18418586bb02da 0x1324277877b0292))) (q (q (w 0x408c81650432 0x4740a782ba800b 0x3cc0648147056e 0x684106810304e2) (w 0xadc11240b982ca 0x40e0b280c9028e 0x31c1148021022d 0x69432a8103006a)) (q (w 0x1ce43e183ad13e6 0x132427781dd0172 0x13cc00c86050432 0x7e2010c20d026e) (w 0xcc20386b5006e 0x3240a3804d021a 0x8340b2827101e6 0x40e086816c8173)))) (q (q (q (w 0x2e404486cd032e 0x91400c85d30042 0x1600281190002 0x6e404d80371439) (w 0x2b8c05681388043 0x4c019804d02da 0xc2c5e588648113 0x193a056c16b00f2)) (q (w 0x1e41858225116a 0x4a401040b982d6 0x140a280008043 0x142ba8000800b) (w 0x1609682828003 0x154a050c04f0141 0x9b441e411784d6 0x1dc46e82b108a6))) (q (q (w 0x434091802f087a 0x32400282830202 0x1a412181a7018e 0x13cc00c8605087e) (w 0xde41068001026e 0x69c032407792e2 0x32401680c70382 0xe3c14d810d0506)) (q (w 0x25c403b80a5039a 0x400c8605048a 0x66c3ef4065841a 0x27415781c280ef) (w 0x125c10181810352 0x41400c860515b2 0x27609b84f3041a 0x48c12d40c7849a))))))) (q (q (q (q (q (q (w 0x32412b4119821a 0x4764b882830486 0x57c08680c90069 0x6b2091c16502c2) (w 0x154a094c00101f6 0x45c101412d8572 0x2344948047025a 0xbc43c081290f0e)) (q (w 0x504333877b0efe 0xec383408d8002 0x9bc372403b8dce 0x5bc01d84a901a2) (w 0x6b423a826702e6 0x4dc27981090c22 0xee046820d0002 0x6430281190239))) (q (q (w 0x45e01d808d041a 0x199c13b81d5018d 0x13cc254853b0282 0x31e1068001026e) (w 0x4760b980cf13a9 0x1bb4126826f0139 0x14ec0a086670f4e 0x83409b84f30952)) (q (w 0x4a406f86ae8253 0x12a429d83a5023a 0x4640b682590d8e 0x4dc279820d022e) (w 0xee04680010076 0xdf2046c0fb00a5 0xec407e80410a4a 0x18c429d853707aa)))) (q (q (q (w 0xc4c09b84f302a6 0x199c1a084f70a22 0xf4c0fb40df8282 0x10459f838906fa) (w 0x8242a985c90086 0x1dd4189834101be 0x54c3268631011a 0x1dec38b81410cce)) (q (w 0x1de43c082f10efe 0x194020c0010076 0x29428c81068087 0x104106804300a6) (w 0x1b24156805c8087 0x433d82030126 0x287418e80f880bb 0x10641eb86e70016))) (q (q (w 0x76c06980d501ae 0xc042b583ad15a6 0x1742c4857700da 0x1cc43d087db0f7e) (w 0x19345098631048a 0x13cc106810502a6 0xc1a005c001026e 0x2740d4831f049a)) (q (w 0x9c419f89fb03d6 0x6442f186830abe 0x504333897f0b86 0x13cc254853b020a) (w 0x176157820d026e 0x60c39283130e39 0x1844113805e80cb 0x83400c85d30212))))) (q (q (q (q (w 0x88c05184ac80bf 0x19402f805d07de 0x13cc4bf824500ee 0x40a08667026e) (w 0x137c42d405d841a 0x27426882690f5e 0x12b4111824d0602 0x14dc2a5857700da)) (q (w 0x25fc12284a90a76 0x504333813709e6 0x11840bf4065841a 0x1b421d8a1d11ae) (w 0x1ef413785770dca 0x17403280d10f3e 0x10c2ce82450016 0x2e000803b0082))) (q (q (w 0x17612280c700ed 0x1ef436381030189 0x15dc032806d0fc2 0x10c12c824500ba) (w 0x104000800b0076 0x28407482108017 0xee10c801302ca 0x92c11a404180aa)) (q (w 0x8fc3ba83010446 0x43bf87810ef2 0x1562ed86c08087 0x83402ec12300de) (w 0x13cc0d680410086 0x8640b28001026e 0x11f400840418016 0x6f403040118f0a)))) (q (q (q (w 0x28402186bb0396 0x42434482450022 0x8640b2813709e6 0x51a008c0410016) (w 0x136a021c4970232 0x181408c815d0192 0x10400881650032 0x44106805d0016)) (q (w 0x4dc279800b0432 0x1604036400b8002 0x2c122847d0182 0x442ba800a8023) (w 0xac405c870a8023 0x344138805f1242 0x2c00885750992 0xfc06a811a8083))) (q (q (w 0x10643a78385141e 0x4f425184a10726 0xeb42b1836f08c2 0x6b43ba87790682) (w 0x59438b87810076 0x193450986310432 0x193a01dc00102a6 0x51c06c80f304e2)) (q (w 0xfe106816502ba 0x11c06a84f50155 0x193414d80350ac6 0xeb461f89f302a6) (w 0xd609b84f30432 0x4340a3803f01cd 0x83412286c1006a 0x1bc0d68575006b)))))) (q (q (q (q (q (w 0xec091807b00ea 0x59400584c90002 0x10c01a403b8082 0x181400584c903aa) (w 0x1ec03a806f0032 0x4400080410246 0x2e00585750076 0xb5c3bf401182b2)) (q (w 0x9143c2847d028a 0x89a01ac00b0022 0x42430887850222 0xee01a800b02b2) (w 0x13845d1822101d5 0x1dec38b878508fa 0x56408486890cde 0x3240f9822907a2))) (q (q (w 0x1dd418086bb009a 0x2c122877f00a6 0x86401a878702ca 0x47c12140358076) (w 0x13403780c90077 0x2c0a28034807f 0x1062708298806b 0x10e36386c30d66)) (q (w 0x2bc3eb8b810531 0x9cc00581d50062 0xd400081090c22 0x2c040678014808f) (w 0x1760b9830b0136 0xdcc02fc0bd0c9d 0x167404d81150086 0x16ec247848902e6)))) (q (q (q (w 0x5cc185814500f2 0x8e2030c0350016 0x26c12280431052 0xd40a2859d00c2) (w 0x1bbc02040438016 0xe401488dd0e02 0x10c3ff820309fe 0xd40a281090c22)) (q (w 0x44122800b0b3a 0x5bc0d080808053 0x2c0a280468073 0x222014c0110052) (w 0x26c093813f1836 0x30c02f404182ca 0x1e413c80ff06e6 0x5941858489091e))) (q (q (w 0x1b1c05f86bc8087 0x3e425140478432 0x1b2402383931082 0x5140b2805d0d82) (w 0x3034244855a80bb 0x17e00981650066 0x44201804100ba 0x594000800b00a6)) (q (w 0x74a008c2450052 0x434329842d007a 0x1340b685ef01b2 0xacc364825d0b86) (w 0x1a2413987cb0fce 0xfa01ec1090d2e 0x179201fc0190c0a 0xacc10b825d02d2))))) (q (q (q (q (w 0x1a5c344813b015a 0x11bc001404181da 0x85c1ec86b10442 0x1b3c11781f504ba) (w 0xf401f80410d6a 0x9cc0ea81650616 0x1a5c3448031006a 0x400880290212)) (q (w 0xc7423081f08007 0x85c4d68c0d04f2 0xcc01c86cf0566 0x4c0b28003007e) (w 0xc401a827303aa 0x4401481090d2e 0x600581590002 0x54a001c0470d81))) (q (q (w 0x41d9400b8c9a 0x247a009c3910023 0x25c40348285000a 0x16fc054828a800b) (w 0x43c18d85128053 0xd62bc80108063 0x1f0c370807f0dfd 0x15742df83390ac6)) (q (w 0x54c30c864d0b0a 0x310c12480050032 0x13435d8283021a 0x444b881b5153a) (w 0xe60088391006a 0xf600088a300a5 0x29a400280290b0a 0x1601c803d12e2)))) (q (q (q (w 0x14014c5830021 0xe603d8242800b 0x1dc201ec0dd02ed 0xac435c892d02b6) (w 0x50c37a869708c2 0x16400f876f07ee 0x1aba00fc0010eb6 0x11d40dd803f82fa)) (q (w 0x6c03f86ae8083 0x1041fb861105be 0x3c22281dd00ae 0x7c2c286bb0aba) (w 0x5cc01f86cc801f 0x4ba00dc475035a 0x1d8419587a70bb2 0x1b340ab865f09c2))) (q (q (w 0x3c00d86c70d92 0x7c2c2855d000a 0x1c7c5a881f2801f 0x39407081310c3e) (w 0x1340b6803d0192 0x142c2855d001e 0x161400f400f803e 0x7ec04a80148037)) (q (w 0x238c00e81a7000e 0x1b04180856b03b6 0x284c42c82490d7a 0x13843f781530c9a) (w 0x1af2003c1570cbe 0x1d843644015800a 0x197c0028007002a 0x1b1c02686cd02ae)))))))) (q (q (q (q (q (q (w 0x9d42284007809a 0x17ec22440158f36 0x73c00a83010456 0xf6c00380c901ba) (w 0x284c279801b0aba 0x140078153026e 0x1e0098035003e 0x1a007c0e5056d)) (q (w 0x90a003c0110b06 0x12c026806f04ca 0x17a008c001000e 0x73455140138042) (w 0xb7c0868075085a 0xacc0b2848b094e 0x23a00dc0130d9e 0x6c019829d0342))) (q (q (w 0x141fe86bb0026 0x12c0b2800f0022 0x12c1c88001000e 0x2992007c0070002) (w 0x10c3648003006e 0xe0b281ad00be 0xacc36480970d99 0x1435d80030d9e)) (q (w 0x12c0078391000e 0xa400880070002 0x4003804b0af2 0x3c4219813e8003) (w 0xc042fd400382b6 0x1600a81cf0892 0x1e0a98a130091 0x63a007c45300d5)))) (q (q (q (w 0x42c21a8151100a 0x40f080f706a2 0x41a8815107fa 0x400784ae8023) (w 0x2dc2d68954801f 0x3e000800f0166 0x2009c0270315 0x78400040158582)) (q (w 0x761f280008037 0x200fc1330001 0x4ac00040218242 0xa61528000804f) (w 0x201ac2a90001 0xaac0004037854e 0xfe05a8000807b 0x2020c1df0001))) (q (q (w 0xa840004043843a 0x12645f8000808f 0x2029c0f70001 0x273400040578466) (w 0x176221800080b3 0x202fc22d0001 0x27c00040618166 0x1ae3fb800080cb)) (q (w 0x2037caa90001 0x1140004077848e 0x1e61408000808b 0x203fc6510001) (w 0xa5400040818526 0x23661c80008113 0x2047c7370001 0x38c000409388f2))))) (q (q (q (q (w 0x1c60388000812b 0x204bc9250001 0x4d4000409b83b2 0x27e0bc8000813b) (w 0x2050c23b0001 0x6fc00040a38966 0x19e0338000814b 0x2012c0250001)) (q (w 0x8c400040a9853e 0x2600480008157 0x2006c00d0001 0x14240004085810a) (w 0x660e8000815b 0x2ac00e83c30145 0x28e402810a803b 0x201407a802f0a25))) (q (q (w 0x2be2498b1c805f 0x17c01e80a30319 0x1d8c189875e80bf 0x24d403b40a38ed2) (w 0x18405780288167 0x18601780308053 0x2be059806500ed 0x2ba05acbf503a1)) (q (w 0x241fd40af87fa 0x86c06680308173 0x2f6004897100a6 0xad4033807b0141) (w 0x57c4a782608183 0x304013821e8187 0x25c403040c58036 0xb8c05e40618012)))) (q (q (q (w 0x58a063c97102c2 0xc2066c0e500f6 0xa0c050821b005a 0xb6004897100a6) (w 0xc601680af0181 0x182057c9710141 0x2bc0174061824a 0x24534828a805f)) (q (w 0x315c53d80da8183 0x11c41dd845a819f 0x26440280ce81a3 0x17c25880ef003a) (w 0x4606880690022 0x7603f83e90521 0x28400e801300cd 0x7f404140138036))) (q (q (w 0xab40848611046e 0x17e051876a803b 0x19e3b781af0ed5 0x1a615681cd0069) (w 0x1fe32987b10e3d 0x17204cc01f0185 0x7623a8207003a 0x90a02ec0d30d5d)) (q (w 0x69c102808f0512 0xdac02e805101e6 0x7c004806d0766 0x1d32028c0190c0a) (w 0x424344806d00ba 0x5b400e8050811f 0x264089817303ba 0x2e400f80110026)))))) (q (q (q (q (q (w 0x4e00482bc8023 0xb4013802f0201 0x312008c01100a6 0x9840af401d8172) (w 0x1242017c17300b2 0x10c05889b5096a 0x1bc0ae8013181a 0x20a009c16d0012)) (q (w 0x27f41028037055a 0xbc3ff808f0e9a 0x42430c86050d12 0x10e0b680090032) (w 0x187c59f8b7f017d 0xc2c02486530e3e 0x434004806d02e6 0x187a028c027024a))) (q (q (w 0x14e3698b51029a 0xea037c287056d 0x64302806d00ba 0x42434487ff0e9a) (w 0xec0ba806e8077 0x1d34127805300f6 0x193434480510ffe 0x2403681530212)) (q (w 0x9c0928011003a 0x2c02840118086 0x76029871e8017 0xafc04e80050025) (w 0x1c40a98a13005e 0x324151807b1566 0xa5c147815d02be 0x440b2800900da)))) (q (q (q (w 0x63c01282b6800b 0x494013800b00ee 0x594002801f018e 0x1bc00e400b8022) (w 0x31c09280270096 0x1400f801102ca 0x16004806d0016 0x2540ee800f1559)) (q (w 0x564018809b00e2 0x14347850b0b56 0x2bc059400b8036 0x14347800b003e) (w 0xb4402b82408017 0x1f4339832d00f2 0x25c10384bb0296 0xa0c0ac802b008a))) (q (q (w 0x13c4b88297005a 0x5cc04c400f800a 0x8c35740118016 0x2dc01b82ad0027) (w 0x1944ea83090766 0x140ac800902da 0x46005800f0022 0x734156801300bd)) (q (w 0x55c334803d006e 0x4c10280548027 0xbc09b84f302da 0x1b4007800b0022) (w 0x3e00281590012 0x460aa80230db9 0x3c005801f00c1 0x11840f780488027))))) (q (q (q (w 0x10ec0b98a1d0616 0x7bc360401b821a 0x1c20c84a108c2 0xe00181610192) (w 0x1e8425483ad03c9 0x6aa00ec79f0f36 0xd0c3738421083a 0x158c27486f106c6)) (q (w 0x7436083ad03de 0x614107800302ea 0x2c7400b854b042a 0x9c0e680470156) (w 0xb0c0ab86691426 0xf6c08681530c9a 0x6c00f813709e6 0x14007800b0026))) (w 0xe054800900da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100617327558790),(1,76473044412648351649914912),(2,16644882614),(3,69521278336062065973321750),(4,215),(5,15772467382),(6,1117019713396113523),(7,126456052269088),(8,76169927396925116330205216),(9,126457730220064),(10,16980091061),(12,432),(13,1121481529635004503),(15,1794203),(16,1286299),(17,32989040082969),(19,1269907),(20,76473192013628588418220147),(23,1261721),(25,85772108693537),(26,12617859226),(28,1360007),(30,11946770586),(31,1417387),(32,1400971),(38,1228945),(44,1253523),(45,11409866894),(51,76171477274724574024925238),(52,10335264811),(53,103366375194771),(54,14362787926),(56,15772041370),(57,16644923512),(58,1171595),(61,1171591),(63,59487699464736922941380489407607234647),(64,1228939),(66,127007955714163),(67,827014676889565655717609332750),(68,12349530259),(69,15503540359),(70,136349844815992),(72,139103053217825),(73,846776797584769139),(76,128657558978720),(79,12684951709),(82,1139510772894089331),(83,9187514497032538153120),(84,16979959923),(85,11476811910),(86,1286294),(89,1058470171877425307),(90,76170960747889305787678762),(93,981870490875019297),(94,1053968771273318560),(96,8634112174271025832074),(101,1441220603993653277),(102,12282183815),(128,113809252499590),(132,413),(135,1392782),(146,1269899),(162,1892466),(169,428),(171,424),(172,2039922),(182,1261713),(196,91819019944070),(197,1392806),(202,95117554827398),(216,11409891463),(219,12282290311),(247,517964540790104090),(265,103372345032980684209872918),(275,1441218405239021600),(286,12684034080),(292,1499271),(297,10738679953),(327,10738679947),(337,16644169848),(353,7018293144695921571928420030791706),(456,1499250),(473,1490998),(510,15436898419),(522,9298212941231439978587),(581,12282183833),(689,12765664862997775466522),(774,1445722004530806822),(780,3547457),(792,3514703),(806,3514715),(815,3481959),(873,684627416971264024),(983,981868287690743863),(1061,963850593868234838),(1216,810742502202212376),(1289,3514711),(1520,100616790794378),(1531,114857251076358489888112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x8c4c081b10da5 0x5601482ad002a 0x54055807b0005 0xb0c01381250152) (w 0x7c08681530c9a 0x3c00580130036 0xe004806d000a 0x7bc2b183410829)) (q (w 0x1bfc3d780ca802b 0x193400880150f8a 0xc00c861902a6 0x43403682c30036) (w 0x4c0a9864d0042 0x14005800f003e 0xe00281590012 0x1400480a70179))) (q (q (w 0x3e00181650016 0xc0b2800b0131 0x1a405a4011801e 0x1184048808717ee) (w 0x106425284a10726 0x18c40b2806d000e 0x324084869702a6 0x5740af806302b2)) (q (w 0xc0b28009005e 0x140058011001e 0x32410984a0800f 0xcc0f7804d08c2) (w 0x24036801b0176 0x564010810d02ca 0x54c5098003000e 0x622001c0050022)))) (q (q (q (w 0x8f40354005836e 0x2b4044803304d2 0x122c0208be10156 0x1e00180cd02da) (w 0x97c02d400b807a 0x2c000808100ea 0x600180cd000e 0x9c00280390155)) (q (w 0x1e0018001024a 0x7c12481010165 0x302005c027024a 0x212a007c125003e) (w 0x9c092808d00fe 0x4403d805a8023 0x2c0ab865f001e 0x1c1c8800907fa))) (q (q (w 0x40928027000a 0x600185790006 0xab4151822700cd 0x89a001c035021e) (w 0x340a240058c1a 0x2e000803f000f 0x360cc809f0069 0x8140c581a70009)) (q (w 0x24c03883b3055a 0xa002c00b00e6 0x29400281090c22 0x40058009010a) (w 0x65402c80328007 0xc0b28253051e 0x22c0048085001a 0x40a280010016))))) (q (w 0xc0cf80068007 0x22c0ca40038002 0x9c0928001007e 0x15d40008003000e) (w 0x85830002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h97 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2195 u59 59),Z3574⟩,⟨(R u79 Z346 79),Z1429,(R u112 Z2367 112),Z3840⟩,⟨Z611,Z1763,Z2736,Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),(R u127 (R u123 Z3061 123) 127),Z4060⟩⟩,⟨⟨(R u1 Z104 1),Z1285,Z2232,Z3639⟩,⟨(R u1 Z424 1),Z1481,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3880⟩,⟨(R u79 Z647 79),(R u34 Z1802 34),(R u56 Z2871 56),Z3995⟩,⟨(R u82 Z912 82),(R u112 Z2055 112),Z3196,Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1332 82),Z2277,Z3724⟩,⟨Z498,Z1533,(R u98 (R u82 Z2577 82) 98),(R Z3908 u8 8)⟩,⟨Z694,Z1866,(R u123 Z2942 123),(R Z4017 u23 23)⟩,⟨Z967,Z2103,Z3321,Z4130⟩⟩,⟨⟨(R Z298 u66 66),(R u123 Z1382 123),Z2329,Z3791⟩,⟨(R u79 Z550 79),(R (R u32 Z1629 32) u64 64),(R u56 Z2652 56),Z3930⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1905,Z2992,Z4039⟩,⟨Z1064,(R u98 Z2152 98),Z3491,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1239,Z2200,Z3591⟩,⟨(R Z400 u88 88),(R Z1442 u96 96),(R u112 Z2371 112),Z3858⟩,⟨Z616,Z1770,(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2005 u111 111) u119 119),Z3071,Z4079⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R Z2249 u48 48),Z3670⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z2499,Z3884⟩,⟨Z654,(R u98 Z1826 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4002⟩,⟨Z937,Z2067,(R (R Z3201 u61 61) u64 64),Z4114⟩⟩,⟨⟨(R u65 Z221 65),Z1349,(R Z2299 u61 61),Z3737⟩,⟨Z512,Z1545,Z2594,(R Z3913 u8 8)⟩,⟨Z719,Z1880,(R Z2963 u125 125),(R Z4023 u23 23)⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3328,Z4142⟩⟩,⟨⟨Z330,Z1394,Z2338,Z3806⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1669 1) 34),(R Z2671 u20 20),Z3937⟩,⟨(R (R (R Z799 u8 8) u15 15) u48 48),(R u98 Z1932 98),Z3012,Z4044⟩,⟨Z1071,(R u98 Z2160 98),Z3498,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1256,Z2211,Z3614⟩,⟨(R Z404 u88 88),Z1453,(R u63 Z2396 63),Z3862⟩,⟨Z626,Z1789,(R u56 Z2756 56),(R Z3982 u23 23)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4091⟩⟩,⟨⟨Z139,Z1311,(R u112 Z2256 112),Z3686⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),(R Z2537 u97 97),(R Z3896 u8 8)⟩,⟨(R u79 Z659 79),(R u98 Z1836 98),Z2922,Z4007⟩,⟨Z949,Z2083,(R (R Z3225 u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u65 Z233 65),(R Z1366 u59 59),Z2309,Z3763⟩,⟨Z521,(R Z1552 u96 96),(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨(R u79 Z751 79),Z1892,Z2969,(R Z4028 u23 23)⟩,⟨(R (R Z1044 u22 22) u23 23),(R u34 Z2119 34),Z3337,Z4148⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1401 32),(R u112 Z2356 112),Z3827⟩,⟨Z595,(R u98 Z1736 98),Z2706,Z3942⟩,⟨(R u79 Z808 79),(R u98 Z1943 98),Z3017,Z4049⟩,⟨(R u82 Z1109 82),Z2171,Z3521,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,Z2223,Z3619⟩,⟨(R u1 Z417 1),(R Z1471 u61 61),(R u112 Z2476 112),Z3874⟩,⟨Z638,(R Z1795 u97 97),Z2788,Z3986⟩,⟨(R u82 Z906 82),(R u112 Z2039 112),(R u123 Z3100 123),Z4103⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1325 82),(R u112 Z2267 112),Z3718⟩,⟨Z455,(R u32 Z1513 32),(R u34 (R u18 Z2551 18) 34),(R Z3901 u8 8)⟩,⟨Z669,Z1852,(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨Z961,Z2094,(R u63 Z3246 63),Z4125⟩⟩,⟨⟨Z275,(R u123 Z1371 123),(R Z2324 u111 111),Z3784⟩,⟨(R u79 Z539 79),(R u32 (R u24 Z1617 24) 32),(R u123 Z2635 123),Z3924⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1899 u97 97),Z2978,(R Z4033 u23 23)⟩,⟨Z1053,(R u34 Z2134 34),Z3445,Z4152⟩⟩,⟨⟨Z342,(R u32 Z1413 32),Z2361,Z3832⟩,⟨Z601,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨(R u112 Z816 112),Z1958,(R u127 (R u123 Z3051 123) 127),Z4055⟩,⟨(R (R Z1176 u88 88) u95 95),Z2179,Z3555,(R (R Z1176 u88 88) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3575⟩,⟨Z349,Z1436,(R u112 Z2368 112),Z3847⟩,⟨Z612,Z1764,Z2745,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,(R u127 (R u123 Z3062 123) 127),Z4062⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2233,Z3641⟩,⟨(R u1 Z426 1),Z1490,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3881⟩,⟨(R u79 Z648 79),(R u34 Z1810 34),(R u56 (R u24 Z2872 24) 56),Z3996⟩,⟨(R u82 Z914 82),(R Z2060 u120 120),(R (R Z3198 u61 61) u64 64),Z4111⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1334 82),Z2281,Z3725⟩,⟨(R Z509 u66 66),Z1534,(R u98 (R u82 Z2583 82) 98),(R Z3910 u8 8)⟩,⟨Z704,Z1867,Z2946,(R Z4018 u23 23)⟩,⟨Z969,Z2109,Z3323,Z4131⟩⟩,⟨⟨Z300,(R u123 Z1383 123),Z2335,Z3800⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1663 1) 34),(R u56 Z2653 56),Z3933⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1910 34),Z2997,Z4040⟩,⟨Z1065,(R u98 Z2154 98),Z3493,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1242,(R u123 Z2204 123),Z3595⟩,⟨Z401,(R Z1443 u96 96),Z2374,Z3859⟩,⟨Z617,Z1777,(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z3085,Z4081⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R u112 Z2250 112),Z3682⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),Z2511,Z3885⟩,⟨(R u79 Z656 79),(R u98 Z1827 98),Z2912,Z4004⟩,⟨(R (R Z938 u20 20) u23 23),Z2070,Z3222,Z4116⟩⟩,⟨⟨(R u65 Z225 65),Z1355,(R Z2300 u61 61),Z3738⟩,⟨Z515,Z1546,Z2597,(R Z3915 u8 8)⟩,⟨Z720,Z1881,Z2965,(R Z4024 u23 23)⟩,⟨(R Z1021 u88 88),(R Z2115 u97 97),Z3331,Z4143⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1395 32),Z2339,Z3808⟩,⟨Z562,(R u34 Z1719 34),(R Z2694 u120 120),Z3938⟩,⟨(R u79 Z804 79),(R u98 Z1936 98),Z3013,Z4045⟩,⟨Z1072,(R u98 Z2161 98),Z3500,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1259,(R u123 Z2212 123),Z3615⟩,⟨(R Z405 u88 88),Z1455,(R u63 Z2399 63),Z3866⟩,⟨Z627,Z1790,Z2761,Z3983⟩,⟨(R u82 Z901 82),Z2011,(R (R Z3093 u59 59) u64 64),Z4093⟩⟩,⟨⟨Z173,(R u82 Z1316 82),(R u112 Z2261 112),Z3697⟩,⟨(R u65 Z449 65),(R u32 Z1504 32),(R Z2538 u97 97),(R Z3898 u8 8)⟩,⟨(R u79 Z660 79),(R u98 Z1837 98),Z2932,Z4008⟩,⟨Z950,Z2086,(R (R Z3226 u125 125) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z237 65),(R Z1367 u59 59),Z2311,Z3765⟩,⟨Z522,(R u63 (R u32 Z1557 32) 63),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨(R u79 Z752 79),Z1893,Z2971,(R Z4029 u23 23)⟩,⟨(R (R Z1046 u22 22) u23 23),(R u34 Z2122 34),Z3339,Z4149⟩⟩,⟨⟨Z336,Z1404,(R u112 Z2357 112),Z3828⟩,⟨Z597,(R u98 Z1737 98),Z2707,(R Z3943 u23 23)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u98 Z1944 98),(R u127 (R u123 Z3045 123) 127),Z4051⟩,⟨(R u82 Z1119 82),Z2172,Z3524,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2226,Z3620⟩,⟨(R u1 Z420 1),(R Z1473 u61 61),(R u112 Z2479 112),Z3875⟩,⟨(R Z639 u15 15),(R Z1796 u97 97),Z2799,Z3991⟩,⟨(R u82 Z907 82),(R u112 Z2042 112),(R Z3123 u128 128),Z4104⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1328 82),(R u112 Z2268 112),Z3719⟩,⟨Z471,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),(R Z3902 u8 8)⟩,⟨Z671,Z1854,(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨Z962,Z2096,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4126⟩⟩,⟨⟨Z282,Z1375,(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨(R u79 Z543 79),(R u32 Z1618 32),(R u123 Z2640 123),Z3926⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1900 u97 97),Z2989,Z4034⟩,⟨Z1057,(R u98 Z2145 98),Z3458,Z4153⟩⟩,⟨⟨(R u79 Z343 79),Z1423,Z2362,Z3833⟩,⟨Z602,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R u112 Z818 112),(R Z1979 u55 55),(R u127 (R u123 Z3055 123) 127),Z4057⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2183,Z3559,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1235,Z2198,Z3579⟩,⟨Z383,Z1440,(R u112 Z2369 112),Z3849⟩,⟨Z613,Z1765,(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),Z1988,(R u127 (R u123 Z3063 123) 127),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2239,Z3642⟩,⟨(R u65 Z434 65),(R (R Z1495 u95 95) u125 125),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3882⟩,⟨Z651,(R u34 Z1811 34),(R u56 (R u24 Z2875 24) 56),Z3997⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,(R (R Z3199 u61 61) u64 64),Z4112⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2287,Z3733⟩,⟨(R Z510 u66 66),Z1535,(R u98 (R u82 Z2586 82) 98),(R Z3911 u8 8)⟩,⟨Z706,Z1868,Z2948,(R Z4020 u23 23)⟩,⟨(R u82 Z998 82),(R Z2111 u97 97),Z3325,Z4132⟩⟩,⟨⟨(R u79 Z328 79),(R u123 Z1387 123),Z2336,Z3801⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1666 1) 34),Z2655,Z3934⟩,⟨Z777,(R u34 Z1916 34),Z3003,Z4042⟩,⟨Z1069,(R u98 Z2157 98),Z3495,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,Z2205,Z3596⟩,⟨(R Z402 u88 88),(R Z1445 u96 96),Z2380,Z3860⟩,⟨Z618,Z1778,Z2753,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2008 u111 111) u119 119),Z3087,Z4083⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u112 Z2254 112),Z3683⟩,⟨(R u65 Z443 65),Z1500,Z2513,Z3886⟩,⟨(R u79 Z657 79),(R u98 Z1828 98),Z2920,Z4005⟩,⟨(R (R Z940 u20 20) u23 23),Z2076,Z3223,Z4117⟩⟩,⟨⟨(R u65 Z231 65),(R Z1363 u59 59),(R Z2302 u61 61),Z3739⟩,⟨Z516,(R Z1547 u96 96),Z2598,(R Z3916 u8 8)⟩,⟨Z721,Z1882,Z2966,(R Z4026 u23 23)⟩,⟨Z1023,(R Z2116 u97 97),Z3333,Z4144⟩⟩,⟨⟨Z333,Z1398,Z2348,Z3823⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R Z2699 u120 120),Z3939⟩,⟨(R u79 Z805 79),(R u98 Z1937 98),Z3015,Z4047⟩,⟨Z1074,Z2166,Z3506,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1267,(R u123 Z2216 123),Z3616⟩,⟨Z406,(R Z1469 u61 61),(R u112 Z2472 112),Z3868⟩,⟨Z628,Z1791,(R u56 Z2767 56),Z3984⟩,⟨(R u82 Z902 82),(R u56 Z2014 56),(R (R Z3094 u59 59) u64 64),Z4097⟩⟩,⟨⟨Z184,(R u82 Z1319 82),(R u112 Z2262 112),Z3706⟩,⟨(R u65 Z450 65),Z1507,(R Z2539 u97 97),(R Z3899 u8 8)⟩,⟨Z663,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨Z951,Z2089,(R (R Z3227 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1369,Z2320,Z3773⟩,⟨Z528,(R u63 (R u32 Z1560 32) 63),(R (R Z2619 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨(R u79 Z755 79),Z1894,Z2972,(R Z4031 u23 23)⟩,⟨Z1051,(R u34 Z2125 34),Z3341,Z4150⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1406 32),(R u112 Z2358 112),Z3829⟩,⟨Z599,(R u98 Z1739 98),Z2719,Z3944⟩,⟨(R u112 (R u79 Z812 79) 112),(R u98 Z1948 98),(R u127 (R u123 Z3049 123) 127),Z4053⟩,⟨(R u82 Z1120 82),Z2175,Z3525,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1280,Z2227,Z3632⟩,⟨(R u1 Z421 1),Z1478,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3876⟩,⟨(R u79 Z645 79),Z1799,(R Z2802 u120 120),Z3993⟩,⟨(R u82 Z909 82),(R u112 Z2046 112),Z3177,Z4107⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2273,Z3721⟩,⟨Z486,Z1519,(R u34 (R u18 Z2560 18) 34),(R Z3906 u8 8)⟩,⟨Z675,Z1855,(R u123 Z2940 123),Z4015⟩,⟨Z964,Z2097,Z3317,Z4127⟩⟩,⟨⟨Z287,(R u123 Z1376 123),(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨(R u79 Z544 79),(R u32 (R u24 Z1620 24) 32),(R Z2643 u119 119),Z3928⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z1901 u97 97),Z2990,Z4036⟩,⟨Z1058,(R u98 Z2148 98),Z3473,Z4155⟩⟩,⟨⟨(R u79 Z344 79),Z1424,Z2363,Z3835⟩,⟨Z603,Z1746,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u112 Z821 112),(R Z1982 u55 55),(R u127 (R u123 Z3056 123) 127),Z4058⟩,⟨(R (R Z1178 u88 88) u119 119),(R Z2191 u59 59),Z3564,(R (R Z1178 u88 88) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R u123 Z2199 123),Z3589⟩,⟨Z386,(R Z1441 u96 96),(R u112 Z2370 112),Z3854⟩,⟨Z614,Z1768,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1991,(R u123 Z3068 123),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1296 18),Z2243,Z3651⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),Z2488,Z3883⟩,⟨Z652,(R u34 Z1813 34),(R u56 (R u24 Z2878 24) 56),Z3998⟩,⟨Z917,Z2065,(R (R Z3200 u61 61) u64 64),Z4113⟩⟩,⟨⟨(R u1 Z213 1),Z1344,(R Z2297 u61 61),Z3735⟩,⟨(R Z511 u66 66),Z1536,(R u98 (R u82 Z2587 82) 98),(R Z3912 u8 8)⟩,⟨Z713,Z1874,(R u123 Z2952 123),(R Z4022 u23 23)⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3327,Z4141⟩⟩,⟨⟨Z329,(R Z1388 u95 95),Z2337,Z3803⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1668 1) 34),(R u56 Z2664 56),Z3935⟩,⟨(R u32 Z789 32),(R u34 Z1922 34),Z3010,Z4043⟩,⟨Z1070,(R u98 Z2158 98),Z3496,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,(R u123 Z2206 123),Z3613⟩,⟨(R Z403 u88 88),Z1447,(R u63 Z2394 63),Z3861⟩,⟨Z625,Z1779,(R u56 Z2755 56),(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),Z3091,Z4088⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R u112 Z2255 112),Z3684⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),Z2525,(R Z3895 u8 8)⟩,⟨(R u79 Z658 79),(R u98 Z1829 98),Z2921,Z4006⟩,⟨Z948,Z2077,(R (R Z3224 u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z232 65),(R Z1364 u59 59),Z2307,Z3756⟩,⟨Z520,(R Z1548 u96 96),Z2610,(R Z3917 u8 8)⟩,⟨Z723,Z1886,Z2968,(R Z4027 u23 23)⟩,⟨Z1043,Z2117,Z3335,Z4147⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1400 32),Z2349,Z3826⟩,⟨Z588,(R u98 Z1735 98),Z2700,Z3941⟩,⟨(R u112 (R u79 Z807 79) 112),(R u98 Z1942 98),Z3016,Z4048⟩,⟨(R u82 Z1107 82),Z2170,Z3517,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1268,(R Z2218 u111 111),Z3617⟩,⟨(R u1 Z414 1),(R Z1470 u61 61),(R u112 Z2474 112),Z3873⟩,⟨Z637,(R Z1793 u97 97),Z2787,Z3985⟩,⟨(R u82 Z903 82),(R u56 Z2017 56),(R (R Z3096 u59 59) u64 64),Z4099⟩⟩,⟨⟨Z187,(R u82 Z1323 82),(R u112 Z2266 112),Z3716⟩,⟨(R u65 Z452 65),Z1510,Z2541,(R (R Z3900 u8 8) u23 23)⟩,⟨Z664,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z960,Z2091,(R Z3229 u128 128),Z4123⟩⟩,⟨⟨(R u65 Z239 65),Z1370,(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z532,(R u63 Z1566 63),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u79 Z761 79),Z1898,Z2977,(R Z4032 u23 23)⟩,⟨Z1052,(R u34 Z2131 34),Z3439,Z4151⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1407 32),(R u112 Z2359 112),Z3830⟩,⟨Z600,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨Z814,(R u98 Z1949 98),(R u127 (R u123 Z3050 123) 127),Z4054⟩,⟨Z1167,Z2177,Z3553,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1282,Z2231,Z3635⟩,⟨(R u1 Z423 1),Z1479,(R u112 (R Z2483 u111 111) 112),Z3879⟩,⟨(R u79 Z646 79),(R u34 Z1801 34),(R Z2805 u120 120),Z3994⟩,⟨(R u82 Z910 82),(R u112 Z2052 112),Z3195,Z4108⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),Z2276,Z3722⟩,⟨Z489,Z1532,(R u34 (R u18 Z2561 18) 34),(R Z3907 u8 8)⟩,⟨Z678,Z1860,(R u123 Z2941 123),Z4016⟩,⟨Z966,Z2102,Z3318,Z4128⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨(R u79 Z545 79),(R u32 (R u24 Z1623 24) 32),Z2647,Z3929⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1903 u97 97),Z2991,Z4038⟩,⟨Z1063,(R u98 Z2151 98),Z3488,Z4156⟩⟩,⟨⟨Z345,Z1428,Z2365,Z3837⟩,⟨Z607,Z1751,Z2732,Z3951⟩,⟨Z830,(R Z1983 u55 55),(R u127 (R u123 Z3057 123) 127),Z4059⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2193 u59 59),Z3572,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
