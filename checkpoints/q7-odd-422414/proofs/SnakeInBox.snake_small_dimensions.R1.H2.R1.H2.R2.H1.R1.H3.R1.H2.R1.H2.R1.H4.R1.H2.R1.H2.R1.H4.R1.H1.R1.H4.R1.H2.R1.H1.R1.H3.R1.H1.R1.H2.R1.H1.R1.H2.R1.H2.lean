import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146674501828630) (lf 14832803997) (lf 3375485)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 129758144512202) (lf 10940039198)) (node (lf 1286173) (lf 7315628109) (lf 2072701) (lf 119859250413626)) (node (lf 127005875298439) (lf 16443416787) (lf 3506491) (lf 127005875298439))) (node (node (lf 13355786375) (lf 1116994424494424216) (lf 14765654176) (lf 1425552)) (node (lf 17044108140551) (lf 118211393167559) (lf 893009) (lf 1425571)) (node (lf 10551960966121102983182) (lf 12322848423588720623686) (lf 3195139) (lf 117661569302606)) (node (lf 12684992683) (lf 14430036119) (lf 3457359) (lf 12684992683))) (node (node (lf 13624254603) (lf 12550758555) (lf 1941733) (lf 10200834072)) (node (lf 118209782145171) (lf 14027399367) (lf 134156727894194) (lf 16643981347)) (node (lf 10805813401) (lf 14027448465) (lf 3277083) (lf 138552827412566)) (node (lf 63225878470707) (lf 2039961) (lf 3162467) (lf 63225878470707))) (node (node (lf 87420906365067) (lf 1532079) (lf 7047274569) (lf 10469269532)) (node (lf 50029859659787) (lf 120410416455883) (lf 139104664576213) (lf 16912859260)) (node (lf 1417385) (lf 118211795902611) (lf 3326247) (lf 16912449637)) (node (lf 3825639475) (lf 1810525) (lf 3441009) (lf 3825639475)))) (node (node (node (lf 1335431) (lf 828762948696850582) (lf 139103053717661) (lf 3539325)) (node (lf 12013707411) (lf 1745101) (lf 129207784521898) (lf 10603749406)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 1711436585126035516) (lf 128655343566906)) (node (lf 1400875) (lf 16443482325) (lf 3408193) (lf 1400875))) (node (node (lf 92919001391241) (lf 33539064422427) (lf 106994141352965631956762658) (lf 13825605710)) (node (lf 47832447000599) (lf 127007083520135) (lf 64329148555347) (lf 12483584058)) (node (lf 10805829787) (lf 114363102478534) (lf 3293443) (lf 126457662455886)) (node (lf 15906349229) (lf 14430150809) (lf 3408215) (lf 15906349229))) (node (node (lf 11476885643) (lf 4094124061) (lf 1612345848116297798) (lf 10201096216)) (node (lf 7896026202252887867526) (lf 1712329) (lf 68727597867123) (lf 12215238710)) (node (lf 319523) (lf 1728595) (lf 3440927) (lf 128657491050586)) (node (lf 92487031301390908245950482) (lf 51133398278219) (lf 3408231) (lf 92487031301390908245950482))) (node (node (lf 113811198713999) (lf 1433759) (lf 136904835915945) (lf 10469531676)) (node (lf 87421711769747) (lf 120410282221707) (lf 139104933028021) (lf 117659958689846)) (node (lf 1876141) (lf 120410953375891) (lf 3162419) (lf 138553901154406)) (node (lf 4094074901) (lf 68725718556701) (lf 3391859) (lf 4094074901)))) (node (node (node (lf 89070240874630) (lf 3825655833) (lf 6376087631) (lf 3441023)) (node (lf 12013756563) (lf 1630279) (lf 8389501005) (lf 10604027934)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 139104597409980) (lf 13825065027)) (node (lf 129204361732267) (lf 52232641470487) (lf 3178821) (lf 129204361732267))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 1089997568963535010) (lf 1876112)) (node (lf 30238650327047) (lf 127008023044231) (lf 1666395641519816754) (lf 14630469667)) (node (lf 2214846493) (lf 113813011087502) (lf 3482023) (lf 138552290541646)) (node (lf 11745452175) (lf 16711868617) (lf 3359067) (lf 11745452175))) (node (node (lf 95118293082253) (lf 8389107765) (lf 128108608643271) (lf 10201374744)) (node (lf 1269787) (lf 1663051) (lf 68727329415221) (lf 14362722390)) (node (lf 1368227) (lf 63228026216531) (lf 3195173) (lf 15435874405)) (node (lf 133602810945683) (lf 12765570287405265141786) (lf 3342697) (lf 133602810945683))) (node (node (lf 113811198697607) (lf 499745) (lf 58830516477995) (lf 10469810204)) (node (lf 120407060603019) (lf 129206509461643) (lf 2039929) (lf 126456051843126)) (node (lf 56628540137479) (lf 1089988771796639890) (lf 3408183) (lf 136355683172466)) (node (lf 16443154611) (lf 16980353243) (lf 3375481) (lf 16443154611)))) (node (node (node (lf 4764852231) (lf 8120639541) (lf 6375989279) (lf 10201727000)) (node (lf 954862087250813074) (lf 56630687948871) (lf 1067481769849749676) (lf 133051511095326)) (node (lf 17044242358287) (lf 44535523139655) (lf 1139544861982818492) (lf 15704342595)) (node (lf 129204361715851) (lf 1540282755446259734) (lf 3342661) (lf 129204361715851))) (node (node (lf 5033385995) (lf 103916399648939) (lf 893029) (lf 16644178040)) (node (lf 84023517546404981246148614) (lf 1646665) (lf 134706483716275) (lf 15704342563)) (node (lf 10805829789) (lf 14027448525) (lf 3244303) (lf 126458199326806)) (node (lf 32439284441139) (lf 1745049) (lf 3244381) (lf 32439284441139))) (node (node (lf 1171471) (lf 139100905906333) (lf 127558852591782) (lf 133051108442136)) (node (lf 50031738724379) (lf 50033081278475) (lf 112434676557187076642734132) (lf 15436464230)) (node (lf 160535408967714) (lf 102157552558725185994768402) (lf 3326245) (lf 16241279077)) (node (lf 6863008549520194945170) (lf 990912328639266970) (lf 3457387) (lf 6863008549520194945170))) (node (node (lf 936828446616682632) (lf 614467) (lf 1630361895557480490) (lf 133051376877596)) (node (lf 120409073901723) (lf 1053962173263995018) (lf 206716307046456) (lf 138550679928886)) (node (lf 127005875314855) (lf 7852433491) (lf 3359035) (lf 127005875314855)) (node (lf 31339772796967) (lf 139103053766861) (lf 3473785) (lf 31339772796967))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501730326) (lf 16980353229) (lf 3391869)) (node (lf 5570224147) (lf 1679561) (lf 129758144512170) (lf 11678236702)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 1711436585663037532) (lf 12483076154)) (node (lf 6715398561535624495238) (lf 1810645) (lf 3522875) (lf 6715398561535624495238))) (node (node (lf 11208351879) (lf 1531963) (lf 1859683) (lf 12214992950)) (node (lf 30238650343447) (lf 127007486189767) (lf 860241) (lf 12214255651)) (node (lf 10551960966121102950414) (lf 12322848423588720623630) (lf 3227907) (lf 119860592590926)) (node (lf 11611234445) (lf 118211594469526) (lf 3490127) (lf 11611234445))) (node (node (lf 10403045515) (lf 102816351084699) (lf 2007269) (lf 11678187544)) (node (lf 118208171532423) (lf 1646791) (lf 134156727763122) (lf 16644333688)) (node (lf 10805813393) (lf 14027432081) (lf 3490077) (lf 14630559834)) (node (lf 63225610002451) (lf 16711753881) (lf 3309923) (lf 63225610002451))) (node (node (lf 113809185431691) (lf 1532063) (lf 8121032777) (lf 11678220316)) (node (lf 50031738740763) (lf 129206509478091) (lf 139104664576181) (lf 102266795671606)) (node (lf 1482921) (lf 133605361361107) (lf 3162411) (lf 16913309820)) (node (lf 4094074931) (lf 68725718605909) (lf 3457393) (lf 4094074931)))) (node (node (node (lf 1204363) (lf 1515577) (lf 139103053652125) (lf 3359103)) (node (lf 14161191059) (lf 1876173) (lf 1941613) (lf 113260301500446)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 139104664527069) (lf 133053390143546)) (node (lf 58827831861259) (lf 16443416725) (lf 3440961) (lf 58827831861259))) (node (node (lf 110511187435657) (lf 32439015923739) (lf 106994141370980030466244642) (lf 14362476630)) (node (lf 30238650327059) (lf 127008023109831) (lf 64329148555315) (lf 13825761358)) (node (lf 10805829775) (lf 936862535504150670) (lf 3326211) (lf 128656685744206)) (node (lf 15906218125) (lf 1761481) (lf 3424599) (lf 15906218125))) (node (node (lf 13624369291) (lf 8389107771) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 1253401) (lf 15638077641) (lf 66528306159701) (lf 12483674170)) (node (lf 352291) (lf 50033618231379) (lf 3490079) (lf 133055537627226)) (node (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3424615) (lf 92487031319405306755432466))) (node (node (lf 113810124955787) (lf 102266796621982) (lf 1049465172316979368) (lf 113260167282716)) (node (lf 87421711769739) (lf 129206375243915) (lf 9298276040563618513108) (lf 119858981978166)) (node (lf 1876149) (lf 133605092909203) (lf 3277107) (lf 133056611369066)) (node (lf 7852236853) (lf 12839352759550854397980) (lf 3424627) (lf 7852236853)))) (node (node (node (lf 1006706695) (lf 8120639543) (lf 6376087583) (lf 3473791)) (node (lf 14161240211) (lf 47834058006599) (lf 139104127639757) (lf 15369224222)) (node (lf 1302559) (lf 15906480269) (lf 139104597278908) (lf 14362001475)) (node (lf 129205167038635) (lf 47834326425623) (lf 3195205) (lf 129205167038635))) (node (node (lf 2885804043) (lf 1414162721943142426) (lf 1089999767986790562) (lf 15436218470)) (node (lf 47830836371463) (lf 963883583378350214) (lf 1666395641519685682) (lf 14631067738)) (node (lf 2214846489) (lf 1712209) (lf 3514795) (lf 119861129461846)) (node (lf 11745419407) (lf 14430052505) (lf 3391835) (lf 11745419407))) (node (node (lf 112710479126669) (lf 8389107741) (lf 127008828350631) (lf 15369175064)) (node (lf 17044376608787) (lf 50033081294923) (lf 68727597867093) (lf 14631157850)) (node (lf 1400995) (lf 50033618214931) (lf 3227941) (lf 15436914790)) (node (lf 133603213631667) (lf 121510733439179) (lf 3359083) (lf 133603213631667))) (node (node (lf 113811198828687) (lf 466977) (lf 1630362445917470794) (lf 15369207836)) (node (lf 120409073885339) (lf 129207314768011) (lf 206716307144808) (lf 128655075131446)) (node (lf 1324087979878400006) (lf 1089990970819895442) (lf 3424567) (lf 138554706460786)) (node (lf 16443220149) (lf 14832853149) (lf 3408249) (lf 16443220149)))) (node (node (node (lf 2617434119) (lf 8120639513) (lf 1810641) (lf 10470162460)) (node (lf 1237015) (lf 47834057990151) (lf 1135037413527748780) (lf 136350046027806)) (node (lf 52228882915351) (lf 44535523106831) (lf 3129438) (lf 16241279043)) (node (lf 129205167022219) (lf 12617996332616565440534) (lf 3211591) (lf 129205167022219))) (node (node (lf 5033517067) (lf 103916399648923) (lf 958565) (lf 16912613500)) (node (lf 118207768879251) (lf 5436416071) (lf 134706483585203) (lf 15704809578)) (node (lf 10805829785) (lf 114912858316945) (lf 3211543) (lf 128657222615126)) (node (lf 63225610018867) (lf 16711852185) (lf 3342685) (lf 63225610018867))) (node (node (lf 43432789794827) (lf 851282596235411612) (lf 127008761233574) (lf 136349643374616)) (node (lf 32437673615379) (lf 58829174300683) (lf 139104933028083) (lf 15704899690)) (node (lf 1384611) (lf 102158438002440724053245970) (lf 3162407) (lf 16242221170)) (node (lf 8929061901273753084066) (lf 120960977617050) (lf 3539307) (lf 8929061901273753084066))) (node (node (lf 936836693155233932) (lf 680003) (lf 130307900334283) (lf 136349911810076)) (node (lf 120409073868947) (lf 1679437) (lf 1693419988130267192) (lf 12482797626)) (node (lf 127004935774343) (lf 7852499029) (lf 3391803) (lf 127004935774343)) (node (lf 31339772796951) (lf 121510733389981) (lf 3539321) (lf 31339772796951))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 14832738461) (lf 3416479)) (node (lf 3422773267) (lf 1745097) (lf 129758144315562) (lf 100066161770526)) (node (lf 103914654638235) (lf 14832738507) (lf 1711436585663037500) (lf 15369453626)) (node (lf 8486322021408760414342) (lf 2007253) (lf 3350935) (lf 8486322021408760414342))) (node (node (lf 13355835527) (lf 33539064487979) (lf 63229100089443) (lf 12483428410)) (node (lf 47830836387863) (lf 113812943986823) (lf 202317388120144) (lf 12215148598)) (node (lf 10551960965571011592206) (lf 12322848423588720590862) (lf 3260675) (lf 13825253454)) (node (lf 15906218155) (lf 1761493) (lf 3342675) (lf 15906218155))) (node (node (lf 11476787339) (lf 1548349) (lf 1892455) (lf 100065759117336)) (node (lf 118209782210711) (lf 15638012103) (lf 133605831098546) (lf 16912449571)) (node (lf 10805780625) (lf 14027399313) (lf 3359007) (lf 15369715802)) (node (lf 63225878437907) (lf 1117010369560772760) (lf 3342691) (lf 63225878437907))) (node (node (lf 113809185431687) (lf 1499311) (lf 13282196222757368004680) (lf 100066027552796)) (node (lf 85232590831888008332066826) (lf 113813212455051) (lf 134706483601589) (lf 12214362166)) (node (lf 1876137) (lf 133604958691475) (lf 3244331) (lf 133056342933606)) (node (lf 4094107701) (lf 68725718605901) (lf 3482023) (lf 4094107701)))) (node (node (node (lf 1335435) (lf 3825655861) (lf 9298154428528259072156) (lf 3383707)) (node (lf 10403111059) (lf 1876181) (lf 8389501035) (lf 117658348077086)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 139104664527037) (lf 136351925076026)) (node (lf 1342104577679573002) (lf 1761367) (lf 3522881) (lf 1342104577679573002))) (node (node (lf 1138699) (lf 1414163272303001642) (lf 133606435250403) (lf 14630912090)) (node (lf 47830836371475) (lf 118211393151111) (lf 64329148424243) (lf 14362001443)) (node (lf 720663361889681550) (lf 114363102478478) (lf 3350935) (lf 133054732320846)) (node (lf 11745452199) (lf 2040023) (lf 3490135) (lf 11745452199))) (node (node (lf 13624500363) (lf 68723570860085) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 10330428900450345598996) (lf 1908937) (lf 66528306159669) (lf 1425475)) (node (lf 417827) (lf 63227757764691) (lf 3522847) (lf 136354072559706)) (node (lf 133602945179827) (lf 12765570287955625000986) (lf 3457383) (lf 133602945179827))) (node (node (lf 113811198697611) (lf 499769) (lf 1117020815994978472) (lf 117658213859356)) (node (lf 120407194837147) (lf 129207314800843) (lf 9150688575524852891828) (lf 12214640694)) (node (lf 1026919682631073954) (lf 133605361344659) (lf 3309875) (lf 136355146301546)) (node (lf 12416622771) (lf 14832853205) (lf 3342709) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 66524279136281) (lf 6376054863) (lf 3506559)) (node (lf 14161436819) (lf 56630151028807) (lf 139104127639725) (lf 126454441230366)) (node (lf 18144022454295) (lf 8707854109071898132620) (lf 139104060407996) (lf 14630469699)) (node (lf 129204227498123) (lf 1540282755446358086) (lf 3227973) (lf 129204227498123))) (node (node (lf 5033287691) (lf 12685107379) (lf 827491) (lf 15704653930)) (node (lf 47832447049751) (lf 1035941177416278150) (lf 1666395090623021106) (lf 15435874339)) (node (lf 2214830105) (lf 5436465229) (lf 3547567) (lf 14362124374)) (node (lf 96218677297294) (lf 16711868569) (lf 3440987) (lf 96218677297294))) (node (node (lf 918828891648401546) (lf 139100906021021) (lf 127558852821190) (lf 126454038577176)) (node (lf 32437673631771) (lf 58829174317131) (lf 68727597867061) (lf 1425509)) (node (lf 1466531) (lf 63227757748243) (lf 3260709) (lf 15704342629)) (node (lf 133602945163411) (lf 120410684874907) (lf 3391851) (lf 133602945163411))) (node (node (lf 114908697059469) (lf 175925887434784) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 120407194820755) (lf 981897982156300426) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 1324114368157466630) (lf 1744981) (lf 3506487) (lf 138555109113976)) (node (lf 16443154581) (lf 139103053766869) (lf 3424633) (lf 16443154581)))) (node (node (node (lf 4764917767) (lf 136901614182553) (lf 1810593) (lf 10604380190)) (node (lf 17044108140563) (lf 56630151012359) (lf 7315726417) (lf 138549069316126)) (node (lf 10551681742394114621454) (lf 52232104534087) (lf 3162371) (lf 16643981379)) (node (lf 6862972516324592599178) (lf 14430134471) (lf 3342667) (lf 6862972516324592599178))) (node (node (lf 9597722763) (lf 12550824107) (lf 1876195) (lf 85772107743256)) (node (lf 118207768879239) (lf 7047028807) (lf 133605898215603) (lf 16241279011)) (node (lf 10805829777) (lf 14027448521) (lf 3375385) (lf 133055269191766)) (node (lf 63225878454323) (lf 2040009) (lf 3318163) (lf 63225878454323))) (node (node (lf 43432789794823) (lf 1135011022429913260) (lf 1908841) (lf 138548666662936)) (node (lf 50029859659795) (lf 58829979607051) (lf 136905641320661) (lf 16241770610)) (node (lf 1417379) (lf 120410953392339) (lf 3211559) (lf 16643981413)) (node (lf 8929061900174174208146) (lf 120960977551514) (lf 3285391) (lf 8929061900174174208146))) (node (node (lf 936836693155233928) (lf 811075) (lf 130307900137643) (lf 138548935098396)) (node (lf 120409073868939) (lf 6241755211) (lf 16712114409) (lf 113262180548666)) (node (lf 127005875364007) (lf 1745107) (lf 3440955) (lf 127005875364007)) (node (lf 30239992635415) (lf 139103053766813) (lf 3187075) (lf 30239992635415))))) (node (node (node (node (lf 1204359) (lf 12282388631) (lf 16980353181) (lf 3441021)) (node (lf 5570256915) (lf 1876169) (lf 1062978719843958954) (lf 102265185058846)) (node (lf 121506572230797) (lf 15906480331) (lf 1711436585662906428) (lf 126456320278586)) (node (lf 15637749927) (lf 1745045) (lf 3375425) (lf 15637749927))) (node (node (lf 13356032135) (lf 33539064487963) (lf 106993846205060452603936802) (lf 1179715)) (node (lf 47830433718279) (lf 127008023060679) (lf 1990771) (lf 12482723875)) (node (lf 88521357615247) (lf 12322848423038629232654) (lf 3285391) (lf 15369617486)) (node (lf 12684992653) (lf 16711868629) (lf 3359063) (lf 12684992653))) (node (node (lf 13624270987) (lf 4094124085) (lf 57731273482311) (lf 102264782405656)) (node (lf 118209782145159) (lf 13490512009) (lf 2007157) (lf 16912769148)) (node (lf 725166411895472272) (lf 941365585509941392) (lf 3408159) (lf 126458467762266)) (node (lf 92484965266054652776169490) (lf 1794139) (lf 3359079) (lf 92484965266054652776169490))) (node (node (lf 113810124972175) (lf 1499295) (lf 136904835915977) (lf 102265050841116)) (node (lf 85232590957988797898440714) (lf 129207314784459) (lf 139104933028053) (lf 113261912113206)) (node (lf 1482925) (lf 133605361377491) (lf 3309867) (lf 136354877866086)) (node (lf 7852204085) (lf 68725718605853) (lf 3359091) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 31339772813337) (lf 6376087639) (lf 3408255)) (node (lf 12013723795) (lf 125358554317000) (lf 7315742797) (lf 119857371365406)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 139104597410012) (lf 138550948364346)) (node (lf 1342130965958639626) (lf 52232641470535) (lf 3547567) (lf 1342130965958639626))) (node (node (lf 1006739467) (lf 1414163272303001626) (lf 1053968771944571042) (lf 1179749)) (node (lf 47832446984211) (lf 127007486173319) (lf 1666395641519816786) (lf 14362632278)) (node (lf 1318945) (lf 114363102445710) (lf 3449251) (lf 136353267253326)) (node (lf 96218744414351) (lf 1761433) (lf 3539287) (lf 96218744414351))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 10330428900450345598984) (lf 15638012041) (lf 68727329415253) (lf 13825851470)) (node (lf 811043) (lf 63228026200147) (lf 3178789) (lf 138553095848026)) (node (lf 133603213615283) (lf 12765570287955624935450) (lf 3506535) (lf 133603213615283))) (node (node (lf 113810124955783) (lf 4094107681) (lf 1925227) (lf 119857237147676)) (node (lf 120407060603027) (lf 120410416439435) (lf 9298276040562678857908) (lf 15369420854)) (node (lf 1368103) (lf 981902380739747986) (lf 3359031) (lf 138554169589866)) (node (lf 12685058227) (lf 14832853197) (lf 3252619) (lf 12685058227)))) (node (node (node (lf 2617368583) (lf 3825639449) (lf 6376054815) (lf 3539327)) (node (lf 86321931657363) (lf 56630687899719) (lf 130307900154029) (lf 128653464518686)) (node (lf 52229017165847) (lf 1695823) (lf 1139544861982818492) (lf 15435874371)) (node (lf 129205167055019) (lf 1540282755446358038) (lf 3293509) (lf 129205167055019))) (node (node (lf 2885902347) (lf 12685107371) (lf 860261) (lf 16241524850)) (node (lf 47832446984199) (lf 1035945575462789254) (lf 134706483716307) (lf 15436374118)) (node (lf 88521357631633) (lf 5436465225) (lf 3383707) (lf 15369683030)) (node (lf 1466419) (lf 2040021) (lf 3490139) (lf 1466419))) (node (node (lf 918828892453707914) (lf 139100905971869) (lf 127558852821158) (lf 128653061865496)) (node (lf 50029859676187) (lf 58829979639883) (lf 112434528969722038816768052) (lf 1876142)) (node (lf 1859747) (lf 63228026183699) (lf 3309861) (lf 15705350250)) (node (lf 133603213598867) (lf 120960977617098) (lf 3441003) (lf 133603213598867))) (node (node (lf 7674566190327676371080) (lf 581699) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 120407194820747) (lf 1053955576194228362) (lf 206716307144760) (lf 136351656640566)) (node (lf 127005338443943) (lf 6241820755) (lf 3522871) (lf 127005338443943)) (node (lf 1499191) (lf 121510733455517) (lf 3449251) (lf 1499191)))) (node (node (node (lf 4765048839) (lf 833265998702641304) (lf 1712289) (lf 1179683)) (node (lf 47830433718291) (lf 98530627489893313900199942) (lf 893033) (lf 1425443)) (node (lf 10551960966121102983190) (lf 43435743043599) (lf 3187075) (lf 16912449603)) (node (lf 8633913990596238000266) (lf 14430134423) (lf 3359055) (lf 8633913990596238000266))) (node (node (lf 10403029131) (lf 12550824091) (lf 1908965) (lf 86871619387416)) (node (lf 118208171532435) (lf 7047094345) (lf 134156727894226) (lf 16241680498)) (node (lf 88521223381137) (lf 114912858284177) (lf 3244315) (lf 136353804124246)) (node (lf 32439284424723) (lf 1646745) (lf 3514795) (lf 32439284424723))) (node (node (lf 1216014781350232070) (lf 1532087) (lf 8121032807) (lf 86871887822876)) (node (lf 32437673615371) (lf 99739700883462732043010058) (lf 136905641320629) (lf 16644423800)) (node (lf 1482915) (lf 133605092925651) (lf 3309863) (lf 16644874360)) (node (lf 8929061901273685835922) (lf 120410617757850) (lf 3375473) (lf 8929061901273685835922))) (node (node (lf 1812111379) (lf 630857) (lf 129207851638955) (lf 10603487262)) (node (lf 6862900449933387776138) (lf 6241787981) (lf 136905574121656) (lf 117660227125306)) (node (lf 127005338427527) (lf 14832804051) (lf 3473723) (lf 127005338427527)) (node (lf 1396146674501828646) (lf 16980353237) (lf 3219847) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde0a4814f0895 0xcb23bcc2c9051d 0x171a3bdc3310582 0x18342a245c78c1a) (w 0x47a3bfc5870efb 0xcec196478181c6 0x16323c2c0690f07 0x17dc2fa458d8a6a)) (q (w 0x17823c4c58b0f0f 0x11523c5c5f50bee 0xecc147478d885a 0x1e3e22f84f28767) (w 0x1e4629b860b0a35 0x13da3c9c60d0be1 0x84c2fac52f0bea 0x1e5e306860a8f2b))) (q (q (w 0x11243ccc5c70be1 0x15e23cdc45f0f1e 0x14c42e645798c1a 0x17c23cfc44f0f3b) (w 0x1e8628d87978f2e 0x1e4c2b747a38f1e 0x1e9617683d68f27 0xf5a3d3c18708d9)) (q (w 0xc0c3bc47a986ce 0xa3a3d5c32f0ef3 0x153219fc33b067e 0x185428d47ad8a6a) (w 0x146c29a86168f5f 0x92433747b18a9a 0x65c34347b384ea 0x38c09047b58d06)))) (q (q (q (w 0x1eae3d583308f6f 0x1ee60aa81d70021 0x15a23ddc341065d 0x7242a785698bfa) (w 0x93428241c982b2 0x7b40ec47bd89aa 0x6840d2851083db 0x1f062bc85868f7f)) (q (w 0x10843e1c37d0ef1 0x16523e2c3dd07b6 0xfac14085b90bde 0x1f1e0be84568b73) (w 0x423e4c4db0985 0x14dc30047cb8d5e 0x1f3e2f285a08f9b 0x15ca2d1c5bf0b45))) (q (q (w 0x1f342a2452f8a5e 0x180c30285888a8b 0x1f36207868e8ae7 0x1f4607780f10021) (w 0x16023e9c60d0b61 0x18142bd47d58a66 0x16da3ecc5470faf 0x1acc00847d58faa)) (q (w 0x1f6e3e986008d67 0x423eec6c70021 0x14b42cc46a98d52 0x1f862ac82810fbf) (w 0xca23f1c33d051d 0xfbc3f147e58556 0x1f9e308851a8fc7 0xa3c20183390841))))) (q (q (q (q (w 0xa3a3f4c3bf0772 0xf723f5c40307fe 0x1fbe1fc87ed85c2 0x1c8a1d9c3a90765) (w 0x1cca3f8c7450fd2 0x14423f9c411082a 0x5ac220844304b6 0xce414747f582d2)) (q (w 0x1a7420b87408fef 0x1a2c20b87208ff3 0x106420a868c8ff7 0x103c3a247fb8ff6) (w 0x18342b747fd8e6e 0x1ffe3c484f68adf 0x80c400c56f0b0d 0x20160db822e9007))) (q (q (w 0x143a403c5330ae9 0x1de4404c4410886 0x202e1f8842107ae 0x1524406c5f70b55) (w 0x169a408c399101f 0x20562f888138c1a 0x422a4c52f0a91 0x84c39f46a58d4a)) (q (w 0xfe414748178dd2 0x206e30286029033 0x1be2299c5330a95 0x152e37786e70fd2) (w 0x15aa40ec3f10fe1 0x149e2aa81cb0a4e 0x155639b86af02d9 0x15ae3b186c702d9)))) (q (q (q (w 0x14b60ac852d0ab1 0x156621e84430981 0x1302357c1970909 0x10b424146c789b6) (w 0x167e306859e903f 0x16a4410c6050b65 0x2096150832e9047 0x209e34184170da1)) (q (w 0x20a634984170e6d 0x10841948305051d 0x1b4440881229057 0xce441548118d06) (w 0x1b3c20c8682905b 0x1f363e6868c905f 0x1f3420b84130e65 0x20c617783d68f9b))) (q (q (w 0x20ce12582490cf9 0x20d638382490ce9 0x20de33182530dc1 0x20e634d84130e99) (w 0x1cba41dc45f0899 0x1cfa41ec69b0832 0x4241fc69b082e 0x1aac00848418d42)) (q (w 0x210e21286968d57 0x110c25f48458d32 0x35433a4847887a 0x1852424c7070d2a) (w 0x1ec409146158b7e 0x10fc22184fe9097 0x14c629885e2909b 0x213e0d081a90909)))))) (q (q (q (q (q (w 0x17c42e9c60d0ba5 0x214e157832e90a3 0x179a2f5c5f70bd5 0x123428448558c1a) (w 0x15ce2b9827490af 0x11cc42cc5d30c01 0x17a4302857090b7 0x217e40d85f290bb)) (q (w 0x8ba430c4f50a06 0x219613a88638f82 0x153c433c5fd0a39 0x13da434c1590006) (w 0x132434d486b8996 0x17a630285e890db 0x13da437c8550be1 0x179e2f385370be2))) (q (q (w 0xe44100879309ed 0x1a721c8c5e70966 0x147400145e790da 0xb0415b451d8a3e) (w 0x1e4e26484b28a3f 0x147e198851f0659 0x21b6125848d0a09 0x21c610882130cb5)) (q (w 0x92c13a87c10461 0x21d610986c890e7 0x140a43bc0f907b5 0x12342394879891a) (w 0x14d629a858290f7 0x10c243ec2130e5d 0x1802218c157087a 0x92c117487f8af2)))) (q (q (q (w 0x11402384889103 0x70426483909107 0x221622f84f88723 0x144a432c24910c9) (w 0x22262638887848a 0x12d2445c1c110c9 0xfd440c488d8382 0x13b2447c3d71033)) (q (w 0x20041004891870a 0xf6a449c2751003 0x17942ec489581f6 0x14540f9850e8bb3) (w 0x22660e0822e912f 0x175244dc48b0a1d 0x14d411645d58c0a 0x227e26384f6913b))) (q (q (w 0x1f8a450c4c90e61 0x1cc42047e387da 0xbb41ef48a380de 0xa841d2828e914b) (w 0xd9c1ef48a78746 0x22ae2fb85ca9153 0xa3a456c2ab0661 0xe0c14748af87de)) (q (w 0x22ce18582c91163 0xa3a45ac0730659 0xeac14748b7870a 0xab41d148b9874a) (w 0x22f61de828e9177 0xcc245fc2c3051d 0xdfc14748c180de 0x23160f7825a9187))))) (q (q (q (q (w 0x1422457c3ed115d 0xcf43fb485b90b6 0x1c9c2088744867b 0x14dc30085088fef) (w 0xc43385908a6f 0x6fc43448678502 0x10443a648c78372 0x56c00848c98e5e)) (q (w 0x1bac20886e682b7 0x192c208864e9197 0xa0c14483c4919b 0x1c8c2078720919f) (w 0x105439347f38fe6 0x1f840ac48d18e6e 0x234e16484208fc3 0x18a246ac3850a1d))) (q (q (w 0x1b4246bc62b082a 0x8ba46cc6cf082a 0x103c36948db8a6a 0x103c32748dd8da2) (w 0x10f421748df8c9a 0x238609e8620885f 0xf6c471c389097d 0xbb419448e586c6)) (q (w 0x23a61f8851291cf 0x562475c2c30745 0x11ec24c45278a4e 0x143c25f83070352) (w 0xc141ed48ed8a26 0x29408f48ef87be 0x114c21848f1882e 0x151e302854688a7)))) (q (q (q (w 0x1e5e28d879709ed 0x208430748f38992 0x23de28d83cb11eb 0x23e616982d910cd) (w 0xf6c1eb804b05ed 0x23ee129827485ef 0x12d23ffc7ff04e9 0x16c2115c4790456)) (q (w 0x23fe1e588fd8a6e 0x219a2a3c5470b65 0x113a2d9c3530696 0x184c28d490182e6) (w 0x1734482c5e51207 0x16f42af8901120f 0x106405980030a52 0xe6c05682d90532))) (q (q (w 0xc9400b84610b66 0x172c2d0844f0892 0x184c2fb85e50b56 0xb6414c84190c22) (w 0xee414742d385a6 0xedc45e4901877e 0xb5c06b83ce917b 0x242e06a811e9213)) (q (w 0xcb2486c2ab0745 0x13e2487c04b0086 0x124c24049118436 0x56248ac2e31227) (w 0x201c2d645578aae 0x188248bc201100f 0x17c44424919828a 0x24762a482009237))))))) (q (q (q (q (q (q (w 0x48a48fc45f0891 0x247a490c397101e 0x146c30885f70b96 0x91408786629247) (w 0x2496281850507ce 0x185628d86150b59 0x1ec43c049278732 0x24ae307851a9253)) (q (w 0x183a12ac2550cc5 0x146c307c6030c0a 0xa02497c503125b 0x9c22b45998b32) (w 0x24ce21184889263 0x24d614486d71171 0x126c3cd81a51265 0x1e6427c49338dae))) (q (q (w 0x1b643ccc45f0892 0x1b2a49cc875126f 0x18c310493b8496 0xd0431040638022) (w 0x24d415b8329127b 0x25062df85ac927f 0x1b2c305824b0a6d 0x14de34182630a36)) (q (w 0x183e28d860f0a11 0x1ee24a1c0b5124d 0x1384499419b8336 0xa64499c289098e) (w 0x108c49c49458d9e 0x1b3c14c8945097e 0x241c22449398db2 0x248e49186d8920f)))) (q (q (q (w 0x185c071824b11b5 0x2516133851b0d06 0x24cc25f84231245 0xedc36f82990822) (w 0x24fc36789350da2 0x241a499c6d90da6 0x117c0d284890846 0x138414486d70936)) (q (w 0x764005819c927f 0x8cc29a8616928f 0x21fc28449498a36 0x3f4365824f045e) (w 0x3440db80910022 0x130c35087d10cc6 0xf841fa83890dc2 0x122c49983df07ae))) (q (q (w 0x1f463d186d887eb 0x1f4243fc2630d05 0x18144954933898e 0x25361c284be9297) (w 0xfd61fa894f88f6 0x1e2e3c7878b0949 0x23ea4a8c6d908be 0x21d427c49538b1a)) (q (w 0x163c2bb49558be2 0x146c10086170aef 0x2566054821512af 0x12924adc24f0cc5) (w 0xccc194495d8666 0x122c49f89510522 0x137436f84c70db2 0x137449f86de92a3))))) (q (q (q (q (w 0x1b644a886cf0532 0x25464a286ca927f 0x130c0db895f83a6 0x24d436888dd127e) (w 0x94194493f8da6 0x258e49e8961865a 0x258c49c83b70dbd 0xfd449a86d1127e)) (q (w 0x1a0c131893a9273 0x185c07188da9277 0x764133851b0d06 0x91411a81ef0d96) (w 0x1b5c35087eb0a26 0x130c00388db836e 0x24d446e83f509c2 0x253c36989390dc2))) (q (q (w 0x24d6127822e87eb 0x253c1fa838307ad 0x24e6306895487eb 0x2532121c2430339) (w 0x1a0a1fac3f5085a 0x253e310893f80ce 0xade1948961056d 0x1a84196896100c5)) (q (w 0x1140cd819c80c7 0x146c209894e92ab 0x11242e685e50c26 0x108c1d686df08be) (w 0x1b6435089550912 0xeb43cd86de8b9b 0x130c26284c70846 0x258415b82910b9a)))) (q (q (q (w 0x173636c8329065a 0x253e36480a9124d 0x1b44321829912be 0x104436c83ad0782) (w 0x24e43054955836e 0x17c427c49398a36 0x146c4afc60b0c1a 0x24e622f893892c7)) (q (w 0x198c34181370219 0x18841f380d101c6 0x18042c18509045e 0x182c30b860d0b1e) (w 0x1b2c12e824b0a36 0x1b7c49c81cd03a6 0x1b6418981b712aa 0x173436784110dc2))) (q (q (w 0x124c187830d092e 0xfd436b828f060e 0x2943c049398916 0x163c36586830a9a) (w 0x253c30b825f04ce 0x4bc14c86430a36 0xeb421086d10782 0x1e8c36f454d8822)) (q (w 0x130c263854d129f 0x173436784111272 0x125c186830f060e 0x1b5c1fa828f0db2) (w 0x190c05289268b9b 0x12412149278782 0x17341eb86d28487 0xfd4147830f060e)))))) (q (q (q (q (q (w 0x4ec34145cd8dae 0x5e40cd89469273 0x11a422a8457004e 0x12240f8816d09de) (w 0x173421684bf098a 0xa3c1838493092e 0xfd636b86a107ea 0x178a2e6c37d051d)) (q (w 0x47a2f1c4a5120a 0x18541ca4905816a 0x23644aac299128f 0xc1c18682b70d9e) (w 0xeb43688349117a 0x259636c86d707ea 0x259e364821512c5 0x182c30685f11221))) (q (q (w 0x24641e249118a36 0xebc488864292d3 0x86c0a286429223 0x17c427c896b8c42) (w 0x1b3c208891092db 0xdac1b386d300c6 0x1642031c6d908be 0x10ac14085c10bfa)) (q (w 0x1e3c224833709a6 0x177c2f885cf094a 0x169c2d6860d0b7e 0x236414c845f072a) (w 0x18c36882b70d9e 0xc1c249830d0dc2 0x1b5434f86cd05f6 0xd24245846f094e)))) (q (q (q (w 0x1b644b286df07ea 0x164636b85cc80c7 0x5b2031c3f500c6 0xe0426f828f092e) (w 0x2c0ce84888b4f 0xa3c1b78307092e 0x11a40bc84568b5b 0x122412183dc8b9f)) (q (w 0xa3c183830f092e 0x2042121c42d06c6 0x4bc19680b500b2 0x108415986830522) (w 0x1c13184550d92 0x173c183830f061a 0xa3c1b785ad08d2 0x10b435083810b4e))) (q (q (w 0x1b4420783c700c6 0x169e36b83f5075a 0x2542d6c37d06dd 0x10b41e385a70982) (w 0x169e1fa83ad00c6 0xf7402482410339 0xc1c18784970912 0x169c3698363051e)) (q (w 0x10b41fa86d70d42 0x165414045a780c6 0x4417882b28b2b 0x122422a8457004e) (w 0x24460b081a508da 0x259622b80270565 0x1e9c22d496f88aa 0x131c49247a788aa))))) (q (q (q (q (w 0x25404586e10982 0x124c18783130126 0x122c36b828f06de 0xf1c031842d07ea) (w 0x15ee4a5857a924b 0xe741fa494b8462 0x18142d4839492e3 0xd2449286038c06)) (q (w 0x2374368829107ea 0x10b43d38971078e 0x18162d380630dae 0x244426088db0935) (w 0x181414483650702 0xf1c46e83f50d42 0x1b5c21687a712e2 0x24c2302c5a700c6))) (q (q (w 0x1240b1801108da 0x130424483dd09de 0x90c1838493061e 0x1b4c1b1836d051e) (w 0x1a842d387a70c0a 0x18c21683f50dae 0x90e125822c80c7 0x8ca1fac4db0a1d)) (q (w 0xada2d3c6cb01c6 0x1816147833d05c6 0x14da46dc8370a0d 0x108c224849d124e) (w 0x15341f083050902 0x17dc2e582990666 0x18c36c851b0c22 0x90c13186ca8a9b)))) (q (q (q (w 0xe6c05a81fd0d06 0x113c23081710b66 0x121421181890892 0xc8416882d90902) (w 0x16ac2e585a10a9a 0x163c2fb85e50b06 0x146c30b86110c26 0xbec36a869f0d9a)) (q (w 0xa6446c86c9051e 0x1b4436b86050d9e 0x90e36c8063075a 0x160e17383ef07ad) (w 0xa3c121858f8da6 0x100c1fa42438dae 0xa3c12185ab8dc2 0x1882121c0630dae))) (q (q (w 0xd0c31045b38286 0xc8421182d29223 0x17940db85a1098a 0x1a0c3658613128a) (w 0x99c12f854d0a36 0xa3c36a869f0d9a 0xa6446c824303ee 0x1b4436b86050d9e)) (q (w 0xa3c2c786d9075a 0x1b5c14785ab0dae 0x294321424380c6 0x15362cb828085a7) (w 0xebc49b821b0c85 0x1686209851a8b2f 0xca421182910b2d 0x165e17183390902)))))))) (q (q (q (q (q (q (q (w 0x16ae10a895f0b41 0x13ba2f2c423097d 0x184e25f84c503e2 0x108c36f821b126d) (w 0x249636b85010c26 0x5cc14087df0ac1 0x172c3c7844b09a6 0x184430685f70be2)) (q (w 0x1a0c2d585a10c16 0x117c36a869f0d9a 0x140430984230dbe 0x3144b345a18dae) (w 0xa5414e83a30b42 0x117c20889250522 0x190c2c786d90dbe 0x18c2cb86cf075e))) (q (q (w 0x1b7c36b828f05f6 0xa6448340c58486 0x117c20786050d9e 0x184c21186d90dbe) (w 0x1b4436b82430a02 0x1b5c147858f018a 0x8dc01e819c818b 0x12144278315065a)) (q (w 0x9d214ac2e30672 0x13ca2c7c21b026a 0xa5436784110f42 0x1fac2878515098e) (w 0x1b5c14780630d42 0x1b6412186df08be 0x223a121c0c50dc2 0x90c369429585ce)))) (q (q (q (w 0xa3c06286e1052a 0x95436540c58dae 0x16da121c0e301ae 0x1b5c45e42558b7e) (w 0x1b2a14ac0c50512 0x2d4100459790fe 0x16ae4a786d88b43 0x169a2dbc3850189)) (q (w 0x169e0db8189047a 0x8b22e5c3a50189 0x8f42d386cb1276 0x25422d3c1b70312) (w 0x17de4ac86c904be 0x1e9436983b90c86 0x172c36884c3036e 0x18c1c1850f0dc2))) (q (q (w 0x31414a86df0b6e 0x184614c89228c17 0x172c368860b0d9e 0x108c36c82950dbe) (w 0x165a14ac5b7097e 0x8ba2cbc0d701b2 0x59c0ec45cb8af6 0x24407f819d04ce)) (q (w 0x12141ef823d0092 0x182e3d282ed07ee 0x21923d0c3a511b1 0xe9446e47df826a) (w 0x130c14a87a10c16 0x31403186a10b6e 0x120402682f4818b 0xfb43d242958906))))) (q (q (q (q (w 0xffc28745b791ba 0xf323d0c4e10c17 0x36443fc51b11ea 0x241e1c1842091eb) (w 0xc82492c7eb0a1d 0x6840ce49318532 0x13f44b749378472 0x1454309893b875a)) (q (w 0x2534147830505c6 0x13449b84bf0dae 0x207c21684c50902 0x3163508063018a) (w 0x1ffa350c8150729 0x180446d49458436 0x35c1e685b10c1a 0x16c637086630822))) (q (q (w 0x10ba2c8c5910189 0x5540ee442f82ae 0x60e0a8818283bb 0x13b2275c44309d5) (w 0x55c21944ed8886 0x6760a9819c8867 0x6120cfc153033d 0x5540ef418582a2)) (q (w 0x76e0aa81da83bf 0x13ba0ecc15503b1 0x110424c44ef8886 0x11ae21f846a8933) (w 0x126a236c43f08d9 0x5540f6449b8882 0x183603588a283db 0x24da448c4431121)))) (q (q (q (w 0x52c0c748a382aa 0xb7e13c82de831f 0x1362232c43708c9 0x10ec26b44d98876) (w 0x72e0a681ca89af 0x5ca0e3c14d038d 0x9ec1ac41738292 0xd6e13d835a86b3)) (q (w 0x5d20c6c14b0319 0x9dc14f41758292 0x10a60a78428853f 0x10aa213c14f084d) (w 0x104c3c0442b829e 0x7260a681c88f03 0x20b247cc27911f1 0x209c40849378506))) (q (q (w 0x14a629480029023 0xa295c52b0005 0x148c00145218a42 0xe29280028a47) (w 0x562292c54f02b1 0x154c0ac454f8aa2 0xa062c9828082b3 0x150a28dc6170a35)) (q (w 0x17f42e045438b7e 0x154e2fe855a8aa3 0x14822adc5fd0ac5 0x17fc2a745218bfe) (w 0xa062ff82808a9f 0x562291c5ef0a45 0x17bc2ca41598bde 0xe2ee80028ac7)))))) (q (q (q (q (q (w 0x1532294c5bd0a51 0x16142b0454d8b7a 0x14ae2c2852a8ac3 0x420a8c1510021) (w 0x55c008415f82be 0x54e0a9801082af 0x420aac1550021 0x1a04008415d82ba)) (q (w 0x164e35b80108b0b 0x422cac6bf0021 0x1aec00845bd8d86 0x26004816c8023) (w 0x5b2006c00d02d9 0x9f4214400f801e 0x109e13e842682db 0x5b2214c27d0855))) (q (q (w 0x10d4213416d886a 0x10a621a8428884f 0x2412215c43d0865 0x105c4a14433882e) (w 0x170614589368b7f 0xa640628349128d 0x237436886050d9e 0x164414486d90dae)) (q (w 0x1b842bd85a68bbb 0x12ec25e89250906 0x12f606280630dae 0x198c2bdc59710fd) (w 0x1b222d3c3e1080a 0x5bc10582150412 0x1e1c22f844b09f2 0x1b7c32187e71156)))) (q (q (q (w 0x1b641d683af073e 0x12f406284c10846 0x131c1d685aa897b 0x183419644bd897a) (w 0x1b3c341833905c6 0xca22d5c4110826 0x16ac25e45ef8522 0x17742c880c506d6)) (q (w 0x46419344bd8da6 0x20343e783d10736 0x24ac3f389031042 0x1776350878e8b57) (w 0x6740d189110629 0xfbc1ee80490482 0x18c25e82e7090a 0x6040ec41a38b22))) (q (q (w 0xac40ce845b02ce 0x2540aa823d06de 0x25a41ce87a6862b 0x108418a84c11276) (w 0xb8c1818289009a 0x207c2e682e7060a 0x10b424086d7018a 0xdba0d1c1a300c6)) (q (w 0xc5604a81550562 0x1b8225ec2d71261 0x1294245848d124a 0x68c36d86d708be) (w 0x12f625e86ce8b23 0x12fa2e6c0d91269 0xe142fec1a3085e 0x13d22ffc6d7051e))))) (q (q (q (q (w 0xdf42ff461784da 0x5522ffc6d7051e 0x23c2340c00d0012 0x4e4321868301c6) (w 0x1642350c12f0282 0x101421085918666 0x14c43eb85cd0cc6 0x198a35bc9031256)) (q (w 0x1e4448d46bb8b66 0x1b3a361c2150d7f 0xa2436b8411105a 0x1b0c364482d8da6) (w 0xc3421046c383a6 0x1b842018925120b 0x20b436186cb0d6e 0x1b5c1ce83af0c86))) (q (q (w 0x2541b781b70da6 0x238434146b78512 0x1b8248dc4130d87 0x198c47d8275110e) (w 0x255c05186830272 0x163409786c910ea 0xcac36748878a36 0xf4402c82d105ae)) (q (w 0x9d2498c0e30242 0x198c10d89358492 0x1b2c49886830272 0x9542c6888703a6) (w 0x6dc3d7851b0a66 0x1074321891b025e 0x1adc1ce83af083e 0x10bc260809506de)))) (q (q (q (w 0x17fc14481a30db6 0x17f41a486d90da6 0x221e10d88fa8d6f 0x12f235bc6b70dbd) (w 0x1a8421083330672 0x1f5c2e68663080a 0x1ebc49587cf0a66 0x25426044bd9206)) (q (w 0x17f41d686a186de 0x17fc144842f0d6e 0x1e1c27945fd8346 0x117c28386b78c0e) (w 0xf842028663049e 0x104436747cf8dc2 0x1f42498c3390fa2 0x246e21086d31236))) (q (q (w 0x1b5c30984031262 0x68c2ff8289085e 0x1b4c2fe86df098e 0x83c14b87e0926f) (w 0xe5c4ab83990696 0x25040e986c90152 0x190c25e87af0d96 0xeb41e086d111ba)) (q (w 0x1b3436a84c5036e 0xbec36c842f0d3e 0x68c36d86d30bfe 0x17f449b84db0dc2) (w 0x10144ad8506841f 0x1e442c3429787c2 0x1a0c47d8413097b 0x1b7c131825f10ea))))))) (q (q (q (q (q (q (w 0x24de36b87eb0dc2 0x198c49b87cf0d95 0x1b4c36b84050fd6 0x1f3e36c86df098e) (w 0x1a0a49bc22908ed 0x1f3c33182630262 0x1b7c498891b080a 0x17fc36985fd098e)) (q (w 0x23741ce882c8f9f 0x1b8414b86010f22 0x246c36b841d0fd6 0x1b7c49887cf0d96) (w 0x83c26386d30bfe 0x99c36442978bfa 0x2942fec0a90d06 0x1ebc4a087cf872e))) (q (q (w 0x1b4446e882d8c86 0xd2414b83ad0782 0x14a42b6420f841e 0x4ec4a28642852f) (w 0x91411d810501fe 0x1b5c36f86130a2a 0x12fc26384c50122 0x2204365456d825e)) (q (w 0x14cc478868301f2 0x190c49587af0fae 0xf0437086d111b2 0x4bc2b684db075a) (w 0xb8418383030842 0xf5c06881b705d2 0x10bc47784bf098a 0xf722b6c3ef0512)))) (q (q (q (w 0x246e1f78303047e 0x1a0c05a8917072d 0x108443a83c50276 0x6dc0e986c91236) (w 0xd242ff83ef0512 0x1b7c10783670da2 0x1b3c14c85dc922f 0xe5a2eec6d90672)) (q (w 0x2d440ac4f7102a 0x1a0c12f86c910ea 0x177421083c50276 0x10bc48b84c1098e) (w 0x1b441a483ef0512 0x68c2ff856d06ce 0x1fb22eec6df041e 0x177441388d901f2))) (q (q (w 0x17fc2b6836707de 0x8ba2eec20f0346 0x245e12487ed81aa 0x4ec0a086830cc6) (w 0x16440db8421078a 0xfbc144842f0982 0x1f5c3c885df0dbe 0xd9c2ee86cb1256)) (q (w 0x83c0d185ff0ada 0x164636f89330db2 0xce4210813b0789 0xa242c8882711b2) (w 0x17fc2b6836707de 0x1b3a2c8c20f0346 0xcaa2eec33912aa 0x1b3c34182e10c1a))))) (q (q (q (q (w 0xe5c1488299014a 0x17762ee8615072a 0xce430ac8e10841 0x190c2ee882711b2) (w 0xdb436885910782 0x1b642b6834906ce 0x17fc10783ef0346 0x15b617082b6841f)) (q (w 0x13122c8c37f11c5 0xf3a2eec4c10702 0xb5c3d782550b2e 0x240c2ec887a8bff) (w 0x246e090868291c7 0xca4498c04705f1 0x6a424c4933865e 0x182c4a1c5131277))) (q (q (w 0x1b7c2fb86e10c17 0xee445e86d10c86 0x1b5c1478383074a 0x17de26181b70346) (w 0x1b82471c8e30db5 0xf5c16888e311da 0xa3c1c185f70da6 0xe1421181a30dae)) (q (w 0xa3c4a686d7051e 0x1b5c147837d0dae 0x4a609483da8bef 0x23b61b1835f11b9) (w 0x198c36588750fbd 0x98c13381b701a2 0x1b7c26183db01da 0xe1446e88270c86)))) (q (q (q (w 0x23b41d283b9117a 0x1b5c14783830bee 0x14243ed83ce8bef 0x1f7e12783e701b2) (w 0x21d614d829310cd 0x1792476c93d0841 0xf4423985e58692 0x18041298508928b)) (q (w 0x23f4484494d8fa6 0x1404331883707ce 0x242621184c491fb 0xd0c4a7c1430841) (w 0x198c3108951880a 0x98c47e868292ab 0xb5c08087df0d96 0x1b6c24685f712aa))) (q (q (w 0x151409048fd8346 0x1b2c12781310a12 0x14dc2df86c904be 0xa444aa83e70b2e) (w 0xcb419486d100b2 0xf3a29bc3390fca 0x25541f38597129a 0x23f4367853705a2)) (q (w 0x1b6c24685f7041e 0x1f9436745378346 0x1ea2a2c2d105ae 0xd2426148fd80a6) (w 0x10824aac1b7129b 0xa241e289111232 0x14dc37085f70806 0x25663d8811e9233)))))) (q (q (q (q (q (w 0x1b0c09780a50486 0xc3421083c10c86 0x246426d83f50a26 0x14dc37084030da2) (w 0x8543cb49198bee 0x257e48885f692b7 0x2741bb846310cd 0xf4427d805b002a)) (q (w 0x1e1c090811f079e 0x161c2c5877d0fa6 0x131c122824304ea 0x1b5436b89250a2a) (w 0x100c17d869f0d9a 0x86c2fb85370dc2 0x1f4c2e9894492cf 0x91428682750b0e))) (q (q (w 0xd24484450d8916 0x8bc1e88473036e 0x161c2bc87d30ba6 0x2516365824904ea) (w 0xcbc3be80590241 0x1b3c13a82ab0b0e 0x14544b382450486 0x86c210812f0a8a)) (q (w 0x1b7c0d186db041e 0x100c4af83af0c86 0x246429b86e10bee 0x1b2412f89448487) (w 0x143428984c712b6 0x122c2d9866301ae 0x108409785450486 0x1b7c36d820f0436)))) (q (q (q (w 0x100c4af83af0c86 0x246429b86e10bee 0x257c21086c30346 0x14dc37085f70806) (w 0x183a121c919075a 0x25a2286c6db091a 0xfbc21085378512 0x17dc12186d312be)) (q (w 0x176c4a986628a8b 0x183e097887b0b66 0x246606080c71081 0x1b8430984230c1d) (w 0x1ffa307c6db0dae 0x14544a2c4c7048a 0xc1c307892512b7 0x190c1eb821b05a2))) (q (q (w 0x4bc2a283af06ce 0xa240d186d70842 0x17dc12186d307de 0x1b2a0d1c95f0dbe) (w 0x9d4331824b01e6 0x3b4341454591f6 0x183e09a81330cc6 0xf6a2a2c21b0a8a)) (q (w 0x257e1cb80d10692 0x238434180a511e2 0x4bc3d785331282 0xf0432183ef0842) (w 0xc0c1eb49679222 0x25ce3d888f092e3 0x68c1d689670da1 0x68e2fb82430da6))))) (q (q (q (q (w 0x2fc121c36b0745 0xce4155832f0c1a 0x104420986cf0d06 0x23624b3c6d311ba) (w 0xc0c19c83d706ce 0xdb4306497587de 0x2364170832d07ae 0xac41d14977904e)) (q (w 0x3d442080c312f3 0xf5c17482e1105e 0x25d44bb836711de 0x17dc0d1896707de) (w 0x24b428341a3841e 0x17de2c68274841f 0xf323edc7db0799 0x2a440a45978b2e))) (q (q (w 0x259e36b88b0902b 0x23fe24682d711fd 0x9d22bdc3510af5 0x1f6c2834975897a) (w 0xf323edc24f01b2 0x25de28385cd095a 0x14cc090831f0729 0x20841e887af1282)) (q (w 0x69424d497b9256 0x12044bfc48912fb 0x260e47d86ba9303 0x5142c688870c85) (w 0x94c28386210c12 0x221e09784c907ce 0x8c0a846bb8d76 0x261e10d88f2930b)))) (q (q (q (w 0x1474191803107a1 0x27c053852511f2 0x24f41cb84630d9e 0x168c4a084cd094a) (w 0x1ebc3cb85df1042 0x1b3436a87911256 0x86c19983510d3e 0x261c370850f0916)) (q (w 0xe144b383750842 0xe9436883b90c86 0x68c36e86d7051e 0x85440a493d8dbe) (w 0x161c40987ce902b 0x86c289824504ea 0x198c09788870dc2 0x190c49e83510b66))) (q (q (w 0xe941dc83850da2 0x1b7c4b386d7051e 0x23e23e7c1a30dba 0x222427b48878526) (w 0x204c2c685f104ea 0x214443d45af8b5e 0x214626484250f1e 0x21022a2c4bd0a89)) (q (w 0xf561ea890f12c2 0x23a4122860f12e9 0xf6c10d85450dc2 0xee41c286430a8b) (w 0xa3c3e786d306fa 0x183e36f89670dae 0x11ca3e7c8ed11b1 0x13242e986e11136))))))))) (q (q (q (q (q (q (q (q (w 0x9d43ff84ab0b0e 0x4bc10d824910ca 0x68c36e86df0f9e 0x1b6c365866305a2) (w 0x190c06880f901da 0x23641eb83db0b6e 0xee41c288dd104e 0xa3c30783a506fa)) (q (w 0x1f6a2dbc9670dae 0x12443f0460f87ce 0x86c12587fe8f9f 0x21061a886d08fb7) (w 0x139c44dc9430a1d 0x23b6176898089cf 0x24f61f380d912ed 0x1b5c14783b70b6d))) (q (q (w 0x16c2488c9111287 0x198c28084c907ce 0x259e06b897a8b63 0x190a4bbc1f309d9) (w 0x1b444bdc3af130e 0x10822d3c5a706a2 0x1b744a185a71222 0x14522d3c6df0346)) (q (w 0x2412488c50f12ee 0xa2448889430806 0x1b844a184030346 0x23da2d3c6d30b4e) (w 0x13342ab48f785ae 0x1024205828e920b 0x34402c812c8817 0x26061a483ca92ef)))) (q (q (q (w 0x244446ac38311a9 0x26262168612930f 0x12fa4c5c42d0901 0x11524c6c4e106be) (w 0x1da4c7c4af0846 0xbf423940778612 0x14b42e842fd8602 0x262414280c48603)) (q (w 0x132443c40c58dae 0x174607888a88613 0x18c0d282830935 0x18e216898b0912) (w 0x26461ee80490911 0xb1422b499385e6 0xc1414a499588b6 0xdc24cbc42d1316))) (q (q (w 0x160c4ccc3dd0126 0x266e14483ef05ce 0x1b5c2a289010c85 0x93c107499d8dbe) (w 0x13241f083f30cc6 0x11744c7420f8dbe 0x1f441ca84f30522 0x1f9c40685eb0f0e)) (q (w 0x13ac107899d0692 0x1b444cd85b7050a 0x1b7c37086dd0992 0x234c2d985a6841f) (w 0x132430786630b66 0x1b4436983510dc2 0x89c28345b78dbe 0x208440d84b3079a))))) (q (q (q (q (w 0xf843f3892b0bd6 0x83c36983510b6e 0x1b8436e84c90da2 0x1324436420f8dbe) (w 0x24ac40d86df0dba 0x1b2c370820f0db6 0x92c4b58274841f 0x11522dbc6df025e)) (q (w 0x344402460f8522 0x13d2402c3db0986 0x16dc469486d893e 0x16de0d1851b0b1a) (w 0x1f3a308c6110db1 0x142428384d509a6 0x93c495881b12d7 0x16dc1f083f30cc6))) (q (q (w 0x1b7c34f86cd0daa 0x68c15c86cb0dc2 0xb444c045b7841e 0x267603180c51303) (w 0xa5424587bd0a59 0x184421184290b8a 0x1a7c36a846f133a 0x1b4437086df062e)) (q (w 0x68c14184a70d96 0x20842db86d3041e 0xf3a4cfc92b1036 0x143416b848d126e) (w 0x1b2c370899f0db6 0x175441085b70da6 0x2c1b7450d9256 0x18c062893785ea)))) (q (q (q (w 0xc5c23784290c22 0xa0c25386d10dbe 0xf8c2a685c3050a 0x14341f286cd0daa) (w 0xae42db86d30dc2 0x155a031c20f0346 0x18c36d848d0f7a 0x206c36586df0d3e)) (q (w 0x1b541f1854d1256 0x1b8428683e50d9a 0x68c15c85b70da6 0x16cc2d84063841e) (w 0x31636883510dbe 0x10841e28141106d 0xf7407d8370841f 0x1414107830307ae))) (q (q (w 0xfbc4cd86db091a 0x1b7c37086dd0992 0xf12107c9430512 0x1b4c2d380c51272) (w 0x1b844a18289041e 0x1b74495881b00c6 0xf841f988da80c7 0x263c1a48544818b)) (q (w 0xb0c16687d10c86 0x13243f385eb077e 0x24ac40d80c5041f 0x1b74062c6e10992) (w 0x143635d86de86e3 0x140c36d848b0529 0x143446983e10612 0x1b4c1a884af0846)))))) (q (q (q (q (q (w 0xa0c14284eb06e2 0x17ac368831700c6 0x1324495881b0fce 0x18e36f86e10dba) (w 0x163436f821b1305 0xefc321812f0a36 0x18c0d186e111a6 0x198c41b858e86e3)) (q (w 0x163436f83bf0c86 0x18c0d1850d8a36 0x5b22a2c37107e6 0xb5c29288e30aa2) (w 0x135436c899d0db6 0x86c27c879708be 0x1a7c36a83bf0c86 0x1f9c3c386e10dbe))) (q (q (w 0x68c253892b1042 0x1b4c031837107c2 0x124425240638a8a 0x25ec0314371866a) (w 0x124636f86e10dba 0x18c24883ab0345 0xf6c1a484b280c7 0x151621384ae8923)) (q (w 0x163e18682891221 0x169e46984211286 0x1b422cbc8210b2d 0x198c369857b0756) (w 0xf843f5840707e2 0x1b7403186d70b4e 0x1e5c2a689048af7 0x25b410d846310d6)))) (q (q (q (w 0x1e4434f86cd0daa 0xebc32187e70f0e 0x169c29b89428b4f 0x1b7c36e894305f6) (w 0x91447445378af6 0x86c3cb8275098e 0x25ca2d8c51b0b1a 0x16bc36180a512be)) (q (w 0x190c031812f0436 0x1b7c2bd8537077e 0x259c36145af8da2 0x1b4c1a885b30cc6) (w 0x4bc36e86d10b5e 0x14de29b83ab0af6 0xd3c1ab80a111f1 0x35c1e683cf023e))) (q (q (w 0x4f40a286830c86 0x1884097869f0daa 0x1b4c3d7853304aa 0x101c1f882b90cc6) (w 0x15ec29b83e10fd6 0x28636e80630dae 0xb4e1df82d3072d 0x854053856102e5)) (q (w 0x13e422683990b8a 0x184422f82990852 0x1b7c237878d0db2 0x22ac40680a1094e) (w 0x1b6a214c7e70f0e 0x1b4432184290bfe 0xeac1df82c3059a 0x1b4c203866307c2))))) (q (q (q (q (w 0x2840d188d307e2 0x222413a442980c6 0x163410d85378f2e 0x1b7c1df86430a36) (w 0x4bc03180a10346 0x18e214841d0852 0xa3a050c52d0bd9 0x25f21fbc3fb07ee)) (q (w 0xfee2408489061e 0x5660ac8565031d 0x115c22a80270305 0xd54056839a8853) (w 0xec41d3828e8ac3 0xec62338454874f 0x15ee22a82c312dd 0xeee1e183bb051d))) (q (q (w 0x14521e1c99907ad 0xa3a2d7c495109e 0x92c13a45b78926 0x184607783da8bff) (w 0x63234fc2e71225 0x12ba2adc5250ab6 0x23ba35dc7e70bd6 0x47c1cb80d10692)) (q (w 0x4bc30a8683014a 0xedc1e187790842 0x14cc1e0864307de 0x1b5c45e87af1282) (w 0x18c1d686d10da6 0x1b2e22e84548c2b 0x1b5614282891285 0x1b441a883c11059)))) (q (q (q (w 0x1b7403187bd875a 0x15cc28346158c2a 0x20b61b684c48ae7 0x762427c1a90a25) (w 0xc1c1eb486b847e 0xc2c1474889861e 0x108c3ce844891b7 0x2416128852c91c7)) (q (w 0x68a350c6a1097d 0x18e0318615077a 0x24f22f7c2d10bdd 0x17bc1e54615849e) (w 0x244e40987d3072a 0x23b41fd82890785 0x1e941be83c29273 0x257e1558454927b))) (q (q (w 0xade19482c3056d 0x6724b3c37d0f49 0x183448d496d846e 0xb841e1460d80b2) (w 0x25ce171828e9237 0x1e924bec1a50339 0xa3a1c0c3890702 0xa2448d438989ce)) (q (w 0x24e6176893889cf 0x260e14784931221 0x1224022c0450659 0xe0c4b3498f85e2) (w 0x2666151832892cf 0x1e941ee809307a9 0xb343d343d585da 0x267e2648506933b))))))) (q (q (q (q (q (q (w 0x13d2140c2810b35 0x2d4091459b83f2 0x268e1b2828e9343 0x251a4d2c3051161) (w 0x28426b49478522 0x269e178832c8143 0x3ee1b680fb07bd 0xca23c1c2e30f05)) (q (w 0x24c419749a985c6 0x1e02498c2ab0fca 0xa8449949ab816a 0x131c26149ad8506) (w 0x230e18288c2935f 0xcc215fc2bf0891 0x70444949b1855e 0x26d60c584789367))) (q (q (w 0x1152308c36d0c21 0xa8c1d8499d933a 0x48407a86828763 0x3d602c80d10c1a) (w 0x24ea306c30d051d 0x26de289850f061a 0xe5a07ac7b101e9 0x21041e847b186a2)) (q (w 0xcb419782d10556 0xcbc1a889469083 0x26e61a88394928f 0x1a0c4ddc0a51095) (w 0x13243e849bd8da2 0x1a0c09989bc937f 0x190c197805900ce 0x250c48088b90586)))) (q (q (q (w 0x1b3c36a833d12a2 0x1ffa4dec6d700c6 0xaac3e849c18992 0x1b7436f83c50992) (w 0xcf419782c30346 0x18c36786d70daa 0xeb449386d08fa3 0xcf419782910fa2)) (q (w 0x1b5c03186cf0daa 0x2941a889208fa3 0xeb44bd86de9243 0x25ee49086d1124f) (w 0x68c1d589bb0da1 0x1f4402c897b0dba 0x20423e8c6430da6 0x1b4419480a50522))) (q (q (w 0x1b5c45e83ad05c2 0x208c1cd48118d06 0x26f4310497b8796 0xaac4df86de9377) (w 0x26f603186cf075a 0xd444dc85970b51 0x170414889bd0da2 0x1b5419e8421081a)) (q (w 0xf9c36b80630d9e 0x26ec33186e10da6 0x16a649386e08b2f 0x18844a387d1127d) (w 0x141c26486df0782 0xd444898601106e 0x1b5419e85a90da2 0xf9c36b80630d9e))))) (q (q (q (q (w 0x26ec33186e10da6 0x3122cbc597025e 0x250c45e86df09d6 0x129c36b86d507de) (w 0x238440840c58b2e 0xb84321832d00b2 0x1b5419e88bd0782 0x4bc36b80630d9e)) (q (w 0x1b5414189688b53 0x1f4410789428fa3 0x10842d486df09d6 0x1b3c36a833d018a) (w 0x249c25386d700c6 0x1432062c6e10b2e 0x1b740d189bb077a 0xfbc1e140c5818a))) (q (q (w 0x1b0a107c8bd075a 0x1fac4c144eb9242 0x108409784ea8a1b 0xeac36883bf0c86) (w 0xcf4161832f00b2 0x1b5c03186cf0daa 0xe5c16985fc89d7 0xf841e585b5101a)) (q (w 0xca41a882d109d6 0xefc16186d10c86 0x1b5419e850d0756 0x31436b80630d9e) (w 0x248a169c6dd0f7a 0x210414886d9084a 0x1b3c36a833d065e 0xf12275c6d700c6)))) (q (q (q (w 0xbec36f813b0b4e 0x3143f584211286 0x1b3c36b86d5067a 0x164275459780c6) (w 0x165c34180d70242 0x108409785b30cc6 0x1b3c36a833d0fd6 0x1eb406286d700c6)) (q (w 0x1b7c3d782550a36 0xb0c49944eb8f7a 0xb4c36d84eb0506 0x18c36786d5067a) (w 0xb4e36e86d30dae 0x190c1de821b0dbd 0x117c4b181a3077e 0xcf4499878d0db2))) (q (q (w 0x1b5c03186cf0daa 0x1b7c16182cd0506 0xb4e16981a3077a 0x59c0d484ed11d1) (w 0xfc445e89110932 0xe7407a832a89d7 0xb843f783c307ae 0xf54210812f09d6)) (q (w 0xcf406282d307e2 0x18c36786d70daa 0x108409785b081eb 0xefc32183bd0dbe) (w 0xb4c1f880f50346 0x1b3c36b86d5067a 0x1faa031c0c500c6 0x22f2062c421077a)))))) (q (q (q (q (q (w 0x3641e640f58672 0xf5621687a685a7 0x1bda074c0e90d49 0x10b424444eb8436) (w 0x165e127850889db 0x22ec156837d0f55 0x16a623187ce8b4f 0x9d2074c0eb01d1)) (q (w 0x141a2d8c21904a2 0x16ce128827503ce 0x17f62028401051d 0x198e123821704e9) (w 0x1a92361c2e30f09 0x1b56377800f001a 0x1b5236cc0910985 0xdf425f46d58012))) (q (q (w 0x9a436446db870a 0x1ef621686da8f0b 0x144a3e7c06d0661 0x129c22947d183de) (w 0x2046176893c88a7 0x21061ee809307ad 0xe52039c073065d 0x1b52411c3d11046)) (q (w 0xd0421046d58dde 0x262c216897e9227 0x248e166828e9243 0x249e21687bd0af6) (w 0x24fe0e784df0981 0xa3a2f2c5e510f5 0x93c32f49478546 0x25fe40c83da92d3)))) (q (q (q (w 0x12c24c1c16f08b5 0xc344c749bb8382 0x5840c281b4937b 0xe0c1ed418584b6) (w 0x84444949bf851e 0xdfc46d48938492 0x236e16083df07ba 0x131425f81f103b1)) (q (w 0x1f0e3e1832e9387 0x924108880304e9 0xe8c16182b49007 0x27161b384c4856b) (w 0xd9c25f81f10989 0x271c0ec84c4938f 0x23bc4df49c786ce 0x116c0c38182937f))) (q (q (w 0x4d440149c988aa 0x272e1be88ba9007 0x25f6244897d0901 0x26fa4e6c2cd08b1) (w 0x236c19649cf91d6 0x109425748db8662 0x9dc140829e93a3 0xa7e0e081fe8503)) (q (w 0x10f421f895f0ea5 0x22b43e1890c92bf 0xe743d547c38556 0x10d443449d386fa) (w 0x92c35449d584fa 0x8c012845a8d53 0xe8c15389be804b 0x1400580c8937f))))) (q (q (q (q (w 0x275e42f85048193 0x9360dc824d0459 0x4b4210810700f5 0x2732083c34100ce) (w 0x3d406249cd8546 0x1d2c264874e93b3 0x277607a842093b7 0x1f32449c1c11125)) (q (w 0x12c246ec8dd04d2 0xe9c35049df884a 0x1224289844107a6 0x130411e82350906) (w 0x13fa11ac4db097e 0x7640f6816b1246 0x12fc04a82351247 0x76211ac4db0982))) (q (q (w 0xc140f784870472 0x8e6249850f0a22 0x25411c86db0469 0x8d626d84c1097e) (w 0x87c11cc1610935 0xeec14782cd09fe 0x8f449f84830882 0x12fc04a82351246)) (q (w 0x1222243c6db0982 0xaca491c483060e 0x6644c789c9073a 0x16fc31149e1800a) (w 0xac4148861d0c56 0x116c012802100f2 0x674134815302fe 0x25411e81d902ce)))) (q (q (q (w 0xc34189846b13c2 0x8f40ec81630506 0x11aa4f0c0951246 0x6741ce81ad08b6) (w 0x120417382eb0d42 0x58c0b384ff13c2 0x248c11e81d903da 0x12fc04a84870506)) (q (w 0xe5a0f6c6db0982 0xfbc1ee423d816a 0x227428d446b85ce 0x14a42b344878496) (w 0x242ca489d831a 0x16124f0c75b001a 0x3c3498009001a 0x275c27a49e38d26))) (q (q (w 0x2796216845a93af 0x227a4f3c42d08ad 0xdfc1b7489f8f0e 0x1444187849893d3) (w 0x213c28749eb8a26 0x64424a8482909f 0x14b42e2816c93db 0x27c616b832093df)) (q (w 0xa3a4f9c36b0569 0xc1c45c436186c2 0x27de42a84b293eb 0x18da450c8a10e59) (w 0x14424fcc63b0992 0x131c4a649fb89b6 0xa0c142840c929b 0xd0c1a2828e93fb)))))))) (q (q (q (q (q (q (q (w 0x27fe0d289e2868b 0x280617980f107b9 0x1452501c3a30ff5 0x12c07f4a058fd6) (w 0x282616b83ce940f 0x178a079c0f307b5 0x95c28945e3891a 0x2541d385ac9417)) (q (w 0x16b623d83070982 0x1e32506c2650d05 0x18fa166c2cd0586 0x1a143cb8215075e) (w 0xbac208858503aa 0x124c34f898b0d1e 0x1ef4349869b0c26 0x10b426284bf098e))) (q (q (w 0x764005897c941f 0x66c4f1817902ee 0x10b425f84c509be 0x28460bb868282f3) (w 0x284422b4a1393c6 0x10b426f89e308d2 0x262c21689bc9423 0x173c4f149bd85e2)) (q (w 0x26f44908235039a 0x130404a858505e2 0x26f6157842d1422 0x262c2c282e31345) (w 0x1a4c4de81a5032a 0x16124d1c2a3055e 0x248c178828f06ca 0x10b434989a30912)))) (q (q (q (w 0x115a1b2c2a3055e 0x5e44f189a388d2 0x248c171898b092e 0x12fc26e84df051e) (w 0xabc216869306ca 0x180c28141798546 0x1f34087865f07ce 0x1a341b680930d1e)) (q (w 0x263c2c243658692 0x13bc0f98364892f 0xdb404586a1098e 0x124c34e8613092e) (w 0x122c1878313061a 0x1a4c14482e31316 0x6643414365885a 0x197a301c489092f))) (q (q (w 0x1f7c0d581a9021e 0x263e34e848b0936 0x5840c8846d0851 0xd943de828e937b) (w 0xaac15782a302f2 0xbd20bcc2910d26 0x5e434583c7141e 0xabc4df868e855f)) (q (w 0x6740bb89950566 0x5e4216869313c6 0xb144de42af809a 0xabc0b081910852) (w 0x7440ea8091011e 0xabe2168007012a 0xb160b082650339 0x1a8427181d908da))))) (q (q (q (q (w 0xbd414483150c26 0xaa4158896f0d26 0x5e402682af0b0a 0x43c4b44315885a) (w 0x278c0c8868286cb 0x13940ec82c512d3 0xb9c1478363097e 0xabc2c282a9062a)) (q (w 0xabe026842d0d26 0xabe15782230f69 0xb16159800706dd 0xc56158836b0b09) (w 0x26f614782e70589 0xaa414a836d0b09 0x177418a89bd0506 0x11f402682af098a))) (q (q (w 0xabe0bc842d0d26 0x283e1b682f30b09 0x12545094937926e 0x12fc262861303e2) (w 0xa9c1548995126e 0x120c0bc8693050a 0x284621682af1246 0x24404789bf0565)) (q (w 0x58423649bf800e 0x1614158849b12de 0xd8c25f84e1137e 0x1774241817905e6) (w 0xabc4918a11051e 0x10a24dfc42d0d26 0x263c343826103a6 0x17742c8848308da)))) (q (q (q (w 0x10b43498923051e 0x263425f838b0472 0x1402582b306be 0x26fc34782f50822) (w 0x120c4918a11051e 0x10b434982d1055e 0x248211cc1790d16 0xabe2168289131a)) (q (w 0xbd621682390c05 0xc5415785b70c25 0x8e44c5842d0d26 0xb142498612855f) (w 0xabc3de842d051e 0x262c0bc869305ea 0x138424d42f58472 0xd7e1448363097e))) (q (q (w 0xc3403cc0790c39 0x841af828f0626 0x5e434982b3004a 0x8e4244898b034a) (w 0xaba010c2f5085a 0xbd401088a90092 0xb0c21682390912 0xaa449b89208043)) (q (w 0x8426e81790506 0x262c23489fe804b 0xa3c4de896f1246 0x10b43498315004a) (w 0x8426f84dd02f2 0x5dc0cd819c804b 0x278c2348457004e 0x161211cc021085a)))))) (q (q (q (q (q (w 0x115c214802703aa 0xace1d682b2855f 0xacc0038a0d03b1 0xa3c49182390326) (w 0x137c26e81790d26 0x64e21684c50042 0x140c28283e106c9 0x122c0d581a90c02)) (q (w 0xabc0c884830f22 0x120a157c42d02c2 0x1a1c15782390936 0x16143dc80910112) (w 0x119c15382a90ff6 0x9426281930506 0x5e421684c709be 0x7b2012c69d0042))) (q (q (w 0x10b40c9c4c1039a 0x25f43de89bc8473 0x130404a81d904ca 0x7b2157c42d097e) (w 0xaa411c82af03a6 0x130418a80950b0a 0x10b43498025097e 0x207a012c02102f2)) (q (w 0x173c4f184950f7e 0x136c11a84c1039a 0x16b425f41d3885a 0x120c24482f30d26) (w 0x840e98025032a 0xb1c03c4239885a 0x8e426e828f0582 0x65424489230082)))) (q (q (q (w 0x1a4c0e685cf13c6 0x840e980251106 0x248c45f4239885a 0x137426f81d90336) (w 0x2c002842d0d26 0x8e401081d3004a 0x84216823903da 0xa3c15389368337)) (q (w 0x5e434984891246 0x840e98025000a 0x10b40cd85dd098a 0x840e98025092e) (w 0x11b414189208043 0x130426f802589c6 0x6544e489e3039a 0x61c002804d0332))) (q (q (w 0x843c6842d08b6 0x2540bf858482f3 0x24fc25f84c1033a 0x5fc0ce419589be) (w 0x130404a81cf0b0a 0x654012819b897e 0x61c0d2847d13c6 0x843c6842d08b6)) (q (w 0x15a4292402582f2 0x5f412f819c839b 0x197c0a0810a839f 0xf441e580d907c2) (w 0x1e1c10984f48473 0x205431f82390b6a 0x24c347868d0f9a 0x1ed42c28a0f06d6))))) (q (q (q (q (w 0x73c342868302fe 0x7d427186130692 0x1a6c26384e503e6 0x1a4c0b381950336) (w 0x1e3422e842d08b6 0x262c16881790042 0x116c0c38969004a 0x96010878d085a)) (q (w 0x1614441804100f1 0xb2c167868302fe 0x116c0c381d308da 0x9424480210f1a) (w 0x9840ec4041885a 0x1a0c0b3817d00f3 0xa1427784c102f3 0x1e3422d818708da))) (q (q (w 0x248c24d81670042 0x10b401284830082 0xa3c0bc85dc82fb 0x1a4c24d817d08ce) (w 0x120c010845b0f1a 0x10421680251246 0xa1426e83d48083 0x184c233828e82f3)) (q (w 0x12fc4f1849502f2 0x61c349809503a2 0x120c010878d08b6 0x10421680251246) (w 0x278c24a84ee8083 0x59c271849a82f3 0x1774147846702f2 0x120c49180410982)))) (q (q (q (w 0x1e3422d8187004a 0x86349842d0042 0xcb2012c2ed0659 0x240a020c34100d2) (w 0x7720bcc4250f3e 0x5f60f884bb012a 0x61e1428289068d 0xa241ff84990a31)) (q (w 0x66e19e832c832b 0x1a620e7c31300a9 0x124c28a41d38042 0x7ce1f987c483bb) (w 0x2814289830d116d 0x22ba0fac2c91166 0x232c37482398756 0xa9e3778317082a))) (q (q (w 0xcf446a89671275 0x1fa44ec8421119e 0xe3446e42a987e2 0xace0078680855f) (w 0x1ec211ec4170479 0x104c3db42c1881e 0xb2e20b8560858f 0x41a167c4171341)) (q (w 0x53c4ea4107826e 0xc4e14485c085eb 0x227218ac8470c25 0x4d4449435f8296) (w 0xe2e141856c86cb 0x25ea22dc40f1045 0x10dc2d44467881e 0x83e1db820e892f))))))) (q (q (q (q (q (w 0x26e225dc4190b55 0x104447b440f881e 0x148c29c805e8a07 0x177427784c080bf) (w 0x158617680408a73 0x25922b6c2530ae5 0x112a2d4c78d085a 0xbb446d45ab884a)) (q (w 0xa44168845a8b5b 0x2654236445b865a 0x117c3ba45b588ae 0x1340ce45b78ed2) (w 0x5ca2e0c4830902 0xc0423241738aba 0x120c491849a8603 0x1d9422f877088cb))) (q (q (w 0x3400785bc8abb 0x1d022e7c75f0012 0x11e2301c73d0992 0x101445c461385ae) (w 0x1d6c26487628d03 0x13244f0479f8ebe 0x3400785bd0fba 0x55a3d8c79f0012)) (q (w 0x10f4004800d001e 0x1ede26486f68f6b 0x26c23dcc45f09e9 0xd9c25f47bf80e2) (w 0x208e1298856902b 0x224e1d182c31161 0x141a44ec92d133d 0x95430083cd129a)))) (q (q (q (w 0x1a2a458c7af0f22 0x8434b48bf8532 0x233e24b84f28043 0x190a46ac1c10401) (w 0xeac31f89a5116a 0x193c46688df0826 0x190a46fc41b0ca6 0x192c20b863f00e6)) (q (w 0x190a47bc64d082a 0x23da496c63f04d2 0x194c1f6828f0586 0xfbc32988b907de) (w 0xd0430c48df91be 0xd1430c48df91be 0x192c20c892c91ef 0x240a948df91be))) (q (q (w 0x354337492d801e 0x13fe26d84fe926f 0x193249bc0e3126d 0x15249dc0b50146) (w 0xfe088810b007e 0x24fe06c80e30cbd 0x253620884130d15 0x1ba24b2c0d70ccd)) (q (w 0x25a649d8645014a 0x3400780090b25 0xd9c4e740098ea6 0x25ee19e890e92df) (w 0x9d24c6c0b50405 0x63a4c7c2110266 0x2686116822f006e 0x26c621d81e70aad))))) (q (q (q (q (w 0x1a343fd80d50b95 0x26f600581d89373 0x26fe32a81330d29 0x2824e7c3850789) (w 0x13544f740a183ce 0x7044d049d58992 0x6c0ba49a18af2 0x71e0e681c693c3)) (q (w 0x214a0e6c36d1129 0x21b4282406580ca 0x14942a9817490db 0x27be2ec847493c7) (w 0x14e24ffc2ed1081 0x1b43e54a0582ce 0xbb44b04a0d80e2 0x284606f851c941f))) (q (q (w 0x1f343bd83630c09 0xfcc1ee4a138ff6 0x205c30184f6942b 0x25d250bc5010e7e) (w 0x5dc4d14a198496 0x284a50dc42d1347 0x28543364a138e6e 0x34407180d50e66)) (q (w 0x284c28d85350462 0x130c23f842d0362 0x624346824b0982 0x1afc39c447f8e76) (w 0x6b42da4a158e7e 0x285639d8a15085a 0x287619e81b10049 0x205c50a87fb0f9a)))) (q (q (q (w 0x1cdc0b184df09ca 0x286c29c44e58e76 0x205c35f4a15885a 0x263a50dc7390e7e) (w 0xf0432644bd897a 0x161c510c98f143f 0x1ba450d8a238f22 0xe0450e4a1b8496)) (q (w 0xe0639b87fb0f9a 0x13942aa8a151435 0x11fc1c081910a02 0x285a0c8c73b0d1a) (w 0x19342be87870782 0x8b42bc8587131e 0x1ba4125873d0382 0x6460c4868d0322))) (q (w 0xe0624689ef1205 0xcb4429804d0f95 0xdb41b181b1067a 0x11fe39b87fb0f9a) (w 0x10bc21181890702 0x64426084c308de 0x4e58dfe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1035926881885814886),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(16,1094501713648107550),(18,1058466322915647630),(31,544755279439118145865691332752),(32,113813010899089),(34,936862535503929483),(47,23576488605835282509545478),(49,1425502),(50,1040445877024596103),(57,936862535235526815),(59,62871706699349633019265160),(60,819754100241850514),(80,36272091640017462015500322),(98,1139547610224918688),(100,963870386017198219),(116,6715331001493094449206),(121,990912328639144093),(122,136904500191439),(125,1094495119531794579),(131,932332544577421457),(148,990912328638931103),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,3911160132179350274058),(173,92918531571846),(174,95117554827398),(175,99515601338502),(182,194621209362531),(185,215507903242246),(186,161635054706694),(188,4243233078744483151910),(190,134704335896755),(193,819750800968704134),(194,38219138714800128892264596842663231622),(195,117112015798416),(198,163831125205002),(199,163834346430474),(200,35560540726553915003895625829097062459),(201,9187577560622870315189),(202,9335151508263267696812),(205,1026937277166207118),(206,837765199746654346),(207,1053944578930204810),(209,16309092526),(227,30225285555901250278801426),(228,4206308038458818846738),(229,11289920815357093109778),(230,1094495670428459155),(231,1067447679351627914),(233,1058472916629209118),(236,837769598330101906),(237,1089973376620331187),(238,1139539913106628796),(239,1089973376620322962),(246,9187577560622870315190),(249,1026941122302419098),(250,139103523446972),(263,1121529363424829642),(277,7505387856700126030729720984199195),(282,9335174031210683580598),(284,125359158419671),(286,1540278906819895327),(289,1094492920239800467),(294,11585118260682304167978),(298,3514715),(320,247614002861602096447494873094),(330,8707921672962785788108),(331,11326598117525976858630),(335,11437499272096421175334),(339,995395579582996534),(340,76472970792328886887096480),(343,14630510679),(345,1026919683100868776),(346,8486470663288824971398),(347,1035945575999725770),(351,13208332681419164295238),(352,1540294300586926102),(354,65894353330339971014918343),(355,10551947470165694996494),(357,12618090908207934595091),(358,133606435250377),(359,10551929453568162258958),(361,104575551798932480008347677),(367,12175256455500821782538),(378,445884951620042758),(379,8634067138824709456076),(382,1630361895557636173),(384,36271648864116496652468258),(388,14020088512500852416604),(393,113813212414112),(394,9298276039463033012434),(414,125358554357967),(415,1026937277300465809),(418,125358554357905),(428,12470404365078758055954),(429,12470512451469814947858),(431,2435231450148756340742),(432,8412683687543608770707),(434,4243016879569727856662),(440,1657393389329047629),(448,563008783870836778),(452,76473745623141674552754376),(453,8486488679886492393677),(456,309521584070567438007828676663),(467,136904500240588),(472,1121523315976560841),(473,125358755643545),(477,136904500150425),(481,8929215044004330766538),(490,74962366992199753001402566),(506,1139547611231781084),(507,1026942225773822109),(509,1135036313882042570),(517,1139536064882999453),(519,1540294300586926150),(531,194620672491619),(532,8560329705972183711912),(533,16242262243),(535,15705358563),(536,16242229475),(537,10551929453568162258970),(553,124807925784691),(557,515045625596326953934933082138),(562,1135036313881641130),(563,27808651550416138681237526),(565,129207314784410),(566,136355079848104),(575,4929197526670822422311905373446230),(579,563001634427650090),(584,111833755868118619438080050),(587,309521583849251543470790049826),(588,130307833036972),(589,138554371571884),(605,27506272499040244306853919),(606,423371354012901401),(619,13724918087124272185396),(620,13724936103172250435636),(626,332155969756104131048657323759657727008854),(627,8929215044004330725581),(629,1116992766971658265),(630,1094503917571096746),(631,1135043461982617780),(639,1139547611231748280),(641,481935743771099215),(646,76473708765686172980248776),(653,3539038),(654,14351864145614343323654),(655,8486466158039661658246),(656,14499438098204019736582),(657,14647012050793696149510),(658,213311967100962),(659,34458075469069042502090770),(660,14942159955973048975366),(661,15089733908562725388294),(662,224856839192610),(663,3449143),(664,3481969),(665,3514655),(666,3547451),(667,96723400612530075793293344),(668,9298276039463032750258),(673,3514653),(674,111838699131638170830815314),(675,2842911),(676,2547999),(677,6715335502891617730614),(678,14942313105852063088706),(679,216060746170402),(680,3187043),(681,3186983),(682,963869287847886934),(683,222108060123170),(684,16309330098),(685,3689610052110486093834),(686,1117025763930816617),(688,1058466322848276625),(689,14647165200672710262850),(692,3186995),(693,1135006073687965820),(694,4612208486565456117789),(695,3383607),(697,4612208486565724749856),(699,3547447),(700,3383611),(701,1044962122311319758),(705,129207314825421),(706,711649014735487006),(710,3547457),(711,9335169527060293624013),(712,133605831188693),(713,1035908187906162790),(714,1089951383434608754),(715,14020088505352482938909),(716,15052993570294320398402),(717,113643491678315715204898855),(719,3383631),(720,11437373169657520209951),(721,3514703),(723,8412683685340961161351),(724,73450914556265487358607560),(725,13208386729564038815782),(726,8670996655768945770638),(727,1139539913106604205),(728,1441220608355901472),(729,14020966716625668972576),(730,1117019716348870822),(731,1135043460975263849),(732,247616118703174372530829410332),(734,1116972981198831736),(735,47833453879327),(736,8707921672960638042284),(739,3383655),(741,423371354281492506),(742,11585118278274758623261),(743,1116991675178483832),(744,8966104026352293486731),(745,3383659),(746,3416427),(748,3481963),(750,133605831123122),(753,563008784273490000),(754,109416789780675346681192522),(755,9298275992726473170974),(756,3416435),(757,3449203),(759,114363101438023),(762,231455318769720),(763,238048294404128),(766,125359158263965),(767,1441220604195176480),(769,9298249001915302977622),(770,71032878431571747421151432),(773,9335151508263737663692),(774,1067478470241165512),(775,127558852821063),(776,1094495670428213395),(777,13355924648408021327914),(778,7708172398800109287982643586490397),(779,1693419988130267197),(817,1441184319908610073),(832,125359158386845),(847,1139539913509396685),(848,9003105606939157643476),(850,819735405792378934),(852,6862846396840845221949),(853,927821796849270862),(855,1062978718233223343),(857,981864992377716826),(859,209465086214248),(861,522480785271013458),(863,66527366463544),(865,1058459725644292241),(867,1139547611231699122),(869,127008761233513),(874,819754099772031030),(876,1099011913835307155),(877,16309305557),(955,196819561537571),(956,125358554357963),(957,113813011112078),(958,3383583),(959,2629919),(960,10551947470165694996502),(961,1058459725644046478),(962,12215115830),(963,3449209),(964,3088705),(965,4464634542775094534224),(966,1094503917638443206),(967,206716307144807),(968,3383390),(969,13651153631026661179442),(970,231455318769719),(971,66528238878776),(972,544992186337902648),(973,544999333499256902),(974,3481959),(975,1135043461781430389),(976,139104530301141),(977,66528238952542),(978,1058466873409683663),(979,9150625517433353994438),(980,1094495670428688586),(981,1026937277166174350),(982,3547423),(983,3506270),(984,76171477310752275358351477),(985,96722109052197495193927712),(986,124806650757288),(987,9150404784419448447030),(988,1693419988130259000),(989,113812742217870),(990,133606435250389),(991,1040445326933483655),(992,2629947),(993,8523422700980246069390),(994,1026941676017680538),(995,1044962122311065775),(996,1139547611231568050),(997,963850593868234838),(998,119861130018911),(999,932356186829086859),(1000,1139544860908757171),(1001,3383643),(1002,2842939),(1003,3416379),(1004,2580767),(1005,4612231017757933830169),(1006,1134987379708313724),(1007,37782916783065480691146781),(1008,30226244885683271100694562),(1009,1026942225773895887),(1010,1040449725382910154),(1011,3440734),(1012,1139536063943147673),(1013,139103523545288),(1014,11584825526706189361181),(1015,1139531116141191322),(1016,9335034373986998501454),(1017,119861130412127),(1018,139103590367388),(1019,125908712800351),(1020,1135024764445753439),(1021,117661569892447),(1022,125908712865887),(1023,544999330613231648),(1024,1445686270402904086),(1025,2176963519569899757590),(1026,777500098112323837167787278395),(1027,2810167),(1028,16980418780),(1029,1139531116476776608),(1030,3449175),(1031,2810143),(1032,8929282598548832698575),(1033,3383639),(1034,1099011914909573335),(1035,1117010367546572857),(1036,1139536064883155144),(1037,3416445),(1038,9335047884785880612942),(1039,1094504467595583658),(1040,3416411),(1041,1711436585058926621),(1042,968388282987126926),(1043,117659422408799),(1044,125908443971679),(1045,68916594074383651178070176),(1046,1094498968963268755),(1047,113261375897695),(1048,990912328639307915),(1049,138548934582331),(1050,1035930179346415677),(1051,138550143320125),(1052,1117012564959494239),(1053,1612355193964904486),(1054,1117005967889727583),(1055,1117010365936238687),(1056,120960977551507),(1057,8633787858466026315806),(1058,8929278060856559296542),(1059,16309330130),(1060,8486340030308973068315),(1061,423355959239426062),(1062,16711983288),(1063,139104597278893),(1064,4612231017211399823434),(1065,1040445877024571527),(1066,3383667),(1067,1711436585058926652),(1068,3121515),(1069,37782916841616125345742908),(1070,3039543),(1071,3121529),(1072,37783396497499936804012088),(1073,1445688469694595098),(1074,2176968029766798254106),(1075,2028448957264014187361744988487686),(1076,30225580694789332557447174),(1077,819754100241686674),(1078,114861825377949682839814200),(1079,3088755),(1080,136349642858551),(1081,4611951761594547175450),(1082,16617114724944771795730637837180223498),(1083,990912328639144095),(1084,1711436585663029340),(1085,1630371791766306890),(1086,1117005962520502327),(1087,423388948615282714),(1088,1414199006430904346),(1089,129207784038539),(1090,206716307038264),(1091,16617195862012337906097615151594356742),(1092,130306826453197),(1093,34758794281953104350126106),(1094,13651108582383788974135),(1095,9335079442422691348680),(1096,136355885498548),(1097,8412710711340798935190),(1098,990912328639144083),(1099,139104060407989),(1100,11585073225236054728730),(1101,1139544861848600780),(1102,4612231017210527318076),(1103,231463640309816),(1104,9298248997517256466510),(1105,851278747542053002),(1106,1058466323049865370),(1107,8412683686994054316182),(1108,1094495120404332698),(1109,3449191),(1110,1040449725315760270),(1111,125359158419656),(1112,601692660903777071975251804186),(1113,15302631633),(1114,936862535503962271),(1115,134705476894920),(1116,15302582476),(1117,968389382498336903),(1118,16711975116),(1119,7600770183740147687454),(1120,932356186828955783),(1121,1026942225236975816),(1122,851282596168302748),(1123,247607957310063223078268256262),(1124,1117012568180719711),(1125,981897980679020598),(1126,981897978665754648),(1127,7626495532557135603379067716796450),(1128,125908444364895),(1129,14765596832),(1130,11437499272096421175318),(1131,117661569777759),(1132,117661570023519),(1133,8412701699742960402574),(1134,14631485535),(1135,121506236194840),(1136,11678261407),(1137,1914154643182379078),(1138,1094498968963555482),(1139,1058466322915647686),(1140,139104597270716),(1141,118211594494102),(1142,9298217483321558556876),(1143,120410617782426),(1144,10551929440923711389721),(1145,563016481593081912),(1146,3468402267056396263453),(1147,1026937277300015128),(1148,2028466290842674116885172300431366),(1149,1441220603993653277),(1150,7674768860558251925646),(1151,309517352055422027111600873532),(1152,15302492313),(1153,3473502),(1154,1842040973782655010),(1155,14295892128),(1156,133604757094499),(1157,86441664356061815668711446),(1158,1040449725517127830),(1159,114363102093451),(1160,9335169527061367455956),(1161,120960171901073),(1162,1139539913509298381),(1163,1414162721943052317),(1164,968374536876777610),(1165,73148129640483477639520461),(1166,1292563883072307222),(1167,1612355193965133894),(1168,9298253517067185127626),(1169,129207784546474),(1170,1139544861982884040),(1171,73450914551760238463795404),(1172,3468397745861227175958),(1173,3407966),(1174,8412526040113959207050),(1175,563013732344250460),(1176,70730683825120790760251596),(1177,8634058125577939419334),(1178,1441184320109936669),(1179,981870484633411611),(1180,76171255918323485374070991),(1181,963853886832238615),(1182,73148683047312037466726602),(1183,711654509138894875),(1184,3514711),(1185,13691846830),(1186,1103485820675227680),(1187,8523422699330979070151),(1188,423370803921633306),(1189,423371354281426970),(1190,113260301639771),(1191,120960238985361),(1192,13758603409),(1193,1950127361886519325),(1194,134156726722611),(1195,423369154989801494),(1196,423355959239458838),(1197,76473598058191879439581216),(1198,202324166148200),(1199,125908511481958),(1200,114363102478471),(1201,66527433572408),(1202,6862891406993494630427),(1203,129207314849999),(1204,963870386016215063),(1205,7707625170971151912696707281289250),(1206,851275998628765834),(1207,8966144560948835467414),(1208,990912328639324365),(1209,8670996651920655474888),(1210,51681073496096),(1211,720663361620238351),(1212,1040449725516660871),(1213,1026937277165822091),(1214,8670987639222433071242),(1215,9335079442422691332250),(1216,12766097270135124099163),(1217,127008761233447),(1218,91819019985034),(1219,1139547061408858332),(1220,623996742166823858302160109778),(1221,1094504467595583690),(1222,11437373169657520111647),(1223,1441184869798633497),(1224,8670987649120252543115),(1225,1058470172011749515),(1226,127008761258150),(1227,73450951463264434129682638),(1228,1040445877025063113),(1229,1090000317138518221),(1230,1117019716483563718),(1231,14020088512500852293692),(1232,124832585652650628472070199),(1233,1121523315976298665),(1234,125359158288584),(1235,1058460275534053515),(1236,1058460275534569670),(1237,86441553801713007995387935),(1238,8634058129426297249993),(1239,133604757094517),(1240,222109201014818),(1241,34758831188952601950683158),(1242,13355924648406880313355),(1243,1139544861848600785),(1244,529900602323411380908803375133),(1245,13651113095330338922551),(1246,837769598330101899),(1247,1035914785915191329),(1248,4612231017208245321760),(1249,8966135548799832473746),(1250,1094498968963571890),(1251,73450582456316567458594962),(1252,8523413684433464967302),(1253,968391031765778567),(1254,127007486189734),(1255,1117027412125221016),(1256,13651113095330943262802),(1257,1026938926702125198),(1258,37783396502000237628121122),(1259,37783396497499936803749944),(1260,1139547610224910496),(1261,9298249004114326233178),(1262,1121521666306465952),(1263,13651113095330943262770),(1264,161635054706711),(1265,3763586179589405425670),(1266,1094503917571063974),(1267,1094503917638443174),(1268,995415378779332754),(1269,1139544861848338604),(1270,1139539913509036205),(1271,1914089222441812010),(1272,100949253964441708053258310),(1273,73450730012249808406995078),(1274,130307430473931),(1275,1860050425496617010),(1276,1135040156668993653),(1277,1139547611231781052),(1278,1135028616763613340),(1279,1058466873409659027),(1280,1058466873409249419),(1281,7748560361343505580127),(1282,9298276039463032733869),(1283,7490215850328657715346),(1284,104576031423286146071388186),(1285,1139544860908757149),(1286,7896138804887620280406),(1287,1058466322915647623),(1288,963137300016918435382201303046),(1289,40380067307740781170062889275620057174),(1291,113648177718824472142651478),(1292,563001634427699232),(1295,136903559659544),(1296,96723253011536644617461791),(1297,75263527900859861813354527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc2b981310cd9 0x1241b783dd07c2 0x59c0cf800b009a 0x14042ee84c50a72) (w 0x14120cfc6ff0496 0x108c246847510b2 0x6241258817033e 0x64427284c708de)) (q (w 0x147a0cfc6ff0d1a 0xb4419e89610362 0x174c3c884770ff6 0x1cdc24685050c02) (w 0x242229cc1890496 0x174c3c8847508fe 0x14e424685050c02 0x624125819f09ba))) (q (q (w 0x139426386ff0322 0x9d408b851a833f 0x1cf4125881711aa 0x12407f41178dd2) (w 0x27741ee88410282 0xf843fd87cd05a2 0x123442b848708ee 0x18042bf85d90e6e)) (q (w 0x624125822d0af2 0x263c32681170dfe 0x15e429a852f0b0e 0x1cf40e0822d0afa) (w 0x1ba40c48191033e 0x45e34686ff0496 0x1f2a0c8ca0508c9 0x2834509419f80e2)))) (q (q (q (w 0x1fec3e682ed06da 0x122c4eb89af08ff 0x1fec3e682ed090a 0x10b439c845f0d7e) (w 0x140439f88170322 0x11fc51141918496 0x11fe125868d0986 0x139639b83bd0c09)) (q (w 0x137427287fb1445 0x11fe346824b08fe 0x1cea26ec211143d 0x1fec3c8447f88fe) (w 0xa3c28283b10c02 0x7b449185dd098e 0x11fc40f842d0916 0x92c37487370322))) (q (q (w 0x159c4d041918e76 0x6c05580370a52 0x7fc46a822d045e 0x6e0e0856f0af2) (w 0x46e46a811b045d 0x11fe3fd82ed0f99 0x140439f860310d9 0x263c32683c10496)) (q (w 0x6c2c385f10c02 0x1a3412586ad0e26 0x205a00dc6e90e7a 0x1ba400d84dd89ba) (w 0xbbc0cf401b8322 0xa3c16182b70f56 0xcf40c8c7370716 0x1f3426285dd06da))))) (q (q (q (q (w 0x11bc21787370ff6 0x13964a88900833f 0x14e6098862b0cda 0x161c4c782750c9a) (w 0x1cdc0cf857d8f22 0x1ba426e868d0496 0x92c39b857c833f 0x15fe4bd87ca8afb)) (q (w 0x10403282ef0f95 0xd8c1b6833d0c56 0x181a032c7370986 0x19426385050bea) (w 0x15fa032c24b091a 0xb441f083dd12c2 0x174c40d887b10ae 0x1cdc19e85870b12))) (q (q (w 0x108c1b1836d1442 0x28822bfc4c10986 0x131c28286090b1a 0x1234032873f0afe) (w 0x92c2be87fb0f9a 0x67c26e86e90d1a 0x18aa00dc01b0dd2 0x45413a4065828a)) (q (w 0x1e442e589570b0e 0x15bc2bc811a833f 0x287c50b411b8382 0x46c2c385f1131e) (w 0x704346824b033e 0x6c26e86e90e7a 0x6e37f86e9022e 0x4cc32687370a71)))) (q (q (q (w 0x1f3407185ca822f 0xdba08dc68d0e66 0x6a1b7c4c50bba 0xce41c5401b84d2) (w 0xa241f7891a8717 0x844400898e89bb 0x14e6374864d12d2 0x15f639b84e50c55)) (q (w 0x6d22bfc0b10a39 0x17d60b785dd8312 0x2402302c24b0a71 0xf0440b46098672) (w 0x8bc2bc858704ea 0x6dc2be866d01aa 0x1bfc346824b0036 0x1bfc302868d022e))) (q (q (w 0x9a4346801b036e 0x95c12c85548037 0x205c26387968afb 0x18164fd85110e7e) (w 0x20064ac822712ad 0x1cea42cc587131d 0x108c168847b08e6 0xf7439949098916)) (q (w 0x240248dc0d101c6 0x50415449a1861a 0x161c3c887fb0f9a 0x26be122873704ea) (w 0xeec4ebc493085d 0x1b1c27f83f508d2 0x1cdc4d7820b102e 0x1ffa4d7c4070afa)))))) (q (q (q (q (q (w 0x136c40b873f098e 0x1fa43fd879693bb 0x136c39f88170282 0x27ee39b8513098e) (w 0x21fe261834910fd 0x38c43f850b0c09 0xf841fe87330f9a 0x1a3437f89af13f6)) (q (w 0x143a285c01b0e82 0x1fea302c4c11212 0xf7408f81050552 0x1e0439987371236) (w 0x13dc39f41058d1a 0x41430284c709b6 0x162c3be85d30f0e 0x8444b4898f0b0e))) (q (q (w 0x91434686e90c9a 0x25a440084bc820b 0xaa6374864d0422 0xb0c4e681b30f55) (w 0xcf43088191078a 0x138415487fb0f9a 0x1cdc082851309b6 0x1bfc00d868d0e82)) (q (w 0x6c3a0850b080e 0xf744bd80fe820b 0x1fec3e6836d06c6 0x161c2e986050f22) (w 0x92439b881704ea 0x41426186ff0cda 0x27741e0801b0e82 0x19b4124801b0e82)))) (q (q (q (w 0x23d20c8c6ff020a 0xd241f887330f9a 0x6444ee83e10986 0x19b4124801b0e82) (w 0x10820c8c6ff020a 0x17d411841f583ea 0x15e408e880300b2 0x216406a82490efa)) (q (w 0x1a34336864d0492 0x1bfc082819112d2 0x13620c8c68d0dd2 0x154c29242a986f2) (w 0x2c4019851c897b 0x1e0416389490156 0x5043f4450b81c6 0xeea2fac7370ff6))) (q (q (w 0x172c40b891b060e 0x1cf40e08737033e 0x1242302c50f0dd2 0x24ac2e585e901a2) (w 0x1a3430284c70236 0x1bfc374873d0382 0x46e00d87410bea 0x1ebc299850b0a49)) (q (w 0x2c401982f48923 0x25644a481210156 0x124439983db01a2 0x14cc25884b30692) (w 0x1c4c49587af0bd2 0x1cf40e086ad0e6a 0x9141238513098e 0x1ba437f85f50236))))) (q (q (q (q (w 0x644346801b0e82 0x26e403287e885eb 0x1ba439e81c10e6e 0xbd433680658492) (w 0x1bfc0c8801b0e82 0x1bfc40b819e85eb 0x275a0cfc1b70dd2 0x13fc1dd84bf08d2)) (q (w 0x15f40ec821d012a 0x136c1fa851304ae 0x1cdc2fa811b033e 0x6c17a868d0e82) (w 0x35440b88648237 0x144c0d488c4833f 0x1940cf84db07ea 0x1a343a0811b0cda))) (q (q (w 0x1bfc00d82f5036e 0x146409f81ce80cb 0x59c0f8810b021e 0x76c00580910112) (w 0x6ac0e7411b83be 0x42c087813f033f 0x270c00580910112 0x144c28a84b902fa)) (q (w 0x914124866d0236 0x1d0437f82f500ca 0x64439e40658036 0x1ba437f81b70382) (w 0x64629c868c8237 0x42c0878143033d 0x270c00580910112 0x144c28a84b902fa)))) (q (q (q (w 0x19b41228741020a 0x46c03281910492 0x6d2005c6ff0036 0x1640c4873902fe) (w 0x47411987cb084a 0xbb406880ef0e76 0x1fec1ed83d705de 0x255c34687810e66)) (q (w 0x131c25884b30692 0x14cc3eb85e90a26 0x1cf446a85750ae2 0x914124866d0016) (w 0x19344b482110322 0x1d0437486ff00ca 0x2e08d868d0036 0x1472032c0d510c5))) (q (q (w 0x48405580b1005e 0x1f32017c0d51216 0xbc292408987e2 0x16042a185330206) (w 0x1c4c13a820d045e 0xf8437486ad0e6a 0x101c336806501aa 0x19b2017c0890d1a)) (q (w 0x2c0178249080e 0x6c3a086ff0236 0x2e134868d022e 0xd1200dc3870221) (w 0x144a017c4210772 0x36c508406589b6 0x40e055857e8113 0x1084082c4051179))))))) (q (q (q (q (q (q (w 0x2e00586d0821f 0x44625882a90969 0x14b42a885ed084e 0x10b411a411b8a4a) (w 0x109c26684b0823b 0x7620bec5c30aae 0x13842894095812a 0x67e4b4868c8323)) (q (w 0xfc421089a1130d 0x1b44132800a8357 0x220c02488da839f 0x109425a41db8912) (w 0x8761f9894e83bf 0x101c28984c70f71 0x8d60ea882c8467 0x22f2154c45f0c2d))) (q (q (w 0x51401742f58686 0x4e407687c4805f 0x1a3413486d08687 0x84c13a4117822e) (w 0x12ce10986648923 0x39a14bc2970395 0x233a073c5230a7e 0xe6a1f4c50507d2)) (q (w 0xa5a25cc27704f6 0x10ca14bc14d010a 0x149227fc0b5123a 0x174073450b841a) (w 0x11a422c451980b6 0x21c427586448a47 0x25a4054863e89d7 0x344964539871a)))) (q (q (q (w 0x14fe4b98480801b 0x188a2a1c8470eb5 0x12122b8c6390426 0x140c38c457585e6) (w 0x172a2bec27b0e2a 0x84c4ba457f836e 0x1baa2c0c69b0d0a 0x219a2fac733016a)) (q (w 0x144086460581ba 0x185e07186e2821b 0x2e2086c2590219 0x7042e540b98a76) (w 0x113e14c844e84b3 0x19ea29dc0330a51 0x21f437344b38966 0x1b5410985ce8d1b))) (q (q (w 0x1ab61fe85148b9f 0x1b560e083510969 0xf42399c05900f5 0xdba16ec0e105ba) (w 0x1c32159c2b3001e 0x1a721b7c7070f72 0x170239ac70f058e 0x1cd43a7477d8882)) (q (w 0x1c3c071874e8e6b 0x30406381569003 0xaac4af899c9007 0x10fc22a4817888a) (w 0x216615587aa905b 0x218e48587810cdd 0x1222432c48d125d 0x5244d8487182a6))))) (q (q (q (q (w 0x14e60fb853890fb 0xb7243fc41113e1 0xffc30542dd8826 0xc0621b830087ff) (w 0x275221bc14b0ab5 0x534463455b829e 0x220e2088a088c17 0x156a1ffc4e107fd)) (q (w 0x69400644e18876 0x22fe45f86948ab7 0x19f2462c9070789 0xf9c33348c781b2) (w 0x23cc2db48cf8e02 0x100400d45b792c6 0x10843bc83c28037 0x12e625c871291eb))) (q (q (w 0x1572484c3f10841 0x19722aec9630b6e 0x117c00445b78992 0xa0248dc7b109ea) (w 0x255416944cb8996 0x15e62bc87d3045e 0xd9c3e9c5831171 0x1fb612787ec923b)) (q (w 0x1a3a496c3f10f49 0x11924a7c93f126e 0x86c35f446582a6 0x42c12b800e92ab) (w 0xa4015840b021a 0x198c296400f812e 0x25e13280628053 0x14ea086c3fd07b5)))) (q (q (q (w 0x19ea12bc557002a 0x134022440b87fa 0x77e1a881de808b 0x14da29dc18b0461) (w 0x1f4229bc7910b0e 0x10c28f41f183e2 0x24c26246638096 0x22a428f47d18122)) (q (w 0x209a454c2ef00da 0xcf24b9c26504ce 0x96c289497586c6 0x105c39d484f909e) (w 0xb8445e473b8d2e 0x1a3c20c872292f7 0x994413494d929a 0x26be17089609343))) (q (q (w 0x25cc1d589430672 0x106439349b184ca 0x106439449b98d26 0x99441749d58d2a) (w 0x26c613389b1105f 0x275e31f84190c95 0x27024eec2531381 0x20de36e86e1106e)) (q (w 0x1a524f8c33d12c1 0x1a724fdc7470826 0x68a502c74f0826 0x28264b988b90506) (w 0x22ec504807113a5 0x22ec1b98973018e 0x26c44a689cb000e 0x1d12063c973018e)))))) (q (q (q (q (q (w 0x31c1b9c6930826 0x104439440c79362 0x99c06348bb8e8e 0xa0c2498924818f) (w 0x228420889da9363 0x10f40b4877c9143 0x198e33188a88efb 0x22a61b382070989)) (q (w 0x229c0aa83ef1061 0x8d442380c71152 0x1aaa454c367098a 0xad2355c5850832) (w 0x31c26288a9040e 0x1064398420786ce 0x1f4c21748a98d3a 0x25cc1b38847040e))) (q (q (w 0x161420986b2840f 0x1b4c20986828d67 0x193c209863e8d07 0x276e13286829397) (w 0xdac2624207840e 0x99c10341d583aa 0x1a544288698840f 0x2836428873c9413)) (q (w 0x284650484170e72 0x16163e584170b09 0x1ce639c84170d29 0x17c41c7885513a1) (w 0x21142f3878f0f36 0x1cec41f84170d32 0x1f2e1328918871f 0x144c3f4814104b5)))) (q (q (q (w 0x824448825f0442 0x20244d082070f96 0x5740aa815f02a2 0x31c35583f102b6) (w 0x229a0aac9a1075a 0xda442082b505c2 0xfc440481550182 0x229a0aac9a1018e)) (q (w 0x276a0adc3ab06c2 0x117c35b415582aa 0x141412f86a882bf 0x1f7424684c902be) (w 0x16f2008c0c70022 0x16542c98011075a 0x5544d08207018e 0x1d8c428875e8023))) (q (q (w 0x56c3a9875b0eae 0x250a104c2d105c2 0x82442083ef04ca 0xda415a83ad0756) (w 0x81c06380110182 0x1d2a008c1551342 0x27ec4288a090826 0x1d24209869682ab)) (q (w 0x4600889da8413 0x88635582ed10e1 0x160c15a892d11d9 0x31c11080c106d2) (w 0x444d082070862 0x97c132897c8443 0x1acc060815b05c6 0x44110894d06e6))))) (q (q (q (q (w 0x26841038431018e 0xd74021819a8023 0x2024177883107ba 0x22244c3404387e2) (w 0xfc4404839f1172 0x44021882e8183 0x18c419e40439342 0xd74487815b8682)) (q (w 0xbbc4d0883107ba 0x22e44d0419b8022 0x57e0af83088443 0x1d5c3b1879f0ebe) (w 0x88412fc7530eb6 0x10c1d683e1040e 0x66e4d0819b07de 0x22e4110c2e907ad))) (q (q (w 0x10643964361873e 0x21ec4228425073f 0x123425285df0ba6 0x1a5c20c872a8b27) (w 0xe7e1cf86988b2b 0xf5c42a834913a1 0x164c25282d10bbe 0x1654246845f0992)) (q (w 0xd844d04593873e 0xd860cd89b90022 0x13244e8886f0f1d 0xd24354c3ad107a) (w 0x26840638361056a 0x81c1cf80431152 0xad60cd89d50b2a 0x8e20afc4c902bd)))) (q (q (q (w 0x268415a83619372 0x10c44c8419b8336 0x440cd820705e6 0x66c179804307f6) (w 0x276c00882070862 0x1d2c20986988023 0x66e2f7879a8087 0x1d5c3cf842510a2)) (q (w 0x12343c542078eb6 0x117c3ab87630f3e 0x17be20b861c856b 0x23a235bc24b0c49) (w 0x261c0b381a91122 0x204424c478b87e2 0x13741f889870f16 0x1e2e13286208933))) (q (q (w 0x1e6e14483070785 0x1cba3e5c13d11ad 0x4239fc73f082a 0x94c3ff401184ce) (w 0xba407e83dc9023 0x1d3c208873081fb 0xbbc48783dc85d3 0x20b6416899c908b)) (q (w 0x1082437c06b134d 0x200c12147cb8f96 0x26a43d3842b02ae 0x11c1d683ab1172) (w 0x257c3f282ab065e 0x25cc0088445018e 0x1aac1b488948023 0x10ac3d3404781fa)))))))) (q (q (q (q (q (q (q (w 0x20ba063c367073a 0x106434340118022 0x88417b40fd8dfa 0x4613380108443) (w 0x90e36784110da5 0x104633584110cdd 0x163e1d6858f1171 0x1b3e37f84170d0d)) (q (w 0x4441783410f15 0xd1446b401184ce 0x1a1420c86e68dff 0x28c32f44198022) (w 0x3f407788d5049e 0x23bc11080470d56 0xeac3d380c70562 0x17ec2bb89b91172))) (q (q (w 0x13dc2f9881b0a0a 0x1fec1d789d7042a 0x13242ca848d0832 0x2222023c8a9107a) (w 0x10ac0238911018e 0x22e41d583a5073e 0x11e3fd83ad1372 0x31e25784231059)) (q (w 0x132427b85f110aa 0x160c4548349073a 0xe941cf80470a1a 0x8544dc88b90756) (w 0xeb441e83af13ae 0xa02023c4190ff6 0xaec18c83770e4a 0x164c0af86a910a2)))) (q (q (q (w 0x26e445c82fb071a 0x171c225891f003e 0x275c10a88850be2 0x117c20c87fb075e) (w 0xa061cf8595084a 0xc7415d843b0995 0xd2423984a513a2 0x3044888a030916)) (q (w 0xa4400f82811152 0x2154298891f0896 0x17c42fc85c70ba6 0x1654212845f110a) (w 0xbec1d2838d073e 0x275c10a89b91172 0x1fec1d6883d075e 0x30602389d50832))) (q (q (w 0x70407e82411245 0x22142f888550f26 0x160c23588a90692 0x275421880c10a1a) (w 0x22e44eb8215008e 0x26e41d783a50756 0xeb441e8419073e 0xd244fb40478ff6)) (q (w 0x22e427b85830be2 0x3f64b882f68183 0x22e2120c2130831 0x84c1c8428185c2) (w 0xc6600884170d0a 0x1d7a15ac2b50ea5 0xa043a98763040e 0xca2103c42b102e))))) (q (q (q (q (w 0x81c18ec3d7073a 0xc72103c047075a 0x11c10388090502 0x239c1ce87a4840f) (w 0x1ba2103c047040e 0xc760088685082e 0x209a1cfc4170d31 0x164e42984cb80e2)) (q (w 0x164c39c838f1419 0x137445e883f0b0a 0x81c39d87f91052 0xf5c16880471062) (w 0x105c18c8698871f 0xc66008800b0d9e 0x1fe418c8895071d 0x11c26e88bd107e))) (q (q (w 0x20b218cc2071052 0xf141688a110586 0x240418c837d0786 0x11c26e88bd107e) (w 0x1cec21587f91052 0x11fc49e4319840e 0x126418c438f808e 0x137441488bd071e)) (q (w 0xad2103c047040e 0x10f43af88ed102e 0xccc19c83ad1172 0x163a15ac047040e) (w 0xad610382b51012 0x1fe430184c9073d 0xad42f7862a8633 0x11e02382070682)))) (q (q (q (w 0x4434284130dd5 0x25340cd8154840f 0x10c4fd84250992 0x20e44a687cd102e) (w 0x55621580470412 0x1e1c225859b13bd 0x177c2f085c710aa 0x27ec22f8425094a)) (q (w 0x5541998817091a 0x25343e682090856 0x10c41c84c9040e 0xb8c45c4155808e) (w 0x189215ac7e50337 0x65c28282710fb6 0x1b0c24084890916 0x17cc40d88b90d06))) (q (q (w 0xebc0cd878f1396 0xe3e4a683730f9a 0x98438084130d0d 0x27ec218838e873f) (w 0xdcc4a687cd056a 0x55402188390992 0x1f320aac047140a 0x81a1c7c3731172)) (q (w 0x104c30e444b8426 0x554209c3410c5a 0x1f341d68047129a 0x10ac40b4155808e) (w 0xca418389868933 0x171c48f82911266 0x27ec21288850be2 0x10c3e6844b0932)))))) (q (q (q (q (q (w 0x20e41048155129a 0x11c3e683ad008e 0x164e19c88b889bb 0xdcc4a687cd09ba) (w 0xeac28644dd808e 0x55426e83ad074a 0x11e02387cd06e6 0x804355809b12f1)) (q (w 0x131c26181b70122 0x175c2bb878709ee 0xebc4eb82150bb6 0x12c168887b0832) (w 0x11c1b383db07ae 0xa2418a8423085e 0x165441e88a905ee 0x211c140804706ce))) (q (q (w 0x556023836707ae 0x9aa20cc2130639 0x6cc0118585039a 0xf1416189cd0f56) (w 0x1fec42288290022 0x14e410041b3808e 0x8fc2ed800b0aee 0x108c2618473036e)) (q (w 0x24040d986db070a 0xf6c1eb82d105c2 0x20a43fd80470022 0xc7641f8419063a) (w 0x6cc2c289af1201 0x123418e836306da 0x20a43fd8047108a 0xc760aa87f90e76)))) (q (q (q (w 0x209c13085ff0d9d 0x1ce444285fb0b1a 0x10840978419063a 0xc760aa87f9107e) (w 0x211442089610b09 0x7bc01f44dd8ff6 0x8fc07f81d902ce 0x11c00884c30122)) (q (w 0xe1c1c287c51062 0xce419e841f06c6 0x1fec023831d0682 0x251201fc1551052) (w 0x143c28a812f0482 0xbdc07e88890842 0x11c1b3803f107a 0x20241b383d70502))) (q (q (w 0x21aa0aac03f008e 0x441ed84c50fa2 0xdb4265858483b3 0x1eac0d9842f03b2) (w 0x226c271890105de 0xb841ff828f0586 0x20240aa87fb09ba 0x67a0d9c03f008e)) (q (w 0xffc19e419f8a72 0x1fec0d981d98672 0x11c01f880902aa 0x1fec4bd84dc807f) (w 0x3d401f83ad1052 0xfc1d687fb1052 0xd9c42387d2807f 0x13720aac03f008e))))) (q (q (q (q (w 0x20a423f87a512ea 0x11c01f81550ff6 0xdac04d890c807f 0x5bc01181510406) (w 0x1e1c27c845d08b2 0xaac2ed85d70aee 0x5564ad850e8047 0x108c011887b140a)) (q (w 0x20b4168830705ca 0x25343f282ab10b2 0xdcc45c83a5008e 0x20e41d789cb042a) (w 0x4bc10387cd075a 0x1872011c03f0842 0x68c10080410146 0xca41ce84c5036e))) (q (q (w 0x15dc1d58047129a 0x272c10a88850bf6 0x1f341d68839075e 0x1a0a0d9c03f040e) (w 0xdac4e986b300e2 0x6cc17283a5062a 0x82401189fb085e 0x1f3445c8047075a)) (q (w 0x55401f894d06e6 0x4bc45c81b3060e 0x8c21789fb0842 0x81c1d789cb042a) (w 0x1f341b983ad1072 0x25342c9803f0412 0x8e01f87cd06e6 0x1a0c21181b10911)))) (q (q (q (w 0x22142f885c7123e 0xca410a89fb0522 0x66c4e587e5065a 0x8c41c8207075e) (w 0x1f344a68373075a 0xfc4a68413007e 0x8a01fc3610047 0x1d7c14740478472)) (q (w 0x10aa0aac3ad0756 0x6ce40b87e505da 0xfc41f0825f1171 0x23b41d6802307de) (w 0xfc41d681b30862 0xfe011803f07de 0x1d5c48d885f0611 0x5a43b1875b0ebe))) (q (q (w 0x11a0d9c16b02ca 0xfe01f8367108e 0x8a023c8471171 0x21e201fc03f0836) (w 0x197a11fc5f31036 0x8c1f9866d082e 0xfc20c4241807e 0x13d411f873a84bf)) (q (w 0x1ce4218845f1272 0xc643fc87fb07c2 0x8fe01f802307e2 0x1154246845d10c1) (w 0xa8c473842b0e76 0xf8418c825f047e 0x1fec3f183f10ff2 0xfb41f78829051e))))))) (q (q (q (q (q (q (w 0x20fa11fc03f0046 0xfbc414823f117a 0x216a11fc023007e 0xf4c18a842304a6) (w 0xf84151832905a2 0x20a414787fb0fc6 0x8fc12083ed07de 0xfc401f87f9091a)) (q (w 0x198c41342e58046 0xa3c3fd82a50b0a 0x8c1f683ef1052 0xca4152c03f047e) (w 0x10bc18a83d306da 0xfc41f6873b05ca 0x1fec01188290fc6 0x1b3a172c03f047e))) (q (q (w 0xf84152859701f6 0x8c1f8803f0ff2 0xf7a07dc23f0482 0x1142c2836d0db2) (w 0x131c07d848b090a 0x171c40d85f109ea 0x1ce448f845f0b92 0x27c449084230522)) (q (w 0xb9417688ed11ce 0x1f8c1f683ef07e2 0x8fc3fd80231052 0x22f401f883f04be) (w 0x8c1f7803f1052 0x205c0af89fa807f 0x20e41f082090856 0xeac3f58a050086)))) (q (q (q (w 0x8c1b987cd129a 0xc3c29f40fb807e 0x253401183730512 0x23541cf415f807e) (w 0x13d42fd86830aee 0x26c01f82070896 0x57c147837f1126 0xad44fd843108be)) (q (w 0xdcc3f58a050992 0xeac07d88390046 0xfc02187cd129a 0xc52021c0230836) (w 0xc4c3f2839d085e 0xe0c20e88b9134a 0x1fac3e68043129a 0x26b401f802306e6))) (q (q (w 0x106c01f894d0f9a 0x230c1fd40fb8046 0x8a0afc591062a 0x8543cc4209883a) (w 0xe3c18988df0522 0x81c3e68023075e 0x27ec01f894d1072 0x8240af8423085a)) (q (w 0x10c1b980230fd6 0x1f341d5803f01f6 0xfc3e683ad007e 0x19d44ee87688047) (w 0x2384011403f8eca 0x3ee011804384d2 0x2284408415f8842 0x98c387420785d2))))) (q (q (q (q (w 0x826011883304a6 0x143211fc9f90ffd 0x9061d28809123a 0x81c4c4839d0f19) (w 0x233410a87f7074a 0x232400888cb075e 0x13e4442845d1176 0x4d447d858b0f0e)) (q (w 0x232c1d788cd042a 0x81e17488c90022 0x97e00882a70dcd 0x19cc12981350ffd) (w 0x22bc152c7630f3e 0x22ba153c3f307e2 0x8541538367108e 0xfbc0aa83af11be))) (q (q (w 0x15f43884155874a 0x125c42b86b8854f 0x1ffc26a84d3054e 0xf842c4881b0a12) (w 0x162c3c384f904a6 0x1014208813511f6 0x1fdc3f582e91172 0x237c0aa88c9042a)) (q (w 0x81c0af825f075e 0x22e420284110fd6 0x57c12f81550fee 0x4bc129823e82bf) (w 0x18e2103c023027a 0xd8c17b423f827a 0x1f2c011425f8512 0x57c3f988d1115e)))) (q (q (q (w 0xa9e20a873082bf 0x8a15ac1350c35 0xba60d182e584d2 0x19d4246845f10c1) (w 0x27e42b982530cee 0x18ec428863685ef 0x20dc45a82d10c6a 0x4f42758499007e)) (q (w 0x4409781390276 0xfe174815f0046 0xc4e011806700f5 0xc4418982b505ed) (w 0x1b8446f83e1081a 0x8c45a801109d6 0xebc24c89a50bfa 0x57c01f89070842))) (q (q (w 0x8fc011403f85d2 0x22d436f423f807e 0xfc11f8421134a 0x18c201fc15f0046) (w 0x6ca11fc023027a 0xebc1f088df042a 0x1bbc498823f0842 0x4401f828b0ebe)) (q (w 0x188201fc2e902be 0x10c21041b385ca 0xfe01f80230fd6 0xfe01f82e50dad) (w 0x27e431d856d0c35 0x17f415a88368087 0x13ac174850d11be 0x4ac21042e98022)))))) (q (q (q (q (q (w 0x19c45a83a505d2 0x57c0cd8023065a 0xcb40338639075e 0x4ae0af80230336) (w 0xe8403d810700ad 0x21bc09e8067065e 0x5a414586310046 0xfe0af803f0256)) (q (w 0xcaa02bc15d08c9 0xf5c1ee839d024e 0xa0445784210046 0x1082083c03f02be) (w 0x41c3778155047e 0x2a01fc03f0022 0x4401f82af04c6 0xdf409481078046))) (q (q (w 0x8c210813b078a 0x49e08388af007e 0x4a600882e50851 0x4a415b83d3108d) (w 0x108421f8165087a 0x181a094c0230276 0x1d6c3cf83090f2a 0x10f447687570252)) (q (w 0x44377875f0516 0xc5c40e876307c2 0xf1409d842102be 0xf1c011803f051a) (w 0x18e201fc127020e 0x55c02b40438086 0x41e1d5803e80af 0x19aa093c2a70e81)))) (q (q (q (w 0x1cb2094c66d082a 0x2362095c73d082a 0x576011815584d2 0x1cc3104107820e) (w 0x8c16187ab00ce 0x41c01f8287050a 0x1ba420a86e6807f 0x105432640738022)) (q (w 0x87c42641078c96 0x1bf20afc16b02ca 0x2c20a80a906ca 0x1c3a0cdc0730022) (w 0x87e33387091046 0x22f418883130c55 0xeb415787f30ffa 0x8fe01f80fb0842))) (q (q (w 0x1084008815f115d 0xfc07d83c1077a 0xb94121403f847e 0x13ac15a8042847f) (w 0x90e20d803e8087 0x8fc142c593007d 0xfc11f83410c62 0x22bc07e42a791ba)) (q (w 0xa9c01f82c906ce 0x4e4103861a856f 0x13ac31c8023027a 0x8c09e813b0022) (w 0x206c35b8504840f 0x123426484f70be6 0xecc02188de85d3 0xc2c1f683f3068a))))) (q (q (q (q (w 0xa9c01f801107c2 0xebc2754043856e 0x18d2184c01105ef 0xa9a174c30905d2) (w 0xba431c43098f8a 0xd1431b830901f2 0x8c02180fd06ba 0xadc10382a7007e)) (q (w 0x3e61a2863a8087 0x81e153803f07da 0xfc07e835d01f1 0x10e0218207054e) (w 0xa1c14582691285 0x163a021c0230086 0xfc440480fd06ce 0x10e153803f0086))) (q (q (w 0x10c1a08631050a 0x92c4d94043807e 0x10e1d6804281f3 0xfc02188d10dfd) (w 0x1f8a103c2a707da 0x81c15bc3410c62 0x1bf2103c03f054e 0xdf437f42e98722)) (q (w 0xa9c01f88d101fa 0x6ca021c2070086 0xfc02180fd8682 0x6ce17a88d68087) (w 0x4aa103c8af04bd 0xba2094c1290336 0x1cfc0958415042a 0x4403981270016)))) (q (q (q (w 0xd9c173804680e7 0x8fc0ae80430f52 0x8244e040478486 0x21cc38686670e16) (w 0x1c3c4458772824f 0x62409386f90cfa 0xd141868485056a 0x3b41d288b90ef2)) (q (w 0x8c07d87c501a2 0x90c11f8043007e 0x44275804700e6 0x3ee09787da80e7) (w 0x42c1ed808b0131 0x97407d82a501da 0x1d7c3b1879f0e0a 0x1cc0b58169051a))) (q (q (w 0x11c011801109d6 0x302039c243047e 0x1324329804309d6 0x4432281c10cb6) (w 0x41c32e86470cb2 0x1ce11f804700e6 0x57c1d681b3007d 0x22f2039c0730022)) (q (w 0x98c039408b9336 0x3f401f40738046 0x1df4142407380e6 0x1ca04cc04305ca) (w 0x3060118155075e 0x4413180990015 0x2402008c0c10046 0x4415788ed087a))))))))) (q (q (q (q (q (q (q (q (w 0xfc03980c10672 0xc3424040118086 0x442c7803e80e7 0x26600883f11012) (w 0xfc440483430045 0x4a408340c18022 0x30401182630132 0x6aa04cc047047e)) (q (w 0x26409d83af0116 0x8fc1f88809008e 0x3f402180110046 0x4d43334011807e) (w 0x231c3a740238c8e 0x10e42b8748807f 0x186a023c0110b01 0x28c329408b8262))) (q (q (w 0x38c1e640998dde 0x50c31240c18022 0x3f6125885681f7 0x19ba083c0810391) (w 0x18f2093c68f0262 0x8a442b41298266 0x95430084771106 0x240c3d787910bb2)) (q (w 0x10a095c011091a 0x15fc45840438496 0x164420641558022 0x5764cb842d061e) (w 0x66e008826900c5 0x4aa0d5c24b02a9 0x4447f412b85ae 0x93c06c81548367)))) (q (q (q (w 0x26244c0892081b3 0x24fc0d541558022 0x7261f081ab8336 0x23ec2c4881b0085) (w 0x193c337821b026a 0xf840ae81c90e9a 0x1d5a021c3af075a 0x265c1a4824b0366)) (q (w 0x11043a28727108e 0x10e1f080430d02 0x2862094c1310251 0x193c337821b026a) (w 0xebc1f081ab0e9a 0x194a0aec011075a 0x1a043af875312aa 0xebc1d6804302ba))) (q (q (w 0xb5c43d40438022 0x162c44f857882bb 0x86c09a82750b0e 0x19f43a783e11066) (w 0x1dd432e8011007e 0x1d8c1d683af0d02 0x24fc117403f8086 0x6ae1d587ea8087)) (q (w 0x101c01f82230fea 0x108c0ae403f807e 0x18041a485d3062a 0x199c129821f0366) (w 0x6ce37e87090e1e 0x6cc0e4c2610345 0x6ce4fe83e1007e 0x4a431f81350cbd))))) (q (q (q (q (w 0x7264fe81c88413 0x140c2ea84c70bc9 0x87e16b892b10ca 0x254a0d9c3a50365) (w 0x44371851b0426 0x189439981208447 0x1a1c06b851b0f5a 0x44333822304ce)) (q (w 0x88c1d780228447 0x1c3c206830b0622 0xfc386841d007e 0x1abc0d14223874a) (w 0x103418783050446 0x68e4fe81b3074a 0x1c020d9c1310cf9 0x68e0d1803f0392))) (q (q (w 0x24aa0e4c011043d 0xeb40d1421f8022 0x88e00880628347 0x984031422984c2) (w 0x5de0bb8522847f 0x90e38082610da5 0x1bf438483e10391 0x4401f823f0e1e)) (q (w 0x72413087008393 0x7260e486d3007e 0x117c29683710b31 0xdbc38381eb09a6) (w 0x177c2f8815512d6 0x24ac3c888211036 0x1a9c38286e30426 0x1c3c38686fb0e06)))) (q (q (q (w 0x17f415c82650022 0x68c1f08401080a 0xfc37e81c90e0a 0x18c130801100c6) (w 0x25a031c3ad0022 0xfc12140978022 0x1c140d5406380c6 0xfe114803f00c6)) (q (w 0x1872031c2610d91 0x4408f408b8116 0x48e0088122823f 0x4820aac0110729) (w 0x4409241218022 0x68e00883ce824b 0xe620e4c0110795 0x441cd423f8022))) (q (q (w 0x97600883968487 0xc8a133c01107a1 0x4419242858022 0xa9e0088320854b) (w 0x212a157c011064d 0x4447942b58022 0xba6008890a85cb 0x1e4217ac01112ad)) (q (w 0x443cb43058022 0xc46008851a8613 0x1eba189c0110fcd 0x4448143198022) (w 0xc860088948863b 0x1852191c01112b1 0x443ef43258022 0xca60088486864f)))))) (q (q (q (q (q (w 0x178a169c01105a5 0x440bc432b8022 0xce600886ba82f3 0x24ba1a1c0110f45) (w 0x4444e43618022 0xdc600885ca86cb 0x252a1b9c0110701 0x4412c437f8022)) (q (w 0xe06008855c84b3 0x21921c1c0110d7d 0x44431438f8022 0xe5600889628723) (w 0x24a21cbc0110971 0x4429b43998022 0xe6e4a0823e8023 0x67e4b4819f0d09))) (q (q (w 0xace35084df0565 0xb4a1cfc80f0485 0x1e044b242d38faa 0x9a436e43a1823e) (w 0xf3627489ea8797 0x219a1e7c0d50241 0x47a1e8c377010e 0x1fe04e80cd00fe)) (q (w 0xc4204ec3cb0d31 0xf7e09283cb8f5a 0x2720fac40703e9 0x1d6c27286790262) (w 0x206c10f409d8c6e 0x4cc13486988803 0x27636e809d0cb2 0x101616482c311cd)))) (q (q (q (w 0x99a206c35104cd 0xd1421044118a8e 0xd441214413827a 0xe441d08700882b) (w 0x120418182948723 0x10662f58312882f 0x36220dc0a504b9 0x70417a40d987ce)) (q (w 0x10a609988f0883b 0x90a225c9410631 0x100428244559282 0x99c16e860488bb) (w 0xa4c41083e507c6 0x12ec10f85030536 0x10d419c42dd85ae 0x53c23c43e58876))) (q (q (w 0x9dc16e44658296 0x11941a884bb07ca 0xb7616b821f0baa 0x99c092831f0485) (w 0xc7e2fb8310824b 0xc721f2c77f023d 0x123422e44658bb2 0x11de09d87e888bb)) (q (w 0xcb419782e1128d 0xefc3f5447f867e 0x2042934487805e 0x9d40ff820303c6) (w 0x12e6188858d0aee 0xf320f1c1e30a4d 0x131c154416782ce 0x2c13086d08553))))) (q (q (q (q (w 0xf362d183188017 0x99a25dc067065d 0x100428444cb85ae 0x48412b823089a7) (w 0x1f5c18c85330646 0x6ac4c34231843e 0x1bdc44286f08357 0xcdc19a859884af)) (q (w 0xcde1cd8318866b 0x7a4434439b8532 0x33c03f80cd0026 0x92c26940138246) (w 0x336264836080ff 0xf6a067c3ab0481 0x24d20f4c3d7140e 0x4c13a42418262))) (q (q (w 0xd861f282748027 0x19da1f2c46508f1 0x17d434744658262 0x1c3223cc40f047e) (w 0x49c3d944d38426 0x4c433d44dd8e02 0x13e6125845c89d3 0x1fb2281c1c10641)) (q (w 0x201c46a451b8fb2 0x1c62291c0a9047e 0x149e13c827d08e6 0x99437a82130729) (w 0x1eea29bc77108be 0x1a429b87650556 0x1d6c19d83a68a6f 0x28c1cc874a8a7f)))) (q (q (q (w 0xed41d3865905c2 0x1d6c29b853f065a 0x99437a8069013a 0x9a434c82610e16) (w 0x1dcc1f080fc8a6f 0xd243b5810d07b6 0x1d2c1218679004a 0x26ac05a80d101aa)) (q (w 0x9a437a86990866 0xcbc148809d04ca 0x14141bd84d681fb 0xc14300824b00fe) (w 0x14540d0848289af 0x1cf41a080fc8343 0x196207ec53700d2 0x14de3ad821109ca))) (q (q (w 0x89c292810305e9 0x19e429b8275048e 0x1d6438d80d501be 0x66c34c809d0d7a) (w 0x155a29bc3050b0e 0x182c294822f048e 0x48405580b100b6 0xc4429a87ad0646)) (q (w 0x250407e872d0a6e 0xc4418c86010f5a 0x1af43ac871b060a 0x1bd40cd8699013a) (w 0x1c2c36e863704ca 0x8bc1238524813b 0x142a07ec1190206 0x3f419182f50112))))))) (q (q (q (q (q (q (w 0x3f618885350c16 0x1da0edc2ed03b5 0x28c1cc40778606 0x101c0a084208607) (w 0xee41df850c8a17 0x1ca40ef87208a6f 0x14fe391872d0e56 0x10522a3c9511179)) (q (w 0x107c19744158532 0x65e0cb8482883f 0x14921e5c3cb058d 0xd0408744838b66) (w 0xaf4252455d8286 0x146c17442bb8576 0x146e1fc84e6894b 0x24241c2858f11e9))) (q (q (w 0x156e220855a8adb 0xffa2b9c4db097d 0xa2c4d843ff8512 0x15e6187879a8517) (w 0x562110c8310441 0x85429141598296 0x14de1e085368a47 0x11e21e8c27b07a1)) (q (w 0x19c1964479871a 0xeb406740678682 0xe062788380819f 0x39e0738031059d) (w 0x188a2bec2130d09 0x1834196457f890e 0x27d41ee45818ef6 0x48a0d5c3f10356)))) (q (q (q (w 0xd443c945858136 0x193c05186ea8b13 0x191c10d870c8b1f 0x164e10a83088b23) (w 0x672265c0e30995 0x75c2624595937a 0x15f434d41d786d6 0x134e26986e28b2f)) (q (w 0x19603281a907e9 0x1d340d4c2130bfd 0x1bf4181864a8b37 0x16ce34587230dce) (w 0x20cc33382530e1d 0x138e2718a0a8b8f 0x12222e4c29902a9 0x88a244c4810ab6))) (q (q (w 0x66c0cf455b93da 0x1bc405486548b97 0x17422e4c5c904ba 0x137c0c942f385e6) (w 0xdc0ac41938912 0x10a244c22f045a 0x208a021c65f0492 0x100442b44df8802)) (q (w 0xbc1df89a48803 0x22bc21045d18082 0x254445c45d7877e 0x101c46988b68bb7) (w 0x1a741f084de8bc3 0x1a4c2fe865f0fd6 0x137c34b40218042 0x1a742fe865f07c2))))) (q (q (q (q (w 0x1a1a26fc6930fd6 0x94c1b245e38452 0x1a641f0869b0bcb 0x197c01087eb0d3a) (w 0x1a722f7c6930bfa 0x17f432f87eb04a6 0x1abc11145f38d26 0xc9434381c905a2)) (q (w 0x22bc347821f1042 0x17f432f83110a6a 0x17cc284848b0d32 0x8426f83050c02) (w 0xf8434987eb0d3a 0x137e1d6800a8393 0x1a3c2f781c906a2 0x25c0108699115e))) (q (q (w 0x65c11140218d26 0x208c28486970916 0xc94343843104a6 0x180434c831904aa) (w 0xf841888535060a 0x1fac34e88af0d1e 0x8434985fd0cbe 0x8406c85e28043)) (q (w 0x17f4347869d0cbe 0x8634988af0fd6 0x65e34981310ce5 0x35e06b893f0ccd) (w 0x72620386730fd5 0x1c02284c7050fd5 0x19aa06bc93701ae 0x84432745e38492)))) (q (q (q (w 0x17ce30b86ea8bdf 0x8fa2fbc48b12b9 0x1c4f945f98536 0x180e10d863c8bf7) (w 0x1f420d0c4950341 0x10240c84495885a 0x1c2421287068323 0x259c202828e8c0b)) (q (w 0x181e2d182ae880b 0xa3a305c3bf115d 0x99a306c7bd059a 0x162431d461581c6) (w 0x1a5a2c4c62d0c72 0x185e34a868f03be 0x18ae32d81330d35 0x1212318c94104b9))) (q (q (w 0x88a022c2f1008a 0x1744111463780d2 0x4a4045866b0ce6 0x171c18f41298cbe) (w 0x5f60f0817c8c9b 0x19bc33685830765 0xce41a4834f069a 0x125c29685c5084e)) (q (w 0x19cc1b280cd03ca 0x19dc33486610ce2 0x13cc30184c9071e 0xe3e264834309ee) (w 0x19ec1c783050be1 0x19cc017861a871f 0xb921c7c38f07c2 0xe3e33d838f0c06)))))) (q (q (q (q (q (w 0x4b227bc6090841 0x2432030c0eb00c2 0x1ac0ab836b017e 0x1ae21e885900de) (w 0xe8a030c13700c1 0x12fc2618451011e 0x4f4312406f89fa 0x53c30986b8817f)) (q (w 0x17b426b40eb8296 0xca429684ab026f 0x1764246824d08ea 0x11741888535063a) (w 0x14b409b413d8496 0xdc408a8200826f 0x163410681b90bfe 0x45612583110aee))) (q (q (w 0x22643f680e307d5 0x14b409b85bb0382 0xbfc12583110a6a 0x73a126c11500fe) (w 0xa9c0aa872f102e 0x25042d184710952 0xa9400a823e85ff 0x21c16f83590a52)) (q (w 0xbfc25a887b0792 0x166415e84610ece 0x168c3ae871d0d82 0xc742ec83191282) (w 0x11741bd821f0bd2 0x62c246807f0496 0x21e2d2859d0e1a 0x9fc17e84250601)))) (q (q (q (w 0xc742ec84a3010e 0x123409b852d00fe 0x1d7436085570e1a 0x62e134869a810f) (w 0x10ac043832b049a 0x88c25381c11132 0x1d74360813d026e 0x11741bd83110a6a)) (q (w 0x1db4246807f0496 0x62c36f407f8e1a 0x1fe386807f022a 0x178400d80510329) (w 0x101c2108951068a 0x146130809c8037 0x374191808304cd 0xbe2041c31904aa))) (q (q (w 0x14436e404f809e 0xc8c113820080a3 0x21e18885770146 0x49204ec211063d) (w 0xc7a08ac353015a 0x14b4482845d03ce 0xab40388330824b 0xf3443f413d85da)) (q (w 0xc7c11382f48317 0x86c00841958646 0x39e073811e847f 0x129c28685b70685) (w 0xc72126c65b0ca6 0x9fe280831511c6 0x121402281b112d9 0x1fac24985150b5e))))) (q (q (q (q (w 0x934028827f0cba 0xa441ce865508be 0xb8c4d487e5065a 0xe9432988b90756) (w 0x11632583ad0cb6 0x196c1c1809709d5 0x12620d8c655075a 0x192c0d883ad094e)) (q (w 0x4bc2c2890c849b 0x1974492882b096e 0x108c035887b0c7e 0xc743d685d9105a) (w 0x195c1d583ad0622 0x16418382d10556 0xcf40d887e510b2 0x194c45c864b074a))) (q (q (w 0xcf4022824d00a2 0x1161d286530c96 0x18f44cb85e500a1 0x17f4457830f0cba) (w 0x1ae32983e10fd6 0x14941a785510a89 0x1f82126c4c9092e 0x79412680cd07c6)) (q (w 0x17ac32886490c82 0x5f2066c4630626 0x14141f184970a9a 0x192432080cd0a0e) (w 0xc1430084c90ca2 0x33623183130bd6 0x160c1a4839d018d 0x17ac27980cd0c9e)))) (q (q (q (w 0xb9418283130be2 0x22e417d80510992 0x6c4222846f0ca6 0x2622063c3ad0cb6) (w 0x140406383d5073a 0xe941d583ad0ca6 0x13ac3ff40c78362 0x6742108265025e)) (q (w 0x105c0d082eb046e 0x131c240881f048a 0x124c28a80cf085a 0x31c32e850d0516) (w 0xc5c0d8806b074a 0x22e41d6865b008a 0x190a035c3ab0ca6 0xd9c40240c784c2))) (q (q (w 0x1420bec4c7019b 0x117426384c9019a 0x22bc32383ad0cb6 0xc4429a83ab0ca6) (w 0x92c0358657018e 0x190a066c0c70c8e 0xd9c4bf419d84ca 0x6ae1d583ad0356)) (q (w 0x704184817d00a1 0x88c132864509d6 0xc4429a865b06e2 0x18f42ed861882fb) (w 0xeb40be82490363 0xeac45780c70c8e 0x33432e81ab01a2 0x67427540cd8ca6)))))))) (q (q (q (q (q (q (q (w 0x10820bec65b0022 0xeb40be812f11ee 0xeac32987eb074a 0x123419381b082fb) (w 0x193c16b817d0cba 0x194c0638647019a 0x116022806b0cae 0x1452035c4c908b9)) (q (w 0x9cc27a40c78476 0x5f64f28050819b 0x324030419d8522 0x32619d88fc80c3) (w 0x1120d5c9c500a1 0xfc41ed41b18146 0x8ee262805083cb 0x142103c20700a1))) (q (q (w 0x2d4005424d932e 0xa963e4805084ff 0x62a0d8c1b11275 0x159414e8563057e) (w 0xb5c1f2818d06be 0x1420c6c3131156 0xf04104429d8bf6 0x118c1398394855b)) (q (w 0x65c010802e857f 0x8610483bf0116 0x9cc29684d50611 0x9c44b583e30b32) (w 0x19c41828601057e 0x49c09886610cd2 0xd140d982fb0bae 0x8427484871202)))) (q (q (q (w 0x22c0cb812f0772 0x1862010c2ad0412 0xce20cbc61d0266 0x2202138c3510992) (w 0xb6413342ad81c6 0x37408a42bf81c2 0x7041068488822b 0xb7e1b3805085b3)) (q (w 0x1420e8c1d100a1 0x12fc02842eb8982 0xc06261805085ff 0x10aa183c42d00a1) (w 0x136c028430f894e 0xca61b18050864f 0x142198c36d00a1 0x129c218433b86d6))) (q (q (w 0xd3e4728050867b 0x14218ac31500a1 0x1e84028435987ea 0xd8e1ff805086bf) (w 0x1421b3c98900a1 0x262c028436b8f1a 0xeae25383c286db 0x266a1dcc6a100a1)) (q (w 0x129c4c343c3894e 0xf361ea80508793 0x83a1eac6db00a1 0x1ef4028420f894e) (w 0xfae308805087c7 0x1421fac9c700a1 0x248402841ed83da 0x10ae493805087ff))))) (q (q (q (q (w 0x142216c6c700a1 0x205402844318b52 0x11c625387b088a3 0x14223ac9c300a1) (w 0x474028448192de 0x12162768050823b 0xe020e6c1cd00a1 0x24740284381894e)) (q (w 0x7560ea8050892f 0x15e211ac23500a1 0x1f440284499894e 0xfe01f80508947) (w 0x14212fc25f00a1 0x36402844a98f52 0xace159805081b3 0x142255c57300a1))) (q (q (w 0x129c27344b793ce 0x1306253853e897f 0x15b2261c4a70a35 0x129c29b44c5894e) (w 0x135e2ac8050894f 0x142032c06500a1 0xbcc02844db89c6 0x75e0eb805085e7)) (q (w 0x1420c9c19300a1 0xb3402841918322 0x125624a8050859b 0x142271c60d00a1) (w 0x1bc02841d983b2 0x1be305802e80a3 0x184a273c249063d 0x4d418f44e9884a)))) (q (q (q (w 0xb4e16985cc89db 0x13d618e842513dd 0x141e38481790e0d 0xc22286c45f0b55) (w 0xb9228dc301098e 0x14de37b86f909d6 0x5ee158817b08b1 0xebc02284eb09d9)) (q (w 0x1b8c3328249075a 0xfe41d544598452 0x15fa276c28905ce 0x15162e5853f8dde) (w 0x2c18c89410582 0xeaa2a6c4590dd6 0x19121d5c3d706fa 0xf2411f84991202))) (q (q (w 0xfc422c86ef0dee 0x191433281350a9a 0xfc41e484991202 0x1566377854d08b2) (w 0x1bc22a2c4590a89 0xe6c27e83370c1e 0x13b4373850f061e 0x156445e897b0932)) (q (w 0x15341f883ab0a8a 0xeae22c800b0dde 0x166443b80290dc5 0x1b9c19182930d0a) (w 0x1bb41ed84bf01a2 0xc142c386e50d46 0x9741a68349066e 0xf04322813505f6)))))) (q (q (q (q (q (w 0x1bac37788bd07de 0x2c18c89410582 0x188a014c66508b2 0x1bbc1f782938826) (w 0xc9413186e28827 0xf040cf84130dd6 0x1bbc01488bd076e 0x95418286010cca)) (q (w 0x1be418885350632 0x267a014c4590756 0x1a8c129821907d2 0x17c430086650dca) (w 0x1bdc17287b7060a 0xa61d586f90052 0x1474044853b084d 0x71c12585250aa2))) (q (q (w 0xe4c3c98339088e 0x17ac37286a30dda 0x13cc18885350626 0x86426483050be2) (w 0x2ce05680b305ca 0x3cc37984f90dc5 0x11e40aa83c30692 0x24141b240f38016)) (q (w 0x9741a685990b72 0x3cc15e80b30582 0x240400585fd05f6 0x1a8c37683af077e) (w 0xa408086ef0dca 0x13cc18c89410d0a 0x13ac26483050be2 0x188a059c4f105ca)))) (q (q (q (w 0x1bbc05986f70a8e 0x34421440b38052 0xb041a486eb07b6 0xc6429989410836) (w 0x101c342800b12d2 0xa405986f90c8a 0x3cc2ed862281e7 0x1be42bf80290dde)) (q (w 0x188a059c6ef0166 0x3ce01486ef09ca 0x71e09c80ed03e5 0x69c01e807500a9) (w 0xf6084810b025a 0xb4444388c10dcd 0xf406880e9081a 0xa4400e809b013e))) (q (q (w 0x250412a815504ba 0xe1c005831906a2 0x1bb41448375074a 0x71c37586450d46) (w 0x4e421086ef01e6 0xb0200ec0b30052 0x74149403d8896 0x14da00ec0b30dde)) (q (w 0x744598407021e 0x2cc09c86ef01e6 0x1ac37c401d8052 0x1563c286848053) (w 0x1bbc27286650262 0x1d6029890080d7 0x152035c06b0c45 0x15603586450266))))) (q (q (q (q (w 0x23c407084eb0025 0x1a8c37680cb014a 0x1a12009c0550dca 0x95a035c01304c6) (w 0x27e18285f109d6 0x57414884230f4d 0x81c37540a58316 0x27c27186f3014a)) (q (w 0x1bbc37c831d0bb2 0x95a04fc6e7003a 0xf8c27582750f12 0x27c0c88363048a) (w 0xccc16483450682 0x151c272895100aa 0x68a04fc6ef003a 0x29c47c82af12ee))) (q (q (w 0x1a141a583530136 0x4c2e482990736 0x161c32286a30dda 0x168c29983050a7a) (w 0x1bc418c82551282 0x1a140cf82b48027 0x1b9c3d584bb00b2 0x15437784e30026)) (q (w 0x67c1cc40138016 0x1b9a052c0550d0a 0x18417c80670256 0x1be400986f3014a) (w 0xb0c1f986eb080e 0x10841f088c50572 0x254400e809f120e 0x1bbc27285db0a8e)))) (q (q (q (w 0x1ac32240138286 0xc1429e85870016 0xfcc37583190a66 0x176c2a3809f0842) (w 0x4c371814309ca 0x234c4e740138dde 0x1be4125831e80c3 0x188a033c6e300aa)) (q (w 0xb9c25440138026 0x27e0e4851680d7 0x2964c6829f0d0d 0x29e10089e103fd) (w 0x6ac251808f0901 0x31c477408f87ea 0x22e418a83ef1112 0xf540d582df075a))) (q (q (w 0x10ba059c6ef011e 0x1bbc1d182b1092e 0x7a2063c0b305be 0x18c06380c30026) (w 0x13ea003c2df000e 0x1e1c1538473093a 0x161c2c5859f0ba6 0x1bdc1d784eb126a)) (q (w 0xb9c37386f3075a 0x131c1c2828f05c2 0x199418082910586 0xfac04886e30746) (w 0x1c35281cd011a 0x12a41ed82d10096 0x108c16f86ef00aa 0x1e37782390166))))))) (q (q (q (w 0x67c377806f0c45 0x2022025c0070226 0x123427a406387e2 0x92404f87628167) (w 0x110c14382450496 0x101c12d409f8882 0x110c0b585111012 0xbaa061c44102d2)) (q (w 0xebc04c40c7836e 0xeb42e782030133 0x1bbc0b4816b02ca 0x82c42685ce81d3) (w 0x3ce0b4816502d6 0xc42084c3c102bd 0x3a439b410b8aee 0x1bbc079810b131a))) (q (w 0x8a438240e9812e 0x110c21e83b90382 0x2d42bb8201051a 0x5a407985550622) (w 0x25c377816b02ca 0x80204cc0970132 0x110c21e8099018e 0x26604b86ef01e6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(3,986406528108871734),(4,1035926881885814886),(5,14362787926),(6,1026919682631098536),(7,5132014178744612506526785484234889),(8,1139531660124422176),(9,12215099446),(13,76473192193775871242510481),(14,12214755382),(16,10604478497),(17,837755302798901281),(18,1058466322915647630),(20,76169041795563252294844470),(23,125359090770065),(30,63228026216470),(31,995415378846400626),(32,113813010899089),(33,94906506713487256041439262),(34,14429650968),(35,9150404802557564420126),(37,8080493622092751953943),(39,70730204146717879035895949),(40,75264229494198740293148786),(42,12214255649),(43,1135036308512653446),(47,23576488605835282509545478),(48,9150688563429285036184),(49,16980418779),(50,1139547609687761010),(51,1135009372893020214),(53,8670960626972464095346),(55,125359023661201),(57,1058470171273437386),(58,1026907036972097677),(59,7564079388915934544008),(60,819754100241850514),(63,9150639005135713271863),(65,409868250168680467),(67,18438295717155610491609113),(68,117570471193471488694116358),(69,86871888756769),(71,68917110632761708053446770),(74,950361788171845811),(75,183),(76,1396241793196900383),(78,32989040082969),(79,15368429627),(80,36272091640017462015500322),(82,767579045237236939775961128998),(83,11438305440069220491314),(89,563013182521401386),(92,118477903405421912725274630),(95,102265387212858),(96,12765561280206010277919),(97,16980418746),(98,1139547610224918688),(100,7637875372410832822414),(102,1693419988130267169),(103,1139539913106743511),(107,8043618172539943247899),(108,563012631691485213),(115,26125345419253054536899987026500122338348176130054),(116,15368241183),(117,1630431714076123171),(121,15369420857),(122,136904500191439),(124,37783174879837282938126358),(125,102265387196474),(126,16616688732438838041762871605100363782),(129,117570471175457090184601610),(130,136904500289693),(131,4206308038458818846743),(132,16711983286),(134,1139531116342124698),(135,1121521665500774557),(136,921139219441970303187357696050),(138,856757880895007686586643243027),(139,14362001441),(141,61479310120983581885907998329176211490),(142,9335174026812368273522),(143,1288047087694594070),(144,1288047087694594062),(145,1288047087694561294),(146,15089999661078417784864),(147,981871590655082529),(148,711654508266266652),(155,309521281802277600145097261090),(158,8670956121173276352647),(168,91819019944070),(169,94018043199622),(171,124804368777350),(172,477436539572674570),(173,14228791503),(174,13356005718149586182223),(179,1139547610627408053),(182,194621209362531),(185,215507903242246),(186,161635054706694),(187,1121523314097250473),(188,517972787932479526),(189,1044962121572753543),(190,1058472919313989746),(193,819750800968704134),(194,38219138714800128892264596842663231622),(195,117112015798416),(198,1193230081073897613502191620003075063078338570),(199,163834346430474),(201,9187537018878160076914),(202,2176968032515577339926),(203,86871620321313),(205,159),(206,1058472917166080071),(207,963870386419859479),(208,1139539913509404845),(212,11806479223651947700256),(213,1017933926738837618),(216,83566574952471),(217,1134992876326101023),(229,11289920815357093109778),(231,14362820694),(232,99517816004722),(233,1058472916629209118),(234,1017931725567844466),(235,1017931725836279922),(236,9335106468968190828658),(237,8670996659618042208395),(238,1139539913106628796),(239,111829881547431942942285874),(241,34458075482583139919085586),(242,139102919475354),(244,66499000698567076326113426),(246,9187577556224219463794),(248,139102986346675),(250,1139536062668079261),(260,86871888822305),(263,1121521666239316083),(270,120410483171473),(271,416),(272,1053963273782313099),(273,174),(276,187),(277,7505387856700126030729720984199195),(280,16616688734915927710245041187701604370),(281,113648361943039489184948280),(282,1017933924591100018),(284,125359158419671),(285,124258908258418),(286,1540278906819895327),(287,1139531660124225561),(288,1441184320109928477),(289,1540278906820018198),(294,71335294367430789385797746),(298,3514715),(300,517946946456313882),(302,188022327492630),(303,8634067138824910782578),(307,1558295504352788506),(312,4612231017210795745367),(319,963870379506655255),(320,1026941125993816267),(322,1504246261309063182),(325,139104597401805),(330,8707921672962785788108),(331,282270278373146871828672757766),(334,8486470661086043594866),(335,11437499272096421175334),(338,1139547609016713330),(340,1693488158186725437),(342,11585118278274758623263),(345,5050884560279532621497785340199026),(346,17594266599438),(347,121510733422799),(349,202317387866183),(351,12765556771658379026443),(352,1540294300586926102),(354,65894353330339971014918343),(355,10551947470165694996494),(357,12618090908207934595091),(358,129208120057970),(359,10551929453568162258958),(361,37782326473739374294351901),(364,777461105199692869803893530679),(366,37783175096029308653264927),(367,120410953375858),(370,68727597850680),(372,10551803340134145040406),(377,8670956121169920614514),(378,30790016974870),(379,136353871740985),(382,1630361895557636173),(383,134155586912370),(385,3357573164031870754841),(386,413),(387,129208120270962),(388,8121122872),(391,15705333875),(392,432),(393,420),(396,428),(398,424),(399,4026990624),(400,32438948806682),(401,17594266632214),(403,139104933027954),(404,120410819158130),(405,68726658236496),(408,120410684416114),(410,15052993570294656000066),(411,5839044630),(412,63779392733266),(413,118211661160562),(414,15436898419),(415,1026937277300465809),(417,8121122919),(418,125358554357905),(423,1017933926604423282),(428,1139547610761887858),(429,12470512451469814947858),(431,139104060350578),(432,2213861508018545573910),(433,139103926132850),(434,563016481593065532),(435,623996741871657937073956601970),(437,1058473471284658290),(438,1062978720179503218),(439,113648177664765879021682744),(440,32989308665882),(441,68726658187306),(447,32989308600346),(448,1135033558055673912),(449,8121016376),(452,76473745623141674552754376),(453,1035948325181448397),(455,1116978477884399644),(456,86446239720617418101612566),(458,8121024568),(459,188030850195478),(460,409860003831472150),(461,56630687948822),(463,1292580927314640918),(464,86445058993852977741291542),(467,136904500240588),(472,1121523315976560841),(473,125358755643545),(476,9003029041347177382002),(477,136904500150425),(481,1058466323318284403),(484,1139547061006073971),(485,409860003831472142),(486,74962071826278523992588402),(487,10551803340134145040398),(488,2028471242300489109506482273075206),(490,15168348274),(495,17044175241230),(498,58830449360938),(501,990912325082046578),(507,1026942225773822109),(509,1135036313882042570),(511,9298217486069330952306),(512,68726658138172),(514,1058471271456170188),(517,9335169515515353694236),(519,1540294300586926150),(520,1292583126337929242),(522,103367400792108542871592982),(523,8707921672962785812686),(524,371),(525,1540278906819698713),(526,517946396499173398),(527,113812742348942),(531,194620672491619),(533,71032915325059894437576818),(534,1139547610090455154),(535,15705358563),(536,71032952232058840738758770),(537,10551929453568162258970),(539,450391852064268298),(549,343),(551,13208332681419566997542),(552,1099002568590942322),(553,124807925784691),(554,1932092074401251350),(557,515045625596326953934933082138),(558,68727262240828),(562,1053928081825472543),(563,27808651550416138681237526),(565,129207314784410),(566,136355079848104),(568,76171477031524700146016371),(570,8338874179505261527154),(571,1139536063943139481),(575,69823878784447326914224270),(576,8412701704137785655410),(577,960756330244797695202607513632),(578,1058472919582457970),(579,139103522988177),(580,94904587999884968685109298),(584,1441218405239021600),(586,1058472916428152946),(587,1058471271456235634),(589,138554371571884),(593,124255217016946),(594,37781108803955435071840278),(595,1139539913643073651),(596,990912328974811250),(597,1139547610090717298),(601,1116992773615460380),(603,1058473471284396146),(604,282280554242631612774928891936),(606,162184676409378),(608,7505070978810781986970028349177906),(609,9335038907277064642675),(610,76473598022163088998137971),(613,104576031409769848825667615),(617,1116994974383554617),(619,15369388146),(620,13724936103172250435636),(621,1139531664151781490),(622,96722109187342873920225336),(623,16711598166),(624,563016481727365219),(625,1058472921327566962),(626,125354862911633),(627,32439351377949),(628,109412029908202684592807978),(629,136351656902713),(631,1135043461982617780),(635,1026941675212374169),(639,26296202859679909463449626),(641,517946396431958042),(643,70730646787462470421659686),(644,1139532215182901306),(645,139102180843673),(646,13208413755560050876454),(652,14955417426364607916704153666395979791),(653,945853786403782712),(654,14351864145614343323654),(655,8486466158039661658246),(656,14499438098204019736582),(657,36574249186331140179812377),(658,213311967100962),(659,199027308986435),(660,14942159955973048975366),(661,15089733908562725388294),(662,224856839192610),(663,3449143),(664,3481969),(665,3514655),(666,3547451),(668,711652309847171095),(671,139100435980342),(673,15369650290),(675,136904499765393),(676,2547999),(677,6715335502891617730614),(679,216060746170402),(681,3186983),(682,963869287847886934),(683,222108060123170),(685,139103993348269),(686,1121521665433641105),(688,1058466322848276625),(692,3186995),(693,1135006073687965820),(695,3383607),(696,136351656837177),(698,1062978719373934731),(699,3547447),(701,1044962122311319758),(702,819742001720664094),(704,8744783628215493673102),(708,916151800548384049514618216498),(710,3547457),(711,8043600154838469697559),(712,1116994972370288697),(713,66528238559257),(714,56221766037669437796352171),(715,1116992773749678110),(716,15052993570294320398402),(717,792356586586802898517040226336),(720,11437373169657520209951),(721,3514703),(723,8412683685340961161351),(726,8670996655768945770638),(727,1139539913106604205),(728,1441220608355901472),(729,539804123671144490682269941792),(730,1117019716348870822),(734,1116972981198831736),(735,47833453879327),(736,8707921672960638042284),(739,138550948626493),(744,1026934526239252625),(746,3416427),(748,3481963),(749,125358755258513),(750,96218408665131),(753,927827290380279867),(755,9298275992726473170974),(756,3416435),(757,3449203),(759,981868287690743863),(761,8043618185727237677083),(762,8043744286519219970071),(763,202326046023784),(764,1540278906618298375),(766,125359158263965),(767,1441220604195176480),(769,702645112874147868),(770,8634112156672665083962),(771,1932087675817869326),(778,12765556771658043711519),(779,7505070978810781734718419558088734),(789,1116979579208007713),(792,235851083300886),(795,13892722831),(806,1135009371148189728),(838,1117005969499996217),(847,1139539913509396685),(854,1139540462795194525),(869,127008761233513),(874,111829881506892948957519927),(922,708177872841491411418101317646),(955,196819561537571),(956,125358554357963),(957,113813011112078),(959,2629919),(960,10551947470165694996502),(961,1058459725644046478),(963,3449209),(974,3481959),(978,1058466873409683663),(981,1026937277166174350),(982,3547423),(986,124806650757288),(988,1693419988130259000),(989,113812742217870),(991,1040445326933483655),(992,2629947),(993,8523422700980246069390),(994,1026941676017680538),(995,1044962122311065775),(999,932356186829086859),(1003,3416379),(1004,2580767),(1006,1134987379708313724),(1012,1139536063943147673),(1013,139103523545288),(1015,1139531116141191322),(1016,9335034373986998501454),(1023,544999330613231648),(1024,9298140900131283918875),(1029,1139531116476776608),(1030,3449175),(1033,3383639),(1035,1117019716349255887),(1036,1139536064883155144),(1037,3416445),(1042,968388282987126926),(1050,1035930179346415677),(1053,1612355193964904486),(1056,120960977551507),(1057,8633787858466026315806),(1060,8486340030308973068315),(1063,9335151500564874297500),(1067,1711436585058926652),(1070,3039543),(1078,114861825377949682839814200),(1080,8670987639219748421766),(1082,16617114724944771795730637837180223498),(1085,1630371791766306890),(1086,222109201014823),(1089,12765628834750780792858),(1092,130306826453197),(1094,13651108582383788974135),(1095,9335079442422691348680),(1099,139104060407989),(1100,11585073225236054728730),(1101,1139544861848600780),(1105,851278747542053002),(1106,1058466323049865370),(1109,3449191),(1110,1040449725315760270),(1111,125359158419656),(1113,15302631633),(1118,16711975116),(1119,8486430102296889712670),(1122,9150548945242827260056),(1127,8043618171438351753274),(1129,14765596832),(1130,11437499272096421175318),(1133,8412701699742960402574),(1140,139104597270716),(1141,118211594494102),(1142,9298217483321558556876),(1152,15302492313),(1156,139102919458976),(1161,120960171901073),(1162,1139539913509298381),(1163,1414162721943052317),(1167,1612355193965133894),(1169,129207784546474),(1170,1139544861982884040),(1178,1441184320109936669),(1179,981870484633411611),(1184,3514711),(1191,981871590654828571),(1192,13758603409),(1214,8670987639222433071242),(1217,127008761233447),(1218,91819019985034),(1222,11437373169657520111647),(1223,1441184869798633497),(1225,1058470172011749515),(1226,127008761258150),(1228,1040445877025063113),(1233,1121523315976298665),(1237,86441553801713007995387935),(1242,13355924648406880313355),(1243,1139544861848600785),(1245,13651113095330338922551),(1247,1035914785915191329),(1252,8523413684433464967302),(1254,127007486189734),(1257,1026938926702125198),(1260,1139547610224910496),(1265,3763586179589405425670),(1268,995415378779332754),(1279,1058466873409659027),(1280,1058466873409249419),(1287,1058466322915647623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c43dc84570ea5 0x3cc21f843d0132 0x5bc0b4816b02ca 0x1d7c189878701d2) (w 0x30a04cc0970212 0xc4c29780990452 0x2640cd86928133 0x1c1404f831e8133)) (q (w 0x27e11481f701e6 0x88c04f82650ddd 0x30e2648342813f 0x135c2a1833100f1) (w 0x1d7c061807982d6 0x18c2b582650212 0x5940b581690132 0x1a4c1318704818f))) (q (q (w 0x1e40b7898d053e 0x1f1c37780f308ae 0x10f42aa80c70ea6 0x5a40b58165087e) (w 0x1e6189852f0132 0x110c22880f305c9 0x15ac1d6875f087a 0x5a40b2809900c6)) (q (w 0x332063c07902d6 0x31c3e3800908be 0x11441d684710ebe 0x10f4189878700f2) (w 0x5ac0b2843f0886 0x264031809f02d2 0x18e24380098446 0x104203cc44b04b9)))) (q (q (q (w 0xc6204cc78101c6 0x264387409f88aa 0x84c0ca40998e9e 0x3361e989e8818f) (w 0x1de2074c009051d 0x243f440f38012 0x42e00487ea8213 0x1f12095c0090765)) (q (w 0x24459412d8012 0x57e004881882ab 0x22f20b2c0090f55 0x2448041698012) (w 0x62e004836682d7 0xe9a0c8c0091249 0x241c441a38012 0x71e00483f6834f))) (q (q (w 0xeea062c0090189 0x241e641c98012 0x7ce004820e839b 0x169a07ac00901e9) (w 0x243e141ff8012 0x81e00488da8407 0x10aa105c009111d 0x244e9420f8012)) (q (w 0x98e004834484af 0x412143c0090901 0x2401741058012 0x43e004810e805f) (w 0x32146c00909c9 0x2424b400d8012 0xa060048280851f 0x17f2149c009115d))))) (q (q (q (q (w 0x240fa42a78012 0xabe00482b283eb 0xcfa159c00908ed 0x240ed42b98012) (w 0xaf6004855c83b7 0x1312161c0090a8d 0x244ec42c98012 0xbe600484a685d7)) (q (w 0x11fa180c0090b01 0x242e843158012 0xcc600485ac864b 0x138a199c0090bb5) (w 0x2427b433f8012 0x6e004801a8687 0x10120ecc00903b1 0x2403743458012))) (q (q (w 0x3e004800e80df 0x23a03ac00900e9 0x2411c408f8012 0xc7c1bd80a08013) (w 0xba2050c45d0802 0x4c405a82410efe 0x9741a482a48473 0xc6417a8941036e)) (q (w 0x2d41cb425d8152 0x9a4344434b8e26 0x9ec13e888c86a7 0x9ec13c861486cf) (w 0x19221bac35304f7 0xe1e099862700c6 0x1b321b3c41906cd 0x95413d438984c2)))) (q (q (q (w 0xe241b386fa84f7 0xd2e1a5835286cf 0x247c38e83ad0d9a 0x9dc189880d1156) (w 0x1ab213bc71704fa 0x9042488669048a 0x84c1348689070e 0xfc41ac43538d9a)) (q (w 0x149c24583530e3a 0xc4418e858d0bb2 0x1a221a9c3890df6 0x9a418c86fb04f6) (w 0x23c1a5426984c2 0x9544a083750e2a 0x98437d83070632 0x7dc366827706ce))) (q (q (w 0xd4c134871484ef 0xc742ec887b0e3e 0x9e41b382770e32 0x1b92134c6cd04fa) (w 0x9a6366826904ca 0x59615583a502c9 0x5fe0be817f0445 0x6b413bc923067d)) (q (w 0x5fc18389c902fa 0x9e614183fe82ff 0x10c20bfc09702fd 0x11b4013815105e2) (w 0xc1c24d81610b6a 0x5461838276804f 0x105a13bc493067d 0xe74162415b82b6)))))) (q (q (q (q (q (w 0xd7c14a828304f7 0x9f6183817f04ee 0xb1615182e301d1 0x50c27587ff0c71) (w 0x4bc12d82650a16 0x131c12282371146 0x68444b84210476 0x9f4145851506b2)) (q (w 0x56c1628295049a 0x9dc1af836d009a 0x1360a8817f060e 0x62c1d684fd0861) (w 0x5fc183827b05fe 0xa54141815b809a 0xdb40bf8307058a 0xffa0d0c30707aa))) (q (q (w 0x68423e804d0512 0x56e0ad823782a2 0x68423e804d04f1 0x6bc111424d82a2) (w 0x11f4126815b0602 0x6be11b81510342 0x58e0b1846909dd 0x115c0b182af0b69)) (q (w 0x56c15581af0772 0x6840d28237049a 0xc1c0bf8151009a 0x16c0708120809b) (w 0xe14204851682a3 0xbb40398a0e82b7 0x210407f407391da 0xccc0cb40ff87ba)))) (q (q (q (w 0x4d449a41638412 0x5fe34f833e826b 0x13f40f641a1860e 0xdac0be8181039a) (w 0x69618382b1059a 0x62a0d7c1a10099 0x736183833b07aa 0x54c0f6c1990445)) (q (w 0xcfc49181a5039a 0x7b449141cd860e 0x16520f6c307067e 0x7440d6818302c2) (w 0x754028823b096e 0x7b40a9833b03ae 0xcfc49181a5039a 0x1ad2028c1af060e))) (q (q (w 0x54e0a4814f089e 0x47a0c1c26910e9 0x5ea08fc2010a92 0xc2c012417b88d2) (w 0xa7421783450f4a 0x24c048808d0356 0x21f40b88528804b 0x9a405a85a1040a)) (q (w 0x2461df82a6811b 0x1ea049c2110269 0xd0a03ac34100ea 0xa048c1410122) (w 0x9a4294400384d2 0x696134852a826b 0x14720d5c2690b31 0x9a429041ad84d2))))) (q (q (q (q (w 0x40e1348102835f 0xa5a044c2690111 0x9a428c41cd84d2 0x756134823083a3) (w 0xcd207ec26901f9 0x9a402f41d784d2 0x39e13480e680bf 0x35a0c6c2690319)) (q (w 0x2406740d78226 0x7b606a837e819f 0xc0444b81850a29 0x1dec105815f06ba) (w 0x25c02480f104c2 0x1b400282ef115a 0x15437681d4830b 0x5340de81c50d0a))) (q (q (w 0x5bc283837104b2 0xc9410442318522 0x8c40da42378116 0x3443e7833d03b6) (w 0x12413081850b8e 0x1b417788ad012e 0x12a20c2c0f101ee 0xbbc3bd81850526)) (q (w 0x15c413a418580da 0x8ee188858d0463 0x1b41778185040d 0xdf40aa8220830b) (w 0x2d41cf843282ab 0xd2430e86230443 0x3a415c830b07ae 0x1f3c148877b02aa)))) (q (q (q (w 0x61404b800b065a 0x8dc06882ef00da 0x6d2078c0f101ee 0x3c40ed848508a6) (w 0xbbc036851f0f9e 0x81c0c280050092 0x1db2002c2ef00da 0x1dbc37987090352)) (q (w 0x1600282228093 0x55c00289ff10e1 0x3f2036c841000a 0xf6a078c6c50ec2) (w 0x1c40ff40f785be 0xc64256863080e3 0x854054859305ea 0xcdc02d818282ab))) (q (q (w 0x1b143b082fb056a 0x1e43988355069a 0xf0432e813302d2 0xa6416581d08307) (w 0xb6c4da4185882a 0x8b401b822e83b7 0xdc40fd832283ff 0x8b60198158840f)) (q (w 0x1b2117c1ad0a49 0x11d211bca0f05da 0x181c18c424d860e 0x6642ba42618532) (w 0x854051811e8333 0x1f0424842158382 0x7ac13a42699132 0x2e20f5c4d9042e))))))) (q (q (q (q (q (q (w 0xb1c3c0805d035e 0x3bc45240b982a2 0xf9c1c741af86d2 0x19f210bc4f106ca) (w 0x71c0354275871e 0xb7c444812a80d7 0xebc0cd8162838f 0x9de139838282c7)) (q (w 0x3be1b480ef07b1 0x22e104806f0115 0x3a213cc2b90659 0x6cc34e427b91d6) (w 0x9f64a782588367 0xa0e33381310d0d 0x107203fc07f0ee9 0x152137c25904de))) (q (q (w 0x95c1d14289812e 0x5c00c817884af 0xdc01c83e4852b 0xe60e08204806f) (w 0x2720bbc1770445 0x5bc0ce42978496 0x976108825c833b 0x5d414ec1350abd)) (q (w 0x7041a88700854f 0xb62155c4b1095e 0x2d401c42af84da 0xac626383388073) (w 0xc142c382af0bfd 0x1c3a162c21f0fae 0xb1e3a786f91356 0x19bc3a682130471)))) (q (q (q (w 0x92c05042398dd6 0xb6605a8322859b 0x29a025c0b50095 0xccc0e742db897a) (w 0xbbe03181b085c7 0x199403184eb0481 0x92c13442f18c46 0xbfe031862485f7)) (q (w 0x1cbc37381a90e61 0xb9438743018dfa 0xcba172c70d09a6 0x171c1b0430b88b6) (w 0x40c292432581ae 0xe641238033065b 0x7041b883210796 0x38c3ae86c10dee))) (q (q (w 0xcde02d80fc866b 0xe820fac14303e9 0x18c0d882c105c6 0x14cc4a0862505ca) (w 0x3f2160c6e30632 0xb8e311861f0c5e 0x6c419dc01305e1 0x3c437c433f80c6)) (q (w 0x85c37c40f18496 0xcfc07882590026 0x163402d805d05c6 0xcd418883cb0732) (w 0x3c604b82c101c6 0x192c10bc3af039d 0x1a340e0821509fe 0x38c078872f0dce))))) (q (q (q (q (w 0x18b2078c0970582 0x23543a7858f00c6 0x25c37582130352 0x1d34188858d0aee) (w 0x18b2078c0f10e02 0x6c408f421583ea 0xf840a18912823f 0x2d4110846701ae)) (q (w 0xb4414881cf06a2 0x1a4020832f02ca 0x1b8c11186250682 0x47a110c0f1012e) (w 0x47e00e83af0382 0x73c31181c109fd 0x47e0718571023e 0x5940e783510615))) (q (q (w 0x47c1a0822300d2 0x25c078822101c6 0x1d3c3f8864e823f 0x8e407c85230286) (w 0x1eec0e785f50522 0x88c316806902ca 0x1c043a686eb0426 0x3c418b8097023e)) (q (w 0x47e05a826e81e3 0x170c09a829b081d 0x9c408a82bf084e 0x1eb44a0825505ba) (w 0x18c18883190e1e 0x1bf438686250c8e 0x193a08ac3510d4e 0x9ba110c62d051a)))) (q (q (q (w 0x2d4099811501c6 0x107208ac163022e 0x454380874d0426 0x111404b8055016a) (w 0x4560788163022e 0x191c03ac63700e9 0x21742c442398c4a 0x65c2b8810911aa)) (q (w 0x7040b18117025e 0x1a4185427180aa 0x38c11182710682 0x15405a81290472) (w 0x4bc0898351012e 0x58c0998131022e 0x4a608a831701e2 0x49c31680750c9d))) (q (q (w 0x4bc09981150252 0x73a03ac11301e2 0xe6402c80b502ca 0x2c414e40f18796) (w 0x20c0f182f5014e 0x134c384849105ae 0x1634381870d0dc6 0xc443d681510aee)) (q (w 0x45610f85d501d6 0x49e37982ef0091 0x2d400982f10df1 0x16940b6835b02ba) (w 0x20c1bb81a50b8a 0x49c16b84cb1106 0xf2c1cc805d05c6 0x544075811501c6)))))) (q (q (q (q (q (w 0x95418887ad0b1a 0x3ae10f85d50632 0x13743a782450429 0x1bac10981a90922) (w 0x163408987010e9a 0x18a208ac0970622 0x3ac2d9830100c6 0x25c188858d022a)) (q (w 0x1d42228113009a 0x73c0f185a081d7 0x1a416881650106 0x88c2bb86250082) (w 0x1b8c2698311063e 0x3ac03a87030d4e 0x3c437b4083812e 0x59402c83ca822b))) (q (q (w 0x92405681d4824f 0x1a8c00986650732 0x38c10982190dda 0x4c2738664815b) (w 0x73c05680f10253 0x3ac0418115024e 0x1a41014083812e 0x88c04d85f50c5a)) (q (w 0x1d343758213032a 0x3ac04b80830e02 0x189414686468107 0x18ac1468638815b) (w 0x3c603a804c81d7 0x2b609980ad0041 0x195a08ac0830226 0x44c0108635051a)))) (q (q (q (w 0x6dc28d41278266 0x18e426582f50692 0xc6412a86290ae2 0x58c08b8055016a) (w 0x596131842082bb 0x146a0b6c363080e 0x95439884cb0692 0x17741bf41a58632)) (q (w 0x16407181a50496 0x26340db816f0446 0x5b403f821305ea 0x38c1ef812702ba) (w 0x44c010812f022a 0x45c02a80b500ea 0x3c40b183110aee 0x841108083012e))) (q (q (w 0x1d604181330226 0x65a08ac4071225 0x1ea093c1130122 0x10403480c9009e) (w 0x8409781270682 0x20c03a80f10226 0x4d42b3404f8446 0x91c18f4075831e)) (q (w 0x14d42f482af0236 0x1bdc0e08311043e 0x1dd2041c75d0d82 0x3263ae86f7058a) (w 0x3c6248824705b5 0xad402d805d01f9 0x171c1b2870e8237 0x49e1f083f307e2))))) (q (q (q (q (w 0x1c3404185010191 0x13c06782e48107 0xbc27540c9812e 0x1994124823b063e) (w 0x5b6031861a82bb 0x14cc0ac805b079d 0x19c18c837f0432 0x171c06a82690dda)) (q (w 0xebc0d8405b84ea 0x16c0098213083a 0xb14398406788de 0x33c03387250dce) (w 0x25c041804f0192 0x742033c44508de 0xbd408080c98386 0x443268323056a))) (q (q (w 0x1b8c26980b5024e 0x33e1e386a70dfa 0x35437382fb0e61 0xfcc1f8827500b6) (w 0x49e009815c80b7 0x49c0acc0b5018d 0x19c0e780cf00b6 0x11bc04b84450106)) (q (w 0x3340c5405b809e 0x19e18383ed07f6 0x16d401381610b81 0xb9c0c0817d132a) (w 0x8d4028897d00ae 0x264c013c265060e 0x14411a81a100ce 0x14602d8307009e)))) (q (q (q (w 0xd3c19484950499 0x8742e34057860e 0x134c3128263063e 0x46c37b4067809e) (w 0xc8a041c75d0d82 0xc7a066c66501aa 0x20c2e380cd0426 0x3340638012819b)) (q (w 0x15c0d080670106 0xc1c04781cf0096 0x19e027805b00a2 0x204c4c6819d0485) (w 0x1a3418085870ade 0x62c1a480670dce 0x73c02580570342 0x16c1838051011e))) (q (q (w 0xadc4cc4051809e 0x1efc310405b8526 0x16c11b806d0682 0x13c028805b85da) (w 0xc1c0bf802680a3 0x19e0178646804f 0x1892017c3f3005d 0x20e02a8571083a)) (q (w 0x2d4041813300cd 0x25c0b1811700aa 0x144027808b07e6 0x13ac20e40678226) (w 0x2d40418067005e 0x22c08b809700aa 0x13c02881630226 0xa444c1898c805f)))))))) (q (q (q (q (q (q (q (w 0x15c4189809f0a5e 0x45c0258055060e 0x9c126834902c6 0x22c1f983eb1402) (w 0xbc027811300a2 0x4bc013805702ca 0x14404583f31402 0x9e017804f0226)) (q (w 0x1bdc33d81c1122d 0x81c120402f8e1a 0xc142c380d50492 0x15e058812280a3) (w 0x14942a985f902e9 0x2422033c3191282 0x31e1f882c9136e 0x188a066c1d91211))) (q (q (w 0x13ac259806f00a2 0x25c027831f09a6 0x1a9c06486fc819f 0x107417a82b50646) (w 0x134c00840c98202 0xc4429a802f0203 0x48e02783f1012e 0x46c093c2ef0c35)) (q (w 0x9240ae86610ce2 0x25c06781230bc6 0x322067c04f07e2 0x4c0a084eb0362) (w 0x13c1e380c7019e 0xa2067c027012e 0xa62e3802f0922 0x2d4017c2170361)))) (q (q (q (w 0x1fc10980c90247 0x33c02480290026 0xc1418885870a6a 0x25c013804f078e) (w 0xfc4080870c8053 0x652024c097009e 0xbc402884b3024e 0x8ea064c3050b0e)) (q (w 0x33e275806304da 0x6c428a81c7039d 0xc7c0ca8245016a 0x1240648013019e) (w 0x13c014809707e2 0x5d400081ca8193 0x14942a98569014e 0x134c38784b90b62))) (q (q (w 0x1c0c353870d0dc6 0xc4c2978029088a 0x32404b83050b0e 0x78404081d48003) (w 0xba437686a30053 0x12cc06a8051122e 0xc6429985c7063e 0x652053c3110a6a)) (q (w 0x1fc1098159005e 0x32400080a70026 0x12ca000c097004e 0x1440ca84eb0122) (w 0x73c024801d016a 0x25c000830f102e 0xb840b5401d804e 0xbe00280ff028e))))) (q (q (q (q (w 0x12a2024c0690629 0x261420f40698502 0x1a41e282a3139a 0x124017809107d6) (w 0x74066826b06c6 0x25c013811307e2 0x760278001000a 0x743718013014d)) (q (w 0x25c172402f812e 0x84c03f4049803a 0x2d4024819500ff 0xc3c40b81cf005e) (w 0x126013801d0002 0x17a034c00900d1 0x5c064c031010a 0x12e415a832305ea))) (q (q (w 0x2d418b87030d4e 0x73c05a807f032a 0x74024802f00d2 0x60008027009e) (w 0x107400ec06f0c8d 0x31c02a807f0106 0x45c05a8133025e 0x404b805502c6)) (q (w 0x8f2017c04f004e 0x202c18c83491282 0x74312404986c6 0x18a43178066803b) (w 0x6e40b28163022e 0x14bc0a6898d003a 0x111412f831305ea 0x12403f8133016a)))) (q (q (q (w 0xbc089802107e6 0x4bc0b1811700aa 0x9c04b804f0002 0x2444898196805f) (w 0xfcc0178049825e 0x13c00081130042 0xbe12481ec8003 0x34406a840b07b9)) (q (w 0x15604b86f6809f 0x1492033c03300e9 0x1a607180890e86 0x1bc40e0821301e1) (w 0xc142c387510d6a 0x1492041c3130a5e 0x30c38340898112 0x38c0f2874c8187))) (q (q (w 0x7140de81d501a2 0x1d7419c84b10692 0x33618985eb0d82 0x152067c2650ded) (w 0x14d4386875d055e 0x144a02ac46f0622 0x101c0a1833300c2 0x91431c867b00c6)) (q (w 0x1c3402a831f126a 0x4d202ac3050b0e 0x4841f28015006a 0x71411382250646) (w 0x14b42ab85ed0222 0x17ac18c8533048e 0x13c3a640358626 0x75411580c105a2)))))) (q (q (q (q (q (w 0x7ac0e284ad06f6 0x18c2f6865b0222 0x3340f386390a5a 0x1dd4360875d006a) (w 0xc6412a83050b0e 0x13e21283130bd6 0x10940278035063d 0x87c2ea80550eda)) (q (w 0x1b043b3870d0eea 0x2352027c0010eba 0xd240f240558362 0x13c136838280c3) (w 0x1642060c0010e0e 0x304066c31f05fe 0x3c615485128183 0x19d432a8407047d))) (q (q (w 0x8cc04b86648203 0xc142f880550202 0x92412283130a5e 0x5b420380108203) (w 0x46124826d0202 0x14cc017822d079d 0x17dc21041018632 0x180c20381430792)) (q (w 0x195422f86190202 0x86418285df0ca2 0x71403a41018436 0x245c0a58033002a) (w 0x14cc01782e9079e 0x1d618885350632 0x4418f82f90201 0x304000804f08de)))) (q (q (q (w 0x40603186328023 0x153c224801f02e5 0x7e22f850d084a 0x20d433b86610ce2) (w 0x18cc0a1801a8223 0x14bc02a81110706 0x92412283131156 0x40200dc26d048e)) (q (w 0x6e136801b0706 0x1944320801f0ca9 0x14343a8401f8cae 0x88c0da81d502de) (w 0x52c0c48059038a 0xbc1e7891700ea 0xc64299816d01aa 0xc4429a83131156))) (q (q (w 0xf22017c31f0432 0x142c080845f0bee 0x86c00f802f080e 0x6c18f84910432) (w 0x161c02780c10022 0xc4c45583050bbe 0x9b41c040118002 0x124404b86f88037)) (q (w 0xc142c3804f0036 0x33a008c0110002 0x88c3ae846f058a 0xaec224401b8e1a) (w 0xbf426781ab08c2 0x1094200845d024a 0x176400d876d091a 0x92c18e85310f3a))))) (q (q (q (q (w 0x1d7436087670e1a 0x9d404b80128037 0xc7c109850100ea 0x1414246801b0496) (w 0x92c26483050c02 0x44000801b0186 0x2040de81d48023 0x3c200dc32306e2)) (q (w 0x101c066801f848a 0x1c3438383050be2 0xbe40080d70002 0x65412380b100d1) (w 0x38c35882130922 0x17ca027c3050b0e 0x38c3a6804f012e 0x98c46988c4809f))) (q (q (w 0x101c03183330286 0xbe027802e80ab 0x33412282a911d1 0x1c3c38383050be2) (w 0x18e2027c0010e1a 0x19ec086832900aa 0x1a606a80d10eea 0x199403ac0b50329)) (q (w 0x56400940c18966 0xb7c0e780970182 0x13c03480d503ca 0x1a6008802f01a2) (w 0x30e13081190735 0x1cc417083bf01d1 0x73c20d865d0186 0x3dc1a4832905a2)))) (q (q (q (w 0x19f41f983db07ba 0xc644a080690ed2 0x4017804f01aa 0xe0a017c0d10022) (w 0x1c3404b804f89a6 0x3a2034c0010e0e 0x18e2061c2b9104a 0x95c15080e90f06)) (q (w 0x128c00740cd8136 0x9e401680770b7a 0x1b04038805f0186 0x4fc39783a900b2) (w 0x33421782230c72 0x73c1d483370e5e 0x2c402c867b0cb6 0xc0c04d80b50156))) (q (q (w 0x1bdc19183cb00a2 0x1b043ba874d012e 0xbc00880010eba 0x40432a400f80d2) (w 0x28c2f8801f005b 0xc142c384910646 0xc142c3803f0676 0x73c219833a803f)) (q (w 0x14cc1828587003e 0x4400080970632 0x7e0178069001e 0xc8c37880a30059) (w 0xfe17b8128805b 0x7f402f80330641 0xa4441d803f0156 0x16404d831704ae))))))) (q (q (q (q (q (q (w 0x48422f8777002a 0x22ac19183190a66 0x188a01fc02d0626 0x67c219854b028a) (w 0xc8c299803f039e 0x7c18b80970632 0x1a401780010226 0xcdc398400f801e)) (q (w 0x1d3c1e586c50ec2 0x14c01580e8803f 0x7c15c807b00fa 0x197431d83a9027e) (w 0x14405181cf0cfa 0x14cc04b86f9058e 0xc641918059002a 0xbc007874f0796))) (q (q (w 0x13c383400f80d2 0x10ba00fc0010e1a 0x23c254827b05ce 0x196c1fe83a905be) (w 0x2d4051867b039e 0xae04d86f700a2 0xb9c23d815b04f5 0x57c105824503d2)) (q (w 0x23ac0128491085e 0xb7c003808f050e 0x67c219853e804b 0x7c0158025039e) (w 0x161c008800f0226 0x48402c809b060a 0x25c19183190a66 0x4aa00fc02f0002)))) (q (q (q (w 0x23c475842f00d6 0x19f40e7865d05be 0x1be402880b50146 0xc8c04d801f0e1e) (w 0xbc0088001012e 0xe2c1a2400f801e 0x1bdc103831e803f 0x3840b881cc804b)) (q (w 0x134c219898d0b42 0x438387010dc6 0x78c100402b8022 0xbe07080dd065a) (w 0xfe05183af0c8d 0x16c4248802f0646 0x1c3438086e309a6 0xc4c29787030d4e))) (q (q (w 0x25c00783050b0e 0x38c2cd402f8022 0x2e4375404f8be6 0x204019801500be) (w 0xdfc0908207029a 0x32c027832306e2 0xbc12585ff09d6 0x161c18c8533071a)) (q (w 0xbe04b800f060a 0xae38685b10055 0x29c02784330025 0x14bc01781cf0056) (w 0xc6418985870a66 0x3c2808097060a 0xbe1f084828057 0x13e21d84390a09))))) (q (q (q (q (w 0x44015800901ed 0x2140f1400981a2 0x73c05a831f05ea 0x1a9c38180110012) (w 0x2604b84d30dc6 0x25c371803f0646 0xfc16c81ce807f 0x2604b86e30012)) (q (w 0xa1c05e80bb0b79 0x10bc25980d105e6 0x23c02881a9040e 0x161c125831f000e) (w 0xcc403f4007860a 0xb3c1cd80590e5e 0x14043b386f7016a 0x1c0e783190a66))) (q (q (w 0x24125831f09d6 0xac000800f012e 0x6a4009403f8022 0x34406a80c1007e) (w 0x1c0e783050b0e 0x24125831f09d6 0x44007802b012e 0x86408340078002)) (q (w 0x9410383710646 0xc7c300804f000e 0x25c004824b060a 0xcc2003c011001e) (w 0xb3c004c0d100b2 0xa344df400f8866 0x86426a886c8023 0x460088632804b)))) (q (q (q (w 0x1c08980210002 0x44c07580208057 0x18c387403f800e 0xfa029c6250c8e) (w 0x1e003802b04ee 0x15a008c0110115 0xb143b7402b80ba 0x5ec3da403f8eaa)) (q (w 0x2224287405782ae 0x12d426383491136 0xdcc362405d8962 0x1a60a5814f0d72) (w 0x36c1028149054d 0xf9c169406b8382 0x1de0aa864680e3 0x1ee21088d3068d))) (q (q (w 0x19a03ec2e7041d 0x5428180ab0296 0x141c1488256802b 0x12c14781ce80cf) (w 0x1c0420a86fc8097 0x12aa040c44b0e0e 0x26ea042c42d012a 0x1a1c34a88430bce)) (q (w 0x1a3c13e80d88117 0x1c32047c65f049e 0x104111407780ee 0x2562b082228083) (w 0x88a051c9a30445 0x66411140a7827a 0x2c60b181168157 0x7dc05cc5970705)))))) (q (q (q (q (q (w 0x66c003869b0d2a 0x2f61c186948177 0x30638784c906dd 0x30e19e89150345) (w 0xb3c2d081710191 0x1eb434387070866 0x3260a483110aee 0x32446a81c90a71)) (q (w 0xc5c1888577014a 0x10ec21a84b08193 0x3260cd80c88197 0x7c34380b50721) (w 0x84432382b30282 0xbac18887ad0192 0x30c005833d122a 0x32200fc1f70176))) (q (q (w 0x14d40e080cb055e 0x7c18985eb0622 0x7dc06189150016 0x7e19e80bb08de) (w 0x182061c3ad0175 0x10cc040809f01a2 0xa6418887ad016a 0x1a1a030c7070dfa)) (q (w 0x7c030809f8336 0x7e0fb80c30016 0x235430e80630a71 0x1d6188857700ea) (w 0x10cc00b81490111 0x1d2044c2cf0072 0x32c1888535055e 0x1d618985eb0382)))) (q (q (q (w 0x2c00f846f0336 0x82200fc1f70186 0xf040b4819712a2 0x7c064c19b0187) (w 0xa2c0b4401f8176 0x7e05d801f064e 0xbb403983fb00d9 0x1ce15e862480db)) (q (w 0xeb400580b50742 0xcf40fb806d0e02 0x7c05d83190a66 0x191c0a28624819b) (w 0x33e07d85c7013a 0x34c0d6802f0259 0x204018818501a2 0x2c05a82cf0866))) (q (q (w 0x1bf401580cf075a 0x25042c38601019a 0x1a1c18c83050a66 0x1a9c38187070e1e) (w 0xbe05d801f03ee 0x1cd440080150645 0x17ac06582c50d3a 0x70418883130f5a)) (q (w 0x7c237806d002b 0x46a066c02f067a 0x1a7436287310246 0xc4c2f580cb058a) (w 0x11bc01781c1019a 0x1892017c19b003e 0x34e14180cd8586 0x2c434e8801023d))))) (q (q (q (q (w 0x36e082804881b3 0x3760b183c302d1 0xb0c31680e30c39 0x364125825904fa) (w 0x7c06ec0d301ba 0xbe0cd802f0176 0x38609c80f5021d 0x1f72007c00f0015)) (q (w 0x3c00281af014e 0x7dc34e80510cfa 0xad2002c3110f5a 0x4aa004c2070012) (w 0x2c31d865d0f06 0x1d3c16380590606 0x7dc00f869d0e6a 0x1132007c3110f5a))) (q (q (w 0x17c24f87290032 0xc4c45581370236 0xad41068601009e 0x161c2ff820701be) (w 0x7e40a6824b060a 0x83424481bf03f6 0x161c2ff83110a6a 0x92c1828601009e)) (q (w 0x17e04a86248033 0x12c1cd828f0015 0xbc0fb805f0dfa 0x3341c8405f8e0e) (w 0x1eb4343805f0246 0x122202fc0bb0622 0x13c106800903f6 0x11bc002824b0bfe)))) (q (q (q (w 0xc143008587003e 0x1602f83110a6a 0x1b143b0811b0e61 0x7dc002804b0032) (w 0x7c05d84f108de 0x18fa002c05f005e 0x1a7414b861d00de 0x1602f801f000a)) (q (w 0x38c49b80910c9d 0x92c14b85ff040e 0x261828587001e 0x1cd4398802b066d) (w 0x2400c86c50ec2 0xbc00f84f108de 0x17c05d83110f5a 0xa3431f4009800a))) (q (q (w 0x1a7404782970c3a 0x7c02f80050012 0x36c01040058336 0x3e1e080228013) (w 0x1605d80c90009 0x664d587d90559 0x7e10880a901f1 0x19741088087131d)) (q (w 0xbe18285870d3a 0x2dc07280030a81 0xbd41b881ff015e 0x191a001c3110a6a) (w 0x1894129806f013a 0x2d401582cb01ce 0xc644a083110f5a 0x1292025c3c70d4e))))))))) (q (q (q (q (q (q (q (w 0x7d432f405f816a 0xb1412282490d3a 0x1a1c34880470c3a 0x14013846f03ee) (w 0x52416d40878336 0x15dc18f829f048e 0xc4c2f580cb0622 0x32c157808f8382)) (q (w 0xc4418985350bd6 0x278c05240958382 0xc242bb80b7099a 0x2960e0831105ea) (w 0x15f404380b1088a 0x19fc34381f70d36 0x21e00280270d22 0x7dc2be80a50161))) (q (q (w 0x29634386910cfe 0x74a043c19b010d 0x21c00280270336 0x15a043c1a3004f) (w 0x225c07f80ef0b5e 0x124c1fc82e70156 0x15e0138005010e 0xaaa043c4690af5)) (q (w 0x32053c3130bd6 0x100c49188970146 0x362ad81690926 0x28e44b849302d1) (w 0x77402b80ed04b5 0x340b483c308d6 0x9c00283f10146 0x16bc173816880af)))) (q (q (q (w 0x15e01383f100ae 0x28e00584c7014d 0x9a053c169004d 0x28c28740a9875a) (w 0x15c05384030926 0x7dc002800d0846 0x262006c0a9004e 0x1a743a780b506a2)) (q (w 0x8441e0864680af 0xc92051c0270133 0x3405a80a3019a 0x9c1d6800b00b6) (w 0x28e04f81f7000a 0x15c16880410c75 0x16c1d6800b001a 0x1060fb8005004e))) (q (q (w 0x17c32780910cdd 0x1c432f40198032 0x1a3c31f83510122 0x2c020801f0032) (w 0x14013805b075a 0x66c05181c103ee 0x34c070800e8033 0x640cd8008801f)) (q (w 0x3cc0f94019804e 0x7e161810f030e 0x7c2e3809d0039 0x11142378095019e) (w 0x640068027000a 0xe440818482803b 0x54431282c3119e 0xc442c386010f5a))))) (q (q (q (q (w 0x1c0437e8687060a 0x9c35387030e1e 0x11bc00a8019001a 0x560cd801d001a) (w 0x3400a80dd004d 0x1f40c9400d8336 0x1341d6806d010e 0x140138307023a)) (q (w 0x10da002c00d03ee 0x37c07e400d841a 0xc443d682cf0866 0xc4c2f581c10196) (w 0x38c1da85ee802b 0x109401a801b063e 0x17ac0e080cb09e2 0x9ba00cc5010626))) (q (q (w 0xe40a4808d01be 0x2c41888577016a 0x9cc001401b8382 0x1b5400d867f0496) (w 0x109425a83550962 0x2c40e083130bd6 0x6e04187668007 0x1fbc1a482b11135)) (q (w 0x19a00ec3f103ca 0x2c04d81fd00b2 0x7dc21983230242 0x7e00283110f5a) (w 0x17400e80d1013e 0x1418985eb0c0a 0x18426f401d87e2 0x2fc0fb8687000e)))) (q (q (q (w 0x7600280c7003a 0xc7a013c251086d 0x21ec01d8027001a 0x1c2400e870f0166) (w 0x175438187070c0a 0x137a006c005043e 0x7dc34b800700ea 0x212200ec19b000a)) (q (w 0x84432a802d0122 0x74212808f0d2a 0x6c2013c1f70336 0x46c33b8635051a) (w 0xd634b872b00a2 0x212410881410ca9 0x10940478695005a 0x70406581f7006a))) (q (q (w 0x140a783130bd6 0x195c0498676805b 0x23c1088654806b 0x4ec09c8035084a) (w 0xfc402e8027005a 0x17ac1828587018e 0x340e080050626 0x19540488674804f)) (q (w 0x23c34a821100a2 0xd6044800a805b 0xa5c268863f008a 0x15dc3d681f7005e) (w 0x17ac25880cb0622 0xd201dc1c10626 0x8c430e820d076a 0x24403785c7063e)))))) (q (q (q (q (q (w 0xc442bb87ad03ee 0xc4c2f581c10196 0x179a01ac3050b0e 0xd401d4041800e) (w 0x9c01f802d084a 0xd60cd800d000a 0x6c08d83ad04fd 0x53c21286950e52)) (q (w 0x17ac0e080cb03ee 0xa5400a404d8626 0x5618887ad059e 0xfc02683c10075) (w 0xfc02684b10082 0x70400283130bd6 0x66c01a8027001a 0x9e0ef84de801b))) (q (q (w 0x9c00f807301ad 0xc4c2f581f7000e 0x1c0400287090e0e 0xa1200fc00d013e) (w 0xd5c0c680330942 0x168c25a84b106f2 0x13a418985eb0632 0x175416b8473091e)) (q (w 0xddc0eb4035843e 0xcc4418267050a 0x6ec21b852d006e 0x1bf427482d7006a) (w 0xc6412a85a3003e 0x1c0c353821f0baa 0x1c0438486050e0e 0x7400fc005001a)))) (q (q (q (w 0x10c0a18114803b 0xce003861d0d1e 0x7dc00a80190015 0xcc01386b10d1e) (w 0x7dc0cd802d003a 0xc4c2f583110a6a 0x5600f81c1001a 0x18b402882bd0cdd)) (q (w 0x12c402080270d1e 0xc4c2f5802d084a 0x7dc00681c1007e 0x66c00f8005002a) (w 0x1c05c869a802b 0x54c08d401983ee 0x2c2608617016a 0x70406588ab03ee))) (q (q (w 0x6a00ec3130bd6 0x7200cc1f70032 0x7c00a8019075a 0x360cd8005001a) (w 0x4bc007810900ed 0x30c003400f8162 0x3c0e0819b0c2e 0x17ac09780c70162)) (q (w 0x141a007c0050626 0x1bf414c81df03fa 0x1c1c38487010102 0x66c30b4015800a) (w 0xc4c2f580b1000e 0x32400cc1c1000a 0x17ac063800f002a 0x2c409780050626))))) (q (q (q (q (w 0x134c060400f801a 0xb0c01140158e1a 0x7dc00a86250782 0x3c00683050be2) (w 0x24003808a802b 0x22a004c19b000a 0xc4c2f580070336 0x18d200dc005001e)) (q (w 0x7634b84650586 0x4c405a80030305 0x11841e8401f8162 0x96442b82d502e2) (w 0x92c43d81790892 0x1a2c34e88bf03b6 0x180421284b5003e 0x87c2ea88ab060a))) (q (q (w 0x17ac0e080cb0162 0x1a400e80110626 0x17ac004801b0336 0x3400780150626) (w 0xc3a34011800a 0x185c00e813105ba 0x130400c80b101b2 0x17ac00780090382)) (q (w 0x440b180150626 0xe0cd8005001a 0x10cc06f801700d5 0x2601c80b5059e) (w 0x360018001013d 0x130c0d3400f875a 0xec4284803d0e02 0x6ec1174011861e)))) (q (q (q (w 0x14c10885a10386 0xc400886fd0056 0xc05a82cf0866 0xc442bb87ad0a02) (w 0x2c00287030d4e 0x34007809f03ee 0x40cd8596801b 0x3e222808f03ee)) (q (w 0x2431f80630c39 0x1eb40fb83ad0016 0x3c10883110aee 0xc222800d011e) (w 0x29434d400d8336 0x111406180018002 0x360cd800d0006 0x1932008c3ad000d))) (q (q (w 0x56003809900e6 0xc6c14886cb0655 0x5c02580d6802f 0x5437e86250586) (w 0x4400582cf0866 0x1c243878687000e 0x34001830f03ee 0x4600283110f5a)) (q (w 0x23c10883c10089 0xa34037827c802b 0x1a7430e863f0496 0x84400a800b0012) (w 0x7dc008808f001e 0x1eb40068003088a 0x260cd83110aee 0x2007c0ad0d0d))))))) (q (q (q (q (w 0x60048003088a 0xe0d982c30c75 0xf041db8263032d 0x92c42b83e10842) (w 0x3c000801d0006 0x1804004812f001a 0x60cd8005060a 0x59a004c007013d)) (q (w 0x7dc216808503de 0x191a006c001000a 0xeb41e0800b04ba 0x4600081f70012) (w 0x13c405080cd0b8d 0x1c0c35380010012 0x1438480110e1e 0x240cd800e8013))) (q (q (w 0x17fc0cd869c8013 0x3e182858700fe 0x11c02a82490cbd 0xd8c003819b0c3a) (w 0x7dc00280090002 0x5dc14885be8023 0x50c26d861d0f6a 0x56032842f0336)) (q (w 0x7c4152834900f1 0xc340628015109e 0x2c0cf810b0322 0xeb41de83c102d2) (w 0x4400683270336 0x2e000800503ee 0x240058007001d 0x3e1e0800d800a)))) (q (q (q (w 0x13c32b86410599 0x3c017824b052e 0x3427883050c02 0x1400080090016) (w 0x36064800b8336 0x1ec263830d0321 0xc2402488d30842 0x165c34d840700aa)) (q (w 0xd8c005812f0042 0x1c0fb80050002 0xe52006c19b001a 0x138417e81ab08c6) (w 0x111422e852d06f6 0x2f4125802510ae 0x1a5c33f86910d3a 0x7dc00385970d36))) (q (q (w 0x87c40d85d50012 0x1e00283050be2 0x6e417a83c1033d 0x13c22e813703ce) (w 0xc00e824b091a 0x206c00384f100d2 0x2400081f7043e 0x14006800b02c6)) (q (w 0xe14480018336 0xc8c1b88029063d 0x1a1433280d50492 0x1b8c35186ed0026) (w 0xc0cd80970002 0x452 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h97 h108 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1364 u31 31) u59 59),(R u112 Z2368 112),Z3873⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3962⟩,⟨Z671,(R u34 Z1922 34),Z3177,Z4055⟩,⟨Z963,(R u98 Z2151 98),Z3595,Z963⟩⟩,⟨⟨(R u65 Z118 65),(R Z1446 u96 96),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R (R Z3900 u8 8) u23 23)⟩,⟨Z517,Z1777,(R u56 (R u24 Z2875 24) 56),(R Z3982 u23 23)⟩,⟨(R Z748 u31 31),(R Z1979 u55 55),Z3319,Z4103⟩,⟨(R u82 Z1107 82),(R u108 Z2205 108),Z3684,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1487 95),(R u98 (R u82 Z2586 82) 98),Z3920⟩,⟨Z554,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨(R u112 Z816 112),(R u112 Z2046 112),Z3446,Z4123⟩,⟨Z1248,(R u112 (R u108 Z2268 108) 112),Z3765,Z1248⟩⟩,⟨⟨Z328,(R u127 (R u95 Z1594 95) 127),(R u56 Z2653 56),Z3941⟩,⟨Z633,Z1880,Z2997,(R Z4033 u23 23)⟩,⟨(R u82 Z906 82),Z2094,Z3506,Z4151⟩,⟨(R u18 Z1290 18),Z2329,Z3828,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1391 u123 123),Z2374,Z3879⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨Z719,(R u98 Z1938 98),(R (R Z3201 u61 61) u64 64),Z4060⟩,⟨Z1023,(R u98 Z2160 98),Z3615,Z1023⟩⟩,⟨⟨Z184,Z1455,Z2512,(R Z3906 u8 8)⟩,⟨Z522,Z1782,Z2920,Z3986⟩,⟨(R u95 Z753 95),(R (R Z2005 u111 111) u119 119),Z3325,Z4108⟩,⟨(R u82 Z1120 82),(R u108 Z2253 108),Z3718,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨Z562,(R u108 (R u98 Z1836 98) 108),Z2966,(R Z4017 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3463,Z4128⟩,⟨Z1259,Z2281,Z3786,Z1259⟩⟩,⟨⟨Z336,(R u127 (R u95 Z1599 95) 127),Z2682,Z3947⟩,⟨Z645,Z1887,Z3004,Z4039⟩,⟨(R u82 Z912 82),Z2103,Z3553,Z4157⟩,⟨(R u18 Z1305 18),Z2348,Z3835,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1400 32),(R u63 Z2396 63),Z3883⟩,⟨(R u65 Z449 65),Z1746,(R u56 Z2767 56),Z3973⟩,⟨Z723,(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨Z1053,Z2183,Z3632,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),(R Z3911 u8 8)⟩,⟨Z529,Z1792,(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R u32 Z780 32),(R (R Z2010 u111 111) u119 119),Z3335,Z4113⟩,⟨(R u95 Z1169 95),(R u108 Z2257 108),Z3733,(R u95 Z1169 95)⟩⟩,⟨⟨Z287,(R u32 Z1513 32),Z2623,Z3932⟩,⟨Z618,Z1852,Z2972,(R Z4023 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2076,Z3489,Z4141⟩,⟨Z1271,(R Z2302 u61 61),Z3800,Z1271⟩⟩,⟨⟨Z345,(R u32 (R u24 Z1620 24) 32),Z2719,Z3953⟩,⟨Z653,Z1894,Z3071,Z4044⟩,⟨Z937,(R Z2114 u97 97),Z3574,Z4165⟩,⟨(R u82 Z1323 82),(R u112 Z2358 112),Z3858,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1407 32),(R u63 Z2402 63),(R Z3895 u8 8)⟩,⟨(R Z509 u66 66),Z1763,(R Z2802 u120 120),Z3978⟩,⟨Z735,Z1959,(R Z3229 u128 128),Z4093⟩,⟨Z1065,(R (R Z2195 u44 44) u59 59),Z3641,Z1065⟩⟩,⟨⟨(R u1 Z212 1),Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3916 u8 8)⟩,⟨Z536,Z1799,Z2947,Z4007⟩,⟨(R u112 Z807 112),(R u112 Z2039 112),Z3385,Z4118⟩,⟨Z1236,(R u112 (R u108 Z2262 108) 112),Z3745,Z1236⟩⟩,⟨⟨Z300,Z1546,(R (R Z2645 u119 119) u123 123),Z3937⟩,⟨Z628,Z1867,Z2991,(R Z4028 u23 23)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2086,Z3496,Z4147⟩,⟨Z1282,(R Z2324 u111 111),Z3806,Z1282⟩⟩,⟨⟨(R Z402 u88 88),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3958⟩,⟨Z660,(R Z1903 u97 97),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4049⟩,⟨Z952,(R u34 Z2125 34),Z3589,Z952⟩,⟨Z1343,Z2363,Z3862,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u31 31) u59 59),(R u112 Z2369 112),Z3874⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),(R Z3963 u23 23)⟩,⟨Z695,(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64),Z4057⟩,⟨Z964,(R u108 (R u98 Z2154 98) 108),Z3596,Z964⟩⟩,⟨⟨(R u65 Z126 65),Z1447,Z2488,(R Z3901 u8 8)⟩,⟨Z518,Z1778,(R u56 (R u24 Z2878 24) 56),Z3983⟩,⟨(R Z749 u31 31),(R Z1982 u55 55),Z3321,Z4104⟩,⟨(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3686,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R u98 (R u82 Z2587 82) 98),(R Z3922 u23 23)⟩,⟨Z556,(R u108 (R u98 Z1827 98) 108),(R (R Z2961 u123 123) u125 125),Z4014⟩,⟨(R u112 Z818 112),(R u112 Z2052 112),Z3456,Z4125⟩,⟨Z1251,(R u108 Z2269 108),Z3773,Z1251⟩⟩,⟨⟨Z330,(R u127 (R u95 Z1595 95) 127),(R u56 Z2664 56),(R Z3943 u23 23)⟩,⟨Z634,Z1881,Z2998,Z4034⟩,⟨(R u82 Z907 82),Z2096,Z3517,Z4152⟩,⟨(R u18 Z1293 18),Z2335,Z3829,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,Z2375,Z3880⟩,⟨(R u65 Z441 65),(R u98 Z1740 98),Z2753,Z3969⟩,⟨Z720,(R u98 Z1942 98),Z3220,Z4062⟩,⟨Z1043,(R u98 Z2163 98),Z3616,Z1043⟩⟩,⟨⟨Z185,Z1464,Z2513,(R Z3907 u8 8)⟩,⟨Z524,Z1789,Z2921,Z3994⟩,⟨(R u95 Z758 95),(R Z2006 u111 111),Z3327,Z4109⟩,⟨(R u82 Z1121 82),(R u112 (R u108 Z2254 108) 112),Z3719,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z565,(R u98 Z1837 98),Z2968,(R Z4018 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3465,Z4130⟩,⟨Z1260,(R Z2297 u61 61),Z3787,Z1260⟩⟩,⟨⟨Z341,(R (R u95 Z1600 95) u96 96),(R Z2696 u120 120),Z3949⟩,⟨Z646,Z1888,Z3012,Z4040⟩,⟨(R u82 Z914 82),Z2106,Z3559,Z4159⟩,⟨(R u18 Z1306 18),(R Z2351 u48 48),Z3837,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1401 32),(R u63 Z2398 63),Z3884⟩,⟨(R u65 Z450 65),Z1751,Z2787,Z3974⟩,⟨Z724,(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z4081⟩,⟨Z1058,Z2185,Z3633,Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),(R Z3912 u8 8)⟩,⟨Z530,(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨(R u32 Z783 32),Z2011,Z3337,Z4114⟩,⟨(R u95 Z1172 95),(R u108 Z2258 108),Z3735,(R u95 Z1172 95)⟩⟩,⟨⟨Z288,(R u32 Z1516 32),Z2636,Z3933⟩,⟨Z619,Z1854,Z2977,(R Z4024 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2077,Z3491,Z4142⟩,⟨Z1274,Z2307,Z3801,Z1274⟩⟩,⟨⟨Z346,(R u32 (R u24 Z1623 24) 32),(R (R Z2721 u55 55) u61 61),Z3954⟩,⟨Z654,Z1898,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4045⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2115 u97 97),Z3575,Z4166⟩,⟨(R u82 Z1332 82),(R u112 Z2359 112),Z3859,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1413 32),(R u112 (R u108 Z2472 108) 112),(R Z3896 u8 8)⟩,⟨Z512,Z1764,(R Z2805 u120 120),Z3979⟩,⟨Z737,Z1965,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4097⟩,⟨Z1069,(R Z2196 u59 59),Z3644,Z1069⟩⟩,⟨⟨(R u1 Z213 1),Z1479,(R u34 (R u18 Z2561 18) 34),(R Z3917 u8 8)⟩,⟨Z542,(R u34 Z1800 34),Z2948,Z4008⟩,⟨(R u112 Z810 112),Z2041,Z3424,Z4119⟩,⟨Z1239,(R u108 Z2265 108),Z3749,Z1239⟩⟩,⟨⟨Z315,(R Z1547 u96 96),(R (R Z2646 u119 119) u123 123),Z3938⟩,⟨Z630,Z1868,Z2992,(R Z4029 u23 23)⟩,⟨(R u82 Z901 82),Z2088,Z3498,Z4148⟩,⟨Z1283,(R (R Z2325 u111 111) u125 125),Z3809,Z1283⟩⟩,⟨⟨(R Z403 u88 88),(R u34 (R u1 Z1668 1) 34),Z2732,Z3959⟩,⟨Z663,Z1905,(R (R Z3097 u44 44) u64 64),Z4051⟩,⟨Z953,(R u34 Z2134 34),Z3591,Z953⟩,⟨Z1344,Z2364,Z3864,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R u112 Z2370 112),Z3875⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨Z700,(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),Z4058⟩,⟨Z967,(R u108 (R u98 Z2157 98) 108),Z3613,Z967⟩⟩,⟨⟨(R u65 Z127 65),Z1452,Z2499,(R Z3902 u8 8)⟩,⟨Z519,Z1779,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3984⟩,⟨(R Z750 u31 31),(R Z1983 u55 55),Z3323,Z4106⟩,⟨(R u82 Z1109 82),(R u112 (R u108 Z2250 108) 112),Z3706,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z2594,Z3923⟩,⟨Z557,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4015⟩,⟨(R u112 Z821 112),(R u112 Z2055 112),Z3460,Z4126⟩,⟨Z1254,(R u108 Z2273 108),Z3774,Z1254⟩⟩,⟨⟨Z333,(R u127 (R u95 Z1597 95) 127),(R Z2671 u20 20),Z3944⟩,⟨Z640,Z1882,Z3001,Z4036⟩,⟨(R u82 Z909 82),Z2100,Z3521,Z4155⟩,⟨(R u18 Z1299 18),Z2337,Z3830,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1395 32),Z2380,Z3881⟩,⟨(R u65 Z443 65),(R u98 Z1742 98),(R u56 Z2755 56),Z3970⟩,⟨Z721,(R u98 Z1943 98),Z3221,Z4063⟩,⟨(R (R Z1044 u22 22) u23 23),Z2170,Z3619,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨Z194,(R (R Z1469 u31 31) u61 61),Z2525,(R Z3908 u8 8)⟩,⟨Z525,Z1790,Z2922,Z3995⟩,⟨(R Z772 u111 111),(R (R Z2008 u111 111) u119 119),Z3328,Z4111⟩,⟨(R u95 Z1166 95),(R u112 (R u108 Z2255 108) 112),Z3722,(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1507,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨(R Z588 u44 44),(R u108 (R u98 Z1839 98) 108),Z2969,(R Z4020 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2067,Z3467,Z4131⟩,⟨Z1265,(R Z2299 u61 61),Z3789,Z1265⟩⟩,⟨⟨Z342,(R u32 (R u24 Z1617 24) 32),(R Z2699 u120 120),Z3950⟩,⟨Z648,Z1892,Z3015,Z4042⟩,⟨(R u82 (R Z916 u66 66) 82),Z2109,Z3560,Z4160⟩,⟨(R u82 Z1316 82),(R u112 Z2356 112),Z3849,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1404,(R u63 Z2399 63),Z3885⟩,⟨(R u65 Z452 65),Z1752,Z2788,Z3975⟩,⟨Z725,Z1955,(R (R Z3227 u125 125) u128 128),Z4083⟩,⟨Z1059,(R (R Z2191 u44 44) u59 59),Z3635,Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),(R Z3913 u8 8)⟩,⟨Z531,(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨(R u32 Z789 32),(R u56 Z2014 56),Z3339,Z4116⟩,⟨(R (R Z1178 u88 88) u119 119),(R u108 Z2259 108),Z3737,(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1536,(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z621,Z1855,Z2978,(R Z4026 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2080,Z3493,Z4143⟩,⟨Z1277,Z2320,Z3803,Z1277⟩⟩,⟨⟨Z383,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨Z657,(R Z1900 u97 97),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R (R Z940 u20 20) u23 23),Z2117,Z3578,Z4167⟩,⟨(R u82 Z1334 82),Z2361,Z3860,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1440,(R u112 (R u108 Z2474 108) 112),(R Z3897 u8 8)⟩,⟨Z513,Z1765,(R u56 Z2871 56),Z3980⟩,⟨(R Z745 u31 31),Z1969,Z3317,Z4099⟩,⟨Z1070,(R u108 Z2198 108),Z3670,Z1070⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1484 95),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z547,(R u34 Z1802 34),Z2958,Z4011⟩,⟨(R u112 Z812 112),(R u112 Z2042 112),Z3432,Z4121⟩,⟨Z1242,(R u112 (R u108 Z2266 108) 112),Z3756,Z1242⟩⟩,⟨⟨Z318,(R Z1548 u96 96),Z2647,Z3939⟩,⟨Z631,Z1872,Z2994,(R Z4031 u23 23)⟩,⟨(R u82 Z902 82),Z2091,Z3500,Z4149⟩,⟨Z1286,(R (R Z2326 u111 111) u125 125),Z3823,Z1286⟩⟩,⟨⟨(R Z404 u88 88),(R u34 (R u1 Z1669 1) 34),Z2736,Z3960⟩,⟨Z664,(R u34 Z1910 34),(R u108 Z3111 108),Z4053⟩,⟨Z961,(R u108 (R u98 Z2145 98) 108),Z3593,Z961⟩,⟨Z1355,Z2365,Z3866,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1379 95),(R u112 Z2371 112),Z3876⟩,⟨(R u1 Z424 1),(R u98 Z1737 98),(R Z2751 u125 125),Z3965⟩,⟨Z706,(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),Z4059⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2158 98) 108),Z3614,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1453,Z2511,(R Z3904 u8 8)⟩,⟨Z521,Z1780,Z2912,Z3985⟩,⟨Z752,(R Z1984 u55 55),Z3324,Z4107⟩,⟨(R u82 Z1119 82),(R u108 Z2252 108),Z3716,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1501 32),Z2597,Z3924⟩,⟨Z558,(R u98 Z1829 98),Z2965,Z4016⟩,⟨(R Z824 u96 96),(R Z2060 u120 120),Z3462,Z4127⟩,⟨Z1256,Z2276,Z3784,Z1256⟩⟩,⟨⟨Z335,(R u127 (R u95 Z1598 95) 127),Z2681,Z3945⟩,⟨Z643,Z1886,Z3003,Z4038⟩,⟨(R u82 Z910 82),Z2102,Z3524,Z4156⟩,⟨(R u18 Z1303 18),Z2339,Z3833,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1397,(R u63 Z2394 63),Z3882⟩,⟨(R u65 Z446 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2756 56),Z3971⟩,⟨Z722,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨(R (R Z1046 u22 22) u23 23),Z2181,Z3620,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),(R Z3910 u8 8)⟩,⟨Z528,Z1791,(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨Z777,(R (R Z2009 u111 111) u119 119),Z3333,Z4112⟩,⟨Z1167,(R u112 (R u108 Z2256 108) 112),Z3724,Z1167⟩⟩,⟨⟨Z275,Z1510,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨(R Z590 u44 44),(R u98 Z1841 98),Z2971,(R Z4022 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2070,Z3488,Z4132⟩,⟨Z1268,(R Z2300 u61 61),Z3791,Z1268⟩⟩,⟨⟨Z344,(R u32 Z1618 32),Z2700,Z3951⟩,⟨Z651,Z1893,Z3017,Z4043⟩,⟨Z917,(R Z2112 u97 97),Z3572,Z4161⟩,⟨(R u82 Z1319 82),(R u112 Z2357 112),Z3854,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1406 32),(R u63 Z2401 63),Z3886⟩,⟨Z486,Z1754,Z2789,Z3976⟩,⟨Z731,Z1958,(R Z3228 u125 125),Z4091⟩,⟨Z1064,(R (R Z2193 u44 44) u59 59),Z3639,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),(R Z3915 u8 8)⟩,⟨Z532,(R Z1796 u97 97),Z2946,Z4006⟩,⟨Z805,(R u56 Z2017 56),Z3341,Z4117⟩,⟨Z1235,(R u112 (R u108 Z2261 108) 112),Z3739,Z1235⟩⟩,⟨⟨(R Z298 u66 66),Z1545,(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨Z622,Z1866,Z2989,(R Z4027 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2083,Z3495,Z4144⟩,⟨Z1280,(R (R Z2323 u111 111) u125 125),Z3805,Z1280⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨Z659,(R Z1901 u97 97),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4048⟩,⟨Z950,(R u34 Z2122 34),Z3579,Z950⟩,⟨Z1341,Z2362,Z3861,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1441 u96 96),(R u112 (R u108 Z2479 108) 112),(R Z3898 u8 8)⟩,⟨Z516,Z1768,(R u56 (R u24 Z2872 24) 56),(R Z3981 u23 23)⟩,⟨(R Z747 u31 31),Z1971,Z3318,Z4101⟩,⟨Z1074,(R u108 Z2200 108),Z3680,Z1074⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1485 95),(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨Z551,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z4012⟩,⟨Z814,Z2044,Z3445,Z4122⟩,⟨Z1247,(R u112 (R u108 Z2267 108) 112),Z3763,Z1247⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u127 (R u95 Z1592 95) 127),(R u56 Z2652 56),Z3940⟩,⟨Z632,Z1874,Z2995,(R Z4032 u23 23)⟩,⟨(R u82 Z903 82),Z2093,Z3505,Z4150⟩,⟨Z1287,(R (R Z2328 u111 111) u125 125),Z3826,Z1287⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1719 34),Z2745,Z3961⟩,⟨Z665,(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨Z962,(R u98 Z2148 98),Z3594,Z962⟩,⟨(R (R Z1363 u31 31) u59 59),(R u112 Z2367 112),Z3868,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
