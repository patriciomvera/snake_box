import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (lf 155659) (lf 11879686315) (lf 5839151127) (lf 105564793733166)) (node (lf 25840603750407) (lf 100617462112403) (lf 59380809154602) (lf 126457662455886)) (node (lf 118208171532435) (lf 32989308665898) (lf 3285391) (lf 118208171532435)) (node (lf 1859747) (lf 127008023060679) (lf 548888) (lf 1859747))) (node (node (lf 4764852231) (lf 97318524510375) (lf 671818) (lf 113261912113206)) (node (lf 113810124955787) (lf 12416622771) (lf 1067481769849749676) (lf 16108003440)) (node (lf 2080595979) (lf 4094124085) (lf 3309875) (lf 2080595979)) (node (lf 30239724199943) (lf 129206509478091) (lf 13087506460) (lf 30239724199943))) (node (node (lf 5033287691) (lf 62126769446959) (lf 1908965) (lf 128655343566906)) (node (lf 792721505079378056) (lf 101717107859607) (lf 16309182643) (lf 792721505079378056)) (node (lf 103914654638235) (lf 4362567736) (lf 3285391) (lf 103914654638235)) (node (lf 7046832169) (lf 13893189830) (lf 117658348077086) (lf 7046832169))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 1908841) (lf 14362001475)) (node (lf 1220629) (lf 66524816023593) (lf 136905574121656) (lf 1220629)) (node (lf 88521357631633) (lf 1630403) (lf 113259361976336) (lf 88521357631633)) (node (lf 102816082665643) (lf 133605092925651) (lf 1597475) (lf 102816082665643)))) (node (node (node (lf 1335431) (lf 11879686285) (lf 14430126278) (lf 117659421818926)) (node (lf 81605370651179753903570950) (lf 133603213631667) (lf 15772442795) (lf 136353267253326)) (node (lf 118209782210711) (lf 12685107379) (lf 3326221) (lf 118209782210711)) (node (lf 1417379) (lf 127008023044231) (lf 827416) (lf 1417379))) (node (node (lf 9597689991) (lf 96768768688294) (lf 14832795852) (lf 128655075131446)) (node (lf 113811198697607) (lf 12416622741) (lf 132507057856689) (lf 16644874360)) (node (lf 87421711769747) (lf 4362575917) (lf 3293509) (lf 87421711769747)) (node (lf 100616656707719) (lf 1679437) (lf 128653330300956) (lf 100616656707719))) (node (node (lf 9597722763) (lf 62126769446953) (lf 57731273482279) (lf 12885450816)) (node (lf 3422740499) (lf 101167352135830) (lf 13724918087123332661300) (lf 3422740499)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 3252619) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 113813011087502) (lf 128653464518686) (lf 15637749927))) (node (node (lf 918820095555379338) (lf 132504104607913) (lf 132506789404841) (lf 15435874371)) (node (lf 30238247673875) (lf 106115288719529) (lf 1990843) (lf 30238247673875)) (node (lf 88521290514576) (lf 1459221260487196738) (lf 128652524994576) (lf 88521290514576)) (node (lf 102816082649227) (lf 1089987672217763986) (lf 14362632278) (lf 102816082649227)))) (node (node (node (lf 1597579) (lf 8707709976289488486540) (lf 712789) (lf 128654538260526)) (node (lf 113809185431691) (lf 8929061900174174208146) (lf 7584194667) (lf 131955757547606)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 3178789) (lf 7896026205551422750854)) (node (lf 1876137) (lf 15638012103) (lf 16107044888) (lf 1876137))) (node (node (lf 13355835527) (lf 1450033) (lf 13060754226330580041762) (lf 105565599039546)) (node (lf 7600842263877932630150) (lf 1499191) (lf 16175136944) (lf 136354877866086)) (node (lf 102814874558603) (lf 106115557187741) (lf 3162451) (lf 102814874558603)) (node (lf 127005338427527) (lf 15906480331) (lf 10603487262) (lf 127005338427527))) (node (node (lf 11476787339) (lf 97318524526737) (lf 57181517430822) (lf 12885729344)) (node (lf 12013707411) (lf 35737953558569) (lf 136905641074869) (lf 12013707411)) (node (lf 2080587790) (lf 106115490054320) (lf 85771570872336) (lf 2080587790)) (node (lf 15637881001) (lf 7583948817) (lf 11677319203) (lf 15637881001))) (node (node (lf 25839664226315) (lf 8855234388183685070992) (lf 8855486620552901755048) (lf 16107724912)) (node (lf 30238247673863) (lf 136902151184553) (lf 7785513020) (lf 30238247673863)) (node (lf 1335331) (lf 1745097) (lf 10469212184) (lf 1335331)) (node (lf 8633913991695749628042) (lf 696341) (lf 15704809578) (lf 8633913991695749628042)))) (node (node (node (lf 1105927) (lf 26391433527334) (lf 991317) (lf 102266795671606)) (node (lf 96217938927759) (lf 4094107701) (lf 132507057873069) (lf 15436914790)) (node (lf 3959660571) (lf 35738222026805) (lf 3326245) (lf 3959660571)) (node (lf 1026919682631073954) (lf 7181279307) (lf 95667980976156) (lf 1026919682631073954))) (node (node (lf 109962438189190) (lf 35737416622121) (lf 827491) (lf 117660227125306)) (node (lf 97316511015053) (lf 30790016876566) (lf 134706483716307) (lf 16242311280)) (node (lf 837756402512576650) (lf 851282596235411612) (lf 3162467) (lf 837756402512576650)) (node (lf 8486322021408760414342) (lf 5302214727) (lf 102265185058846) (lf 8486322021408760414342))) (node (node (lf 13624500363) (lf 132503030849705) (lf 127558852821190) (lf 131954281152576)) (node (lf 12013756563) (lf 66524279136281) (lf 8121131065) (lf 12013756563)) (node (lf 87971601793174) (lf 581699) (lf 100065222246416) (lf 87971601793174)) (node (lf 58827026571307) (lf 1728595) (lf 12482723875) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 59930565173323) (lf 16644595832)) (node (lf 30238650327047) (lf 1531963) (lf 3187075) (lf 30238650327047)) (node (lf 811043) (lf 56630687948871) (lf 11677319192) (lf 811043)) (node (lf 3288702989) (lf 14832803989) (lf 1982627) (lf 3288702989))))) (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 5839052823) (lf 11677491246)) (node (lf 43432789794823) (lf 133602945179827) (lf 58830449360938) (lf 128656685744206)) (node (lf 118209782145171) (lf 32989308665882) (lf 3293443) (lf 118209782145171)) (node (lf 434221) (lf 127008023109831) (lf 1597464) (lf 434221))) (node (node (lf 2617434119) (lf 97318524477583) (lf 671770) (lf 117659958689846)) (node (lf 113811198697611) (lf 12685058227) (lf 7584194609) (lf 1982565)) (node (lf 3959676955) (lf 4094124077) (lf 3350935) (lf 3959676955)) (node (lf 56628540203047) (lf 113813212455051) (lf 113260167282716) (lf 56628540203047))) (node (node (lf 2885902347) (lf 62125695688721) (lf 1941733) (lf 131953878499386)) (node (lf 792721505079361672) (lf 100617327796375) (lf 1099011914909499570) (lf 792721505079361672)) (node (lf 103914386186381) (lf 4362567728) (lf 3277173) (lf 103914386186381)) (node (lf 11879653543) (lf 113813011087502) (lf 10604027934) (lf 11879653543))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 66528037642343) (lf 14362894422)) (node (lf 116560313360530) (lf 66524816023577) (lf 16712106168) (lf 116560313360530)) (node (lf 106113677910173) (lf 1663171) (lf 117657408552976) (lf 106113677910173)) (node (lf 96218878664843) (lf 133604958691475) (lf 1597603) (lf 96218878664843)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 14430126230) (lf 11677769774)) (node (lf 81605370723237347941498886) (lf 133602945163411) (lf 15772246187) (lf 14362124374)) (node (lf 118209782145159) (lf 12685107355) (lf 3162383) (lf 118209782145159)) (node (lf 1482915) (lf 7896134315035445444742) (lf 1875992) (lf 1482915))) (node (node (lf 13355786375) (lf 96768768688270) (lf 14832795804) (lf 131953610063926)) (node (lf 113811198828687) (lf 16443187381) (lf 16175169768) (lf 128658296356966)) (node (lf 87421711769739) (lf 4362575901) (lf 3342661) (lf 87421711769739)) (node (lf 127005875314855) (lf 630859) (lf 131951865233436) (lf 127005875314855))) (node (node (lf 11476770955) (lf 62126769446929) (lf 56631493189671) (lf 13087801408)) (node (lf 5570224147) (lf 101167352037526) (lf 136905641320661) (lf 5570224147)) (node (lf 8117414155484147122316) (lf 106115557105825) (lf 3187075) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 647245) (lf 131951999451166) (lf 12416589993))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 136904835915945) (lf 15436636262)) (node (lf 17044108140551) (lf 136902151184567) (lf 1925307) (lf 17044108140551)) (node (lf 105563922088092) (lf 1679555) (lf 131951059927056) (lf 105563922088092)) (node (lf 8633913991695816810658) (lf 1744981) (lf 1335397) (lf 8633913991695816810658)))) (node (node (node (lf 1335443) (lf 1433647) (lf 991319) (lf 131953073193006)) (node (lf 87420906365063) (lf 1482805) (lf 7315742797) (lf 16242098262)) (node (lf 1269787) (lf 12550758555) (lf 3227941) (lf 1269787)) (node (lf 1482925) (lf 13490512009) (lf 1982488) (lf 1482925))) (node (node (lf 11208417415) (lf 35737416622125) (lf 133606435250403) (lf 12482797626)) (node (lf 1187857) (lf 31339772796951) (lf 132506990739632) (lf 131957099724906)) (node (lf 102815008776339) (lf 106115557138589) (lf 3277139) (lf 102815008776339)) (node (lf 127005875298439) (lf 13758980237) (lf 10940039198) (lf 127005875298439))) (node (node (lf 13624270987) (lf 132503030849709) (lf 128108608643271) (lf 15369502784)) (node (lf 10403111059) (lf 35737953558553) (lf 1103514964915290292) (lf 10403111059)) (node (lf 2080555022) (lf 106115490054304) (lf 86871082516496) (lf 2080555022)) (node (lf 15637749897) (lf 925773) (lf 11678277678) (lf 15637749897))) (node (node (lf 17043571204103) (lf 8855301943827363070096) (lf 9150634525732254580904) (lf 1982531)) (node (lf 30238650327059) (lf 864792845495992488) (lf 950332) (lf 30238650327059)) (node (lf 319523) (lf 1745101) (lf 10603446296) (lf 319523)) (node (lf 4094009387) (lf 14832804051) (lf 16107044899) (lf 4094009387)))) (node (node (node (lf 2617319431) (lf 26391433527310) (lf 696345) (lf 105565330604086)) (node (lf 113810124972175) (lf 3825639445) (lf 132507057627309) (lf 15704342629)) (node (lf 32437673615379) (lf 35738222026797) (lf 3178801) (lf 32437673615379)) (node (lf 1368103) (lf 7181295691) (lf 100066027552796) (lf 1368103))) (node (node (lf 1138699) (lf 26941189333009) (lf 893029) (lf 12483076154)) (node (lf 6493974569610265067656) (lf 30239925518358) (lf 134706483585203) (lf 136355548954736)) (node (lf 1286173) (lf 1581121) (lf 3260771) (lf 1286173)) (node (lf 3288670247) (lf 5302214671) (lf 105563719991326) (lf 3288670247))) (node (node (lf 7453250302387237781643) (lf 106114751783057) (lf 127558852821158) (lf 16241918016)) (node (lf 14161240211) (lf 35737953542169) (lf 8121032761) (lf 14161240211)) (node (lf 87971601793166) (lf 614467) (lf 102264245534736) (lf 87971601793166)) (node (lf 58827831877675) (lf 5839167571) (lf 12483584058) (lf 58827831877675))) (node (node (lf 25840603750411) (lf 11289650596080848748562) (lf 59930565173291) (lf 117661569302606)) (node (lf 47830836371463) (lf 33539064487963) (lf 3195139) (lf 47830836371463)) (node (lf 1368227) (lf 12027664488512300269574) (lf 12214255640) (lf 1368227)) (node (lf 7315267629) (lf 16443416725) (lf 16643981347) (lf 7315267629))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 47834259308566) (lf 13087653934)) (node (lf 43433863536647) (lf 102816485367955) (lf 15906726059) (lf 131955220676686)) (node (lf 100615985488007) (lf 32989308600346) (lf 3326211) (lf 100615985488007)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 13825064984) (lf 10773348927599370633250))) (node (node (lf 4764917767) (lf 96218744414351) (lf 606234) (lf 12214640694)) (node (lf 96217938911367) (lf 16443154611) (lf 7584161841) (lf 1982693)) (node (lf 3959644179) (lf 4094124061) (lf 3178821) (lf 3959644179)) (node (lf 56628540137479) (lf 129206509461643) (lf 117658213859356) (lf 56628540137479))) (node (node (lf 5033385995) (lf 62126769446957) (lf 2007269) (lf 16241868858)) (node (lf 1204243) (lf 828762948696850582) (lf 2007157) (lf 1204243)) (node (lf 103914654638221) (lf 4362534960) (lf 3309941) (lf 103914654638221)) (node (lf 12416524455) (lf 13893189774) (lf 15369224222) (lf 12416524455))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 66528037642281) (lf 1597541)) (node (lf 1237015) (lf 106115288719541) (lf 16712007864) (lf 1237015)) (node (lf 106113677910161) (lf 1728707) (lf 15369109520) (lf 106113677910161)) (node (lf 129204361732267) (lf 133605092909203) (lf 13825761358) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 12684992653) (lf 14430027926) (lf 15369355310)) (node (lf 87420906365067) (lf 6863008549520194945170) (lf 1062978719843958954) (lf 15369683030)) (node (lf 819742003734659206) (lf 102816351084699) (lf 3211535) (lf 819742003734659206)) (node (lf 1417385) (lf 8486430125394151096454) (lf 15435874328) (lf 1417385))) (node (node (lf 10134610055) (lf 96768768655502) (lf 14832730268) (lf 16241836086)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 132506990739632) (lf 131956831289446)) (node (lf 102815008792731) (lf 106115557187765) (lf 3211591) (lf 102815008792731)) (node (lf 100617059360903) (lf 893005) (lf 16241623068) (lf 100617059360903))) (node (node (lf 13624254603) (lf 91882494582086001678942224) (lf 57181517660230) (lf 113262583201856)) (node (lf 3422773267) (lf 100617260679318) (lf 136905641320629) (lf 3422773267)) (node (lf 1302559) (lf 106115288670369) (lf 3219847) (lf 1302559)) (node (lf 15637815465) (lf 925775) (lf 16241639454) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 132504104607889) (lf 136905372803273) (lf 15705071722)) (node (lf 30238650343447) (lf 136901614297257) (lf 16242262202) (lf 30238650343447)) (node (lf 105563922088080) (lf 1745091) (lf 16241524752) (lf 105563922088080)) (node (lf 8633859947400709554314) (lf 696403) (lf 15435874339) (lf 8633859947400709554314)))) (node (node (node (lf 1597587) (lf 26941189349391) (lf 712729) (lf 16241770542)) (node (lf 96216999387271) (lf 3825639475) (lf 7315742765) (lf 136353804124246)) (node (lf 32437673631771) (lf 846779546229620890) (lf 3260709) (lf 32437673631771)) (node (lf 1876141) (lf 15638012041) (lf 16643981336) (lf 1876141))) (node (node (lf 13355901063) (lf 26941189365777) (lf 8634112179769926238370) (lf 13087752250)) (node (lf 3288473615) (lf 30790016974886) (lf 16443662547) (lf 16242262122)) (node (lf 102815008776331) (lf 106115557073053) (lf 3211609) (lf 102815008776331)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 95668115193886) (lf 6715398561535624495238))) (node (node (lf 11476885643) (lf 106114751783081) (lf 128108608643239) (lf 126456722931776)) (node (lf 12013723795) (lf 66524816023607) (lf 1117027413064843444) (lf 12013723795)) (node (lf 88521357615247) (lf 106115489988768) (lf 10939924496) (lf 88521357615247)) (node (lf 1400875) (lf 630801) (lf 12214255651) (lf 1400875))) (node (node (lf 25840603766799) (lf 1466419) (lf 9150666052578913616040) (lf 1982659)) (node (lf 47830836371475) (lf 1116994424628740264) (lf 884796) (lf 47830836371475)) (node (lf 352291) (lf 1026937276964864194) (lf 286744) (lf 352291)) (node (lf 7315234859) (lf 16443416787) (lf 16107462768) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 26391433494542) (lf 991257) (lf 12214362166)) (node (lf 113811198713999) (lf 7852204085) (lf 1080994218402152652) (lf 15705350250)) (node (lf 2080595987) (lf 35738222026781) (lf 3162419) (lf 2080595987)) (node (lf 30239724216359) (lf 5302214667) (lf 102265050841116) (lf 30239724216359))) (node (node (lf 1812062219) (lf 62125695688745) (lf 958565) (lf 15369453626)) (node (lf 792713258540826760) (lf 101717107957927) (lf 16309313747) (lf 16644980856)) (node (lf 32987295203348) (lf 35738222010417) (lf 3342691) (lf 32987295203348)) (node (lf 3825541159) (lf 5302181903) (lf 13087522846) (lf 3825541159))) (node (node (lf 9887797121271134789642) (lf 132504104607919) (lf 127558852591782) (lf 136352327729216)) (node (lf 14161436819) (lf 66524816023605) (lf 66528238960696) (lf 14161436819)) (node (lf 87971601760398) (lf 680003) (lf 105562780467216) (lf 87971601760398)) (node (lf 32438747488267) (lf 5839151123) (lf 12885426211) (lf 32438747488267))) (node (node (lf 43432789794827) (lf 11289668610479358230546) (lf 59930564976683) (lf 13825253454)) (node (lf 47832447049751) (lf 33539064422427) (lf 3227907) (lf 47832447049751)) (node (lf 1400995) (lf 118211393167559) (lf 12482723864) (lf 1400995)) (node (lf 4094009357) (lf 1761367) (lf 16644333688) (lf 4094009357))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 118211661586583) (lf 113261375242286)) (node (lf 43433863667727) (lf 102816619585683) (lf 130307900137643) (lf 16242032718)) (node (lf 118208171532423) (lf 32438948806682) (lf 3350935) (lf 118208171532423)) (node (lf 1384611) (lf 127007486173319) (lf 14362001432) (lf 1384611))) (node (node (lf 4765048839) (lf 792729753094504590) (lf 5503533082) (lf 15369420854)) (node (lf 113810124955783) (lf 12685090997) (lf 62129655578672) (lf 16643981413)) (node (lf 3959644171) (lf 4362575925) (lf 3195205) (lf 3959644171)) (node (lf 100617059377319) (lf 1053954476615417994) (lf 126454307012636) (lf 100617059377319))) (node (node (lf 2730307288387953983499) (lf 35737416572945) (lf 1892455) (lf 136351925076026)) (node (lf 1812127763) (lf 101167352135846) (lf 8121131061) (lf 1812127763)) (node (lf 6936696433977169445004) (lf 106115557171377) (lf 3342709) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 13893157006) (lf 126454441230366) (lf 11342766217))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 136905372803303) (lf 1876163)) (node (lf 17044108140563) (lf 136901614297269) (lf 1990891) (lf 17044108140563)) (node (lf 106113677893777) (lf 1859779) (lf 126453501706256) (lf 106113677893777)) (node (lf 129204227498123) (lf 963886882651390098) (lf 14362001443) (lf 129204227498123)))) (node (node (node (lf 1335435) (lf 15906349229) (lf 118211594469526) (lf 126455514972206)) (node (lf 96216999387275) (lf 8929043885775664726162) (lf 1941613) (lf 128657222615126)) (node (lf 963857191810515078) (lf 12550824107) (lf 3244303) (lf 963857191810515078)) (node (lf 1482921) (lf 8486466154191170060422) (lf 15704342552) (lf 1482921))) (node (node (lf 11208351879) (lf 96218677297294) (lf 1859683) (lf 136351656640566)) (node (lf 7600770206283894702214) (lf 9002857885867424759956) (lf 16175169712) (lf 16242229350)) (node (lf 102814874558611) (lf 106115557187757) (lf 3162443) (lf 102814874558611)) (node (lf 127005875364007) (lf 630797) (lf 136349911810076) (lf 127005875364007))) (node (node (lf 10403045515) (lf 106114751783085) (lf 57181517660198) (lf 117660629778496)) (node (lf 5570256915) (lf 1515577) (lf 134706483601589) (lf 5570256915)) (node (lf 2080587798) (lf 869298094524989600) (lf 9663873040) (lf 2080587798)) (node (lf 12416524425) (lf 647185) (lf 136350046027806) (lf 12416524425))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 136905372803241) (lf 16107044931)) (node (lf 47830836387863) (lf 136902151184565) (lf 950380) (lf 47830836387863)) (node (lf 105563922071696) (lf 1679561) (lf 136349106503696) (lf 105563922071696)) (node (lf 8633913990596238000266) (lf 958549) (lf 15436374118) (lf 8633913990596238000266)))) (node (node (node (lf 873787397950750854) (lf 26941189316623) (lf 8120885273) (lf 136351119769646)) (node (lf 113809185431687) (lf 4094074931) (lf 110016382146554406048989228) (lf 15435874405)) (node (lf 2080612379) (lf 1548349) (lf 3309861) (lf 2080612379)) (node (lf 1876149) (lf 1663051) (lf 86871887822876) (lf 1876149))) (node (node (lf 13356032135) (lf 62125695688749) (lf 8929278099347788546210) (lf 113262180548666)) (node (lf 216182128902242312) (lf 30790016974870) (lf 16443662515) (lf 136355146301546)) (node (lf 837755303000948874) (lf 864795044787683500) (lf 3318163) (lf 837755303000948874)) (node (lf 8486285992611741450374) (lf 1695823) (lf 100066161770526) (lf 8486285992611741450374))) (node (node (lf 13624369291) (lf 97318524493969) (lf 128108608413863) (lf 128655746220096)) (node (lf 14161207443) (lf 66524279136297) (lf 2039929) (lf 14161207443)) (node (lf 88521357582479) (lf 106115221553312) (lf 95667175669776) (lf 88521357582479)) (node (lf 32438747504683) (lf 925713) (lf 12215148598) (lf 32438747504683))) (node (node (lf 43432789811215) (lf 32439284441139) (lf 1925227) (lf 16643981379)) (node (lf 47832446984211) (lf 1116998273120764072) (lf 3162371) (lf 47832446984211)) (node (lf 417827) (lf 1630279) (lf 1335320) (lf 417827)) (node (lf 4094042157) (lf 16443482325) (lf 1982499) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 25841342136334) (lf 1549304248285167640) (lf 13087719478)) (node (lf 96217938911371) (lf 7852236853) (lf 1080994218402152620) (lf 16107044965)) (node (lf 32437673615371) (lf 4362575931) (lf 3277107) (lf 32437673615371)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 105563585773596) (lf 56628540153895))) (node (node (lf 2885804043) (lf 35737416622097) (lf 1876195) (lf 126456320278586)) (node (lf 792721505079378060) (lf 101717107957911) (lf 16309313715) (lf 792721505079378060)) (node (lf 32987295203340) (lf 35738154893360) (lf 3309933) (lf 32987295203340)) (node (lf 3825606697) (lf 43435675926542) (lf 113260301500446) (lf 3825606697))) (node (node (lf 9887797121271134814221) (lf 132503030849681) (lf 127008761233574) (lf 13826023502)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 16712106216) (lf 7748434236364146507923)) (node (lf 87421510402190) (lf 811075) (lf 13087408144) (lf 87421510402190)) (node (lf 58827831894059) (lf 12470386349580669698066) (lf 12886237248) (lf 58827831894059))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 59380809351210) (lf 15369617486)) (node (lf 100615985488019) (lf 32439015923739) (lf 3260675) (lf 100615985488019)) (node (lf 1466531) (lf 113812943986823) (lf 12885426200) (lf 1466531)) (node (lf 7315365933) (lf 5839151175) (lf 102266258800686) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afe121824b0c01 0x1afc2ab82410ab9 0x11341bb84088d7f 0x163620e858c8d83) (w 0x1b0e35d841d0b21 0x191c362c123029d 0x163435846c78b9e 0x1ab41eb85668b1b)) (q (w 0x172c1eb85528d63 0x1b2e16782c88d93 0xf1a366c1c908e9 0xe8c1ba46cf805a) (w 0x1b4e0d182188da3 0x16aa36ac2410689 0x39416446d7863a 0x1b6e09181508db3))) (q (q (w 0x161a36ec1df0435 0x152c28e46df883a 0x14760c2827b0a22 0xad2370c10902bd) (w 0x115c23946e385aa 0xc7c19f46e58722 0x1b9e15584d4867f 0x131e263832109e1)) (q (w 0x119611e8465094d 0xa32374c0ed02a5 0x119c25646eb8542 0x1bbe055815a8ddb) (w 0x1bc633185e9002d 0x5a379c26906ad 0x5a2efc64b0bbe 0xf022edc6350bb6)))) (q (q (q (w 0x175c00b46f58706 0x78c11545d78c3e 0x1be612783548def 0x193c31182d50d29) (w 0x1bf60d782cc8df7 0x56a37fc1c90331 0x93c0cc47018142 0x1c16055822a8e07)) (q (w 0x145413e85010a3d 0x1a342f481988a03 0x17a629283688a3f 0x141e0c285070a31) (w 0xa6e1b4829b0a56 0x1c0a28cc09f02b5 0x133437f468d84aa 0x5ec27184e5088a))) (q (q (w 0x5ec0bf82cc8dff 0x1c1e04f815e8e07 0x1c261b08365081d 0xd42385c0ab02bd) (w 0x98c1aa470d84ba 0x5ec0bf82c68e1f 0xf0402980ac8e23 0xd841c74713878e)) (q (w 0x1a3415182c68e2b 0x1172346c711035e 0x6bc1174711835e 0xf141c780590e2f) (w 0x173238cc0a3078e 0x13a432d471b89d2 0xd841b3845e8e3b 0x1c8623184508e3f))))) (q (q (q (q (w 0x174e2e98605002d 0x1c0e3848703002d 0x179632f85e5002d 0x28c391c1e90455) (w 0x6de0bd81b68e4b 0x1c9e15284b70521 0x1ca6220844509c1 0xf1a395c2870591)) (q (w 0x77c182472d870e 0xbd2398c3250e5f 0xd12399c18d0326 0x7442584735847e) (w 0x1ce615383388e6f 0x13da39dc4430941 0xc288873d8a96 0x26c2ad473f830a))) (q (q (w 0x87a3a0c6370b72 0x9d4162474383be 0x13e427b8002858b 0x13e601a83c689ef) (w 0x16523a2c20103dd 0xd423a3c2d305aa 0x1d2e13487498672 0x5723a6c18d031e)) (q (w 0x81c115474f814e 0x70c11547518406 0x1d5617483508ea7 0x14c6292854b0a61) (w 0x15aa297c54b0a5d 0x9043abc613047e 0x1afc3ab47598426 0x1d6e24884f48eaf)))) (q (q (q (w 0xb223aec2d90cb9 0xf223afc1b7038a 0x13c1e247618706 0x1d96192859e8ec7) (w 0xf023b3c0ab0789 0x734239476986fa 0x103a3b5c4ab095e 0x63417b476d870a)) (q (w 0x139415584d28edf 0x744238477189be 0x13923b9c4df09c6 0x2ac1e44775839a) (w 0x1de60e281b68eef 0x5a3afc75f0599 0xd522bbc5830aee 0x14922c1c357054e))) (q (q (w 0x14961b480030e7a 0x1cfa39ec2a306a5 0x13523bdc27704f2 0x61c00b477d855a) (w 0xd4c0e582f4830f 0x2340ad42f586aa 0x1e0608c85a48eff 0x10b221ac43f0869)) (q (w 0x612215c42b06e6 0x3bc0a7442d8a02 0xa0614082c88a03 0x12823c1c32b0681) (w 0xe4c01c44a1876a 0x12c20e7c1cf0056 0x48c212439388ce 0xf741ed85248f0b)))))) (q (q (q (q (q (w 0x12ac10584a08f0f 0x4540a747898962 0x2fc01480388f17 0xe0c20740298186) (w 0x1d4e3a9822e8f1b 0x1e3e1e3802f0e25 0xf1a02bc0570ec5 0x99c1ab47638136)) (q (w 0x14ae29583688f23 0x1e4e20480350815 0x1e561e280310781 0x1e5e3c9838d0811) (w 0xe3e1e08795071d 0xb1c1648033036d 0x1e6e09183068f33 0xb2a3cec0fd029d))) (q (q (w 0xba4163479f8396 0x11ac0d5845a8f43 0x1e961c3845e8f47 0x1b3622c86cd08bd) (w 0xf1a3d3c46709bd 0x72423847a9805e 0x14a629483688f57 0xada298c53106d1)) (q (w 0xe0c20447ad81fa 0x1ec623384aa8f5f 0x138a3d9c2d30689 0x60421a47b585d6) (w 0xa460bf8290886b 0xf9a0dac17b0369 0x111426943e786ca 0x10de0c0843689a7)))) (q (q (q (w 0xa3a1c5c3610715 0xd941f4428f82fe 0x7ae0be81ea87d3 0x7b20f7c17d03dd) (w 0x5ec0dc41ed82fa 0x1b9622086e48373 0xa321c6c3610719 0x1114373428d82fe)) (q (w 0x135622284d48dcf 0xe9a0f8c17d03e1 0x110423843a786c6 0x11d6220847488e3) (w 0x127a24ec4430939 0x1104239449f8886 0x1bae0bf86ea88e7 0x1d5a393c17f0e4d))) (q (q (w 0x5f43a2433b8676 0x1d5e1fb877c8e8b 0x13221cfc35b073d 0x5dc13e44c9887a) (w 0x9ee0bb827a84fb 0xf7a24bc43b092d 0xd641bd43df86ba 0x10c60bc843086f7)) (q (w 0x1a3228ec1770a39 0x4438c4347868e 0x1c661ae87868d1b 0xa281c5030005) (w 0x13ec00145058a0a 0x13f627e800289f7 0x612001c4ff0005 0x144c0c244ff8a22))))) (q (q (q (q (w 0x144e28a81848a23 0xda20c2c5170309 0x152c29c43698a4e 0x142e2a5850a8a2b) (w 0xda227dc54d09f5 0x152427e43698a9a 0x14462a4851089fb 0xa28bc5410a75)) (q (w 0x150428940038a82 0x140e29b85028a27 0x1422293c5370a51 0x148c28245098a46) (w 0x5ee0bd80168a0b 0x5a0c5c18b002d 0x5c400b41818302 0x5f60be801682e3))) (q (q (w 0x5a0bfc17f002d 0x17ac00b41898312 0x14a62d980168a47 0x5a29bc5ef002d) (w 0x17d400b45398bf2 0x15062fe80168a77 0x5a2a4c5f1002d 0x240cc40178aaa)) (q (w 0x3e00781988013 0x662009c0130331 0xd7c21841998bc6 0xd9c21a44318872) (w 0x10de21f84368a97 0x1d5a2a6c1c90dc9 0xd9c0c04555888a 0x5c62f081708303)))) (q (q (q (w 0x662291c6650a45 0x16f429441998cce 0x14de33585368a53 0x14ea29cc6750a71) (w 0x19e42a0453b8ce2 0x152633685488a83 0x1a3200bc55f002d 0x11cc25845b3800a)) (q (w 0x178e39d820b031a 0x17ae007800902fd 0x12ba2f7c31d0681 0xb322f8c34d076a) (w 0x35c3af45f58ef2 0xbf424045f9800e 0x17f6281852085fb 0xf04333c053074d))) (q (q (w 0x82c39d466b878e 0x1412346c4ab0962 0xca428340f581ea 0x1d5e19284f48dcb) (w 0x174a3bcc33506a9 0x1df600780130012 0x184a3c3c007026d 0xb223dbc6110eb6)) (q (w 0x1e223dcc28b01fe 0x9d436547bb88ce 0x12c411883428d97 0x70c16347bd88ce) (w 0x1f0616783528f7f 0x13d43e1c48f095d 0xf1a3e3c2310f8b 0x1f2602980050e2a))))))) (q (q (q (q (q (q (w 0x1b623e5c02f02f5 0x149c29f46d984ea 0x14fe0ff8497892e 0x9c23e6c09302b9) (w 0x1f3e1ab8353040e 0x1f46131832f06a9 0x17e23e9c4c509c5 0x18343be45f981ba)) (q (w 0x14c629883de8efb 0xfa23eac39b0841 0x1f5e206840901ae 0x18423ecc26d06a9) (w 0x10742bc47db89ce 0x12c23eec6170af3 0x139c30a47df84da 0x117c1c8845a8fc3))) (q (q (w 0xe261c4840c8fc7 0xb223f2c2a3051d 0xc7c1a147e781b2 0xbf617e84248fd3) (w 0x1f5a26cc4d909e5 0xb1a1c0c3710702 0x9b41ab47eb8512 0x1fbe17583508fdb)) (q (w 0x116c22c80370369 0xb2c15082908fe3 0x4042e947f3859a 0x13823c9c7930816) (w 0x11b41ba47f5859e 0x1fe608583888fef 0xd023fdc4d309c5 0x128c27a47fd863e)))) (q (q (q (w 0x200623084508fff 0x134a401c2e709c5 0x200a402c471031e 0xc7c3de4803899a) (w 0x1df624d877c8f7b 0x184a403c0ed029d 0x1f742338809879a 0xfb406785309017)) (q (w 0xe6c3ea8493084a 0x131427784e70c22 0x2036301860b09be 0x203e40587dd0c2a) (w 0x18443ea83d90f2d 0x1814404846d09ce 0x18243ee8615076e 0x1f7430a880d101e))) (q (q (w 0xf400f85249013 0xefc1ed83dd0796 0xde41cd87d5084a 0x183c1bc84510fb6) (w 0x180c30584611016 0x1f721edc6150ba2 0x123c25547db89be 0x1844248861309de)) (q (w 0x1f6c26284ef0fc2 0xd421edc80907b6 0x145427f47db865e 0x26c0b0815a8a2b) (w 0x4642da85990fbb 0x11622ccc1130246 0x26c0ad47e18706 0xf643c985b49013))))) (q (q (q (q (w 0x1e4e21284210246 0x1b3e1c286cf0819 0xe7e2f4852f073d 0x14be1b8837d0fad) (w 0x174a405c0510789 0xda4296480d8d9e 0x91412485068a5b 0x147614a851c901f)) (q (w 0xd4a408c3970789 0x1514264481385d6 0xfbc1cc85458a4e 0x1edc19084ef05fa) (w 0x139c2ff86110922 0x184c301860b09d2 0xa7c1f7854485fb 0x184e1d283c4853f))) (q (q (w 0xf943dbc1030815 0x13d414f84ee902b 0x15e417e8614853f 0x205e1d884aa85fb) (w 0x1bc05086db0b69 0x1f822dac3a3078a 0x119c3d387af0972 0x138c15f84c28973)) (q (w 0x20661f084cb0816 0x1a32406c5b51019 0x102a40dc37508da 0x72c3be481d87ca) (w 0x12ac258868d099a 0x1df623387a709ca 0xdc41c787c9074d 0x16d440d481f9036)))) (q (q (q (w 0x13a440c85d30bfe 0x181421a860d102a 0x1b3c30b84e70972 0x1b022e9c3db0c0e) (w 0x20343c983e508f2 0x118427485ff0b6a 0x182c14f848f0956 0x184425c860f0c06)) (q (w 0xf6c303861709ce 0x35437544798752 0x102c27184c309d2 0x11e440d83e10996) (w 0x139c21a860d0ba6 0x181c30b84b90c0a 0x6c05b443587b6 0x155c282805d003e))) (q (q (w 0x17fc2cc81270232 0x14242e8860309d2 0xffc230823108a2 0x109425584af07ba) (w 0xe5c1d884950842 0xea41c7852b053e 0x180c305860506de 0x207c30786090822)) (q (w 0x181427386110efa 0x181c30b84350c1a 0x6e17e861507b6 0xf1a02ec1cb0961) (w 0x2de1c186f50cce 0x178a17ec37d0cd5 0x83c1aa43a98762 0xf7640b868c87b7)))))) (q (q (q (q (q (w 0xd521d4c3a90ed5 0xe4434643ff82c6 0x10d61b784e70cd6 0x1f8200dc5790035) (w 0x6cc3d2447988ce 0x6cc1c3845c892b 0x36c069878c88bb 0x155e1d883c08973)) (q (w 0xb1a2bcc0ff02b1 0x3b415b459984ea 0x174617884e48b6b 0x5722e9c2ad09c1) (w 0xecc03545e38136 0x17fe08c842280d7 0x5ea301c7d309e5 0x1032302c03301ae))) (q (q (w 0xfc414d4607870a 0x4f40df81f9075e 0xb8c317413f827e 0x18bc20e857a83f3) (w 0xebe0ea822a8537 0x14121f8c0a30789 0xd02305c11b023e 0x13ca16ec2dd064e)) (q (w 0xa761938341053a 0x1836119823909fd 0x183e18c82db0681 0x189c009800f0bad) (w 0x139c31646118012 0x1b0604a822c8ccf 0x8aa3b5c25f0455 0x94c115477d8916)))) (q (q (q (w 0x1d4c0dc822e8f27 0x199e33386288f4b 0x1d161168745045d 0x8b2406c1ef0451) (w 0x1214257481784be 0x207e05583c69033 0x1de2308c6270c21 0xccc1a9462784c2)) (q (w 0xcd419986108ef3 0x74c1ca80288c23 0x7240dc40298186 0xe56018840c8187) (w 0x5941ab482182ba 0x209608c87309047 0xd0a413c11702a1 0x20143b94829862e))) (q (q (w 0x181420647718ee2 0x94c25747738812 0x20ae06a817e900b 0x20b611780550e89) (w 0xb2a417c1f30e7d 0x5ec1174831835e 0xd8c3bb483382fa 0x1643d2477786c2)) (q (w 0x20d61e383c50706 0x116422f81c90369 0x20de0808158836b 0x20e62c381010aed) (w 0x6d241dc38308bd 0xa44164483d8706 0x1fcc0db818f038a 0x21062478756907f))))) (q (q (q (q (w 0x1aa2421c2430ab5 0x14b41bd48458e52 0x1f8434c435986b2 0xf1a1bdc43f0882) (w 0xe8c1e2452d8706 0xd7c21c873e8fc3 0x211e1c8840c86bf 0x212641f802f0fe5)) (q (w 0x212e017803108bd 0x1ae2426c0dd0815 0xdbc17e484f87ae 0x41407f86f085fb) (w 0x1662429c15f10a3 0x166610c83010336 0xb2c16381051055 0x1a341c883c690ab))) (q (q (w 0x215e233845a8d1b 0x63c0c681c30e91 0xb241638105036e 0x9dc19083008e93) (w 0x216e1c8871490b3 0x56a278c49109e1 0xc4c117485d8256 0x1e404385528627)) (q (w 0x16fc03a856090bf 0x21c0a9485f90be 0x15b412d865a90c3 0x3c004853890c7) (w 0x93c00448658d4a 0x80c0f7486784aa 0x5f411448698452 0x5ec0cc800f0012)))) (q (q (q (w 0x176a435c00f0012 0x21b631e800f0012 0x1f2a435c19910d5 0x1f2e1158229009e) (w 0x21aa436c01310d9 0x3c294486b8026 0x171400985c50012 0x3c00985de8b8b)) (q (w 0x177a437c6530012 0x2940c54871814a 0x27c4384873813e 0xe2e3f1838a90e3) (w 0x21d616680d90af1 0x21de0e581c50451 0x1d1243cc40d07cd 0x1a120f2c22f03ca))) (q (q (w 0x8ba43dc3cf07ae 0x10742b8487d835a 0x211c239487f8b5e 0x2940e281b8908f) (w 0x10c2440c22b0452 0x20da29ec5070a7a 0x4cc41b48838252 0x26404f8016906f)) (q (w 0xdc2064885814a 0x22260848702910f 0x22445c1ad0599 0x1c0a446c2ef05e2) (w 0x223e084808d0126 0xe5609a83950e05 0x57a448c03102bd 0x41c44848938162)))))))) (q (q (q (q (q (q (q (w 0xdcc1f4840a9123 0x225e20e8592912b 0x57244cc4e90b25 0xbc41ab489b8066) (w 0x227e24885c8913b 0x212e42581b10459 0x228601680330459 0x134c1b887ab09c9)) (q (w 0x88416347ab89c6 0x8b402881ee9147 0x72c0e2818d10ee 0x118e23184a6838b) (w 0x109202ec46f00b9 0x77c23f48778736 0x229e17587da914b 0x1092454c2eb058d))) (q (q (w 0xdc3b948ab8232 0x22b610784ae8ee7 0x1652457c2eb09c9 0x22c62098595882a) (w 0x21d2459c41d0ae5 0x374148487581fe 0x8ba25dc2a50976 0x1b7c34a48b58586)) (q (w 0x105433d46df9162 0xa9416348b78b0a 0x22ee38186f09173 0x1e5a45ec0db0815) (w 0x163a45fc4090722 0x10542c948c1882a 0x8a2462c6931187 0x35414848c780a2)))) (q (q (q (w 0x1712464c2cb058e 0x20d2465c3350666 0x231c11648358146 0x9a413185c4918f) (w 0xbc417785c4919b 0x232418482c6919f 0x7340e4822c91a3 0x2356080883291a7)) (q (w 0x1b8409a81331175 0x216c1e348d78212 0x1a361b7868c91b3 0x236e1b783a70789) (w 0x152246ec46f0961 0x1a74446800f0026 0x1392446c2f105de 0x1caa1c8c4090722))) (q (q (w 0x27c391472b81fe 0x237e27286de8e47 0x1116222844109bd 0x238631583cd0c41) (w 0xaba036c04d00d9 0x13cc0708275098a 0x386192813d0606 0x181209ec367086d)) (q (w 0x13403542af86ca 0x10de22184a080d7 0x17aa250c10910a1 0x42c44545eb8026) (w 0x214637088528c0b 0x14c20bcc17906bd 0x10f42a2435f86ba 0xe7e1ad839e887b))))) (q (q (q (q (w 0x17aa298c0051069 0xc741a145458332 0x13f4287808a8bd7 0x18f631e886c906b) (w 0x174e17785d306a5 0x30a3c3c0050f0d 0x21b601b885388ae 0x164445c20503dd)) (q (w 0x1d9c1158487890e 0x231c44548e38156 0xb941a8488b8452 0x239e1b7873a91cb) (w 0x23a600880150bbd 0xa02475c37908a1 0x66c116428181fe 0xa8c16448ed80de))) (q (q (w 0xa4400381b691df 0x23ce15188d111e3 0x23d622084430959 0xb2a47bc38d0819) (w 0x239c23948f9805a 0x23ee094857891cf 0x23f607f828b0599 0x78c0c448ff90e2)) (q (w 0x23a4141828b10de 0x1c5646d871491d3 0x6640bd48db903e 0x1f8c23a4901801e) (w 0x70c468447588b6 0x240e0e188c88fc7 0x5ea482c1630ef1 0x20ca483c855035a)))) (q (q (q (w 0x14a2484c0ff020a 0x13e2485c0a90146 0x232c1a9490d8152 0x243e26684e29197) (w 0x219c00780131065 0x244612782550332 0x219c00780130a6d 0x1502433c255049e)) (q (w 0x1aa4004800f0026 0xe2e1c5845e9227 0x242438580ff0fcd 0x1f9e3bb80ab120e) (w 0x2c37884a10e11 0x1bc61cd84828943 0xb1a267c4cf0985 0x27405e4909834e))) (q (q (w 0xcbc196886a922b 0x246613188a6922f 0x1d5248dc4eb0279 0x4c432475584d2) (w 0x1a410848658d4a 0x13a44324069893a 0x3c0098180923b 0x11d248fc43f0012)) (q (w 0x9fc2a24921835e 0x2496009817a9247 0x1f6a493c199001e 0x3ac2824929849e) (w 0x24b614485cc9257 0x24be13082671245 0xc52498c16706a9 0xb2a097c331025e)))))) (q (q (q (q (q (w 0xcc1644933806a 0xb223f5c2890fd6 0x24d601981a91246 0x117a49bc80f0a55) (w 0xbc47c49399236 0xa2413f84d291f3 0x239e47384b09277 0xb1a49ec1030591)) (q (w 0x6ac491493f835e 0x22ba4a0c2c90596 0xbc4270494388de 0x2514177891e928b) (w 0xbb448f494589c2 0x139c2c9494785ce 0x41c41c49498b1e 0x4142bb483987fa))) (q (q (w 0x4c2bb494b81fe 0x162c004858b001e 0x3c0048548929b 0x5f234ec69d0026) (w 0x17924a7c0130012 0x19fc009800f0012 0x1a040d186208cff 0x1fc623387f08d03)) (q (w 0x21aa4a8c39b0f09 0x3b42c3495391ea 0x77c314495581fa 0x225c35e49578c32) (w 0x256e20e86bc92b3 0x1dce002800b0ee5 0x1401781ef0455 0x464091859692bb)))) (q (q (q (w 0x15ec077862292bf 0x3c00b40ef92aa 0x4c0048536802f 0xae24aac699001e) (w 0xb3c1a7496181fa 0x25960b2835492c7 0xaea4b3c2410685 0x11ac2e8496984f2)) (q (w 0x25b6043821c92d7 0x1afe3ac86bf0cb1 0x22923acc33f0cad 0xb541a2496f8922) (w 0x25ce12d835492e3 0x1c8e391872b120d 0x1daa395c8c710a9 0x64c3b748558132))) (q (q (w 0x48c03a81508edf 0x25de171834092eb 0xd7a372c3270dc9 0x25c3964979819e) (w 0x25f6037881092f7 0x8aa4bfc09902b5 0x2a43a249818146 0x1dfe095877e9307)) (q (w 0x13da1efc3ed07bd 0x119c270411f823e 0x11fe248847e930b 0x1bea4c3c5470991) (w 0x193c1a082cf0c06 0x109237dc64f063e 0x18e223ec4f508fa 0xcd428f46fb8df6))))) (q (q (q (q (w 0x3be07786c49313 0x544182806f075d 0x160c44e8988875f 0x3bc31c498b86aa) (w 0x66c113498d8b82 0x26261998988931f 0x138a4c8c4e70d1d 0x158a4c9c4cd05de)) (q (w 0x974348825b07ae 0xbbc48249958df6 0x19ec47184ae932f 0x158c1eb83cf0d22) (w 0x26544c686fb02ca 0x2ac43b867a91c7 0x262428f87810ea2 0x18e4273868f038a))) (q (q (w 0xd541ab85830d26 0x263437d899511c6 0x265607c84f691c7 0x266619281150605) (w 0x266e15182a10e19 0x1fa24cec02f0185 0x77c4c8499f8482 0xa601484b29323)) (q (w 0x13fc08dc11b023d 0x3ce0798994823f 0x7740d0819d0ef5 0x264431c41d783ae) (w 0x1e024cac8e30c12 0xbbc1a949a182c6 0x9a413189890a3e 0x1e043ad86911316)))) (q (q (q (w 0x1cfa3c0c4e70d1e 0x6840ce803d018e 0xb3c10c821b056e 0xbec1aa83530462) (w 0x21643c083170646 0x188c2f3868b0cc2 0x158a17dc9a11322 0x674130877b00e2)) (q (w 0x86410d851f0342 0xd4c11882ef05e2 0xc8c2d281631316 0xc1c1828317064a) (w 0x26542f3868b0cc2 0x1b7c31c862305f6 0x238c304898d0df6 0xbee0ef830080e3))) (q (q (w 0x140a038c0710d25 0x161a281c08100f6 0x1a5431c831f12ee 0x1fa411883ae8ac7) (w 0xebe31c831f0246 0x107a2c3c25f095d 0x17021b4c3690a6a 0x1f1c3f443af875e)) (q (w 0x1a4220fc639063e 0x18e418f841f12ce 0x1fda1d7c3af0c12 0x14d625784b10936) (w 0x19ec2f3c0870db5 0x198616783408c47 0xc1418080cd0a39 0x8ac0f1851e8603))))))) (q (q (q (q (q (q (w 0x1cac4838885034e 0x8c4125890f0f72 0x198c1a087e9059e 0x107c3488639063e) (w 0xebe0388563075e 0x18e41d7899f0c11 0x20aa1d7c41f0d22 0x20c416388c71142)) (q (w 0xa943d5441f835e 0xebc349451d89c6 0x231c40643af8c9e 0xa8c15382c68ac7) (w 0x1a2e0d388c88c13 0x9f237dc97d0901 0x1141cf427d8bfa 0x85c116801a8bfb))) (q (q (w 0x85e118806f0336 0x3360bb80cd04f9 0x1d4a13ec2470689 0x12c0a5472b8146) (w 0x1d4e054822e8097 0x21ec2b083cd0ad5 0x1e061fb893a8ac3 0x15ea3fbc07702a5)) (q (w 0x15fa0fcc74703f2 0x13923a3c7470eba 0x69c116475d88ce 0x3c4a7480d84ae) (w 0x1004211487b8332 0x238e0d1821c8803 0x243e132826b0a89 0x1492200c401029d)))) (q (q (q (w 0x5ec163452587a6 0x193403c855c929f 0x25f6091840092ef 0x1b6a4c4c1190b45) (w 0xc7c3f48305042a 0xb541a042158246 0x26362e785b71317 0x13bc27983ad0a7d)) (q (w 0xd9c1b08458875b 0x100408e852486cf 0xeac21244598822 0x14fe49187988a4b) (w 0x5e0048013002d 0x264600280070271 0x23224cac1230c31 0x5fc4a749a18392))) (q (q (w 0xeae1d585fc929f 0x16a22fec93b09c5 0x23aa2d4c5a30736 0x124434248eb8346) (w 0xb5434449a38d06 0x4c29d49a58c42 0xae24d3c00f0012 0x133427049a981ca)) (q (w 0x1e6e0ef879a9357 0x26b613a82890c62 0x21ea4d7c20f0959 0x77c35b49b18402) (w 0x20942d749b38c8e 0x1aca4dac6470d6e 0x9c24dbc64303be 0x190a4dcc18f0326))))) (q (q (q (q (w 0x209c2ce48439086 0x179c2b949bb8db6 0x269a4dec5850afa 0x107434446a18d42) (w 0x107432349a78b0a 0x269c4de85e7137f 0x15bc20e854e937b 0x25924e0c9a7079e)) (q (w 0x159400b49c384c2 0x15964df857c802f 0x26fe130826d0d41 0x271613381671139) (w 0x99c4e3c16706ad 0x272e0e688ae9393 0x269c4e6c3cd0d85 0x1bce17486f2939f))) (q (q (w 0x38a4e8c9a309e9 0x5260a3814907f2 0xd3a1fcc8450a89 0x27560b389d384c2) (w 0x22ba3f6c1670fd9 0x59c3ec49d788ce 0x276e27586b493b3 0x26641a883350b49)) (q (w 0x147e28f863904c6 0x19ee33d83cd0d21 0xd4c1a8826702d1 0x27760c6818f0672) (w 0x52a311c6230c71 0x277e19a83510412 0x1e1431e49e182d2 0xccc33f869d0736)))) (q (q (q (w 0x25b4118834f066a 0x66c4e08167134e 0xcd44ea434f858e 0x275625a87b492db) (w 0x22a42048457115d 0x115c20749e393aa 0x279e25b87b493cb 0x21c4dd49e393c6)) (q (w 0x269a1a7c34f134e 0x27a607289bb90c2 0x27ae13189af06a1 0xd3c26089e90815) (w 0x139c20a862313c6 0xd3c17589bc869f 0x26f6260840a869f 0xbac4f4c9e70f31))) (q (q (w 0x1d7a4f6c34f0426 0x84c4f7c2cd0ee6 0x3941a784150c46 0x3944de89ed1376) (w 0x105431189ed1376 0x27744e489c0869f 0x272617489e31377 0x102c0e484bb09c1)) (q (w 0x23724f6c2c90596 0xe3420449f184d2 0x27b408589d50722 0x27724e4c9c905d2) (w 0xb224e3c267138e 0x27244dd49d5937a 0x1054311834f05d2 0xb2413a879a869f)))))) (q (q (q (q (q (w 0x139c34786c501ca 0x22b43f746238c72 0x278c4f4479b84c6 0xf5c2b749bb8426) (w 0x10744f4c6c31393 0x27ce362863c93db 0x27d62b2878b10fd 0xb1c4fbc3830f1d)) (q (w 0x105431182130f32 0x11cc4f549f9869e 0x27cc41d89ed086a 0x27e414182c3097e) (w 0xd3c20a86231376 0xec425749f981ca 0x2de13680b70dea 0x59c1a983331201))) (q (q (w 0x111c1bd89f512da 0x3941098799058e 0x27d2480c1030216 0x240414189f312da) (w 0xd3c31189bb13f2 0x1e32480c0e5082a 0x13043b649bb8982 0xb2416589bb036e)) (q (w 0x105410986231202 0x1b1431c4623869e 0x20ec25e87ae8edb 0x3943b686230582) (w 0x1c4a480c415069e 0x1940a547138426 0x27cc0c48057066a 0x130c37383fb07ee)))) (q (q (q (w 0x1db43898361080e 0x59c313471381ca 0x27d438989f30c4f 0x42c08189010a96) (w 0x105407282bf0eda 0x139c31182eb05ca 0x1e3c1664713869e 0x139c4dd8383016e)) (q (w 0x1d7c1c2878e9203 0x211c3ef89bd059a 0x1c4c1a782131202 0xe1631182eb0dbe) (w 0xdec17e84bd0d99 0x139c223878d0706 0x12f60e7840c85fb 0xe1417e89bd13dd))) (q (q (w 0xd3c10987130dbe 0x1e821c2c62305d6 0x279c174818d0dfe 0x1bfe36285da8c47) (w 0x16c389c06f02a5 0x5140a084690752 0x10d41ab83510962 0xba44ee819104d2)) (q (w 0x84c0c684e703d6 0x40c31186ff13da 0x1054072876d0216 0xe1417489c7069e) (w 0x51625b84e28283 0x70c0a284b113d9 0x50416482cb0392 0x5061c282e9138e))))) (q (q (q (q (w 0xd3e081810b0301 0x14ea0a0c4e90281 0xea62f28385879a 0x5a4311c33311c9) (w 0x9c60c987cf04e2 0x1e141e9841b073d 0x19f631b867d0d0a 0x19f437fc3cd0d71)) (q (w 0x5044eb83a90076 0x5ec1b186f48cfb 0x1e341d286f48f1b 0x11dc3b6893d0cfa) (w 0x84c3cc88a9082a 0xf34359467d85d6 0x13b23b6c6830deb 0x50445480330cfa))) (q (q (w 0xa943da467d81ca 0x19f406a82910f1b 0x5044ad467d8282 0x275c479467d8cfa) (w 0x1e342a247df85d6 0x84c3ef87ef04c6 0x1f7e17582c90e52 0x277c27183f709a5)) (q (w 0xfe414880d901a2 0x135c3e7827102d2 0xb22068c2eb0592 0x169206cc2eb0f1a) (w 0x37420786391332 0xfe4148845712da 0x147406880d9115e 0x1ca426b82130fbe)))) (q (q (q (w 0xbac16482750596 0x1a1c1e7856c81a3 0x9c61c1840c81b3 0xdc3c7478d8dbe) (w 0x84c4e0878d036e 0xb2c20a814101a2 0x1534207478f8cfa 0xa4428f89eb01ba)) (q (w 0xd4447a82a30a8a 0x504068878f04da 0xb2413a82cb082a 0x77c10c451f8cfa) (w 0x1fcc42682cc8f1f 0x50433e80d10dbe 0x181c0db47df882a 0x23ce10989c113ee))) (q (q (w 0x115405d80530919 0x126410884ad0692 0x23d4007806303ce 0x1264257406384da) (w 0x12f4031817b0026 0x23d438482e50366 0x1264004406384da 0x23d403181b7095e)) (q (w 0x1b7c3ef88f304da 0x50433e80d10426 0x13b428f82e5082a 0x19f406889cf0282) (w 0x1b7c13884150282 0x10540a0867d01a2 0xdc206869280c7 0x84c3ef8063036e))))))))) (q (q (q (q (q (q (q (q (w 0x18e20a81410cfa 0x1b3205dc3d70ad9 0x111c1c1837b0702 0x1fcc01b883e81a3) (w 0x22bc35e41e78bf2 0xba420e88c90392 0x18e0a08063031e 0xd441bdc32d10c9)) (q (w 0x275c4e0826d0fb6 0x16b404388268703 0x21944e086270d0e 0x5044eb838105ca) (w 0x2dc349438180c6 0x1a4c4fb883a816f 0x10541098381016e 0x18c0a084eb027a))) (q (q (w 0x1ca448c853e816f 0x24bc453438185d6 0x34436f448d9246 0x1fea068c4eb027a) (w 0x9fc457847106e2 0x234225ec2eb0f32 0x9a41a8818f0356 0x23443f7451f85d2)) (q (w 0x63c4e587ab0a7f 0xd420c8c2e90322 0xe044ad45f98612 0x18c0a08213016e) (w 0x134422b87d6816f 0x1ca4491800f1152 0x19f617584e3115e 0xfec0b481310295)))) (q (q (q (w 0x204c130820907ee 0x64c19788a709a6 0x1fe408183a90cfa 0x82617584e30cf6) (w 0x24ec3e783fb13c1 0x250424683110f02 0x1ca427182090592 0x269a104c21305d6)) (q (w 0x50410486bb079a 0x2dc20a841d00c6 0xea624884ee8413 0x1f5a246c68f0d22) (w 0x19ee1c187af07ea 0x138c27584c5091a 0x50410480d105d6 0x34605b841500c6))) (q (q (w 0x2dc06884bd0d79 0x107403181410426 0x5044a1895a816f 0x246c41d40d1816e) (w 0x1b7c35d83cd0d12 0x1af2104c1ab12d6 0x2dc06882090322 0x18e0a08063083a)) (q (w 0x3c0cc80091249 0x3461eb855a816f 0x12ec3da41418c86 0x1e6425d87968323) (w 0x826237846d08ce 0x824246c3cd0b95 0x173c17588af09c6 0x16f420a85c1083a))))) (q (q (q (q (w 0x82603185bf0426 0x1e6425d87b70e4d 0x138c45789d708de 0x278c33d467d85d6) (w 0x1b2233dc2eb09c6 0x84c20a85c10cfa 0x12ec1c846cd80c6 0x1b344e3879908e2)) (q (w 0x138c2e0867d0cf6 0x84c1758415115e 0x12c2104c20900c6 0x173a1c8c26908d2) (w 0x8260318209083a 0x8221c0c9430701 0x1382031c0630e36 0x6ac23588a9096e))) (q (q (w 0x11a613a82fa8413 0x1662235c7791299 0x1eac46444bb83be 0xdc0db44e18e52) (w 0x1f3c48183568cf7 0x266436c878a8cfb 0x271c23546cd8ae2 0x2322235c16712da)) (q (w 0x153a36cc79911e2 0x18c2be871b92ea 0x15f4366806308d6 0x1244231446b80c6) (w 0x156c17d85688d9b 0x11ac03185728ef3 0x15cc313871a88d7 0xba4172894d0afa)))) (q (q (q (w 0x2522235c06308d6 0x11ac2b881150e62 0x226403185730afa 0x73422d406380c6) (w 0xcbc4e941ab8356 0x1b7c08489d488d7 0x1cc64eb80630e37 0x18f434e84690f31)) (q (w 0xd5c18b833504d2 0x84c0b1890506a6 0x135c3cd83f888d3 0x139c23487490506) (w 0x1e2e03187310426 0x1447c813710a1 0x18c3c5871a8f37 0x1d2e0c6874a8f17))) (q (q (w 0x11a43a482830f16 0x18c10984e70e62 0x1cc64eb86de88d3 0x1e2e08482711381) (w 0x1cc603189d70e62 0x1e6414087270f69 0x18c10989430db2 0x1b62393c73108d2)) (q (w 0x58c482835704d2 0x6dc140879a8f6f 0x42416583fd0db2 0x1c9c3db874d0dbe) (w 0x1cc423480630426 0x164420a86908503 0x1a461e3856088d3 0x1a42347c8c10d1d)))))) (q (q (q (q (q (w 0xb24163815708ae 0x278c46f84e3096e 0xa0403182090f9e 0x42417e42098426) (w 0x1c6a17ec0630dbe 0x1c02104c0630412 0x26dc2cc46918256 0x139c3bc83d70c86)) (q (w 0x8c40e187a104ea 0xd4c1ab87cf062e 0x84c140806302c6 0x15f420a86388db3) (w 0x84c0a287488e03 0xc94279414580c6 0x15c420a85a48e37 0x82436c81448b4b))) (q (q (w 0x102c1ec85fe828b 0x4242b2887f0413 0x1b640a287278dbe 0x241433e414580c6) (w 0xa04031821302c6 0x6444f2467d828a 0x42416482cb115e 0x169438d87008323)) (q (w 0x18c0c884e3098a 0x1e2c03141918cfa 0x6460c886df0322 0x1d244dc82a306a1) (w 0xf5c2a742a389c2 0x27a436185a5883a 0x18c10981910546 0x51633e81450502)))) (q (q (q (w 0x57409588f9129d 0x4144a7419182b2 0x6620c8c7b90322 0x6441ab890504ce) (w 0x6460b2896d0efe 0xb2408488030dbd 0xd5c13083390506 0x5140c8816506a6)) (q (w 0x4143e6419180c6 0x23ec3bf85388503 0x18c0a281650502 0xab427141918322) (w 0x204c1ab82610672 0x42436f42a382ca 0x98419c88ef0cfb 0xa8c0b2835306ae))) (q (q (w 0x51603181450322 0x646447810902b9 0x15dc151c41d0a81 0x58c47d814505d6) (w 0x19f40ac46d980c6 0x19f60b182eb0256 0x58c3a782eb1381 0x51433e86d9020a)) (q (w 0xbac36f467d80c6 0x42438dc1450db3 0x2054381474980c6 0x1d240a282eb0dbe) (w 0x1d3e050852c8e07 0x51417580631382 0x12c2381c71b0e06 0x1de61748847069a))))) (q (q (q (q (w 0xbac38d87030e92 0xbf44e04703828a 0xbf6381814505d6 0x6dc16689bd0dbd) (w 0xbac109874905fa 0xb3217ec14505d2 0x57c207802f0982 0x41436f81371122)) (q (w 0x18c17e8005000e 0xbf633e814505d6 0x103e13189af06a9 0x4dc25c80070161) (w 0x4240ac815d009e 0xbac03182130dbe 0xbf425cc1450cfa 0x1c0db88748e07))) (q (q (w 0x57402781368e93 0xbac36f810902b2 0xbf438187490cfa 0x84c031814505d2) (w 0x1c6c40a8190826f 0x4de031813702ca 0xbac03181630e4d 0xcd438742fd828a)) (q (w 0x12e617e84b88cfb 0x4243a4884902b9 0x84c17e84b90dbe 0x51417482eb00c6) (w 0x22f40ac4137826e 0x1c6c0848191028b 0x4de031813702ca 0x14e217ec9d70701)))) (q (q (q (w 0x2840af438181fe 0x84c17e86de8973 0x2ac4854703826e 0x1afe10986be8e1f) (w 0x128238dc267137d 0x1a6443344a18022 0x1c9e1fe88d68d33 0x125a3a4c1610efd)) (q (w 0x5dc0eb443b8876 0x125e0bb877a83af 0x1eaa29ac1950a69 0x1ca428e477b8e52) (w 0x128600a84a08a3b 0x1cc23bfc2650a69 0x2192398c06302ca 0x1f4428f878b85ca))) (q (q (w 0xdec1a9479b89d2 0x1f44274851f0f36 0x6da28fc1370e62 0x57c1a888f904d2) (w 0xb2c16483110612 0x1e6e42384b08e63 0x1c0c08487790e61 0x18c09b82fd0a3e)) (q (w 0x9a443242fd8426 0xd4c1ab832d0a3f 0xba43c547038fa2 0xbf43e884e90e06) (w 0xe540ae42fd826e 0xe021cac83702b2 0x72429f4703820a 0x22bc25e818f1396))))))) (q (q (q (q (q (q (w 0x84c17e84e90dbe 0x12442b444bd826e 0x14fa398c4a70a7f 0x59423484a707ae) (w 0x18c09b82fd09d6 0x1fbc196800e8a7f 0x1c0c29f82310fb6 0x13ac09e87a3088a)) (q (w 0x12f436f88af08c2 0x14fe031813709d2 0x134c45b83730cd5 0x115c23487b5079a) (w 0x14fc16482cb04fe 0x13a427586df115e 0x1b6425e813705fa 0x1f3c19687e2897b))) (q (q (w 0x4dc109835306ae 0xe02269c4bd05fa 0xa040ad8159011a 0x18c26983530616) (w 0x14e2185c4bd026e 0x13a41854381826a 0x2702185c6d9026e 0x1b8447c817b0142)) (q (w 0xb2c0b283fd0942 0x12f608482c9050e 0x4240aa88870e4d 0x42416584bd09a7) (w 0x1dec22b840c897b 0xb2c13f84bd115e 0x219225ec1090592 0x22ec02480510422)))) (q (q (q (w 0x2254206849d1122 0x146370810907fa 0xa1c058878d0ebd 0x1441098007001a) (w 0xb9417481090dc2 0x1a4432405185d6 0x134c44a82cd061a 0x42402881350266)) (q (w 0xb94174816502c6 0x12f42758349069a 0xc2c17e813700c6 0xc2c0848137072a) (w 0x14609b84e900c6 0x2682031c20510f5 0x2c6423818f05d2 0x15a209bc8f90e59))) (q (q (w 0x8460ef89b70486 0xdea097c287025d 0xccc48942fd865e 0x131c21c853c8617) (w 0xc36248896f08ca 0xc541b5828702fd 0x27c0aa80a500d2 0x18e2034c1e10456)) (q (w 0x1c7c20f40a58826 0x55418a417f835e 0x814114822b057a 0xb9425788f510d6) (w 0x5563aa870d04ba 0x12ba1bdc205095d 0xb941a9439591ce 0x248421f891f068e))))) (q (q (q (q (w 0x254a1a3c24f04aa 0x1bcc00d825d0b06 0x6bc25f82c6887f 0x173c20b857288cb) (w 0x954127830a893b 0x1be2185c35706a6 0x231c43444bd866a 0x131e1a381af06aa)) (q (w 0x1c343a688ad0729 0x7242b144d384ba 0x14f625883950393 0x97438684d3066a) (w 0xcd627384e90036 0xd6229fc0510c29 0x14fa013c44f004e 0x69c432444f89d2))) (q (q (w 0xb24165827f0a7f 0x1a443246399252 0xb94174834d0692 0x4240b181650c72) (w 0x64405589c080d3 0x424034883702ba 0x1022034c44f0dbe 0x14fc163463986c2)) (q (w 0x14fe1a8832d0612 0x2a411482c11175 0x1b3435046d98e4a 0x95411886990d3a) (w 0x1bce089814e8d9b 0x8842e6832d062a 0x9fc16482c701ca 0x24a429f89290d9a)))) (q (q (q (w 0x1a6034844f0d7a 0x1f2a29fc24f0d99 0x1c24205831501b6 0x14fc11482c1057a) (w 0x21940f0832f0dbe 0x113c03482e505d2 0x1a627584e90d7a 0xc5c3ad432f89da)) (q (w 0x8c4366c351089f 0x163a231c49108c6 0x118e23186f9883a 0x77c18683230b31) (w 0x1c0e36285c68b33 0xa0c16480e50212 0x8c42cc801b0d32 0x18fc35586cd0bda))) (q (q (w 0xcbc03486df08c6 0x118e25d801a865f 0x1b0a25dc0510035 0x14fc25d432f865e) (w 0x1592197c32f05ca 0x59c2d2453f80d2 0x16643ab887e8b33 0x113c1aa45998922)) (q (w 0x1be4197853f0b32 0x1d5c2d7432f8d86 0x1aec0b389c8889f 0xc5c11884628a7f) (w 0x14fc1a983570616 0x189c4e4430b8c8e 0xc2c17282e91226 0x1adc2488647089e)))))) (q (q (q (q (q (w 0x1a6034832f0d76 0xc2e03484e7112d 0x1af2197c18f0d15 0x1a603484e70616) (w 0x11d2185c1530b99 0xb1c20f84bf04aa 0x107a227c1af0e3e 0x2702231c2e904aa)) (q (w 0x96c418834f0146 0x1c5c1148347069a 0x118c490813d0912 0x1a436f81af0e3e) (w 0x231c1a743478976 0x113c16684c7069a 0xd1c21984bf09d2 0x6bc38f84631242))) (q (q (w 0x1a603486df0976 0xd1e0c782e90e95 0x21ac48b81550fa1 0x128439182e505d2) (w 0x16b20aac25d11ea 0x1bc4694433822e 0x3942588827108e 0x1734219814f10fe)) (q (w 0xff425d815504ba 0x2422227c0690dbe 0xc261a489170612 0x1b6405781310629) (w 0x8ac09781ad057a 0x113c03181670452 0x1d5438688e5095e 0x55412e88f50612)))) (q (q (q (w 0x1b7c1fe80690976 0x4bc3e8843e825f 0x4be25d821300d2 0x424058c0b10961) (w 0xb04058413184ba 0x97425784d31116 0x5a404785388163 0x266c17281ad127a)) (q (w 0x121443582290456 0x4c447a80b10932 0x4bc12e8347095e 0x2c603486df0976) (w 0x21aa098c2e9065d 0x2c427684990c46 0x4bc09884af11ea 0x2c603484bb04ba))) (q (q (w 0x12bc05883db087d 0x1a425d825d0426 0x222c160879a8163 0xcd429e82e9100a) (w 0x1b7c05884e709d2 0x1a425d825d0426 0xb9403184ae8163 0x8a438f8463083e)) (q (w 0x97447a80b1035e 0x1e62034c0690976 0x29432340b18f7e 0x4be1b28638814b) (w 0x231a098c87310b9 0xa2c49e4155834e 0x2f4030816a82d3 0x13a444b416b8182))))) (q (q (q (q (w 0xb060b08578857b 0xb9614381030ebd 0x14ac3f482dd101d 0x15d42c0857f07a6) (w 0x10642b286c30b12 0xba603482bd083a 0xc2616680dd0fe5 0x20ca197c7490a75)) (q (w 0x1c0c31f43358eee 0xd263628636868f 0xeba1edc41d0afd 0x159220fc4130816) (w 0x10fe07285730d8a 0x253c0c3818b05ed 0x1af2231c12f089f 0x139c35b44c789d2))) (q (q (w 0x19744cf864689a7 0x131c35d861700d2 0xba426344ed85d2 0xfb414a8936898f) (w 0x17fc1a085250606 0x14fe18e85eb0232 0x15e63f4831f0ffd 0x109a2ccc97d0b9d)) (q (w 0x13f41cb84278196 0x22c030850f00b6 0xc1c0ea83d70ade 0x39400e82c904ea) (w 0x173c36381230db6 0xedc05186df0dc2 0x16bc01d84ed0426 0x17ec33b86a70a7e)))) (q (q (q (w 0x191c35d8345059e 0x1a4174865d098e 0x13f61e6868880b7 0x16e17486bb00b6) (w 0x78c28882931225 0x22c406822b0a1e 0x84c35385fb076e 0x13f42b7808f0076)) (q (w 0x173c36386db003a 0x914124856f0e92 0x16bc02d82310496 0x1a9c33b85fb0a7e) (w 0x191c27680690cba 0x16e17486bb098e 0x108a122c0cb06bd 0x1e1227ec40b07b2))) (q (q (w 0x191c2e7850f9022 0x169604f86e08a23 0x1a52311c0ff0e15 0xbda2cac2e90b2a) (w 0xb3406f81a70552 0x40c14583e502d2 0x165403486bd01bf 0xba4276805b0a82)) (q (w 0x53c07d845880b7 0x1a9c33b85fb0d2a 0x53c07284fc81f7 0x4d42e780fb02d3) (w 0xec08982e90d76 0x4ac2cc40fb80b6 0x19dc2fd853f0b5e 0x4d634a86470d4e)))))))) (q (q (q (q (q (q (q (w 0x5a427e81090b9d 0x16c07d81350226 0xba435d80690cba 0xc0c07286ca81f7) (w 0x1a5209ac14f0682 0x16bc09485cf0802 0x1a9c33b85fb0a7e 0x1aec20586470226)) (q (w 0x36c06980690cba 0x131c02d80fb0a82 0x1d242a0405b85d2 0x3ee1fd814a81b7) (w 0xba61f4837111ed 0x1daa17bc0591015 0x8c425843e9811e 0xeba1fdc65b068a))) (q (q (w 0x116603484018826 0x42421f44c7857a 0x131c20e883f09db 0x102a29fc2bd001a) (w 0xbdc11542e985d2 0x114426d83450462 0xb8413e44db8146 0xc6428585070116)) (q (w 0x742f4852b0636 0x48c36d8525026a 0x1a5c31f85c7068e 0x66c26d85ed0cd2) (w 0xba43f98377076e 0x106421f840d0cb6 0x84c01d800d083a 0x1a415e84010b4a)))) (q (q (q (w 0x1f542c7403b8a7e 0x13043af408b8b0a 0x116420e84ed083e 0x9f603482bd0076) (w 0x1084045839707e1 0x1a4276841f07b2 0x1a420983af083a 0xec27382bd04fa)) (q (w 0x22e12c81548077 0x13b420681e7083d 0x1a4209841d075e 0x20542314155857a) (w 0x1a401d8413075e 0xfea0aac155057a 0xc2449e854d059e 0x40c20f840d01ba))) (q (q (w 0xaf403484c708c6 0x118a06ec05b0076 0x37420080df81be 0xaf4034803b02aa) (w 0x44c27684fc8077 0x107415e84c70076 0x172443b85be8077 0x55601d86bc81bb)) (q (w 0x55427487e90c8d 0x197430b856f047e 0x1b7a0f3c0690076 0x15040f3808d0dc2) (w 0x169436f408d8076 0x23601d8541011a 0x55414585f50f71 0x15ba0f3c08d01fe))))) (q (q (q (q (w 0x188c04c8689079e 0x23407f815f03ce 0x854323408d8076 0x197404685cf09d2) (w 0xec0aa861700d2 0x9f6051851083cf 0x9f4344895109a5 0x13a401d86470b9e)) (q (w 0xec2a081e702aa 0x25f434a427d811a 0x55427480df0c8e 0x1a401d808d0b9e) (w 0x2360f3827d001a 0x260a06fc1cb04e5 0x13a43494155835a 0x9f6055833483cf))) (q (q (w 0x3a029c053078d 0x133a15ec9110dee 0x38c0a542e18506 0xd841b183c081c7) (w 0x110422184aa85d3 0xc6621b84ae8613 0x1f3219ac0a10c25 0x40440e4347820e)) (q (w 0xfee4c4830487e3 0xd4a200c32b0eb5 0x13ca20fc5550dce 0x237221fc4df098a) (w 0x1fc4233845b0386 0x1bac39e828c88b3 0xfcc1fb84c288c7 0x1c60f3807087ef)))) (q (q (q (w 0x1ce20f3c1071041 0x131e1ab83550e66 0x186a267c0a702bd 0xb420644d38e8e) (w 0x12443ab44db8062 0x19642cf865709db 0xe34086840c89fb 0x43618484e70f76)) (q (w 0x1034260854d0599 0x25442f2450b8816 0x144608585290a92 0x22ec26087730599) (w 0x139c1fe85110816 0x1f542e44511902a 0x8c43f4453f8b7e 0xfcc21483b5095e))) (q (q (w 0x1a2421f87bd117e 0x19342c2831f083a 0x15361ed865c887f 0x153418f81f90681) (w 0x15be37c86b68aab 0x15542c2c1090a15 0x16661e785688b2b 0x1b8420684db0719)) (q (w 0x1f542cc45a58212 0x11b43cb83d90b33 0x1e242ca85ed8f76 0x10fc0b084e70612) (w 0xcfa2cac42b02c6 0x15340fc831f0f8e 0xc243c485f58b0a 0xabc3a2461389ce)))))) (q (q (q (q (q (w 0x9bc439813102ba 0x1dcc0bd41318326 0x4242d282cd0256 0xed4257813105e6) (w 0x130425a842909c6 0x11b445f83e507e6 0x13a430987bb08de 0xc243c485950856)) (q (w 0x107c261413189ce 0x114c080846307ee 0x13a4204840b117e 0x16644d3426f8b0a) (w 0x9be273826f07b2 0xbbc44687d50cfd 0x22fc1ec84b509c6 0x12bc134826f0f76))) (q (q (w 0x10ac098867d086e 0x139c18487890b2a 0x19f413683188263 0x1a0c340878e84df) (w 0xabc3ea8548855f 0x12bc42a82310036 0x10a43bf83b503de 0xf641f283f30322)) (q (w 0x9bc2fa87bb117e 0xc243c481310e92 0x79c21584e909ce 0x48c0b441318b2a) (w 0x263218cc5bf055f 0x16ea1fbc31f055e 0x5b21fbc3f7055e 0x17c4271441f8262)))) (q (q (q (w 0x22fc1f984b50852 0x139c18487890f76 0xfda20fc41f1382 0xc243c483190bda) (w 0x114e45985ce87ef 0x118e28580e50d8a 0x8c436287e90b75 0xfcc206853501ca)) (q (w 0x200c45f838d001e 0x118c3dd846f08da 0x4c41fb8511000a 0xe3627383090f12) (w 0x9a411886dd0d39 0xd4c17789c087ef 0x217c33e83f70666 0x10dc257825d0036))) (q (q (w 0x10ac20f838d0cfa 0x238a1c6c4e70262 0x172431486ab010e 0x12bc00d82310faa) (w 0x136c1da81ef0ed6 0x434214877f000a 0x22fc1ec83e507e6 0x13a42aa87bb08da)) (q (w 0x1e240988319071a 0x1dfa043c4e70612 0x22fc2e2810d87e6 0x114c3dd846f1006) (w 0xed627383090f12 0xf9627389510add 0x200c45f810d001d 0x10fc1f287bb08de))))) (q (q (q (q (w 0x139c18487890a22 0x4c41c68087076a 0x139c0b3826e810f 0x21e215838d010e) (w 0x43634285790c99 0x5843a481e70709 0x10ac1f8810d0ac2 0xabc2e54131810e)) (q (w 0x21c098810d079a 0x17943a48560821b 0xf3419785608263 0xfc40b181e70262) (w 0xf344a885ca8263 0x139c09883190dea 0x21e043810d0856 0x5843a481e70bb5))) (q (q (w 0xd7a086c4e907e2 0x1f540b483ed023a 0x4342dc83cb07fa 0x18dc21583cf0ab6) (w 0x21c31d84e70c82 0xe6c455408789d2 0xdb41b58428821b 0x13343d34087810e)) (q (w 0x79e134889c8263 0x87a134c4d90681 0xb3c301426f8346 0x18444ec85588633) (w 0xb5c0cf82b8865f 0xdae1eb855c85af 0x22721c6c89f0b95 0x25521dac2f10eea)))) (q (q (q (w 0xf964cb89c50c4e 0x22721f9c6d70cb1 0x268c277426784ce 0x159c0d1855887ef) (w 0x10ae0d886c0883f 0x9ae132826b0c79 0x7b221fc41906bd 0x18aa030c06100ce)) (q (w 0x167a0f6c6ad0346 0x40c0be4463904e 0x20c2081c2cd0c0a 0xb443e44b58cc2) (w 0x136614183f88983 0x14d226dc0371265 0xbc0dc450b84c6 0xbc4177886a805f))) (q (q (w 0x8a44ce822a8a23 0x159e20d852a8aab 0x138a155c2ab05e5 0x24e2179c2e71172) (w 0x181a1c3c1b3070e 0x4540a8410b8216 0x16163e1829e8adf 0x1656002800d021d)) (q (w 0x10c01181bd105d 0x54410e821b018e 0x12c2021c29902a6 0x82c1c940c788da) (w 0x10c1a141bd8f62 0xf043434043868a 0xa663c888648417 0x1e4a236c8af00d1))))))) (q (q (q (q (q (q (w 0x7541824599813e 0xc1e0ef83068b4b 0x19722e2c32b12cd 0x6bc22f45ed8076) (w 0xc4e189815e8be3 0xd9a02ec05d09c9 0x7d4182436788ce 0x7e426941f583fe)) (q (w 0x7fe097866283f3 0x1fca269c2cf0689 0x19322fac007020a 0x45c4034603934a) (w 0x18460fd84f48c0b 0x26aa246c48d0b7d 0xaac272461385de 0xbc11442ab89be))) (q (q (w 0x324216402f8456 0x10b614b842c89bf 0x210a30bc39b0901 0x84610e821f0422) (w 0xfc00e81db0e7d 0x760a78151060a 0x26c201fc4110a55 0x76e1aa83530396)) (q (w 0xd4231cc31f09e9 0x11f418246619372 0x13a436d864288fb 0x19a627486b88cc7) (w 0x19de32382d50c61 0x245a340c2410431 0x1b8446c468b834e 0xb9c3f3800500ae)))) (q (q (q (w 0x40418946958156 0x207c245885b03de 0x1ddc061817d078a 0x7ba34bc2f70156) (w 0x2434245886d0626 0x1a5c05583c5103e 0x21b440f431385ee 0x119c34a8313045e)) (q (w 0x1a4a189c1930156 0x147a245c0fd0a5a 0x3b4362451f84c6 0x1a5e24586ae8d2b) (w 0x22bc15f81cd0bf1 0x151449484ba8d33 0xafc394827f0d32 0x13940e688c68d33))) (q (q (w 0x154a356c2c3057e 0x19a40a985bf07a2 0x28c03780e50eba 0x17f2334c08f013e) (w 0x17f6272847106e2 0x1ca42a246c1857e 0x19a4360822904a6 0xb0c15f827f0d5a)) (q (w 0x94c2a2466983d2 0xa1c14485388d5b 0xc3e187822e8d83 0x153a361c8610b99) (w 0xf1c343454f882a 0xd447c80e50d86 0xafc36081050512 0x1b1c187801a8d8f))))) (q (q (q (q (w 0x1b0415f88f90586 0x172c1c684a6861f 0x1b61d9806c871b 0x3941d9c433029d) (w 0x24ea219c289125a 0x194271878101f6 0x151418888d10866 0x9fc14484e508de)) (q (w 0xb0c18782bf0e52 0x42414488c480cb 0x7a4117406580ca 0xea434740fb8142) (w 0x19415f87d308d2 0x22d2188c4eb0212 0xc3c334830f03d2 0x1a1a334c01b0867))) (q (q (w 0x19a418880e50d86 0xe9409e46698512 0xe321d2c83b0ec2 0x24435f86c182a6) (w 0x118418780e500de 0x1a6400d82bf09ca 0x10cc33484eb0622 0x1cc42b546c380ca)) (q (w 0x1afc360838d00ea 0x17f40e681d302d6 0x1394230830f01ca 0xc4434c801b057e) (w 0x1b0c032843309d6 0x1941d2810e80cb 0x1416182870d86 0xc441448669061e)))) (q (q (q (w 0xbb423784e480cb 0xb2c4a0851c821f 0xa242a282ed021e 0x2612087c06504fe) (w 0xd5a0b5c2e7099a 0xd9c33841d384b6 0x7842888350850f 0x572144c22b122e)) (q (w 0xc3e05586ef01a6 0x11b43b8852f11b1 0x1a401981af0446 0x24a40d389228623) (w 0x14721c6c2cb0592 0xb242718831096e 0xe9603482eb0596 0xd242df8109116d))) (q (q (w 0x158a1a4c3a501ca 0x1722219c86b034e 0x172a236c15309e2 0x131423684f18cc6) (w 0x1d44382806f09c6 0x139c40184330406 0xd4418b80e50e52 0x1382236c06905d6)) (q (w 0xd4423684e3055a 0x11b603482eb02fe 0x138c27084d10621 0x1a41758729035e) (w 0x138417988c889c3 0x2442270c06905d6 0x22a42718223099a 0x95412784e109b2)))))) (q (q (q (q (q (w 0x135c1d2834908da 0x95603482eb0e52 0xd261b083630791 0x12ea1d2c1650bc5) (w 0x19ec3d4425584aa 0x22b4435446d836e 0x1386175806889b3 0x138438682ad0f69)) (q (w 0x1c3447a84d900d2 0x234226cc25d09c2 0x6340d3843309ce 0x1c3447a84d9031e) (w 0x12ec12e84e109b3 0xc44343425584aa 0xcb4472899309a2 0x69c27181ad124e))) (q (q (w 0x24a41c6810f058e 0x1a417587290976 0x194165431184aa 0xe3617588a900cb) (w 0x239438689d70161 0x24d44a18927065a 0x1ca41c68919021e 0x1a4188825505d6)) (q (w 0x19603282c68163 0x18a087c1a905da 0x6a423640638886 0x95600382e48353) (w 0x1662160c1290581 0x4bc3cb42e583c6 0x1f24174838e825f 0xe3e05588da8623)))) (q (q (q (w 0x213201dc4d70075 0x97400d44d181aa 0x15161d883a689c3 0x15ae127875106a9) (w 0xa6106820f0051 0xb1a107c19b00c9 0x135c42283f9016e 0x1d12163c06905d6)) (q (w 0xfe6260845f0912 0x229c3f7832d058d 0xd41fc432d80d2 0xe3438f882b11f2) (w 0xbac0d7893f1062 0xbcc488438d80d2 0x12ec26b88451142 0x1a417588f90596))) (q (q (w 0x22a416580d5070a 0xbce03482eb0162 0xb240ab83cd09e1 0xd5c156877b096e) (w 0x2c403782230fde 0xe3417582f309c6 0x1fba0abc0690976 0x264c163824f0ea2)) (q (w 0x12ec17981a700d2 0xedc2b0415782ae 0xab41a8825b0447 0x138c05881570ef6) (w 0xbcc034838d05d6 0x88c05841578976 0x88e1e686428163 0x12ec0d3825b0659))))) (q (q (q (q (w 0x2c403482eb00ca 0x69c15682bc849f 0x23c26b884509c6 0xbac12d87ef02ae) (w 0xce20d3c0b100d2 0x69c304822703c6 0x23c3f7835702ce 0x55c03482eb04b6)) (q (w 0x2c625d824f0162 0x211412e868b0e19 0xbac03280b109ae 0x13620abc4bb00d2) (w 0x55c028801b04ba 0x14603480b105d6 0x1a62df81230c6d 0x4e2058c1c30f3d))) (q (q (w 0x34057404f809e 0xfb41af4139800e 0x69e33b861882af 0x18ac32c82d50d75) (w 0x93e0d182b4844f 0x1b6a163c2d50ff9 0x19342ae863100ee 0x92e125834285d7)) (q (w 0x1672175c2eb0b75 0x1d12179c31f0656 0x13c0a541b18362 0x96435640498092) (w 0x52e0b08280809f 0x203c140c2df0689 0xda4293852b030a 0xf0c1bb8450830b)))) (q (q (q (w 0x1b4c0d1806f094a 0x144038432b84de 0xf34326432d875e 0x96446e43518cb2) (w 0xf34308824c86d3 0xdf40298768849b 0x9e013844c80a7 0xb8c2cd80510b3d)) (q (w 0x9ba16cc57105b2 0x25a203fc1dd00fe 0x31c1ba40f781ee 0x19743a38340818f) (w 0xe1601b83c686fb 0xe36055822f0f4a 0x12e21d7c1df0da5 0x75c18243f980ae))) (q (q (w 0x14432d44898606 0x44c13a8306894b 0x12de08284cf059a 0x12e62dd814b0b3d) (w 0xe9c25dc4e70949 0x1442ef879506e6 0x26b445584b88983 0xe8432b87450036)) (q (w 0xd416684c106ea 0xf1c1cb837f006e 0x129427486310f2a 0x177c04b864b0ca6) (w 0x55400d43a180a2 0x130607281528973 0xbec1838321023d 0x130411a82cd04ea)))))))))) (q (q (q (q (w 0x16ec03a86dd0476 0x17743248651096e 0x14432b86310032 0x8d40d981a8846b) (w 0x12e4028855d0426 0x133a0d9c0510bbe 0x12ec0d94235820a 0x6ce02883a10e3a)) (q (w 0x15b411dc0750085 0x3d21d0c6730b9a 0x8fc11d40f580f6 0x1ad420085ac8477) (w 0xe1e27483868803 0x11c41b7837f0cd5 0x12de27583a688e3 0x141b7837f0782))) (q (q (w 0xdfe118834486df 0x1e54257849b074d 0x241bf849b800a 0x11cc17384eb06ff) (w 0x1400381b306de 0xe1c0e882cf0882 0xdbc275847086df 0xe121b7c38703a2)) (q (w 0xdbc36f806511f2 0x14435f834486df 0xb3c00280070366 0x8b40f080de870b) (w 0x6c05481ad0ea6 0xf1a06fc051070a 0x37e06f80a909b6 0x8d409685c50b59)))) (q (q (w 0x6c35c85f70742 0x1400381b30676 0x37e27480df0d46 0x1e5425583b1096d) (w 0x37e06f836f000a 0x126a096c33b0689 0x9fc28e84eb121e 0x1fac0328799126a)) (w 0x78636f810f01be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,810742502202146832),(13,1425454),(14,145657469730896578290034604044681771958290),(19,257522661701004388670296932428),(20,8892181920626211291281),(23,8486322025807343861928),(29,126456119214201),(31,1837523629387644994),(33,247607957531392624566368198670),(36,4462595634479019286605821352468619),(37,66497856824778177679360139),(39,8892357563211104788655),(40,1581239),(41,118211393167499),(43,13892804747),(45,136355549470854),(46,136905372795049),(48,8633859946850014077069),(49,130304208887976),(50,1121499123901980838),(52,927843788423544859),(53,111611974123661),(54,111611974221965),(56,14362787926),(63,3800385095994014294027),(67,133605495595214),(69,1085468127255666827),(70,1117019163707261062),(82,136353804664890),(88,100617193595030),(91,1026919682631073959),(93,16241524849),(97,1049465169229701254),(99,75264524628591471094153392),(102,19949416080169151672434694),(104,102264245985338),(108,16242032784),(109,74959267587867864047075448),(110,1053955573105803290),(111,7896138811487173083271),(112,6936804533555989553178),(113,544757697290793402271590924428),(119,117659958468639),(121,117570471175457090184601610),(122,8295720949409379030285999608553478),(123,391845606865551379),(125,7637794315864481456267),(129,532372856547274895651708911754),(133,118211393020039),(134,58829174169629),(135,1121499123834757255),(141,117570471193471488694116358),(143,16616688732437931716369072554770653190),(150,1080959577744744504),(151,1035946125889749192),(152,1121529914053157045),(154,6751801097942783483930),(155,1040445325725589639),(156,927828394523099279),(158,16242262243),(159,247607957346965717325430628378),(160,131953878761530),(162,968361891486417043),(164,56826155070416369027793036),(165,824246153520488583),(170,70729798237272470224715911),(171,450407247307702290),(180,14428659738),(181,9187573055923462529205),(184,80273610948643),(188,29922832695026112912244742),(189,873790146729820294),(190,873792345753075846),(191,1040432681274704047),(192,124804368777350),(194,163354313495944835841295119923712524386338),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(200,7932924198398517723281),(204,107214464712872),(211,9150449853955188408377),(212,8486434619646251688071),(213,1040455771018895529),(216,70730683680983608022089863),(217,932345737978658880),(218,8523413684433464967302),(219,1035923583082487942),(220,1035927981128999046),(222,136905372786861),(226,1053944579802652841),(228,70730757467960454830981289),(231,13356179593),(233,869295894897623185),(235,247607957310063223079140941863),(237,8412584595705812050080),(240,4665518774182967474616696067965063),(242,6862977020473640075402),(243,1121528811319795872),(245,1053944579064430763),(246,8855473083357954695207),(247,1053944578930204810),(248,1053944579064422538),(250,59927343505434),(252,136352328237113),(255,1597526),(260,118207566798877),(261,133054464573518),(263,1121499123901980711),(264,72544183090852945235066894),(266,35738087710751),(267,3288653839),(273,131953878229050),(275,9150666030035837517881),(282,932345738851205255),(285,30225580753343275612758033),(290,3689736170494923210775),(293,62126769537041),(294,91881277146518382151270416),(295,463901551636135983),(298,8486470650642897944723),(307,1121502421430042769),(308,8120705084),(309,8892168412026620747834),(311,463901001343385614),(312,127008023109782),(317,1378131176279400466),(318,7637740263871517638790),(320,35737349464089),(323,136904701403248),(324,616563055457122893113695993998),(326,837769598330101906),(327,1089971177462849682),(328,1089973376486105234),(332,73147133358658815983354001),(333,16644489270),(334,532533),(335,540491335623868482),(337,1116972981198831641),(341,1121523863450468520),(343,14428889119),(350,68915892971990466314748043),(352,824246153520504977),(354,828762947891413043),(355,66524816039991),(363,544992183451983894),(364,85770027606044),(366,8120705077),(368,8966135550450710536373),(370,1085463729074856075),(372,1695939),(373,7600923351761976164416),(377,102265050898493),(378,9150454358654328406176),(379,13892935819),(381,481918149437308975),(382,1089977225380847784),(384,247606143921342809983699730472),(387,481917599077490714),(388,1974501),(389,133051510341646),(390,299615645609528771174356844578),(391,932341340871843987),(392,1035945575932559499),(393,75264524651106718908276895),(396,16710598713),(405,62569364158626224882966570),(406,14362820694),(407,72844901894741361357668368),(410,129206509101195),(415,35738087784496),(419,968361891486376071),(420,13893132430),(423,1022435325195247754),(424,131955221332032),(428,30226318708691662163992582),(431,3689736170494923210770),(435,136905372786883),(436,136905372328105),(437,105562780868672),(445,132502963724459),(446,1116998268757704759),(447,4888640139334847610960620026339384),(448,8929066392227318743174),(451,1040445325926916231),(452,127008022642823),(453,8523413693231168536710),(454,8486434619096563007647),(455,579425459516324614718828396678),(456,132506654875817),(457,136905372786864),(458,74962293200719305290121384),(463,32040223946947669793529866),(466,932351236409311377),(467,128656552321162),(468,7785554027),(469,3911160149773885464603),(470,4280149086539709317186),(471,3948067134974747607087),(473,133051376197654),(474,136902151053472),(493,12885893184),(494,132506856521931),(495,185823237136402),(498,75264118642566722313396326),(499,117661972979858),(500,1085463728873414795),(504,133605092483219),(505,8855301932278463569979),(507,1080992567254745166),(508,113810125013131),(509,7600761162795185561642),(511,869298093987979421),(512,1089999763154018369),(519,1085495066498539680),(527,8486322008206566809616),(531,40683675246611),(533,1040428282691068039),(534,247606446115877198397983440914),(536,23757373539),(537,579424854020289055635369484460),(538,133606837706953),(539,130307833176236),(541,33853944816845430664478764),(542,4427745545031283916852),(543,4464562473085019193362),(546,2040037),(551,74960559017599351705911430),(553,16644292638),(556,9187564043226314096814),(558,1044962121035997319),(561,864776894657323022),(562,8966158076143683952815),(564,16107880560),(565,7121285486748886106257),(566,1035941725427007655),(569,1117020816129196200),(570,9150666051479267508390),(572,9187564043226314367183),(574,58827899101210),(575,62129588420650),(579,130305752514731),(580,247607957346974727824092749850),(581,73148535414770310765076503),(582,131955221053470),(586,1040455772629557383),(587,2028404386284037923462673126735878),(589,8892384599652074627207),(590,136350045757470),(591,131957302050988),(592,107214665932886),(594,16241844288),(602,8523220017002955939900),(606,869290946961080477),(608,10133692430),(611,74960522097089058780217500),(612,1675405039931916340),(615,932332544376094855),(616,14429872275),(617,12415672368),(618,136355885252788),(621,109413756493959),(623,247605539200151558541587791895),(624,132504104607790),(630,62129588101149),(635,14351864145614343323654),(636,113809588076679),(637,14499438098204019736582),(638,8855491103256975245371),(639,14315123789751604543522),(640,47830836396057),(641,122406174417886809864421391),(642,15089733908562725388294),(643,15089887040847405711394),(644,3350797),(645,9187564032778806239405),(647,113808983416863),(648,75264044855604722401665196),(649,14794739135668052885538),(650,13097638680886774136866),(651,3285347),(652,788217906391629963),(655,1090003613928292529),(657,80273610948709),(658,630810),(660,711649014735487006),(661,1837523629186318402),(662,127008023109774),(663,133055337062601),(664,968387731553378443),(666,9187564032778806100141),(667,1035908187906162790),(668,133050705985670),(669,1080944184179867760),(670,614091105900292554434501009580),(671,1053955573106229278),(672,1116972981198831736),(674,130307833028746),(676,1053922586415644778),(677,15705358563),(678,16644571200),(679,9664389136),(682,8597218666330316988586),(683,130306021105862),(688,16107815056),(689,8633913992795529773222),(690,16644522042),(691,1837523628649365529),(693,869290946961080462),(695,32437673631758),(699,80273610948632),(700,7583834171),(705,106115020226720),(706,8892123343039830261826),(707,132506990272657),(710,16644882534),(714,117658348609675),(722,94012271190042),(724,1053955572971954204),(729,7896138818633998917771),(730,252231819058208793),(744,136904768495785),(745,1121523863517569184),(747,819735405792378934),(749,837749804301860922),(751,864771402066083904),(754,927821796849270862),(755,43434669105183),(756,1747451636638908482),(757,35738087718941),(758,9150620994039631102016),(759,35738087784477),(760,1040455772025577647),(762,8929061901822569209991),(764,869297544769200304),(767,5503410205),(769,9150512907648506642489),(770,30238650376217),(771,118211392749703),(772,103916131229862),(773,123615100291544634567647238),(774,117269494144196338226946082),(775,35738087759897),(777,1121529913448865973),(779,59380809195562),(785,7637776301465502171283),(787,106114483200145),(796,7248289851),(798,837768498281513018),(816,72542670466868099532832912),(819,12214681654),(821,128656753656006),(830,1085473624679514269),(831,927840490828922958),(832,508942495175229478),(838,1085496166949920910),(839,15705227370),(840,932333094467510411),(842,32439284260889),(843,73147649678298806694961175),(846,1053941280395296874),(848,1080962878159519856),(856,131956831551590),(866,3959676950),(868,131951999713310),(871,14430101639),(872,68916594069877852527411339),(873,463901001410535466),(874,62126769504303),(877,3959676942),(878,481917598943272974),(879,2031830),(880,968374535870169230),(881,544971292731129894),(882,15089887047995372142626),(883,136355885252793),(884,30238650343438),(886,1121528814205984944),(887,932341340871843994),(888,58830449401898),(889,10402127894),(893,932304503674585103),(894,1040432131183337622),(895,16242311247),(896,14362820666),(899,788217356300238987),(901,932341340804694166),(902,1085473625686343855),(903,932341339932188702),(904,1044962120432017583),(905,9596821526),(906,579425459516324627911827079302),(907,1040432130981970062),(908,30226355597675107625025542),(909,869293696008462448),(912,544997684231585830),(917,932341341543014539),(919,481918149437284378),(921,136351858475181),(922,35737886384145),(923,132503567728809),(924,851282596570955932),(925,130307833036972),(928,6862832853051513225232),(929,481917598876090382),(930,8633913992245169733770),(932,87421711687819),(934,8892199940523017183388),(935,1040449725315408011),(936,103915594293390),(939,7248240669),(940,8633940975902601445424),(941,7584178236),(942,136905372786872),(943,8486326530506415587462),(944,1040449725315760270),(945,113812742332561),(946,864776894657568827),(947,113813010899103),(949,1085463728873414798),(950,131957100494954),(951,136352328261805),(953,14429773959),(955,113812541137055),(958,1058457524674879630),(959,9187564032778806075537),(961,4362534941),(962,4966539295),(963,102265051635847),(970,13893189767),(972,8486331036855090659496),(974,47832447049754),(979,136905574195431),(982,391843957598208031),(983,127008023134415),(984,136905372827879),(985,35737819283481),(988,1094475876803010707),(990,1121528813869080635),(992,106115489857593),(993,16174678125),(994,16174678076),(1001,16711614581),(1002,7181320271),(1004,1085473625686147217),(1006,932332544577454225),(1008,113813211955339),(1010,1089975025887764626),(1012,4362559536),(1014,1085473625417687185),(1017,8929061901822569136274),(1018,136905574121529),(1019,43432789852177),(1022,4362559544),(1024,128100017422374),(1025,136905506611381),(1026,132506990272685),(1028,932333094467485841),(1030,824254950418817166),(1034,133605092679827),(1035,1085463728604979342),(1036,132506923172011),(1037,75264524655621865488351426),(1039,113812742463647),(1041,869295894964723857),(1042,58827831894045),(1044,12684107824),(1045,873796744135131270),(1046,8633913992245169840270),(1048,1040432681274695830),(1049,7158124910807975280774),(1050,1582191371073917348503010435743750),(1051,968376734960574611),(1052,968361341193633816),(1054,69823804979453883109982342),(1056,15905284125),(1061,1040455770549117063),(1063,16242311185),(1065,1049448126799470726),(1067,1121528813870399654),(1068,32439284441130),(1069,1049465171377447046),(1072,43433863667734),(1073,1089968428347293712),(1074,133052987965608),(1077,8412526042313250930856),(1078,128106460790951),(1079,864790096045736000),(1080,7084337941660231131200),(1083,7181295642),(1084,954879132768059538),(1085,1026919682631098536),(1087,16644276252),(1088,69520060742900351029821599),(1089,968361891486474387),(1090,788217355763310608),(1092,7932924197847889428614),(1093,8744810635517526139046),(1096,968383331963191431),(1097,510083890325488161882828259462),(1099,1982585),(1101,752189109372567687),(1104,96768768532615),(1105,6789226075725338370219),(1106,486447590205251631),(1109,4966539293),(1112,2031703),(1121,1982551),(1122,1982678),(1123,96768768655499),(1125,58337459954917691727519774),(1126,8892199937224012447774),(1127,9187347845151808798750),(1130,532372856252041408883350126726),(1134,136905372336297),(1136,131955221250102),(1137,463901001410535438),(1140,4929100957977402469016370397888576),(1141,3837386685927263756335),(1142,96768767614991),(1146,16175112368),(1150,1094475325906346131),(1151,601696894284332867983982583872),(1155,58639691477383589835980938),(1158,113811198763143),(1159,8892357563211104788625),(1160,8412584591307564245134),(1162,7637744776267170939016),(1163,68915893012529460567990440),(1166,102816418201768),(1167,124806650757288),(1173,1012654900665982928595003260938),(1176,869298093987963025),(1183,1040432681274720431),(1186,9187577554575019221164),(1187,1121521114201645228),(1189,824246153117777944),(1194,1035926881885814886),(1195,8633913996085943459883),(1196,2031858),(1198,70729023428980979902242951),(1199,86871888060443),(1200,391843957598109727),(1201,869298093987987513),(1202,869298093987979409),(1203,62126769537071),(1205,136904701386921),(1208,66524816007216),(1209,869298093920878737),(1211,7600923328665922953231),(1212,3689736170494923210779),(1213,127007485730951),(1214,5838954527),(1215,788217906391629969),(1216,932341891634380939),(1218,1121530463808970936),(1219,1837534626517254196),(1221,66524816048183),(1222,9150404802557900193822),(1223,792729753094307879),(1224,102265185853575),(1225,136905506693301),(1226,837769589873172507),(1227,1121502422235340957),(1229,1085473625216540847),(1231,62126769528879),(1236,83016886444070),(1241,9150639005135377129515),(1242,9150639005137793646639),(1243,8855491099955487432747),(1244,1080963428250927248),(1248,16644685968),(1249,869298093786652817),(1250,1121502421430018193),(1254,16644964431),(1256,1080992567254433852),(1261,16241877098),(1272,136905372475561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a13fc6d50d71 0x99613284af0932 0x2413284e904fd 0x6cc0f082cf05ce) (w 0x6c0878005000e 0x7861c380df0dbe 0x7840cb81951239 0x134a087c6df021e)) (q (w 0x6b411680650462 0x37c04b86df021e 0x25e00280070366 0x25c0f284450011) (w 0x2605481ad000a 0x153c179824b08d1 0x1ac1e140df865a 0xcdc4c880df0292))) (q (q (w 0x203448384db02da 0x14400481cb04b2 0x79400381b30016 0x6b41168005012e) (w 0x243416540098152 0x2600481ad05ce 0x18cc2ec823b0ab5 0x243c3f4863b0b72)) (q (w 0x1402035c4af0462 0x52c30685cb0236 0x17cc32183f30c1e 0x9042c8866f0d3e) (w 0x1440968341068a 0x1c0206fc01b0032 0xc7c181410f812e 0x8d4164811304ea)))) (q (q (q (w 0x1400381b3020a 0x53c07a80428237 0x15d42c085730a56 0x11a420a83d30b12) (w 0x182c01f40f58822 0x16242ba85810ae6 0x11a420a80f507a6 0x1c0d98019067a)) (q (w 0x6c04b832d000a 0x140207ac11b0012 0x8e4119860f023e 0x19bc34f85f30b96) (w 0x3d44b383430b22 0x6408780df0236 0xcb400280070366 0x6604b80090036))) (q (q (w 0x6cc00c82cf01bd 0x241968005000e 0x119c22e4019812e 0x141a7838881bf) (w 0xb3c36a40f5892a 0x1400381b3026e 0x43e07a80090036 0xcb408784150b21)) (q (w 0x37e06f80f5012e 0xdfa07ac02d09f1 0xb3c17382ed09ce 0xf1c01b84db0bea) (w 0x1c0d98309014e 0x1aa087c097000a 0x1fcc16684e70a8a 0x37c17382ed08da))))) (q (q (q (q (w 0x1400381b30612 0x43c004801b012e 0xb2a035c0f50f2a 0x37c07a806b0352) (w 0x62004c10b0012 0x552004c0090216 0x74423a4019800a 0x187400e406b88b6)) (q (w 0x5d406482b30c4a 0xc0c0a78247052a 0xc7c3f48341060a 0x4ac0948540803b) (w 0x2dc48f8856812f 0x176237805c81bf 0x3d61b883e1025d 0x5843a488d502b9))) (q (q (w 0xd2c48b410f8132 0x57c0b187868237 0x220a08fc10702ba 0xc5c3e2412b82c6) (w 0xdec2aa412d8e1a 0x23d4288805108ce 0x124431c412d825a 0x4de32386b7025f)) (q (w 0x5740ad81070701 0x1d24441853882ab 0xf542c2416d868e 0x19cc0b2856d112e) (w 0x4cc0ac851f0d46 0x656028828f01aa 0xa8444b84e30d79 0xd4a0cac195054a)))) (q (q (q (w 0xa3c150866102ca 0x65e0ca80510fca 0x2ec099816502b1 0x65435c819701aa) (w 0x54c47186968177 0x90c03a80510c5a 0x2184076859281ab 0x4ce34380510c5a)) (q (w 0x15b42e6861501aa 0x2ec003800d015a 0x4ce09985cc81ab 0xa1428f82cf0bf1) (w 0x122c12786ae832b 0x1ae40998195056e 0x9d4028862d01aa 0x1734003800d015a))) (q (q (w 0xa62056c6150176 0x16d42c940d588d6 0x354028862d059e 0x18b4302859281ab) (w 0x3540b385ad00a2 0x173413a8285015a 0x18142d640ad8176 0x54c03a856d02ce)) (q (w 0x2ec2e6835301da 0xa843f2862d0c2a 0x164c02880ad051e 0x144374862c815b) (w 0x20dc0aa40bb8b26 0x15b4349809b02ca 0xf341eb88c30d0e 0x1ae405d85cd01ab)))))) (q (q (q (q (q (w 0x35606a86b88177 0xd4c03082a9028d 0x44c18a84eb03b6 0x18142d68331029e) (w 0x18b407680ad0d4a 0x173403a856d00a2 0x164c30a80bb01aa 0x1840b383b280c3)) (q (w 0x173403a80ed0ada 0x18b430a80bb01aa 0x24c2030c59300a2 0x18b430285ad0662) (w 0x73c060407580a2 0x1d8c0b2809b1046 0x2b403a85cc815b 0x9a03ac59304da))) (q (q (w 0x8c4230821908f6 0x123c0d184af0956 0x1ad423c829f0d5e 0x106c2758693027a) (w 0x225c35e83d51186 0x14431686a30ce6 0x1d42b683b70b26 0x2182013c0610c2a)) (q (w 0xbc44ac407581da 0x9b44b2882305fa 0x1a1c03a85cd01b2 0x1443168615004e) (w 0x1f02013c0610b26 0x75c24482b7062e 0xae2030c21b043a 0xd5c18b82cf0912)))) (q (q (q (w 0x186030823106aa 0x14431686950b25 0x2b601386450b9a 0x220c08082090b59) (w 0x1a4c19a86cf0a72 0xd7c000839e8177 0x22ac2ff83d507da 0x58c0b285ad0ada)) (q (w 0x1a1c35186b50176 0x2ee13c835e8003 0x17fc1ea830707da 0x5942d6856d0232) (w 0x14431686a302c6 0x149405d830681ab 0x2ee35181190bfe 0x15b4432867d109d))) (q (q (w 0x2ec2d6816d132e 0x107420d86bd076a 0x164c34980510c5a 0x47a000c00101aa) (w 0x230c00040bb814e 0x9c3228615015a 0x1a8c0ab85fe8003 0x5b406c40ad8796)) (q (w 0x18206ac3b702c6 0xeec06c80cb02ca 0x46445585ff015a 0x1a8c33980d50b5a) (w 0x1a4c1db80510c5a 0x9c2f38644815b 0x2b2065c6150002 0x406585cd1186))))) (q (q (q (q (w 0x601386450c2a 0x261a013c6fb02a5 0x123c37284ef064e 0x106c1188239095e) (w 0x17dc44b87b30682 0xb4c36a86b90d46 0x164c000865b0c2a 0x19141078680815b)) (q (w 0xf4c0c2831b03e6 0x1b544b382cf05b6 0x185435186730bee 0x1af420d80010cb6) (w 0x19414840cb883a 0x138c0db84d1054a 0x622032c75d0f32 0x19c12a80bd0122))) (q (q (w 0x1e0c11886450b5a 0x196c33a83450ffa 0xb9c43281bd0002 0x17401c8065059e) (w 0x14bc08580cb0d72 0x230c20e86930d7a 0xe6056862d0b26 0xd0411c86e50acd)) (q (w 0x19cc2fb82cf068a 0x432d86150d46 0x1914107821880cb 0x196c30a831b03e6) (w 0xf2c2b340678002 0x8cc03383428123 0x19e000865b0c2a 0x141c16d86e50681)))) (q (q (q (w 0x19cc35180910bee 0x1af41e5806500ce 0x18b401c8687112e 0x432d8593015a) (w 0x19611c82808073 0x196c2c986150072 0xf542b340398002 0x18b435e80670a0e)) (q (w 0x1ecc16782e305b6 0x1a8c33985f70e6a 0x432d856d047e 0x19e01c85930c2a) (w 0x19c16f87350ad9 0x196c30a85930072 0x109c0a740018002 0x41c4624039823a))) (q (q (w 0x14e408088c480cf 0x115c239406780ce 0x1a341ee88650626 0x1d9c40f809f05ca) (w 0x1d2420040ad8002 0x1ae41eb856d10c6 0x3ec39584eb015a 0x19c00081e91302)) (q (w 0x2b437f8686815b 0x2f41f480d8817b 0x2b4000806703d2 0x4298811080cf) (w 0x2b60338005001a 0xb0c32d88290629 0x8c411780ad00a2 0x40f489810146))))))) (q (q (q (q (q (q (w 0x39403385cd0de6 0x1bc3b586fe815b 0x1a1c3fb81530ada 0x19c2e680e5015a) (w 0x196a056c00103d2 0xc5c17e80bd8686 0x70c019882b062a 0x1bc115822f0462)) (q (w 0x19d40a781530226 0xd7a019c0e50002 0x124c21083ed1186 0x1a8c1e28027072e) (w 0x9e0a9806f0d6a 0xf2c3ea871902ad 0x17dc01386870106 0x54c01e86b50d46))) (q (q (w 0x31401981d5029e 0x173407280ad0a72 0x97c35c402780ce 0x243434380d9079a) (w 0x401388a10002 0x1fa4431402789d6 0x12040ea822b0462 0x15b404e83c5072e)) (q (w 0x2ac18540338002 0x8aa033c00100de 0x45419280010b4a 0x2b632285ad0b9a) (w 0x24441a6834b01c1 0x435287e90cb6 0x173405681150462 0x15ba056c6450b5a)))) (q (q (q (w 0x2b42d685cd00de 0x188c42940ad8c8a 0xc1429c84b30226 0x75417b8487006e) (w 0xf1c322822b045a 0x32e00080ab078a 0x32c118825d0179 0x16b419280010d72)) (q (w 0x218a05ec0ad0c8a 0x8c400087e907ae 0x75408c83048197 0x2ac05e80cb0456) (w 0x19142d683250002 0x123c2c340bd815a 0x1d6c35c84f501b2 0x10f2065c0010d6a))) (q (q (w 0xfbc20e843b0306 0x19cc27984f50796 0xc941e685930d0e 0x32c23b86870b5a) (w 0x19142d68325017a 0x32e0c681c8817b 0x196c431825d109d 0x19c34340d58002)) (q (w 0xea070c3790806 0x103441882cb006e 0x18b43d9859281f7 0x219427182a50592) (w 0xb3c000825304b2 0x1fa43228027068a 0xa7c24889da822b 0x1a8c33986b907a6))))) (q (q (q (q (w 0x13ba08fc7e90c8a 0x138c25784c5091e 0x47c1a282cf022a 0x3ec316411589ae) (w 0x1af420989710d26 0xd141678001022a 0x9e3f48645004e 0xe5c1bb83b90415)) (q (w 0x15b41ea829e81f7 0x19cc0cd822d013a 0x12bc24784d70d46 0x45601382310002) (w 0xfac1ea80e106b1 0x27406380250ada 0xf041e383b100ce 0xedc08a845106ee))) (q (q (w 0x12bc33a86a50d46 0x12c423083930d5e 0x9601382310002 0x17340a980e50819) (w 0x1ad2033c0010132 0x8ac0ea88190902 0xde41de869300ce 0xe4c357837701f6)) (q (w 0x8c400084af091e 0x9406c8687004e 0x7dc28d824c80cf 0x114011817909ee) (w 0x1734062815102a6 0x25404c82930a72 0x231c11683bf00c6 0x66c0dd82170452)))) (q (q (q (w 0xf3c0338451089a 0x1184012868701b2 0xe4c25784b10d5e 0x84c33985f706d2) (w 0x256400080270462 0x13ac31c86448047 0xe5c0ea84810d6a 0x15b404e83c50456)) (q (w 0xf341eb84a30d0e 0x9c11880230d72 0x46c05640238002 0x160c38687ed1046) (w 0x155410280630a22 0x12c41b48393095e 0x9602880010d4a 0x71c4e2806d1229))) (q (q (w 0x12440194027831a 0xa24322877d0d6a 0x2741e2822d004e 0x9435c83cd0d0e) (w 0x35400086a50ada 0x2f2012c0230cb6 0x160c386811b0666 0x155410280630a22)) (q (w 0x12c41b48393095e 0x1a9401283d70d72 0x196c02880d50002 0xf1a000c9590046) (w 0x8e258822d10da 0x23a2012c4e70001 0x5fc114884b03a2 0x7ba013c1af00a2)))))) (q (q (q (q (q (w 0x1bf2019c0510ede 0x28c2ef828b0982 0x2ac2dd84a50152 0x118a022c0510c02) (w 0x1262ca80870092 0x13a400786090552 0x4e405788c704a6 0x14401686530b76)) (q (w 0x1b602888fe80cf 0xa8402784bf004d 0x194c0e880670dfa 0x6bc252806d008a) (w 0x1bf2013c0510c02 0xa0c30482a90092 0x231c12984e9001e 0x1c4401880af0116))) (q (q (w 0x4e42dd8653004e 0x18040d784a500da 0x13a013c051008a 0xc649f817f0506) (w 0x12943008653004e 0xf4432c402780a2 0x1574022864d004e 0x72c232402780a2)) (q (w 0x129413980458356 0x9c11687170402 0x1260288601035e 0x1d84027c4170c9d) (w 0x1932033c0590afe 0x1574033806d879e 0x964437816b0cba 0x8b438b82010092)))) (q (q (q (w 0x180425281af004e 0x13a43a2404980a2 0x18040d780270092 0x9e02884a5004a) (w 0x15fa024c0770c99 0x21e028864f082e 0x144437816b04e5 0x21c32e8045012b)) (q (w 0x8b438b8201094a 0x18040d7802700de 0xe0c024404580a2 0x73408487110b76) (w 0x1bc11680510162 0x1dc2dd4049835e 0x40c03381090c9a 0x254141865d0dfa))) (q (q (w 0x804022804910de 0x9c0378717045a 0x18040d7864b0aba 0x1932013c4a500a2) (w 0x75402c87610de2 0x195c1a7808f0e2e 0x1ac21786fd004a 0xa0c49f82e7035e)) (q (w 0x94412b886f094a 0x9c028860104be 0xb9c2bf865d009e 0x95c4378283127e) (w 0x1294028860104a2 0x13a40194045804e 0x1bb423f86588067 0x195c01982e700c6))))) (q (q (q (q (w 0x10bc01281d502fe 0x177c14581030716 0x192c11488c7094a 0x10ac0d7822d013a) (w 0x1443008027008a 0x9c27481c4804f 0x94252804502fe 0x167a013c0510c02)) (q (w 0x13a400040338232 0x12612e84b0808b 0x1ff2027c3f10001 0x2033c31f0632) (w 0x220c2bb406b87c2 0xe9a03bc749068e 0xbd2043c3c9004a 0x23e02883551372))) (q (q (w 0x119c22c86130279 0x184c000409580a2 0x2a626680008147 0x2056c95f01b9) (w 0x264c00040af8996 0x6f409880de8163 0x31603786da817b 0x2063c80109c9)) (q (w 0x130c00040d58506 0x3861f1800081b3 0x207dc28b0001 0x205400041038f72) (w 0x46e4018000822b 0x208fc4350001 0x3d4000413185c2 0x4ce47e800081eb)))) (q (q (q (w 0x2018c0310001 0x2ac2964001817a 0x4e61698340817b 0x13f209ec8890bad) (w 0x18c43258273021e 0x64c0c78005008a 0x464192847c828f 0xf3c298864c82ab)) (q (w 0x51c12f81578aba 0x95c128800e828f 0x194c0a3815702d7 0x55e2488616828f) (w 0xae40fc83930cb2 0x1640cd87610c9a 0x51c115822d03aa 0x27e04f865701ca))) (q (q (w 0x1d3c08988770c99 0x27e32b809f0e0e 0x51e2ef88710361 0x43c0b6c3cf0ab9) (w 0x18c432581550b3e 0x19340a38007008a 0x11432b809f017a 0x154025409f804a)) (q (w 0x231c06184b08097 0x2f6002805104ba 0x43e42b82210725 0x18820a3c6170c6d) (w 0x51c320417f8c2e 0x1934086859e8307 0xbcc1a0410d8cae 0xaa40258183021a)))))))) (q (q (q (q (q (q (q (w 0x71403182a7086e 0x11410281ef03d6 0x61624781d5090a 0x63e2ff85a90841) (w 0x231c22a80d907b2 0x61405e825d0092 0x127c0ea848f0306 0xa8439d83730dce)) (q (w 0x7bc21b82a90096 0x7ac0e28063054e 0x12e0228485040a 0x18c1ca80d51145) (w 0x7bc221808b0062 0x121424f804503d6 0x8c429e40d5840a 0x5fe0bf8628830b))) (q (q (w 0x9d4072887901b1 0x13140bf82b50572 0x21b422a800d09ba 0x118425488c70336) (w 0x127c0f581d5091e 0x1cec1b9804503de 0x12c06a8485040a 0x185c19f864c8097)) (q (w 0x9740c1c1830eb2 0x123c02584b10462 0x127c02281eb03aa 0x60a025c205090a) (w 0x123c02580bd030a 0x127c0f581ef03aa 0x12e0228205090a 0x61630186170cad)))) (q (q (q (w 0x51e0a3861707f5 0xf640a3818f0c81 0x266c156833301b2 0x32c061806308aa) (w 0x75424788c70962 0x7bc002849f03d6 0x11418b8205090a 0xb540c2870d04ba)) (q (w 0x7ac0ea848f02fe 0x1142428205093e 0x12e02582cf01aa 0x12c34486170d6d) (w 0x12e24281d5091e 0x251411882cf0305 0x43c2338393130a 0x7ac1b480630152))) (q (q (w 0x114102849f0096 0x32e24781d5090a 0x8c425487f50305 0x32c05e81b91116) (w 0x7bc00281d5091e 0xda4031811b0152 0x127c025804503d6 0x7ba025c485040a)) (q (w 0x81424282f7008a 0x17fc2d7404b8096 0x2f610383368153 0x1c3a065c1e31301) (w 0x35603785db0db6 0x220c3a483470bbd 0x51e1798764821f 0x162a0bfc0190075))))) (q (q (q (q (w 0x60e22286a9083a 0x165429480090939 0x1ac0c2c5c101ae 0x14c36883c0831f) (w 0x14a40c780538306 0x61420380d70216 0x394389418586ca 0x10820c2c3c9030a)) (q (w 0x6140c7c39707b2 0x39438983c6830b 0x65e022832c832b 0x65c1ec83770809) (w 0x6160c2840701ca 0x51e0a382f30c61 0xb401a8005010d 0xf9c1b981850222))) (q (q (w 0x1b3c294402d81ae 0x35c1b2806b00a6 0x65201ac02d080e 0xb60168035080e) (w 0xd60168109032d 0x20cc1f383710b65 0x41406b83650156 0x15fa029c02d0212)) (q (w 0x11a420a8701133e 0x11400d803500a2 0x14e029802d0212 0xd401684151295) (w 0xc443d388b0810f 0x35c1f3837107ea 0x21c02980350212 0x1054038402d805a)))) (q (q (q (w 0x14e0548646806b 0xddc1ec80e50809 0xf04016840700e2 0x942a4402d831e) (w 0x942a580d880e3 0x2a60c18374810f 0x3a009c1830025 0x60c40d400f8306)) (q (w 0x4460c1886a81af 0xaf20c2c18310f5 0x60c219418f8306 0x2de0c180b6832b) (w 0xc206fc18301bd 0x60c00040318306 0x5ae0c1816a8003 0x60e18b81130e5d))) (q (q (w 0x160c1ab81c50221 0x23741c981b8832f 0x15ac0f741a980a2 0x1cdc1ca41ab8456) (w 0x65e25e8196835b 0x6c63d7802d04e1 0x6de257804b005d 0x6ee1ae835b0841)) (q (w 0x1f603e812102a1 0x70e0dd80e71255 0x71e1cd87850b75 0x177a0e4c161021d) (w 0x1d0a0e5c14b0e92 0x7364bb83bf0896 0x7340e5c2c10395 0x11dc1db810d0906)))))) (q (q (q (q (q (w 0x71c1cd81df0caa 0x3dc0e08178839b 0x21640e4864f11d6 0x1fc0e38477021a) (w 0xedc4bb839b0906 0x185c0fd826f010a 0x186c0ef81a30432 0x57a03fc655039a)) (q (w 0xd1c06d40858126 0x642049c12b02c6 0x61206dc1611106 0xf5c2a740f78406) (w 0xb04449410d88d2 0x3fc094800d000e 0x8cc14b85068253 0x24415b834100ca))) (q (q (w 0x1960dd82d30f66 0xc02095c2530a69 0x57e1a18341037e 0x16aa0bcc16112fd) (w 0x6ec00141859156 0x6460dd85048007 0x14aa0dfc1bb0bd1 0x6ec27d41c18376)) (q (w 0x7260dd829e838f 0x140a0e6c1bb0879 0x6ec07941cf8376 0x7460dd849681e7) (w 0x3320ebc1bb0759 0x6ec02140cd8376 0xfe0dd803e8087 0x4fa0edc1bb1069)))) (q (q (q (w 0x6ec11d413f8376 0x2460dd809083c3 0x72a030c1bb00c1 0x14419741bb80a2) (w 0x78e4ae85628397 0x27a0f2c051089d 0x144263409f8562 0x6360c681b883d3)) (q (w 0x7ae463886d0961 0x195c32082c70d6d 0x1cdc3a641f38c52 0x1864192830483ef) (w 0x6a100c9570b36 0x112425342038e8a 0xb3c16242058432 0x9f2103c3410606))) (q (q (w 0x55c14342099136 0xa342f280d909aa 0x152411281930692 0x940da845f03de) (w 0xd841b2818103aa 0x7c206cc17d06da 0x60406c85f1004a 0x366022817d06c2)) (q (w 0x55e012804503e1 0x1ddc29486db0bb5 0x55c0be834900de 0x64e0be865f008a) (w 0x6360f7818d0e89 0x3640ab82b1004a 0x18e40fd815e83e3 0x1442ef831f0fd2))))) (q (q (q (q (w 0x148c0ea81f10c3e 0x114037817d0bb6 0x7c61bc83be83ab 0x7c41cd80250cd9) (w 0x75436d85bd0942 0x64c0be80450bb6 0x16f20eac0d90a6e 0xe6c3c283cf110a)) (q (w 0x7540128549031a 0x5f40ab80450bb6 0x24206cc0d90326 0x39c2ea86250322) (w 0x1f4430807501d6 0x20c08e819080eb 0x2440e18153029e 0x39e03e85d50c4a))) (q (q (w 0x6fa075c1230c61 0x55e03e80f30832 0x24a0bec26d03d1 0x74c00d4093883a) (w 0x64e4e288ca831b 0x124429b820508fd 0x3c34e883d03be 0x8c4028891f0e36)) (q (w 0x2c412d801b04c2 0x50c39c41bf804a 0x208c4b280bf041a 0x56c0808267037e) (w 0xbe404d8347074a 0xffc05c8148817f 0x265c1e6871a8173 0x6740fd81d08203)))) (q (q (q (w 0x13d415c821b0342 0xadc030812705fe 0xc5c0808823059e 0x394037801b0172) (w 0x265c0ac815b02f2 0xd1c44187490a46 0x1c643b80708173 0x40633e81e7002d)) (q (w 0x49e31388cf0325 0x50e01281df0a91 0x1ac0a4c0af010d 0x64e04e801a82f3) (w 0xa8a0d0c25f0035 0x175c3ee85e50172 0xd1c44185db01b6 0x2e63a4883902c2))) (q (q (w 0x1d24441811300e1 0x24a038c161068e 0x176c03885e5017e 0x20e40b083471106) (w 0x17a038c0b90e92 0xe74023830503fa 0x3a4284819103ba 0x1dc1e5809101e2)) (q (w 0x175c059813b00c2 0x1d240b8852301b6 0x6c0b083471106 0x44c03780990bca) (w 0x1c40ac815d074a 0xd1c44187490bb6 0xb4c15c404782c2 0x14dc07288390346))))))) (q (q (q (q (q (q (w 0x26c41e801b02ba 0xd1c0c085d704fa 0x394032883880bf 0x220c0b8852302ba) (w 0x14dc0a1826e80c3 0x194037806080cb 0x18644185e50bb6 0x62406f82c70a81)) (q (w 0x6d41b0818b030e 0x6c03083cd0a76 0x17940c085db0bae 0x1d24023810f00be) (w 0x36c0b083471106 0xae4118898e80bf 0x57416987b301ca 0x43c02f809900ee))) (q (q (w 0x1d242eb80d9008e 0x36c0b083471106 0xfbc0e6405f808a 0xc7c2798269053a) (w 0x64401f40618a4a 0x2ac37485c880cb 0x163c028862900de 0x12b4031802e80e3)) (q (w 0x237409683930162 0x18e35b805104ba 0x1de2c7841d0eda 0x1dcc06185d10371) (w 0xf5c2b4409180a2 0x1c4048822d04b6 0x18c35980770362 0x163c347841d0d6e)))) (q (q (q (w 0xb3c1bb80c680c7 0x39401682b90812 0x108c1d5842080e3 0x106c038840b07b2) (w 0x68c1db858f0d36 0x18c00d81b10d56 0x1de34780510c52 0x1a0c1e689f10d65)) (q (w 0x1f4c0eb409180ee 0x1a6c17783cd0836 0x24e03b86830b1e 0x98c0b280291385) (w 0xf3c359869d0ad2 0x1d42e483cd0122 0x1dc341858f00a2 0xa604980630036))) (q (q (w 0x163c014841d0d6d 0x18e08e814e8053 0x4e203ac2530035 0xda400d4077863e) (w 0x5d40b9821e8123 0x26618f898c8127 0x2e61e684130d11 0x109205fc23302bd)) (q (w 0x51c1a040c38776 0x84c0138031059e 0x191c0ab8618818f 0x54206cc3cb0c76) (w 0x10fc3ea40e98186 0x18ec32386410826 0x3c6091811d0796 0x12d2087c02501d2))))) (q (q (q (q (w 0x4b618f86c501ca 0x6a09cc1b10659 0x1482096c215025a 0x193209dc27b039e) (w 0x180c1a0412d825a 0x193431b831f025a 0x294087c1b1021e 0x50e4be832c825b)) (q (w 0x4e2087c12d021e 0x104c196412d8826 0x104c05c86ba8273 0x55e18b872e8173) (w 0xc320acc0f902a5 0xc7c05f415f8646 0x1a7c4db80bf8fd2 0xb5409b41718c86))) (q (q (w 0x42c01d4137844e 0x3a609180e88217 0x1b8a0b9c17f0035 0x6400d4175833e) (w 0x4840d280cc8033 0x69c3ce89610f5a 0x5fe087863f0c32 0x534078810b00d1)) (q (w 0x42c31b41878c8e 0x191c320818710ee 0x4d20c3c025021e 0x61c09ac31f0246) (w 0x61c09a80a4830f 0xb5c21682b6826b 0x3340ba84fe830f 0x4740c380f901e6)))) (q (q (q (w 0x262c19481690242 0x18fc30c81a705ba 0x43c31d85d90c8e 0x7e43fe40f3826a) (w 0x5fa079c13501e6 0xcb44be864705ba 0x1b6a079c13501e6 0x108a061c64d0186)) (q (w 0x19444be8419048a 0x3ac32e85250d8a 0x7c2079c0f30c62 0x174000410f8736) (w 0x10a08ec0f300bb 0x9241a240438126 0x48611186368127 0x186090812300c1))) (q (q (w 0x562049c2d10125 0x47403040838106 0xda43bf8110823b 0x123c13584ae8223) (w 0xf2c0e4855b0236 0x135c31d8637079e 0x5c2af812a826b 0x7fc088415986d2)) (q (w 0x44608d815904be 0xf3c08885e70035 0xda4095867e8223 0x1cbc00d412b8cbe) (w 0x48c08886830256 0x3d4012811b063e 0x47409a897d065a 0x12ba030c06101e6)))))) (q (q (q (q (q (w 0xf7c21041118096 0xfc196411d87fa 0xc0c88533023a 0xe41e5807d0106) (w 0x18dc30c86410736 0xabc001c63b0bb2 0x18401280030286 0x1a0c0aa85a28007)) (q (w 0x9841c981208073 0x156c058896b0c7a 0x15f201fc637079e 0xabc01f406181da) (w 0x18c1e58064807f 0xf431d85d90106 0x54c0a786c500d2 0x53401f832d01fa))) (q (q (w 0x94078814e807f 0x19601f86c50c6e 0x534074806902d1 0x176406c863680d3) (w 0xfc028806500d2 0x3f436280a480cb 0xfe01f8065065a 0xfc31080e70af5)) (q (w 0x25f430c403f80a2 0x14b2032c32d00a2 0x186401f8065018a 0x48c380406580a2) (w 0x19419680fd029e 0x19aa01fc03f0362 0xae2032c4af0aae 0xebc0d1823112c6)))) (q (q (q (w 0x1f60b4832c80d3 0x1444ca808392fa 0x1f63ce807c81b3 0x72206cc0d90246) (w 0x8439040e787a6 0x8607c81a502a6 0xb640f181a90b5d 0xb3c38687ed0ea2)) (q (w 0x1bc40b819b0572 0x8a074c25d02a6 0x4ec0a840ed813a 0x1cbc0a780c9052e) (w 0x23b415d40c9860e 0x19f44aa40f182a6 0x3f619081cc81f3 0x36402880610c31))) (q (q (w 0xf4c01081c880c3 0x18c24883d703b6 0x54c01e8121076e 0x18fc2ec863b00c2) (w 0x190401f80510c32 0x1f410980d90c86 0x8606c80510c32 0x1ec031c2950199)) (q (w 0x54c15d82b90102 0x1ee0d18061029e 0x186431f80210036 0x8606c803f00a2) (w 0x36430c807b0c7d 0xae201fc03f00a2 0x156c0cd807300c6 0x1bc01e80e9045a))))) (q (q (q (q (w 0x53c0a980f1022e 0xfc00d825d00c2 0x8402880d90c32 0x49c2294021804a) (w 0x2240e3850c807b 0x16e43a0815a807f 0x96c0d540618042 0xf44af4063813a)) (q (w 0x841db80b300c2 0x63a01ec1131012 0x18c4b981c5054e 0x18600d818d013a) (w 0x1bc283819d0e85 0xe5c1f683c50382 0x9dc21283230846 0x16e429283070e5e))) (q (q (w 0xa401085c30b62 0x1d6c321406380c2 0x208c1a9826d062e 0x25ec02b85da80e7) (w 0xb3c15c81a30c7e 0x394030802900e6 0x1ce1d2880901a6 0x10e421881f50a29)) (q (w 0x67402084830902 0x1b7410c801f007e 0xc5c4b280690462 0x1cbc0bb827704f2) (w 0x39403981df060e 0x840308063074a 0xa401e80b3076e 0x824416401f804a)))) (q (q (q (w 0xf637780ab061e 0x1b242cb825d032d 0x842dc801b02aa 0x2d4137403f8052) (w 0x173a020c1df075e 0x1042e3812d00ba 0x94014803f0d92 0x7c01085b90aa6)) (q (w 0x1c40a285da807f 0xf5c0f6405d8176 0x15401e4061883e 0x23a02ac6ef071a) (w 0x56c2b2811302ae 0x144030821100de 0x6b2030c01b0052 0xebc11883570e66))) (q (q (w 0x1842b2858d00a2 0x14402a801b0052 0x18e038815c80c3 0x1bc050874300b9) (w 0x3e202ec1a300c6 0x1ac42d381e70162 0x26a2031c63f02aa 0x1bc1ab815d059e)) (q (w 0x1c041d787430462 0x18403181a300ba 0xa402880550036 0x1bbc02b803c80bb) (w 0x56c0c18354807b 0x1d0c10c806f0462 0x6c436f406183be 0xfc012805d00d3))))))))) (q (q (q (q (q (q (q (w 0x4341964071803e 0x119c20780de80e7 0x6c4039809503ce 0x9402e8071007a) (w 0x4f200fc01f007e 0x842db80bb009e 0x10542bd403d80a2 0x166c348803d065a)) (q (w 0x1864012802902aa 0x7c02880210b6e 0x103c2e980de807b 0xd5a01fc1e708ce) (w 0x176028825d1102 0x1742c180f706a9 0x11c2b0405d84ba 0x2702038c6370072))) (q (q (w 0x27340384073808e 0x8424680b9065a 0x1f6010848c80f7 0xcb420883d301f9) (w 0x1a1403889d107ee 0x5542d540718c6e 0x2261e681210103 0xf3413386270d41)) (q (w 0x1c404489970ac2 0x1ec03e84d70052 0x1ee012803d00e3 0x154c1af81270939) (w 0x3741e783ed024a 0x16fc1e580ad0a7e 0x1f601085c30b72 0x270201cc0390c6d)))) (q (q (q (w 0x1b7c03e807302fa 0x4041e7867e80e7 0x79c33e8047132e 0xce43ec8016808f) (w 0x2c400080f50a16 0x11c0f38039079e 0x20941f285a68003 0x1c0403081a300c6)) (q (w 0xfc02e80010036 0x1ec03e807303ce 0x601e80250052 0xa6a00bc05111c1) (w 0x166c2ac81cb04ce 0x188430c8155079e 0xf401280170052 0x722000c0510002))) (q (q (w 0xe64195875b02be 0x17841b184910902 0x1ddc00d81df0cca 0x9401480710ce2) (w 0x401085bd0c6a 0x19f44cb8198802f 0x1cc0aa81e70b42 0x5c00f80250052)) (q (w 0x8400085bd0c6a 0x165c0b386c8802f 0x842dc85cb09da 0x13b41eb8550803f) (w 0x5940b181410102 0x940148017003e 0x6c27081b6803f 0x154c229804113e2))))) (q (q (q (q (w 0x7c01485b900a2 0xf601080250b8e 0x59c25788410b2d 0x842dc803d04da) (w 0x8a01ec01f002e 0x8e028825d0156 0x1a34239403f8036 0x974055804903ee)) (q (w 0x21fc3e18756808f 0x16342b283af0462 0x7c01480470036 0x9400b803d02c6) (w 0x14d41468178808f 0x1c0431e804f04c6 0x1264f880b100a2 0x169a02ec1550aa1))) (q (q (w 0x12402e804102aa 0x11c011801b05d2 0x58c0b2801f0052 0x8e0128017007a) (w 0x11e2ad83cf0c6d 0x11c02e83cf0071 0xf40b281630073 0x9401480170046)) (q (w 0x28c46683928047 0x8c010845308ce 0x1a4011403d803e 0x28c0de80de8093) (w 0x7c1c8804908ce 0x9401480390046 0x5c01e816302ca 0x7e117801a802f)))) (q (q (q (w 0x6a011c1af0035 0x84c3af40298156 0xf6419801a8073 0x6a024c8050035) (w 0x1c2c00d405d8eee 0x18e483801a80c3 0x6a034c7170035 0x146400d4071871e)) (q (w 0x1ee045801a80e7 0x6a03ec21308b1 0xbc00d408185ca 0x226189801a805f) (w 0x6a045c1950035 0xc400d408f871a 0x2560b5801a8063 0x6a04ec0cb0035))) (q (q (w 0x27c00d40a381aa 0x2ae13e801a813f 0x6a056c2130251 0x3b400d40b183d6) (w 0x2d6063801a8167 0x216a00dc0550035 0x199a015c0c10056 0x18aa02ac01700a2)) (q (w 0x11dc3ad8201007e 0x166c08c832500aa 0x16dc30f800102c6 0x14400b86190042) (w 0xfc1e78620807f 0x16dc00081650ab2 0x8402880170c3e 0x5e07581688003)))))) (q (q (q (q (q (w 0x30a010c1a10165 0xfe00085bb01d6 0x143c1eb81930ab9 0xdac32c40518cb2) (w 0xea41f784c880ab 0xc9c37285470167 0x17642b284d70eb6 0x24c00086310c76)) (q (w 0x190432180010c62 0x40014093804a 0xac409b87fc8173 0x15340008093004a) (w 0x400b40bb8002 0x24c0288350802f 0x5841b540518002 0x16ec01282b10036))) (q (q (w 0x167c02883510002 0x195c32c809309da 0x15fa00dc001004a 0x16ec04f8035806a) (w 0x6c00082b100a2 0x1462a180b28037 0x216411e82370a26 0x135c32a847f040a)) (q (w 0x124432885dd0176 0x24c00d81df0cb2 0x2ce00080250cae 0x10c442c851700a1) (w 0x2cc22381df08fe 0x196405d84d70126 0x6c00080250cae 0x1644097858e8037)))) (q (q (q (w 0x6c049802500ee 0x12c401587628037 0x17c0b0802b8136 0x76411986d280a3) (w 0x24e03a853480ef 0xba04dc2d30af9 0x15f2017c0910222 0x159401782310f66)) (q (w 0x6c00086310562 0xc9c11c84de8167 0xd041a282b50572 0x1dc31d81a30136) (w 0x4318863f0166 0x1de2ec80250c82 0x42dd801701dd 0x26200bc0770562))) (q (q (w 0x19c158800101e6 0xf6a00bc077002e 0x22403640998002 0x684155886f0aba) (w 0x1974048802f00ea 0x6c15880010132 0xb1c1be402f802e 0x1dc044c001063e)) (q (w 0xbc033802f0133 0x1442ae402f80ee 0x2094020864d0b3e 0x8c400b801b00fe) (w 0x432b8655075e 0x5e012802f00ee 0x5c03b80670132 0xbe0448564802f))))) (q (q (q (q (w 0x21da020c12d002d 0x104c3ea835f019e 0x10432683cb0832 0x7cc32e80010ca2) (w 0xbc15880250002 0x27c0d082ea805f 0x5c01781b10726 0xac401a80010036)) (q (w 0x123c3d840358002 0xd403e842f114a 0xac400086310cae 0xbc00b80250036) (w 0xd141188392806b 0xd401780170036 0xd4167875c806b 0x5e00b801b005e))) (q (q (w 0x6e0c0817b10ad 0x172c2dd85790b71 0x15e4315402f8002 0x5c000861b0c32) (w 0x16dc0b985ce806b 0x10600080f3002e 0x9401a801900b5 0x16e096862e80a3)) (q (w 0x1a403bc2f70405 0x18c4075808280d3 0x143c2db407d8002 0x156203fc0170c32) (w 0x18ac03f819307ae 0x1244073407f802e 0x20e31d86410c86 0x22a044c09501a1)))) (q (q (q (w 0x2243214099813a 0x43f4836a8113 0x26c3f486588137 0x8c404a80890002) (w 0xd2408a803d0132 0x14401280090236 0x50c041407f80fe 0x135c012807f005e)) (q (w 0x314041402f80a2 0xbc0c986c9004a 0x2aa017c05109ae 0xa408a86e100ae) (w 0x10a4071407f8012 0xb0c043816f015e 0x2f404a801f005a 0x16402683a300c2))) (q (q (w 0x3402b80730132 0x46c03f83c500e2 0xa401a8009004a 0x360288001005e) (w 0xbc0148077003d 0x3401a8023004a 0x7e38a83c6801b 0x842ac89950039)) (q (w 0x1864000861b001a 0x7601280170c52 0x1fa40f782310161 0x1864000861b0092) (w 0xa41e3804b002e 0x5c00e85b7011e 0x16a00ec00d004a 0x186400e87bd002e))))))) (q (q (q (q (q (q (w 0x3400b80010c36 0x860128040803b 0x1ec00780750131 0x45401e400f801a) (w 0x52200fc349003e 0x244009402f81c2 0x5407d802f0126 0x3c00f80a30236)) (q (w 0x8400480250236 0x2a2009c01d001a 0xe8c08f802d0262 0x3c02b83c500c2) (w 0x9400c854b003e 0x4c02e8029001a 0x1ff42dc400f803a 0x3cc01882cf004e))) (q (q (w 0x3c00e800d0002 0x4c01480688027 0x740078023004a 0x215c0de89468027) (w 0x3c01180310026 0x1e1a006c00d003a 0x3e08280850296 0x4e07f80fb0071)) (q (w 0x186c30c899f0c55 0x660068001002e 0x16dc2e7810b0271 0x7600080f3002e) (w 0x17ac2f78119027d 0x5c14d401f863a 0x8400085ec8043 0x25c00f85ae8047)))) (q (q (q (w 0xec04686a70bf6 0x8401d8646804f 0x8c010801d004e 0x29408286068047) (w 0xa6010801d0046 0xf1c01b831f040d 0x140d98113014e 0x4142678029000e)) (q (w 0x4b4010801d0046 0x19744d980be800b 0x400286470d4e 0x16012800d002e) (w 0x186c18f89950609 0x344ab86190002 0x5c2db8017004a 0x195c07580c8800f))) (q (q (w 0x5c00086310bba 0x135c041401d801a 0x7410a8023800a 0x172a014c025001a) (w 0xa42dc85bb133e 0x10a014c00d0002 0xf7411883c500de 0x431d86310962)) (q (w 0xafc205402d801a 0x216c271817900d6 0x9ac3bf8065015e 0x784237855b0c7a) (w 0x176408d8009005a 0xba400086310c76 0x140038029001a 0x19c00e4007804a))))) (q (q (q (q (w 0x1e0038005004a 0xb200ec3dd0789 0x6c4196802512fa 0x14014800708ce) (w 0x16e40338004800f 0x1e00380010b76 0x181a014c1bb0b3d 0xa402a402d820e)) (q (w 0x18c432c865709da 0x8a014c0070002 0x5c0b8899f004a 0x9400c800d0052) (w 0x5843ab859a8033 0x1564257802b091e 0x8e3f48231047e 0x9d40bc87e101ad))) (q (q (w 0x18a430f80a105f6 0x175a014c1b1063e 0xa60168029009e 0x9401487bd0045) (w 0x5c000861b0c32 0x1400c8007001a 0x4541fc813c8047 0x177a014c0090212)) (q (w 0xc442ed402b8622 0x8c014811f0012 0x5c00280070032 0x5c014802b00ce) (w 0x8c0048007023e 0x4c0008019000a 0x8c0048007001a 0xd9c00d400d800a)))) (q (q (q (w 0x4c050801c8027 0x8c00380250012 0x1400c800d08ce 0xbb40de80b68013) (w 0x3400481030266 0x8c00380190236 0xc03e4005800a 0x142468001000a)) (q (w 0x142bc81208007 0x140008350800f 0x36c0c24007800e 0x11a4342839b0ac2) (w 0x5c31580030c86 0x1c01286b3000a 0xb043a481e48007 0x40798452800f))) (q (q (w 0x401f86308013 0x1405c400d800a 0x19c2dc400d801a 0x3400480010b76) (w 0x3600289c08013 0x21fc2ba8589003d 0x1e40874019883a 0x18dc2ad863f0c82)) (q (w 0x3c0b6401b800a 0x4326865d0076 0x7600280090042 0x7e004805f0019) (w 0x14c01d87871121 0x424205840d07b2 0x7e0048021003e 0x294013800f0019)))))) (q (q (q (q (w 0x7400f80090042 0x240078006803b 0x2d2003c021001a 0x84001801d0002) (w 0x42a6400d800e 0x26d400c8564803b 0x740068007004a 0x361e7855a800f)) (q (w 0x430d8067000d 0xca00cc0170c32 0x1b42ae84250376 0x9432b839b0c62) (w 0x1432680190012 0xf2c4bc401d8002 0x1084212841b082a 0x18dc320839b0afa))) (q (q (w 0x7e01280050c76 0x22c081808100c5 0x1fa43fe8231059e 0x24012811b003a) (w 0x7c00380030032 0x2402f800c803f 0x176a006c0050c6e 0xcb400d800f0e92)) (q (w 0x140568025001a 0x7403380190012 0x4a006c01f000e 0x1c001800f0e92) (w 0x11a007c0090032 0x340078067000a 0x64002801f015a 0x1600e80070012)))) (q (q (w 0x7400383190681 0x160008005028e 0x18d400080670c95 0x187c005803b0cf2) (w 0x19e2000c017000a 0xcb400083670826 0x2c00180091112 0x5c30f80150022)) (w 0x45000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h16 h31 h45 h48 h55 h57 h59 h62 h76 h112 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u44 := (R (R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u40 := (R (R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u36 := (R u44 (R u40 (R u34 Z1810 34) 40) 44)
  have u104 := (R u40 Z2011 40)
  have u108 := (R u44 Z2223 44)
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1103 82),(R u44 Z2174 44),Z4019⟩,⟨Z317,Z1264,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4108⟩,⟨Z551,(R (R (R Z1469 u31 31) u61 61) u157 157),Z3324,Z551⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,(R Z3926 u76 76),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z101 1),Z1156,(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),Z4038⟩,⟨Z341,(R u82 Z1316 82),(R Z2804 u126 126),Z4146⟩,⟨(R u45 Z633 45),(R u62 Z1507 62),Z3560,(R u45 Z633 45)⟩,⟨Z934,Z1881,Z3948,Z934⟩⟩,⟨⟨(R u1 Z207 1),Z1191,(R u98 (R u82 Z2583 82) 98),Z4060⟩,⟨(R Z404 u104 104),Z1375,(R u125 Z2957 125),(R Z404 u104 104)⟩,⟨Z700,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3823,Z700⟩,⟨(R u18 Z983 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3970,(R u18 Z983 18)⟩⟩,⟨⟨Z275,Z1222,Z2647,Z4081⟩,⟨Z459,Z1412,(R (R Z3119 u123 123) u128 128),Z459⟩,⟨Z805,(R u98 (R u65 Z1689 65) 98),Z3906,Z805⟩,⟨Z1051,Z2093,Z3990,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z4023⟩,⟨Z322,Z1274,(R u125 Z2744 125),Z4112⟩,⟨Z557,(R u125 Z1480 125),Z3380,Z557⟩,⟨(R u82 Z902 82),Z1792,(R Z3932 u76 76),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),(R (R (R Z2376 u109 109) u112 112) u126 126),Z4045⟩,⟨Z345,(R u82 Z1328 82),Z2898,Z4150⟩,⟨Z645,(R u62 Z1515 62),Z3639,Z645⟩,⟨Z951,Z1905,Z3956,Z951⟩⟩,⟨⟨(R u65 Z221 65),Z1200,Z2598,Z4065⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R Z2989 u57 57),(R u1 Z420 1)⟩,⟨Z721,Z1644,Z3854,Z721⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3976,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1226,Z2680,Z4091⟩,⟨Z515,Z1425,(R u127 (R u125 Z3163 125) 127),Z515⟩,⟨(R (R Z825 u76 76) u112 112),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3913,(R (R Z825 u76 76) u112 112)⟩,⟨Z1063,(R Z2115 u109 109),Z3996,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1126,(R u48 (R u44 Z2224 44) 48),Z4029⟩,⟨Z330,Z1286,(R u62 Z2755 62),Z4120⟩,⟨Z564,(R u125 Z1492 125),Z3488,Z564⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R Z3936 u76 76),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2512 u57 57),Z4050⟩,⟨Z349,Z1341,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4156⟩,⟨Z652,Z1529,Z3697,Z652⟩,⟨Z962,(R u98 Z1937 98),Z3961,Z962⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4071⟩,⟨(R u65 Z440 65),Z1399,Z3007,(R u65 Z440 65)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R Z1654 u95 95) u128 128),Z3896,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1011 82),(R u40 Z2021 40),Z3981,(R u82 Z1011 82)⟩⟩,⟨⟨Z303,Z1231,Z2696,Z4096⟩,⟨Z520,Z1438,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z520⟩,⟨Z830,(R u98 Z1736 98),(R Z3918 u76 76),Z830⟩,⟨Z1075,(R u44 (R u34 Z2132 34) 44),Z4008,Z1075⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 (R u44 Z2235 44) 48),Z4034⟩,⟨Z334,(R u18 Z1299 18),Z2783,Z4142⟩,⟨(R u45 Z628 45),Z1501,Z3496,(R u45 Z628 45)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1860 45),Z3943,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1187,(R u34 (R u18 Z2551 18) 34),Z4054⟩,⟨Z382,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2946,(R Z4162 u57 57)⟩,⟨(R Z670 u109 109),(R Z1551 u126 126),Z3765,(R Z670 u109 109)⟩,⟨Z967,(R u40 Z1959 40),Z3965,Z967⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R (R Z2641 u119 119) u123 123),Z4075⟩,⟨(R u65 Z449 65),Z1404,(R u44 Z3087 44),(R u65 Z449 65)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z3901,(R (R Z773 u95 95) u111 111)⟩,⟨Z1027,Z2064,Z3985,Z1027⟩⟩,⟨⟨Z310,Z1247,Z2706,Z4100⟩,⟨Z529,Z1447,Z3318,Z529⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,(R Z3922 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1088 18),(R u98 Z2161 98),(R Z4012 u57 57),(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R u44 Z2179 44),Z4020⟩,⟨Z318,Z1265,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4109⟩,⟨Z554,(R (R (R Z1470 u31 31) u61 61) u157 157),Z3325,Z554⟩,⟨(R u18 Z894 18),Z1789,(R Z3927 u76 76),(R u18 Z894 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1161,(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),Z4039⟩,⟨Z342,(R u82 Z1319 82),(R u40 Z2875 40),(R Z4147 u57 57)⟩,⟨(R u45 Z634 45),(R u62 Z1509 62),Z3613,(R u45 Z634 45)⟩,⟨Z935,Z1882,Z3949,Z935⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R u98 (R u82 Z2586 82) 98),Z4061⟩,⟨(R Z405 u104 104),Z1381,(R Z2962 u123 123),(R Z405 u104 104)⟩,⟨Z705,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3847,Z705⟩,⟨(R u82 Z997 82),(R (R Z2006 u104 104) u111 111),Z3973,(R u82 Z997 82)⟩⟩,⟨⟨Z276,Z1223,Z2652,Z4082⟩,⟨(R (R Z509 u66 66) u76 76),Z1413,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z509 u66 66) u76 76)⟩,⟨Z806,(R u98 (R u65 Z1692 65) 98),Z3907,Z806⟩,⟨Z1052,Z2100,Z3992,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1115 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z4026⟩,⟨Z323,Z1277,(R u125 Z2746 125),Z4116⟩,⟨Z558,(R u125 Z1483 125),Z3382,Z558⟩,⟨(R u82 Z903 82),Z1794,(R Z3933 u76 76),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1179 u95 95) u119 119),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4046⟩,⟨Z346,(R u82 Z1329 82),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4153⟩,⟨Z646,(R u62 Z1516 62),Z3641,Z646⟩,⟨Z952,(R u40 (R u34 Z1906 34) 40),Z3957,Z952⟩⟩,⟨⟨(R u65 Z226 65),Z1202,Z2610,Z4066⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2994,(R u1 Z421 1)⟩,⟨Z722,Z1646,Z3866,Z722⟩,⟨(R u82 Z1007 82),(R u48 (R u40 Z2013 40) 48),Z3977,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1227,Z2682,Z4092⟩,⟨Z517,Z1427,(R u127 (R u125 Z3165 125) 127),Z517⟩,⟨(R (R Z826 u76 76) u112 112),(R u98 Z1731 98),Z3914,(R (R Z826 u76 76) u112 112)⟩,⟨Z1071,Z2117,Z4003,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R u48 (R u44 Z2229 44) 48),Z4030⟩,⟨Z331,Z1288,(R u62 Z2761 62),(R Z4121 u57 57)⟩,⟨Z618,(R u125 Z1493 125),Z3491,Z618⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z3937 u57 57) u76 76),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,Z2525,Z4051⟩,⟨Z353,Z1344,(R (R Z2911 u104 104) u128 128),Z4158⟩,⟨Z656,Z1538,Z3703,Z656⟩,⟨Z963,(R u98 Z1938 98),Z3962,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1212,Z2623,Z4072⟩,⟨(R u65 Z443 65),Z1400,(R Z3016 u126 126),(R u65 Z443 65)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R Z1655 u95 95) u128 128),Z3897,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1012 82),(R u48 (R u40 Z2025 40) 48),Z3982,(R u82 Z1012 82)⟩⟩,⟨⟨Z305,Z1234,Z2697,(R Z4097 u57 57)⟩,⟨Z524,(R Z1441 u76 76),(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),Z524⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R Z3919 u76 76),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z4009,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u48 (R u44 Z2236 44) 48),Z4035⟩,⟨Z335,(R u18 Z1302 18),Z2795,Z4143⟩,⟨Z630,Z1502,Z3545,Z630⟩,⟨Z917,(R u45 Z1866 45),Z3944,Z917⟩⟩,⟨⟨Z194,Z1188,(R u34 (R u18 Z2560 18) 34),Z4057⟩,⟨Z400,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2948,Z4163⟩,⟨Z671,Z1606,Z3771,Z671⟩,⟨(R u18 Z971 18),(R u40 Z1962 40),Z3966,(R u18 Z971 18)⟩⟩,⟨⟨Z244,Z1216,(R (R Z2642 u119 119) u123 123),(R Z4076 u57 57)⟩,⟨(R u65 Z450 65),Z1406,(R u44 Z3091 44),(R u65 Z450 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z3902,(R (R Z774 u95 95) u111 111)⟩,⟨Z1032,(R u45 Z2065 45),Z3986,Z1032⟩⟩,⟨⟨Z314,(R Z1259 u57 57),Z2707,Z4103⟩,⟨Z530,Z1453,Z3319,Z530⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1768 u36 36),(R Z3923 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z4013,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4021⟩,⟨Z319,Z1267,(R u125 Z2735 125),Z4110⟩,⟨Z555,(R (R (R Z1471 u31 31) u61 61) u157 157),Z3327,Z555⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,(R Z3928 u76 76),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z103 1),Z1167,(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),Z4042⟩,⟨Z343,(R u82 Z1323 82),(R u40 Z2878 40),(R Z4148 u57 57)⟩,⟨(R u45 Z637 45),(R u62 Z1510 62),Z3632,(R u45 Z637 45)⟩,⟨Z937,Z1894,Z3950,Z937⟩⟩,⟨⟨(R u1 Z212 1),Z1197,(R u98 (R u82 Z2587 82) 98),(R Z4062 u57 57)⟩,⟨Z406,(R Z1388 u95 95),Z2965,Z406⟩,⟨Z711,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3848,Z711⟩,⟨(R u82 Z998 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3974,(R u82 Z998 82)⟩⟩,⟨⟨Z281,Z1224,Z2665,Z4089⟩,⟨Z512,Z1421,(R (R (R Z3122 u108 108) u123 123) u128 128),Z512⟩,⟨Z811,(R u98 (R u65 Z1694 65) 98),Z3911,Z811⟩,⟨Z1053,Z2106,Z3994,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z4027⟩,⟨Z328,Z1282,(R Z2749 u119 119),Z4117⟩,⟨(R Z559 u76 76),Z1490,Z3384,(R Z559 u76 76)⟩,⟨(R u82 Z906 82),Z1795,(R Z3934 u76 76),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1180 u95 95) u119 119),(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z4047 u57 57)⟩,⟨Z347,(R u82 Z1332 82),(R (R Z2907 u119 119) u128 128),Z4154⟩,⟨Z647,Z1527,Z3644,Z647⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),(R Z3958 u57 57),Z960⟩⟩,⟨⟨(R u65 Z227 65),Z1205,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4067⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2995,(R u1 Z423 1)⟩,⟨Z724,Z1649,Z3868,Z724⟩,⟨(R u82 Z1009 82),(R u48 (R u40 Z2019 40) 48),(R Z3978 u57 57),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1228,Z2690,Z4094⟩,⟨Z518,Z1429,(R (R u125 (R Z3175 u109 109) 125) u126 126),Z518⟩,⟨(R (R Z828 u76 76) u112 112),(R u98 Z1732 98),(R Z3915 u57 57),(R (R Z828 u76 76) u112 112)⟩,⟨Z1072,(R u44 (R u34 Z2119 34) 44),Z4005,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1132,(R u48 (R u44 Z2230 44) 48),(R Z4031 u57 57)⟩,⟨Z332,(R u18 Z1290 18),(R u62 Z2762 62),Z4122⟩,⟨Z621,(R Z1494 u95 95),Z3493,Z621⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R Z3938 u76 76),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1185,Z2537,Z4052⟩,⟨(R u40 Z363 40),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u125 Z2944 125),(R Z4159 u57 57)⟩,⟨Z658,Z1540,Z3726,Z658⟩,⟨Z964,(R u98 Z1948 98),Z3963,Z964⟩⟩,⟨⟨(R u65 Z237 65),Z1213,Z2624,Z4073⟩,⟨(R u65 Z446 65),Z1401,(R Z3017 u126 126),(R u65 Z446 65)⟩,⟨Z752,(R (R Z1656 u95 95) u128 128),Z3899,Z752⟩,⟨Z1023,(R u48 (R u40 Z2026 40) 48),Z3983,Z1023⟩⟩,⟨⟨Z308,Z1235,Z2699,(R Z4098 u57 57)⟩,⟨Z525,(R Z1444 u76 76),(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),Z525⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R Z1745 u66 66) 98),(R Z3920 u76 76),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z4010,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 (R u44 Z2242 44) 48),Z4036⟩,⟨Z336,(R u18 Z1303 18),(R Z2800 u126 126),Z4144⟩,⟨(R u45 Z631 45),Z1503,Z3553,(R u45 Z631 45)⟩,⟨Z922,(R u45 Z1867 45),Z3945,Z922⟩⟩,⟨⟨(R u1 Z205 1),Z1189,(R u34 (R u18 Z2561 18) 34),Z4058⟩,⟨(R Z402 u104 104),Z1369,(R u125 Z2955 125),(R Z4165 u57 57)⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),Z1617,Z3774,(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨(R u18 Z972 18),(R u40 Z1965 40),Z3968,(R u18 Z972 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1217,(R (R Z2645 u119 119) u123 123),Z4077⟩,⟨(R u65 Z452 65),Z1407,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z452 65)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z3903,(R (R Z775 u95 95) u111 111)⟩,⟨Z1037,(R u45 Z2077 45),Z3987,Z1037⟩⟩,⟨⟨Z315,(R Z1260 u57 57),Z2710,Z4106⟩,⟨Z531,Z1455,Z3321,Z531⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,(R Z3924 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1093 18),Z2170,Z4014,(R u18 Z1093 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),Z2211,Z4022⟩,⟨Z320,Z1273,Z2736,(R Z4111 u57 57)⟩,⟨Z556,(R (R (R Z1473 u31 31) u61 61) u157 157),Z3328,Z556⟩,⟨(R u82 Z901 82),Z1791,(R Z3929 u76 76),(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1176 u95 95),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4043⟩,⟨Z344,(R u82 Z1325 82),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4149⟩,⟨(R u45 Z638 45),(R u62 Z1513 62),Z3633,(R u45 Z638 45)⟩,⟨Z948,(R Z1903 u109 109),Z3955,Z948⟩⟩,⟨⟨(R Z218 u133 133),Z1199,Z2594,Z4063⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R u62 Z2978 62),(R u1 Z417 1)⟩,⟨Z718,Z1643,Z3849,Z718⟩,⟨(R u82 Z999 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3975,(R u82 Z999 82)⟩⟩,⟨⟨Z287,Z1225,Z2678,Z4090⟩,⟨Z513,Z1424,(R u127 (R u125 Z3161 125) 127),Z513⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),Z3912,Z817⟩,⟨Z1059,(R Z2112 u109 109),Z3995,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z4028⟩,⟨Z329,Z1285,Z2753,Z4119⟩,⟨(R Z560 u76 76),(R u125 Z1491 125),Z3385,(R Z560 u76 76)⟩,⟨(R u82 Z907 82),Z1796,(R Z3935 u76 76),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),Z2488,Z4048⟩,⟨Z348,Z1337,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4155 u57 57)⟩,⟨Z650,Z1528,Z3661,Z650⟩,⟨Z961,(R u40 (R u34 Z1918 34) 40),Z3959,Z961⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4068⟩,⟨(R u1 Z424 1),Z1394,Z3001,(R u1 Z424 1)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R Z1653 u95 95),(R Z3895 u76 76),(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1010 82),(R u48 (R u40 Z2020 40) 48),Z3979,(R u82 Z1010 82)⟩⟩,⟨⟨Z300,Z1229,Z2691,Z4095⟩,⟨Z519,Z1433,(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),Z519⟩,⟨(R (R Z829 u76 76) u112 112),(R u98 Z1735 98),Z3916,(R (R Z829 u76 76) u112 112)⟩,⟨Z1074,(R u44 (R u34 Z2131 34) 44),Z4006,Z1074⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1135,(R u44 Z2233 44),Z4032⟩,⟨Z333,(R u18 Z1293 18),Z2776,Z4141⟩,⟨(R u45 Z622 45),Z1500,Z3495,(R u45 Z622 45)⟩,⟨(R u82 Z914 82),Z1852,Z3940,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1186,Z2539,Z4053⟩,⟨(R (R Z374 u16 16) u136 136),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u125 Z2945 125),Z4160⟩,⟨(R Z669 u109 109),(R Z1548 u126 126),Z3756,(R Z669 u109 109)⟩,⟨Z966,Z1958,Z3964,Z966⟩⟩,⟨⟨(R u65 Z238 65),Z1214,Z2630,Z4074⟩,⟨(R u65 Z447 65),Z1403,Z3071,(R u65 Z447 65)⟩,⟨Z755,(R (R Z1657 u95 95) u128 128),Z3900,Z755⟩,⟨Z1025,(R u48 (R u40 Z2031 40) 48),Z3984,Z1025⟩⟩,⟨⟨Z309,Z1236,Z2700,Z4099⟩,⟨Z528,(R Z1446 u76 76),Z3317,Z528⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,(R Z3921 u76 76),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),(R Z4011 u57 57),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u44 (R Z2247 u36 36) 44),Z4037⟩,⟨Z340,(R u18 Z1306 18),(R Z2801 u126 126),Z4145⟩,⟨Z632,(R u62 Z1504 62),Z3559,Z632⟩,⟨Z926,Z1875,Z3946,Z926⟩⟩,⟨⟨(R u1 Z206 1),Z1190,(R u98 (R u82 Z2577 82) 98),Z4059⟩,⟨(R Z403 u104 104),Z1370,(R u125 Z2956 125),(R Z403 u104 104)⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R (R (R Z1628 u31 31) u64 64) u160 160),Z3816,(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨(R u18 Z981 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3969,(R u18 Z981 18)⟩⟩,⟨⟨(R Z273 u2 2),Z1218,(R (R Z2646 u119 119) u123 123),Z4080⟩,⟨Z455,Z1411,(R (R (R Z3118 u108 108) u123 123) u128 128),Z455⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z3905,(R (R Z776 u95 95) u111 111)⟩,⟨Z1038,(R Z2088 u57 57),Z3988,Z1038⟩⟩,⟨⟨Z316,Z1262,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4107⟩,⟨Z550,Z1464,Z3323,Z550⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,(R Z3925 u76 76),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1094 18),(R u44 Z2172 44),Z4018,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
