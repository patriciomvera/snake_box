import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115490054320) (lf 119856968712216) (lf 9518817198302440800262)) (node (lf 100615985504407) (lf 118761685926038) (lf 16107044942) (lf 100615985504407)) (node (lf 1482921) (lf 7315742763) (lf 1482921) (lf 1482921)) (node (lf 133602945179827) (lf 1139544861982818492) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 900812294115631238) (lf 126457260597382) (lf 138548935098396) (lf 900812294115631238)) (node (lf 32437673631771) (lf 136903761928345) (lf 138554169589866) (lf 32437673631771)) (node (lf 15637815465) (lf 925799) (lf 15637815465) (lf 15637815465)) (node (lf 101167352135830) (lf 3440955) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1171471) (lf 14832738507) (lf 126455514972206) (lf 1171471)) (node (lf 990895282651873428) (lf 9298154428528259072156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15906250925) (lf 16443662547) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184553) (lf 3244397) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10403111059) (lf 133605361377491) (lf 128655343566906) (lf 10403111059)) (node (lf 35736342749209) (lf 127558852821190) (lf 35736342749209) (lf 35736342749209)) (node (lf 106114751783085) (lf 136904768684216) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557187741) (lf 102264245534736) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 136349643374616) (lf 1335435)) (node (lf 100615985488019) (lf 66526426882121) (lf 128657222615126) (lf 100615985488019)) (node (lf 100617059377319) (lf 15772442795) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416622771) (lf 3547567) (lf 12416622771) (lf 12416622771))) (node (node (lf 5033517067) (lf 14564335817) (lf 119857371365406) (lf 5033517067)) (node (lf 87421711769747) (lf 1558296054712582170) (lf 87421711769747) (lf 87421711769747)) (node (lf 90068884478223274941366282) (lf 876623) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35737953558553) (lf 3408193) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 96217938927759) (lf 15906611405) (lf 102266795671606) (lf 96217938927759)) (node (lf 1288047087694594070) (lf 1802456) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 3288719403) (lf 136905641320661) (lf 3288719403) (lf 3288719403)) (node (lf 9150449853405299277976) (lf 3424633) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 14161240211) (lf 14832804051) (lf 12885540928) (lf 14161240211)) (node (lf 35736342732817) (lf 127008761233574) (lf 35736342732817) (lf 35736342732817)) (node (lf 132503030849705) (lf 1990891) (lf 132503030849705) (lf 132503030849705)) (node (lf 139101174472877) (lf 128652524994576) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 9597689991) (lf 14228750536) (lf 100066027552796) (lf 9597689991)) (node (lf 118209782210711) (lf 16711885015) (lf 138553095848026) (lf 118209782210711)) (node (lf 127005338427527) (lf 110016382146554406048989228) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 3440927) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 14564270217) (lf 138549069316126) (lf 11476787339)) (node (lf 120407194820747) (lf 14832853197) (lf 120407194820747) (lf 120407194820747)) (node (lf 8633913990596238000266) (lf 1974385) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115288719541) (lf 3293509) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 114908697059465) (lf 14027432081) (lf 128655075131446) (lf 114908697059465)) (node (lf 87421577519247) (lf 128658297348258) (lf 87421577519247) (lf 87421577519247)) (node (lf 97318524477583) (lf 1135041812513849524) (lf 97318524477583) (lf 97318524477583)) (node (lf 1548349) (lf 3391869) (lf 1548349) (lf 1548349))) (node (node (lf 1237015) (lf 14564368533) (lf 136352327729216) (lf 1237015)) (node (lf 1400995) (lf 132506789404873) (lf 1400995) (lf 1400995)) (node (lf 106114751766673) (lf 1925307) (lf 106114751766673) (lf 106114751766673)) (node (lf 9298023808194401632412) (lf 85772107743256) (lf 9298023808194401632412) (lf 9298023808194401632412)))) (node (node (node (lf 11208417415) (lf 127008023060679) (lf 119857237147676) (lf 11208417415)) (node (lf 972878684850667668) (lf 136903762026649) (lf 16242229350) (lf 972878684850667668)) (node (lf 12416524455) (lf 139104396091597) (lf 12416524455) (lf 12416524455)) (node (lf 11437233557518980268054) (lf 3359031) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 86321394720907) (lf 50033081278475) (lf 15704809578) (lf 86321394720907)) (node (lf 121506572230805) (lf 14832803997) (lf 121506572230805) (lf 121506572230805)) (node (lf 7315234829) (lf 132506990739664) (lf 7315234829) (lf 7315234829)) (node (lf 136901614297257) (lf 3359067) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 936845489248239752) (lf 1080978823225868432) (lf 138550679928886) (lf 936845489248239752)) (node (lf 18144022470681) (lf 128108608643271) (lf 18144022470681) (lf 18144022470681)) (node (lf 96218677297294) (lf 136904835801273) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723570860061) (lf 83572547584016) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 47832447049751) (lf 1540279456911376406) (lf 14362001486) (lf 47832447049751)) (node (lf 1384611) (lf 1080992019110232232) (lf 1384611) (lf 1384611)) (node (lf 8855301943827363070096) (lf 1711436585126035516) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1441187618913452064) (lf 102264782405656) (lf 1441187618913452064) (lf 1441187618913452064))))) (node (node (node (node (lf 1204359) (lf 12953551032) (lf 128653061865496) (lf 1204359)) (node (lf 118208171548823) (lf 118761685827734) (lf 1982542) (lf 118208171548823)) (node (lf 1482925) (lf 59930564976683) (lf 1482925) (lf 1482925)) (node (lf 133603213631667) (lf 3162371) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 900812294652502150) (lf 99135754527527676485877768) (lf 10940039198) (lf 900812294652502150)) (node (lf 50029859676187) (lf 9150562459341049888920) (lf 16242311280) (lf 50029859676187)) (node (lf 15637881001) (lf 925775) (lf 15637881001) (lf 15637881001)) (node (lf 101167352037526) (lf 3506491) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43432789811215) (lf 14832771277) (lf 128654538260526) (lf 43432789811215)) (node (lf 990895282651873420) (lf 14832836817) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992653) (lf 16309313747) (lf 12684992653) (lf 12684992653)) (node (lf 9150449853405433594008) (lf 3309933) (lf 9150449853405433594008) (lf 9150449853405433594008))) (node (node (lf 12013723795) (lf 981902380739747986) (lf 131953878499386) (lf 12013723795)) (node (lf 35736342749201) (lf 127558852821158) (lf 35736342749201) (lf 35736342749201)) (node (lf 132503030849709) (lf 2072819) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115557138589) (lf 105562780467216) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1335443) (lf 1679561) (lf 138548666662936) (lf 1335443)) (node (lf 118208171532435) (lf 66526426882073) (lf 16242098262) (lf 118208171532435)) (node (lf 127005338443943) (lf 1062978719843958954) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058227) (lf 3391773) (lf 12685058227) (lf 12685058227))) (node (node (lf 9597722763) (lf 15638077641) (lf 128653464518686) (lf 9597722763)) (node (lf 87421711769739) (lf 1810525) (lf 87421711769739) (lf 87421711769739)) (node (lf 96218878664843) (lf 876591) (lf 96218878664843) (lf 96218878664843)) (node (lf 66524816023607) (lf 3440961) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 96217938911371) (lf 5302214727) (lf 105565330604086) (lf 96217938911371)) (node (lf 1288047087694594062) (lf 1802448) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 3288719375) (lf 136905641320629) (lf 3288719375) (lf 3288719375)) (node (lf 1414163272303001626) (lf 3449251) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1220629) (lf 14295916693) (lf 128655746220096) (lf 1220629)) (node (lf 35736342700049) (lf 1908841) (lf 35736342700049) (lf 35736342700049)) (node (lf 106114751783057) (lf 1990875) (lf 106114751783057) (lf 106114751783057)) (node (lf 139100905971869) (lf 131951059927056) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 102265050841116) (lf 10134610055)) (node (lf 6715326495144419672198) (lf 14564384921) (lf 15704342629) (lf 6715326495144419672198)) (node (lf 127005875298439) (lf 139104396091627) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685058197) (lf 3490079) (lf 12685058197) (lf 12685058197))) (node (node (lf 13624270987) (lf 15638012041) (lf 12886237248) (lf 13624270987)) (node (lf 8043618171440365453450) (lf 16980353243) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3020251149) (lf 132507057856721) (lf 3020251149) (lf 3020251149)) (node (lf 136901614297269) (lf 3424585) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 114910844559501) (lf 16174948553) (lf 131953610063926) (lf 114910844559501)) (node (lf 10671571094) (lf 133056343859362) (lf 10671571094) (lf 10671571094)) (node (lf 96768768688294) (lf 1693419987324829752) (lf 96768768688294) (lf 96768768688294)) (node (lf 35738222026781) (lf 3416479) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 30238650343447) (lf 16443482325) (lf 138551351017536) (lf 30238650343447)) (node (lf 1466531) (lf 132506789404841) (lf 1466531) (lf 1466531)) (node (lf 132504104607917) (lf 1135040162709586106) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298010295745849426076) (lf 86871619387416) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 13355901063) (lf 118210990497927) (lf 128653330300956) (lf 13355901063)) (node (lf 972878684850667656) (lf 16711885001) (lf 131957099724906) (lf 972878684850667656)) (node (lf 15637749927) (lf 1135037413930401964) (lf 15637749927) (lf 15637749927)) (node (lf 1396146674501828646) (lf 3408183) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 112709673787531) (lf 119860459298954) (lf 16107462768) (lf 112709673787531)) (node (lf 121508719730843) (lf 16980353229) (lf 121508719730843) (lf 121508719730843)) (node (lf 11879686315) (lf 132506990739632) (lf 11879686315) (lf 11879686315)) (node (lf 106115288703129) (lf 3391835) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 5570224147) (lf 50033618231379) (lf 105565599039546) (lf 5570224147)) (node (lf 18144022470673) (lf 128108608643239) (lf 18144022470673) (lf 18144022470673)) (node (lf 1450033) (lf 136905574121688) (lf 1450033) (lf 1450033)) (node (lf 68723839311901) (lf 85771570872336) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 87421443301523) (lf 119311441748119) (lf 14630469710) (lf 87421443301523)) (node (lf 1417379) (lf 1117020816129196200) (lf 1417379) (lf 1417379)) (node (lf 1466419) (lf 16980549853) (lf 1466419) (lf 1466419)) (node (lf 1441187618913386528) (lf 105563317338136) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1335431) (lf 12953551024) (lf 131951596797976) (lf 1335431)) (node (lf 118207768879239) (lf 1777753) (lf 16643981390) (lf 118207768879239)) (node (lf 98967590600866) (lf 15906726115) (lf 98967590600866) (lf 98967590600866)) (node (lf 6863008549520194945170) (lf 3293443) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 2885787659) (lf 14027399367) (lf 105563719991326) (lf 2885787659)) (node (lf 50031738724379) (lf 1558296054712647754) (lf 16644980856) (lf 50031738724379)) (node (lf 1400875) (lf 925743) (lf 1400875) (lf 1400875)) (node (lf 100617260679318) (lf 3350935) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 87420906365067) (lf 15906513101) (lf 131953073193006) (lf 87420906365067)) (node (lf 990895282651824268) (lf 14765719760) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15906349229) (lf 1099011914909499570) (lf 15906349229) (lf 15906349229)) (node (lf 9150418326558640242840) (lf 3342701) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 14161207443) (lf 1089990970819895442) (lf 16241868858) (lf 14161207443)) (node (lf 18143888220177) (lf 1044962122311188646) (lf 18143888220177) (lf 18143888220177)) (node (lf 106114751783081) (lf 2072811) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472885) (lf 9664315408) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 89070240874630) (lf 1745097) (lf 86871887822876) (lf 89070240874630)) (node (lf 100615985488007) (lf 14564384981) (lf 128657491050586) (lf 100615985488007)) (node (lf 100617059360903) (lf 1941613) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685090997) (lf 3359007) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403029131) (lf 14027399305) (lf 131951999451166) (lf 10403029131)) (node (lf 102815008792731) (lf 68725718605853) (lf 102815008792731) (lf 102815008792731)) (node (lf 129204361732267) (lf 843855) (lf 129204361732267) (lf 129204361732267)) (node (lf 66524279136281) (lf 3522881) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 96217938911367) (lf 44535523123217) (lf 12214452278) (lf 96217938911367)) (node (lf 1288047087694561294) (lf 1769680) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 3154468879) (lf 139104933028053) (lf 3154468879) (lf 3154468879)) (node (lf 1414163272302936090) (lf 3187075) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 954862087250813074) (lf 14832836821) (lf 131954281152576) (lf 954862087250813074)) (node (lf 352291) (lf 66527500509225) (lf 352291) (lf 352291)) (node (lf 132504104607919) (lf 1990843) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298023808194401697964) (lf 16241524752) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 11208351879) (lf 47834058006599) (lf 105563585773596) (lf 11208351879)) (node (lf 119307280507029) (lf 16711885013) (lf 128658296356966) (lf 119307280507029)) (node (lf 8486285992611741450374) (lf 132507057873101) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443220149) (lf 3227941) (lf 16443220149) (lf 16443220149))) (node (node (lf 11476885643) (lf 50033081294923) (lf 1335374) (lf 11476885643)) (node (lf 85837127663781805736280084) (lf 14832853149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7315234859) (lf 132507057856689) (lf 7315234859) (lf 7315234859)) (node (lf 106115288719529) (lf 3359063) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 936828446616682632) (lf 14027399313) (lf 16241836086) (lf 936828446616682632)) (node (lf 10671571086) (lf 133056612294818) (lf 10671571086) (lf 10671571086)) (node (lf 96768768688270) (lf 136905641238713) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723839311931) (lf 3539325) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 47830836387863) (lf 14832803989) (lf 639043) (lf 47830836387863)) (node (lf 1859747) (lf 136905372803273) (lf 1859747) (lf 1859747)) (node (lf 132504104607913) (lf 2072701) (lf 132504104607913) (lf 132504104607913)) (node (lf 1581121) (lf 10939990040) (lf 1581121) (lf 1581121)))) (node (node (node (lf 40134926016521) (lf 127008023044231) (lf 131951865233436) (lf 40134926016521)) (node (lf 972878684850651272) (lf 14564270233) (lf 16242262122) (lf 972878684850651272)) (node (lf 12416589993) (lf 1135039063399170220) (lf 12416589993) (lf 12416589993)) (node (lf 1396146674501730326) (lf 3359035) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 112710479093899) (lf 7315497035) (lf 1982627) (lf 112710479093899)) (node (lf 121508719730837) (lf 14832738461) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992683) (lf 132506990543024) (lf 12684992683) (lf 12684992683)) (node (lf 136902151184565) (lf 3490139) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 10134659219) (lf 133605092925651) (lf 12482887738) (lf 10134659219)) (node (lf 35736342749213) (lf 128108608413863) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737416622097) (lf 136905574121656) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557187765) (lf 86871082516496) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 118207768879251) (lf 118761685926086) (lf 15435874382) (lf 118207768879251)) (node (lf 1482915) (lf 1117024664621220008) (lf 1482915) (lf 1482915)) (node (lf 32439284441139) (lf 16980549821) (lf 32439284441139) (lf 32439284441139)) (node (lf 1441187618644951072) (lf 10201186328) (lf 1441187618644951072) (lf 1441187618644951072))))) (node (node (node (node (lf 1204363) (lf 12953518256) (lf 16241590296) (lf 1204363)) (node (lf 118209782161559) (lf 66526426882133) (lf 16912449614) (lf 118209782161559)) (node (lf 1368103) (lf 130307900334251) (lf 1368103) (lf 1368103)) (node (lf 8929061900174174208146) (lf 3514795) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 5033287691) (lf 15638012103) (lf 10603839518) (lf 5033287691)) (node (lf 50031738740763) (lf 1558296054712647706) (lf 16913416316) (lf 50031738740763)) (node (lf 58827831894059) (lf 876647) (lf 58827831894059) (lf 58827831894059)) (node (lf 1515577) (lf 3375425) (lf 1515577) (lf 1515577))) (node (node (lf 87420906365063) (lf 14027432077) (lf 16241770542) (lf 87420906365063)) (node (lf 1302559) (lf 14765719760) (lf 1302559) (lf 1302559)) (node (lf 1433647) (lf 2007157) (lf 1433647) (lf 1433647)) (node (lf 9150449853405433495704) (lf 3252619) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 12013756563) (lf 14564368595) (lf 138550948364346) (lf 12013756563)) (node (lf 35736342732825) (lf 127558852591782) (lf 35736342732825) (lf 35736342732825)) (node (lf 97318524493969) (lf 2072763) (lf 97318524493969) (lf 97318524493969)) (node (lf 106115557073053) (lf 119856431841296) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 1543626759) (lf 1745101) (lf 10940022812) (lf 1543626759)) (node (lf 118208171532423) (lf 14564384969) (lf 16242131034) (lf 118208171532423)) (node (lf 127005875364007) (lf 68727060930667) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622741) (lf 3408159) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403045515) (lf 15638143177) (lf 16241639454) (lf 10403045515)) (node (lf 120407194820755) (lf 14832853205) (lf 120407194820755) (lf 120407194820755)) (node (lf 129205167055019) (lf 647215) (lf 129205167055019) (lf 129205167055019)) (node (lf 66524816023577) (lf 3178821) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 711647915559436422) (lf 16174948557) (lf 119858981978166) (lf 711647915559436422)) (node (lf 1288046537603203086) (lf 14765719760) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 97318524510375) (lf 139104933028021) (lf 97318524510375) (lf 97318524510375)) (node (lf 12685107371) (lf 3375485) (lf 12685107371) (lf 12685107371))) (node (node (lf 954862087519248530) (lf 16443449557) (lf 16241918016) (lf 954862087519248530)) (node (lf 1368227) (lf 136905372803303) (lf 1368227) (lf 1368227)) (node (lf 132503030849681) (lf 1925339) (lf 132503030849681) (lf 132503030849681)) (node (lf 9298023808194401697948) (lf 138548129792016) (lf 9298023808194401697948) (lf 9298023808194401697948)))) (node (node (node (lf 13355835527) (lf 47834057990151) (lf 10469621788) (lf 13355835527)) (node (lf 972861642219094152) (lf 14564368537) (lf 131956831289446) (lf 972861642219094152)) (node (lf 11879653543) (lf 132507057873069) (lf 11879653543) (lf 11879653543)) (node (lf 9002857885867424759956) (lf 3326251) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 42333143965709) (lf 58829979639883) (lf 15704342563) (lf 42333143965709)) (node (lf 85837127663781805736280076) (lf 16980353237) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7315365933) (lf 132506789224625) (lf 7315365933) (lf 7315365933)) (node (lf 136902151184567) (lf 3424599) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 936845489248256140) (lf 16174948497) (lf 136351656640566) (lf 936845489248256140)) (node (lf 10671538318) (lf 893029) (lf 10671538318) (lf 10671538318)) (node (lf 96768768655502) (lf 136905641107641) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723570860077) (lf 3383707) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 47832447000599) (lf 1761367) (lf 15704342595) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 136905372803241) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132504104607889) (lf 1711436585662906428) (lf 132504104607889) (lf 132504104607889)) (node (lf 1441187618913452080) (lf 100065759117336) (lf 1441187618913452080) (lf 1441187618913452080)))) (node (node (node (lf 84122371432583) (lf 117661167575174) (lf 16241623068) (lf 84122371432583)) (node (lf 1269787) (lf 16711884953) (lf 136355146301546) (lf 1269787)) (node (lf 11879653513) (lf 925803) (lf 11879653513) (lf 11879653513)) (node (lf 101167352135846) (lf 3391803) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 918828891648401546) (lf 14027432139) (lf 11677581358) (lf 918828891648401546)) (node (lf 990878240020267148) (lf 16980353181) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685025453) (lf 132506722107568) (lf 12685025453) (lf 12685025453)) (node (lf 106115288604825) (lf 3318163) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 10403094675) (lf 118211795902611) (lf 119859250413626) (lf 10403094675)) (node (lf 18144022437905) (lf 127008828350631) (lf 18144022437905) (lf 18144022437905)) (node (lf 62126769446959) (lf 136905573990584) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187757) (lf 10939924496) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 87421443301511) (lf 972895731106496662) (lf 15704342606) (lf 87421443301511)) (node (lf 1417385) (lf 1925227) (lf 1417385) (lf 1417385)) (node (lf 32439284424723) (lf 139104664527069) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115557171377) (lf 117657945423896) (lf 106115557171377) (lf 106115557171377))))))
set_option maxRecDepth 65536 in
private def p2404124 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f2130c26104f9 0x842254c3210646 0xf5c1c644ab8452 0x324256c3a7071b) (w 0xe261c483ac895f 0xeac1d6c3cb0791 0xe761eb839c8793 0x12c618f8327092d)) (q (w 0x7da065c0a70195 0x8a414144b383aa 0x6240c244b5844a 0x12e61ce83a6896f) (w 0x35a25dc2ef0675 0x20c06944bd8106 0xa4c0418096897f 0x130e0ba82068983))) (q (q (w 0xea2262c2530599 0xee2263c3d107a6 0xe1c1d143b987ae 0xe7e1e9839e8993) (w 0x13241de44cb871e 0x13261dc83ce877b 0x842219c4330019 0xe6215dc2bb056e)) (q (w 0xf2c1db439987ae 0xed21c8c2790722 0x58410243b587ae 0x6921ebc1e9076f) (w 0xf4c1e844cd821e 0xe1e1c3839287a3 0x109a1c9c1610209 0x352267c42d0646)))) (q (q (q (w 0x5941c944d18096 0x134e0b682008727 0x34a1cdc39f0735 0x94c15d40af815e) (w 0x135e1e983ba89ab 0x114e22c84d508a5 0x116608582f305cd 0x110622082ef0889)) (q (w 0x67a26ac1730409 0x1ba26cc0ef01e6 0x2f60c98275017a 0x2f226dc18b033d) (w 0x136c1c940bd80ba 0xb9a1c9c4d9021e 0xca421544d9821e 0x74c21044db884e))) (q (q (w 0x74c23244dd83aa 0xdb421744df883e 0x9d405c806e89c3 0x10d400640b980be) (w 0x138e12f8280886b 0xbea08ac0ef0229 0x139619e833b0456 0x139e19383210935)) (q (w 0x13a6114822f067d 0x111624d832b0889 0x1114192831f0885 0xc76122831c888b) (w 0x70e0e381010385 0x71e07f81030389 0xcfc19d82450635 0x13b60c681f289d7))))) (q (q (q (q (w 0x7e4277c4b90395 0xe0e1e6838289e3 0xf3624f81ab08d5 0x1022279c13b0261) (w 0x732204c1a90356 0x7cc10044b98972 0x80607f810102ea 0x66a169c0f505a5)) (q (w 0x4fc0aa419b8736 0x45c0aa439b827a 0x13de178833889eb 0xde227cc23100b1) (w 0x6b423844fb861e 0x13f6158821088e3 0xb2227fc1d90829 0x9b41084501851a))) (q (q (w 0x140e12184b50502 0xce419e812105f5 0xa3414782108a0b 0xa6e14d82108a0f) (w 0x842284c0ff0391 0x6441a8450b84d2 0x13f2286c35b06c2 0x19c069450f855e)) (q (w 0xbe2288c1a500cf 0x48e1ad835f0246 0x8121fac3f50019 0xeba289c207031a) (w 0xe0e10480010706 0xb221d7c18b0405 0x3228ac28104d2 0x94c10840f981f2)))) (q (q (q (w 0x146602280d48a2f 0x146e16682430591 0xa8e105820f0546 0x147616582290591) (w 0xb4a03ac0750191 0xf4c1c7451f85be 0x148e12882ca8a43 0x1496115822505cd)) (q (w 0xcea293c2490635 0xbbc19f452982ea 0x14b605380c88a57 0xaa429685210775) (w 0xa5c10843bb814e 0xa5414d4521853a 0x145e12785168537 0xcfc19c81410a4d))) (q (q (w 0x14be05080c88a4f 0x14c61ec80db07e1 0x16402b80110045 0x13d627a815880b3) (w 0xde21c8c3910191 0xccc1ad44c7898e 0x9f400d82808a67 0x14d60ec81ca8037)) (q (w 0x14de00d822104f9 0x452091c2910245 0x4560cf81a10032 0xd6a299c5330589) (w 0x46c17c453985de 0x8261d8820885f3 0x14da1d8c2910a6d 0x9b4166453b851a)))))) (q (q (q (q (q (w 0xbbc19c453d8596 0xb4607a82d08a7f 0xb520c3c0f3030d 0x3c409842d581ea) (w 0x61607981848263 0x13ca25bc0f3096d 0x3b409444f381e2 0x4a616b831081db)) (q (w 0x2188c1ff0725 0xe5407b4001870a 0x88e1d9822281ef 0x88a1c2c3d30715) (w 0xf1c07b42238796 0x61df800081ef 0xe5a104c3bf0411 0x3bc006438b874a))) (q (q (w 0x3f607e800c81df 0x3207ac0f50019 0x3cc00640f181e2 0x3ee07d800c81e7) (w 0x321c9c4230019 0x10ec0064395887a 0xe96207800c872f 0x321d9c4390019)) (q (w 0x14082400d87be 0x260048104800b 0x14d2005c00b0209 0x140794105814a) (w 0x92419e43bf8012 0xf2e04f80d4878f 0xce419f81410635 0xde426482a887a7)))) (q (q (q (w 0xf7e0ec82ad014a 0xe0a207c3490a71 0x2fa10ac217042a 0x85e05580d50056) (w 0xda42218329087d 0x108e03282628707 0x30c02e819300d9 0x148a036c0d3017e)) (q (w 0xf241a940c3857a 0xce40ad82eb03fa 0x41c1734193867a 0x149a109c21305d6) (w 0xa5420742e785de 0x10e61c184468793 0xf0a00ac01501dd 0x35a104c1290412))) (q (q (w 0x37c03a4047808e 0x28c15682a680eb 0x34c04a80be8877 0x10f61758338812b) (w 0x99221fc0830501 0x196141827d00ca 0xb82141c3c10251 0x8121e0c21905e2)) (q (w 0x89c171444382ee 0x145c165422785d2 0x26c05e809c8993 0x140426440bd8406) (w 0x83410c80648a4f 0x82c17883d28a6b 0x60e0c1819e87a7 0xa6615082990421))))) (q (q (q (q (w 0xbbc29c82730a19 0x9b412184aa8543 0x143618a83388957 0x7ea2a0c1d503f1) (w 0x6cc1af454383aa 0xcb419184408a8b 0x143628b850c8883 0x8422a2c34b0a89)) (q (w 0x1e40664547862a 0x152e0db82028a93 0x14b22a6c11d067d 0x514102454f80f2) (w 0x154e0b9833d0aa3 0x142a294c2f30a51 0x22406942418482 0xef61de81cc8aab))) (q (q (w 0xd422abc2ef05c1 0xd722acc35d04de 0x294153455b832a 0x1144194844c854f) (w 0x115e0d784568abb 0xde22afc03501e1 0x131c2a1456183b2 0x75425c8542898f)) (q (w 0xaf415c82108ac7 0x159e1b484548acb 0x5522b4c16f02a9 0x159c228456b82c6) (w 0x13f613684fc8acf 0x13ce0ab84f302b1 0xa6a2b6c13102a5 0x159a286c2950a1a)))) (q (q (q (w 0x3522b3c44d0652 0x99c21140ad815a 0x108e0f1820284cf 0xfa2b7c10b02a5) (w 0x15c605f80c10286 0x68a2b9c06301e5 0x3bc0ac4575821e 0x3a40fd457781e2)) (q (w 0x66c0e5457983a6 0x15ee04580d28337 0x15f61ff808b07e9 0xb4e1b482d30615) (w 0x97e12f826d0501 0x68c0cf808d0ae5 0x160617782e28aff 0x19e04480670341))) (q (q (w 0x3522a3c4e90a8d 0x141ca45838156 0x58400245858012 0x4f4098458782ca) (w 0x3c40a9458982a6 0x140778009000a 0x13406b458b8012 0x522c7c07f0b1b)) (q (w 0x560aa8153005e 0xe4a2c5c00b0b15 0x164600580050012 0x87a2c9c1630029) (w 0x4640a94595844e 0x9a41314597823a 0x56409684f284c7 0x166e02681568b33))))))) (q (q (q (q (q (q (w 0xcfa1efc23707bd 0xc4c19d459d8a2e 0x15ee054857a8627 0xaf416582470189) (w 0x124025800c8b3f 0x146c16045a1809a 0x73c2cb45a38592 0x82c10682c0839f)) (q (w 0x81a2d2c51d0583 0x6c04945a78382 0x4440ab40938502 0x94412a82108223) (w 0x4c00c81568b53 0xd7c11782f88b57 0xbe41b0422f86ba 0x8bc1a8826f041a))) (q (q (w 0x55c018813085f3 0x47408c80ff0b2e 0x83428b83d28263 0xf4e17b854c86a3) (w 0xe022a6c5170589 0xaa2299c2bb0a66 0x6dc10345ad846e 0xb2413985a28b5f)) (q (w 0x19400182208b63 0x40c0f8422184ca 0x6dc0cf41ef83de 0x9960a284e483e3) (w 0x81a2d9c1b706c1 0x14422dac165036a 0x83c12c45118112 0xc40a9420d841a)))) (q (q (q (w 0x67c03181868063 0x43c27240638346 0x3fc09e814502a6 0x68e1168020830f) (w 0x16de0f381e30b21 0x1312018c03102ad 0x151a262c20b0a42 0xd84275835d04de)) (q (w 0x151e045857684df 0x65a2dcc5070599 0xddc035817b068e 0xe7c1e880b50396) (w 0x13f2035c1d9070a 0x9ec13340b5851e 0x9ee197844084cf 0xc6a1a3c00b077d))) (q (q (w 0x8fc11d431b8416 0xbee18d82fa8477 0x8ba18dc0a90aa9 0xc2416a422f821e) (w 0xb8c11382fc8613 0xb8e04080d2844f 0x4362bf810d01dd 0xbf6044808d0aed)) (q (w 0x80a1bbc04901ad 0x80a188c1b10622 0x2c2bb43bf83ca 0x5942c380090883) (w 0x165417444fd82c2 0x2c605880d48aab 0x141a2bbc3530949 0x2c2c24587857a))))) (q (q (q (q (w 0x2400580f48b2b 0x43c11345bb800a 0x16f600580ee844f 0x16fe20f82ad091d) (w 0x4e009802f0725 0x67a17dc2fb09d5 0x15642d94393821e 0xb2408f80bc8ab3)) (q (w 0x23c2be40bd840e 0x141d9457d84ee 0x3c22d9c00b0012 0x10d22e0c00b000a) (w 0x170e0058009000a 0x1612050c0a10831 0x7a42c2c00b06c6 0xd720f2c20303ca))) (q (q (w 0x79410182f706fa 0x28605380a083cb 0xd640f4c2bb0591 0x7940ff833b05ea) (w 0xbd41ac853283ff 0xb0c19c435586aa 0xb2219cc35b0702 0xd5419c835706f6)) (q (w 0x15320f2c1e503fe 0xa6c1ad834d06fe 0xb3a0ffc1e50632 0x7fc17a83330576) (w 0x7960f283190536 0x6a0ffc2370775 0x1cc1ff401b8a16 0xb401f42cf80f2)))) (q (q (q (w 0x103217ac0c50182 0x3218cc0a5014e 0x8a413043338012 0x3840fc4229844a) (w 0x14401042618352 0x17c04b8051845a 0x17e03d80d701a6 0xce6164837b0b61)) (q (w 0xd36197832b08fd 0x15a21aac16b0409 0x5c410243578092 0x40e081850882e3) (w 0x4a21acc3bd0551 0x124056437b8786 0xdf602480d4815b 0xd721bfc0ab0a31))) (q (q (w 0x3dc141438185de 0xb2415c85a881ef 0x14841dec2cd0507 0xca423c43c38186) (w 0xffe24583690912 0xc0e1bc83030551 0x33a23cc3c90a2d 0x108a265c1cd0996)) (q (w 0x16a41664423837a 0x142e09e81548a13 0xcfa189c2f30625 0xb22119c233045a) (w 0x31214ac4c9052a 0x16a402980c584e2 0x16a2029c2c90596 0x146616482cb052e)))))) (q (q (q (q (q (w 0xcf427482490421 0x14f426482cd09d3 0x14f427482ca8a67 0x13de29284f68a9b) (w 0x13a2292c2570595 0xc0c0e6426d84da 0xc42d5857289d3 0x15a60878575033e)) (q (w 0x67a2b6c0310ad9 0xb222d8c18b031a 0x171616582510536 0x452137c26f0675) (w 0x4560db82ef02da 0x12c625884e70929 0x139e24e83290905 0x106a2e3c36909b5))) (q (q (w 0x4fc25d45c986d2 0xc7c24045cb828a 0x115c1fb45cd8652 0x11c41fd43f78812) (w 0xca420144098812 0x242e0445787fa 0xcbc192848088e3 0x67e077819e864b)) (q (w 0xe9c0e6814903f5 0x5261c7838d073e 0x170623d80a5082d 0x32c0a5814d0ac5) (w 0x5260ea80a70292 0xcca0a5c2ef06c1 0x67a0a6c0050016 0xc3c240419f81e6)))) (q (q (q (w 0x2c1d2433388fe 0xe5a2e7c009000a 0xe5e00480050016 0xcea0cdc17b0335) (w 0x4ec2384145828a 0x5c60ef81708277 0x45c09081830ab1 0x130a080c1b50202)) (q (w 0x16c40314117836a 0x2400285bc8243 0x5d417984ea8307 0x3bc0f841df81fe) (w 0xbe4031400b8016 0xbe60c0834680c7 0x11c6297852d0831 0x15fa058c0450161))) (q (q (w 0x812089c19f0226 0x13520a2c173028a 0xbac2bb44c383ce 0x146008805089ab) (w 0x15f2009c0d10025 0x6fc05e40d18106 0x45617b8114817b 0x17a104c2d70411)) (q (w 0xb5c07b405f8006 0x4e030801281ef 0x44a16bc1b1077d 0x1d4217411380ce) (w 0xb2203ac3ed080e 0xf6a062c2b9018a 0x14c41f943bf81be 0x10c406c84208a5f))))) (q (q (q (q (w 0x10b406c841c8843 0x14bc06c83be8a63 0xb2414b84c8877f 0x15de19784828ab3) (w 0xd1c00280090015 0x4fc0ee81010017 0x65408a835c8203 0x16208ac1b70316)) (q (w 0x100a02cc2cd09f2 0xd320c5c4890516 0xd762bb81dd86d2 0xc8625183210931) (w 0x12a424b832d0901 0xbee17d84e48903 0x107a119c2330041 0x12262478379055a))) (q (q (w 0x59411383110b75 0x10e4240831182c2 0x68c04e448186ba 0xc240a941a3859a) (w 0x6d41908227021e 0xd7421c8481040e 0x5b4289858a844f 0x10e2184c1170872)) (q (w 0xc240b98205030e 0x12c20c3c35d044e 0x79c1db422786d2 0x81401885888613) (w 0x89c1888321821e 0xd741b6843906d2 0x99417d4227830e 0x8060b684d30402)))) (q (q (q (w 0x6d42c5855109c9 0x6d60b682010362 0x13ac17d811b0ad9 0x46c26181b48237) (w 0xd741b6843902da 0x46e0c3822706d2 0xdb421c816d0641 0x89c1b4835d0236)) (q (w 0x14c4202411b830e 0x6d6210840a830f 0x80624f83290909 0x10e2113c3230905) (w 0x89c25142658aee 0x16a4283851485f7 0xd44108431184a2 0xabe1b782af0562))) (q (q (w 0x10e2158c32908f9 0x3941ee432186ba 0xede1df852f081a 0xf5c16b85b50b09) (w 0xc208dc11b0642 0x1252084c1690212 0xcb423f42b18562 0x15e2158c2b1064e)) (q (w 0x3841fe42d78972 0xefe07483a4864f 0x25a091c3490245 0x2040e4426b84d6) (w 0x3bc079819f034a 0x1582077c0fd01f2 0x11ec20b845d055a 0xacc157419f8666)))))))) (q (q (q (q (q (q (q (w 0xabe0d781928393 0x11a159c0e907b1 0xa2c1fe4047811e 0x39c07583da8667) (w 0xace15983f087af 0x13ea10dc21b04fd 0x3ac006427f83b6 0xd7c25b83448817)) (q (w 0x119a1a4c34904ba 0x104c230846304fe 0xd6c1a0827c84ff 0xec21a0c22b044a) (w 0x976148840f04ba 0x61625b83af0309 0xd7e13482730689 0x81c10281c709d9))) (q (q (w 0x26c0c7806e838f 0x22c12f406f812e 0xe5a12fc5a30166 0xecc1298397863e) (w 0x84407c80fd01f6 0x12d41084253811e 0xae40548253075f 0x1042129c24304be)) (q (w 0x114c2278449020a 0xe9c1cc839d0332 0x41c0cb817b03fa 0x164c27a81590012) (w 0x7bc0178035000e 0x66619881f50156 0x6641d8c34d0871 0x49c0ea83588333)))) (q (q (q (w 0xf9c1f783e1046e 0x10e40ae83e507d2 0xaca093c15b02aa 0x49c0cc815d87ae) (w 0x2ac04f82ab04ae 0x7d40e1802f006a 0x564222412787ee 0x6660bd835f05be)) (q (w 0xf4413f84dd0396 0x7f41d383a9073a 0xdb41b483630556 0x56c0aa844483eb) (w 0x137427781f684ff 0xfe407384128567 0xd640cc82b286b3 0xfdc093827f03ea))) (q (q (w 0x1c4048853704fa 0x35c25e826904ea 0xbc16085a30672 0xd8c12980ab006a) (w 0xb3404f836d06d2 0x10cc0e28202824f 0x24404780f901fa 0xeba0ccc0d7097a)) (q (w 0x2a405d81990026 0x90c063825f0572 0x65c0ec819a8027 0x11cc0e1844b03de) (w 0x24083845b082a 0x5427a815902da 0x2ac003809f0b26 0x118205dc02f006a))))) (q (q (q (q (w 0x66622e81978652 0x112a05dc0bb0761 0x5b41d8419b8812 0x69c0cd820703eb) (w 0xc7c23640bb8176 0x111400a816b08d6 0x9d404880bb04b2 0x168c19c80d7097a)) (q (w 0x2ac01a802f0582 0xd8c0938013000e 0xb34121836d06d2 0xb6404883488027) (w 0xd6c003850304fa 0x97c134825d0246 0xd042b282110672 0xd8c16682430026))) (q (q (w 0x3d41af401386da 0x168c045808f0ae6 0x2ee009836301a6 0x3ec1d98517072d) (w 0x22c04780f901fa 0x2ec15c82cd01a6 0x11a205dc01306d2 0x126a091c46b0652)) (q (w 0x7e2093c5cd0646 0x66e0e6839d074e 0xda4268834d0705 0xf7a009c0130176) (w 0x16b420d40bb861e 0x7340ec84170832 0x11c41c7839f09ae 0x2ec21642538142)))) (q (q (q (w 0x10a4213842b081a 0x121c0ff849084b3 0xd7a0ffc4310942 0x15cc02784f305be) (w 0x272027c36d06d2 0x56c0d3856f0466 0x27626e854303f2 0x5b41af82df0061)) (q (w 0xe9c04e8123030a 0x11c4129838d024a 0x10e402780070126 0x9d41b482ab03ba) (w 0x1c429b851b0036 0x171c12b836d0502 0x168c134827d0582 0x1e00982cd06c6))) (q (q (w 0xc607180dd07b5 0xb640dd81450b75 0x61405e835f0346 0xedc03e80310246) (w 0xdb41b485c7000e 0x146c00d82750026 0x9a413e82810a6e 0x168c16082cd04ae)) (q (w 0xca4243400786c6 0xda4003801b8942 0x49c0cf400786c6 0x964238838f07a2) (w 0x2ec200404f83fe 0x3640c3840307fa 0x173423f407d84b2 0x1c1b48093824e)))))) (q (q (q (q (q (w 0x5b42a18122800f 0x43c0a983a702b6 0x94c21c838d024a 0x6642e381dd08e2) (w 0xedc00d836906da 0x2761b4836304ae 0x1f420b83290835 0x21c04e804f036a)) (q (w 0xa040388199000e 0xb342d182690a6e 0xda41b182ab0582 0xb32003c01306da) (w 0xac2009c2b90a2e 0x89413e834305c2 0xb342b283690456 0xf441814007800e))) (q (q (w 0x15041d383a90772 0x15940d785c10336 0xa3c0ea848507fa 0x11ec23482910526) (w 0x13e155847f090e 0xd8c1b480070652 0x100c12482ae80fb 0xa441498507093e)) (q (w 0xa141b4846b0586 0x49a03ec00700fa 0xda4003804f06d2 0x105a027c07d06c6) (w 0xa3c2b283fd01ce 0x106a03ec4690526 0x48c194840301ce 0xda4149828f0aca)))) (q (q (q (w 0x1c027807d000e 0xfec06c8424809f 0x3841f8407d882a 0xb0c0fa826c813b) (w 0x24c027800706d2 0xda40cb400786d2 0x1e1b6800708ba 0x13e1308073095d)) (q (w 0x169a05dc34b0a71 0xca423d412782ea 0x90c1e34145891a 0x27606e809c830b) (w 0x1520c3c2550599 0xa3c15d4197808a 0xfcc073840c8337 0x14ea03ec07d013a))) (q (q (w 0x10ec213409d84d2 0x10ec215419f882e 0xa940cf82370836 0x6d614982cc833f) (w 0x77620680e907b9 0x7720d0c2670341 0xb3412b80318062 0x14dc04e822083bb)) (q (w 0x5ec278409d800e 0x43c2ba81a5034e 0x276287809c834b 0x49c26184230b29) (w 0x6860d0834483eb 0x162a0ffc24104f9 0x3320dec1c1037a 0x22c06b40438086))))) (q (q (q (q (w 0x32c25685408383 0x2941b7848e8197 0x14fc0a0852a8443 0x1fc03d83948283) (w 0x6fc0dd85948457 0x5dc12b854c8377 0x10e20dfc3bd05f6 0x81c08c832f0b36)) (q (w 0x2a42ca839502ea 0xbd4241857103c6 0x13241518271042e 0x128c0fa84c30a4e) (w 0xfb406f842f044e 0x9b20dfc407037e 0x5b4132417582ea 0x5d42ca851303eb))) (q (q (w 0x128c26181bf0586 0x4c17d41bf844e 0x1620dfc1bf0592 0xb340ba85950286) (w 0x95c29284430a26 0xfb411384a302ee 0x101c0df841f01ca 0xb2c0fa826c82eb)) (q (w 0x1fc0d14177859a 0x12c2b5407f8132 0x26419784468133 0x25a0d1c4830456) (w 0x4f40d180d700a2 0x1fc0dd8173040a 0x107c06d842f017a 0xa5c164856504ea)))) (q (q (q (w 0x5dc12b851707da 0x1fe17d8175098a 0x2e616480b9012d 0xa74074818707d9) (w 0x11bc15f82bb083e 0x131417d40bd80fe 0x11bc074841f0aca 0x14120bac3ed00fe)) (q (w 0x20406b802f0226 0x69c0d5845505c6 0x12942908249098a 0x10bc12b82cd053e) (w 0x128c1e1841f01ba 0x5d403f846f044e 0xeb421e83528227 0xcf40ad81f70756))) (q (q (w 0x76c25282490226 0x107c142829f0a42 0x128c12b83c3059a 0x2f42538175044e) (w 0x146405ec07f08de 0x10bc12380948227 0xfb4074841f01c6 0x2f416485210226)) (q (w 0x2f4165807f08de 0x14841278324812b 0x111c05e82cb0592 0x2a405583950b1e) (w 0x10bc074841f012a 0x11bc08983ed01c6 0x16ac1ca409580fe 0x10bc1bb837d00c2))))))) (q (q (q (q (q (q (w 0x101c07583ed01c2 0x1fc237815b012a 0x14941368012817b 0x111c0af84a304ae) (w 0x3ac1f6815b017a 0x25420380e7083e 0x14a05ec07f08de 0x12ca029c2bf03d6)) (q (w 0x14c25381d50972 0x16640b381250b2a 0x642d581a902b2 0x119404f839508aa) (w 0x2b41be806105fa 0x15dc21c804906ee 0xfb4073841f017a 0x101c070842f01d6))) (q (q (w 0x6603f846f012a 0x8c400c8039032d 0x107c1de85650586 0x10bc07583ed01ce) (w 0x11bc04a840701c2 0x2ac05f405380fe 0x16a413880190072 0x107c1de80530596)) (q (w 0x3ac073842f07da 0x11bc04a840701c2 0x37c1fd401980fe 0x14e08782e88073) (w 0x186177850d0a71 0x1600480050881 0x16002812d0ad5 0x73203fc3d306c1)))) (q (q (q (w 0x7a204ac137026a 0x38402740ad830e 0x2f606e8416809f 0x156205fc20d00d9) (w 0xcfa089c4c50aca 0x6342ad413785e6 0x5e00b821e82bf 0xaec15b82f10b39)) (q (w 0xb94112801682cf 0xbcc085813702ae 0x47608e813a8217 0x106a09bc1d305ad) (w 0x152209dc4a1055a 0x5d622a842f0032 0x6dc2a58101040d 0x129414c814a8203))) (q (q (w 0x69c0d481ab080e 0x65e019823a82ef 0xd1a0d1c4ab04d9 0xcb424c41bb82c6) (w 0xd9c08041bf8906 0x74e23c81408203 0x7a60d9834b0701 0x6041a581a10a89)) (q (w 0x5ac10341a18366 0x7ae03b82788367 0x46a0fac1950a95 0x7d403141f78b5e) (w 0x46c0db810f045e 0x7d6090854a80c7 0x18e08d81b700c6 0x7d608d81b703e9))))) (q (q (q (q (w 0x8bc0a8834f09f9 0x46c0db806303ea 0x5441a584fc80c7 0x18c17c81f1045e) (w 0x6dc0fb816502c2 0xc9421c40638236 0x80a031c06302c3 0x170a0d8c1b10b62)) (q (w 0x152c103811502e6 0x18c08d81b7022e 0x109a031c11b0202 0x36c1f14101864e) (w 0xc60188415084a 0x42a04cc12b0131 0xb6c185410b82d2 0xcc169833b022f))) (q (q (w 0x4b40a983170ad6 0x4bc0aa403382c6 0x5ce0b684388257 0x46a0f8c2ef04dd) (w 0x8bc13d400b8016 0x2c0d8815f032a 0x6dc103854b027e 0x18a0afc0630236)) (q (w 0x57c2da8439065e 0x57e2e581f080c7 0x81c09f81150015 0x46c0db854b024e) (w 0x29c22e400b80c6 0x1502031c42708f6 0x76c23341158356 0x6ea08dc4dd0826)))) (q (q (q (w 0x754263412782d2 0x6562df84a6827f 0x30c2dc85070505 0x6c62e3842e8187) (w 0x26e04d818f012d 0x117c05183190825 0x36c20d40a18142 0x37420e40a387d2)) (q (w 0x40423440db885a 0x12ec122852a8203 0x6ee2b282ca836f 0xd5c2c7807b0abd) (w 0xe203dc37706fa 0xf6201cc3e30226 0xe407080e30226 0x44602681108073))) (q (q (w 0x14b20edc53d0421 0xb320f8c541095a 0xcbc20b41f58622 0x21e043857483ef) (w 0x1722106c329082d 0x160210bc41f063e 0x1fa0c1c1830b76 0x151c06b407f85ee)) (q (w 0x35a112c04906fe 0x12c1ca4227811e 0x2ac268422f809a 0x10e021842e8463) (w 0x672119c37109cd 0x33421741ad835a 0xf12066c0710456 0x3b607681290716)))))) (q (q (q (q (q (w 0x4cc01280370602 0x7aa012c0b706f2 0x158c23740378516 0x4a6132815b02da) (w 0x1474293801702ad 0x1654155811908b2 0x144c186831706f2 0x135200bc265040e)) (q (w 0x69c00b833b0976 0x128c24c8129040e 0x120c2738323065a 0xe741e783a1075a) (w 0x33404b4017839a 0x71413a80330082 0x145c2ca800500a2 0xde4186833d0a52))) (q (q (w 0x2c1ba82ab0542 0xb2413282070a26 0xa1425184990252 0x139c00b8323065a) (w 0xe741c383cf0906 0xbea002c1cd0746 0x140e8820502da 0x6dc252400584ca)) (q (w 0x15a422a81770356 0xc8c19684a30932 0xe9c0fc81a70906 0x7540ad81cd073a) (w 0x994002846f0ac6 0x129c1b284e6800b 0x142324017800a 0x161328125025e)))) (q (q (q (w 0x1192019c1890999 0x6ac00c83710a82 0x336183810a812f 0x4ac092801708c9) (w 0x42e00c826502aa 0x64c14281ff0589 0x1294273830b0356 0x53c22a8337066a)) (q (w 0xba402982e10aae 0x5b423780190782 0x149a029c2650916 0x19613e806504d2) (w 0x101c12782af0949 0xa1414985070522 0xb54182836f00ca 0x5b423780530032))) (q (q (w 0x101a029c2650916 0x6ac0d78455010e 0x52a032c1a704ca 0x69c03284a50522) (w 0x1840c8814a80cb 0x24402140618522 0x6413284cd00e2 0x65401281368087)) (q (w 0x44c260841f0632 0x63c0c480430386 0xe341328331028e 0xea41e88385074e) (w 0x123c00c806503fa 0x10e253846f03aa 0x7bc0ca80a500d5 0x123c2538019083e))))) (q (q (q (q (w 0x1594293406b88ca 0x1194030804300d6 0xea41b2836f06e2 0x120c03281fd09ce) (w 0x14c10c821d0042 0x5bc237859507da 0x9940b6816902c6 0xbec0ad848b0032)) (q (w 0x127418f84a28043 0x59c293404386ca 0x10e010848b0086 0x11ba029c5270915) (w 0xf542898389012e 0xc3418b84890b2a 0x43c28f830b08aa 0x42c0a9856f032e))) (q (q (w 0x2940ec82cd000a 0x9f4119846506e6 0x12942b28269083e 0xa8424785350422) (w 0x14c0e481850346 0x8424582650032 0x8617d8043094e 0x5a021c197022d)) (q (w 0x119400c81250796 0x6ec127857080a7 0x34c27b805d0aca 0x8bc2aa80a9060a) (w 0xbec13b8049009a 0x123c2a7842f0462 0x11541b8846506de 0x17613280210032)))) (q (q (q (w 0x41c02e805302b1 0xe642a7819d085e 0x6a40fc83a7071a 0x123c089840700ee) (w 0x11541b2836f03de 0xbec01082650032 0x11bc0e8837108ca 0x44c2e5810280a7)) (q (w 0x4842d881ef03da 0x994029810f06ca 0x14a2029c37105f6 0x16541038597019a) (w 0x8413b84c303c6 0xbec132805302da 0x7cc189859480c3 0x994029816d06e2))) (q (q (w 0x10a030c06105f6 0x10e19d833d06de 0xc5c1cd806582a6 0x5b42898061025a) (w 0x14e17d826500a6 0x8bc03880af0329 0xf440ba819d06f2 0xe9c1d4838d0732)) (q (w 0xc3418a817703f2 0x43c02084550086 0x640a98155020e 0x119425381d90042) (w 0xd94102846f083e 0x99402982fb06e2 0x10c11080048087 0x119400c8365094e))))))))) (q (q (q (q (q (q (q (w 0x5a002c41f06e2 0x123c0ca80a5004a 0xf441b284a706de 0x137c0fd83a9070a) (w 0x5b40b7846f07da 0x51c20f800502b6 0xbec198801904ca 0x3b2002c37108ca)) (q (w 0xaa409a8029047a 0x150c1d383b9027e 0x83c01f80c4804b 0x8c401282ab0992) (w 0xcc40a3801700ea 0xe340b781630226 0x5b42378543074e 0x5e00c815b04ca))) (q (q (w 0x8bc0a8808900b9 0x29c21780d501a6 0xe9c1c68017013e 0x56c0b6846f0a86) (w 0x119417f80210032 0x129c1b8800500a6 0x123c13282fb06ca 0x68c009401786de)) (q (w 0xc5c032810a8027 0x30417a809f025a 0xb24107827104ae 0x99400984c90596) (w 0x5c002805305f6 0xda4002c1bf09ce 0x15a40c08126802f 0x5c09140198726)))) (q (q (q (w 0x12012c00b0043 0xdb40024029800e 0x10e1b58004807f 0x149a029c3630009) (w 0x186021805d8052 0x101400b831f0805 0x5ec1c9406580c2 0x1c114850e80d7)) (q (w 0x2ac05480f0800f 0x21e039806480eb 0x14242d4829f00b1 0x21e04382ce80b3) (w 0x2260a080bb0305 0x36a04bc0bd08d1 0x133c01080dd042e 0x5bc0fb8438813f))) (q (q (w 0x7742908249067a 0x1f40d880dd0a32 0x84018809f04ae 0xf7407083d8813f) (w 0x3ac07183f28153 0x7540e540a98152 0xf2400240af814e 0x2f60f480048177)) (q (w 0x12060c1d30009 0x11e400240c58342 0x6600c8004819b 0x12003c0070009) (w 0x43c28840058112 0x5b40af84d28113 0x13411340d583ca 0xab40ec84e881b7))))) (q (q (q (q (w 0x1c28040dd814a 0x13d401180550b52 0xdf401680350b4a 0xf5c1d280490162) (w 0x20c045806501ce 0x894006402d811e 0xb411880d101d6 0xfd2016c08b011e)) (q (w 0x5407581790226 0x1d42d080fb01f2 0x13402580490af6 0x1a41df85a0802b) (w 0xf5c03282930502 0x124025804d002a 0x5601680d301ae 0x10e2016c0170401))) (q (q (w 0xb4406240358656 0xad40144075817a 0x2f617583528163 0x6c09d82ad0419) (w 0x46c27f8472818b 0x38e149843e81c3 0x386070811b08b5 0x1322049c0170125)) (q (w 0x3b6107820b0aca 0x162a03bc0770359 0x40e28982070262 0xca423a41078612) (w 0x45e0b785328217 0x42e085801708ed 0x109208dc0c10305 0x2a41fd83e301be)))) (q (q (q (w 0x48629185068153 0xdea093c10b0429 0x8f401381390002 0x2dc1bc805b001e) (w 0xf44064843b0552 0xea41c683b9070a 0x608582ad074e 0xb2a007c4cd0871)) (q (w 0x42c10440278052 0x28606380a080b7 0x3ba05bc02904c5 0x2c0e340c98016) (w 0xe601c803081df 0x11ac2308115093d 0x6a085c4a108a2 0x2541bc4129802e))) (q (q (w 0x78c0a6409583ae 0xcc2ba412b83ce 0x4b626c84388067 0x486056819b0241) (w 0x1b6146858700d9 0x4be1f580e50839 0x1e16480070599 0xb2205ac0b50051)) (q (w 0xca42d941318162 0x10d407e80f90616 0x8fc06d80f501e2 0xa3c28381bb048a) (w 0x4c418482310af6 0x1c05a82ca81b7 0xfa4072841a816b 0x93c097831f002e)))))) (q (q (q (q (q (w 0x36c0038507016a 0x2d61ae843900ca 0x30c090850b09d9 0x6cc1aa816b0092) (w 0xd7421c803f016a 0x9f416e8152816b 0x274139826906b6 0xa4402c85c5030e)) (q (w 0x3bc07f813d0286 0xd540c6816b03e6 0x173a02cc0c30366 0x13840b880d9039e) (w 0x63405a806500b2 0x48406181b306aa 0x29c1b783e680b3 0x55c09280410996))) (q (q (w 0x74418481530ada 0x81c08c81e107c2 0xbd204ec12b02ca 0x36e0c7859f0162) (w 0x8141018165029a 0x159c06f8073013a 0xedc03283090016 0x1642039c0b500b2)) (q (w 0x814101816501b6 0x4c293409d8612 0x2742db8165099e 0x2d402c83b700e6) (w 0x36420d80350027 0x5c03280b50362 0x2c41db40358186 0xc9201ac0b5006a)))) (q (q (q (w 0x4c21c80350a4e 0xd614981308027 0x1e0098293000d 0x4e037826b0501) (w 0x34c00882930171 0xa4c04d4059811e 0x35c008808f00b2 0xcbc2344011811e)) (q (w 0x3ac19783e480b3 0x134032843900b2 0x23c003804701ae 0x39420a40118022) (w 0x2a2023c15d07c6 0x6d402cc07d0186 0xb22037c011000e 0x2a401882930aca))) (q (q (w 0x1bc1168011000e 0x1ce061807c80df 0x44003806f003e 0x440038058803f) (w 0x55c08e81588023 0x159405b821a80b3 0x21400182c9056a 0xa4c00980110526)) (q (w 0x7c0018011010a 0x15c08f80228007 0x11c032401180aa 0x2ac01e806c8027) (w 0x102c219401f8526 0xb1c1498065003e 0xc00382bd0af6 0x1c1498012803f))))) (q (q (q (q (w 0x4e00380128047 0x16e2011c0230599 0x2e200fc023003e 0xa4c25f84bd00a2) (w 0x3e4075806501a2 0x1c219800d01fa 0x2fa006c57b0006 0xac01484bf0a4e)) (q (w 0x7c00680ab0b06 0x2cc03480e2801b 0x20c25e80d3005e 0x36021800d0026) (w 0x4e041829303e9 0x3e407383bd0b9d 0x1c21980fd01f6 0x138a00fc1c10006))) (q (q (w 0xc2c2d940238116 0x3ec07c831d0656 0x8c07a80f101fa 0x2b400f80490872) (w 0x19412b80030b52 0x9c128823b0a0e 0x4e00680430026 0x2b400380150041)) (q (w 0x95c0b082510a0e 0xec0084015801a 0x6d4166828f0a0e 0x4c00a80450006) (w 0x1c0394003801a 0x1c04f83c30006 0xd4018400d8006 0x1c001800d0152)))) (q (q (q (w 0x1642ba4003807e 0x692003c10f0066 0x69c035400d80e2 0xe3c1cf81f1015e) (w 0x29c0ea800d0a5a 0x5c0cc801b001b 0x4621c802500a6 0x21c00081130835)) (q (w 0x42c0ea81f10196 0xf3405380530036 0x48c0cc84370aba 0xca41988011002e) (w 0xd440ed4001865e 0x14c00b80ed04ae 0x31c0008039013e 0x400b81448003))) (q (q (w 0x113408a84868003 0x46234845d090a 0x121c0a4800d0871 0x44c20b400d88d2) (w 0xee41e8847f01ba 0xea41fe8017073a 0x1134008804f074e 0x18c24381d5001a)) (q (w 0x4063846908ba 0x36000847b00a6 0x31c0808113012d 0x60498001001a) (w 0x2003c0070871 0x5c15840018086 0x10e2000c001001b 0x1fc0024011822e))))))) (q (q (q (q (q (w 0x11fc06e8416800b 0x5619984848027 0xf4426b839f0025 0x7e144805a8027) (w 0x92c20d83910ac2 0x96c0098329046a 0xf440cf83bb012a 0x153c1c7839f09ae)) (q (w 0x8605380c700f2 0x314010805d07fd 0x5b4029801b020e 0x6642ae834d0872) (w 0xcc400b802d028a 0x8600580430126 0x3540b680c10379 0x8404980238642))) (q (q (w 0xe3c19480128043 0x33c05181450036 0xe6c2a9804104ae 0x81c10280a109da) (w 0x10c029816d020e 0x2c2b380790762 0x24c010800307fe 0x5c0cc4003802e)) (q (w 0x3ba001c0030017 0x4c243401b82da 0xc158401388f6 0xa1c00f4003802e) (w 0x860b68110803f 0x1172013c16d0205 0xdc20140138026 0x4142464029893e)))) (q (q (q (w 0x6c2015c4a10836 0x13421c40038006 0xc60878438805f 0x10e2019c04b0871) (w 0x42421c4035821a 0xee04c84388073 0x10e201ec07b0871 0x6421c40418462)) (q (w 0x11604484388033 0x10e2023c58d0871 0x9c21c401b8036 0x860108438804f) (w 0xdc024c21300ed 0x93400e8222806f 0x49c02d801f05da 0x96c11c823501ee))) (q (q (w 0xa9c2b080950552 0xfa40bf817d014a 0x1234250802b0836 0x762498437093e) (w 0xec0d1805f01f5 0x8401381730aa6 0x130c00d401f8ab2 0x77c1a6801f004e)) (q (w 0xc00b82b100a6 0x8c00640038126 0xf92001c0930006 0xd4a00dc41701d2) (w 0x62c20180290092 0x3a420d401f87fe 0x95c008402187d2 0xa5406682e68023))))) (q (q (q (q (w 0x9e01b83528047 0x5c001800109b5 0x5c00181228003 0xae02981288053) (w 0x7201bc0610125 0xf400980c50652 0x14c04983310226 0xf4400b81450016)) (q (w 0x5401383fc8027 0xffc009801f0652 0xed41dc83ad006e 0xea41d58399073a) (w 0x8040d58115074e 0x402180290056 0xd3400680170016 0xca400d400b802e))) (q (q (w 0x3ac20140138042 0x3ac1fe401587d2 0x44c00a832907ca 0x24c00881230026) (w 0xd3400580170006 0x14c0068023002e 0x3ca005c0170126 0x1c007802f0066)) (q (w 0x3240468046800f 0x1a007c31b0082 0x3c288815d0102 0xa52009c031004a) (w 0x1414d853f0492 0x404980bb0a2e 0x2c2b34001801a 0x141ae800e800b)))) (q (q (w 0xa2c05e400f8002 0x115c1ff83ad025a 0x20404883ab043e 0x1c01681f9011a) (w 0xd4400c8045034e 0x3c0708029002e 0x14049800d00a6 0xe1ae80030002)) (q (w 0x5c00880130561 0x2c00185670002 0x22001c35d0126 0xd2003c03b0072) (w 0x46c006400980ce 0x1d400380090372 0xc00080170086 0xfc1ae8093000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2404124 : (runProg 5 (evenMask 217) (s2404124,get4 s2404124 0) p2404124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h55 h57 h59 h80 h97 h103 h112 h114 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1654 u95 95) u128 128),Z3930,(R (R u1 Z18 1) u2 2)⟩,⟨Z544,(R (R Z2219 u111 111) u123 123),(R Z4110 u103 103),Z544⟩,⟨(R u82 Z907 82),(R u55 Z2704 55),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1265,(R Z3229 u128 128),Z1265,Z1265⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1795 u97 97) u103 103),Z3960,(R Z190 u66 66)⟩,⟨Z621,Z2269,Z4161,Z621⟩,⟨(R u82 Z1009 82),(R u63 (R u55 Z2811 55) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3593,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u98 Z1936 98),Z4028,Z300⟩,⟨(R Z720 u80 80),Z2380,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u82 Z1115 82),(R u125 Z2944 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1438,Z3813,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z443 65),Z2102,Z4060,(R u65 Z443 65)⟩,⟨Z783,(R (R Z2641 u119 119) u123 123),Z783,Z783⟩,⟨Z1210,(R (R Z3122 u123 123) u128 128),Z1210,Z1210⟩,⟨Z1529,Z3902,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),Z3938,(R u65 Z29 65)⟩,⟨Z550,Z2231,Z4119,Z550⟩,⟨Z948,(R u125 Z2744 125),Z948,Z948⟩,⟨(R u82 Z1316 82),Z3339,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1836 98),Z3971,(R u1 Z213 1)⟩,⟨Z645,(R (R Z2300 u47 47) u61 61),Z645,Z645⟩,⟨Z1046,(R u63 (R u55 Z2820 55) 63),Z1046,Z1046⟩,⟨Z1400,Z3615,Z1400,Z1400⟩⟩,⟨⟨Z334,(R u98 Z1948 98),Z4034,Z334⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u55 Z1133 55),Z2994,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨Z1446,Z3860,Z1446,Z1446⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2148 98),(R Z4067 u103 103),(R u65 Z450 65)⟩,⟨Z791,(R (R Z2646 u119 119) u123 123),Z791,Z791⟩,⟨Z1215,(R u127 (R u125 Z3161 125) 127),Z1215,Z1215⟩,⟨Z1541,Z3913,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3944,(R u65 Z115 65)⟩,⟨Z557,(R u112 Z2255 112),Z4132,Z557⟩,⟨Z962,Z2776,Z962,Z962⟩,⟨(R u82 Z1329 82),Z3463,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1840 98),Z3980,(R u65 Z232 65)⟩,⟨Z659,(R u112 Z2357 112),Z659,Z659⟩,⟨Z1074,Z2859,Z1074,Z1074⟩,⟨Z1421,Z3639,Z1421,Z1421⟩⟩,⟨⟨Z386,(R u112 Z2052 112),Z4045,Z386⟩,⟨Z761,(R (R Z2537 u97 97) u114 114),Z761,Z761⟩,⟨Z1161,(R Z3016 u114 114),Z1161,Z1161⟩,⟨Z1500,Z3874,Z1500,Z1500⟩⟩,⟨⟨Z512,(R u98 Z2158 98),Z4077,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2679,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1222,(R u127 (R u125 Z3165 125) 127),Z1222,Z1222⟩,⟨Z1550,Z3918,Z1550,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1780,Z3951,(R u65 Z128 65)⟩,⟨(R Z614 u80 80),Z2265,(R Z4155 u57 57),(R Z614 u80 80)⟩,⟨(R u82 Z998 82),Z2793,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1362 u31 31),Z3572,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩,⟨⟨Z275,Z1867,Z4008,Z275⟩,⟨Z704,(R u112 Z2368 112),Z704,Z704⟩,⟨(R u18 Z1095 18),(R (R Z2906 u119 119) u128 128),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1429,Z3733,Z1429,Z1429⟩⟩,⟨⟨(R Z405 u80 80),(R Z2060 u103 103),Z4049,(R Z405 u80 80)⟩,⟨Z778,Z2623,Z778,Z778⟩,⟨(R (R Z1181 u95 95) u119 119),Z3117,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1510,Z3895,Z1510,Z1510⟩⟩,⟨⟨Z531,(R (R Z2195 u47 47) u59 59),(R Z4103 u103 103),Z531⟩,⟨(R u82 Z901 82),(R Z2696 u114 114),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1234,(R (R Z3201 u61 61) u64 64),Z1234,Z1234⟩,⟨(R (R Z1629 u31 31) u64 64),Z3924,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3935,(R u65 Z25 65)⟩,⟨Z545,(R (R Z2221 u111 111) u123 123),(R (R Z4111 u57 57) u103 103),Z545⟩,⟨(R u82 Z910 82),Z2710,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1274,Z3317,Z1274,Z1274⟩⟩,⟨⟨(R Z191 u66 66),Z1824,Z3962,(R Z191 u66 66)⟩,⟨Z622,Z2273,(R Z4162 u57 57),Z622⟩,⟨(R u82 Z1011 82),(R u63 (R u55 Z2814 55) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3595,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z309,(R u98 Z1942 98),Z4029,Z309⟩,⟨(R Z721 u80 80),(R u112 Z2472 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u82 Z1119 82),(R u125 Z2955 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1443,Z3816,Z1443,Z1443⟩⟩,⟨⟨(R u65 Z446 65),(R Z2112 u97 97),Z4061,(R u65 Z446 65)⟩,⟨Z785,(R (R Z2642 u119 119) u123 123),Z785,Z785⟩,⟨Z1212,(R u127 (R u125 Z3151 125) 127),Z1212,Z1212⟩,⟨Z1538,Z3903,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1735 98),Z3939,(R u65 Z31 65)⟩,⟨Z551,Z2233,(R Z4121 u57 57),Z551⟩,⟨Z950,(R Z2749 u119 119),Z950,Z950⟩,⟨(R u82 Z1319 82),Z3452,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1837 98),Z3976,(R u65 Z221 65)⟩,⟨Z646,Z2329,Z646,Z646⟩,⟨Z1052,(R u63 (R u55 Z2821 55) 63),Z1052,Z1052⟩,⟨Z1401,Z3616,Z1401,Z1401⟩⟩,⟨⟨Z340,(R u55 Z1970 55),Z4035,Z340⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u55 Z1139 55),Z2995,(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3861,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z459,(R u98 Z2152 98),Z4074,Z459⟩,⟨Z794,Z2647,Z794,Z794⟩,⟨Z1216,(R u127 (R u125 Z3162 125) 127),Z1216,Z1216⟩,⟨Z1545,Z3914,Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z3945,(R u65 Z125 65)⟩,⟨Z559,(R u112 Z2256 112),Z4143,Z559⟩,⟨Z963,Z2781,Z963,Z963⟩,⟨(R u82 Z1331 82),Z3465,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1841 98),Z3988,(R u65 Z233 65)⟩,⟨Z669,(R u112 Z2358 112),Z669,Z669⟩,⟨(R u18 Z1082 18),Z2897,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1424,Z3654,Z1424,Z1424⟩⟩,⟨⟨Z395,(R u112 Z2054 112),Z4046,Z395⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2538 u97 97) u114 114),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3096 u59 59) u64 64),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,Z3875,Z1503,Z1503⟩⟩,⟨⟨Z518,(R u98 Z2160 98),Z4078,Z518⟩,⟨(R u82 (R u65 Z864 65) 82),Z2680,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,(R u125 Z3175 125),Z1223,Z1223⟩,⟨Z1551,Z3919,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1781,Z3956,(R u65 Z129 65)⟩,⟨(R Z616 u80 80),(R u112 Z2266 112),Z4158,(R Z616 u80 80)⟩,⟨(R u82 Z1000 82),(R Z2804 u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3574,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z277,(R (R Z1900 u97 97) u103 103),Z4010,Z277⟩,⟨Z707,(R u112 Z2369 112),Z707,Z707⟩,⟨(R u82 Z1103 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1432,Z3735,Z1432,Z1432⟩⟩,⟨⟨(R u1 Z421 1),Z2065,Z4050,(R u1 Z421 1)⟩,⟨Z779,Z2624,Z779,Z779⟩,⟨Z1182,(R (R Z3118 u123 123) u128 128),Z1182,Z1182⟩,⟨Z1516,Z3896,Z1516,Z1516⟩⟩,⟨⟨Z539,Z2200,(R Z4104 u103 103),Z539⟩,⟨(R u82 Z902 82),(R Z2697 u114 114),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1235,(R u125 Z3209 125),Z1235,Z1235⟩,⟨(R (R Z1630 u31 31) u64 64),Z3925,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3936,(R u65 Z26 65)⟩,⟨Z547,Z2223,(R Z4112 u103 103),Z547⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u125 Z2731 125),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1282,Z3325,Z1282,Z1282⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1826 98),Z3966,(R u1 Z200 1)⟩,⟨Z628,(R (R Z2297 u47 47) u61 61),(R Z4165 u57 57),Z628⟩,⟨Z1023,(R u63 (R u55 Z2815 55) 63),Z1023,Z1023⟩,⟨(R (R Z1393 u95 95) u123 123),Z3613,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z328,(R u98 Z1943 98),Z4030,Z328⟩,⟨(R Z723 u80 80),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u82 Z1120 82),(R Z2962 u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1444,Z3817,Z1444,Z1444⟩⟩,⟨⟨(R u65 Z447 65),(R Z2115 u97 97),(R Z4062 u57 57),(R u65 Z447 65)⟩,⟨Z788,(R Z2643 u119 119),Z788,Z788⟩,⟨Z1213,(R u127 (R u125 Z3152 125) 127),Z1213,Z1213⟩,⟨Z1539,(R Z3906 u103 103),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1736 98),Z3940,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z555,(R u112 Z2250 112),Z4128,Z555⟩,⟨Z960,Z2753,Z960,Z960⟩,⟨(R u82 Z1325 82),Z3460,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1838 98),Z3977,(R u65 Z225 65)⟩,⟨Z647,Z2339,Z647,Z647⟩,⟨Z1053,(R u63 (R u55 Z2823 55) 63),Z1053,Z1053⟩,⟨Z1404,Z3619,Z1404,Z1404⟩⟩,⟨⟨Z343,Z2018,(R Z4038 u103 103),Z343⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u55 Z1145 55),Z3003,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3866,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z2154 98),Z4075,(R Z509 u66 66)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2667,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1217,(R u127 (R u125 Z3163 125) 127),Z1217,Z1217⟩,⟨Z1548,(R Z3915 u57 57),Z1548,Z1548⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1751,Z3946,(R u65 Z126 65)⟩,⟨Z595,(R u112 Z2261 112),Z4153,Z595⟩,⟨Z966,Z2782,Z966,Z966⟩,⟨(R u82 Z1332 82),Z3491,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1854,(R Z3994 u103 103),(R u65 Z237 65)⟩,⟨Z694,(R u112 Z2359 112),Z694,Z694⟩,⟨(R u18 Z1083 18),Z2898,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1425,Z3716,Z1425,Z1425⟩⟩,⟨⟨(R Z401 u80 80),(R u112 Z2055 112),(R Z4047 u57 57),(R Z401 u80 80)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2539 u97 97) u114 114),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3112,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1504,Z3879,Z1504,Z1504⟩⟩,⟨⟨Z519,(R u98 Z2161 98),(R Z4079 u103 103),Z519⟩,⟨(R u82 (R u65 Z866 65) 82),Z2690,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z3177,Z1226,Z1226⟩,⟨Z1606,Z3921,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z160,Z1792,Z3957,Z160⟩,⟨(R Z617 u80 80),(R u112 Z2267 112),(R Z4159 u57 57),(R Z617 u80 80)⟩,⟨(R u82 Z1007 82),(R Z2805 u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3589,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z282,(R u34 Z1911 34),(R Z4012 u57 57),Z282⟩,⟨Z716,(R u112 Z2370 112),Z716,Z716⟩,⟨(R u82 Z1107 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1433,Z3739,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z434 65),Z2093,(R Z4053 u103 103),(R u65 Z434 65)⟩,⟨Z780,Z2630,Z780,Z780⟩,⟨Z1190,(R (R Z3119 u123 123) u128 128),Z1190,Z1190⟩,⟨Z1527,Z3897,Z1527,Z1527⟩⟩,⟨⟨Z542,(R (R Z2217 u111 111) u123 123),(R Z4108 u103 103),Z542⟩,⟨(R u82 Z903 82),(R Z2699 u114 114),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1236,(R u125 Z3210 125),Z1236,Z1236⟩,⟨(R (R Z1631 u31 31) u64 64),(R Z3928 u103 103),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3937 u57 57),(R u65 Z28 65)⟩,⟨Z548,Z2226,(R Z4113 u103 103),Z548⟩,⟨Z917,Z2733,Z917,Z917⟩,⟨Z1286,Z3337,Z1286,Z1286⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1828 98),(R Z3969 u103 103),(R u1 Z207 1)⟩,⟨Z634,(R (R Z2299 u47 47) u61 61),(R Z4166 u57 57),Z634⟩,⟨Z1038,(R u63 (R u55 Z2817 55) 63),Z1038,Z1038⟩,⟨Z1394,Z3614,Z1394,Z1394⟩⟩,⟨⟨Z331,(R u98 Z1944 98),(R Z4031 u57 57),Z331⟩,⟨Z724,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z724,Z724⟩,⟨Z1129,Z2965,Z1129,Z1129⟩,⟨Z1445,Z3854,Z1445,Z1445⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2145 98),Z4064,(R u65 Z449 65)⟩,⟨Z789,(R (R Z2645 u119 119) u123 123),Z789,Z789⟩,⟨Z1214,(R u127 (R u125 Z3154 125) 127),Z1214,Z1214⟩,⟨Z1540,Z3908,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1739 98),Z3942,(R u1 Z99 1)⟩,⟨Z556,(R u112 Z2254 112),(R Z4130 u57 57),Z556⟩,⟨Z961,Z2755,Z961,Z961⟩,⟨(R u82 Z1328 82),Z3462,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1839 98),(R Z3978 u57 57),(R u65 Z231 65)⟩,⟨Z657,(R u112 Z2356 112),Z657,Z657⟩,⟨Z1064,(R u63 (R u55 Z2826 55) 63),Z1064,Z1064⟩,⟨Z1413,Z3632,Z1413,Z1413⟩⟩,⟨⟨(R Z348 u103 103),(R u112 Z2051 112),Z4040,(R Z348 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1156,Z3004,Z1156,Z1156⟩,⟨(R u125 Z1482 125),Z3873,(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2157 98),(R Z4076 u57 57),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2678,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,(R u127 (R u125 Z3164 125) 127),Z1218,Z1218⟩,⟨Z1549,Z3917,Z1549,Z1549⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1764,(R Z3949 u103 103),(R u65 Z127 65)⟩,⟨(R Z613 u80 80),(R u112 Z2262 112),Z4154,(R Z613 u80 80)⟩,⟨(R u82 Z997 82),Z2783,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1337,Z3525,Z1337,Z1337⟩⟩,⟨⟨Z262,Z1866,Z4007,Z262⟩,⟨Z695,(R u112 Z2367 112),Z695,Z695⟩,⟨(R u18 Z1094 18),Z2904,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1427,Z3719,Z1427,Z1427⟩⟩,⟨⟨(R Z403 u80 80),(R u112 Z2057 112),Z4048,(R Z403 u80 80)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u18 Z2560 18) 34),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3113,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1509,Z3881,Z1509,Z1509⟩⟩,⟨⟨Z522,Z2170,Z4093,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),Z2691,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1228,(R (R Z3200 u61 61) u64 64),Z1228,Z1228⟩,⟨(R (R Z1628 u31 31) u64 64),Z3923,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1794 u97 97) u103 103),(R Z3958 u57 57),Z172⟩,⟨Z618,(R u112 Z2268 112),Z4160,Z618⟩,⟨(R u82 Z1008 82),(R u63 (R u55 Z2808 55) 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3591,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1932 98),(R Z4022 u103 103),(R Z296 u66 66)⟩,⟨(R Z719 u80 80),(R u112 Z2371 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u82 Z1113 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1437,Z3756,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z437 65),Z2094,Z4055,(R u65 Z437 65)⟩,⟨Z782,Z2636,Z782,Z782⟩,⟨Z1191,(R (R Z3120 u123 123) u128 128),Z1191,Z1191⟩,⟨Z1528,Z3899,Z1528,Z1528⟩⟩,⟨⟨Z543,(R Z2218 u111 111),(R Z4109 u103 103),Z543⟩,⟨(R u82 Z906 82),Z2700,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1247,Z3220,Z1247,Z1247⟩,⟨Z1643,Z3929,Z1643,Z1643⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2404124 ok2404124)
