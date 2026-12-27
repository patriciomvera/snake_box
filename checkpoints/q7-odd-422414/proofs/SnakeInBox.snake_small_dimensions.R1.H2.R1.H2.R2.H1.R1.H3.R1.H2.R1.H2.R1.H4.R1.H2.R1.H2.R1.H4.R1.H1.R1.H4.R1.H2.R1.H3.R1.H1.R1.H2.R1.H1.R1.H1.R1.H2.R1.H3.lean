import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 10469531676) (lf 548875) (lf 548875)) (lf 15637749927) (lf 7315496973) (lf 68727597867123)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 1080961229026328720) (lf 133605361361107) (lf 3482023)) (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 94300641405253634983526424) (lf 2072733) (lf 3162439)) (node (lf 88521357582479) (lf 1679561) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 12322848423038629232654) (lf 139104933028053)) (node (node (lf 97317584773257) (lf 12483076154) (lf 97317584773257) (lf 97317584773257)) (lf 133603213631667) (lf 2007253) (lf 3440927)) (node (lf 828750302635278484) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 10805829785) (lf 127008023060679) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 1006739467) (lf 12483584058) (lf 1006739467) (lf 1006739467)) (lf 7315234829) (lf 12396716465226405969936) (lf 16712106168)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 118211594469526) (lf 3244331)) (node (lf 50031738740763) (lf 68723570860061) (lf 128108608643271) (lf 3260771)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1135039063399170220) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 16644333688) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 16174948497) (lf 8658067569)) (node (node (lf 47830433718291) (lf 136353804124246) (lf 47830433718291) (lf 47830433718291)) (lf 12416639143) (lf 14698569883) (lf 3506491)) (node (lf 10478020867438799962124) (lf 102266796621982) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 127004935774343) (lf 120410416455883) (lf 1085497268139327664) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 10469810204) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 13758980237) (lf 68727329415221)) (node (node (lf 113811198697611) (lf 119858981978166) (lf 113811198697611) (lf 113811198697611)) (lf 63225610018867) (lf 133605092909203) (lf 3244301)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 6376087639) (lf 3342667)) (node (lf 1318945) (lf 1630279) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 936862535504150670) (lf 1117027414004367540)) (node (node (lf 7674638256168252850316) (lf 133053390143546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929061901273685835922) (lf 48934106587159) (lf 3178789)) (node (lf 17044376608787) (lf 12550824107) (lf 133056612294818) (lf 3539287)) (node (lf 10805813393) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3506559))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 14027448521) (lf 2072701)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3277107)) (node (lf 120407060603027) (lf 8389107757) (lf 127558852821158) (lf 3408231)) (node (lf 1417385) (lf 14027399305) (lf 62129722499121) (lf 128652524994576))) (node (node (node (lf 918828892453707914) (lf 12483674170) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702993) (lf 63227757764691) (lf 1056881)) (node (node (lf 47832447000599) (lf 128657491050586) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 1794253) (lf 3375425)) (node (lf 18144022454295) (lf 1441184869865881632) (lf 132506789404841) (lf 3375473)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 1666395641519816786) (lf 10201374744)))) (node (node (node (node (lf 89070240874630) (lf 133051376877596) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 15906480269) (lf 112434676543674628493180980)) (node (node (lf 6420178585566483398790) (lf 131953610063926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225610002451) (lf 1744981) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 133057014022256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116994424628641944) (lf 6376054815) (lf 3457359)) (node (lf 18144022437905) (lf 56630687948871) (lf 129758144512170) (lf 3219847))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 1712209) (lf 66528306077785)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 12617996333166656798742) (lf 3309861)) (node (lf 32437539397651) (lf 1548349) (lf 958565) (lf 3440987)) (node (lf 352291) (lf 1035941177416278150) (lf 132507057873101) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 14027448465) (lf 1711438235534524476)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 30239992635415) (lf 1794139) (lf 3424567)) (node (lf 120409073868947) (lf 1135011022429913244) (lf 1908841) (lf 3539303)) (node (lf 1368103) (lf 50033081294923) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 17043571204103) (lf 14631157850) (lf 17043571204103) (lf 17043571204103)) (lf 7583703057) (lf 63227757748243) (lf 3227907)) (node (node (lf 30238650327047) (lf 138553095848026) (lf 30238650327047) (lf 30238650327047)) (lf 3825655833) (lf 14698586269) (lf 3506497)) (node (lf 17044242358287) (lf 1441222253261226016) (lf 136905372803241) (lf 3359091)) (node (lf 3825541159) (lf 129207314768011) (lf 134706483716307) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 10994736873683535806474) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 26939175854093) (lf 12482797626) (lf 26939175854093) (lf 26939175854093)) (lf 92487031319405306755432466) (lf 5973385237) (lf 3490077)) (node (node (lf 48929945346069) (lf 138554706460786) (lf 48929945346069) (lf 48929945346069)) (lf 33539064422427) (lf 1859683) (lf 3162451)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 1941613) (lf 3441021))) (node (node (node (lf 756688309946753158) (lf 1425571) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 62127843418129) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 118211594469526) (lf 3227943)) (node (lf 32437673615379) (lf 8389107771) (lf 1612345848116297798) (lf 3318163)) (node (lf 1400995) (lf 7047028807) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 132505178579089) (lf 139104597409980)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146124410372118) (lf 1558297154224209946) (lf 3359035)) (node (lf 8043618172539944263826) (lf 1532063) (lf 66527500755017) (lf 3342697)) (node (lf 10846928731713944436742) (lf 58829174300683) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 43432789794823) (lf 16107552880) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 84023517546404981246148614) (lf 16241279077) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639449) (lf 2072789) (lf 3195205)) (node (lf 10551960966121102950414) (lf 680003) (lf 1117020816129196200) (lf 3506547)) (node (lf 7046897705) (lf 1679437) (lf 134156727763122) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 14027432139) (lf 66528306159701)) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026295952) (lf 133604958691475) (lf 3514795)) (node (node (lf 118207768879239) (lf 133056342933606) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 16980287645) (lf 3211591)) (node (lf 10805829783) (lf 1745097) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 9597689991) (lf 113260301500446) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 114912858300615) (lf 139104933028021)) (node (node (lf 6493974569610265067656) (lf 126456320278586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 1745045) (lf 3473695)) (node (lf 828746454143238280) (lf 1414163272302936090) (lf 133606435250403) (lf 3424599)) (node (lf 10805829777) (lf 118210990497927) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 1812062219) (lf 13825064995) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 14027448525) (lf 136905574121656)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 66526426882133) (lf 3309867)) (node (lf 50031738707987) (lf 4094074909) (lf 128108608643239) (lf 3309923)) (node (lf 1384611) (lf 15638012103) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 16912449571) (lf 95117487743115) (lf 95117487743115)) (lf 11745419407) (lf 8855378520966094717072) (lf 1056893)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 12416639127) (lf 14698504347) (lf 3522875)) (node (lf 10805813403) (lf 4094107697) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 127005875364007) (lf 129206509478091) (lf 1990771) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 1712333) (lf 68727597867093)) (node (node (lf 113810124955783) (lf 12214640694) (lf 113810124955783) (lf 113810124955783)) (lf 63225878454323) (lf 133605361344659) (lf 3244303)) (node (node (lf 118208171532423) (lf 133056611369066) (lf 118208171532423) (lf 118208171532423)) (lf 136901614182553) (lf 6376087631) (lf 3359055)) (node (lf 18144022470681) (lf 47834058006599) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 114363102478478) (lf 1135041812513849524)) (node (node (lf 7674638256168252850312) (lf 136351925076026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 47834326425623) (lf 3195173)) (node (lf 17044376608779) (lf 12550824091) (lf 827491) (lf 3178841)) (node (lf 10805780625) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 132505178595529) (lf 68727329366077)) (node (node (lf 14161436819) (lf 128656685744206) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 66526426865689) (lf 3309875)) (node (lf 120407060603019) (lf 8389107741) (lf 1044962122311188646) (lf 3424615)) (node (lf 1482921) (lf 15638012041) (lf 13577380161132188991568) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 1425475) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703085) (lf 63228026200147) (lf 3162371)) (node (node (lf 30238650327059) (lf 131956025983066) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 2072795) (lf 3408193)) (node (lf 18144022454287) (lf 1441222253529727024) (lf 136904835915977) (lf 3408241)) (node (lf 8486322021408760414342) (lf 129207314800843) (lf 1666395641519816754) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1695823) (lf 112434676557187076642734132)) (node (node (lf 7600842271574581174410) (lf 133053121708086) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 63225878437907) (lf 5973385299) (lf 3244315)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 6375989279) (lf 3490127)) (node (lf 2214846489) (lf 47834057990151) (lf 129758144315562) (lf 3375485))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 62127843434573) (lf 13872528070710125199448)) (node (node (lf 3422740499) (lf 14630469699) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 12617996332616565440534) (lf 3326245)) (node (lf 50029725442067) (lf 4094124085) (lf 1892455) (lf 3473755)) (node (lf 417827) (lf 1035945575462789254) (lf 132507057873069) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 132505178595473) (lf 1711438235534458940)) (node (node (lf 10182981059645284720658) (lf 138552290541646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828646) (lf 50033349713947) (lf 3506487)) (node (lf 120409073868939) (lf 1135011022429847708) (lf 66528037642343) (lf 3211625)) (node (lf 30239321546759) (lf 58829174317131) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 43431850270727) (lf 1425509) (lf 43431850270727) (lf 43431850270727)) (lf 11216124826914660876304) (lf 63228026183699) (lf 3260675)) (node (node (lf 47830836371463) (lf 15435874405) (lf 47830836371463) (lf 47830836371463)) (lf 8120639543) (lf 16980336845) (lf 3522881)) (node (lf 52228882915351) (lf 11806492700915523780640) (lf 132506789159081) (lf 3391859)) (node (lf 7046766631) (lf 1053962173398221003) (lf 134706483716275) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 11678236702) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 12322848423588720623686) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 113262180548666) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602945179827) (lf 7852433429) (lf 3522845)) (node (node (lf 101715631349911) (lf 138555109113976) (lf 101715631349911) (lf 101715631349911)) (lf 32439015923739) (lf 63229100089443) (lf 3277139)) (node (lf 2214830097) (lf 118211393167559) (lf 68727060930667) (lf 3473789))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702989) (lf 62127843385361) (lf 136905641238713)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 14430126230) (lf 3309863)) (node (lf 50029859659795) (lf 33539064504349) (lf 1612345848116297766) (lf 3514795)) (node (lf 1466531) (lf 5973352521) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 16241279011) (lf 13624500363) (lf 13624500363)) (lf 11879702695) (lf 16174948553) (lf 1056863)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639155) (lf 1558295504352788506) (lf 3391803)) (node (lf 8043618172539944263818) (lf 1499311) (lf 66527500754985) (lf 3359083)) (node (lf 10847144904496058220550) (lf 58829979607051) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 9961593089371192508422) (lf 16241770610) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030833297) (lf 120410953392339) (lf 3350935)) (node (node (lf 87421443301523) (lf 16643981413) (lf 87421443301523) (lf 87421443301523)) (lf 8120639541) (lf 1745053) (lf 3227973)) (node (lf 10551960965571011592206) (lf 811075) (lf 1117024664621220008) (lf 3539315)) (node (lf 89464347826477860678582280) (lf 5436448843) (lf 1099011914909499570) (lf 11678220316))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 1679563) (lf 66528306159669)) (node (node (lf 113811198713999) (lf 113261912113206) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 133605361377491) (lf 3547567)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 16980222109) (lf 3244363)) (node (lf 10805829775) (lf 1745101) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 114912858300559) (lf 136905641074869)) (node (node (lf 7674566190327676371080) (lf 128655343566906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213598867) (lf 1761367) (lf 3490079)) (node (lf 828750302635278472) (lf 1414162721943142426) (lf 128658297348258) (lf 3473751)) (node (lf 88521223381137) (lf 127007083520135) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 132505178595533) (lf 16712007864)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 48934106603545) (lf 3211569)) (node (lf 50031738707979) (lf 8389107765) (lf 128108608413863) (lf 3342691)) (node (lf 1417379) (lf 13490512009) (lf 62129722695761) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 1728595) (lf 8658034801)) (node (node (lf 30238650343447) (lf 14630559834) (lf 30238650343447) (lf 30238650343447)) (lf 12282388631) (lf 120410617757850) (lf 3277117)) (node (lf 12684894365) (lf 4094107681) (lf 136905372803303) (lf 3342701)) (node (lf 127005338427527) (lf 113813212455051) (lf 64329148555347) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 15906513101) (lf 68727597867061)) (node (node (lf 113811198697607) (lf 126456051843126) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 981902380739747986) (lf 3375377)) (node (node (lf 118209782210711) (lf 136355146301546) (lf 118209782210711) (lf 118209782210711)) (lf 833265998702641304) (lf 6376087583) (lf 3408207)) (node (lf 18144022470673) (lf 56630151028807) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 114363102445710) (lf 1135043461982617780)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 12617996333166656897094) (lf 3227941)) (node (lf 32437673631771) (lf 12550758555) (lf 860261) (lf 3359067)) (node (lf 725166411895472272) (lf 127008023044231) (lf 110016824881924623227781164) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 114912858284177) (lf 1711438235534524524)) (node (node (lf 7748434236364146507923) (lf 131955220676686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 66526426767385) (lf 3359031)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3457383)) (node (lf 1482925) (lf 1044949476249747592) (lf 13577380161132188991536) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 13825851470) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 63228026216531) (lf 3187075)) (node (node (lf 47830836371475) (lf 133055537627226) (lf 47830836371475) (lf 47830836371475)) (lf 3825655861) (lf 1794205) (lf 3440961)) (node (lf 18144022421519) (lf 1441222253529727008) (lf 136904835915945) (lf 3457393)) (node (lf 1384489) (lf 120410416439435) (lf 1666395641519685682) (lf 128653061865496)))) (node (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (lf 58827831861259) (lf 44535523139655) (lf 139104933028083)) (node (node (lf 7600842271574581174406) (lf 136351656640566) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 92484965266054652776169490) (lf 7852433491) (lf 3375389)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 1712289) (lf 3211601)) (node (lf 2214846481) (lf 56630151012359) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 3020251149) (lf 62127843434569) (lf 13872528070710125199416)) (node (node (lf 5570224147) (lf 827459) (lf 5570224147) (lf 5570224147)) (lf 3825639445) (lf 118211661586583) (lf 3162407)) (node (lf 32437539397643) (lf 4094124077) (lf 57731273482311) (lf 3490139)) (node (lf 811043) (lf 1646665) (lf 139104127639757) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 16174948557) (lf 16980549869)) (node (node (lf 86321931657363) (lf 119861129461846) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828630) (lf 1558297154224275530) (lf 3522871)) (node (lf 6862900449933387776138) (lf 1532087) (lf 62129454243913) (lf 3228009)) (node (lf 56628540153895) (lf 58829979639883) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 43432789811215) (lf 15436464230) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 47832447049751) (lf 15704342629) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 14698520733) (lf 3547567)) (node (lf 10551960966121102983190) (lf 581699) (lf 136904835670185) (lf 3424627)) (node (lf 3825606697) (lf 981897982156300426) (lf 134156727894226) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 12322848423588720623630) (lf 139104664576181)) (node (node (lf 88520417992841) (lf 117660227125306) (lf 88520417992841) (lf 88520417992841)) (lf 133603213615283) (lf 1745107) (lf 3359007)) (node (lf 101715631349897) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 2214797329) (lf 127007486189767) (lf 62129722712141) (lf 3539325))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 12396716465226540220488) (lf 16712106216)) (node (node (lf 12013707411) (lf 16241279043) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 118211594469526) (lf 3424553)) (node (lf 32437673615371) (lf 68723570860085) (lf 1612345848116068390) (lf 3162467)) (node (lf 1859747) (lf 7047094345) (lf 1080994218401956012) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 16241680498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702671) (lf 14027399313) (lf 25636634718)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3440955)) (node (lf 1286173) (lf 1499295) (lf 66528037642313) (lf 3391851)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 132506990543024) (lf 100065759117336))) (node (node (node (lf 96216999387275) (lf 16644423800) (lf 96216999387275) (lf 96216999387275)) (lf 797232803100295312) (lf 133605092925651) (lf 3416479)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 8120639529) (lf 2072781) (lf 3293509)) (node (lf 88521357615247) (lf 630857) (lf 1925227) (lf 3178869)) (node (lf 11879653543) (lf 7315497035) (lf 133605831098546) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 15906480331) (lf 68727329415253)) (node (node (lf 113810124955787) (lf 117659958689846) (lf 113810124955787) (lf 113810124955787)) (lf 32439284441139) (lf 120410953375891) (lf 3383707)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 1135026967093543068) (lf 3293515)) (node (lf 720663361889681550) (lf 14228750536) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 13355786375) (lf 119857371365406) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 114363102478534) (lf 1135043461982863572)) (node (node (lf 7674638247921714299016) (lf 131953878499386) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 48934106587207) (lf 3522847)) (node (lf 1269787) (lf 12685107379) (lf 133056343859362) (lf 3490135)) (node (lf 10805813401) (lf 127008023109831) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 66526426882121) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 127558852821190) (lf 3359079)) (node (lf 1482915) (lf 15638077641) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 12215238710) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 50033618231379) (lf 1056889)) (node (node (lf 47830836387863) (lf 126458467762266) (lf 47830836387863) (lf 47830836387863)) (lf 12282290327) (lf 1794261) (lf 3350935)) (node (lf 1302559) (lf 3825606689) (lf 132506789404873) (lf 3285391)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 64329148424243) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1941709) (lf 112434528969722038816768052)) (node (node (lf 113811198828687) (lf 128655075131446) (lf 113811198828687) (lf 113811198828687)) (lf 63225878470707) (lf 1089990970819895442) (lf 3227925)) (node (node (lf 118209782145159) (lf 138554169589866) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424628740248) (lf 6376054863) (lf 3440975)) (node (lf 2214846493) (lf 56630687899719) (lf 129758144512202) (lf 3187075))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 113813011087502) (lf 2039929)) (node (node (lf 1204243) (lf 13825065027) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 12617996333166656897046) (lf 3260709)) (node (lf 50029859676187) (lf 846779546229620890) (lf 893029) (lf 3391835)) (node (lf 319523) (lf 963883583378350214) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 16174948559) (lf 14020102025498824900668)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 31339772796951) (lf 12691900403601361141784) (lf 3408183)) (node (lf 120407194820747) (lf 139100906021037) (lf 127008761233574) (lf 3506535)) (node (lf 98967590600866) (lf 1663051) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 17043571204107) (lf 14362722390) (lf 17043571204107) (lf 17043571204107)) (lf 7583703081) (lf 50033618214931) (lf 3195139)) (node (node (lf 47832446984211) (lf 136354072559706) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 16980336853) (lf 3473729)) (node (lf 52229017165847) (lf 1441222253529661472) (lf 136905372803273) (lf 3482023)) (node (lf 3288670247) (lf 129206509461643) (lf 1666395090623021106) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 10994520700901422022666) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3391773)) (node (node (lf 31337759301653) (lf 136355683172466) (lf 31337759301653) (lf 31337759301653)) (lf 33539064487963) (lf 1704096) (lf 3244369)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 129207784521898) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 1425443) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 62127843434513) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 14430126278) (lf 3211559)) (node (lf 50031738724379) (lf 4094124061) (lf 57731273482279) (lf 3539291)) (node (lf 1368227) (lf 5973286983) (lf 139104127639725) (lf 11678122000))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 11879702699) (lf 14027432081) (lf 16980484285)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 1558297154224275482) (lf 3211577)) (node (lf 8043492070650799079562) (lf 1532079) (lf 62129454243881) (lf 3309929)) (node (lf 56628540137479) (lf 50033081278475) (lf 132506789224625) (lf 10200834072))) (node (node (node (lf 43432789794827) (lf 15704899690) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 47832446984199) (lf 16107044965) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136281) (lf 16980336797) (lf 3178821)) (node (lf 10551960966121102983182) (lf 614467) (lf 1080992019110232232) (lf 3473779)) (node (lf 7046832169) (lf 1053962173263995018) (lf 134156727894194) (lf 86871887822876)))) (node (node (node (node (lf 4764917767) (lf 102265185058846) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 12322848423588720590862) (lf 134706483601589)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 133602810945683) (lf 16443416787) (lf 3408159)) (node (lf 720660063086346376) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 10805829789) (lf 113812943986823) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 1138699) (lf 12482723875) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 12396576851988690042896) (lf 136905574121656)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 14430027926) (lf 3162411)) (node (lf 50029859659787) (lf 68723570860077) (lf 1612345298024710182) (lf 3228003)) (node (lf 368681) (lf 7047028745) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 9887797121270329483274) (lf 16643981347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11745452199) (lf 132505178546321) (lf 8658067577)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 14698569931) (lf 3473723)) (node (lf 10478020867438799962132) (lf 1433759) (lf 66528037642281) (lf 3457387)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 132506722107568) (lf 102264782405656))) (node (node (node (lf 113809185431691) (lf 16912859260) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026328744) (lf 118211795902611) (lf 3449251)) (node (node (lf 118207768879251) (lf 128658296356966) (lf 118207768879251) (lf 118207768879251)) (lf 8120639513) (lf 1679517) (lf 3342661)) (node (lf 10805829787) (lf 11953940565911115726914) (lf 59930564976683) (lf 3277173)) (node (lf 12416524455) (lf 7315529805) (lf 2007157) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eda48ec485096d 0xdec29c491f84e2 0x6d429d492186ea 0xf042154923835e) (w 0x247c2e84925885e 0x24a63d08746924f 0x1ba4495c7a10d39 0x1ba2497c175125b)) (q (w 0x5040ba49318f42 0x24d602980909267 0x1bca49bc4470855 0x24e61b886f38d0a) (w 0x1a941b886830de1 0x1e263c587888de3 0x9c41b8493b8dda 0x24fe2918546927b))) (q (q (w 0x228a4a0c5530c65 0x19724a1c8e70282 0x1e7a4a2c6870f3e 0x24a43c249478f42) (w 0x1b663d086d89293 0x70437e87390d61 0x1a043a6494b86fe 0x1e124a7c53f129b)) (q (w 0x254632e8947928e 0x8042bd49419282 0x2556014842c92a7 0xe1a4abc7a10ed1) (w 0x1a9a4acc447089a 0x1e0c3b0495b8d0a 0x16ae0e085ab0d5a 0x19724aec5f10b1d)))) (q (q (q (w 0x1a143d5495f8f52 0x203a353c6a70cba 0xcdc4034961866e 0x88c40f496386da) (w 0x40c25f49659036 0x25a60a0817692cf 0x42493c553124d 0x10b24b5c1bb054a)) (q (w 0x1e3c363496d88a2 0xa5e0e082970d52 0xdaa363c2f305a5 0xb14316496f8672) (w 0x183419e864e92e3 0xf0425f433d8cbe 0x172c4ab874692e7 0xec4222838692eb))) (q (q (w 0xaec15349778782 0x914123865892f3 0x25f636c86e892f7 0x1a3a4bfc5af0bb1) (w 0x1bea344c6890f06 0x16bc2c7468f8f06 0xdbc49681789303 0x261622785169307)) (q (w 0x424c3c56f0c79 0x1a1c3c949899092 0x26363b787109317 0x1c4a4c7c45b0a2d) (w 0x19fc36847138e76 0x1e543cb86ea8cff 0x209a4c8c36f0da3 0x52c00849938a12))))) (q (q (q (q (w 0x1e8439649958292 0x266634186e0932f 0x1a7c36dc7970db5 0x26664cc87349337) (w 0x1e4a426c84d0021 0x2194008499d932e 0x21064208010933f 0x13e44d0c449070d)) (q (w 0x269628b89a389fa 0x26824d3c3a7084d 0x1e9432e49a189d2 0x13f427c83869353) (w 0x26b64d288c49357 0x26be285850f11a9 0x5660ad800b02b1 0x238a0adc443070d))) (q (q (w 0x230a4d8c8350a22 0x20924d9c8230a22 0x26ce4d985130a1e 0x1ba4366c7a10d99) (w 0x1b4a4dbc2d7136b 0x1b4e35282d70d06 0x1a844dcc78b0e45 0x1c7e3d0871e9377)) (q (w 0x255c34e49bd8f0a 0x26fe33f86a092af 0x238241ec83d0021 0xe1a4e0c88705e6) (w 0x14fc41544f389e6 0x27163cb87949387 0x1aaa341c6830d49 0x1a960e086d70f22)))) (q (q (q (w 0x1b5e44289a5112d 0x1abc14c86750d91 0x212642481ce8ceb 0x73a4e3c6f706fd) (w 0x19ec359486590ca 0x1854320467b8382 0x272624384ba8d67 0x17da4e5c2230b25)) (q (w 0x148c2c849cd8c2a 0x19f439784d6939f 0x1c2e3d0870a8cfb 0x1cba4e8c45b1355) (w 0x275639089d38f2e 0x197c41a49d789ae 0x20d44e8882e93b3 0x2776333883293b7))) (q (q (w 0x19144efc56f1355 0x278e1cd842c93c3 0x18f24f2c66711c1 0x159446c49e78c2a) (w 0x3fc09149e991ba 0x27b6175864093d7 0x27be40d851110dd 0x10b421380550121)) (q (w 0x21b4289881a93e3 0x264e4c9882493e7 0x264c288850d11a9 0x27d623688e69327) (w 0x27de19c83371029 0x19741b789310f3d 0x202a4fcc34b1263 0x22a24fdc8a3066e)))))) (q (q (q (q (q (w 0x21fa4fec811066e 0x23ba4ffc7fb0696 0x14f2500c8330a1a 0x144c4684a038aa6) (w 0x14444704a059066 0x1bc40bc4a079066 0x23ec35283008de3 0x1a9641c80108603)) (q (w 0x20b2422c8450021 0x282e4188a098a36 0x177a15fc2bf01b5 0x11fc25d497792ee) (w 0x7a60db81e8941b 0x283e0fe82010bbd 0x17742ed83c70af1 0x1ea639d87a89423))) (q (q (w 0x1db2509c6a702f1 0x9442c94a158d02 0x1e843ad4a17848a 0x28661d5842c8eb7) (w 0xc3e18881cb061d 0x1b74188c78b0ee9 0x10bc20183f68eeb 0x1e843b84a1b885a)) (q (w 0x287e101827c943b 0x1942510c6d106d9 0x1d6c3c94a238da2 0x1b3a513c581144b) (w 0x1dc2367c7730f2e 0x41c00847719316 0x27143c3498b8216 0x28ae31a864d1453)))) (q (q (q (w 0xdb4516c97d0641 0x28c63c7866a945f 0x28ce0e080030d52 0x1dca51ac6011065) (w 0x99c2ee47738f2e 0x28e6179890c946f 0xa51aca351069 0xeca335c66d0cd6)) (q (w 0x27143b5466d8782 0x28ee30085ec8ed7 0x19b6217866d0855 0x28f617882f30fe5) (w 0xce41b6897d0645 0xbcc4334a3f8cb6 0x290e22583869483 0x149a342c6850dc5))) (q (q (w 0x1b643c94527837a 0x291e2cc864e948b 0x165a524c3eb085d 0xdc2525c05300aa) (w 0x154c31c4a4d85e6 0x29462d78590949f 0x28ba340c6810ddd 0x1db2517c65b066e)) (q (w 0xa3c2f746818d02 0x13ce27784f294a7 0x29561b689b505a9 0xc8252bc76f0ebd) (w 0x1e5c3ae4a59851e 0x296e225842c8ebb 0x176252ec685063d 0x7442a54a5f8ace))))) (q (q (q (q (w 0x29862cc85d88a97 0x1c6637b878f0e31 0x2682531c60111a5 0x299628b89a189ce) (w 0x299e045808f0d49 0x24f2534c3eb09c9 0x132431c493d8cb6 0x29b648f887894d7)) (q (w 0x194a527c65b149d 0xe6c25f4a6f8b36 0x29ce24e838694e3 0x139253aca710976) (w 0x166c2e74a77890a 0x29ee3c5874a94f3 0xe1a53ec3a7085d 0x13a41c34a7f8736))) (q (q (w 0x2a0e08484ba9503 0x109a542c08f0855 0x81c2bc4a878736 0x28da544c5d90bba) (w 0x137c25c4a378b32 0x1914162862a8973 0x139c5404a8b8c7a 0x2a3e2648636951b)) (q (w 0xa0614181c90501 0x1912141c1830a2d 0xaec1864a918aa2 0x190410585769527) (w 0x289c3294a958c7a 0x11240ad4a278cb6 0x2a5e227842682b7 0x194a3ecc7d90021)))) (q (q (q (w 0x2a6e3438a998f26 0x1a1e34387690b9d 0x1bda54ec50b10e1 0x1bde1bf80031462) (w 0x28ca518ca9d10d9 0x23ba143c287051a 0x12ea54ec8d10a16 0x70c0084a9f893a)) (q (w 0x2a8622d83868387 0x2a8e444850b1109 0x230a552c40b0a2d 0x26be4d788c50a12) (w 0x2a9e436850f10dd 0x2aa63e0850f0f7d 0x2aae46e850f1199 0x21c2556c6850641))) (q (q (w 0x1f6a557c86f0a12 0x10ba558c86705e2 0x61e043818700b2 0x17d2559c4850975) (w 0x2ade2408ab58942 0x56c55cc3eb084d 0x148c43a839110da 0x15d431e4abb8712)) (q (w 0x18f41058640957b 0xb544da8370957f 0x19d633a81c09583 0x126c20082411295) (w 0x194432982fb05fa 0x1e4c1b6815f02c2 0x1392200c6e90d2a 0x39c0ba4ac3880a))))))) (q (q (q (q (q (q (w 0x1e5c34f4ac58a22 0x19744a38636958f 0x1e8a564c601128f 0x197426a8acb93a6) (w 0xf441eb86f6959b 0xd2c0978400959f 0x1532200c667031e 0x17d2568c3c70782)) (q (w 0x26fc0bc4ad38a46 0xd2c1b64ad585aa 0x103c2df4ad78cc6 0x135454d872c95b3) (w 0x2b6e2cd85808e5b 0x2b7601383c50079 0x15942ef4adf8412 0x2b1e563872e95c3))) (q (q (w 0x2b8e0a084d91266 0x10fc1bf868f0e2d 0x11bc23386f6887f 0x14e42ab81d88d1f) (w 0x1e9c32e46f78a7e 0x1d34573c76f15cb 0x1ce435d86f715d3 0x144c07980030cee)) (q (w 0x12cc07683d70722 0x107c00c85550d1e 0x1d2c388853f0a72 0x1e9c3c5876f0e46) (w 0xf5c1c885130f4a 0x15442ef46f787a2 0xbfc1b8863904ce 0x2a8622a8aa095d7)))) (q (q (q (w 0x2bb61ea812f09b1 0x177c2ec824d15b1 0x1cd439d895e95b3 0x1d7c3b7873295df) (w 0xf543afc58709aa 0x2bce096817495e3 0x2bd63d6818d0fa5 0x1cd42f4873b0ef1)) (q (w 0x2be648f837095ef 0x2bee1f185b50b1d 0x2bf62ff82850bf1 0x21fa57fc9bf05a9) (w 0x16cc0e74b018b5e 0x2afc54a82bb1607 0x2c0443c4b058c82 0x5e2580c6650cbe))) (q (q (w 0x1522583c4af1376 0x1ea43934b098ad2 0x2c2e25887a98cba 0x1972586c6a71265) (w 0x29c3db4b0f8f46 0x1e543cb87a29623 0x1934589c65d0f2b 0x1bfe37f837e962b)) (q (w 0x1e8458bc7930c9d 0x17040f08b089633 0xb9425d41e1839e 0x1a9c0ba4b098bf2) (w 0x2c7657485389637 0x1f6a58fc8790aa6 0x12845844b21820a 0x2afc5818a949613))))) (q (q (q (q (w 0x25e43204b03853a 0x30c581cb031647 0x2c9630b85f90976 0x154c29c89490c71) (w 0x194a4a4c87510f2 0x2c7c43a4b278da2 0x1b45208ad4963f 0x113c28b842b0312)) (q (w 0x219c40d850d163e 0x25d429c4b2981ba 0x113c43c855312eb 0x2ca4043842b0862) (w 0x12dc06183890022 0x17e428c82850976 0x2c9443e84a10bea 0x21d42cc88391612))) (q (q (w 0x174c31e4b0990e2 0x109c30b8a95164b 0xce44344b298766 0x2cb640d83591657) (w 0x172c3b6cae70ed9 0x2a5c43c855315cf 0x109c2188b2910fa 0x16645848aaf0766)) (q (w 0x2c142fc4b0990ea 0x1c9a594c8390c2e 0x3d458547278e76 0x1e7c19c8a9a9617) (w 0x206c1ac865d10d2 0x19743ca86529537 0x2cbe113896a8f2b 0x25242d78a9b10fd)))) (q (q (q (w 0x17d428c8b0b1482 0x142c2cc88670942 0x252643a886d0722 0x19743cf83391631) (w 0x186c43f835510d2 0x21b428585990bfe 0xce45564b1990e2 0x197440d87ab0282)) (q (w 0x16bc43f8aad86ba 0xa141508869163e 0x2c642fa85f90a32 0x21f41c8850b1292) (w 0xec425b886f1652 0x21d44388b0910da 0x2cc60d585169633 0x172c21884370f6e))) (q (q (w 0x14e43a387a10ed2 0x18c432647478aa6 0x1e2c3c9874b0a72 0x19743cf87a50f42) (w 0x21e42d7887f1667 0x12842fa85190e8e 0x166458c84c90fb6 0x2ca443e83910a16)) (q (w 0x21b41d884b710de 0x1d1e43a88711612 0xc94584c6850f55 0x29143294b198cba) (w 0x54c43483410642 0x49c14280c70022 0x17e441c89950ff6 0x139427784a110fe)))))) (q (q (q (q (q (w 0x423a3c5990e8e 0x12ec1d880c307de 0xd6440d4995896e 0x1d1c2c48ab49653) (w 0x1b5637a86d48e8f 0x2cd632e82d50f56 0x12ea59bc3410ff5 0x21a259cc4b70062)) (q (w 0xa1459dc2a1155a 0x2abc59ec4a10bf2 0x2cfe3a388711672 0x2d06215802d084d) (w 0x197453686870f3d 0x10c4227845110f2 0x21f2343c5991682 0x17e43438949160a))) (q (q (w 0x2abc41c8b3f0942 0x1d1c4388b3910de 0x2cfe18386409293 0xe445818b3310f9) (w 0x17e428c868710da 0x166441c84a10bea 0x1d1c59c886f000e 0x2abc4a48b3d10ea)) (q (w 0x1a1e43887471672 0x21fa4a4c3551655 0x1a1e3438b039356 0x206c52080f51669) (w 0x20e4153886706b2 0x21bc5578b3b050a 0xa1459c887d10fe 0x17f430f86170c36)))) (q (q (q (w 0x21c434385890bea 0xc82343c747000e 0x139c34347478682 0x2cae0d087da8d0f) (w 0x1a1e34385231569 0x17d42fc85231609 0x1a1c580887d0c2e 0xec425b46879072)) (q (w 0x2d041d94b019672 0xc143224b05884e 0x14c59782289667 0x2cf620783869677) (w 0x3d40ba46878d0e 0x2d160d587da9687 0x1a1e343840f14e5 0x19025a3c5530a71))) (q (q (w 0x7fc3224b4985b6 0x17da5a5c56d0a92 0x77c2a44b4d85b6 0x12742464b4f8ada) (w 0x1bee37d837e96a3 0xeba5a9c76b0c99 0x2d562a385490066 0x153a5abc3ab0a9d)) (q (w 0x18f24a9c54712a6 0x27fc1b64b598aca 0xc940a08b2c96b7 0x284c40d4325863e) (w 0x21fc30a8a9496bb 0x2d862868a1296bf 0x13a40c4881b10e2 0x10ac28b806d030a))))) (q (q (q (q (w 0x2c0406e815b07c6 0x2c0a5b1c3870976 0xf8c5824b658cc2 0x2da61c3815b16cf) (w 0x2a525b5c4ff13fd 0x17143268b6d8bfe 0x10142c785190a72 0x1e7c3d087930722)) (q (w 0x19743d2878b0e96 0x1a1c43c8b6510ea 0x2dbe1ac88688f3f 0x3d4168881b064a) (w 0x15540eb868f0966 0x146410885390a7e 0xf3c1eb858f0b26 0x1d2c388879f0836))) (q (q (w 0x1e2c3b786e30e46 0x1eac3d287a70dea 0x21cc41b886b0cba 0x2a9c433838707f2) (w 0x21bc5b4886d0722 0x1a1c43c8b6516c6 0x13a4438455590ea 0x15561c385550e47)) (q (w 0x15543a5c4fd10fd 0x17fc3284555870e 0x106c28c86f68f4b 0x1dbc14287110bfa) (w 0x206c43487a7155a 0xd741aa879f0cba 0xe1c439883710d6 0xe4455385550596)))) (q (q (q (w 0x2d8c4378b6910da 0x1c8c43a887916ca 0x14e22aacb5f070e 0x50426c46f78a32) (w 0x1bf637e837e8f3f 0x20e440d898b0975 0x1c8c286865c9317 0x1d343b787a71316)) (q (w 0x14641c480530a72 0x163c2c984270856 0x154c33283e30886 0x17d24c5c87510f2) (w 0xb043164aad8a32 0x18e25afc5f50bfa 0x262c580495192a2 0x155443e83870d0e))) (q (q (w 0x21b41c88b1c9317 0x19942848b69163b 0x21d443c887d0aa6 0x15543248b5f0a32) (w 0xe1c391898b10de 0xbfc0cc836c8aab 0x15562aa8b029317 0x2cec581c6190bf1)) (q (w 0x17742b88243039e 0x164c2158b410bb2 0x158a59dc3e3088a 0x7ce29c853f03e6) (w 0xca41f482430451 0xfa62fe858f0b22 0x1dbc3d386630cb9 0xfa428c85390e9a)))))))) (q (q (q (q (q (q (q (w 0x1544580886f0722 0x142c22a85d90bba 0x1a1c41c8b3b10da 0xfa62aa838710ea) (w 0xfa43a6c4551511 0xfa62aa83870d0e 0x285c2ec8571039d 0x1964202840b057a)) (q (w 0x21fc3a686150bf2 0xe1c343883907d2 0x90c2ee43e98aaa 0xcb402b840b0452) (w 0xf9c2c988391586 0x1c6638c837e865b 0x15541f4832d10e1 0x2c8a196c687070e))) (q (q (w 0x442c9822705ca 0x12ec59c80c3132a 0x185c54a43e99072 0xca419288688aab) (w 0xdb2192c2850422 0x1cec39a499593da 0xc844cc84d88e6b 0x21a450b8137079e)) (q (w 0xc9c55f87fb039e 0x19642818331057a 0x2c8e14286171072 0x3d4097869d02e9) (w 0x684374881b0f42 0x99c0c4830d06e2 0x13ec2ee85170ff6 0x2c7443382eb089e)))) (q (q (q (w 0x2c8c16d887f0cc6 0x2afc32085510576 0x21bc557863d152a 0x21d434384d107d2) (w 0x185c2fc85f50a32 0x54c27243e9865a 0x1e8659488688d3b 0x21c2584cb090cb9)) (q (w 0xcb41f48b1d89ce 0x2c8e07a82d487d3 0x1e8259dc4a10659 0x1fea3d0c12f026e) (w 0xf3c26c87a109f6 0x1b8c39783250b26 0x1eac3d186f50f2e 0x2cec19685f90cba))) (q (q (w 0x2c2419043258d0e 0x1fec43487a10dc7 0x19642818331064e 0xcb4343832510fe) (w 0xc9659d85f9050a 0x8a41ae81cd054d 0xca402b80c702aa 0xfac278859309ca)) (q (w 0xcb41928b1c864f 0x1cbe5808aa6864b 0x1fec3d08199145d 0x21a452084fb0fb6) (w 0x12ec1ac835d0202 0x21c4557850d1036 0xa14192872f064e 0x1a1c41c8b3b0bf2))))) (q (q (q (q (w 0xc961f4887d065a 0x16442c7805b07e9 0x21d45a38878864f 0x290417f8b208f47) (w 0x197c27c887e9073 0xcb41f4887d064a 0x197456584d6864b 0xfa61c8841a865b)) (q (w 0x163c55a8405070d 0xc9634383250a46 0x1762517c3a7096d 0x1d40bb4acb8aca) (w 0x1c441c4841e9613 0x1e9c06e876f097e 0x1c4603a865d1426 0x1dbe26b87a10ff5))) (q (q (w 0x1e9e2188451124d 0x149205ec0bd057d 0x6dc0f342bf837a 0x14960de852883cf) (w 0x8b2114c1b90451 0x6e4115422d8372 0x7ae0db81ea8457 0xa9a154c1bb0551)) (q (w 0x6ec4bc42a78376 0x25e60438a668a53 0x158210cc1b10431 0x14c430845618a5a) (w 0xf7e1bb83de8c23 0x158a1eec37707b9 0x14c430945638a5a 0x183e298860e8c27)))) (q (q (q (w 0xa5214cc1b30531 0x6bc0ec42958366 0x16b629785ac83b3 0x11e22d4c52f0b51) (w 0xde423a447986f2 0x11de1bc847688eb 0x76a10bc1b1042d 0xdd41cc41db835e)) (q (w 0xe5e1ba83968733 0x147228fc1b50a3d 0x6d4290451d836a 0x24ce28689328a43) (w 0xc0214bc1b3052d 0xddc567430190be 0x1a3e1bc868e94cf 0x7824fcc66313f1))) (q (q (w 0x19dc00141e18012 0x19e633c80028cef 0xa337c66f0005 0x19cc00146718ce2) (w 0x19ce35481c08007 0x702354c6ab0381 0x1abc0e046ab8d5a 0x70635881c08d5b)) (q (w 0xdfa0fdc6bd03f5 0x1eac32e437f8df2 0x1a5e3cb86968cbb 0x1a620fdc78b03f5) (w 0x1bd434d46998e76 0x1abe3c7873c8d37 0x1ad2358c78f0e01 0x1e3c35f46b58f1e)))))) (q (q (q (q (q (w 0x19be3c8866e8d7b 0xdfa354c7910d51 0x1e0c39f437f8f22 0x1ae63c186b88d7f) (w 0x19c237ac7830ea9 0x1e0c35546718f06 0x1be63c186fa8d57 0xa37dc7670e81)) (q (w 0x1d9c35640038ece 0x1c0639c87068d5b 0x1bf233bc7390ced 0x1b9c33c46fd8e72) (w 0x6de0db80108cf3 0x420e3c1c70021 0x6e400841bd837a 0x6ee0dd80108373))) (q (q (w 0x420e2c1c50021 0x214400846e79032 0x1ce642e80108e0f 0x4239dc8590021) (w 0x2154008473d90c2 0x463da80108e7f 0x73a004c009039d 0x3c0e7400d801a)) (q (w 0x73e1bd851e801f 0x148228ec37b0a39 0x14ac0e7451f86f6 0x1476295851c839f) (w 0x25ba28fc52b0a3d 0x14445a145218cc6 0x1d562868ae28e83 0x2c2a3b3c665124d)))) (q (q (q (w 0x29cc19247838a22 0x21f43a687a28f17 0x29ec29c85510c7a 0x1a1c2fb85191352) (w 0x163a3c7c8750f16 0x1e3c2f88791880a 0x1e3e192878b0d0e 0x1e5e26384c30df9)) (q (w 0x26ac3d1c66310fd 0x21b41c8878f0f57 0x21bc2468b690196 0xe1443a8325155e) (w 0x1e84196478f8f16 0x206627f87fb0f6b 0x2146192878b08ca 0xf8c42ac9790855))) (q (q (w 0x1434436881b0886 0xc9424488510a16 0x21c43c787ab0f16 0x29ca3c5c78b09d2) (w 0x163c192878f880a 0x1e2e3c586870a46 0x1c321f4c3d507d1 0xfa4436485193a6)) (q (w 0x177a42cc431089e 0x16fc12681c90af2 0x1d1a430ca8910bb 0xb7c2944747826e) (w 0x1e2c15f85f4924f 0x2b3e1c384a112df 0x193c571c3630c69 0x28544e287850b9a))))) (q (q (q (q (w 0x2c2e5728b0f128a 0x2b3e1c3849d159d 0x2c7600680090375 0x1f6c40d81411589) (w 0x2c860c481a7033e 0x1b40c08b611035 0x110c0c483e50856 0x2a9406e80c30d4a)) (q (w 0x2cee25d8b391602 0x110c4bc84050855 0x142c286886d1036 0x2d0e06584651032) (w 0xbfc5b0c33706d9 0xafc5a185f696c7 0x25bc4388acf0f16 0x135c09b87fa92df))) (q (q (w 0xbfc56b4b4389fe 0x215642a881a96e3 0x2dce24680cb0bed 0x25ba5bac40f0bb9) (w 0x13f45af47ab8f56 0xeec4a5496f870a 0x18cc24c823503ea 0xc8c2e585cd0c6a)) (q (w 0x28543c4815f02c2 0x1e6c3cc869b0d0a 0x154c2cd86510f3a 0x1fec43c8341026e) (w 0x21cc27f840b15b2 0x21dc1fc883710d6 0xafc4b7423590fe 0xdc224cc78b159e)))) (q (q (q (w 0x16e4544496f85fe 0x15642ad894a96ef 0x251459d8aae8ab3 0xafc2fe88710f26) (w 0x194259dc78b159e 0x13fc3fd8b3b0696 0x126430a887f0bfe 0x194224ccacf0f56)) (q (w 0x1ba259bc4ff166e 0x2b5c2868b3b928a 0xd641aa8a411036 0x2de64d5887f10fa) (w 0x15e45bc823510d1 0x1fec31681cb0556 0x21c41c284ff1356 0x21d443e85ff0f16))) (q (q (w 0x2b3c55281890f56 0x119440c8870846b 0x15e6379836e8557 0x21c4155850d1651) (w 0x21b424488548557 0x2d0c2858aaf0a1a 0x21a459b8793132e 0x21c4202840b0556)) (q (w 0x1612155c87f08ca 0x185415548198632 0x12642ff8acf046a 0x16e43a642358f56) (w 0x197c332887f10f2 0x1e8a155cacf10fa 0x1b2a155c2ab0c2a 0xaac11a44998cee))))))) (q (q (q (q (q (q (w 0xce419042358f56 0x18dc4de84ae8557 0x1d3609683208d97 0xf8458247ab866e) (w 0x2b3c274823490ab 0x11545b28878846b 0x2b3e36a82d4937b 0x2ad2594c12f0e81)) (q (w 0x127c2fe4ab5893a 0x1e8426c4b378bee 0x2d0e1ea895f0e6a 0x1da45bcc2710b9d) (w 0x21e43db859b128a 0x2d0c436844f08a2 0x206a5bdc8770862 0xd640368b7d82ee))) (q (q (w 0x1d1c1e788690856 0x1a0c39a86db09b2 0x2dfe3d0895f161e 0x109c5c0c05507ed) (w 0x2dfc4364b83885a 0x2dec28b81891686 0xa1443b887110fe 0x28bc4364b7b8bf2)) (q (w 0x2dec5bfc50b155e 0x127425088710ff6 0x2dee27384f909f6 0x17642ef824d0b7d) (w 0x2b6c52b8ae4970b 0x2dea5c3c87710f2 0x2dee1c382350f16 0xdba5c4c3490cf5)))) (q (q (q (w 0x2d625c5c91f13fe 0x11f45174b8d8c2e 0x1f6c2648aea971f 0x2ab62328aac9723) (w 0x1e6c21b8a150b9d 0x68c32987b7123e 0x2dae552864916d6 0x1e4c5c9c34b0ca5)) (q (w 0x2dac40d8aed132e 0x2dae27f87fb0b36 0x13644ff85790e6d 0x21e42ee82670f42) (w 0x13fc20587fb16d6 0x6241ea8649081e 0x1e2c43b8b7b154a 0x206c35381768af3))) (q (q (w 0x1fec03681850f42 0x62420284ff0856 0xdc25b5c443154a 0x2c9c1b74b959676) (w 0x15e45b5886c972f 0x18b42fc457996f6 0x2e6628c85fc96d7 0x2e525cdc76b0c9d)) (q (w 0x24ec31c4b9d9562 0x1764133855106e2 0x19e438e4b9f8bba 0x3c00486a49743) (w 0x11942fc4ba3801a 0x15325d3c285174b 0xa5a5d4c55103a2 0x15e43a54bab85fa))))) (q (q (q (q (w 0x4bc562457996f6 0x1e562cd87948e97 0x2b625d6c87710f2 0x15e43914baf8aca) (w 0x1224260457996f6 0xe9c2168979020e 0x1434436881b0886 0x13a44388aaf0a16)) (q (w 0x130611a8b7b0af2 0x197c43c8b8d10f9 0xe1c27c887f0cc2 0x21f22bcc2350982) (w 0x21fc43c865f175e 0x8d43c589ab16ca 0x8d62608579137a 0x2512260c46d0f69))) (q (q (w 0x1e6c50a87a70e5e 0x13ec4ff86510f26 0x8d443d8601093a 0x21e41c384f910fe) (w 0xe5420f457990ea 0x11cc533407380e6 0x216442884d48e47 0x21b41ea850b08da)) (q (w 0xe2420d472f889e 0x1e6e58986508f17 0x21b428587a793fe 0x21c427d8579089e) (w 0x21ec43e860109ce 0xe1c27c887f046a 0x180427d87a68af3 0x21fc11a887b10b3)))) (q (q (q (w 0x2d6a4dec38709f2 0x18d40c4878d0de6 0x1f6c43382f70a2e 0x12ec40d8101021a) (w 0x13ec4de8aaf0a1a 0x18042738871093a 0x13e443f823510f6 0x21d443c8553070e)) (q (w 0x2d6e379836c937b 0x12ba5b2c99d09ad 0x132407384d713aa 0x1e8426b4b7b88da) (w 0x12ec41c836c9763 0x265c5d8846d10de 0x19443ce87930de6 0x21ec300849d13fe))) (q (q (w 0x1fec28b8189046a 0x21c427c887f09f6 0x15e41c3887d09ce 0x19343688ad69763) (w 0x1f6c2cc82ff1767 0x206c0c481a11512 0x26f45d8850d0a2e 0x21c427d87fb0af2)) (q (w 0x21ec43e860109ce 0xe1c27c887f046a 0x26f63d3887e8af3 0x8d443d885910f9) (w 0x21661c384f910fe 0xc9a5bfcb7f10e1 0x3a43654bb18b32 0x15e45bf88588d97)))))) (q (q (q (q (q (w 0x15e61c384e7093a 0x1cb62cd83d50e59 0x19f242cc4c10ff5 0x2cd44de8b0f0bce) (w 0x3743d082e310ce 0x1fec42c886f0976 0x127427c864105d6 0x139c43884fb0942)) (q (w 0x15e411a887b070e 0x19f45bf8a948cfb 0xe1c250849d09ce 0x1cbc43b48598af2) (w 0x2c94580832710de 0x21c424e887b089e 0x2d64293887509ce 0x1cbe1c384a1046a))) (q (q (w 0x14e426a87350e9d 0xdb24dec3d50722 0x16642ee4b7f9676 0x206c3978282976b) (w 0x19f4557850d0976 0x21c424e857910b2 0x1942141c38709ce 0x15e61a0813716ca)) (q (w 0xdce3ce86f306e5 0x15400283b30859 0x2c14397c3f70cfb 0x1d1c2f384d690b3) (w 0x24b41b64b658ca2 0x1f6c0978b7a976f 0x2dee0d181ab1036 0x19425dcc5990b1d)))) (q (q (q (w 0x18044c8c34b1322 0x1e2e3c584b69777 0x165c5dec2470b81 0x247a5e0c58f177f) (w 0x2dc43ed4bc38352 0x247c3ce81ab0de6 0x18041a58bbb0ca2 0x37425f4b718312)) (q (w 0x2f1e0ce8370978b 0x2c1a365c2f70d95 0x2f2626480e70322 0x219a5e5c6790eb1) (w 0x16bc19349499292 0x16a437e8762979b 0x2f4603a8178979f 0x158635487530ac1))) (q (q (w 0x12ec59c80c10d49 0x2f2603a8bc88ea7 0x2dfa5e9c6a71611 0x16944a54bd5866e) (w 0xfac5e04bd78b4e 0x2f6623284ba9783 0x2d925edc5ff0c81 0x1a042e84b65826e)) (q (w 0x14e25efc37117bb 0x2f741b74be18722 0x2f8e09784d697bb 0x2eea5f2caa50505) (w 0x6242ee8be784ce 0x1fec43f8b7110f2 0x103c27f89ab0816 0x2fa611a887b0506))))) (q (q (q (q (w 0x69c48f896f0fb5 0x2f243ed496f8312 0x2f260d481a70f6e 0x21f25f5c12f0659) (w 0x25ba5f2cbe517d2 0x2bdc26a496f8352 0x2fa62a885d895ef 0x2fb61c48465096d)) (q (w 0x1e441934bef89aa 0x2fbe5f7841a97e3 0x2b3223bc71908ed 0xa3c433471987aa) (w 0x12ea566c35d10d2 0x14141c34bf38202 0x119426a45058a06 0x163c1e784d497eb))) (q (q (w 0xc94291846517ef 0x2fee4e2864c97f3 0x123a5fec59b0c99 0x2ffe25f84b7018a) (w 0xc9c2938c018742 0x159c2a34c038706 0x15445304c058742 0x30061c18c0094c3)) (q (w 0x12ea603c0dd0975 0xe842a34c098306 0x303608284be9817 0xc9a607c3a1097d) (w 0x148c6024c118702 0xf0c1e085d8980b 0x17741e385da9827 0x305e08084be982b)))) (q (q (q (w 0x2fe260cc26706e1 0x2fe626885231822 0x163a608c52316bd 0xadc3084c1b8a46) (w 0x11f42fa4c1d8c72 0x30743194c1f8c36 0x308630e85f6983b 0x163a611c4650be9)) (q (w 0xf7a612c5b107ce 0xf7e20f841b008e 0x12fa204c4090149 0x30a629c8c278712) (w 0x12da37ac6f50ec1 0xe8425b47618a82 0x30441c183249857 0x30be3008bfc985b))) (q (q (w 0x17020a5c14b14ed 0x165c34382470702 0x1522618c5231836 0x14e2619c54f0786) (w 0x10141934be997d2 0x12fa61ac5231836 0xe8c1c34c37875a 0x16bc60984b69873)) (q (w 0x30f62f883269877 0xdc261fc5f10cb1 0x30fc1934c418dd2 0x1fec1a0879a987f) (w 0x21ec43e860109da 0x2f2440d4c4390fe 0xc5c3284bc9833e 0x274c4e285ed09ae))))))))) (q (q (q (q (q (q (q (q (w 0x11b44d48b0f0622 0x18044378c4310e2 0x21a443e887f10f6 0x9bc17e85209887) (w 0x145c0c4836e988b 0xe0c5508c1504ce 0x1bcc4e286530b32 0xd0411a865d161e)) (q (w 0x21fc62184ed0ff6 0xe4458f4c4790d2 0x31145eb4c4990ea 0x194c328860d0c16) (w 0x197458786f3138a 0x1fec1a08c4710f2 0x20dc435887309da 0xed4434887f10fa))) (q (q (w 0x24c2623cc43046a 0x2f2428b4c4b8672 0x256c59085169793 0x21a443785070cba) (w 0x2a8462388710702 0x2c8662182350706 0x30b45fac3cf17e9 0x7bc33d4c2d9862)) (q (w 0x170419e85cd045e 0x14f43a283270b32 0xe442a985190a3e 0x15f461688751892) (w 0x21f4209883710e6 0x178c434886f10fe 0x21c462182350702 0x274c4d48a7b188e)))) (q (q (q (w 0x2b9450a8b0f138a 0x136219ecb2110f2 0x2eb41ea859b1032 0x21a443f833d10ee) (w 0x1d744e98c4710e2 0xcf65908879161e 0x20661fa800b0919 0x2b5a2f0c5990bc1)) (q (w 0x145c0c483551482 0x13b43d34a418de6 0x21ec590c6010f4f 0x141a621c87f10fa) (w 0x310c438846d1792 0xe0443e887b10de 0x2f265f2838308b6 0x12b2623c0f314cd))) (q (q (w 0x290432e4c498722 0x21fc43e84ed0ff6 0x2f2411a845b067a 0x31364c782349483) (w 0x3a45094c4f9792 0x1edc3ed881b00ea 0x141c0d481a7033e 0xd544338c4f0312)) (q (w 0xe0c1c0833d10de 0xcf65208bc9046a 0x311a520c0e71425 0x135c25984d50276) (w 0x2c86590887e9793 0x2ec443b4c4f90f6 0x17a428c8c2f0c9a 0xe04627887108da))))) (q (q (q (q (w 0xc44437841317ca 0x21e458789c51352 0x21fc43d8601067a 0x27fc4c54bb190fa) (w 0x66c5c5498b8ff6 0x11745c5c7b70ff6 0x21e432e86f30a2e 0x13b45d88235067a)) (q (w 0x2e2c4c58b44989f 0x1bcc43e84ed189e 0x262e19e88790cba 0x30b45a2c59b10ed) (w 0x1d9c48f88750b9e 0x21f428b843108ba 0x285458789d310fe 0x2e2e11a887915ca))) (q (q (w 0x2e2a616c93f10e9 0x262c4388bb1067a 0x21f44c5850712de 0xcf443c865d0de6) (w 0x2ec411a83830702 0x173c49f8b44867b 0xf043b3891f10ea 0x8d4218845d078e)) (q (w 0xbf4137836a92df 0x1944306860b17ae 0x30b443b498b8ca6 0x107420f83d50722) (w 0xf1c1e087b700ea 0x30425a2c43108ba 0x172a5c5cc3109be 0x2ffa5d8c4330b4a)))) (q (q (q (w 0x2f92627c3830782 0x15442f04c51931e 0xdc431a864d04ce 0x2c3c3798789138a) (w 0x1f6c17f865d1352 0xe041c18507034e 0x31440c4851517ca 0x21f443f887b0c02)) (q (w 0x13fc60182828bc3 0x193443b89ff0b32 0x2c3c4e28c2f0ca2 0x180462185e110f2) (w 0x21fc43e841310f6 0x1db44b745e1867a 0x21f44c788790a2e 0x1db62f0823510fe))) (q (q (w 0x20e44b7cb3b15ad 0x121427684bb0ff6 0xcf42f0887f10fa 0xdb219ec76d0312) (w 0x284c37980e51292 0x2e1241cc2ff0cba 0x2f624a4c3810ace 0x1d441c4be581ba)) (q (w 0x67c3db87db1036 0xcf428381a9034e 0xe0c1c0887f10fa 0x1db40c485e1046a) (w 0x178623285ec867b 0x284a3b6cc4f0a2d 0x1db4437483981ba 0x13ac3fd88710982)))))) (q (q (q (q (q (w 0x21ec19e89ab0a02 0x1c46388881a8983 0x25fc19385670a4d 0x2d0c3fd476d8b5e) (w 0xcf427588710a02 0x206c17f8b2a9807 0x11b448f8beb06e2 0x1974379818916f6)) (q (w 0x38c5334b2b90fa 0x13640ba846b08e6 0x206c3ed812f09ae 0x20dc43981a30356) (w 0x9c42e84b7b8312 0x2dec3db8c43886e 0x21bc60088750aa6 0x1a0c39a8a151656))) (q (q (w 0x1db443c895f15ca 0x1fec4388c0310ee 0x14042758515076a 0x104c26089ab09fa) (w 0x130643e887b067a 0x1d9c43a4b2b989a 0xf045a18877127e 0x145c21883c708ba)) (q (w 0x21c428087fb10fa 0xcf4260823509d6 0x2cac43c8ae5142a 0x2cae5a282348ecf) (w 0x1dfc38c84670c21 0xae44bf86ad10ee 0x15440fb8a6d04d2 0x251c31c837106da)))) (q (q (q (w 0x1f6c3db84c905fe 0x20dc43981a10346 0x1e240c485e30c92 0x21f432e86f31352) (w 0x13ac43884c10a2a 0x13625a1c767067a 0x119c2378b1b188e 0x2d0c40d8beb025e)) (q (w 0x20dc4398b0f13a6 0x14043fd8189076a 0x8d43b384eb10e2 0x2dba260c33d0982) (w 0x1f6c17f836d066e 0x1fec0c4887d0342 0x1d9c32e86f30a02 0x2f9426b4b43867a))) (q (q (w 0x2d0c40d812f1636 0x1fec0c48b0f13a6 0x1d9c27588710a02 0xcf6260886f067a) (w 0x13062b783831515 0xa3c2c88211063d 0x2a6c43488670b32 0x206c596835906ba)) (q (w 0xe1a3b3cb0f0db6 0x2a2a27ac4f509e2 0x103c5de4a9b8ad6 0x8625a1c58f0b2e) (w 0x19125a2c6ab0d82 0xcc0f34b6f8406 0x2b361ac8acc977b 0x2ef62a48bbd0a8d))))) (q (q (q (q (w 0x17fc4ca4c039696 0x19141708bbc932b 0x12ca170c5491696 0x163a623c47101da) (w 0x15bc1c34c4d8b62 0x314e2b5854698a3 0x2a2a605c56b1815 0x15945ac8c558942)) (q (w 0x31662d885d898af 0x265619c89950ca1 0x1e2e1e784df0f15 0x2e8a62dc62b0c81) (w 0x16d41c34c5d8406 0x318619c836c98bf 0xba2631c33906dd 0x1a40534c65850a))) (q (q (w 0x15bc2e5887898cf 0x1a45884c698aa2 0x87c113806d00ea 0x3742ca826702f2) (w 0x21e425f85990ba2 0xf0c1e583c718d2 0x165619e85510ade 0x2c461c183c71515)) (q (w 0x21ec293876710fd 0x139c27482831536 0x194a3b3c33d10e2 0x1e4c1a589f90b92) (w 0x1c222e4c189128a 0xf7c03b80790cf2 0x27e61c88c47083e 0x3742ca8af310d1)))) (q (q (q (w 0x27e443784bf0f16 0x21e40c48bb10b92 0x130428b85510786 0x20dc4358b111516) (w 0x149c27687fb10fe 0x1c4c34189450ed2 0x21d443d895f0e4e 0x139c27482831536)) (q (w 0x1d9c2be833d10e2 0x19cc35e82168b2b 0x1d9e2a88a8a8d7b 0x21e42e4859b18d1) (w 0x2c4454584c10a2e 0x13b43fd887f10ee 0x13a414189450ed2 0x165419e887109ce))) (q (q (w 0x26a418885e88b2b 0x21c427585948b93 0x27e603a86f08b2b 0x17ba634c5510a8d) (w 0x15f4299851d159a 0x31ae1e78bb8959b 0x176a636c6210c79 0x2dbe2d7857116de)) (q (w 0x9f25f8c5af17e1 0x1cd45fb4c6f8486 0x2a2c2b2852712be 0x130414183850b62) (w 0x165443d846d067a 0xe0c1c2828297ef 0x206c3a18acc98e3 0x10d420a8bc90dfa))))))) (q (q (q (q (q (q (w 0x135441b886b10e6 0x5c20f441588da 0x2f5c335838b0966 0x172c137826b0ce6) (w 0x182405b84150ba2 0x14642f485ef0c0e 0x20dc43588730b1e 0xf3c26b804b1762)) (q (w 0xa0c207846d09aa 0x26a418887351536 0x1da44af87130e4e 0x31c45458551128a) (w 0xcf443f8bf710f2 0x299a1c5c87b0b2a 0x19342e58607086a 0x14f4058801d1772))) (q (q (w 0x21d429383910966 0x135c26a83cf0716 0x1e4c393873514f6 0x25144af89a90ed2) (w 0x2fdc54588790aa2 0x31c419e883710e6 0x165443d846d10fe 0x1056293858e8717)) (q (w 0xa0c2b285b1080a 0x15042c74acd8786 0xa0c20784051773 0x16542688bff0786) (w 0xe2c4378c711516 0x72c3154bc9867a 0x2f245fbca950aee 0x2a2c5ff83c3159a)))) (q (q (q (w 0x1654268838b10de 0x1dba1c5cc71067a 0x257c39a846d0a02 0x1dbe1c5887b0b2a) (w 0xe2c566c3c31355 0x31c42ca84d117fe 0x25fa5e4c76f10de 0x2dec57c4c739542)) (q (w 0x145c28081890ff6 0x1cd44d583b5189e 0x25144af86e90d06 0xbac43d859509a2) (w 0xcf43b7886f0c8a 0xe2c5e48c7310f2 0x1794326438b98e2 0x25145c387930e32))) (q (q (w 0x166c2ca83d510f6 0x15941c5887710f2 0x21fc638833d1516 0xe445ff886e8bcb) (w 0x16645f4876f8712 0x29ec3ae8aa10b02 0x146c4d48b0f170e 0x134443f85e510ea)) (q (w 0xe2c43b83d510f6 0x26ac2f2cc710b2a 0x1494170833d0ad6 0x16b2170c33d0716) (w 0x171411b81f30dea 0x16042c383bd07fe 0x29ec3ae841b0a72 0x257c4d48b0f0e26))))) (q (q (q (q (w 0xb8443a851b0ede 0xf5463885e50c92 0x18bc439838b10ee 0x21ec2ca84d1067a) (w 0xe2e235872285c3 0x31622cac46d1891 0x1ea42ca45e59542 0x1bd621885dc8b2b)) (q (w 0xc9619283c3096d 0x17f2391ca210ca1 0xcac153476f8916 0x1ea615d80c705b6) (w 0xe1a510c0e502e9 0xa742fc4af98816 0x308c38c4b7b8c32 0x2c025c3c877057e))) (q (q (w 0xe446164bc988ca 0x1940514be98712 0x2e8c4ff8037034a 0x28e133830b123e) (w 0x17642ef85b318b9 0x308e2dd8658923f 0x2f0e28b8bc30a0d 0x17425b9cb730be9)) (q (w 0x13444a287691786 0xf1c2a8838118e2 0x1fea5e1c2e1046a 0x624276896f92de) (w 0x21fc5e188710a2e 0x8d432082eb078e 0x141a616c33d05c2 0x25ba624c5170352)))) (q (q (q (w 0x1edc28b81890352 0x19041758c2d086e 0xb8411a83c710fe 0x30f425b496f867a) (w 0x1eda616c3810826 0x13445e184371892 0x8d41e3838118e2 0x1e9c4384bc385c2)) (q (w 0x21fc4b785ff1786 0x25be2918c0a8f4f 0x19342cc8c2d0469 0xb842ff89450f26) (w 0x6240cf87109787 0x312428b85070f6e 0xe046388bc30782 0x1e4c326859b10ee))) (q (q (w 0x1e9c31e85ff128a 0x21fc19e82e1046a 0x12cc07086768e23 0x147c3ed868f0e86) (w 0x14f429c80a30032 0x20dc43588730ba2 0xdc2051c06d076a 0x2cac59640e18312)) (q (w 0x28c2e380e10a2e 0x2fa420d841f07ae 0x2fe443a871110de 0x16642d2859b10ee) (w 0x1cd453d864d0ca2 0x1da43c987130e4e 0x25144af89a90dd2 0x21fc2f1841310e2)))))) (q (q (q (q (q (w 0xbac31e86190bfe 0xb8411a87a70c8a 0x27fc39140a3867a 0x1fec1a0886881c3) (w 0x1394276875302a6 0x2cd2388c4850f16 0x76433c82af01de 0x14fc2ab80190d56)) (q (w 0x1ae443a851f0a72 0x1c143848c310d7e 0x107c1ef83cf008e 0x1c444378be90836) (w 0x16942d3859b10ee 0x1c4c53d864d0ca2 0x25144af89a90f26 0x21ac43980a309a2))) (q (q (w 0x170c43f85e3106e 0x1914175863d0bfe 0x28e19e82e10f4e 0x145c0c481a901c1) (w 0x28c21884370f6e 0xbac31e85ff10fe 0x28e19e87a70c8a 0x191430c891f1709)) (q (w 0x21e4550856f0c7a 0x8d41c08c710146 0x1ed2051c33d05c2 0x14043fd832508ca) (w 0x185431e84eb10e2 0x386051833d05c2 0x7bc28f86af0ce5 0x14f429c83470686)))) (q (q (q (w 0x1ba453d836d06e2 0x21bc1c889451352 0x178c41b887301c2 0x21d432082eb0aa2) (w 0x1fec28b81890ad6 0x185431e83c70a02 0x28c19e82e1046a 0x13ac4388b870afa)) (q (w 0x28c30a863d0ad6 0x28e19e82e1046a 0x151a070c34116c9 0x25e45be42e1874e) (w 0xf8c1c3432580da 0x155e1238228867b 0xe2443a851b0a71 0x190235cc427134e))) (q (q (w 0x1aa436246bf8c4a 0x255425f427384e6 0x188454a46c58752 0x127c1c347098706) (w 0x20403f86a4893f 0x1c4662a863c8d4b 0xe1a3a9c26f0cf5 0xbac321478b8942)) (q (w 0x1e9e1f58b428c87 0x48a3dac9ff172d 0x1ede1d98031004e 0x20de1c1839b17fd) (w 0x109a029c0530855 0xf8c6264873873a 0x25e6300865092ab 0x1d4a595c37f0e05))))) (q (q (q (q (w 0x75429d475384d6 0x3d40bc4b2d8ab6 0x2e1e156829696cb 0x135a5e1c5410c79) (w 0xf0c2134be997b2 0x30b61f7842a97f3 0x17d2541c4891505 0x5442724c318c2e)) (q (w 0xf8c49b4c3d8916 0x290e2228a42926f 0xe1c225856f1709 0x31362258a869893) (w 0x2d9a62ac4890975 0x186448f4b678702 0x14a248fc63d0c8a 0xafc55a4c598186))) (q (q (w 0x269c5c0842c98bb 0x3d44994b81874e 0x31de1cd8b8298eb 0x101c42e4c798702) (w 0x17fc2fc485d9512 0x31f62d78c1498f7 0x2e1263fc6c90529 0xef429c4c818aa2)) (q (w 0x32161478a549907 0x28ba643c2150b0d 0x32261d384bf018a 0x322e2b6830b0c89) (w 0x206a629c39d18a5 0x49c1928177029a 0xc1c1b0432580da 0x323e1cf842c991b)))) (q (q (q (w 0x145a648c46d0959 0x21b46388c9382b6 0x325e0d48c958146 0x32661cd8489096d) (w 0x2c1e073846d160d 0x326e26a89d50965 0xcba5ceca6d1739 0x17641f7858b12d6)) (q (w 0x21ec1aa8b9d170a 0x1d544348c9b08da 0xf0c1cf886f01ce 0x10b41e783890736) (w 0x21b4638815b0856 0x21a63ed82830146 0x27c2520ca4110dd 0x1b4520839b0d8a))) (q (q (w 0x69c40d87db10d2 0x6240b18165033e 0x13b41418871192a 0x21b4638815b09fe) (w 0x21f20b1cc970146 0x21dc61786b90ece 0x2c3c53d89c50b1e 0x103c43f88791352)) (q (w 0x10144d385e30a4e 0x31c40ad81630a0e 0x10520b2c0a310da 0x31c40ad89a70bc6) (w 0x1ae220ac0a310da 0x154420a887715d2 0x101420781650bb2 0x31c40ad81630a0e)))))))) (q (q (q (q (q (q (q (w 0xc8a0b2c0a310da 0x2ee454544159332 0x21e45d68b7110fa 0x2c14213840f0bc6) (w 0x56c28384050702 0x27fc051886d18e2 0x5943fd887f192a 0x2f9c43e46b982c6)) (q (w 0x2c1435c8c570bba 0xe04207840502ca 0x56c64a81890a0e 0x1fec051886d18e2) (w 0x59643f85e302c6 0x12da35ccb2110f9 0xe6c213876789be 0x21b4638815b10d3))) (q (q (w 0x27fe27482830146 0x1e9c520c34b1759 0x178c0b187fb0a4e 0x21fc0b280a310da) (w 0x2ba454d86b895d3 0x31c427482830bc6 0x6045ae46b982ca 0x109c25c806d01ba)) (q (w 0x31c40ad839b085a 0xa0c0c480a310da 0x178c26044b989d2 0x1bcc3c48b909537) (w 0x24d43ce87990342 0x16642cb809f0c9a 0xf0c60985270bbe 0x2d04213842b073a)))) (q (q (q (w 0x178c638815b07d6 0x18ca49ac6010312 0x1e2429c85e9094e 0x146c4d48a7b0622) (w 0x252456c88750aa2 0x21f4300893510ee 0x1ae425c886f1536 0x59428b84e90506)) (q (w 0x28c4368c7102b6 0x31c4283416590fe 0x21ec11a838102c6 0x1ae64ff84b982ca) (w 0x256c2f8832509c9 0x10ac1e1865d0c7a 0xe041f58bc1084e 0x31c40ad85170312))) (q (q (w 0x28c43682350972 0x21fc520816510f6 0x2c7a192c1630ff6 0x2e2c5e085191576) (w 0x21ec25c82350702 0x28c4368c7102ca 0xc9443e86b910de 0x58c3fd887f1482)) (q (w 0x15bc48f8c48864b 0x99c3da46b98702 0xf0c60985df0b32 0x21fc638815b084e) (w 0xafc5af47b58312 0x1ed41f584df1292 0x8d40b183250d72 0x145c0b2887b0972))))) (q (q (q (q (w 0x28c4368c7102b6 0x12141cd84b682c7 0xc9632a863c82cb 0x26ac2b784b98bb2) (w 0x1b40c28b7c8d73 0x1e8426c83cf0856 0x14043fd85170312 0x28c4368c7102b6)) (q (w 0x257c4ad873502c6 0x58c27588710cba 0x58e31186408147 0x19623d0c6230c8d) (w 0x28a3dac40b0f16 0x19a443c47a38f46 0x199c43e48758146 0x21d43d180a30d72))) (q (q (w 0x28e3d1887513a2 0x2a823d1c6850645 0x182c5eb487589ce 0x4dc26b48778c1a) (w 0x247e291895290f3 0x24d631681cd0b81 0x27fe01780c5036d 0x165a520c2ff1129)) (q (w 0x2cec2904abb8a46 0x2c7e1a0865295d3 0x2f5a590c3a9097d 0x29e259dc55d0abe) (w 0x4f433c46818d02 0xd141b64b5d8272 0xadc3284b7185f6 0x19da5bec34506da)))) (q (q (q (w 0xe1a5c5c13b027e 0xdb25c8c4ff09f6 0x20f25cec33305f2 0x1e725d6c00f001a) (w 0x96c2a649399272 0x31e06385f89773 0x2eb25f3c25d0bb9 0xd7c4334bad8012)) (q (w 0x325e044842e992b 0x275e648846d13ad 0xdba64ecc951039 0x152251bc653146e) (w 0x166437a4c9f83ba 0x3286047842c8deb 0x275626e89d50959 0x165c2c8840707e9))) (q (q (w 0x2a41028adc9947 0x8040f54add814a 0x306c2918bbe83d7 0x20f44b5876e977f) (w 0xa7430c85f68edf 0x2ab65568ada994b 0x5da653c2490bb9 0x10b2654c12f0a1a)) (q (w 0x17aa655c3a90102 0x2fdc5454cad851e 0x32be355870497ef 0xb5a2e7c5990b9d) (w 0x12fa658c5e90d9e 0x2842659c4b713fe 0x2952508c1c904ea 0x295619b865b05e2)))))) (q (q (q (q (q (w 0xdc2560c2f11581 0x30c0dd4cb5936e 0x139424e8af8996f 0x17d416082a695f3) (w 0x26dc1b64cb98bfa 0x32ee24285fc936f 0x12142fa82c10bf9 0x32f415385fc997b)) (q (w 0x196c5604cbd890a 0x9c43408c629583 0x196c51e89b68d03 0x32fe0858b20936f) (w 0x32d2633c1cd18cd 0x8040f34cb585e2 0xdba660c5470a9e 0x482661c3370336))) (q (q (w 0x67449e4cc581aa 0x165c2ab858e998f 0x33261d3854e8aaf 0x10bc21583c115f1) (w 0x33361d083869997 0x17b2667c51b0bd1 0x16642c94cd1851e 0x17fc5cd85cc99a7)) (q (w 0x2e6e32286410aa2 0x2cae1ba8b2b072d 0xb4a2f6c7730bd9 0xe9c25f4cd5851e) (w 0xdec2958a3299af 0x336e19c884099b3 0xc3266ec3c3097d 0x337e3208abf0586)))) (q (q (q (w 0xae015802d0a9d 0x33861c0897318ed 0x193a669c21119a5 0xe7c52d4a299452) (w 0x2e141e1842c94b7 0x15942a44ce38896 0x196c0748cb499cb 0x13ec0ad4ce7833a)) (q (w 0x10f2675c51719d3 0x23c21bfc37f0e2a 0x26aa21ec8ed0c02 0xa3c52a4715873a) (w 0x33b628d88e894ab 0xeca535c65b14d5 0x12843204cef8786 0xdc449d8a4e99e3))) (q (q (w 0x24ee32d82ff0992 0x2abe4c9835f155d 0x34609980d102bd 0x1762099c51b0bd5) (w 0xd3c32c4cf38ade 0x14a415d8b1d0b6e 0x17d40658641157e 0x165a67ac6150bee)) (q (w 0x28a67bc591080e 0x10dc2e84cf993e6 0x12be07a84ae99f7 0x226c411812d1005) (w 0x20bc096880e99fb 0x16cc2c84cff914e 0x16441ab86869a03 0xaec58e8529043e))))) (q (q (q (q (w 0x17d40658abf0c82 0x3d456a46878bee 0xd641ab8cf895ab 0x32c2948b731782) (w 0x2452681c5f70bea 0x46c28b4d058cd2 0x340c1e38cdd061a 0x33d467b86870706)) (q (w 0x2c74294821f1a02 0x18f455f86410576 0x1a1e2fb85f50196 0x297619c8a5d0cb9) (w 0x340e10b86770d85 0x341e00680090e71 0x3c00680091081 0x342e24e848e9a13))) (q (q (w 0x3437344e189c2 0x29ba686c00f0012 0xdce1a5819b06e6 0x16fa514ca290c69) (w 0x16fe2ed85df081a 0x153a687c03b023d 0x148c2a44d118a46 0x18a625086289a27)) (q (w 0x1642508c5bb1421 0x177a68ac21d0b6e 0x16bc2ed4d179542 0x346e1ea841a9a33) (w 0xc3268ec3d50839 0x11fc1c34d1f957e 0x298e53188ce88ff 0x1f32690c6011215)))) (q (q (q (w 0x141a691c7d10c02 0x185432c4d25954a 0x34a628d888c9a4f 0x34ae1eb83d10d1d) (w 0x328a2dec40f0b79 0x88c2cb4ca38446 0x2e962ff8ba49a5b 0x34be1c083830a0d)) (q (w 0x4422dec5bd0cb1 0xe1a698c4bb1672 0x343222bc45708ba 0x8746804d33848e) (w 0x34de330864c9a6b 0x149a69cc5530b99 0xdc08f45f38be6 0xe0c55089489a77))) (q (q (w 0x34f62b285da9293 0x18f2653c5bb194d 0x80c3234d3f8c46 0x15c42ec85df0caa) (w 0x276e2e1864913b6 0x34fa6a0c5af0cb1 0x276e4ed8d0d13be 0xe1a69fc3d509b1)) (q (w 0x87440d4d4388be 0x2ffc00383b09a8b 0x166c57343b1891e 0x2d242fb4ae78cc2) (w 0x1a1a6a3c5890d0e 0x155a5a6c523169a 0x77c0ee82a70016 0x18645978d0d1a93))))))) (q (q (q (q (q (q (w 0x352e29185f50bfa 0x34346a6c1dd1035 0x15b46a685489a9f 0x103c60d4d4d9a1a) (w 0x89440d4d5187c6 0x15226aac5971aa7 0x2cbc68685691a92 0x306c2cb8bbf048e)) (q (w 0x2ad41c34d498a46 0x148c1ce8d511aaf 0x356625d83ae9aa3 0x343411481dd1866) (w 0x356e02d8d510a46 0x8745de83c31ab1 0xa8c0618d5b0392 0x148c00380cb053e))) (q (q (w 0xd6c1144d599aa2 0x162c61a4d5b8392 0x35146864d5d9aa2 0x187c1538d5b1a8b) (w 0xf9c1c384810bea 0x356437383a51aba 0x25926acc05b0a46 0x12324b2cd590626)) (q (w 0x1b9a6acc3af000e 0x35626adc3ad0912 0x1b9a6aec38707ce 0xe041d283270916) (w 0x17f459b8d5b1aba 0x148c2c5805b12ca 0xfc437349659aa2 0x206640c8d5f8916)))) (q (q (q (w 0x2d7c16085b71a9d 0x30cc40c85f50bfa 0x35441c183a1074a 0x148c4b28cf70b22) (w 0x148c67b8d569a9f 0x35224b2c9651a9e 0x11f460f85f50c3e 0x35262918385166e)) (q (w 0x353e29189651aa9 0x356c6a48c5f16bd 0x259460d8523075a 0x35642da8b5e98bf) (w 0x2ad26a4c523070e 0x317c6a48d558a46 0x259460d8d511a9e 0x187c30d81e09a93))) (q (q (w 0x7861c284810bea 0x1c1426184c70df1 0x1c2c38f83df095a 0x1ec421b85cb0ed2) (w 0x19941038465014e 0x16d4417857b16be 0xfe46128411081a 0xac01381e1070e)) (q (w 0x26cc5aa83af0aa2 0x15f44148821104a 0x20cc6a888230712 0x165c60d82470b32) (w 0x3524268852312ca 0x29dc02b8c5e8057 0x25942cb8d490056 0x19545af402b8a46))))) (q (q (q (q (w 0x1b2a0f0c48b0bea 0x2fc09187d50992 0xa942fe846513fe 0x77c0ee881d0aae) (w 0x20bc686866503fe 0x306c12385af0c3a 0x7762ff85230b2e 0x20740f183550aad)) (q (w 0x48c3ea84c90d96 0x197c23289ff017e 0x77441a8b5f12e2 0x1b9c0f08b730bfe) (w 0x30cc41289b31a9e 0xe0c1d083a5078a 0x20cc4b28c1b0056 0x3532015cd510a46))) (q (q (w 0x206460d8597048e 0x35442918381074a 0x2fe01586190c2e 0x33dc60d856d1a65) (w 0x2fc1c38d5d16aa 0x185c6a885231ab6 0x352a05fc02b0c32 0x34342b685490066)) (q (w 0xac2918c1b048e 0xcc15186e683bb 0x7720f0c549177a 0x185c1c38cf7080a) (w 0x776291802b0c32 0x25142cc87930c99 0x87441785910cc2 0x148c0e481e11a6a)))) (q (q (q (w 0x15ac1d089b31a9a 0x186405f85fd03ba 0xac6a885230bfe 0xa6c34340bf906a) (w 0x78629181dd8bee 0x17dc0658b49054d 0x1a1a1d2c5230bea 0x17dc0f083a50542)) (q (w 0x2fe0158523017e 0x34342db897b139d 0x33d42fb829b169e 0x165a0f0c5230c2a) (w 0x2fc11085911a8e 0xe96291802b03c2 0xe1c61981e31035 0x88467b83a50c2e))) (q (q (w 0x2fc14d8b4f1a1a 0xe96291802b03c2 0x15ac1d7c3571805 0xa9c5978cf7070e) (w 0x1429186170c32 0xac0f080bf0016 0x148c1d28687074a 0xe8440c43a58056)) (q (w 0x35442cb8cf7070e 0xac0f080bf000a 0x148c1d28b370bfa 0xac0f080bf1aa6) (w 0x16c42b383868057 0x15ec1c08bbe817f 0x18641d2c61d017e 0x343414d85f7166e)))))) (q (q (q (q (w 0x8941108c1b1982 0x153c100800500b6 0xa6e015893f0a46 0x8a406581e50dcd) (w 0x186465285f50bee 0x1b9c0f28228881b 0x17d42fb80cb053a 0xa7430f83a4853b)) (q (w 0x91c2c58d0d081a 0x24fc291854f0402 0x8a21d2c29b0056 0x18d2256c1e306aa) (w 0x1354398878905e6 0x357c24488271326 0x207440d81e50dce 0x20d4232865f095a))) (q (q (w 0x17fc30f861d16be 0x734206829d1066 0x24fc2a885230a9e 0x306c1e7829b0056) (w 0x153c1008d45074a 0xa6e015893f0a46 0x1ec214ec7810c21 0x172c1338437014e)) (q (w 0x142c4a287690b9a 0xfbc02788271046 0x7943738d5f1496 0xf2c30e85f51036) (w 0x15ec6868665078e 0x16bc2db8833105e 0x153c100855103c2 0x16642cb802b127e)))) (q (q (w 0x13e291829b0b22 0x7340f18357054d 0x18b42fb81e19036 0x153c100857b0706) (w 0x17040e6802b127e 0xa6c2c8804f19ee 0x78459b41e38a46 0x17040f1856b070e)) (w 0x1644015854f127e 0x13c291829b19ee 0x9f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,8966176092742223118366),(39,73451099037217019577647134),(41,936862535503929483),(57,100949106390483070995275783),(81,1425502),(94,116560246309013),(95,8892398125847945208020),(99,1099011913835307155),(104,85837090770293658317168659),(112,63145348290971402350547985950191345693),(153,13651113095330943262770),(165,8966104026352293486731),(172,981886983952629915),(173,14228791503),(177,139104932528309),(178,1094495120404373705),(195,7637843847213575487627),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(231,194621209362531),(236,1324087979945549830),(237,1324114368224616454),(238,9187577560622870315189),(243,819750800968704134),(244,1035923583082487942),(245,1049465169229701254),(249,7302553858654636807934968194465862),(253,127243279689435022388150280),(267,1342104577746755594),(268,1342130966025822218),(276,837765199746654346),(277,1053937981860438154),(278,1053944578930204810),(282,16309092526),(313,277328793864097631546246447120),(320,131953275027600),(321,112163609231488),(323,16616688732438838669006218255830958086),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,11289920815357093109778),(333,8966176092740344070174),(334,15053101674829869383732),(339,837769598330101906),(340,1089973376620322962),(341,1414199006430904346),(351,15705358563),(368,1044962122311327951),(384,614054529363309102598229131288),(391,136351858475160),(392,3449203),(402,139104932962536),(403,8707921672962785788108),(406,576512435457507354),(414,1058462474557808840),(441,316950433158366384143919718417),(447,277328795044833386145847509058),(453,2332724719933924086383570313297926),(459,12027664488512367419398),(460,12027736546106405347334),(471,9187523510829667803318),(472,599232500292500700848365093064),(494,12175256455500821782538),(495,6775141880085588885621298107613254),(500,826976288808761382545797021775),(512,68457777383735339923533166140278956061),(516,62871706699349633019265160),(522,1562782060006162458),(542,9298249004114326233178),(543,247613398288011824690650169360),(555,14228791441),(570,12470404365078758055954),(571,2312442308819152052944432278290450),(572,12470512453668838203410),(575,968389932053233811),(588,11326598117525976858630),(591,134704336044232),(599,103366625961301253300871199),(604,1139547611097530576),(608,1135044011537342665),(624,133055068201106),(633,16980336840),(634,14698479773),(642,16980181149),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(658,16242262243),(659,16242229475),(660,837771247731761298),(677,1044962122311188519),(682,9187573055373639852232),(683,8670987639222433071242),(684,20106703344301110340738612848971055138),(688,2271889873848535090615370251567138),(689,13282196226605859799080),(700,316950433268988321034756644893),(714,316947410474823938545774420047),(724,13429734148749316948012),(725,2515288693821595256373964144181282),(726,13429788193594314162220),(734,9335151511563211866284),(735,9298244509318241452204),(740,4722888963654916227154),(743,13577871061738244931632),(752,1666447868389384242),(754,1085496718383546573),(758,1878064824006098994),(761,134705611301043),(775,13724918087124272185396),(776,13724936101522781667380),(777,13724936103172250435636),(788,136355885498548),(801,136905574121529),(814,28992077918),(821,14351864145614343323654),(822,8486466158039661658246),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,69521130771167260804972683),(831,3449143),(832,316950433158366397338797473809),(833,3514655),(834,3547451),(835,9187577560622870315190),(836,2269453),(839,2028466291749516060052333485178886),(843,3416349),(844,3514653),(845,3547421),(846,986403780672577675),(850,932340790176391311),(851,19261292638),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,3187043),(856,3187015),(857,139104933011640),(858,3186983),(860,139104932995280),(862,247605539200120032794440384522),(863,136903493353653),(866,118211460325511),(867,1396182408629731366),(870,3383607),(871,3039543),(872,3121473),(873,1292563883072208918),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(881,4722789854223926706202),(883,711649014735487006),(888,316941061880069820791631560718),(889,3547457),(890,132502963200081),(891,1612413468148555846),(892,14647165200672710262850),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3318091),(899,1035908187906162790),(900,1139547611030405333),(904,138555177189608),(905,3514703),(906,139103724757191),(908,4722848419712927940687),(911,3383639),(913,4722929496598767927328),(915,3514711),(918,2596457948433337590067419230625852),(919,4746653365566915466453483746058440),(922,3514715),(924,1089951383434608754),(925,1080944184179867760),(926,1116972981198831736),(927,1053922586415644778),(928,10551929453568162258970),(931,11585118278274758623261),(933,86441553801698162977775641),(934,11584825526706189361181),(937,15089945614031377539106),(938,3357640720225304567830),(941,3383659),(942,3416427),(943,32342381659918175750930474),(944,1049465722005807314),(947,120410953310406),(949,3121521),(950,5132048865549338324706838818947273),(951,601707171482019217629267410998),(952,3121523),(953,3416435),(954,3039547),(961,4722762847470307696671),(964,3449209),(965,16443343048),(967,14161633480),(968,129758144512205),(970,4722929494952654913596),(971,122408203798455938494070850),(973,576529479565557820),(975,12765570287404728147999),(976,1139547610493157557),(977,1950091627960025114),(978,1711502557166149692),(979,9298240006267967594703),(980,12416606363),(981,1414162721943052317),(986,1139540462124204220),(987,69521130735134064464044180),(1004,684627416971264024),(1051,1089990971021189321),(1052,5571493222691782254606),(1054,819735405792378934),(1056,837749804301860922),(1058,927821796849270862),(1060,963869287847886934),(1062,981864992377716826),(1064,2842959),(1066,69521315265630145689002184),(1068,579425459663930110651060027592),(1070,623996742093032377856596467912),(1072,623996742093032377856596476104),(1074,1135006073687965820),(1076,986406529854464201),(1081,1040445877025063113),(1082,16175030481),(1083,20771641895413477735266988153133924386),(1084,12765570287405265018909),(1166,133605361377478),(1167,74962367014719950362837190),(1168,196819561537603),(1169,196819561537571),(1170,113813011112078),(1171,837771247530205330),(1172,3383655),(1173,3383583),(1174,2629919),(1175,11843233051280771596310),(1176,576512433376854048),(1177,10551947470165694996502),(1178,76171477324296063951732940),(1179,1058459725644046478),(1180,1715941830530826272),(1181,299615645461923308780518637593),(1182,11806425166162566578193),(1183,1094503917638443206),(1184,38690090862213657397018712),(1185,8486484160886587252763),(1186,27717009502),(1187,4722911482202540408888),(1188,1135039612953878729),(1189,2028448957264014187371642338213922),(1190,3481959),(1191,1914086473058533414),(1192,4722911475605470642232),(1193,9150666051479267770566),(1194,1085496717980852429),(1195,3023135),(1196,116562259992721),(1197,3547423),(1198,9039999100585275711690),(1199,28723642462),(1200,1080949679992578107),(1201,792347517355773034457127649312),(1203,118210788794503),(1204,86441664500191847218667534),(1205,1094477525801844870),(1206,113812742217870),(1207,9187573052624927908041),(1208,1135043461982617785),(1209,118211527385238),(1210,316946806196426614562297086022),(1211,72846340956976084891861126),(1212,14020102025499160502332),(1213,139104596893867),(1214,2629947),(1215,1139543212648366288),(1216,1139543212648317130),(1217,316941062027643773381307973646),(1218,16174932128),(1219,136905574195401),(1220,963850593868234838),(1221,517282369436115811950656172815412319715362),(1222,3481935),(1223,16174882976),(1224,4722929496597962424349),(1225,119861130018911),(1226,114859759901063630058643488),(1227,3383643),(1228,2842939),(1229,2580767),(1230,3121499),(1231,1134987379708313724),(1232,14698553551),(1233,16980254927),(1234,16980238496),(1235,1040449725382910154),(1236,28186771550),(1237,2072776),(1238,1139530563230318670),(1239,119861130412127),(1240,1135024764445753439),(1241,117661569892447),(1242,2629943),(1243,614064202171845592480181649430),(1244,3449175),(1245,2810143),(1246,2170475350252355934763081817276495),(1247,2547999),(1248,1117010367546572857),(1249,108207347069405839422177310),(1250,3416445),(1251,14315123807345938333762),(1252,120410952876179),(1253,1062978718233223343),(1254,1139547611231699122),(1255,1094504467595583658),(1256,16980517073),(1257,3416411),(1258,232760233695066539720165605402),(1259,34760085711682396609888282),(1260,1134993976173994014),(1261,9335174030106943537182),(1262,136350046101534),(1263,139104932995305),(1264,139104932995256),(1265,968388282987126926),(1266,136353804197974),(1267,139104933011688),(1268,9187528005075795230806),(1269,7932928698149116207240),(1270,16712106041),(1271,117659422408799),(1272,62871780463815627174445190),(1273,113261375897695),(1274,8486484121853924925523),(1275,138548934582331),(1276,2596381185873150654672487250575377),(1277,1035930179346415677),(1278,1089973374874959933),(1279,116009685147786),(1280,1117012564959494239),(1281,13208413754460270542886),(1282,1117005967889727583),(1283,1117010365936238687),(1284,8633787858466026315806),(1285,8929278060856559296542),(1286,118211795402899),(1287,132505111175335),(1288,9335169526511208620205),(1289,4722789838828884639758),(1290,3481969),(1291,129206173802669),(1292,1040445877024571527),(1293,8634058125027579117706),(1294,3383667),(1295,833263249520951440),(1296,86441664338047417159204889),(1297,1445725857519665212),(1298,3121515),(1299,37782916841616125547069500),(1300,316950433453554850310979551288),(1301,38690238458685894813351992),(1302,1445688469694595098),(1303,127008023134415),(1304,119860593279071),(1305,2028404384168011861222355525255174),(1306,9298275992726473170974),(1307,940931152814725641884941123616),(1308,1117021357562339383),(1309,13651153631026661179442),(1310,136349642858551),(1311,37782437010074333683646490),(1312,1116992766971658265),(1313,132505379938511),(1314,3121467),(1315,14020592919508079771708),(1316,1058466322848465038),(1318,11806492734450561318944),(1319,113643491664804369251631160),(1320,1139543212648317098),(1321,13651108582383788974135),(1322,284754923200816826941062717462),(1323,3481963),(1324,11585073225236054728730),(1325,1085481323139809415),(1326,4722929484504072863786),(1327,1085497268072218825),(1328,132505110683753),(1329,9298248997517256466510),(1330,14698537120),(1331,2028466290842674116885172300431366),(1332,1058466323049865370),(1333,113643491624267574021652505),(1334,131953073455153),(1335,14020102025498623565884),(1336,118211393167510),(1337,14161641672),(1338,118211393192086),(1339,1094495120404332698),(1340,111225898334040836727767088),(1341,3449191),(1342,1040449725315760270),(1343,968390482010407111),(1344,14698578120),(1345,133605092679827),(1346,936862535503962271),(1347,968388282987135177),(1348,9150670557827942711496),(1349,1135044011537268948),(1350,1794248),(1351,113643749955257344492765209),(1352,16711614569),(1353,833265998635532440),(1354,1121530463741853896),(1355,132505044336838),(1356,1855553423610314812),(1357,1135044011469906035),(1358,1117012568180719711),(1359,14430150806),(1360,16174973137),(1361,981897980679020598),(1362,1679520),(1363,117661570023519),(1364,963883579619401744),(1365,1080981572138434655),(1366,896342341883292443312474710090),(1367,14631485535),(1368,100067236315193),(1369,133605361377430),(1370,16309305557),(1371,133605831172309),(1372,1058466322915647686),(1373,1094503917571096746),(1374,136905573867689),(1375,16712106153),(1376,28714017582901922745229334),(1377,120410617782426),(1378,10551929440923711389721),(1379,2842911),(1380,38690238458685344117882936),(1381,1121528814205984976),(1382,16980451527),(1383,1950089428668399638),(1384,127007620407462),(1385,1099011915513651410),(1386,232759023588511171590498803726),(1387,1441220603993653277),(1388,1135039612953886928),(1389,13356005721448725102666),(1390,62871485144761566481203340),(1391,109413823348873),(1392,1121528813870252208),(1393,113643749955257345633656881),(1394,28455207006),(1395,4612194984016132948048),(1396,4722929484504072912944),(1397,7626978365443625776623451535310873),(1398,104576031423285595509874717),(1399,23287824478),(1400,32342381659918175750971434),(1401,86441664356061815668711446),(1402,5756068777307792465944),(1403,35063091961365645899743306),(1404,986403230916870298),(1405,1139539913509298381),(1406,133604756594739),(1407,1292563883072307222),(1408,1035946125889749192),(1409,1121529911972372658),(1410,8486466158589753508040),(1411,2332709864653637165266163386753038),(1412,86441664446133808216096785),(1413,316950433453554853060027416670),(1414,38689094625413994817773590),(1415,27918336094),(1416,1135044011537080521),(1417,25569525854),(1418,576529479565672542),(1419,15200693646216236204092),(1420,4722789853673566847002),(1421,4722789838828884672534),(1422,810746350761476242),(1423,14020102025498287628317),(1424,118211392749703),(1425,11437373169657520209951),(1426,1121530463809020113),(1427,1445725857519599676),(1428,86441553801710807428620317),(1429,247614002861602096447494873094),(1430,13208413748962376736809),(1432,13959897233),(1433,136904768413865),(1434,4722789852024635015190),(1435,133605831123122),(1436,14430126215),(1437,20771641885508748347590385332159676450),(1438,15906537672),(1439,136905573720217),(1440,114363102478471),(1441,1135039063265132746),(1442,262473513392650549699564290058),(1443,13208413754460270772294),(1445,136904701657257),(1446,9187577560622870356153),(1448,119861130453138),(1449,1661898639633449068),(1450,8560329705974331457736),(1451,1040455772629418119),(1452,136905574195431),(1453,1950129011422593056),(1454,123615100291544634567647238),(1455,9298276039463033012434),(1456,11806492700365767835677),(1457,96718788480621196274278425),(1458,86441664482175249685929998),(1459,8671005660219488985293),(1460,8671005660219757420744),(1461,76171477315273469722001586),(1462,1121528264047263861),(1463,1139547611097555113),(1464,11806492736654013800480),(1465,9003105606939157643476),(1466,132505111470256),(1467,76473708761179823231574216),(1468,13577380161132188794897),(1469,1121529911972421813),(1470,14020966718277151006752),(1471,576512433376919584),(1472,70730683825120790760251596),(1473,8634058125577939419334),(1474,9298244509318241714380),(1475,282280554205729115229634494482),(1476,123617277192007761833295906),(1477,122407096840658888262115334),(1478,1121529914053157077),(1479,1094501717474189519),(1480,1638557),(1481,1711438235534458909),(1482,576512433108418592),(1483,4722929492200721350688),(1484,133604757094499),(1485,616549754874751144794522091568),(1486,11806492700365566509081),(1487,596758433233332617564521955360),(1488,12507189738243388162054),(1489,98967724851368),(1490,133602609111123),(1491,134156726722611),(1492,127006881423399),(1493,2454453842596057850413397265711122),(1494,819754099772031030),(1495,9298280541963685781712),(1496,111225898334040836526432333),(1497,38690238436163495139737629),(1498,132505111232621),(1499,1292603465826500640),(1500,1044962120431968431),(1501,38690238458685341030416413),(1502,8560329705972183711912),(1503,76171292834334579537576138),(1504,76171182131347190535807180),(1505,1121530463137849543),(1506,14430027799),(1507,11806492698715963465745),(1508,1035946125621264467),(1509,13318846477486608433158),(1510,76473450479738995181469900),(1511,2271899778577775247328590166507564),(1512,86441664446133808216064017),(1513,38689094571355955815202833),(1514,4722789853673969418269),(1515,20771479616325677961960456857401491490),(1516,14429634643),(1517,16711614581),(1518,38689795660247137687830560),(1519,38689795660247137419395104),(1520,13208337187768711700559),(1521,12765570287405264789533),(1522,14429085719),(1523,1085497266528444559),(1524,12766115255396575436826),(1525,4722789871267900284957),(1526,14429085767),(1527,856755460423944311859510370378),(1528,9335137998015014060238),(1529,118211594150041),(1530,1558361483170791515),(1531,76171514204273412018962632),(1532,1049453076279804105),(1533,1878071421747232876),(1534,14020102025498824941675),(1535,1089990971021230278),(1536,1089998118048161993),(1538,8966203116541158547657),(1539,14430126103),(1540,118211594166431),(1541,1121523315976626377),(1542,118210789040281),(1543,127008023060630),(1544,76171477315286115515269330),(1545,132506990485703),(1546,132506990485680),(1547,118210788843673),(1548,1441249196128010272),(1549,1094504467595583690),(1550,7627107077052457967525339046019156),(1551,1139544311555875029),(1552,1139544311555596466),(1553,1139544862318100653),(1554,1085496717980950733),(1555,14429634631),(1556,13208837113166275862626),(1557,127008023134409),(1558,1058460275534053515),(1559,114852675792889122835538027),(1560,1121529913046376658),(1561,127008761258150),(1562,8966180598543021719758),(1563,127008022642823),(1564,968390481809039495),(1565,9335137998014275797193),(1566,1094495119531794579),(1567,5132051339918259620950751416254652),(1568,1855553418979311648),(1569,13577380161131920351249),(1570,11806479223655571611689),(1571,103367400751573946060759059),(1572,76171514199766512648708300),(1573,4722929484504072847392),(1574,1085485721589465289),(1575,1089990971021205705),(1576,1121528814004502732),(1577,1121523315976560841),(1578,133605092409491),(1579,1135044011537342695),(1580,837771247731761303),(1581,9298280542511964815540),(1582,133606368133333),(1584,11806492736649853075488),(1585,11806492736649853009952),(1586,828762947891413043),(1587,4219246331805963177450369021198472),(1588,127008761233513),(1589,129207783759947),(1590,139104932921557),(1591,797232803033186448),(1592,14295613568),(1593,1139543212648366292),(1594,86441553801713007995387935),(1595,70730204196260227071967433),(1596,8634058129426297249993),(1597,133604757094517),(1598,1139543212648112304),(1599,14757656497436332810258),(1600,9298244509316631068777),(1601,13208332681419164295238),(1602,316947408888246302976126484502),(1603,13355924648406880313355),(1604,127008023109779),(1605,136904701190297),(1606,9187316319954551423129),(1607,936862535436583047),(1608,103367400751576146292432966),(1609,14228775072),(1610,12215115830),(1611,932356186829086859),(1612,1094492920844198035),(1613,28413114460223453268590614),(1614,12214255646),(1615,1044962122311000233),(1616,936862535235526815),(1617,71032730812578761746538634),(1619,1139543210836074669),(1620,10551947455322220896270),(1621,968388282986668167),(1622,13651113095330338922551),(1623,12212194965348715659298),(1624,287236849347453308771902996502),(1625,118210788909194),(1626,38687655585709916623675414),(1627,98416425255046),(1628,8966135548799832473746),(1629,1094498968963571890),(1630,73450582456316567458594962),(1631,118211392823431),(1632,8523413684433464967302),(1633,11806492700365230940177),(1634,6789122481387425939603),(1635,11806425166162566520849),(1636,1040455773166624934),(1637,986402131404865678),(1638,1040449725651321031),(1639,13651113095330943262802),(1640,13651113095329265180727),(1641,129206173147179),(1642,11437499272096421175334),(1643,127008023109782),(1644,245127845437653925773738852358),(1645,6862846396840845221949),(1646,128107534688406),(1647,1121530460318908568),(1648,8634058129426230091926),(1649,76171219020321291960393870),(1650,1121528813870399654),(1651,28715198197040638696038417),(1652,14027448477),(1653,13892845725),(1654,8634058074443668545626),(1655,1049465171377447046),(1656,16711852216),(1657,1121528814205796553),(1658,9335174031210683580598),(1659,129207784546474),(1660,13825851550),(1661,111225898279992691517685777),(1662,7600896314770914394139),(1663,8855274911783164182555),(1664,1085496717980573866),(1665,163425616233561760373040824326),(1666,138554572284028),(1667,8929034874177625145458),(1668,837768498281513018),(1669,133055538421906),(1670,810742502202261534),(1671,495226796502223161188336926854),(1672,1094503917571063974),(1673,1094503917638443174),(1674,1139539913509036205),(1675,132506722140336),(1676,1139543212648366256),(1677,100949253964441708053258310),(1678,100949253964441708053258254),(1679,9187577528733475963032),(1680,8929278042715825545322),(1681,9298248963432396005392),(1682,1135026967093182620),(1683,1139547611231781052),(1684,8486321992267675230262),(1685,2028466291749516073564784185065478),(1686,1058470170803527855),(1687,138553096478876),(1688,7933045807683017572498),(1690,1085496717980590253),(1691,1711436585663078508),(1692,111225898316026438285582384),(1693,7416311777694326096017),(1694,1121528814205984944),(1695,12765628835850292420634),(1696,1139544862318485692),(1697,1085484072456257681),(1706,133606435250389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc0278ab5017d 0x148c14d85910056 0x343414f8b36809f 0x153c1008d01017e) (w 0xa6c2c8802b127e 0x247a0f0c04f0a46 0xe1a0f1c3830c2e 0x78c5af83a58ad6)) (q (w 0xa7c2fa8d0d0b6e 0x24fc2a782010196 0xa6c67b85910056 0x13e0f0804f0a46) (w 0x78e68685b70c59 0x78c0e6861d0b81 0x17dc59b83870ad6 0x164467b81e1009e))) (q (q (w 0x24fc2a782010536 0x12fa015c5230056 0xfac215404f85ce 0x1144042842a83c3) (w 0xd440e6835283c7 0x146c4a78ae48537 0xd462368c9a85cf 0xd4e45584c90fbd)) (q (w 0x103644a84c90fb9 0x193a256c3c70af5 0xf0c580456d8ee2 0x41441246cb896e) (w 0x1c2e01588308e0b 0x288240cc38119c5 0xf0c322491f8316 0xd7440f494f896e)))) (q (q (q (w 0x17fc164496586aa 0xc8432880cf050a 0x1a5c36d89c502be 0x12945574a218682) (w 0x32606484e09497 0x318a270c0850d49 0x14343cf46a58cc6 0x29e63308a788f3f)) (q (w 0x33ca58ec00f1639 0x197c4bc4b2f8896 0x29be3308a6e92f3 0x2bb2257c511095d) (w 0x142c1f44aed8a16 0x2d262868be287d3 0x25a2584c5131611 0x14446234b4f8a1a))) (q (q (w 0x1d2e0c5874a97c7 0x2d925b8c65f16e1 0x6d466c4b658a22 0x11de1bc84769807) (w 0x1a022cac50b0b29 0x6c468146818cd2 0x29560cc8a54988f 0x2b224a0c6651281)) (q (w 0x142c5784ac98cbe 0x21561c0885495e3 0x1c8a5ddc65f1775 0x14bc5eb47238cc6) (w 0x275628489d497af 0x2cea62fc5091935 0x198c5be4b3b8a5a 0x21de297887696fb))))) (q (q (q (q (w 0x1562583c50d160d 0x19a41b945598a5a 0x26f628789bc86e7 0x2e7a585c65f1615) (w 0x19845cd4b9f8cce 0x2bae3338aea9737 0x24e04980050129 0x324204ac6611761)) (q (w 0x19946174bb18a12 0x1c662858718985f 0x275a3b6c3810ed9 0x198c62549d78a12) (w 0x29763318a5c9897 0xd421b9c27106e5 0xcdc49843518a12 0x19c4345807a8a13))) (q (q (w 0x2cdc31685f680f7 0x1400381548c5b 0x1a2e13c8d1682ab 0x1c8a631c3eb03c5) (w 0x326e4568c918696 0x332a652c51b0a75 0x15140f54cd987d6 0x1d1428f40338066)) (q (w 0x234c1c889068a8b 0x340e4e28a6e99c7 0x10ac1c483cf13a9 0x1524619857a93ab) (w 0x241c2a9891a9a67 0x163c02d82289a8b 0x1adc0ec4d478b22 0x22e0458a5a9a93)))) (q (q (q (w 0x296e04680890dcd 0x25e22e6cb530b99 0x33dc2e04b538682 0x154c48b45c18b22) (w 0x180447149039206 0xf542c34d4b91be 0x2d244ce86509a9b 0x35461e5803c9a9f)) (q (w 0x29a208c41100d1 0x1c143ea4d53810a 0x355e23685e88e0b 0x2caa6acc6291845) (w 0x3c0de44cb8996 0x6da595c009001a 0x18044884d5b801e 0x8cc35e4d5d922a))) (q (q (w 0x1b9635686e49abf 0x2fe26b0c4a117ed 0x18d25fcc577078e 0x12142fa4d638aa6) (w 0x359e2428b389acb 0x4a609581290cf1 0x1902095c3f10d39 0x1dac53c469d8f4a)) (q (w 0x285453c476b94de 0x18a6314865894f3 0x19126b4c6210c81 0x4143ea4d6b878e) (w 0x35be3b985ea9adb 0x25e26b8c6a91a91 0x19426b9c65f1626 0x1cd43c984d7174a)))))) (q (q (q (q (q (w 0x193a5d2c95f128a 0xe444114bb5976a 0x35de1f58b049aeb 0x20c4015c02b1059) (w 0x35ee14782d49af3 0xce4147856d0bd5 0x16c53b456d8cc6 0x2a143ed405780ae)) (q (w 0x109c26f8a2e9afb 0x1f943f383a71342 0x1f6a6bfc5110a1a 0x360e3ea8d8186be) (w 0x23c3ed4d7f9afe 0x36163f285110faa 0x166c1a58271172d 0x6240d187ef0f5a))) (q (q (w 0x1fb46c285171032 0x13b43e9865b07d6 0x1fd427484e7070e 0x1f9428887d509d6) (w 0x1f9428887d51afa 0x13a4273838710d2 0x1f9c2868d82972f 0x9c45ee4b97972e)) (q (w 0x2f7632d819b0696 0x2a543e987f30aa6 0x128427d87ad0fea 0x56c22889ab0fde) (w 0x2e5c2188449089e 0x360a5cbcd7f0fd6 0x2e5e5cb87e30a26 0x3c00680090e7d)))) (q (q (q (w 0x1d43538b4e9afb 0x3c00481b88d4f 0x3400488449aff 0x1ed42ee4d83801e) (w 0x4b44034d858b72 0x36260bb8b4f1b0f 0x361a6c5c5651779 0xf543aa4d878282)) (q (w 0x29ce5398b389b1b 0x363e07a80e50fc9 0x364609b81410fed 0x364e285850d1045) (w 0x221a6cac12f0ffd 0x365e6c787dd01ce 0x34764478d1d1109 0x1c1a6ccc9d315d9))) (q (q (w 0x366e006800f0012 0x177a683c00f1a0d 0xf0c48e4d9d88a6 0x36861e0891c9b3f) (w 0x30c0dd83ed0d95 0x359c48e85f90a82 0x367c1c384a1156a 0x12145618ab314ee)) (q (w 0x36963308ae49b47 0x247a6d3c0f505ad 0x64c1b64da9825a 0x12410c4dab85e2) (w 0x7026d6c31f0642 0x14c40f88daf856e 0xc2418181109b63 0x2d226d9c00b000a))))) (q (q (q (q (w 0x11b46684db5958e 0x1484682836a99a3 0x14843318b269b6f 0x2ba63318ae8964f) (w 0x36e633486671225 0x20aa6ddc00b054d 0x2e526dec7eb0326 0x198c6a74b9585e6)) (q (w 0xc2c6c14d4f8696 0xa842fc4dbf8612 0x37061c8841e8543 0x13626e1c1a10a2d) (w 0x6243524415882a 0xf0c2ef851704ce 0x24ac4b44dc5952e 0x235437488251326))) (q (q (w 0x1b42768dc5033e 0x25a628b81890856 0x1a926e2c6630ca5 0xd046e2879d0de6) (w 0x304c2cc8969100a 0x177c28b818904ce 0x2a8454b83870786 0x16a63b185a892d3)) (q (w 0x26ca3b1c3451711 0x1e025c4c9930f4e 0x183e15b860f0ea6 0x76a5abc1e516ad) (w 0x335400e8dad037e 0x1b643668d7b051e 0x372600e81da9b8f 0x166c593c339164d)))) (q (q (q (w 0x21de1db88769b97 0x262a040c0811431 0x1e245a38639076e 0x26a44a686f3138a) (w 0xce46d2865d161e 0x20c4d94dcd8aa6 0x295c2c14083810a 0x37460e6862c9b9f)) (q (w 0x26226e9c48b09c9 0x27fa6eac08d0112 0xfb42154dd787da 0x376e09e866a9bb3) (w 0x18fa6eec2671895 0x12045b4463f8aca 0x377e4d98993124a 0x378646f897911c1))) (q (q (w 0x201241cc0751071 0x50409688d509da 0x377c32e86850646 0x17e42c6852304c2) (w 0x209419c86630bee 0x7822c6c8db0422 0x1e6a6f1c15b04c2 0x37962ff83390cc6)) (q (w 0x26cc4c984a11bc5 0x236c2c68de51bc7 0x379618486408b1b 0x2afc6f04de79bc2) (w 0xa3c18f86d90f26 0x3786443833911be 0x1e4c6f08de71091 0x1b643748dab0fca))))))) (q (q (q (q (q (q (w 0x198c46f828f063e 0x29726f0c8870672 0x237c1478de11bc6 0x84441288870b1a) (w 0x16fa2c6c8db043a 0x23744f48d3d048e 0x373c6d245bf8a66 0x15042164de18b36)) (q (w 0x379e22785df1bc7 0x1f046f4c4610bb9 0xdb42c181950b32 0x251457286e914ae) (w 0x37ae28c821104ae 0x23723d1c7a30cb9 0xce43318de11bd6 0x26226f5c5190422))) (q (q (w 0x56c2158a1900b6 0x264c245848104c2 0x18fc4e04a199366 0x37846f588dd05d6) (w 0x146410888251432 0x16fa6f6c57d057e 0x37b42fc4def84ae 0x37b644e858d0bee)) (q (w 0x20126f8c2751091 0x12342768723031e 0x18b40e6822d0016 0xce43248b370bfa) (w 0x28943274df3913a 0x379c46e859b0b06 0x37ac4d9825704c2 0x27046f98519057e)))) (q (q (q (w 0x15f410883390cc6 0x20942c68ded0bfe 0x95c5da4de7913a 0xce433189450f26) (w 0x37ae42a8c48976b 0x2a845da89b31326 0x9843364bb58c92 0x26cc1e7815b1682)) (q (w 0x1e4c3ad89450b0a 0x2ed446e859b0c9e 0x15f410883390cc6 0x160c50c8b98976b) (w 0x193c3c9875b128a 0x185c5da8def0b36 0xce433186491bce 0x22742c6857d0422))) (q (q (w 0x197250ccded0bfe 0x27046bd836d02de 0x221c46f83390cc6 0x95c4d085dc82df) (w 0x264c2cc859b11ba 0x146c52e85831366 0xce418f86df14ae 0x9542a446df8422)) (q (w 0x152646c89e90b7e 0xc7c36c879314dd 0x16fe44e82110672 0x15f432486df0a91) (w 0x19fc374816f0b7e 0xc7c36e86d90d0a 0x286446f8525051e 0x221c108858d0afa))))) (q (q (q (q (w 0x5be412889d0672 0x2f9c5448c130859 0x2c141c189688a93 0x99c290458d889e) (w 0x1e741e086f30bbe 0xe1c05f864f127e 0x16c42fb8b370bfe 0x198c4e785230b32)) (q (w 0x16242c640bf8672 0x16362278b670a92 0x201424e84ff070d 0xdb40c4818f131e) (w 0x16344d989450dd2 0x17e43318339104a 0x2c4a2dfc0bf0bee 0x16641f5864f1326))) (q (q (w 0x113c2c685490b2e 0x1e6a2a4c3390cc6 0xce42a4858d9366 0x2fc2df85ff0cc6) (w 0x15266e885c0817f 0x377a2dfc6631b99 0x264c1f5848b1baa 0x28a463d86dd9366)) (q (w 0x264c1f585930b32 0x23642a985bf1366 0x23742a485190a46 0x22c447089c1017e) (w 0x198c324884711ae 0xf8c2c940bf8672 0x16cc42445498b62 0x2afc23083090bba)))) (q (q (q (w 0x1f940ca87c10c82 0x1ba41338dab06da 0x17e436e894515d2 0x16fe3318339104a) (w 0x1b7e28b81890e45 0x16fc2ff86171542 0x100c2ee45bf8672 0xe1c2d982750b26)) (q (w 0x185c2b8856f1092 0xbac32086450c32 0x19442445bf8b7e 0xf1c01b8309015a) (w 0x2a54320863d157e 0x1f940c4818f100a 0x9c46d5836d0f82 0x251457486e904ce))) (q (q (w 0x209446e85f90dba 0x1b7a032c6630672 0x185c2c680ad82b6 0xce433180650bfe) (w 0x14ec1668dac80cb 0x164435585190d82 0x253432785990b4e 0x197457287930d0a)) (q (w 0xbbc19c8663128a 0xf0c55c458d85da 0x26cc4c98b6902b6 0x17fc30b85510b1a) (w 0x19417586410c8a 0x235c46c85bf11ba 0x2512032c8db108e 0x193c62987931366)))))) (q (q (q (q (q (w 0x33dc59b85ff070e 0x273c29185990d0e 0x198c44380bf00ca 0x3352032c8db0672) (w 0x1b0c6e340bf8daa 0x3ac02486770d76 0x35ec18f8321003a 0xa3c36686d905a6)) (q (w 0x16fe2b286448b1b 0x15b429b80bf0f39 0x27046a58a290c9e 0xce4331864911c2) (w 0xc8205fc88711be 0x25140b9cd7b02e6 0xce433186cd0db2 0x2a642b6c8df051e))) (q (q (w 0x1b762cc83390cc6 0x25144d983eb1325 0x19042ff864f0f26 0x166405f86dd05d6) (w 0x236429385910b2e 0x209419c8663110e 0x1b762288516817f 0x26cc37181691669)) (q (w 0x6240ca87c10dba 0x22c42c686e906da 0x209419c8663108e 0x163644388df051e) (w 0x25142f585191711 0x1dd46d64969943a 0x1aac28c86c10bd6 0x193c2cc85a70b22)))) (q (q (q (w 0x27a42ff89690f26 0xbb432286410aca 0x163417589c105de 0x211c46b80bf0a66) (w 0x236c19c86630c92 0x19444388df051e 0x17645f38de280cb 0x1b743e040bf889e)) (q (w 0x2b22c6c189032a 0x26cc2fb8b370bfe 0x2b62be82bf0672 0x145c355c4fb08ad) (w 0x63c3e088050eeb 0xdb44b4c189032a 0x28a64a28a198dd2 0x209419c8663015a))) (q (q (w 0x137c2ba8bf8815b 0x56c42a8c49070e 0x177254cc9b31326 0x237455085711be2) (w 0x1e4c32785990b36 0x18643228a99128a 0x17f42fb8b370bfe 0xafc05682eb1382)) (q (w 0x15f419c86630c92 0xce43318a28815b 0x2a062408a809453 0x17f42ff8a47017d) (w 0x1bac4e28a810bf2 0x19244a4858d06da 0xfb44c440bf8cc6 0x9c43e081e30102))))) (q (q (q (q (w 0x12042458dcb02b6 0x16341b64a478bf2 0x193c3ce86f30b1b 0x166c3318a470bfe) (w 0xce42be80bf11ba 0x291e68186ea817f 0x264a540c1890a2d 0x209451489b3017e)) (q (w 0x1f040ca8680817f 0x2cc2340c43108a2 0x2e6c13887c108ae 0x191430b89e90b36) (w 0x270417887e50c82 0x2b429980bf05d6 0x2b60328339110e 0xce4331856d1431))) (q (q (w 0x181c38d8474817f 0x5042f585ef0d5a 0x1b8c3b982130272 0xce43318b0f14ba) (w 0x21542738c4888eb 0x1b44661456d889e 0x1f044028a6f04e2 0x1a0428b81ab034e)) (q (w 0x26cc4c9856d11ba 0xbb417887e508ea 0x146c05f89c105de 0x192442388d711b2) (w 0x15f441283390cc6 0x2fe44388df051e 0x2cd4374816906d9 0x5ca23ac9450dc6)))) (q (q (q (w 0x5ce14786cd0db2 0x26cc0b986e90b19 0x209419c866308ea 0x5ce44388df051e) (w 0x6ac4a286dd1365 0x9c432787c10f26 0x27a42ff859b1736 0xbc43f286450c82)) (q (w 0x14cc0b982eb1382 0x5bc03280ad017e 0x227419c8663110e 0x264c0a086e280cb) (w 0x370a056c82511aa 0x2cdc24640bf889e 0x15fc26c416f8bfa 0xd7c03241738ca6))) (q (q (w 0x11d60a48a6880cb 0x19aa2b6c4570a2d 0x844132458d81e2 0xbac34e89c08d03) (w 0x1b64374879306da 0x13b4402812d0642 0x198c0328285015a 0x25a444e88250672)) (q (w 0x3462032c35f104a 0x305428240ad8ad2 0x140447146d18b76 0x2b1c576471b80ca) (w 0x305427947e59612 0x27a630a8abe90ab 0x19a4470898711b9 0x264c43c8aef0cce)))))))) (q (q (q (q (q (q (q (w 0x11944d584eb11aa 0x264c4a24a198bf2 0x199c1b686e909d6 0x286430a88e11382) (w 0x201419b806511c6 0x184a38dc89d0e36 0x1ad43394613892a 0xa3c38d88de8d6b)) (q (w 0x1c6e443889d050a 0x28b22f0c5ff0bc1 0x1e844244a19825a 0x26ac13a82770ade) (w 0x19a417589c111ba 0x1e86133836f06d2 0x3ac07880410cd5 0x21260968af302ee))) (q (q (w 0x19ca4e0c4eb1325 0x1a0c0b0823b1092 0xbb419086e10d32 0x22c41b7836d05de) (w 0x4b4443884711ae 0x1a662b78d168477 0x21264d5884789f2 0x199c33488e111ba)) (q (w 0x201450c87a10476 0x8ee4e088250a02 0x8ec19b85011009 0x194471889d0e36) (w 0x1961af882512d2 0x8ee37486d914b1 0x158a38dc6651ac5 0xee629d853f0772)))) (q (q (q (w 0x376a2b1c56b0c89 0x238633987a18272 0xb522c6c0eb0b19 0x21ba4e0c0dd05d6) (w 0x184c2f7406580ca 0x1e0428e86138bd6 0x1abe339867b0d5e 0x17aa50cc52319e9)) (q (w 0x1d0c0e0851d0c0a 0x28b606582a69453 0x2092534c5af0bb9 0x125c14e4a999b2e) (w 0x113c2ef429d8cf6 0x21bc1ad806495d3 0x90c126859296cf 0x116622c8d429713))) (q (q (w 0x2e6616282c30cb1 0x18425cdc51b0bdd 0x184631a8639092e 0x177a2d6c3fd0b59) (w 0xee222fc56708be 0x2b8c69c4bb58eb2 0x264a571c6670aa6 0xd7c4374be786ba)) (q (w 0x29e4377486f904a 0x2044300881494f3 0x33d617987fc98f7 0x51a14cc4990531) (w 0x22420a3c6710d26 0x12ca24ccbad0ae2 0xa62338c37506f2 0xdc214cc1b3016e))))) (q (q (q (q (w 0x340e177869384da 0x2bfe07a8aff0e81 0x200a1a6c6e50699 0xbb433946e58696) (w 0x371e2ba86449a87 0x92469e4dcb870e 0x11b45a4425184a2 0x374603a8a129b9b)) (q (w 0x290651e8a410fb9 0x12946cb80e90fa9 0x376e1758c189bab 0x37926bfc00d1afd) (w 0x1c0c1cc4ddf8c46 0x1f3c17987b88733 0x203c1a589148e07 0x203c09788ea9bc7))) (q (q (w 0x22cc38c88b89bcb 0xa143714de786f2 0x231409b88029bdb 0x20741798b7e9bdf) (w 0x3d44444b7f9066 0x1c0ab4df191aa 0xb0458e4157800a 0x37ce0a088808583)) (q (w 0x3e26fac5690bbd 0xcdc3d740f98d22 0x35e06b81208d23 0x11026fbc6e91831) (w 0xa3c37144418e2e 0x13641c584d68e2f 0xc2430c86408717 0x37ee1c8853e9bf3)))) (q (q (q (w 0x23326fec0450ced 0x204a6ffc8cb0b36 0xbcc4684cf599ea 0x3c39d4e01910a) (w 0x252a701c00d0012 0x252e42b88f71176 0x38160a181450ced 0x81c703c2431afd)) (q (w 0x2c74007816e840f 0x229c6b188aa9c13 0x2c740b74e0b9146 0x22b45a788349c1b) (w 0x1eec09687ae9c1f 0x3c5958e0c9c23 0x34004884c9c1b 0x5044554e13801e))) (q (q (w 0x37fc3294e1591de 0x16bc6a34e1791a6 0x383e70788f09a8f 0x3866456814111e1) (w 0x244270dc063014d 0x269a70ec9151592 0x12b45178c011bae 0x34cc1d382e112a6)) (q (w 0x34ce70e891292a7 0x356a113c2270b2d 0x25426adc00d0012 0x4bc44f4dd78aa6) (w 0x166c6904e1d8ffe 0x2bcc49988069a43 0x38862cd8b149c3f 0x23aa711c1b90b2d)))))) (q (q (q (q (q (w 0x8346a84e2594de 0x10461298410841b 0x36c252dc08f14b5 0xb2c6ea4d51835e) (w 0x37062878dc09b63 0x310a68dc50b1a35 0x199469c4c438cd2 0x35660e68d589a73)) (q (w 0x357a35ec1b10d79 0x14bc5e74d5f8362 0x2b562888ad4979f 0x1dd234cc3830d31) (w 0x6cc1434dd5834a 0x2f4e2898bd2850f 0x34fa4c5c6691315 0x199c5ca4d3f8a16))) (q (q (w 0xe2e285838a972b 0x2a3a353c50b0d4d 0x1fbc48988dd1aba 0x389e1238d7e951f) (w 0x20526bacd751055 0x2b246a24e29826e 0x6443d74e2b92a2 0x2bd657a87d49c5b)) (q (w 0x38be417818b101d 0x62e57a818b1c59 0x22c2716c4371b81 0x13243f64e318ce2) (w 0x4dc4734e3391b6 0xc63f4e359016 0x254471589028007 0x10ec37e4c7f9a66)))) (q (q (q (w 0x38ae71787ee9a67 0x1cfa5e2c3891789 0x166c6ff84311bb2 0x154c69c8cfb0ba2) (w 0x34ce21c8d3299f7 0x37662c982590855 0x21e2717c4630a2d 0x1b644cb8321174e)) (q (w 0x34bc6d08516974f 0x38e62428b009c6f 0x254a69bcbd71a6d 0xb846648cd70402) (w 0x1d361a0874c85c3 0xe1a4a9ca9f08ad 0x30ac1c34a9f981e 0x255e4ab8b08981f))) (q (q (w 0x2bd43fb81970f61 0x361c413418b8316 0x6e42e04af59b22 0x272608489c88b83) (w 0x30ae44d8b0d1189 0x1c1271dc0370a09 0x28a382c0dd1636 0x5c6fe4e3d86b6)) (q (w 0x13dc4094dfd8382 0x257c39a8be89c7f 0x214468d4be981ba 0x14e02d805290a3) (w 0x1a4a5cdc46d1735 0x2ddc1c3469385fa 0x29441228d5896ef 0x29443164d479a8e))))) (q (q (q (q (w 0x6f40dc81c70376 0xe042038a88838f 0x2152316cb83084e 0x283c0f446578cae) (w 0x21561e2812283d3 0x388a720c231052d 0xd7c0514e2387d6 0x164028866c9c87)) (q (w 0x2ddc66e897e80a3 0x22453b866c80b3 0xd744f7466d87da 0xd744d94e4586b6) (w 0x20b428888da9c8f 0x39261ad89ee91b7 0x364c41385131189 0x246c49d87f49b27))) (q (q (w 0x56c64783869c97 0x39361f08b40991f 0x3932727c65b0505 0x43c5388e4f0886) (w 0x30e2726c35b1c8a 0x30e659c84bf08f6 0x393e41585131191 0x27ca728c1930fc5)) (q (w 0x39367268e5386b6 0x395641785131199 0x1f8a726c35d1c99 0x2d0272bc7d50a26) (w 0x132c31c4e5982b6 0x1bb449487890a72 0x24f421c843b0dd2 0x196c2a9827117be)))) (q (q (q (w 0x39345f3443985fe 0x239c286882a8877 0x23c428688348997 0x10ec0878b2097cf) (w 0x232221dce4d1b26 0x10ea726c8e70a16 0x142c466443b86ba 0x142c3e14e5b91d6)) (q (w 0x298c285843c9cbb 0x146028866c887b 0x17f2336cc9b0ffd 0x121425d848505ca) (w 0x1b9c289884494c7 0x13ac3228b5e908b 0x326e2428da3156e 0x397e41a851311a5))) (q (q (w 0x19b633689f70e45 0x164c2fc894f1269 0x139c1c382e505c6 0x6f41f8805709d6) (w 0xafc2748a830976 0x10ec722848514c6 0x1b9c286884c926b 0x23ac286882e94c7)) (q (w 0x21c4286881a9507 0x39860ad84269037 0x3982731c0550859 0x2f7a730c47d096a) (w 0x206a732c55305fe 0x398c7304e6786b6 0x39a623e815b096a 0x3992735c0891035))))))) (q (q (q (q (q (q (w 0x39ac2154e658cb6 0x24d649a8e669cd7 0x56c736c47d0975 0xa8c24485fc9cdf) (w 0x39ce54282349ce3 0x1eea49ac35d1269 0x1a461b6893d0d22 0x26264c485110dcd)) (q (w 0x236646c85111055 0x39d646e8511105d 0x11fe538847f0975 0x333a73bc4eb1ccd) (w 0x24a450e8b4717da 0x336a5f6c51b0f26 0x18045f6864f06aa 0x1cec4cf859b0cb6))) (q (q (w 0x10a266dc43b0e7e 0x41426f81ad09c2 0x29c422484b714ca 0x13b43888bf70786) (w 0x211466d873d09ce 0x24d421d87390e0e 0x39244e48e771c92 0x23a4286882c8853)) (q (w 0x10a62148e6689c3 0x10ec4e48e231089 0x10a472489350a4e 0xd541ad85568e0f) (w 0x298c084847f07c6 0x10ec21487071b26 0x10a672489350a4e 0x39240ad8a87070d)))) (q (q (q (w 0x1c1e5f68c2e8aaf 0x13a421483ed0aad 0x144c467455789ce 0x20b428988ca9393) (w 0x27264e4883094cb 0x1c1a543c47b1601 0x1dc466747078c02 0x1723b8c65b0c9a)) (q (w 0x1f400680630436 0x17fc32081ad1b66 0x137c08289f30ee2 0x15d428b84650192) (w 0x1c4458886cb19ba 0x13a41c384ed0b36 0x1c1c50284e70852 0x397c53289351392))) (q (q (w 0x39247278e5509d6 0xbfc33640638aae 0x32632d85cc80fb 0x18c1f884eb1685) (w 0x399c21489350a4e 0x23b4286883080c7 0x10a6112881a8437 0x2324468893b0fc5)) (q (w 0x196c34845578a1e 0x18e1ae80628b9b 0xe1c626839b0ecd 0x392403184e909ce) (w 0x12dc7348a628cdb 0x2a2420788608d23 0x399a3b3c62d0736 0xfbc0e3466d8cda))))) (q (q (q (q (w 0x3413d8e1a90c3 0xd74336407f80fe 0x2812336ce4704f7 0x17e44a785ff00fa) (w 0x41417282e31cae 0x19b41aa84850976 0xb8e13d8e5f1b26 0x287c42a80bd05d1)) (q (w 0x304c4bb8b850b66 0x4140d584bf19ba 0xd6c0f4807d172e 0x27242608a050c02) (w 0x18c28b818905c6 0x19b427384e9070e 0x13ac72f84ed0876 0x2f61aa827b1b26))) (q (q (w 0x7a644d850b113d 0xb8e478850b11a5 0x2a8205ec35d0179 0x19b413d8d93150e) (w 0xd7403180bd08b6 0x2f60438c2c80c7 0x322465981bd1991 0x10b402a827b874e)) (q (w 0x10ec4d383a705d3 0x10ee7298e4500c6 0x19b644d8513103d 0xd7421d48558672) (w 0x24d672e87be8877 0x2a1e401850b100d 0x207a23dc47b02b5 0x342a44ec89d0a22)))) (q (q (q (w 0x18c6448a2f1342 0x26844c94bed8876 0x394c21d8bed17ef 0x18c5c7815a97db) (w 0x2fdc5f6843b1ca6 0x18e1ae843b1ca6 0x18c40e85131109 0x144e32d8c848877)) (q (w 0x27ce336835713e5 0x153a5f6c5510a95 0xbe61b83ad005e 0x221a1d6c2f30875) (w 0x153e031881d0a22 0x22325fbc5111061 0x18c44887dd1cca 0x352c3008bf6985b))) (q (q (w 0xd5c4f74bf79362 0x1f0428887b0990b 0x207428688888f83 0x1b1413d4c8980c6) (w 0x207a66dc9a707de 0x3222286c89f0a1a 0xd5c2864d0b85e6 0x388e1478e1b9036)) (q (w 0x27ba2a7c2f30a9d 0x36c454c4e4584ba 0x2e041f2827a9533 0x1dc472743e5934e) (w 0x11942ff856b0b36 0x253c32086451caa 0x27241d68a050982 0x18d2723c2eb1cbe)))))) (q (q (q (q (q (w 0x1b543c482d717da 0x30bc06e879d0f32 0x25241d08e55097e 0x1804532843b0cb6) (w 0x1b2c5c24bed9cbe 0x18d2617c4e909d6 0x333c50e87851902 0x1c1c72a8c2f08ca)) (q (w 0x397c30084e90cb6 0x2fb45328e4f09d6 0x13a4273838709d6 0x2c9c1ab866c985f) (w 0x1a4053826704fe 0x18c0d6830d039a 0x13ac72f84ed09d2 0x46c08880050052))) (q (q (w 0x121c3b885ff0c82 0x15d42cd8e4f08ca 0x15ac3658cdd0796 0x28142608a8b1caa) (w 0x27240318517185e 0x299472385251cbe 0x13ac27484e7070e 0x9fe2938b42800b)) (q (w 0x253c32284df0ad6 0x13ac1d68a050982 0x1427384e9070e 0x940f3477185d6) (w 0x15341e68a0f04b6 0x18d2012c5670bbe 0x1b543c282d71752 0x14642f4877b143a)))) (q (q (q (w 0x137c06e80251686 0xe8425b84bf08ca 0x283e27580630cb6 0x166413389390c99) (w 0x2ce43658c1312ee 0x24e60c4865b096e 0x18d42a88c190bbd 0x1e743cc86f30f12)) (q (w 0x137c2c785990c9a 0x145c0c4865b1272 0x13ac72f8601141e 0x10ec27484e7070e) (w 0x3746bd89f29273 0x13ac5a184df0976 0x18d43c686d50876 0x149c49c8e550aa6))) (q (q (w 0x10ec32d8a0f1c9e 0x1427384e9070e 0x13ac72f86010ee2 0x137c5a147719392) (w 0x2a2c2b586cb0a4e 0x13ac3b88a050982 0x1427384e9070e 0x13a44348386800b)) (q (w 0x34c2002c00509ce 0x2d7c061894f0236 0x38dc25d80631976 0x139c274838709d6) (w 0x2c9a3b8c4ed090a 0x4ac502866d075a 0x34c4422811b0c8a 0x16241338a770182))))) (q (q (q (q (w 0x18c60985df0b32 0x367c6b38e5f0976 0xafc27684eb1c6e 0xe1c48e83a10ee2) (w 0x1424284e709d2 0xb5457e86348cdb 0x1d4449486d50f0a 0x196c1d68553168e)) (q (w 0x215439143ad8876 0xbac2ff8cf906ae 0xeb4502894f0c7a 0x1dc428c866d1caa) (w 0x3742768e370312 0x367c2758e5f0976 0x24741d08e4f0712 0x121427384e9070e))) (q (q (w 0x5941c343ad800a 0x13a400283ad0cdb 0x14945f6400589ce 0x146465843ad9392) (w 0xeb42a68b4303a2 0x180425b84650876 0x29921d6c9c91cbe 0x393c29387071686)) (q (w 0x281426f82f3075a 0x25cc58884b701ba 0x13ac72f843b1392 0xf041e38aa11caa) (w 0x1427384e9070e 0xe1a1d6c0051342 0x13a400283ad1b42 0x14443fb400589ce)))) (q (q (q (w 0xeb600284ed100a 0x26140c4854f1921 0x2fdc1d689b11366 0x153a21dc00509d6) (w 0x166c5fd454f800a 0x1e9c31a88db0f0e 0x196c46c85270aa6 0x13ac5fb89b11366)) (q (w 0x28aa3b8c0051cea 0x236c2a3859b0aa2 0x1dc41ce8ab90a4a 0x2fdc21d8e750a9e) (w 0x268427589b10cb6 0x139c27483871366 0x1444032443b800a 0xf3c56d8c851416))) (q (q (w 0x15d44d8806317f2 0x15ac46c84c11cea 0x2a2c1e18ab911b6 0xe1c21d8a0709d6) (w 0x26cc4d084e709d2 0x2c7c44e4511800a 0x14443ad8c850f26 0x236c2cd83ad0cb6)) (q (w 0x268454583c31572 0x281c2608e751366 0x139c27483870876 0x10ee27580051362) (w 0xf0c5af84df152d 0x13ac4a48b85057e 0x25da288c4e709d2 0x39641ce83c31c8a))))))))) (q (q (q (q (q (q (q (q (w 0x14441f58ab903c2 0x13a41c389b31342 0x1dc6002843b09ce 0x2d7c28c834b144d) (w 0xe7421383cf09be 0x13a41c389b31342 0x166c21d83ad09ce 0x144d887711cea)) (q (w 0x1444f7478789d6 0xe1c4d9839f1312 0x1421d84e709d2 0x137c245842700a3) (w 0x236c3c382bf16be 0x26cc4d084eb09ce 0x22721cfc0050876 0x196c0288b1f187a))) (q (q (w 0xeb427580051362 0x31c27240518876 0x164c02989890916 0x18d42ff80510b32) (w 0x1d2449489c50f0a 0xe2446c8b470aa6 0x2ae472c8bbf0a32 0x39d41cf83eb1782)) (q (w 0x13a4275865b0ee2 0x10ec4d989a109ce 0x1460028a070a9e 0xb1408e82090619) (w 0x15ac1e686450c7a 0x31e28b8063073a 0x18f417585ff1765 0x13ac4d8865b0c8a)))) (q (q (q (w 0x14428b8189075a 0xe7e00289b31342 0x9c44f780830f81 0x137c2fa85ff0192) (w 0x31c15f8427085a 0xf0c2a889a10876 0x312473a859b073e 0x13ac4d888db1366)) (q (w 0x139c274838700a2 0x17fc6484083800a 0xe7e31e80c985d6 0x20c55c83c30c8a) (w 0xeb402885170312 0x26cc4d889a1070e 0x13ac27484e7000a 0x269c2028b80800b))) (q (q (w 0x264c22780518ece 0x132a041c0051b26 0x20c54182e10e0e 0x86c50084e10a4a) (w 0x364c41b89ab17ce 0x2a221d6c0051326 0x10ee202840f134e 0x153e36a8d7b1c35)) (q (w 0x3742cc864d0f3a 0x336c25d8d0b1512 0x113c21d8387093a 0x180464489930cb6) (w 0x364c50089ab17ce 0x10145a14707800a 0x153c3c647679356 0x322432d8d0b0c6a))))) (q (q (q (q (w 0x127425d80dd000a 0x149c2a98767070e 0x2f9c3008cdb0996 0x1c1c5418a011356) (w 0x264c6c98837075a 0x9fa2a7c0050436 0x127425b8a2f0846 0xeb4383854f02b6)) (q (w 0x364c4c988371356 0x26aa1d6c0050436 0x13f463b454f8736 0x364c4c980831356) (w 0x1440d4083800a 0x1d9e32d8a2a8e0f 0x12243c78e6b0375 0x1d9c2ff85f50bee))) (q (q (w 0x26ac5f3859b1a16 0x132c2a982bf09c2 0x364c1d686c507ca 0x28040418a831326) (w 0x364c4c98c79000a 0x28bc62e4083800a 0x364c041815b08fa 0x20e0028993075a)) (q (w 0x17e42c48e6b196d 0x11f42508ab50976 0x1b1421d8a89070e 0x364c1d6808319b6) (w 0x2d0a3b8c0051326 0x2ad45af87878f1e 0x194c43b8a4e8f1b 0x248c4908b47165a)))) (q (q (q (w 0x1bb449489c50f12 0x1c8c1b686e90dd6 0x206c1ab850d13ee 0x2a0c2a9878d0a32) (w 0x336c5c884cb0ee2 0x322432d81891a16 0x20c4c983ad1402 0x144d58be71b26)) (q (w 0x1b1434847718a2e 0x1dc41cd8c9914e2 0x146c98993075a 0x166421485928d23) (w 0x108c65b855312ea 0x12dc2fc84cb0712 0x11f425085190a46 0x29cc4d28a830f1a))) (q (q (w 0x113c224815b1cde 0x1a4421884430a2a 0x196c50083ad0106 0x20e0028d931326) (w 0x1d243b98e230265 0x12845ff83890a72 0x322417586410bfe 0x1c442a8821b0a36)) (q (w 0x144d589930106 0x3744948c28875b 0x27dc1b685130dd2 0xeb440d83570a1a) (w 0x145c0c48c890cb6 0x132c10d851b1722 0x26ac388855109c2 0x364c04186c507ca)))))) (q (q (q (q (q (w 0x2a5210dc0051326 0x32dc2fe43ad9ac2 0x22453184890976 0xe1c202842b1036) (w 0xf9415f821b156a 0x144c98d930d8a 0x103c6ec85dc8437 0x9e46334423880a)) (q (w 0x2c0d6830d010a 0x190408d8111041a 0xe1c24e84a10976 0x1c442b887070846) (w 0x2e444d5851700c6 0x20c6c9821b0d8a 0x17e2106c0051326 0x128425d864118b2))) (q (q (w 0x108c1ab838708fa 0x86c031820d0e0e 0x144c98d930106 0x164c130881a841b) (w 0xe1c202840f0856 0x336c1068a950942 0x144c98d930436 0x1acc697420d8106)) (q (w 0x44210dc1a70236 0x3264538821b0d8a 0x18c28b820d106e 0x144c980831b26) (w 0x12845178a94841b 0x11240ad8423893a 0x20c1068429889e 0x1600289931b26)))) (q (q (q (w 0x8d2041c35f1461 0x22b2106c00506be 0x144fb834b06b2 0x138628588e88997) (w 0x143672d8dff0b36 0x144e32d8de7115d 0x29e2270c4e11195 0x20341388cc7086e)) (q (w 0x205440187af0fa6 0x344c7264691901e 0x15ec0fd8b2d03a2 0x1d0c0f680350a3e) (w 0x2f742668d3317ae 0x22bc4218b3b0c72 0x18c55182f30cb6 0x166c297878904e2))) (q (q (w 0x182c2f1850d1cb6 0x2cea0f6ca9d0c1a 0x142c62188b31096 0x2a74305860d03da) (w 0x15fc26d41ed9cb6 0x3446f78a3f08ee 0x14c446288cb1136 0x1a5c37489970e46)) (q (w 0x2b5c37589c50ca6 0x346543834b0cb6 0x288409881350cd5 0x74c11a82751c26) (w 0x168c0e0803503f6 0x142c42588e9113e 0x2a8c4e386fd01a2 0x14c4376851300c6))))) (q (q (q (q (w 0x2714329850d0e46 0xd2c32d8ad70dd6 0x15a414d8267150e 0x176454485dd06b2) (w 0x68c49a830f094a 0x10f4306860b0c02 0x13842d0850d0b32 0x2b5c37589c50ca6)) (q (w 0x6845cb84cd0cb6 0xd2c3918631000a 0x26ac1718b91150e 0x2a8c17985170312) (w 0x2e7c5468a9d00c6 0x271432985990a1a 0x2a1c1a58ad70dd6 0x196c28b8b910312))) (q (q (w 0x2a740318aa305e6 0xd654689ab05c6 0x166461a8a8903d9 0x24a44e28a150ca6) (w 0x1ba437586ed0dde 0x2b5c3918b97126a 0x145c0c481a10346 0x2a8c17980050cb6)) (q (w 0x2a1c1a58a9d00c6 0x2a344d582e31722 0x10f436f4035806a 0x2e44543834b006a) (w 0x2a7417989ab05c6 0xd60318a8d1546 0x2a9a068c2711275 0x9c42ab41d386be)))) (q (q (q (w 0xd454689ae83db 0x7ee28788d2806b 0x11de0cc819d0f5d 0x6240d08a4115ad) (w 0x1226dc00500c6 0xdcc48544e186be 0x31ec3008d231aba 0x166c2a987668a1b)) (q (w 0xd2c6f1880d1016 0x14ea286c50d0e46 0x1ba421c892903ae 0x241c49e8d450a36) (w 0x225c48787d1122a 0xb84286891911fa 0x12942098051172e 0x68c0cf81890a4a))) (q (q (w 0x18c00281a11482 0x10e628b820d006a 0x28f41b980511225 0x6840d188130f9e) (w 0x225401a8005033e 0x10e4486891b00c6 0x3152028c9ab0a2e 0x24521b9c005020e)) (q (w 0x203c3e5819b0a1a 0x1f2c0ce87ee8873 0x1460485168a27 0x1f4464887ae8aaf) (w 0x12742ab457b9a46 0x10ee01a843b070e 0x336c29387870aad 0x144106843b1356))))))) (q (q (q (q (q (q (w 0x41c23f4035806a 0x7142e04051800a 0xd65468034838b 0x292c106c35900c9) (w 0x2a340028063006a 0x10ee031820c806b 0x141d08183097d 0x20e041800488ff)) (q (w 0x142e467850b11d9 0x145c2abc1850859 0x14041839b0aff 0x14525843b006a) (w 0x10dc138876a8877 0x240448388ff13f6 0x19422e0c8c90f8e 0x18c648a8de31aba))) (q (q (w 0x154c67d8c4311a5 0x1bbc4e28a150c62 0x18c632d83710dd6 0x337231cc57b0f9d) (w 0x1c1e00286df8306 0x30e42bd84870c61 0x21f45368c9b0976 0x5fc0c181850b82)) (q (w 0x6241c0835906be 0x68452081a3033e 0x2b6415f8063000a 0x68418784eb0e0e) (w 0x10ec23f8063000a 0x18044fe417f806a 0x62432d807d0ca6 0x140d08b97033e)))) (q (q (q (w 0x2c9c45545c190fe 0x1bac4e285c11236 0x16642ef826706e2 0x137c293858f1686) (w 0xd7c0c184bb1566 0x13ac32d870706b2 0x140d08a410312 0x5fc01a847f00c6)) (q (w 0xd2c63d417f8876 0x11fe32d86530c9a 0x7122e0c2711cc9 0x5fc28b41c5837a) (w 0xf34102803882ff 0x7ec47146318bbe 0x2014287880283f7 0x140bf81d28e0f))) (q (q (w 0x237c28788ce82ff 0x1d9e1ac80048e93 0x29c23b5c1d30009 0xe6c002842d0302) (w 0x60628b803502fe 0xd40bf85110875 0x9f424581c28a23 0x25dc0be85b309ca)) (q (w 0x2a141ce83c31826 0xfac55c81e1017a 0x22c21d81a30706 0x144401a800502fe) (w 0x141ce85568117 0x24920e1c17f006a 0x145af818509be 0x192272c4eb0706))))) (q (q (q (q (w 0xa144b58ac101d2 0x1392288c18900c6 0x5fc01a81c3057e 0x34440541c38876) (w 0x6241a58de3100a 0xd2c3d78005033e 0x34600281a3033e 0x2d040be8dd30379)) (q (w 0xfac0f08bc1017a 0x5fc01a8381000a 0x13ac04581c30876 0x9c4725408b8876) (w 0x18da0bec907122a 0x11fc690859b1c66 0xd2c53741c38cb6 0x70c409890d08ff))) (q (q (w 0x27143c48a8f10fe 0x29b41b886eb0dda 0xe7455c8ca11292 0x6040bf80350cb6) (w 0x29040d1819f0312 0x68421d84eb00c6 0x61440c41c3800a 0x13ac0bf8035000a)) (q (w 0x240c53540358876 0x18046a58d5d0f12 0x3441b687230dda 0x68452081890cb6) (w 0x782068c063000a 0x5f447144e5830a 0x67c0c4857b01a2 0x140d08a410346)))) (q (q (q (w 0x291c26d40d180c6 0x204c48689130696 0x139401a80d11236 0x10ec2758b970386) (w 0x6840cf818102fe 0xd628b808b000a 0x60c1af8ab3154d 0x2472045c083000a)) (q (w 0x17fc39140d1999a 0x191431e82eb02fb 0x221c287888482ff 0x14a42fd418180c6) (w 0x70e30b847d0c82 0x70c28384051ce5 0x140cf8d2f00c6 0x1b141f282bf06e6))) (q (q (w 0x29d20e1c0350116 0x7140de818312aa 0x1b143b381c3017a 0x2f61b9808b000a) (w 0x378c4e28bfd1019 0xdc439186eb0696 0x140cf81890cb6 0x10ee65f80048387)) (q (w 0x1403180bd0419 0x13a433640bd9496 0x70c44b420d89ce 0x191428885ff05d6) (w 0x137c1e185fd0bea 0x29b421682bf07da 0x61464780c7124a 0x68c0318a8d1892)))))) (q (q (q (q (q (w 0x139c27484e109ca 0xd400281a1172e 0x2f604580bd041a 0x190455f8a930bed) (w 0xafc2c484268387 0x19644d580c70786 0x68431e8cdf0386 0xd430a8063000a)) (q (w 0x2a32045c08b017a 0x20c27587110dbe 0x310c45340bd800a 0x339a063c7bb1136) (w 0x23244618bd703aa 0x10dc32988af1086 0x1bac1388bdd138a 0xdb455586070c12))) (q (q (w 0xed4260856b0e46 0x1d24546834b05e2 0x1c1c55481fb0302 0x196c3888551017a) (w 0x2e5c0d1819f0312 0x20c27580050342 0x226a05ec08b006a 0x19428780e914aa)) (q (w 0x17720c0c18100c6 0xc342cc81cd143e 0x17fc4e286410ca6 0xd2c56b87230dd6) (w 0x62401a80630cb6 0x21fc00281a30342 0x1c442b8819f0ff6 0x2ac40458035000a)))) (q (q (q (w 0x22c41b89ab09c2 0x18c00281a1017a 0xeb466d83e4841b 0x10ec41b89ab041a) (w 0x83601a80bd0116 0x292c106876700c9 0xf0c2ab420d80c6 0x140458711151a)) (q (w 0xd405e820d09d6 0x229c23f88ac806b 0x145a045c7ff114a 0x10c42e04035806a) (w 0x29e466340bd806a 0x83601a843104e2 0x2e341f2c47d1601 0x61c3c78e6089b7))) (q (q (w 0x141d38a2f04f6 0xd421d85150892 0xd455a815a830f 0x23fa272c187057e) (w 0x1394041450f817a 0x113c21c891289cb 0x10e601a808308a2 0x3514106850d1219)) (q (w 0x10e431c827117be 0x18c32d8a4108ee 0x20c228844f0862 0xb845c88115006a) (w 0x112422784e50a4a 0x56a170c083006a 0xb845cb8bf3093a 0x26940418035000a))))) (q (q (q (q (w 0xb8604180350a2a 0x3514106850f1219 0x10c432d827117be 0x18c08a8a41006a) (w 0xb845574439833a 0x1396674803485c3 0xd4041842905c1 0x368454642e1955e)) (q (w 0x143617080350853 0x3242287c8750069 0x115c40787cb0336 0x357401a84e709da) (w 0x224448982f30a23 0xb8428680630a1e 0x155c28789148aaf 0x8343f8450f85c2))) (q (q (w 0x24322abc7cd1216 0x18e4648820d0c02 0x290423b86910aae 0x115c1e08c17172e) (w 0x18c27384ed151a 0x170c1708035000a 0x10e2106c50d0a1e 0x3745cb89b70a96)) (q (w 0x1f440cd84cb182e 0x20541e383c112e6 0x139c2768a8d08ae 0x225c1708035000a) (w 0x1434106852500c6 0xd7c141420d8a1e 0xb84275820c8507 0xb844d08034841b)))) (q (q (q (w 0x2c42106c20d0873 0xd42758a8d1b42 0x1dac170820d0997 0xb862768802841b) (w 0x2c02106c4390419 0x1f421e843995a6 0x2e4423b849d0942 0x83422d84611542)) (q (w 0x1f64d782e3006a 0x141c24e84a10871 0xd4205820d1a5e 0x2f47264439935e) (w 0xf0449a893f033a 0x10e45c8845d078e 0x24d205ec20d006a 0x6640ce8a870d56))) (q (q (w 0x396c05e843d0e46 0xb8c01a833900fa 0x18c55182f703d2 0x24fc0f6407d953a) (w 0x2aac554847700ca 0x115c6d083c70782 0xd40318a8d1542 0x13b42738b97041a)) (q (w 0x244c2888914817b 0x7b601a84e71542 0x83c0e88cb510cd 0x13841108d7f0502) (w 0xaa406c81b90592 0x121c06e810b0b26 0x196c25b897309be 0x2a84106800500c6)))))))) (q (q (q (q (q (q (w 0x2a341e483c1078e 0xd4273845708ee 0x1d2206ccb9709da 0x362085c7070302) (w 0x1bbc1388a150b9e 0x7b423b85cd0c72 0xd4218865b08ae 0x18c1878a41172e)) (q (w 0x139c31384ed0536 0x1f427680bd0216 0x6740be407d972e 0xbc419c89350c7a) (w 0x10e45c8845d078e 0x18c55182e3006a 0x12ec06e8a54817b 0x2e441c38a87093a))) (q (q (w 0x7a405e850b189e 0x102c03189af1546 0xe7c6b540bd806a 0x2aa40cb8035078e) (w 0x7ec3838a8d08ae 0x2f427384ed0996 0xd6401a8b9700fa 0x2b04616407d800a)) (q (w 0x11dc2fc887d050a 0x139473484a101ba 0x714536815b1cde 0x2e5c1b9843b09c2) (w 0xd4228844f0862 0x2f603e8187041a 0x61c05e855502b5 0xd403e8449089e)))) (q (q (q (w 0x2efc2738b68817b 0x2f40328a4b07d6 0x113c221820d00c6 0x2f601a807d0892) (w 0x71451783ef04fd 0x56c028843b093a 0xd42278443041a 0x19405e807d00a3)) (q (w 0x112454680631496 0x141ac803500fa 0x2a8424e8bf280fb 0xe1a05ec005006a) (w 0x2fcc4b9847d154a 0x26bc08081a1006a 0x254c23140d9800a 0x2f406c8c4f154a))) (q (q (w 0x68401a89af0202 0x2a3205ec00500fa 0xd4002810112e6 0x1405e81d300fa) (w 0x4047378050817b 0x1f4031835900ca 0x14601a80bd000a 0x2f402889a11495)) (q (w 0x13ac0414051806a 0x196c141405180a2 0x1442248443000a 0x6643ff4005806a) (w 0x214469f40358fbe 0x14644f889b114a 0x18e332865f1229 0x243c4698d3f11e1))))) (q (q (q (q (w 0x20e71488f080fb 0x23a205ec40507e5 0x1f426b80d99c4a 0x42e00289c513a6) (w 0x12fa0bec00516fd 0x28da0c0c02d0052 0x1a7c4e289f70cc6 0x244a0c3c92b0dd2)) (q (w 0x1eba0cbc65f0cc2 0x1420e2c195031e 0x207c44f87ff025e 0x284c03a87c280a3) (w 0x20b20e9c005161a 0x7a641388230e32 0x7b600281d31855 0x7ee002814109ad))) (q (q (w 0x9c407282f113f1 0x69c0d487df0f76 0x7ea106c0050312 0x7a2107c933158e) (w 0x374331846503da 0x2e441e18cdd096e 0x62428a81a915b2 0x374232820e8443)) (q (w 0x20d447884b704ff 0x8845c883c319ba 0x2a8428b8ad90312 0xce4537422189f6) (w 0x198c41c87ba8507 0x2b640c481a919ba 0x207c27d8aa1131e 0xa6e0028b91115a)))) (q (q (q (w 0x42a154c33902f9 0x1f0a085c0dd17b2 0x61c58480a304f2 0x1441388f11b0e) (w 0xf546c88414830f 0x63c40342c9800a 0x64c3e942e3904e 0x34fc18c8a6e861f)) (q (w 0x295c39a87930b0a 0x19846d2895f128a 0x3621b9c0050b36 0x267457640d98672) (w 0xe7e45287ff0116 0xfce0028ded1749 0x148c2078ab50a0d 0x147214415986a))) (q (q (w 0x1ba42ff8ba68873 0x198c1a08c610e46 0x38f4700443b800a 0x2f246a7443d800a) (w 0x190432285ff0aca 0x63c21d82eb087a 0x231441188031bde 0x36441f9443b91a6)) (q (w 0x10f621c86630672 0x197417986f318c1 0x1447786631112 0x141c0c38b748887) (w 0xd6c22184db1542 0x209c403818f0146 0x10e4697843b087a 0xcc1324187800a)))))) (q (q (q (q (q (w 0x12fc230827915b2 0x1b406e87d106b6 0x363458482110146 0x27dc0c782c9169e) (w 0x1cdc4ad8815106a 0x20c002890f1a7e 0x10e421d818711e2 0xc0c1b041879a5e)) (q (w 0x90c12b86411656 0x164c2ee85710be2 0x10142f28a890b1e 0x34942838515081e) (w 0x61c20a8b01093a 0x61e21c83131a5e 0xb265a78ac70f3d 0x24ba110c3130441))) (q (q (w 0x10ee0028dab01ca 0x10ec442835b19f1 0x263c0c481a70fc6 0x2e440a083390cc6) (w 0x10f646988c51046 0xaa45c88ddd0d31 0xfca154c0050cc6 0x50433184438672)) (q (w 0x263c1ad81890552 0x3940e942a99722 0x209c3f388890cc6 0x69c0c4835b0552) (w 0x33e45c8898f0352 0x30c581891a83a7 0x225c6988865172a 0x14133835b04ee)))) (q (q (q (w 0x72c5998b6a8553 0xaa41b0827d05ca 0x1b2c60989770b66 0x119425d84b71672) (w 0x2c2434f89d303f6 0x23c441a87d10282 0x3014189843d03a6 0x6a40d3818909f6)) (q (w 0x10e41108b91131e 0x18645ac4187830e 0x74e0028c4a8397 0x38f2110cac71a7d) (w 0x127458042a9800a 0x118e2058b74887b 0x118a23bc40f1511 0x1f2265c4051712))) (q (q (w 0xce470b44e195de 0xdce1ea837289cb 0x40427d84ff153d 0x31841ae8a4119ea) (w 0x110c09b865d0de6 0x142e0028187032e 0x143640783731019 0xdcc287c2710f91)) (q (w 0x1bcc52085130a42 0x144600281970cba 0x40425f83a11c5d 0xd742b681890a22) (w 0x13fc27d850b0312 0x139422181370a1a 0x61c0cb8b0f138a 0xdcc4164101800a))))) (q (q (q (q (w 0x27142728101105e 0x140c38197161e 0xdce002872c8203 0x65c08081410885) (w 0xed44c54101830e 0x243419c850b9722 0xf5442988f51212 0x1354272850d06ee)) (q (w 0x1bcc4e989c5026e 0x65c32e8b0f0886 0x2ad45af8465000a 0x4060c38101057e) (w 0x65c0808b1301b1 0xfca080c005030e 0x200a221c341026e 0x110c37989c50a16))) (q (q (w 0x22bc463865d161e 0x234400283391086 0x2fba285c197119a 0x8f45e783fd07fe) (w 0xd7444882f30a42 0xed40a0860b105e 0x2e441f986530ca2 0x15f445d880f0672)) (q (w 0x1bcc22181010a16 0x2c3c4e289d30cba 0x61c0cb895f0e26 0x75c6014511800a) (w 0xd7429c853d0ffa 0x36442d3860d071a 0x262c2a981450286 0x202c1f986530ca2)))) (q (q (w 0x1fe44008339188a 0x40428584151012 0x271432e86f30886 0x65c4d48a7b161e) (w 0x50e0028511030e 0x213c5c883b517ad 0x147c5a34145916e 0x262c33d838d0e8a)) (q (w 0x5142a989231242 0x30d42d3852f188a 0x19442cc860d0c16 0x1bcc2be85e30ca6) (w 0x29ec58789c50cba 0xa2c0051352 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,95),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,8892371089404626256054),(21,1094501713648107550),(23,127008761372807),(25,128106460790951),(26,837755302798901281),(39,118210789040295),(40,4746623651378161915606843670446138),(41,114363102224523),(43,1094495120404078731),(44,5132063720829809803317181830267030),(49,138554572284025),(50,117660227911766),(57,100949106390483070995275783),(61,193138594659002634868287946758),(62,104581381609640746623664154),(63,596749970715936040035852312712),(64,1040445877024596103),(65,9298140883638609731611),(69,114857251103395487123996730),(73,927837191354318991),(74,13577366650333038239821),(81,1425502),(86,9335137998015349260457),(94,128657491869899),(95,132505043984537),(99,111230030769545052141977658),(100,1103483621920210973),(104,8966158071747718054092),(107,6789217058629136621718),(108,114856808354507320143331387),(112,63145348290971402350547985950191345693),(124,118477903405421912725274630),(128,5111781311830584095169205815451707),(133,69291121041790809157236568793710542871),(148,123615100178952994481725446),(149,1058466323049701515),(153,13651113095330943262770),(161,343045836853340644094989526604085071667259),(162,2709860443272017844121417697061927873424097339),(163,1825580289944514897476308764278790),(165,8966104026352293486731),(170,837756402579759239),(171,981871590655615111),(172,981886983952629915),(173,14228791503),(177,139104932528309),(178,1094495120404373705),(183,8966135553199758000274),(185,63145347830456800377844448818769518618),(190,74960116142588953004081182),(191,1121523858953175072),(192,14429577351),(195,76171292838828832242384955),(197,711654513233231905),(203,136355549028477),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,9187577560622265974936),(226,85771570913311),(227,74962367019223544285446278),(229,1121529914053157045),(231,194621209362531),(233,68723436552224),(236,1324087979945549830),(237,1324114368224616454),(238,9187577560622870315189),(240,1058466322915647630),(241,113813010899089),(243,819750800968704134),(244,70730204155700337332338718),(245,1049465169229701254),(246,4422075381112613579960434238414870),(249,7302553858654636807934968194465862),(253,1558295504352665631),(259,128105185681579),(262,3772926850426921886609963504558111),(263,3357676749022323531798),(267,1342104577746755594),(268,1342130966025822218),(269,75264598370525719458685079),(272,1292591923034972186),(275,1058470170803527819),(276,837765199746654346),(277,1053937981860438154),(278,1053944578930204810),(282,16309092526),(285,11843327642267988451354),(296,1121528813870096557),(313,277328793864097631546246447120),(317,1040449725315235974),(319,7785206092680902475807),(320,131953275027600),(321,1711436585461702715),(323,2028404386284037923462673126735878),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,282270278373146871828672757766),(333,5111763977949249885291113175703610),(334,2515308503280075520234416035397666),(336,1099011913835569335),(339,837769598330101906),(340,183),(341,1414199006430904346),(351,15705358563),(352,134702188298408),(356,3357640720225304567822),(368,120410348306460),(369,981871590655082529),(371,38689869460746878073749542),(372,69823399119559065517736070),(384,614054529363309102598229131288),(391,702645106968354844),(392,3449203),(402,139104932962536),(403,8707921672962785788108),(406,576512435457507354),(414,1058462474557808840),(422,2515266397298923014271456770277404),(424,4243161012353010024470),(425,9150422813659485626426),(441,316950433158366403387655315516),(447,277328795044833386145847509058),(453,7017998479299016757760075512365062),(459,12027664488512367419398),(460,14462706763836066160646),(463,5111761502068101268229460528152607),(466,1121524415823773900),(470,9298280542513844240584),(471,9187523510829667803318),(472,599232500292500700848365093064),(476,891425031574052344718489354278),(494,12175256455500821782538),(495,6775141880085588885621298107613254),(498,8966153565948933161160),(500,100949254004974105169363023),(505,73446966471071577236004890),(512,68457777383735339923533166140278956061),(516,62871706699349633019265160),(518,9150404799260976144438),(520,130302598029450),(522,76171292811814381505069212),(529,9187559530829721493704),(532,133605361377489),(540,159),(541,38687840084672552508801049),(542,1035946126091075784),(543,247613398288011824690650169360),(544,14610325754071552163856),(545,8965694149300729634845),(555,14228791441),(556,132505379938449),(559,1085494517279621265),(561,16174915760),(570,8670956118424497135763),(571,9150670554527931408584),(572,12470512453668838203410),(573,986406530055807183),(575,1711436585461702685),(588,75264229273503114548084790),(591,134704336044232),(598,1117024664621293736),(599,12617969311018801094687),(604,1139547611097530576),(608,1135044011537342665),(613,132506923409581),(621,75264598474116210959696072),(624,623992510003987342393548193818),(626,7707939643711617773674651571568699),(633,16980336840),(634,14698479773),(642,16980181149),(644,4722789853673432547357),(645,614091710584455170701736394811),(646,594281946773377138742182502428),(647,1053921485226065969),(648,343045836853340644094989386990296995946555),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(658,16242262243),(659,16242229475),(660,837771247731761298),(674,224308023345251),(676,1085496716705767594),(679,139102651015367),(682,9187573055373639852232),(684,2454431560583041301546289728946210),(688,2271889873848535090615370251567138),(689,136904701452472),(694,14228390033),(700,316950433268988321034756644893),(703,114363102445727),(710,117570471175457090184601610),(714,38689869442725882091987023),(724,14905473674646081077292),(725,2515288693821595256373964144181282),(726,13429788193594314154028),(734,9335151511563211866284),(735,136905372786872),(740,4722888963654916227154),(752,1666466566462398514),(754,1085496718383546573),(758,1878064824006098994),(761,134705611301043),(775,2434178864865948503441732438204450),(776,7627107077052457967525339045756980),(777,921139219441970303187357696050),(788,9335169527061367193780),(790,614091105900292572028834799814),(792,596757224307841808043638653062),(799,1121530463808970936),(801,136905574121529),(811,1139543211574272176),(814,28992077918),(821,14351864145614343323654),(823,14499438098204019736582),(824,1540282755446235158),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,69521130771167260804972683),(831,3449143),(832,792729752825872427),(833,3514655),(834,3547451),(835,9187577560622870315190),(836,2269453),(837,1085495067773624465),(839,2028466291749516060052333485178886),(841,11806492734449621663761),(843,3416349),(844,136905372541104),(845,3547421),(846,14020646993490135195708),(850,1441220604195110944),(851,38688983890906357032017937),(852,14499591230488700059682),(854,14794739135668052885538),(855,4125806661722910743014263376384913609589063714),(856,3187015),(857,139104933011640),(858,10884029392041627942946),(860,139104932995280),(862,30225285546889652440727562),(863,136903493353653),(866,118211460325511),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(871,3039543),(872,1139543208688459933),(873,1292563883072208918),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(878,13892845713),(881,4722789854223926706202),(882,927827293534535741),(883,711649014735487006),(888,316941061880069820791631560718),(889,3547457),(890,132502963200081),(891,1612413468148555846),(892,14647165200672710262850),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3318091),(897,1116992772810154000),(898,3712072192162342348069982219485208),(900,1139547611030405333),(901,1058472916629209118),(904,138555177189608),(905,3514703),(906,139103724757191),(907,38689869402176441069002778),(908,576519582283087951),(909,13872496542763753201720),(911,3383639),(913,563013729122713632),(915,3514711),(919,4746653365566915466453483746058440),(922,3514715),(924,1089951383434608754),(925,1080944184179867760),(926,1116972981198831736),(927,1053922586415644778),(928,10551929453568162258970),(931,11585118278274758623261),(933,10551947485558790660121),(934,11585118260681968443421),(937,15089945614031377539106),(938,3357640720225304567830),(941,3383659),(942,3416427),(943,32342381659918175750930474),(944,1049465722005807314),(945,15089999657227509891106),(950,626470808782878213465190285513),(951,601707171482019217629267410998),(953,3416435),(954,10738704529),(961,4722762847470307696671),(964,3449209),(965,16443343048),(967,14161633480),(968,129758144512205),(970,4722929494952654913596),(971,122408203798455938494070850),(973,576529479565557820),(975,1558295503815794719),(976,117570471193471488694116358),(977,4722789854223926640666),(978,1711502557166149692),(979,9298240006267967594703),(980,12416606363),(981,1414162721943052317),(986,1139540462124204220),(987,69521130735134064464044180),(1004,684627416971264024),(1010,264946674384197307520698761233),(1036,9298244509316563935374),(1051,1089990971021189321),(1054,819735405792378934),(1056,837749804301860922),(1059,1139547611097276592),(1060,139104932995248),(1062,981864992377716826),(1068,579425459663930110651060027592),(1070,623996742093032377856596467912),(1072,614091710621479308325842731142),(1074,1135006073687965820),(1079,14362001438),(1081,1040445877025063113),(1082,16175030481),(1084,12765570287405265018909),(1136,16616688732437931716369072554770653190),(1166,133605361377478),(1167,86441664338046867269173273),(1169,196819561537571),(1170,113813011112078),(1171,837771247530205330),(1172,3383655),(1173,3383583),(1174,2629919),(1176,576512433376854048),(1177,10551947470165694996502),(1179,1058459725644046478),(1183,1094503917638443206),(1184,4464634545523806421080),(1185,8486484160886587252763),(1186,27717009502),(1187,4722911482202540408888),(1188,1135039612953878729),(1189,594245071879327059109264850984),(1190,3481959),(1191,1121514518809747640),(1192,4722911475605470642232),(1193,118211526967441),(1194,1085496717980852429),(1195,13614052928362477994001),(1196,116562259992721),(1197,3547423),(1198,9039999100585275711690),(1199,28723642462),(1200,1080949679992578107),(1201,792347517355773034457127649312),(1202,12281397278),(1203,118210788794503),(1204,117653515804703),(1206,113812742217870),(1207,9187573052624927908041),(1208,1135043461982617785),(1209,118211527385238),(1211,72846340956976084891861126),(1212,1711436585998639164),(1213,139104596893867),(1214,2629947),(1215,1139543212648366288),(1216,1139543212648317130),(1217,316941062027643773381307973646),(1218,16174932128),(1219,136905574195401),(1221,63144820480378256494269469948987801634),(1222,3481935),(1223,16174882976),(1224,4722929496597962424349),(1226,114859759901063630058643488),(1227,3383643),(1228,2842939),(1229,2580767),(1231,1134987379708313724),(1232,14698553551),(1233,16980254927),(1234,16980238496),(1235,1040449725382910154),(1236,28186771550),(1237,2072776),(1238,1139530563230318670),(1242,2629943),(1244,3449175),(1245,2810143),(1246,264950604278852041168223092815),(1247,2547999),(1248,1396217599444312114),(1249,108207347069405839422177310),(1250,3416445),(1251,14315123807345938333762),(1253,1062978718233223343),(1254,1139547611231699122),(1255,1094504467595583658),(1256,16980517073),(1257,3416411),(1258,4219253764885110406635521900691482),(1259,4243161012903638253594),(1260,1134993976173994014),(1261,9335174030106943537182),(1262,136350046101534),(1263,139104932995305),(1264,139104932995256),(1265,968388282987126926),(1266,136353804197974),(1267,139104933011688),(1268,139104933011625),(1269,7932928698149116207240),(1270,16712106041),(1272,62871780463815627174445190),(1274,8486484121853924925523),(1275,138548934582331),(1277,1035930179346415677),(1278,1089973374874959933),(1279,116009685147786),(1281,13208413754460270542886),(1284,8633787858466026315806),(1285,8929278060856559296542),(1286,118211795402899),(1288,9335169526511208620205),(1289,4722789838828884639758),(1291,129206173802669),(1292,9335174031210683621558),(1293,8634058125027579117706),(1295,833263249520951440),(1297,1445725857519665212),(1298,3121515),(1300,549957784193497929607120731413282958934050),(1302,950361788171845811),(1303,127008023134415),(1305,2028404384168011861222355525255174),(1306,9298275992726473170974),(1308,1117021357562339383),(1309,13651153631026661179442),(1312,136351656902713),(1313,132505379938511),(1314,3121467),(1316,1058466322848465038),(1318,11806492734450561318944),(1320,1139543212648317098),(1321,13651108582383788974135),(1323,3481963),(1324,11585073225236054728730),(1325,932341339932188702),(1326,563001634427650090),(1327,1085497268072218825),(1328,132505110683753),(1331,2028466290842674116885172300431366),(1332,1139543212648169648),(1335,1711436585461702716),(1336,118211393167510),(1337,118211191832711),(1338,118211393192086),(1339,1094495120404332698),(1341,3449191),(1342,1040449725315760270),(1343,968390482010407111),(1344,1703969),(1346,936862535503962271),(1348,9150670557827942711496),(1350,1794248),(1352,16711614569),(1353,833265998635532440),(1354,1121530463741853896),(1355,132505044336838),(1356,7896026205551489114135),(1357,1135044011469906035),(1359,1040449725651320982),(1360,16174973137),(1366,896342341883292443312474710090),(1369,133605361377430),(1370,16309305557),(1371,133605831172309),(1372,1058466322915647686),(1373,1094503917571096746),(1374,136905573867689),(1375,16712106153),(1377,120410617782426),(1378,10551929440923711389721),(1379,2842911),(1380,4612231017210527285304),(1381,1121528814205984976),(1382,16980451527),(1383,1950089428668399638),(1384,127007620407462),(1385,1099011915513651410),(1386,26296202859679909463449614),(1387,1441220603993653277),(1388,1135039612953886928),(1389,13356005721448725102666),(1390,62871485144761566481203340),(1391,109413823348873),(1392,1121528813870252208),(1393,931042135182645058132356423741),(1394,28455207006),(1395,4612194984016132948048),(1396,132506722099376),(1397,931027632500442595834974175257),(1398,12765628834200219279389),(1399,23287824478),(1400,3948044634570608992298),(1401,86441664356061815668711446),(1402,981871590654828571),(1403,35063091961365645899743306),(1404,986403230916870298),(1405,1139539913509298381),(1407,26296202859679909463449626),(1408,1035946125889749192),(1410,8486466158589753508040),(1411,284753715345052483775252078606),(1412,10551893412126692425745),(1413,37783396497502685851615326),(1414,38689094625413994817773590),(1415,27918336094),(1416,1135044011537080521),(1417,25569525854),(1418,576529479565672542),(1419,15200693646216236204092),(1420,4722789853673566847002),(1421,4722789838828884672534),(1422,98968060395688),(1423,14020102025498287628317),(1424,118211392749703),(1425,11437373169657520209951),(1426,1121530463809020113),(1428,86441553801710807428620317),(1429,124806650757288),(1430,13208413748962376736809),(1431,1121528814205788361),(1432,13959897233),(1434,4722789852024635015190),(1435,133605831123122),(1437,2535600816102142132265419658395682),(1438,15906537672),(1439,136905573720217),(1440,114363102478471),(1441,1135039063265132746),(1442,262473513392650549699564290058),(1443,13208413754460270772294),(1444,1558295504352436253),(1445,136904701657257),(1446,9187577560622870356153),(1447,10551947470165694996494),(1448,119861130453138),(1449,14020088512500852023325),(1450,8560329705974331457736),(1451,1040455772629491847),(1452,136905574195431),(1453,1950129011422593056),(1454,123615100291544634567647238),(1455,9298276039463033012434),(1456,11806492700365767835677),(1457,96718788480621196274278425),(1458,10551929453568162258958),(1459,14362820694),(1462,1121528264047263861),(1463,1139547611097555113),(1464,1441220608355901472),(1465,9003105606939157643476),(1467,76473708761179823500034248),(1468,13577380161132188794897),(1469,1121529911972421813),(1470,1711543788650274848),(1471,614073271440088721703009779742),(1473,8634058125577939419334),(1474,9298244509318241714380),(1475,282280554205729115229634494482),(1476,129206173704365),(1477,122407096840658888262115334),(1478,1121529914053157077),(1479,1094501717474189519),(1480,1638557),(1481,1711438235534458909),(1482,544987235649716256),(1484,139104060121269),(1485,111829881547431942942285874),(1486,11806492700365566509081),(1488,12507189738243388162054),(1489,98967724851368),(1491,8377239354493023089999500712058906),(1493,2454453842596057850413397265711122),(1494,819754099772031030),(1495,9298280541963685781712),(1496,12618090910408166268998),(1498,1010267275345448851108805279782),(1499,1292603465826500640),(1500,1044962120431968431),(1501,4612231017207439818781),(1502,8560329705972183711912),(1503,76171292834334579537576138),(1505,1121530463137849543),(1506,14428987415),(1507,11806492698715963465745),(1509,13318846477486608433158),(1510,76473450479738995181469900),(1512,86441664446133808216064017),(1513,4722722284834474115089),(1514,4722789853673969418269),(1517,16711614581),(1520,13208337187768711700559),(1521,12618090908207934595091),(1522,14429085719),(1524,7932676464130564243479),(1525,4722789871267900284957),(1528,9335137998015014060238),(1529,118211594150041),(1530,1558361483170791515),(1532,8855486620551492485288),(1535,1089990971021230278),(1536,1089998118048161993),(1539,14430126103),(1540,118211594166431),(1541,1121523315976626377),(1542,118210789040281),(1543,1040449725651370188),(1544,76171477315286115515269330),(1545,132506990485703),(1546,132506990485680),(1547,118210788843673),(1549,1094504467595583690),(1550,7627107077052457967525339046019156),(1551,1139544311555875029),(1552,1139544311555596466),(1553,1139544862318100653),(1554,1085496717980950733),(1555,14429634631),(1560,1121529913046376658),(1561,127008761258150),(1562,8966180598543021719758),(1563,127008022642823),(1565,9335137998014275797193),(1567,5132051339918259620950751416254652),(1568,1855553418979311648),(1569,1657386792259280913),(1570,11806479223655571611689),(1571,19949416044135956002979846),(1573,563001634427633696),(1574,1085485721589465289),(1575,1089990971021205705),(1576,1121528814004502732),(1577,1121523315976560841),(1578,133605092409491),(1579,1135044011537342695),(1581,9298280542511964815540),(1582,133606368133333),(1583,3357699279667662995478),(1584,11806492736649853075488),(1585,1058466322848276625),(1586,828762947891413043),(1588,127008761233513),(1589,129207783759947),(1590,139104932921557),(1591,797232803033186448),(1592,14295613568),(1593,1139543212648366292),(1594,86441553801713007995387935),(1598,1139543212648112304),(1599,41875712504042078660114793304267882552),(1601,13208332681419164295238),(1603,13355924648406880313355),(1605,136904701190297),(1606,9187316319954551423129),(1609,14228775072),(1610,12215115830),(1611,932356186829086859),(1612,1094492920844198035),(1614,12214255646),(1615,1044962122311000233),(1616,936862535235526815),(1617,71032730812578761746538634),(1618,13208386729564038815782),(1619,1139543210836074669),(1620,10551947455322220896270),(1621,968388282986668167),(1622,13651113095330338922551),(1623,12212194965348715659298),(1625,118210788909194),(1627,98416425255046),(1628,8966135548799832473746),(1629,1094498968963571890),(1630,73450582456316567458594962),(1632,8523413684433464967302),(1633,11806492700365230940177),(1634,6789122481387425939603),(1636,1040455773166624934),(1637,986402131404865678),(1640,111829918476942290041921591),(1641,129206173147179),(1642,11437499272096421175334),(1643,127008023109782),(1644,1058466322848104590),(1646,128107534688406),(1647,1121530460318908568),(1648,8634058129426230091926),(1649,9298194954321929101383),(1650,1121528813870399654),(1652,14027448477),(1653,13892845725),(1654,8634058074443668545626),(1655,1049465171377447046),(1656,16711852216),(1657,1121528814205796553),(1658,1116992773615460380),(1659,129207784546474),(1662,7600896314770914394139),(1663,8855274911783164182555),(1664,1085496717980573866),(1665,11806492698165737947153),(1666,138554572284028),(1667,1089970077414260850),(1668,837768498281513018),(1670,810742502202261534),(1671,495226796502223161188336926854),(1672,1094503917571063974),(1673,1094503917638443174),(1674,1139539913509036205),(1675,132506722140336),(1676,1139543212648366256),(1677,12322906976431257542726),(1678,6774904225824438227951665614864398),(1679,9187577528733475963032),(1682,1135026967093182620),(1683,1139547611231781052),(1684,8486321992267675230262),(1685,2028466291749516073564784185065478),(1686,1058470170803527855),(1687,138553096478876),(1688,7933045807683017572498),(1690,1085496717980590253),(1691,63140865388220204789723465664258441250),(1692,13577348635934797389872),(1693,7416311777694326096017),(1694,1121528814205984944),(1695,1558304301049831450),(1696,1139544862318485692),(1697,117269494108169190139822114),(1698,9298276032309361516649),(1699,626472622208528154501192302766),(1700,1765440743427858438),(1702,13355924648408021327914),(1703,4612208486017445126173),(1704,1819518574713471015),(1705,62871780364736984255660168),(1706,133606435250389),(1707,13651113095330339184727),(1708,9335169527061702738093),(1709,98967590600871),(1711,30225396254380090508771338),(1713,113643749955257346237980728),(1714,1099011914909573335),(1715,133605361377415),(1716,139104932765880),(1717,136903225057464),(1718,7932924197298468274200),(1719,1878064824006230066),(1720,247604330274300416515931127814),(1721,563016481593081916),(1722,8486430102296889712670),(1723,71032878391039350506381512),(1724,1040418382992457758),(1725,11437499272096421175318),(1726,1053941280395296874),(1727,98967590625448),(1728,10671554584),(1729,927840490828922958),(1730,9335137981520594567344),(1731,981870484633411611),(1732,708167594684214036332414230542),(1733,75264524642109965081100456),(1734,32342123337929553864810518),(1735,963853886832238615),(1736,711654509138894875),(1738,6862891406993494630427),(1739,963870386016215063),(1740,15385066492666975608861),(1741,1035926881885814886),(1742,1085495067438088337),(1744,1094495120404390089),(1745,1094502817254269082),(1747,11437373169657520111647),(1748,86441664356074460052430873),(1749,11806492700915456532505),(1750,94911671576630870917136428),(1751,122105824769582096451960866),(1752,711652309847171095),(1753,9187311814154826997899),(1754,1292583126337576989),(1755,96723363809080383468142640),(1756,16644964481),(1757,837769598330101899),(1758,1035914785915191329),(1759,9187406391946964574286),(1760,12322888959833724805134),(1761,13959946393),(1762,208915598770236),(1763,136902688047273),(1764,1324114368224616471),(1765,1121512869139513513),(1766,12765664862997775114269),(1767,1914089222441812010),(1768,38689094571355955815170065),(1770,10537345169),(1771,38690090848697360352739384),(1772,71335294263840300300902575),(1773,1441253597463445536),(1775,139104932503705),(1776,4612194984015730294826),(1777,1135039057962598461),(1778,8855419025868774957083),(1780,132506990280849),(1781,41875732783973988844894913459260096719),(1783,8043708243427744768027),(1784,8043744286519219970071),(1785,6863008500583537827867),(1786,1085494517749383337),(1787,1855580361846095904),(1788,136905506594969),(1789,13208332681419566997542),(1790,16616688715104353277841031299877453839),(1792,1117005969499996217),(1793,1080962878159519856),(1794,122407096840672632358789126),(1795,98967926169768),(1796,73450582451812417672675496),(1797,7626800101776549144912080545464376),(1798,8966099522201434030248),(1799,708177872841491411418101317646),(1800,6862891436128740794384),(1802,9150566947541339070491),(1804,9298140900131283918875),(1806,8043618171433854951451),(1807,708167594684214036332414230550),(1808,4722929496602325114974),(1811,130304208887976),(1813,8855148809893817745441),(1814,100949475365900790123339790),(1816,1540348726613663766),(1818,8486484144393913065499),(1819,9298253506070055223452),(1820,8966153568148090634440),(1821,1139497027656360073),(1822,1499230),(1823,1139547059864403996),(1824,2312442299146564760276648040136722),(1825,1302622),(1832,927825091356794911),(1841,936862535571259531),(1846,133605092925590),(1847,1094492920978464918),(1848,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146088bf5177d 0x142c19c81448a27 0x14440c381970202 0x117428b41438286) (w 0x36ba288c19f028b 0x1cc6db81f91c0a 0x1f3c13884371886 0x169c48288330a22)) (q (w 0x194c32885130282 0xce427d84ff07e6 0x23ec48988131722 0x1da40a1885f117e) (w 0x1bcc4e989c50e26 0x2c3c4af89450886 0x40428581970cba 0xb5a039c005030e))) (q (q (w 0xf7a0a1c2f503aa 0x7044738701071a 0x16642d3860d186a 0x194c328837d086a) (w 0x27143898c451316 0x1974587895f0de6 0x212c47288b30afa 0x65c0028339118a)) (q (w 0x61c08088ef11d6 0xe9431e407380e6 0x17fc080c4fb09fe 0x139428683390ca2) (w 0x61c5878443138a 0x10520cbc00500e6 0x1cc0cb896f1722 0x2a5419c87a4832f)))) (q (q (q (w 0xce432842f59a5e 0xf1c5408c60871b 0x17fc320863d05d6 0x271432e86f30ca2) (w 0x2e4419c8005161e 0x1458789c505ea 0x65e0c38073032e 0x15ac1d085f10a8d)) (q (w 0x4045c88c0f05eb 0x30c49343a589fe 0x65e331819687bf 0xfce31e85410be9) (w 0x209c4448da90fcd 0x1f0c1af835b0356 0x62435282710146 0xfcc25b44e5800a))) (q (q (w 0x142e24e83f38942 0x1e74379895b09c9 0x201c20a8d2501b2 0x61c28583a511d6) (w 0x1e6a06cc19700e6 0x19846978a950bfe 0x36419c818711d6 0x3660028073032e)) (q (w 0x6a43e182711895 0x36da1d2c0050312 0xbac13885ff1446 0xf1c6b587c30c7a) (w 0x2e441d2851708ae 0x198403980d909f6 0x65c19c818711d6 0x105404184e080e7))))) (q (q (q (q (w 0x61c03989150cd2 0x144c48740d9800a 0x14587871913a6 0x65c17a8100832f) (w 0x13fc5c88c0f08ca 0x23c446980d909f6 0x61c03989150cd2 0x1194577887881b3)) (q (w 0x23c469788151602 0x3640c389150cd2 0x512080c00500e6 0x1da462187d10352) (w 0x19a44698d45128a 0x2f1a0cbc005122a 0x197413887f50de6 0x35ac3e88c1705d6))) (q (q (w 0x67c28b84570782 0x65c27d89150cd2 0x1cc06c81011722 0x1f4206cc005030e) (w 0x19a40c481a90d4e 0x1f440ca86a6832f 0x20d40cb851708ae 0x234c08084fb01b2)) (q (w 0x61c48a866911e2 0x63c187407380e6 0x40600280a281b3 0x20320c3c3d515b5) (w 0x274c002871910f2 0x310a0cbc005161e 0x239c47587c30aa6 0x25140cb876911de)))) (q (q (q (w 0x330c3e142f5800a 0x19740cb86f3100e 0x2841e6430f800a 0x28622f85670742) (w 0x3742328e1f03d1 0xe960028cdd0d96 0x1a0c1d2868b0145 0x144c7818912be)) (q (w 0x263c55081ad0142 0x153402780248143 0x13862b383a1009f 0x37bc4118be903d9) (w 0x7b60028313118a 0x99c2fa8465061d 0x13e42ec8d170caa 0x257c34183a50a02))) (q (q (w 0x6ac27082bf03da 0x2a844c781890142 0x1cc28089ab09f2 0x2f52050c0050872) (w 0x234440187e305fe 0x37470f430f800a 0x34fc232882d0976 0x2c3c4e98d91032e)) (q (w 0x65e002895f0d06 0x23bc3f38b63100d 0x1432e86f3032e 0x5140c5430f861e) (w 0x2c220a2c30f0312 0x1a0c41387c31b0e 0x7b4002895f032e 0x65e22e8b308317)))))) (q (q (q (q (q (w 0x7b641181950f7d 0x1ac129824f0cb1 0x97c13185f100ba 0xf1c568854713fe) (w 0x28c17a89730782 0xf0425b846503da 0x65c0c581890a2e 0x10e40ac80a1028a)) (q (w 0x14044d584fd017a 0x28600280730626 0x23ba0a2c66711a1 0x9fc365418b8cce) (w 0xe8c4b3424f99ba 0x17424481bb04ff 0x95c12e85f50bee 0x345c03581ad0caa))) (q (q (w 0x404508868b0bb2 0x5644ee82bf049e 0x263c21c84e10312 0x2840c58db91542) (w 0x13f427c85011356 0x28605e831300e6 0x12ec65c80c30bf9 0x14369817482b3)) (q (w 0xbd613c845e8377 0x47e06a80ff023d 0x1c12187c2f31755 0xcdc5bf836d05fe) (w 0x37458687f71066 0x1bcc26b84650976 0x1294587865d13a6 0xe8e21c80051b22)))) (q (q (q (w 0x31cc4d58567049d 0xe8c6dc89dd09f2 0x28605080730872 0x282127c7810c21) (w 0xc3a050c0730a02 0x8c40af836d056a 0x24c434b86f30166 0x197458d86e30f46)) (q (w 0x361c0028337161e 0x14044038439104e 0x28447288ef0316 0x19ca050c0730bc6) (w 0x263c4d542b585f6 0x10e46c8832c861f 0x145c1e084b708ca 0x2840c480731356))) (q (q (w 0xe8e0398501000a 0x1f0a1d2c30f1b71 0x145c40384570336 0xe941d184f90a02) (w 0x28603980a10312 0x86c2fb82df0385 0xf1c66e82bf0a2e 0x18f435989ab0ad6)) (q (w 0x1cc05082df8c2a 0xe9630a8b4c8747 0x1cdc19b866916b5 0x83c26b87f7105e) (w 0x2bca22fc0051b22 0x209c19b8669176e 0x60c22f880711d6 0x337428b80dd0312))))) (q (q (q (q (w 0x18f44d5856f078e 0x1435982eb0c2a 0xe94365850108ca 0x185431e86b30746) (w 0xafa039c0730142 0xe1a050c159181e 0xe8e2d78c3f1876 0x2e9a1d2cd910641)) (q (w 0x246a22fc005026e 0x2592270c6630cce 0x1ba4440899715da 0x118c1338ad7172a) (w 0x22ac3ef82ff000a 0x226c45288ad0ffe 0x142e1ab823489cb 0x141c692818909ca))) (q (q (w 0x1f92272c0731a5e 0x1ffc40f87bb025e 0x2c3a286c89b114a 0x142c28645119b32) (w 0x62427281a10356 0x139669780731a4a 0x14360028e430221 0x1ac129824b0bb5)) (q (w 0xcac194809300ba 0x14345f9805106ae 0x2e14172843108c2 0x32dc06183890a82) (w 0x17e425d84b71602 0x12742508ab514e6 0x34bc03984e5070a 0x14640c34051817a)))) (q (q (q (w 0x1e4c232875b16be 0x229c1a5808b06e6 0x226c45288ad0ffe 0x34bc039850b09c2) (w 0x6643fb405d80a2 0x234a035c0d90faa 0x144441a408b8dca 0x24e002834b121e)) (q (w 0x2c6a05ecd2f0a15 0x3660028b0f0216 0x4bc40a87951019 0x140be80d91bca) (w 0x20bc589847e81b3 0x140c78835105a 0x1d742ff8aac8217 0xf545878e210e32))) (q (q (w 0x200c406880f0333 0x14270810b102a 0x61c512847e8217 0x229445687ff114e) (w 0x2cd43fe424b9136 0x364045809319ea 0x22e00284e106b2 0xa8404583590215)) (q (w 0x146406e82850496 0x128455a84bb0bf2 0x1cc028805d093a 0x10e45f5881e80a3) (w 0x10546978b0108ca 0x138400280730ffe 0x272c11a405d80a2 0x141c207840500ba))))))) (q (q (q (q (q (q (w 0x34bc0288415087a 0x1760c7881480a3 0x14403980bd113d 0x22e002819880a3) (w 0x17fc32082eb15ad 0x265c37987930ca2 0x198c1a584d50e6e 0x229445687ff07aa)) (q (w 0x24e002889f1136 0x24a05ec66311e1 0x34940c480730a16 0x2a845d78b0108ca) (w 0x24e0288d2f09b6 0xd7c44d839f103d 0x34bc039823506ae 0x142c44f40938126))) (q (q (w 0x24e69780730126 0x164c23182570469 0x141c2078b010f1e 0x34bc0498415087a) (w 0x3644ae8a9481b3 0x10f43c78507081e 0x14404984151602 0xd5c44f40519a5e)) (q (w 0x1411081768127 0x226c1af829a81b3 0x28c1ab805100e6 0xd5c438410b800a) (w 0xd5c0804199913e 0x8d61ab80a28443 0x226c45286610115 0x1cc11a88ad114e)))) (q (q (q (w 0x3412045c0050216 0x22c049410b8cc6 0x22e045887100e6 0x1eec34180e517a1) (w 0x69c0d4895f0fbe 0x145c40f88810312 0x13ec550835f06b6 0x197c02880051136)) (q (w 0x24e03988ad1156 0x34e43a980950dfd 0xae4305864b0aa6 0x144c4c58e0b1146) (w 0x271437487690f0a 0xbcc587894513a6 0x2264450883f1102 0x229c45688ab0cbe))) (q (q (w 0x2e441da835b000a 0x22c02884fb09fe 0x28c039889b0126 0x140518357000a) (w 0x19140c48dda8117 0x24e2b7898f0d32 0x9c403a81950de1 0x25cc3dd82eb01ba)) (q (w 0x83428b84571ad6 0xd7c40f8093114e 0x197437980a3000a 0x14440889b0cc6) (w 0x2e4427d8073115a 0x14045823500a2 0x662028c0051c7a 0x1c62045c05100e6))))) (q (q (q (q (w 0x227c16f88ab0cce 0x13e40508465114a 0x3740dd409389fa 0xe8461984bf03a2) (w 0x1d43dd40a18a46 0x99c13c80dd1306 0xe8c63e80590662 0x22ac333889b1542)) (q (w 0x166002835f103e 0x1e240ea867b049d 0x1a840dd83470686 0x199c48f80e50876) (w 0x666002818f05e6 0x65c3dd8957018d 0x229c2a981990fbe 0x63c05088a300b2))) (q (q (w 0x178c1af881f025e 0x226c44f883f0c92 0x28c45582f31142 0x16600287ff1102) (w 0x1044053892b1bed 0x36cc0c0812f123e 0x4440d6881f1a4e 0x1f7c0c18cdf061a)) (q (w 0x122433481890436 0xf1c36588a70a2e 0xbac2b78cdd0796 0x25bc3598abd0c7a) (w 0x220444f80590c2a 0x1ffc4d584f909fa 0x22c44d80930a02 0x166110800500e6)))) (q (q (q (w 0x1ce22e81a30a2d 0x219a045c35710d9 0x66c3d8409386ae 0x1419640a18fee) (w 0x16bc3da8a888147 0x1661548058818f 0x1184050c1c50141 0xec20c0c1890a2e)) (q (w 0x66602c8b01087a 0x6ee5a98a450e8d 0x9920e2cc011721 0xb5c133806d03a2) (w 0x256c36a837102f2 0x5d210dc0050de6 0x140bc4175800a 0x5de002817682f3))) (q (q (w 0x13620bdc00502f5 0x1426b4235800a 0x93e00284d48497 0x12ca129c0050961) (w 0x1426e429b800a 0xb96002841c85bf 0x106a195c005083d 0x14210432d800a)) (q (w 0xe7e0028a1286e7 0x2bca1d1c0051591 0x1459a43b1800a 0x105600289448797) (w 0x251a20dc0050af1 0x14585441d800a 0x1086002865c883f 0x2c3a258c0051351)))))) (q (q (q (q (q (w 0x144af44b3800a 0x135e0028ae489ab 0x2c6226cc00515ed 0x1458d44dd800a) (w 0x38600280e089cb 0x2972285c0050ebd 0x1443c450d800a 0x144e0028ae68a23)) (q (w 0x1722173c00505cd 0x14284454b800a 0x155e00289408a13 0x34722bcc005123d) (w 0x1458a457b800a 0x17060028d888b13 0x1b8a2e4c0051ae5 0x146d445cd800a))) (q (q (w 0x17c60028b948b9f 0x5ca305c0051bc1 0x144984173800a 0x189e00287a28c23) (w 0x374231cc0050ce1 0x1438b465b800a 0x19b60028c7e8cbb 0x3882338c0051bad)) (q (w 0x1470f4691800a 0x1aae00289508d4f 0x2c32369c0051c61 0x101c3974005800a) (w 0x101e22785dd160a 0x37439b895b02e9 0xf3c2028a75046a 0xc962b783248dbf)))) (q (q (q (w 0x24620ccca8d0331 0x274435c86e38cc6 0x1c9c12946b98dc6 0x365c54c881c8dc7) (w 0x1bb633188e28dcb 0x225a377c3590359 0x198c3fa46f18cc6 0x1c1633189068e03)) (q (w 0x1c1e5b986191c11 0x191430c82031c19 0x33cc2b7824d0c7a 0x9d408047178d32) (w 0x1cbe33188d28e5b 0x1d262d98b890bb9 0x1c023adc6631069 0x3d407386f1060e))) (q (q (w 0xafc39687068ebf 0x176430b8b3c8e0f 0x2b3c37847678c7a 0x1d7c14282db0ea2) (w 0x19042fc853905d6 0x2ad430b849d0a32 0x164c12b81008ea3 0x103c20284630e0e)) (q (w 0x1cbc1c88751070e 0x1d6c38286b90dda 0x1bc40368ad48e0f 0xbac14282db085a) (w 0x1d4432085f90712 0x10143c785070c2e 0x1bb43ad8707160a 0x15445c885170312))))) (q (q (q (q (w 0x1d9c2b287050ae2 0x2a4c2fc47078d72 0x1d9e30b849d0c82 0x243a383c4390e0d) (w 0x1c5c383476b8cc6 0xe6c31847078d72 0x2e440d481a70ade 0x2a5c3c784b68c63)) (q (w 0x1d6c09786de8e2f 0x2054080818906be 0x14428b86c50c62 0x198c38380bd0d72) (w 0x267c07f8c548dbf 0x2a140f18089035a 0x198c08086df0856 0x14428b86c50c62))) (q (q (w 0x14638380bd0d72 0x1c3c55a8a7b0ded 0x343a318c3cf065a 0x1d9c294800701f6) (w 0x1d4416d83290eb6 0x128c24e85930bf2 0x15443828641157e 0x18c462e86170c7a)) (q (w 0x2c9438285510722 0x185c5c686ed0c7a 0x145455084db0e5e 0x10c422d8461089e) (w 0xa6a028c6b900a2 0x198c43240fb9376 0x1a646798203049a 0x8c1e6420388b6)))) (q (q (q (w 0x1864101402d805a 0x2a342b7863d0c8a 0x18f2028c6b900a2 0x144101c61513be) (w 0x99408042db8d72 0x136e0058d308653 0x14a622a85d3064d 0x92a2e9c9990a21)) (q (w 0xfda318c69f13a6 0x10b421583b309b6 0x5d44998d9489b7 0x1b7e23185068d73) (w 0x332237bc07502f1 0xe9c1f585251966 0x1c3e1af88308e0f 0xcaa383c3ed0e0d))) (q (q (w 0x2f9416f4751978a 0x20c41af887a8ecf 0x71627681c48ee3 0x31823c3c2c50619) (w 0x5da3c6cb4f125a 0x1e560968cc3125a 0x1ce23cdc1091419 0x15bc24f473987da)) (q (w 0x341a24fc6450c82 0x15da312c3870c4a 0x4b40bb457799ba 0x1e963108b588f47) (w 0x936565824d15c1 0x5ec3e0c95b0841 0x1bcc3c9898a8fcb 0x198c19c8421082a)))))))) (q (q (q (q (q (q (q (w 0x20440c787709037 0x271425948399baa 0x1f340ca8770908b 0x64c38747719072) (w 0x1c3e43d87710fe2 0x26aa3b8c46d0145 0x9dc08047f198fa 0x2146218832c9073)) (q (w 0x26f242acac705bd 0xc1c09248658a36 0x22443e581ab006e 0x2ca458480dd0fde) (w 0x4964d581750e96 0x165c04f825918dd 0x1c42434c3eb03c2 0x42c02888718bc6))) (q (q (w 0x39c1a8487789c2 0x1d6c21687010712 0x1440d1809f0356 0x2a3405e844f130a) (w 0x42c27088770ade 0x6b43af87b68347 0x128c5c889850eb6 0xe241a88405070e)) (q (w 0x2c141e78a8d017a 0x113c37688770ade 0x138402885e318ae 0xd7437844a38216) (w 0x128c05f870101d2 0xf3c05e838906a2 0x178c62b8b05151a 0x21dc2b7844f00a2)))) (q (q (q (w 0x128e08584e10dda 0x23c13e8c6f1a01 0x1442f18c570a4e 0x1ffa3afc4e10216) (w 0x170465486f106aa 0x1d7c3ad87b796ca 0x68c251842d00da 0x2e442b889850312)) (q (w 0x256c202867d07ee 0x2c141e7824f0e6e 0x11b42f18c57089e 0x15bc54680bd00a2) (w 0x42c27086ed10ee 0x1d7e3db80bc8347 0x1d7c3ad808f0201 0x2e444c2818900da))) (q (q (w 0x138443b856f151a 0x9c053475f8216 0x1d7c2168cef0946 0x256c0d185dd0822) (w 0x19f4236824f0e6e 0x2a3458280bd079e 0x315c43b856f1722 0x42c02885e3089e)) (q (w 0xfd2013c6ed09c2 0x6843ad40a7880a 0x68e07480f50e02 0x163a208c6631159) (w 0x178c62b8527081e 0x128e270810b00a2 0x4643788b3f0e01 0x26e40af8a590536))))) (q (q (q (q (w 0x1cdc398869b0d0a 0x2054041851113ae 0x2f4236866313ee 0x466270810b00a2) (w 0x4642088ca30201 0x29c25183870942 0xe4429385170312 0x1cbc2f18c570e0a)) (q (w 0x1443768d2f004e 0x3342251c4e10216 0x89c20881190bfe 0xa6c1e787210ee6) (w 0x11b40c481a306a2 0x13840858051017a 0xe1c20787908347 0xd5420881190942))) (q (q (w 0x34bc25181a30de2 0xe4429385170312 0x1442f18c570e0a 0x9c39784e10216) (w 0x130454641198dda 0x42c02885e30232 0x13045c8411989c2 0x42c02885e30232)) (q (w 0x21943b5411989c2 0x15bc54680bd08da 0x1cbc3768ad90aa2 0x178c62b8705004e) (w 0x464270810b00a2 0x149c59283268233 0x178c62b8a8d0942 0x115401384e100a2)))) (q (q (q (w 0x42c08c8aa108b6 0x346c54680bc8347 0x146c29c874f0e26 0x15442b287050722) (w 0x1cbc37684e100a2 0x46422d8431004e 0x89e0d1876b0216 0x103e08588750231)) (q (w 0x346c38689d3049d 0x103c05e846d07aa 0x1bb4270810b00a2 0x46421880270e5e) (w 0x1c1205ec1a30ed6 0x89c05e839116aa 0x46422d81a30a4a 0x138408580510bc6))) (q (q (w 0x9e013872f0dda 0x113c5508c570879 0x1442f180270982 0x302205ec10b09c2) (w 0x9c05e8517093a 0x1b14331899e8233 0x178c2608c570332 0x9c270810b00a2)) (q (w 0xc0c03f81a3817a 0x2b7c38885710f36 0x6b462b81990e2e 0x127425d811b0232) (w 0x2e4425086410a2e 0x178c01384c1017a 0x1fe08584e100a2 0x40403482791aa5)))))) (q (q (q (q (q (w 0x1fc18681cd1b66 0x46c56f8119035a 0x127425084bb0c82 0x15c45c88517070a) (w 0x315c0cc87170e22 0x1442f180270982 0x1a605e810b09c2 0xc2450f808f0359)) (q (w 0x24203fc09f039a 0xc3400780bf04ea 0x6b203fc09f00fe 0x73413e808f13d6) (w 0x27c320862b058e 0xc1c1ae81ac811f 0x68c047807f017f 0x1014215809f0076))) (q (q (w 0x2a3403486df070e 0x66436285171722 0x2f4388857118ae 0x1442f180270982) (w 0x316a03fc10b09c2 0x9f425d81cd0236 0x21c044848f035a 0x10ac04f807f0016)) (q (w 0x1a41c386df080a 0x2a3438881990ae2 0x2f428b8b9118ae 0x1442f180270982) (w 0x2e0a013c10b09c2 0x3264626839b10c2 0x13ac27e89ab106e 0x146013844f0d8a)))) (q (q (q (w 0x13ac10188371355 0x1fe028802700d3 0x109c02a86690e75 0x12fc06286c5085a) (w 0x1fc2a7815b096e 0x108c6dc407f804e 0x1a402840878706 0x146013807f010e)) (q (w 0xb24034c6671155 0x329c32c85f3065e 0x31bc13e815714a2 0x61412e89dd0122) (w 0x15cc1e7806d00aa 0x176454b842d0c5a 0x14046098a5f182a 0x26140c4844f1356))) (q (q (w 0x9c6dc84eb0316 0x37409187f280ff 0xa6c17580cf022e 0x1a6c4dc836902be) (w 0x144439b87310de6 0x199c4098337026e 0x62c4c281890a02 0x2ba413383c50712)) (q (w 0x13f42758b830786 0x36e422780271356 0x245a043c31316ce 0x21c236866716e6) (w 0x62c27c831316ce 0x13ac5c1839d057e 0x113c01389ab09fa 0x88403440879b72))))) (q (q (q (q (w 0x16bc32a8051010e 0x1fe6dc802700fe 0x21e2eb8c6d1485 0x14c11683570455) (w 0x21c013408f8486 0x21c12b8280810f 0x9a043c07f011e 0xfdc582408f9346)) (q (w 0x177c02985b90ade 0x244205ecae10bba 0xc2c0d640cf8cd2 0x45e31e807e8217) (w 0x19a446e846d11d5 0xa6c00e8bca8233 0x2534393853f03e6 0x142c3bb877907b6))) (q (q (w 0x2424480851b0bd2 0x215c45d88f711d6 0x17fc08c866911ba 0x2bc4f380cf022e) (w 0x2c1467781b9076a 0x2e0c1fb83891682 0x13f4108862f00a6 0x1fc043808f017a)) (q (w 0x2e0a043c02700a2 0x13f404380bd8e2a 0x25ea043c027011e 0x15d46bf81230c76) (w 0xa40118ddf01b6 0x27c40d68007005a 0x9c2168261030a 0x32340d6402d80fe)))) (q (q (q (w 0x6841ae830c81b7 0x36e0e4821f01b6 0x35fc114830b0ddd 0x42c6bf40db81b6) (w 0x188c06d821d06be 0xb41e1863d0c8a 0x145c029807f1356 0xb601384f90a02)) (q (w 0x36e18583091afd 0x9c4d1802d010d 0x16e42b78858805b 0x29a42ee8ae10bbe) (w 0x175431d8658810f 0xc94597410b810e 0x1fc091c9ab022f 0x2b345c14157804e))) (q (q (w 0x9c27e807f0c8a 0x26ac2b18526830b 0xb40c285b70b22 0xb6013807f0d66) (w 0x26aa0c2c6691c05 0x1fc01681851b8e 0x1fc0b18157004e 0xf0c2bf402d804e)) (q (w 0x188c18481ad0c7a 0xe1c016851700fe 0x9c28084f909fa 0xf3c542810082c7) (w 0x3a41c480cf06a2 0x1fbc0d683cd13ce 0xc2c104820b1122 0xe1c0b18e03060a))))))) (q (q (q (q (q (q (w 0x14433488dd11d6 0x13f427c851700fe 0xb401381570a02 0x8d41e78bf882c7) (w 0x3794594869f13a6 0x224418681a1105e 0x2fc40788eb0312 0x140403f863d0ad6)) (q (w 0x7240e6802d0a2e 0xe1c02888dd02c6 0x9c27c84fd0cd2 0x18c4594418582ae) (w 0xc340d0882f1bca 0x203c47581891122 0x18540678119017e 0x72433488dd030a))) (q (q (w 0x14040168163039a 0x1fc02880270a2e 0xa3c453402d82ae 0xb6047802c80ff) (w 0x9a05fc11709e5 0x2432016c02d09d6 0x97408041178cce 0x58e33387f282af)) (q (w 0x229a0c2c6671025 0x19a440741a38cd2 0x87633488ea8417 0x1fba10fc669105d) (w 0x19a446e42278cd2 0x304c04f842c8457 0x1a2c08042438bba 0x2e0c1e184f904fb)))) (q (q (q (w 0x263c12184fd0b5e 0xb404789ab09d6 0xa8468f4243804e 0x33c30a86b316f6) (w 0x274c12584650232 0x9c1158ac50d3e 0xa06113821d1b72 0x279c55f856b17f1)) (q (w 0x4641e780cf0c2a 0x39c0d1820f0eaa 0x4bc028822b0502 0x1cc0c48227043e) (w 0x82c10e8517032e 0x14041218db9070e 0x9c27584f909fa 0xc8a016c08f005a))) (q (q (w 0x2412028c23f046e 0x19a448040738cce 0xb433488cc811f 0x89e0cb89aa8347) (w 0x1d5c047851903e5 0xe4c30a8ad30bea 0x34ac1e880cf0dfa 0x2424232811908ce)) (q (w 0x29ec576824b046a 0x49434f86a113a6 0x10e410f8de5031e 0x215c6dc862f0456) (w 0x26ac1da88f71176 0x82c275821d0cd2 0xcaa08cc0270a02 0xf4403c86f90882))))) (q (q (q (q (w 0x274c4c682350716 0x6b434f86a3012e 0x12ec06e811b02ea 0x22ec42b846508d6) (w 0x33c10e83b511ee 0x2ffc1e186450712 0x313c28b818909f2 0x4644d5802d00b2)) (q (w 0x13ac10f8de51b72 0x49601385010cd2 0x17a428d83271211 0x49412587310622) (w 0x87427e821f1bca 0x149c04780cf0a02 0x18f432a85ff1802 0xb402c8bff0786))) (q (q (w 0x19a44d584f909d6 0x10e40138db90232 0x33e365863c811f 0x19aa08cc72d1829) (w 0x2a842ec41258086 0x82e4e5810083e7 0x13ac4d585150ed9 0x4bc06c8116843b)) (q (w 0x14540c580590eda 0x204c03a84eb1356 0x69c0d586670f9e 0x62421c89dd005a) (w 0x366013808f061e 0x6b45ff83c304f9 0x13e428089ab00b2 0xc3c21c802d09d6)))) (q (q (q (w 0x36606c8027011e 0x61210fc6670f9d 0x32a40738163034e 0x1ca115c18902f2) (w 0x30d42a8851917c2 0x16bc10e8c73179a 0x29ec27e84f9005a 0x13ac0c5822b0d42)) (q (w 0x23c18780d913ca 0x1ce21c89dd004e 0x1cc08b8aed0309 0x62c115869f13a6) (w 0x10e44ee84eb0a02 0x2794013808f061e 0xd5c034407381b2 0x39c08b818b1b1a))) (q (q (w 0x9e40b18a6909d6 0x40410f84610356 0x3644f2807300ea 0x9c4ee830f0312) (w 0x7ca034c439011e 0x26ac2b7863d0caa 0x15bc2ef407389f2 0x2d2c5b7852481b3)) (q (w 0x2d3a073c57113ce 0x1a208bc14110aa 0x1a6013808f00e6 0xb40a28073004d) (w 0x21b2013c0690346 0x360c2dd8d3d04ea 0xb65ac862301ce 0x2cac2dc8c53070d)))))) (q (q (q (q (q (w 0xb4521824d1596 0x2d643d280e70c46 0x1a620a8c40805b 0xdb40bb83190b05) (w 0x654374895b0eba 0x10842598d090022 0x1b40428a5b082a 0x34007826506ae)) (q (w 0x146c1758ba30012 0x27343108d070c82 0x35f46cd8387036e 0x3c0068009163a) (w 0x16bc2ea8e271656 0x9c2cc85bb0b72 0x1ce25c85710ade 0xdc4650819513b5))) (q (q (w 0x14e42f582cd0712 0x1ba453d83110a76 0xd6c24c84150962 0x154401386410bfe) (w 0x2c744e68d070a36 0x2944004873f1746 0x340078d7f1656 0x2692047c5c30ae2)) (q (w 0x23c17580690312 0x366c5d182790022 0x9c007800d0012 0x177413384b90ae2) (w 0x1cc2ee872d00e6 0x3639685dc8013 0xe7a007c46d0495 0x276c03584db00da)))) (q (q (q (w 0x12ec06e8439004e 0x2fc282849d010e 0x188c3208303039a 0x15bc2dc83870baa) (w 0x12e40048ddf0b5e 0x13cc08586c51732 0x2431186410586 0xa6a004c4b90ade)) (q (w 0xb4004407388da 0x21e20a86e88013 0x2fe013808f86da 0x227a004c44f0011) (w 0x1ed2085c6a70d72 0x100c19341458b5e 0x22c44d41638b1e 0x241ad886c8117))) (q (q (w 0x12ac25e88c2830b 0x14e41e5838901ba 0x18f4320855105d6 0x17fc23284b114f6) (w 0x232414785eb0bde 0x61444284b10622 0x22c0138009005a 0xa9a045c009119e)) (q (w 0x36fc0658c23069e 0x70c2fa85f71bbe 0x240c286b30c2a 0x233c28d808a830b) (w 0x23242be82bf030a 0x29a045c02d0012 0x16bc2c7805b09d6 0x22c465805b94a2))))) (q (q (q (q (w 0x80c29340098012 0x10ea004c02d0012 0xf042a3402d8326 0xe3c29c408b96aa) (w 0x62e0c98ac4830b 0x200a0d1c7270535 0x17b425941c3831e 0x876236871883e7)) (q (w 0xb7c0bd84190535 0x8ae0978578843f 0x21ba121c4530bb9 0x263c5c8424b92d2) (w 0xa06496817484fb 0x1912032c22100c9 0x135a150c63d0f0e 0x105458b42a794ae))) (q (q (w 0x2692161c59b0cc2 0x4bc27242c78342 0xabc05986748593 0x1b541b682d305ae) (w 0x1084137826b0de6 0xabc33a42d780d2 0xc162a88c428607 0x16f2185c5ff0265)) (q (w 0x345a186c1cd0c46 0xc4e4d584f90ace 0x9f218cc1f70ac1 0xb341dc4325834e) (w 0xcbe38984d4864f 0xb7a1a8c9d91065 0x223c236835d87aa 0x194a1b4c889110a)))) (q (q (q (w 0x1014213438b908a 0xf6e0138962878b 0x11400b82131465 0x1a0c27281770646) (w 0x103e25986db09aa 0x2baa1f4c32f07d1 0x1bfa208c6e90f0a 0x106a211c4350866)) (q (w 0x1b8c26a441b8c02 0xce41c544338722 0x10ee30085888717 0xdb4134826d0569) (w 0x47401c42b586de 0x10b40ff809d0046 0x145c32283cd0a9a 0x2d82011c56b073a))) (q (q (w 0x43c39d4039831e 0x9c259409d8212 0x43e15385868213 0x22aa08ec18f1019) (w 0x9c03441ff85e6 0x201c3cf87fe854f 0xb8c1ed43cd8fee 0x4bc11a43db913e)) (q (w 0x1bcc4e983db079a 0x204a1e6c4210966 0x5044534441831e 0xce4161445591d6) (w 0x126614784dc891f 0x1d32251cdb50455 0x198426a44ab9336 0x35ec4da8c608973))))))))) (q (q (q (q (q (q (q (q (w 0xdec2c088b8897b 0x2e444fe44db86ee 0xe6c21086f306da 0x2143878451085a) (w 0x224c179802706ae 0xb7a270c91706b6 0x1a7c51789d308ca 0x37447689330282)) (q (w 0x29f466b83cf0e0e 0xd5c45480850e1e 0xeb2285c35f1062 0x113622689590e12) (w 0x144649981410ecd 0xe1c384848f1231 0x23b40f083e11216 0x1c3c54a85ff0a22))) (q (q (w 0xe6c21583cf0b86 0x10844e9895b085a 0x1384285844d0966 0x22a401380850b86) (w 0xf861af883106ae 0x14c123858b0459 0xe9c0f5844d84ca 0x10ac21685df0bba)) (q (w 0x244422982791956 0x2141ad835707c2 0x13dc141891883d7 0x23b440881e11216) (w 0x20c43a08c75025a 0x1c3c1ad835f1126 0xa6c249847883c3 0x140448c43e184a6)))) (q (q (q (w 0x184445489fd0672 0x2042270c0270e1e 0x23b41d884f189e2 0x78463a80f512b2) (w 0x1c3c0f5808511be 0xd6c44984391062 0x7ae19981c083c3 0x1dc14386770642)) (q (w 0x13940bb80eb01e2 0x9c210868512b6 0x23b427688108a17 0x233c2858141025a) (w 0x10843c9895b03c2 0x216c47c88bd082a 0x9c21c88310e1e 0x21ec3e6835b1126))) (q (q (w 0x1384137827104d6 0xcc22641e19152 0x3674121842b085a 0x114c1ad8279010a) (w 0x78448881010067 0x113647081768487 0x3c417682ef066a 0xe7c034861112b6)) (q (w 0x245a034c0270842 0x114e17582f30b7e 0x2c8466584870e71 0x237c47681270976) (w 0x37407a8b4f02ee 0x1c3c210839f12b6 0x138601384391062 0x163419083330ce5))))) (q (q (q (q (w 0x1e846a1450b82e2 0xa1c28584e50796 0xa1e01384210d0a 0xa1c13483350c21) (w 0x9c20a86e91a06 0xdc2285c06f00e2 0x142c270445388a6 0x1c3c42d88f9117a)) (q (w 0x5da270c4391062 0xe7c4ad80f10f42 0x9a419986730842 0x23e445e837106da) (w 0x340c21c883110b6 0x1132285c0270e1e 0x1a44ad80f104d2 0x22f41768421073e))) (q (q (w 0x20c4387885b11f2 0x340c28580270872 0xd6c44980270e1e 0x224c270806d010e) (w 0x9c454810106b6 0x165a121c2430f9a 0x1892226c3ef044a 0x149c2b88d3519ee)) (q (w 0x13042df86450c82 0x224c17582f3122e 0x21c63044e186b6 0x9c387891909c2) (w 0x13bc1fa408784c2 0x164c2018055070e 0x21c2d78c7d14d2 0x237a02ac25d04c2)))) (q (q (q (w 0x23b4043cc750a22 0x10e4418870f09e6 0x164c1e7835b1126 0x1ba44cb892b0b5e) (w 0x31f42b38bb884bb 0x114a270c5af1826 0x9c3878d1904ce 0x245c1338a4c88a7)) (q (w 0x114c2a1856504ca 0x294429384e104ba 0xd6c44980270e1e 0x149c279816284bb) (w 0x29a463e85af1a7a 0x50427988ec88a7 0xdb437486d90646 0xcc4229891705e6))) (q (q (w 0x95c63e8a69028a 0x20c4387825d0422 0xd6c44980270872 0x1a7448b405580aa) (w 0x1e4c63082eb05e6 0xce4013870f0dd2 0x25cc1d0802484af 0x246420a825684bb)) (q (w 0x9c1ad889300aa 0xa1a02ac1011222 0xcd4177807700f2 0x1ba41b7837100d2) (w 0x23b2034c027082a 0x95e0a0812d09e2 0x1d0406e84bb11bd 0x256c24e825702ea)))))) (q (q (q (q (q (w 0x20c444980270842 0x118a12bc70f0872 0x10e4418806904ce 0x22f447c885b0e1e) (w 0x1c3c1ea808688a7 0xe2043c4391062 0x13dc48b881105e6 0x23b41c58919108e)) (q (w 0xe1c60a8599010e 0x1a4133845304ae 0x1cd443d835b1126 0x108426a86e912b6) (w 0x233c02a890b082a 0x9c0f089110486 0x1c3c42d88f9117a 0x15645484391062))) (q (q (w 0x1022043c6c30431 0x39400241e18806 0x90e0d28d3a8433 0x2d9212bc3eb1249) (w 0x2c72204c0f501f6 0x2e6c461445384ea 0x231446788cb1192 0x1ce1c8807289c3)) (q (w 0x422099c1331019 0x20c44158a0b1ade 0x88e111859089df 0x22b440a87a31069) (w 0x13de3e08b4e89e3 0x2212285c4370655 0x6a436e45119926 0x94e07482528a7f)))) (q (q (q (w 0x100e21784030859 0x208a255c4ab0761 0x9e42ef45439ca2 0x15362b885de8a8f) (w 0x17d21c2c3850bc9 0x1124011454f8c2a 0x15863318c608047 0x1a4a2b1c1ab0db9)) (q (w 0x197c20d45738cce 0x15561c185548837 0x1e3221ec3830879 0x6c45a245758cc6) (w 0x32e06584ba8aff 0xc622c8c18f0f29 0x198c25e43198a5a 0x14b63308690897b))) (q (q (w 0xf32031c0630cd9 0x9c1b743cd804e 0x16f633286708b73 0x10ea065c0c30195) (w 0x198c1c5443b8cbe 0x14a622785288717 0xf32031c62f00c5 0x10c5b243cd82ce)) (q (w 0xbcc40e45d5828e 0x17962368a3a8baf 0x327a2f6c3df0bf1 0x81c2ec45698ad2) (w 0x33dc2d881630bba 0x1f9c0728888840f 0x1f670c807c8be7 0x17d63ef82ff1155))))) (q (q (q (q (w 0x208c46281411135 0xd760a0835c8bef 0x189624480cb0bf9 0x5da315cdbb0451) (w 0x17f22e0c5c11c3a 0xb92318c489054a 0x175c419463b82d6 0x7fe0ff88808ccf)) (q (w 0x19a644882f31225 0x1582336cd910c4d 0x19f6477867185e6 0x221444d82190fc5) (w 0x1ec2348c823118a 0x332349c82f04e2 0xd2c45640cd81fe 0x114a34dc9f70ffe))) (q (q (w 0x389c2cb445384ee 0x113c029458f8b1e 0x2d64011878a8d3b 0x4021c2c565070a) (w 0xfc40a546a19a2a 0x16dc50b8d268297 0x153613b854c8d47 0x163c0eec61903b9)) (q (w 0x2df411e86728d4f 0xdbc1b681f50ca6 0x5fe19c817e8dc7 0x124376c2310afd) (w 0x35b2377c321063e 0xcdc1d2410d821a 0x398c62646f18fee 0x269a380c39b1486)))) (q (q (q (w 0x28bc24e815b1cc6 0x101453f4705874e 0x1c1e0ad842b085a 0xafc080862514b5) (w 0xb6e16d83508c4b 0x11fc1a8c9c50211 0x1fdc4d58835105e 0x37a4050470d9722)) (q (w 0xdac1b6859904ce 0x10544e286e90ca6 0x18fa387c0270212 0xbac33386510bfe) (w 0x1c34084870f138a 0x26ac41a86630696 0xac1548b910fee 0x1e4c4e981728c7f))) (q (q (w 0x364420a84b30cda 0x10543c9847e82e7 0x19845c887f7105a 0x1c364d58835105e) (w 0x207a0ddc28f0375 0xd2c2e447118442 0x20d441888330e2b 0x2e443fb863f1356)) (q (w 0x26ac1a588348e2f 0x82a390cb910fee 0x38440f824f079e 0x2a3441384b313a6) (w 0x2e443fb84210d0a 0x1c8432985991062 0x18fc38684150f26 0x26ac41a882f0cc2))))))) (q (q (q (q (q (q (w 0x19044e084ba8417 0x119423685e700ca 0x1c8432885ff0416 0x10843c986d50e2e) (w 0x20745468827082a 0x1984154863f1062 0x82e4d58835105e 0x315c41985c91061)) (q (w 0x26ac41a820b0c7e 0x1fdc4d588350696 0x1c5441a420b9722 0x26ac4198b910fee) (w 0x2114328463f9062 0xd2c01385ff0e1b 0x26ac41a8b910fee 0x1904175808e8e2b))) (q (q (w 0x18fc38a8b3f00d6 0x2e443fb834b004e 0x40238bc9ab106a 0x194c41685990446) (w 0x207c293834b08fe 0x20c425c873501c2 0x108434284150f26 0x2a34413882f0cc2)) (q (w 0x2e443fb89ab106a 0x26140cc40e18416 0x194c635824e8e43 0x12cc0f4879313a6) (w 0x2614412846d082a 0x20c454688270e42 0x384013820b0a4e 0x20d45c887f70696)))) (q (q (q (w 0x27b45b040e19356 0x364452c86d90dd2 0x3840c48221103e 0x207401387150696) (w 0x209c418863f0e2e 0x1fdc4d58835151a 0xd2c38740e19722 0x1fdc4d5883505d6)) (q (w 0x132c68641e99722 0x185c30c8571070e 0x3840f486410c8a 0x118c133899083d3) (w 0x1fdc41a86410bfe 0x178c4d582db1722 0xafc55a83870312 0x15c60f480e10416))) (q (q (w 0x2dcc02c86250e0d 0xafc55a85710192 0x20d4546818903d2 0x82c5c887f71356) (w 0x7a628b80c981c2 0x15c62ff834b0e19 0x253429c851902c5 0xfa426b8551105a)) (q (w 0x2c944118d750c7a 0x15c40f48431089e 0x209c0648721104a 0x2e443fb8835151a) (w 0x26ac16d820b1056 0x2c7a064c0e10bc6 0x207c1a0866d19a6 0x20b41e7810106ae))))) (q (q (q (q (w 0x1fdc21883e9065a 0x2a242cc8b9283d3 0x26346ba81e90fee 0x209420a879309ae) (w 0xb6c064882300b2 0x82c41580e10bc6 0x2a3441389ab106a 0x20d20f4c9851722)) (q (w 0xb6c5c887f71726 0x2a242cc80e10bc6 0x14544d5820b0192 0x207c1a0845e85b7) (w 0x209c16d87930442 0x2e443fb8835151a 0x7a60f480e11356 0x12841c38aa108ed))) (q (q (w 0x32610580c903d2 0x20bc33084430e21 0x20d43fb80e10192 0x2a344d58b91104e) (w 0xf3c28c8b4281c3 0x26344a6832d0a72 0x82e1af882e83d3 0x284280822700d5)) (q (w 0xf5417242db8a02 0xe4428d8b4687d3 0x4bc6c887fe88ef 0x26aa2b8cd87113e) (w 0xcdc40146198ad6 0x221458487b88c4b 0x139426a80f50d06 0x104626484108c7f)))) (q (q (q (w 0x1f0a330c1950f71 0x37cc4444707832a 0x2b613b80ac8e1b 0x203c40985571015) (w 0x20bc0c7880e8e1f 0x1c5621b8b788e23 0x23ac4848b9b1201 0x239a38bc8dd1222)) (q (w 0x23bc47488d508ee 0x1b1417489a688ef 0x1c8617f87d285d3 0x1cbe1fd83ff0b01) (w 0x14ee0fc81f10a75 0x3661c38a4301b1 0x12042fc87a90c81 0x112c5218af90c2e))) (q (q (w 0x3094103444b87d6 0x229428d88a2840f 0x1cde694888e8903 0xdca130c2610201) (w 0x65c54647398e26 0x1d3e04281008e7f 0x1d563e58195105d 0x1eb2330c6611039)) (q (w 0x1d5e0c98195064a 0x5523adc14512fd 0x5561c18cd909ea 0x235a3afc14105bd) (w 0x14ac47288f91aae 0x17943e847678a62 0x209a2f2c7c30f9e 0x2e6c41647078e0e)))))) (q (q (q (q (q (w 0x20ca3b5c82b104e 0x1fba3bbc7f30326 0x1de641784550316 0x164a316ca430c59) (w 0x145a029c3ef00a6 0x414050818912a6 0x18ec11a43ef80d6 0x154c1c881e88c77)) (q (w 0xf544068ad31016 0x135c4e9898d0c76 0x89c01384410212 0x203c3fb80a100d6) (w 0x1544289880c83d3 0x7a454a863d15a6 0x200c21884a1093a 0x1b740cb85171a4a))) (q (q (w 0x1ac113805d0312 0x203c17187f70142 0x62436e41818302 0x193a0cbc0a11006) (w 0x34da0f4c36b0b8e 0x28a231dc2fb05fa 0x358c2af8b3b055e 0x169c30086650c6a)) (q (w 0xc442d286fd0c76 0x12c42e4843b0f26 0x20043fc8809082a 0x1bf6300852d0cca) (w 0x201c40284e9181d 0x152c232846b08d2 0x19ec24887450a3a 0x10ec15985a71676)))) (q (q (q (w 0x20043fc88090b92 0x7e4300852d0cca 0x155c33286370c66 0x10543c241f98c02) (w 0x19942e1870f03f2 0x17420fcc8130c02 0x15741dd863506c6 0x88c3fd42b38cca)) (q (w 0x124c2a585190d36 0x1e142cc82b30dfa 0x10542e4843b0ed2 0x1994296880d03f2) (w 0x7e640986010c92 0x88e0c486dd0141 0xb3c4458883081d 0x9b415681b10166))) (q (q (w 0x23c31385cd09ca 0xace331833903a6 0x33921ddc4391065 0xba2234cd5b1656) (w 0xe9e02c82e9874e 0x1641d38b8f1485 0x12462f6864088d7 0xf7e32083df0bf5)) (q (w 0x11f430b84910975 0x12ea296c3870923 0xf7e23e861707be 0x1d242ee8dd90451) (w 0x11142a483e30b62 0x15362a681008a93 0x12da1f2c38307c9 0x1d841ef45ed9786))))) (q (q (q (q (w 0xfcc1c343df88fa 0x12dc2a0815887e7 0x5642a0863082b3 0x14742a54159896e) (w 0x19dc53387430c0e 0x29822a0c3d707aa 0x353442945fb8862 0xe2a319c1b1036a)) (q (w 0x22ac48686378b36 0x5d403887a08cc7 0x6a43ba466582f2 0x1c3e43a85168dfb) (w 0x1523a4cb9d11c1 0x2d416f405586ae 0x135439a813b09ca 0x18603083f68ec3))) (q (q (w 0xb521fbc3ff0b55 0x1b5407284e5062e 0x15443d43ff8842 0x1d344cd87a280ab) (w 0x94e26482528b57 0x87a0a2cc7d0289 0x29a210fc46f01da 0x2342174145828a)) (q (w 0x512046c3eb0752 0xc5c1e543a98662 0x132601384e5011e 0x1f7a2eac5d502e9) (w 0xaa4520478786ae 0x1e361ab87da8f17 0x1e463ee835b0fb5 0xb0a3cac6fd0f59)))) (q (q (q (w 0x113c0b142c38c02 0x1fcc32f838c82c7 0x1fd432f84150f26 0xe363c687df0fe6) (w 0x17e406181830221 0x12145598d670e1e 0x2c7c22f87928f37 0x2e442cc87d30682)) (q (w 0x1e343ef865f1512 0x1e6c02c844f0fce 0xe3430080550bfe 0x1f6222fc7f30fea) (w 0xe0c380cc990e02 0x16422786c508be 0x17fc30080550f36 0xaa43f987f5071a))) (q (q (w 0x117e0c187d4871b 0x16427680970359 0x1a2c3ed409782ce 0x2acc22f80970f5a) (w 0x15bc260898f00b2 0x25e1c68199087a 0x117e1c187010981 0x1f5456b812f0501)) (q (w 0xbac06e81890306 0x127425084bb0c82 0x2a140d64281930a 0x1014215809f0fb6) (w 0x1f4c14083870dbe 0x117c5468b910fce 0x25c4c2844f0d8a 0xba204bc7f5071a)))))))) (q (q (q (q (q (q (w 0x2474235409f889e 0x2a342b3804e8503 0x12dc24e828117fe 0xa061338bba809f) (w 0x62414042e98bbe 0x18d41ad8a408503 0x19343cc81010f12 0x154414085dd0b32)) (q (w 0x1fcc32f860105d2 0x1f4c1d3805518ae 0x13c1d08b91151a 0x25c3fa85170312) (w 0x4340cd83b0809f 0x6ec3ce87dd12b6 0x346a086c0dd16a6 0x4343c341bb865e))) (q (q (w 0x12743e984bb0202 0x1eb455087f309f6 0x1fd402a804f08c2 0x1f9a086c09718ae) (w 0x13c22d810d151a 0x2a340dd87e6821b 0x355432f87e30fda 0x11f43f984b70712)) (q (w 0x2a8422d810d171a 0x25c04f804f0862 0x13ac235404f8fea 0x1643628700812f) (w 0x26ac27584f90a2a 0xb2204fc04f061e 0x6240c187d5004e 0x1f4c3f3830f01ba)))) (q (q (q (w 0x43602784eb0a02 0x8dc15886030ab1 0x16042f787f30e5e 0xc4431e8d1b0a72) (w 0x17fc4c6894d14ae 0x136457887330e62 0x43425d8465049e 0x1db43f6851b07aa)) (q (w 0x20dc1c483c30fc6 0x1543f087d717fe 0x1f9c4d58aa10fd6 0x13e404f804f09d6) (w 0x13ac027410d809e 0x13c60089aa8307 0x13e04f8183021a 0x34204fc61913cd))) (q (q (w 0x436382805909ce 0xe40c1c5010fa5 0x8de6c087d5004e 0xa0637e812d0fa5) (w 0x8da0c1c3370305 0xa0432e42378f16 0xaa413887dd0f5a 0x13c3f7818306de)) (q (w 0x10543748d810faa 0x14040354183804e 0x60e02a8d810306 0xa06138819503a5) (w 0x1f4c096865d0f21 0xce414087ad0dfa 0x13c3f781830fea 0x1546c087d5004e))))) (q (q (q (q (w 0x18d41b385d08307 0x60e0c187de8593 0x1f5403581950f29 0x37400242e99b02) (w 0xcbe6b38c370fce 0xe1c546840b074d 0x1fd40bf83df0ad6 0x60c17487df013e)) (q (w 0x9c520808e82ff 0xba419c82a9011f 0x1620bfc17f0fbe 0x13f4275810d04f6) (w 0xba4197817f0fea 0x36043ea87df0306 0x8dc3ef410d804e 0xd6c047417f8dd2))) (q (q (w 0x1f7c0bf87f50672 0x442047c10105d2 0x26ac1ad85771932 0x26543fa89e713d2) (w 0x23c2aa815b0d8a 0x9c02786e90f26 0xba40c187df1b02 0x1052047c101021a)) (q (w 0x15fc191417f804e 0x262c24d860e846f 0x1584328812d02be 0x1fd43e9869b0d4a) (w 0x1641da84eb09da 0x1a543c9808f0332 0xba4086817f0dd2 0x1f5c3ef81830bc6)))) (q (q (q (w 0x13c3f787e90fc2 0x8846c087d5004e 0x23e2148058809f 0x43603a87510ded) (w 0xe240c1cd1100a9 0x100c0338adc84f7 0x32ec02a42e9888e 0x1ee403a8884865f)) (q (w 0x1f3c03a88d086df 0x2f627580bc871b 0x36121d3c0e5009d 0x113c21543df8702) (w 0x10162fe80548807 0x102e2ee8c150f69 0xcee19d828b0641 0x192214cc3500a9))) (q (q (w 0xe9c6c7444781ea 0x117e03a8e2c874f 0xe5437c8c830375 0x43c10b8c470d82) (w 0x9c2588a7b07aa 0x85e19283a68377 0xa9a1cacc5500a9 0x11f6333846b8d26)) (q (w 0x184205ec4fd0179 0x9c45389610e22 0x1b7439f80588937 0x1ac39f80a08983) (w 0x1456230851689b3 0x72e12681cb08d1 0x1ac0c7873f0301 0x2a520c0c24b0142)))))) (q (q (q (q (q (w 0x194401585ff1a5e 0xd2c20a879308fe 0x20bc113873f106a 0x9c050806b0fee) (w 0x60626081808057 0x1ac05081890056 0x2840c0806a8057 0xd9c35541818312)) (q (w 0x157426384350ba2 0x1ba43b487931316 0x89c41a834b082a 0x205c41788231066) (w 0x6043fb88291042 0x62436e84c10496 0x9c015806b0142 0x6064c780e08057))) (q (q (w 0x28401581890a29 0x34c344805e8057 0x119c11e80410132 0x5840af865316fa) (w 0x1ba41a58b490c22 0x274c20a87930d2a 0x1a0c3a58ca90966 0x4bc27280ed09aa)) (q (w 0xc2435f4041804e 0x2660ca87c680bf 0x34e41a8521103d 0x4be3d881930f59) (w 0x4bc0ce81950fa9 0x11b4300854a825f 0x504155415f804e 0x9c2d28588849b)))) (q (q (q (w 0x4fc1eb82de8557 0x87e09d821e86cf 0x10564538b471145 0x10d6608861f15a5) (w 0x7d414782ed0ddd 0x12ce4e7805488ff 0x1520eec52303b9 0xa7c02a4485890a)) (q (w 0x130630e8054853f 0x1522aac5f900a9 0x178c29245238a46 0xdc601383708a4b) (w 0x1521b5c02706d5 0x186c02a455d8c2a 0x162601386348aef 0x152241c48300a9))) (q (q (w 0x122402a448b8916 0x172e01385ca8913 0x19422fcc0270c9d 0x185c02a45fd804e) (w 0xa9615280548c1f 0xdb2151c2a300a9 0x9c2e8436d804e 0xe7e013839e8ba3)) (q (w 0x149a30aca7700a9 0x2adc02a45278bc6 0x186e5af80548c2f 0x1e0a1e5c0270795) (w 0x304402a461d804e 0x18d62f18bfe8c3f 0x152326cb8d00a9 0x24fc02a464f983e))))) (q (q (q (w 0x1076013841c8ca3 0x12c2210c0270841 0x9c26a44b1804e 0x135e01384d689ab) (w 0x3072329c0270e31 0x9c26e465f804e 0x1a2655a805489bb 0x139234acb3700a9)) (q (w 0x9c63844e5804e 0x1b062f18c568d7f 0x3002362cc1b00a9 0x247402a46df8bc6) (w 0x1c062f18b108df3 0x152382c5e3189d 0x178c41b471996e6 0x165601385948e63))) (w 0x2e720b2c16500a9 0x733804e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,4722776342873476685846),(4,139104932995150),(6,132506990543021),(7,1558308699096408090),(8,657604719695413264),(17,136904701501641),(18,8892371089404626256054),(19,129),(21,133601267253281),(22,4722636729085937795097),(23,127008761372807),(25,1085481322133446801),(26,837755302798901281),(28,11806492700365767827485),(32,37782289562233528018788381),(39,14429650968),(40,1414190210337841178),(41,1062978718636040331),(42,1982578),(43,1094495120404078731),(44,133605294268622),(45,1139543212648317134),(46,1134992876326101023),(47,136903493329049),(48,70730204146717879035895949),(49,76171255940843675956478008),(50,14362787926),(52,2028436574840827119644608366379039),(53,86871888822305),(57,103367400792108542871592982),(61,193138594659002634868287946758),(62,856730678146176996345218301983),(63,8855274888140710928435),(64,1040445877024596103),(65,9298140883638609731611),(67,1819512526527094794),(69,8560329705974331482318),(70,8670956121173276352647),(71,133605092892878),(73,12550848566),(74,13577366650333038239821),(75,1139544312562639063),(76,1035907085977788447),(78,8855405529915917942896),(79,139104933011687),(80,86871888756769),(81,70374851756058),(83,119860593516682),(86,9335137998015349252265),(94,1139539364089037007),(95,4026990624),(99,76473708761182573486997692),(100,132504574214174),(101,14429872275),(102,64987511238522682488291475),(103,9187577553474702426318),(104,8966158071747718054092),(105,96723363565939879458504734),(107,6789217058629136621718),(108,9187564032779678744752),(109,1121498023584948377),(112,13423067166),(115,1139547611097522345),(124,118477903405421912725274630),(125,1292580927314640918),(128,174),(132,416),(133,86446239720617418101612566),(134,827030392371196752716760342545),(135,576519582752784426),(139,27506087995559712257204238),(140,132506990485677),(142,1053928081825472543),(143,7932820613957418115208),(145,139104932995279),(146,117570471080877648846643206),(148,123615100178952994481725446),(149,1058466323049701515),(151,86871620321313),(153,916146356987535491015058538524),(161,11437526317883373985814),(162,1139543212648005808),(163,1825580289944514897476308764278790),(165,8966176086146227085451),(170,581898015011997952938223976583),(171,1450127),(172,73450840764776796531376275),(173,14228791503),(175,4612231017210795745367),(177,8892393622247847968977),(178,986406529787306098),(183,8966135553199758000274),(185,391236205244074629058982805563),(186,1288047087694594070),(187,1288047087694594062),(188,1288047087694561294),(189,1288046537603203086),(190,74960116142588953004081182),(191,413),(192,132501889859614),(193,1058472919313989746),(194,13208337187768711700553),(195,109412398870107956041179215),(197,1288077324264357913),(203,711654508266266652),(204,126458267287752),(209,1932092074401251350),(219,91819019944070),(220,94018043199622),(221,9774940824157369249809953751065190916739494461450),(222,124804368777350),(224,14905419600110310195234),(225,927827290380050463),(226,133056410869917),(227,74962367019223544285446278),(229,9187573055923462733992),(231,194621209362531),(233,68723436552224),(236,1324087979945549830),(237,1324114368224616454),(238,1121529913650503861),(240,7564079388915934544008),(241,113813010899089),(243,819750800968704134),(244,7708107969703015840642138135560248),(245,122105197404644304371384354),(246,927828394321231905),(249,576524531696025650),(252,9150287690829002579996),(253,1558295504352665631),(255,1116994974383554617),(257,139104933011697),(259,8892389113699075989684),(261,131953140301854),(262,3772926850426921886609963504558111),(263,3357676749022323531798),(267,1085453825550311447),(268,38688983800832165461352473),(269,8782716688778993129001801920798742),(270,4722884455656772526159),(271,856757880895007686586643243027),(272,187),(273,113810057953313),(275,16979796113),(276,837765199746654346),(277,10551947467966604615705),(278,1053944578930204810),(282,190221619118106),(283,52174349017582079009859652012376014858),(285,11843327642267988451354),(289,7416298266895443984529),(293,14362001441),(294,11585118278274758623263),(295,190221619183690),(296,1121528813870096557),(297,12618117929805699014681),(299,1058466322848489614),(302,8892371093252916822166),(304,1400975),(313,277328793864097631546246447120),(317,1058472917166080071),(318,16174547101),(319,118210990121095),(320,563012079787958289),(321,1711436585461702715),(323,1115127104275570395223909618900013957127421958),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,282270278373146871828672757766),(333,1540278906820018198),(334,2515308503280075520234416035397666),(335,99517816004722),(336,1121523862779265176),(337,100617327632498),(338,102816350888050),(339,3758489632),(340,183),(341,68727262289997),(345,450647957179610338971116322833),(346,7870367246532081557994390608412689),(351,15705358563),(352,134702188298408),(353,4612231017211802509372),(355,139102113751193),(356,7627097173532032981500149702983713),(363,21269960407058144420950095176262762528),(365,16979836961),(367,1558295504352788506),(368,120410348306460),(369,981871590655082529),(370,1504246261309063182),(371,4722884455657577693222),(372,62569475050789542951002254),(378,1085494517279613073),(384,614054529363309102598229131288),(385,2312442301262406305528384630046738),(386,1657452763560927249),(389,13651694059682874056754),(390,9335174029561348718773),(391,16980517024),(392,3449203),(393,139104396042416),(396,277330306866150144393750085666),(402,16174522521),(403,59822521210098784730594229708680224808),(404,96768433111182),(405,1504246261309030414),(406,1504246261309063238),(407,1017933926738837618),(413,11585073224685896048666),(414,1058462474557808840),(422,2515266397298923014271456770277404),(424,381),(425,9150422813659485626426),(430,104576031409769848825667615),(435,12765556771658379026443),(436,7018293144695921571928420030791706),(437,175925887434800),(438,175925887434784),(439,7600878292668978028559),(440,175925618933792),(441,1504245711217672206),(447,277328795044833386145847509058),(450,1121528814138876111),(453,8389492795),(454,9150512881256066441231),(458,118207567519858),(459,12027664488512367419398),(460,14462706763836066160646),(463,17594266599438),(465,563016481593032760),(466,94906506713487256108621874),(467,83566574952471),(468,1139543212647907389),(470,9298280542513844240584),(471,9187523510829667803318),(472,10551803340134145040406),(476,891425031574052344718489354278),(477,16643981342),(482,114363102503110),(485,30790016974870),(486,8043618171434928898079),(493,96722109187342873920225336),(494,12175256455500821782538),(495,1139543210634739888),(496,846853145309220564801958363154),(498,1094501167718375630),(500,12322906976431257542670),(503,968374535803076641),(505,75264598429080214484648136),(507,2515288693821595278891962281033762),(511,316931088352774505984667410457),(512,68457777383735339923533166140278956061),(513,132505044336782),(514,124258908258418),(515,596757829582484924594896044208),(516,26297162157928485549760526),(517,1139543212715114672),(518,9150404799260976144438),(519,11693206324639258850398830625206598190873434079250),(520,124528251687765581783891993),(522,886437612163849164542370693178),(525,37783396492986989851140125),(526,66528238829624),(527,4612231017761558331496),(528,432),(529,123314603015258981840576578),(532,8707921675711564857458),(537,4722830402015615115286),(538,76171477315286115515252917),(540,159),(541,68727597850732),(542,126458267345102),(543,247613398288011824690650169360),(544,1116978477548183583),(545,8965694149300729634845),(547,963870379506655255),(549,75264598474127206478651599),(550,1058470171138973835),(553,1085466478256726191),(554,8855419042361449373723),(555,14228791441),(556,132505379938449),(559,100949475365900790123454481),(561,16174915760),(564,9187564043223227007144),(565,8855148803290304872478),(570,8670956118424497135763),(571,59487983428382150590640564383324520527),(572,12470512453668838203410),(573,986406530055807183),(574,74962256073004392680521758),(575,6368961373795883989433495803322417),(576,8634112156672665083962),(577,117112149532786),(578,120410953375858),(580,118211661160562),(581,120410684416114),(583,563013732679901243),(584,1121529912308179130),(588,4722884429266077171738),(589,8855274911783164182576),(591,1121528812528042168),(593,3357676746823233151001),(597,37781108803955435071840278),(598,1117024664621293736),(599,12617969311018801094687),(600,420),(601,1062978720179241074),(604,28723617905),(606,37783174879837282938126358),(608,139104664068210),(612,2176968032515577339926),(613,132506923409581),(618,428),(619,424),(620,120407127719969),(621,199027308986435),(622,32438948806682),(624,7505090787060779112545627602010162),(626,17594266632214),(631,73148646198826344638726174),(632,708177871660773688811612012558),(633,16980336840),(634,14698479773),(635,4722776342873476685838),(642,16980181149),(644,576493191117930525),(645,12322933991431280402446),(646,68723436568618),(647,1053921485226065969),(648,954863187298730038),(649,563012083009781840),(650,16174547089),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(657,129208120270962),(658,15705333875),(659,15436898419),(660,8892389117548708970705),(662,9187573041627999568058),(669,1612345298024603689),(671,13892821137),(672,95792390568091402064855578647472985836203183930753030),(673,927828394858102817),(674,224308023345251),(675,1085495067505189009),(676,8892389103253648261258),(677,576524531696156754),(678,136905372598441),(679,1139547611231699154),(682,134154512908402),(683,544999334170386520),(684,2454431560583041301546289728946210),(686,139104933027954),(688,1441220604195176480),(689,13892788369),(692,1085494518957334697),(694,14228390033),(696,8043618172539943247899),(697,1441218403963764753),(698,37782289436121743336136718),(699,139104664330354),(700,10551785325185745502233),(701,827014676003959742973000204302),(703,32040223802813787805122570),(708,1693419988130267192),(710,117570471175457090184601610),(711,1058470170803470504),(712,38687803159658657807998990),(714,4243215057748501389391),(724,14905473674646081077292),(725,37781108803955435071840270),(726,13429788193594314154028),(732,175925887369248),(734,544997684231733304),(735,136905372786872),(736,86446239720617418101612558),(740,68727597850684),(741,1657386792527921232),(742,576493741612089370),(743,10551803352778528759833),(744,1657386792259289136),(745,1418683915904180253),(746,26125345419253054536899987026500122338348176130054),(747,819742001720664094),(752,1666466566462398514),(754,7505115550092362133623752429551632),(758,9187577554025263587538),(760,66524144861216),(761,8043600154838469697559),(762,1116994972370288697),(763,8043708259925788049435),(764,1711436585663037500),(765,132498466873425),(766,208915598835772),(773,563012083009732650),(775,136905641074802),(776,70372771102752),(777,921139219441970303187357696050),(778,986406529451376754),(779,124259512524914),(780,139104932929767),(781,9298276030116244635762),(782,396364600662482975),(783,76171477279255118197964914),(786,927827290380279867),(787,576493741612023834),(788,9335169527061367193780),(789,56221766037669437796352171),(790,614091105900292572029103235270),(792,1094498968694907027),(793,1630431714076123171),(794,981902930495455347),(795,68727060914235),(796,188022327369750),(797,63140865400600512946907182155287699490),(799,510086307623607940697446146074),(801,136905574121529),(806,1121528813870293106),(807,1139534964968824946),(808,1058473471284658290),(809,58829979664463),(811,1139543211574272176),(813,4722722284834474082321),(814,4722884429816101527578),(815,931043344219167655751412547668),(816,819742003264143393),(817,9150639005135713271921),(818,7890565457472423925014783756255249),(819,1116992773749678110),(820,1117024661197946937),(821,14351864145614343323654),(822,47758325835439633890500650),(823,14499438098204019736582),(824,11806479223651947700256),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,792356586586802898517040226336),(831,3449143),(832,792729752825872427),(833,3514655),(834,3547451),(835,9187577560622870315190),(836,15168348274),(837,1085495067773624465),(839,2028466291749516060052333485178886),(840,4422075381114015667669158718980128),(841,1080950781651591198),(842,124259109585010),(843,3416349),(844,136905372541104),(845,138550948626493),(846,132505044082827),(848,139103993348269),(849,9335174031210683383981),(850,1441220604195110944),(851,9187573052624592257192),(852,14499591230488700059682),(853,576527279736946744),(854,14794739135668052885538),(855,4125806661722910743014263376384913609589063714),(856,3187015),(857,139104933011640),(858,10884029392041627942946),(860,86445058993852977741291542),(862,30225285546889652440727562),(863,1745070),(864,1135044011470151795),(866,1062978720179503218),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(871,3039543),(872,1139543208688459933),(873,188030850195478),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(878,13892845713),(879,1040451375120064627),(881,7870515857365493512158593484603424),(882,963870386419859479),(883,711649014735487006),(886,32040223802816536584192010),(887,6368939089060312379133258705018920),(888,94906506713487256041439262),(889,3547457),(890,132502963200081),(891,10551893412126692392977),(892,120410953269362),(893,3285347),(894,1286289),(895,15052993570294320398402),(896,1135044009322422387),(897,1116992772810154000),(898,981902930294153331),(899,981871589849776161),(900,1139547611030405333),(901,1058472916629209118),(902,8043618185727237677083),(903,16175030432),(904,1080950782457413665),(905,3514703),(906,13577380161132188786705),(907,7505090788874315469965556129333298),(908,9003029041347177382002),(909,13872496542763753201720),(911,3383639),(912,702645112874147868),(913,563013729122713632),(915,3514711),(918,16174686381),(919,1630361895557537869),(920,981902930159935603),(921,1441184319908610073),(922,3514715),(923,8634112154473641828406),(924,1932087675817869326),(925,1080944184179867760),(926,1116972981198831736),(927,14698094737),(928,10551929453568162258970),(931,11585118278274758623261),(932,29231460130434678420066483311014796621824894640134),(934,11585118260681968443421),(935,13892722831),(937,15089945614031377539106),(938,1080950781652107297),(939,1085453831523016735),(941,9335137998015416565948),(942,3416427),(943,12765556771658043711519),(944,4722776351119813894163),(945,15089999657227509891106),(947,1666464917665529957),(949,7505070978810781734718419558088734),(951,601707171482019217629267410998),(952,576523980329639962),(953,3416435),(954,10738704529),(955,1116979579208007713),(956,708174246064032567532456902743),(967,14161633480),(971,122408203798455938494070850),(975,1558295503815794719),(976,117570471193471488694116358),(977,10551803340134145040398),(979,9298240006267967594703),(981,1414162721943052317),(1010,576477796478664718),(1016,139104396075184),(1036,9298244509316563935374),(1037,309521583996802971465259900962),(1052,16174686377),(1054,819735405792378934),(1056,837749804301860922),(1060,139104932995248),(1062,981864992377716826),(1064,1504317179809054790),(1066,1292583126337929242),(1070,623996742093032377856596467912),(1076,581900130853547722569569075361),(1080,138555177107571),(1081,1040445877025063113),(1169,196819561537571),(1170,113813011112078),(1172,3383655),(1173,3383583),(1174,2629919),(1177,10551947470165694996502),(1179,1058459725644046478),(1185,8486484160886587252763),(1188,1135039612953878729),(1189,594245071879327059109264850984),(1190,3481959),(1191,1121514518809747640),(1194,1085496717980852429),(1196,116562259992721),(1197,3547423),(1200,1080949679992578107),(1206,113812742217870),(1208,1135043461982617785),(1211,72846340956976084891861126),(1212,1711436585998639164),(1214,2629947),(1216,1139543212648317130),(1218,16174932128),(1219,136905574195401),(1222,3481935),(1226,114859759901063630058643488),(1227,3383643),(1229,2580767),(1231,1134987379708313724),(1232,14698553551),(1233,16980254927),(1234,16980238496),(1237,2072776),(1238,1139530563230318670),(1244,3449175),(1247,2547999),(1249,108207347069405839422177310),(1250,3416445),(1251,14315123807345938333762),(1254,1139547611231699122),(1257,3416411),(1258,4219253764885110406635521900691482),(1264,139104932995256),(1265,968388282987126926),(1267,139104933011688),(1268,139104933011625),(1270,16712106041),(1274,8486484121853924925523),(1277,1035930179346415677),(1281,13208413754460270542886),(1284,8633787858466026315806),(1288,9335169526511208620205),(1292,9335174031210683621558),(1293,8634058125027579117706),(1302,950361788171845811),(1303,127008023134415),(1306,9298275992726473170974),(1308,1117021357562339383),(1309,13651153631026661179442),(1312,136351656902713),(1313,132505379938511),(1316,1058466322848465038),(1320,1139543212648317098),(1321,13651108582383788974135),(1323,3481963),(1324,11585073225236054728730),(1325,932341339932188702),(1327,1085497268072218825),(1331,2028466290842674116885172300431366),(1332,1139543212648169648),(1335,1711436585461702716),(1336,118211393167510),(1341,3449191),(1343,968390482010407111),(1344,1703969),(1350,1794248),(1352,16711614569),(1354,1121530463741853896),(1357,1135044011469906035),(1359,1040449725651320982),(1360,16174973137),(1369,133605361377430),(1372,1058466322915647686),(1373,1094503917571096746),(1377,120410617782426),(1381,1121528814205984976),(1385,1099011915513651410),(1388,1135039612953886928),(1389,13356005721448725102666),(1393,931042135182645058132356423741),(1398,12765628834200219279389),(1402,981871590654828571),(1405,1139539913509298381),(1407,26296202859679909463449626),(1411,284753715345052483775252078606),(1412,10551893412126692425745),(1423,14020102025498287628317),(1424,118211392749703),(1425,11437373169657520209951),(1428,86441553801710807428620317),(1429,124806650757288),(1430,13208413748962376736809),(1438,15906537672),(1439,136905573720217),(1443,13208413754460270772294),(1444,1558295504352436253),(1445,136904701657257),(1447,10551947470165694996494),(1448,119861130453138),(1451,1040455772629491847),(1452,136905574195431),(1454,123615100291544634567647238),(1456,11806492700365767835677),(1458,10551929453568162258958),(1459,14362820694),(1462,1121528264047263861),(1464,1441220608355901472),(1467,76473708761179823500034248),(1473,8634058125577939419334),(1475,282280554205729115229634494482),(1477,122407096840658888262115334),(1480,1638557),(1485,111829881547431942942285874),(1488,12507189738243388162054),(1494,819754099772031030),(1496,12618090910408166268998),(1498,1010267275345448851108805279782),(1502,8560329705972183711912),(1503,76171292834334579537576138),(1510,76473450479738995181469900),(1513,4722722284834474115089),(1517,16711614581),(1521,12618090908207934595091),(1522,14429085719),(1528,9335137998015014060238),(1539,14430126103),(1541,1121523315976626377),(1542,118210789040281),(1545,132506990485703),(1552,1139544311555596466),(1554,1085496717980950733),(1555,14429634631),(1560,1121529913046376658),(1561,127008761258150),(1569,1657386792259280913),(1570,11806479223655571611689),(1574,1085485721589465289),(1576,1121528814004502732),(1577,1121523315976560841),(1583,3357699279667662995478),(1585,1058466322848276625),(1586,828762947891413043),(1588,127008761233513),(1594,86441553801713007995387935),(1598,1139543212648112304),(1603,13355924648406880313355),(1605,136904701190297),(1610,12215115830),(1611,932356186829086859),(1614,12214255646),(1618,13208386729564038815782),(1622,13651113095330338922551),(1623,12212194965348715659298),(1627,98416425255046),(1628,8966135548799832473746),(1630,73450582456316567458594962),(1632,8523413684433464967302),(1633,11806492700365230940177),(1634,6789122481387425939603),(1640,111829918476942290041921591),(1642,11437499272096421175334),(1643,127008023109782),(1644,1058466322848104590),(1646,128107534688406),(1648,8634058129426230091926),(1649,9298194954321929101383),(1652,14027448477),(1653,13892845725),(1654,8634058074443668545626),(1656,16711852216),(1657,1121528814205796553),(1658,1116992773615460380),(1659,129207784546474),(1662,7600896314770914394139),(1663,8855274911783164182555),(1665,11806492698165737947153),(1670,810742502202261534),(1673,1094503917638443174),(1675,132506722140336),(1685,2028466291749516073564784185065478),(1686,1058470170803527855),(1687,138553096478876),(1688,7933045807683017572498),(1690,1085496717980590253),(1692,13577348635934797389872),(1694,1121528814205984944),(1695,1558304301049831450),(1696,1139544862318485692),(1698,9298276032309361516649),(1699,626472622208528154501192302766),(1700,1765440743427858438),(1702,13355924648408021327914),(1703,4612208486017445126173),(1704,1819518574713471015),(1708,9335169527061702738093),(1709,98967590600871),(1711,30225396254380090508771338),(1714,1099011914909573335),(1715,133605361377415),(1716,139104932765880),(1717,136903225057464),(1720,247604330274300416515931127814),(1722,8486430102296889712670),(1723,71032878391039350506381512),(1724,1040418382992457758),(1725,11437499272096421175318),(1731,981870484633411611),(1733,75264524642109965081100456),(1744,1094495120404390089),(1745,1094502817254269082),(1747,11437373169657520111647),(1749,11806492700915456532505),(1750,94911671576630870917136428),(1752,711652309847171095),(1758,1035914785915191329),(1760,12322888959833724805134),(1761,13959946393),(1762,208915598770236),(1764,1324114368224616471),(1765,1121512869139513513),(1766,12765664862997775114269),(1767,1914089222441812010),(1770,10537345169),(1772,71335294263840300300902575),(1777,1135039057962598461),(1778,8855419025868774957083),(1780,132506990280849),(1781,41875732783973988844894913459260096719),(1784,8043744286519219970071),(1786,1085494517749383337),(1788,136905506594969),(1789,13208332681419566997542),(1790,16616688715104353277841031299877453839),(1792,1117005969499996217),(1795,98967926169768),(1797,7626800101776549144912080545464376),(1798,8966099522201434030248),(1799,708177872841491411418101317646),(1800,6862891436128740794384),(1802,9150566947541339070491),(1804,9298140900131283918875),(1813,8855148809893817745441),(1818,8486484144393913065499),(1819,9298253506070055223452),(1820,8966153568148090634440),(1821,1139497027656360073),(1823,1139547059864403996),(1824,2312442299146564760276648040136722),(1846,133605092925590),(1847,1094492920978464918),(1848,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1523a5ccbd00a9 0x2efc02a46878d0e 0x1db60138cc28ea3 0xb9a3b7c76f00a9) (w 0x9c2a542e7804e 0x1e0e4e680548a97 0x152284c0270a11 0x359402a47879ace)) (q (w 0x1e2e2f18d588f13 0x18a23c6cc2100a9 0x32e402a46298bc6 0x15e02b80548f23) (w 0x36aa2e6c0270b99 0x368c02a4795804e 0x1e6e6d080548f33 0x18423cecab300a9))) (q (q (w 0x1acc02a4611804e 0x5be0b780548d67 0x1523d2ca1900a9 0x9c5e947a99576) (w 0x5f6013817c8f5b 0x340a313c0270c4d 0x9c32d47b5804e 0x1ede0138e0a8cb7)) (q (w 0x18a32ec0270cb9 0x2b4c02a40638bc6 0x1f3671c80548f83 0x1aaa3ecce3700a9) (w 0x9c58f46ab804e 0x1fee73880548fb7 0x12402c5e31a8d 0x71c02a4005804e)))) (q (q (q (w 0x20467378054838f 0x152016c0270059 0x9c10d405980b2 0x34606880548437) (w 0x110a051c0270145 0xeb2221c055004e 0x9c10643ad8bc6 0x1dc60138770841b)) (q (w 0x152412ce0d00a9 0x279c02a454f8a9e 0x80e10180549063 0x164201cc0270071) (w 0x9c24c4591804e 0x103e013840e8933 0x86216bc02705ad 0x9c5b04219804e))) (q (q (w 0x21166898054906f 0x10ca15ac0270569 0x9c10e4433804e 0x43e013810e843b) (w 0x13823f2c0270fc9 0x178c27744e18bc6 0x7ce01381f289df 0x1c5a423cc3100a9)) (q (w 0x9c31f47178bc6 0x1a8e35180548c7f 0x5ca38ac0270e29 0x9c27b4173804e) (w 0x21664f4805489ef 0x152348c0270d21 0x112c02a414b8296 0x18c631880548897))))) (q (q (q (q (w 0x19b2371c0270dc5 0x1a9c02a466d804e 0xfce1f980548d4f 0x7a23b3c5e30ecd) (w 0x124402a41e9804e 0x216e73680548923 0x15023a4c0270e91 0xf9402a4541804e)) (q (w 0x5660ac805487cb 0x1d821ffc02707fd 0x178c0e24761804e 0x25e04b8054838b) (w 0x152164c0270591 0x9c4ca409f813e 0x23e0478054804f 0x152296c52d00a9))) (q (q (w 0x37e402a41cb8396 0xae01580548bc7 0x15221ac43500a9 0x8c42dc405583ba) (w 0xb3c3398335063a 0x1a1437982ef05da 0xc764b088a683bb 0x2fa430c51b1a99)) (q (w 0x174c3a3486585e2 0x1ba43668d7a8ba7 0x21b652082a68e8f 0x21be26b851b1b9d) (w 0x228a1aec46506b9 0x329243ac8a505ce 0xa3c1e548778aa6 0x21ee03c817a90f3)))) (q (q (q (w 0x1ee243ec2211101 0xd64440487f844e 0x26e425843598682 0x1ff40c78c9c910f) (w 0x198244ecdd51127 0x1ee2330c89d192a 0x145c5c8845d033a 0x19843ee88930312)) (q (w 0x1176372839e833b 0x1986372806d073d 0x225c449c339017d 0x140444ec881033a) (w 0x2202454ca410126 0x256c21048bd86ae 0x1941c48634919f 0xdbc22f84370656))) (q (q (w 0x13b427d8ceb0a22 0x325440e86fd0f72 0x224425c87131122 0xa0443e432b911a) (w 0x225c19581a90f72 0x14044488c95103a 0x117e69688808657 0x104c03a857b09ee)) (q (w 0x19842014511833a 0x6742888885189a 0x144626a8713103a 0xf3c2bdc79f1179) (w 0x1cd42bd46619112 0x223a2bdc86709aa 0xdbc1ea84f708be 0x2c1a22fc19d110a)))))) (q (q (q (q (q (w 0xdfc032806d098a 0x117c2098c4d0806 0x1984288857b07f6 0x222c26a873510ce) (w 0x149c40e819d1106 0xed43ee87b90b86 0x69c5c884ed1112 0x9f419586fd192a)) (q (w 0x714372432b8656 0x1bf43dc86f7064a 0x2214195881d033a 0x71664a84d50d06) (w 0x17a42f782b10005 0x134c5c587430a3a 0xb94058813f003e 0x2c2428584f707d2))) (q (q (w 0x20ec3dc836f0dee 0x1a0c442819d1106 0x12c418884d50e26 0x1bf444287b9086e) (w 0x207444481c51122 0x13b41958533192a 0x22a200fcce90007 0x145c5c881a70046)) (q (w 0xe001801f0656 0x7e37589c50bf1 0x1ee464a82811039 0x225a0e2c8910dfa) (w 0x71644081c50a02 0x1172195c4ed1111 0xdbc0e2819d064a 0xdfe64a881d0dfa)))) (q (q (q (w 0xdfc1f4c4ed00b1 0x15bc150437f8006 0x113c1928b910a9a 0x33aa0e2c1c506fe) (w 0x714454837f834e 0x2d3c37e836e838b 0x220464a881d033a 0x24c467832b038a)) (q (w 0x13cc2dd81188127 0x71650881008233 0x7360e6834f0c51 0xc3a195c4390055) (w 0x9d46c5430f8312 0x1b421a7c1c91a7a 0x335440f43fb8e5a 0xcdc05f445d9b4e))) (q (q (w 0x1316401889b08bf 0x4dc41b83370475 0x142e474880d114a 0x1dfc3ac83270c25) (w 0xbb417786ad0cf6 0x2fc198840a864f 0x228441f83270e5a 0x16ec11786490b86)) (q (w 0x12c41888a7b061e 0x48c5e6440b8442 0x88424041238996 0x149c091862f0816) (w 0xcc405f440b8232 0x16ec3c581cd03fe 0x102c11088a2839b 0x73618782cb039a))))) (q (q (q (q (w 0x38d440583370cb9 0x294467683268817 0x4dc0d8821111ca 0x20dc52c831f05e6) (w 0x8bc32485c3066e 0x1bcc1478527061e 0xc4453d84210d0a 0xfec0e6840b0962)) (q (w 0x146c40641378232 0x17fc09181328997 0x48e2dd86590f16 0x294417984cb064d) (w 0x48c1988245017e 0x102c09b87f91012 0xa3c2588a7b0622 0x19242e18527039a))) (q (q (w 0x4641fd830f045e 0x149422d875a8233 0xd3c2b28acb04a2 0x92418941238b76) (w 0xb2c08c81230f16 0x80c18981c48233 0xb4a08cc72d0232 0xb6a091c2d51b92)) (q (w 0x30c3ce41338872 0x1c8a061c74b065e 0xbac08d8d3106b2 0x225c30d86450a2e) (w 0x1e6c04984eb0ffa 0x1e6430b8ac3070e 0x1e242ff8485033a 0xafc061832f054a)))) (q (q (q (w 0x1e1c068883d0256 0xa94242879d1586 0x1dba08dc0c3065e 0x4de06181530f0e) (w 0x46e09b86890235 0x225a09bc1651519 0x1a7c4e287db09d6 0x1ff42c983b10b32)) (q (w 0x52c02b8881103a 0x30441e812b029e 0x3743c3819d09c6 0x17f202bc4850f3a) (w 0xec41a0869f138a 0x225c43383571102 0x17fc04984eb0ffa 0x32dc0838555103a))) (q (q (w 0x15c30a83f1037a 0x1e1c08d8485033a 0x2a3202bc79d01ba 0x1be408d82bf0742) (w 0x15744c3405780ae 0x2e1c3a640c189e6 0x1ba401c84eb112e 0x24ac134826d0db6)) (q (w 0xdbc58485910d3e 0x674445873f0f72 0x3b40b386e50826 0x1ff4096805700ca) (w 0x61208dc8810126 0xc44258412b877a 0x54e4e98108829f 0x16fc5ac82c508d1))))))) (q (q (q (q (q (q (w 0xa820b2c27704ea 0xbcc1b640e781ce 0x71623681f2830b 0x21ba0e6c35114dd) (w 0x50442a422f8b36 0x68c26a42459266 0xc426f842e8347 0xaa406281130052)) (q (w 0x2262018c0c516a2 0x914456411386ae 0xbcc264424591e2 0x440ca839e8493) (w 0x1b4014808514b6 0x10b2008c0c501ba 0x12d40088a1b08f6 0x2102008c1010062))) (q (q (w 0x6ac08b809106ae 0x21341e785170312 0x12d42328ab9084e 0xaa4088806d0062) (w 0x31400880290dce 0x24421285968123 0x31401481b9037a 0x11243c740118022)) (q (w 0x44216842f0053 0x10b2008c031096a 0x4040448c970052 0x10e401884b50022) (w 0xa64aa82068023 0x124c05c8ba108f1 0x1e41c884330346 0xc61cf84e50086)))) (q (q (q (w 0x3d401c892d0761 0x1a4c2dc4091831e 0x22c407a86d28173 0x28bc0088cd6818b) (w 0xcb437a84da8223 0x135408487130eba 0x6f62be837706ea 0x208426a80750e71)) (q (w 0x1ef41bb837506be 0x22bc08081bd04f2 0x81e1af8820837b 0x1e540c583171645) (w 0xc94400425185e2 0x94612887e10122 0xbac17985bf117d 0x1bcc4ad86d504a2))) (q (q (w 0x94607a86390e52 0x88444c84391042 0x9d408888b084eb 0x6a428b41bd837a) (w 0x13b4459427588c2 0x6441ab8899022e 0x1f8413a87bd00ea 0x45e1bc8377064a)) (q (w 0xcdc13482ed046d 0x1ba43b687b50072 0x1e8c34f892b0db6 0x6341ab8899025a) (w 0x600088b500ea 0x1f842518a8d1165 0x118417a85170356 0x45c40080010f7a))))) (q (q (q (q (w 0x1a92000c1bd06f2 0x45e19c856108fe 0xdc40c282670751 0xdec52941bd85e6) (w 0x944458423786f2 0x44c00088af0222 0xde41bb875e8003 0x6000886a8227)) (q (w 0x2084128c35f10d5 0x313427a40018002 0x31d4459427787d6 0x49c1ab8cd91132) (w 0xdd4204817500da 0x2612152c0f506f2 0x1ca44ad82a50312 0xd7c41080f50da6))) (q (q (w 0x151c3de42a59162 0x1d4218855105a7 0x25341b9832d0a72 0x3d43698725131a) (w 0x22c41bd837706ea 0x22bc1038001116e 0x10c416942a5854a 0x22bc1b9832d00ea)) (q (w 0xe4459880104ee 0x108439a86f30226 0xdd426b898d09aa 0x22641af882106ee) (w 0x9de2a882a506ae 0x14e4152c94d09ad 0x22dc1bd837504ee 0x44c10342778002)))) (q (q (q (w 0x8de0a7823685a7 0x9dc435432f9132 0xd3e307864084ef 0x14e21a8c35710d5) (w 0x22fc2588a7b1522 0x22dc1bd837505e6 0x9de13b82eb0002 0x14e419685fb0b01)) (q (w 0x135c53d898d14ae 0xdec1bb83750962 0x9dc45c8001116e 0x154422785d886b3) (w 0xdd42588a7b0a72 0x135c52b85810b32 0x22dc13b88b906f6 0xd6445783770002))) (q (q (w 0x22cc0a981128003 0x21ac1ab8899026e 0x44e39a8112826f 0x4de4358137040d) (w 0x94441080f50345 0xde41ba81371162 0x54e1a8832e826f 0x3141034137826e)) (q (w 0x20c41c588c0818b 0xcb445f85510b8a 0x29ec4c68b470a72 0xddc1ba84b109ae) (w 0x8dc09b88af06f6 0x226400088bb116e 0x208209bc86b06ae 0xd7c26a88990226)))))) (q (q (q (q (q (w 0x30c062411386ae 0x1cd439382d31166 0xd5c44c852309aa 0xb2c435813702a6) (w 0x13ac08988b2818b 0x135c52b8adb1182 0xdec1bb80c51172 0x643580011176)) (q (w 0x21ac000835b1105 0x31629186888003 0x44e0c181e50201 0x211a09bc11100b1) (w 0x56c29484ad0906 0x8040db83f5085a 0x1e44062848c82a7 0x1ea467b81530016))) (q (q (w 0x60c1ab825f04c6 0x44c2918cc10ca2 0x187a089c2a9026e 0xb7416086450b6e) (w 0xe1c61984b303be 0x187a09bc52319ee 0x4dc3c88655075e 0x1c64005816f091a)) (q (w 0xe741e183a107ea 0x33dc3d484b3070e 0x148c34481130a46 0x195402c8718826f) (w 0x89435f41538d12 0x15dc3e084830372 0x54c1d5839d070e 0x44c2da81370a46)))) (q (q (q (w 0x10a41ce833c82a7 0x54c27c86c50347 0x68c08941538226 0x68e29186890d8a) (w 0x8a20dbc0c5167a 0x2ef40b783550016 0x1c640fe82550582 0xf0c1d087511a2e)) (q (w 0x44c29183811866 0x68c123858b02a6 0x3160db80c5026e 0x44e03b813f02ed) (w 0x4de0ba892d06d9 0x54e3f1818b1185 0x5be1388195054d 0x18520c5c64f070d))) (q (q (w 0x1bf43e841a387d6 0xbe291802e836f 0x22444898671114d 0x216c54f41df922a) (w 0x33dc112810083cb 0x18aa0fec52303ca 0xa7c12f81e70392 0x1fec0ac8405108a)) (q (w 0x7f40dc84890c62 0x148c0f28cf7005e 0xe0c2688634805f 0x252c0f7836a82b3) (w 0x6e62d185a10c96 0x1e8405b8129028d 0xf4c0bd89c70dfe 0x21bc2c0804d0832))))) (q (q (q (q (w 0x215c47b86070372 0x415880210a36 0x6e627589148253 0x152c2f788cd0252) (w 0x12fc23280dd0022 0x14e40ac88eb096e 0x15441e182eb194a 0x2a5431e8641076a)) (q (w 0x1d7448089090a36 0x12c453d81090ee6 0x20bc210895b0de6 0x10d426087c08253) (w 0x130c533824e82b3 0x1caa0e4c46d098e 0x133c1b982df024a 0x213a092c00114ce))) (q (q (w 0x7960d781b51bf6 0x79e16a89bf02e9 0x69c08f82090241 0x19dc2d4412181aa) (w 0x5c1fe80470482 0x8d40b08dc5016a 0x1a5c4e281751692 0x1ba4375892b132e)) (q (w 0xc7405f41618002 0x7f618e802c82eb 0x8c40fa8dfd0f45 0x5d424d86830516) (w 0x135427285cd0c4e 0x229c41788f710ae 0x4388831d101e 0x81e07a84e48403)))) (q (q (q (w 0x38ac0c6873f0f95 0x1732104c80f105e 0x229c2728175059e 0xd6c4488229863a) (w 0x20bc0a881270202 0x5260a681490412 0x20bc2768cff03f9 0x1e7408380ff0fde)) (q (w 0x5362ff85fc820f 0x1a7c14289c50aaa 0xd0407a83b10956 0x13ac4078209122a) (w 0x122c41788a709da 0x224421c810711ba 0x12aa083c2210552 0x19da0a8c80f0412))) (q (q (w 0x2c8c16c8d5103ae 0x20ba0fec00101ea 0x229c276815182a2 0xaa4448882f01ea) (w 0x4041af81b911ba 0x802065c0cb050a 0x884065420999fe 0x8de28d89088197)) (q (w 0x229c27681510371 0x224414780f50442 0x41c11088a70552 0x12ea0a8c8dd105e) (w 0x544243800b013a 0x244c4a784f48017 0xf2c40782eb05ee 0x20bc3f780e50b9e)))))))) (q (q (q (q (q (q (q (w 0x224414784d50d06 0x33406a8208813b 0x524057800b013a 0x32c0838221114e) (w 0x2e21c8151090e 0x1f2a04ec747106d 0x229c10c81910dfa 0x20bc00588eb0442)) (q (w 0x3fc1ca40cb8872 0x1d541cf40cd91ba 0x3d467588cd00ea 0x1fbc06687cb105e) (w 0x1fbc6ea84390196 0x24b45b240cb8196 0x1d427b4107830a 0xd5445386fd0f96))) (q (q (w 0x2c4758ceb119a 0x224421c882f0326 0x23320a4c7ef0196 0x1f2c2ba807519d6) (w 0x23ac1aa8dd5114e 0x224421c882f0016 0x54648a81490196 0xe1a0dcc0fd1989)) (q (w 0x155424184ff0486 0x35606a84390eaa 0xa8c06a850102a1 0x22440dc82eb01fa) (w 0x25c206ac1490196 0x6e428080d50942 0xc1c0a480cb1122 0x32c44881490372)))) (q (q (q (w 0x11541ff802c8197 0x22441788221114e 0x6240d387ef0552 0x10e4417800b0196) (w 0x37543aa820e805b 0x3d4475802d08da 0x88445382a91122 0x32e0058439105e)) (q (w 0x48401d83c90a2d 0x32c46e80ff023e 0x1e00381a71baa 0xe9c675865b1199) (w 0x1f2c0c882a91122 0x10e441780070fde 0xa3c0f3403b8dfa 0x884065c8a708aa))) (q (q (w 0xec0c487ef05e2 0xaa44488007074e 0x2c21c882f005a 0x4041ab8200800f) (w 0x20bc0058de5015e 0x19d2016c0070872 0xabc1a386e90f6a 0x2440f381371256)) (q (w 0x224433480f51652 0xaa40c688f710ae 0x23ac05782270f96 0x2c4178de5101e) (w 0x1c21c802d019a 0x5fc1be84008077 0x244c01d89150082 0x2c47588f710ae))))) (q (q (q (q (w 0xac066880f105e 0x40038439005a 0xbac67885068077 0x10602080bf07f2) (w 0x224417580f5026d 0x102057cb3f0c82 0x203c47589151bc6 0x4041ab831c8083)) (q (w 0xec020855d015e 0xb4066802b1bca 0x2c21c882f000e 0x22441d384e48077) (w 0x379401d8e2b0552 0x10e4003800b105e 0x2e0008796800f 0x19e201dc0010ced))) (q (q (w 0x437f40418002 0x336000866a815f 0x2d7206ac0010cdd 0x42ac40fd8002) (w 0x486000858c823f 0x51a0a4c0010f41 0x414c41478002 0x636000881a82a3)) (q (w 0xa1a0c8c001081d 0x403441b98002 0x806000843e80d3 0x1ea107c0010845) (w 0x431d407b8002 0x90e00087488483 0x1992123c0010a81 0x42ea424f8002)))) (q (q (q (w 0x6ee00081ba84a3 0x5da000c0010061 0xd5c01940319256 0x9560b385708067) (w 0x189a12fc7570141 0x24945464277825a 0x1c0a044c08907da 0xa1e308836d04e2)) (q (w 0x1d0214cc4210de6 0x243207dc0f501f6 0x243c44788a50ce2 0x22604481008547) (w 0x218c47e8191121d 0xa961528ca48563 0x11142d880530a91 0xb06154889680a7))) (q (q (w 0x321a069c69301a5 0x48410542d387b2 0x23dc45383330ce6 0x124190420b90ae) (w 0x37543f742dd863e 0x20bc38887550326 0x173416784e485bf 0x8ee11d85b885ef)) (q (w 0xcd44a68311064d 0x135c25882a70a36 0x24242f881d30c22 0x2d9a183c85711ee) (w 0x2bfc190c0dd19ae 0x1154453828f0196 0xcbe022857e8197 0x371219ec06f0241)))))) (q (q (q (q (q (w 0x19ca028c33f00a2 0xe74012433f819a 0xd46154819c804b 0x13521aacb2b0b1d) (w 0x22421abc3910e72 0x14dc2f5407f80fe 0x29644be818486b3 0xdae023807a86bf)) (q (w 0x1e407cc0d501f1 0xdce0898b4f1266 0xccc19a81ef04e5 0xdd60c285f10d8e) (w 0x15521bbc48708e9 0x17e2162c2c50576 0x1c141f443798bfe 0x7e4407437b9722))) (q (q (w 0x1bf403541f9902a 0xdf627684d880d7 0x256421543958872 0x2a4102803c8743) (w 0x33ac1bd403d814a 0x81619c85c8814b 0x20d2035c43900d5 0x2bd432e405d80ba)) (q (w 0x1ffc0c7881e86f7 0xfbc0ce837b0753 0x89c37e802b0d36 0x1ae21c839500d6) (w 0x1cea1d5c6631235 0xd9443c402d805a 0x62405243658cba 0x10e403580a1072a)))) (q (q (q (w 0x4600884b680d7 0x2a02052ca710736 0xcc080406b80d6 0x2960528b908067) (w 0x1622035c22100d5 0x65433341e983d2 0x2f9405143958e06 0xec04343af89ca)) (q (w 0xef603c80fc810f 0x3421e1c0dd0f39 0xb9a068c3f30706 0x43a173c0190036) (w 0xb62024c0490096 0xce443243c9851e 0xf6643d8d2a87a7 0x4aa13dc1d104f5))) (q (q (w 0x4ae69580410a8a 0x1aea1f4c04902ed 0xfbe0ed83ed8076 0xfc6147846d113d) (w 0x35ec1f9c36308fd 0x35e18480d687eb 0x1a21e4c0f50791 0x1c5a1fac0f507ea)) (q (w 0x1fe084877300fe 0x23c43e18281113d 0x1ba408b43f9904e 0x45e08486db02fe) (w 0x23c444b8c751159 0x223c10e888887f7 0xe6606a839887fb 0x24c4448dcd0ff9))))) (q (q (q (q (w 0xd7c04987fc8803 0xda2204c3390836 0xbcc04843698e82 0x246444880711de) (w 0x2242205c33902f9 0x103e440888f0c6e 0x46e07a811b1109 0x20d220cc6b50245)) (q (w 0x1043a2440b8816 0x15bc5c840418a3e 0x223c1ae84ba8837 0x17c4133831286bb) (w 0x22ac189c35b1102 0x133418c44238202 0xa9c1d185890692 0x20fc3ef85f5017e))) (q (q (w 0x22ac300817f0f0a 0xc9434d89788633 0x108c4568b710632 0x108408486f3138a) (w 0xc662e185331156 0xe34211c227074d 0x9e46f44425912a 0x109e0de85af06de)) (q (w 0x1eac1ba83251011 0x2d9c1ae828f074e 0x170c213863306d2 0xd6c03a81410826) (w 0xd6c212810101ba 0x1d7434186d50202 0x108437486db13a6 0x1427b810909aa)))) (q (q (q (w 0xd7618c841302fe 0x225448d833914b1 0xdd644586ec86d3 0x19b405f828b03ea) (w 0x1a6c1d2861106f6 0x24a213c1090db6 0xbfc07c4429842e 0x6cc149857d07fa)) (q (w 0xe94213837b017e 0x1dc00284290d36 0x42436d84f700f2 0x4041ad836902ce) (w 0x5041ae81090db6 0x145412f40f98632 0x59c07c83198312 0xf2c03c815081f3))) (q (q (w 0x22041d3839f09ca 0x1ffc19285f506b6 0xc4c4568aed16e2 0x1084379810913a6) (w 0x22ac26a86830226 0x3e40628101114a 0x89c52080388627 0x2d9a1aec36f0ffa)) (q (w 0xd7204bcc75012e 0x25e04b83a58126 0xd6c04b8d3f0545 0xc4c0a084f70202) (w 0x10844e986830de6 0x314209810909aa 0x25e0b3831901f2 0x3e61ed83250be5))))))) (q (q (q (q (q (q (w 0x64c189c3250fcd 0x13221fec16705c6 0xd6c44482f301f2 0xff421086f30202) (w 0x59c04b889f11de 0x3e619c835e812f 0x37407a802f16cd 0x113c52f89aa805f)) (q (w 0x10a611387ba884f 0x109c46881bd1109 0x108437980970b5e 0x8540dc41bd8552) (w 0x3354078833503de 0x13dc1af85f10932 0x232c4428e01000a 0x210c44d85f711a2))) (q (q (w 0x108436a8167118e 0x85422780bc842b 0x6f604b82a9037a 0x234a10ac11116cd) (w 0x226c46888850ce2 0x1ffc1bf8352884f 0x10045a484af18ea 0x109c0888b6708da)) (q (w 0x274c34187270de6 0xaa408484d50842 0x10b20dec097037a 0xcd40f5435393aa) (w 0x33401d82b50ae6 0x24cc63a832083d7 0x22541b486e10d06 0x9745b342b58282)))) (q (q (q (w 0x132406e80f50a0a 0xaa44428e01098a 0x54212ec0971136 0xf2c0378071055e) (w 0x1c605f839f09ca 0x140c2828a430049 0xda61e28b82804b 0x20940e3829f0f19)) (q (w 0x2b469a844d16ae 0xd8405e81110a46 0x6f412e82a902ce 0x2fa056c25d089e) (w 0x234c19c82a91c02 0x97605680971136 0x113c1b4429f8222 0x95434d8136878b))) (q (q (w 0x104438f8252826f 0xe2409b83250fbe 0x3d4062844f078a 0x6f4455888103fe) (w 0xaa45b3825d015a 0x60c131842c84a7 0x20942298df48307 0xe1c241869502b2)) (q (w 0x255469a8183073a 0x148c5ab844d038e 0x5642b488248307 0x71c0c18a430906) (w 0x148c69a844d16ae 0x4dc19287f482b3 0x24ac17980f50822 0x60e48d83fb112e))))) (q (q (q (q (w 0xce4447809302e5 0x5cc07a800482e7 0x2d9c05681670306 0xa7c0ac82530552) (w 0x97422781bd04ba 0x10443f340ad8202 0x2c8c366844f064a 0x23140888b670122)) (q (w 0xa3c47782f3012e 0x2b444f82a91112 0x5ce0888df082b3 0x4445b380250121) (w 0xaa444f8097118a 0xe241f04025815a 0x3f406283c50e3a 0x1d046d381390032))) (q (q (w 0x4445b38df1020e 0x1ba449586cd0e3e 0x9447883390ce2 0xaa444482f302b2) (w 0x212c462889f11de 0x70a012c097015a 0xcc0b38543064a 0x940b3825f012e)) (q (w 0x9bc0908672804b 0x1419a8333008a 0x173426e806909ee 0x217c44a8913051e) (w 0x6e204bc14111f6 0x134c12340ad84de 0x310c1728015077e 0x9c421b809b0dee)))) (q (q (q (w 0x4ec0bf876900ea 0xe9c37e86b8802b 0x171c21d409b844e 0x26c45686010b12) (w 0x5bc34187850f76 0x229c26a85f102fe 0x3f6455888103fe 0x3e44b085011229)) (q (w 0x3f40a0889106be 0x2b2083c0250552 0x1ecc3e285f1066a 0xd720acc36f0532) (w 0x60e11383a70006 0x218c47e80ad0be1 0x2b619a8339112e 0x2b432e85c9112d))) (q (q (w 0x1dc03c81590306 0x108427b80050de6 0x50404b81070f5a 0x25e01282a901fa) (w 0x3e4312850111a5 0x25c468888506be 0x9415480fd0282 0x17cc11387c2812f)) (q (w 0x19c46bd816f11e2 0x1b54154888905e6 0x23bc47584210de6 0x25e0128097113e) (w 0x9444886690195 0x24ca056c2a9012e 0x1dec4ad8b4f067a 0x32e14786730d5e)))))) (q (q (q (q (q (w 0xbbc57f832103cd 0x8ec19a83330196 0xa3c0a0853304e2 0x204c1bf886c8197) (w 0x3f645582710a12 0x89c52083a703cd 0x50414780fd0f9e 0x3f64558895056a)) (q (w 0xa6c01084c70731 0x369c257813f0276 0x2d9c236874101ea 0x24ac366871f0222) (w 0x14cc13883710dd2 0x317a083c83f0826 0xe245b3846d01ea 0x78c2168111079e))) (q (q (w 0x41c3dd8451010a 0x3f444081ff0202 0x41e04b82a9015a 0x2d9c63a80030ff9) (w 0xa644ad83370222 0x89c44b40038842 0xd4c07d8409081a 0x25b45b3838908da)) (q (w 0x114408080850222 0x3f408381410006 0xe1548097015a 0x4443668df11af5) (w 0x23ac13883710dd2 0x26b447840ad9112 0x37c404884bd0352 0x2b43e1811116ce)))) (q (q (q (w 0x227c477888905e6 0x25c20982a90006 0x59c16f4003804a 0x25e00180250123) (w 0x2ec2056c0f506c9 0x1d0c005803b0726 0xaac10f83670a3a 0x1cd4300821d02be)) (q (w 0x1354456895b0e4e 0x1eec3ef82270842 0x228441f889b1156 0x37543f340fb88da) (w 0x5041b240fd8e0e 0x3d40c9819501f6 0x21e207dc06b0496 0x3ec44f88ef05e6))) (q (q (w 0x25c154819d01ea 0xc035824b0a66 0x3ee1bf812e812f 0x41e3dd85630fbd) (w 0x26946bd86cf0bc9 0x1ac1258189072a 0x2e420afc19d051e 0x1144042842d073a)) (q (w 0x65c083810102be 0x59c154819d01ea 0x64c0c781950496 0x25c209800300d6) (w 0x1407a82148007 0x1ac3b8824a812f 0x8a428081de82bf 0xaa421088910de6))))) (q (q (q (q (w 0xfb20c1c02508aa 0xc0c1e5812301e2 0xf54135826f0ec2 0x7fc45285f1030a) (w 0x1bcc45088ab1102 0x10844ad81130daa 0x65e084875d0c66 0x6f633184251235)) (q (w 0x34fc44784230545 0x1eb403c81bd02b2 0x65c0a084f7000a 0x10844ad86f30226) (w 0x23c20acc4d50e6a 0xbcc33883db0a02 0x59c44f88ef1112 0x65e15484210de6))) (q (q (w 0x109c0b782270f7d 0x65c0ac8e010d22 0x31415484210de6 0xc29981670306) (w 0x60e00180c482b3 0x1d845b383031645 0x1eec0f183cf0222 0x40436a826b04de)) (q (w 0x10842f880bf02de 0x22ac44081ff114e 0xc01288a1107e 0x22520cbc2a902b2) (w 0x3b40c841bd812e 0x223c3fe8005066e 0xbf4445883b0126 0x160a082f305f6)))) (q (q (q (w 0x25c049845f0ff9 0x6f40888b67000a 0xaa40ac8183032e 0xbcc0b984c8800b) (w 0x1444f88ef1112 0x1f7a002c1590552 0x1f3a04bc7bb1baa 0xaa0acc7771baa)) (q (w 0x59c0c98195012e 0x1f20b9c003000a 0x1a0203ec4d50e6a 0xce4290862704ce) (w 0x50421086f300fa 0x369c0e8810100da 0x24428083ab05e6 0xac0b981410fca))) (q (q (w 0x67407a800302ce 0x1ac21086d50496 0x9400282a90306 0xc0b3802b01fa) (w 0x802012c0050326 0x3ea03ec4c70986 0x18401e40fb82ce 0x10b42b182e9073a)) (q (w 0x11440f180850102 0x59c015818901f6 0xc00280250306 0x195c0a240038202) (w 0x9634d85c8800b 0x17c444b403d915a 0x484127406183a6 0x21608b88d28103))))))))) (q (q (q (q (q (q (q (q (w 0x2fa07dc3390e45 0x1dcc1f986af0666 0x424135826f0d0a 0x244c14780690842) (w 0x51647d885f112a 0x23ec44a81171235 0xccc137841882e7 0x1e40dc4183866a)) (q (w 0xe7c135826f00ee 0x2254489819780d2 0xf20dec8fb10be 0x16aa01ec4ed09d6) (w 0xbd4409891b071a 0x70e54684ed09d6 0x225c40a812d06bd 0x1bac4e28979115a))) (q (q (w 0x1a6c68b82670b72 0x139c27684eb0ace 0x70c08041c7951a 0x70e4558895051e) (w 0x70a100c69b017d 0x70e1548003038e 0x22ac0a2864902e5 0x89c3d7414591a2)) (q (w 0x15fc03b87a282e7 0x9ac13782fb0d06 0x18444e84d50c4e 0x4b41af888b1122) (w 0x234a0e3c1f90d36 0x71c096888501f2 0x3e627684eb03f2 0xf20e3c0f50491)))) (q (q (q (w 0x70c299814501f2 0xf6001857d0552 0x159c619825b1a2d 0x185a07cca8d09ce) (w 0x3e41b041458a46 0x13b434d40f98a46 0x70e00181ff017e 0x7e63fe812d09c9)) (q (w 0x1a6c0fc82f3017d 0x92404941f9837a 0x13ac0e181bd03f2 0x30c5b3811b01f2) (w 0xc01e82a90a46 0x9ec14d40f982ce 0x1ba4366871f1b4e 0x3e44428e01084e))) (q (q (w 0x514275861f08ca 0xaa40618b670236 0xf6001803d0a46 0xfac54689a110e5) (w 0xf6001803d01f3 0x1eea0dec33912f1 0x7e60ce839510f2 0xc10ac16706f9)) (q (w 0xa3c3d5403d807a 0x8a645588951026 0xc7a0c1c1830309 0xbdc01c423b8426) (w 0x5fc374812d066e 0x91e3ce8b668073 0x3c40bc424981ea 0xe7c1de84e482f3))))) (q (q (q (q (w 0x96e4a48a8c84a7 0x97601e800309d6 0x225a131c4eb0005 0x1a6c11481850586) (w 0x98c0ef82a309da 0x5fc21086e90d0a 0xaa401e800304ba 0x98c15481c284f7)) (q (w 0xab405981908387 0xec4445883b0533 0x7d409680390f56 0x1a6c05f861119ea) (w 0x108434284d50d06 0x13241e18b66853f 0x24c1d582f3038e 0x77c15181c3053e))) (q (q (w 0x974131817f0dd2 0xaa401e800304f6 0x19a417983aa8387 0x10c05b807a838f) (w 0x98e39f87de84bb 0x6740e381f910f2 0x59c0ca819309d6 0x674035824b01ea)) (q (w 0x70c275825b0552 0x1eea0cec003007a 0x13b401541f984c6 0xc0e1819d04b7) (w 0xcdc13b400382ce 0x70e0968e3e833b 0x60a131c2a91129 0x223414785f105e6)))) (q (q (q (w 0x1ba448088f3109e 0x60e258867f02fe 0x9de08b835b1129 0x19ca13dc5990875) (w 0x168c2c142ab8292 0x140440942b58426 0x2944108819d0587 0x16b408742e58a4e)) (q (w 0x1e0430983150b06 0xccc19a867b0eca 0x23ba174c4b10622 0xa2c0c8814109d6) (w 0x217c47d85eb0526 0x160a17ac4b10622 0xa92109c213047a 0xba40fb823d83de))) (q (q (w 0x7de28d80bf054e 0xaa411483251481 0x424342875d03ee 0x170c172890d0842) (w 0xc482885f11f6 0xb0a114c91b1156 0x98a152c8ab066e 0x23ec152861107e6)) (q (w 0x15f421086851156 0x98c41b82c284c7 0x98e0bf86e91156 0x43c00b80470075) (w 0xc5c18a84e502ee 0x7043c086130526 0x1a0c19983350cf6 0x11e258831109aa)))))) (q (q (q (q (q (w 0x6440fd81c311dd 0x1e0430982930bce 0x184417a82b70ea6 0x217c47d853b008e) (w 0x29ec26a87351236 0x43e28d84b10622 0x2fc153826f008d 0x98c486851b021e)) (q (w 0x22ac48d82291226 0xc47d885f120a 0x202c19287ea808f 0x304c21680a6821f) (w 0x31c12c84eb08b6 0x29e11285af0fe2 0x99c534800502c5 0x29c19885af0c22))) (q (q (w 0x149c4028a511302 0x1bc0bb40058006 0x38c06f82430076 0x7043398273049e) (w 0x29c13681b6814f 0xc943fa82ff054e 0x170c34d8333066a 0x1ba443188fd115a)) (q (w 0x31e26a868302fe 0x13c40ce80450dd9 0xbf43fa8325102a 0x2fc30882fb05fe) (w 0x59c26a8683018e 0x35ea0b1c8fd115a 0x140b141c3874e 0x1702002c0470afa)))) (q (q (q (w 0x1d6192807509d6 0x954007839b16cd 0x13ac4d58369113e 0x1eec03a889b089e) (w 0x1cd43418325044e 0x1a74116400f89aa 0x9cc32d821b19fa 0x220459683a70af2)) (q (w 0x59c3ff834306b6 0x135434184210b86 0x20fc45084b114f6 0x17d415382390fbe) (w 0xd3415783ca82c7 0xd6c4408b2d074e 0x29ec508816302ba 0x228c41f88a10962))) (q (q (w 0x17d415382390902 0x7fa007c101001e 0x11c00780bf0552 0x1f72007c003000a) (w 0x1dc45b3415d86b6 0xda440382550736 0x200c22784eb1356 0xc9411387af00ea)) (q (w 0x1354341815d00eb 0xcdc17982ff0202 0x29c2ad823c82bb 0x202c3fc88090fa6) (w 0xd6c0494163901a 0x170c0e181630437 0x1354341817f0dd2 0x1d415384b10cfe))))) (q (q (q (q (w 0x57408084d50d06 0x11c19b8333066a 0x1d60078003000a 0x7020aec35b19e9) (w 0xa4c01d835b1116 0x6c41188045002e 0x6741d887a30f56 0x1a1426a868302ba)) (q (w 0x61430881010842 0xbf417d817f0dd2 0x86c080415d817e 0x1d40c2815d02c7) (w 0x11c0bf86e9001e 0x1eac14982b0801f 0x1fd41928815025a 0x2fc17d82ff05fa))) (q (q (w 0x22b42108685018e 0x160238005001e 0x34e42e8823f07ed 0x154c17d82fd06c6) (w 0xf34107836a801f 0x1f7c2e580e301be 0x14042cc810b0b82 0x19ec32c84eb044e)) (q (w 0x17fc30286030f76 0x1edc0b7826b04de 0x1da4198800f054e 0x1354341817f0f0a) (w 0x229c2a9883f1142 0xc4518047000a 0x9c421440758afa 0x31e05f86110bea)))) (q (q (q (w 0xd8c69c859f1ae1 0x1da417982fb05fa 0x31c41f88a102fe 0x227c04d81d881bf) (w 0x1eec35484eb0d6e 0x5bc135826f0c0a 0x8406f82a70f6e 0x22942408877082a)) (q (w 0x228c45380c700ea 0x1402388a1107e 0x1354341817f0f0a 0x1d600184b114f6) (w 0x3a04dc5011015 0x140418e87f91012 0x1ff204dc57d0136 0x19fc0e185010552))) (q (q (w 0x5ca063c3370962 0x37e280831d02de 0x1da419b809b018e 0xcbc3d1409b82fe) (w 0x31e26a8683033a 0x9ac06385010e41 0xbfc17d87ef0fd2 0x9c40b940e385fa)) (q (w 0xa4c043415d901e 0x6c41188045002e 0x6741d887a30f56 0x108434284d50d06) (w 0x5cc280815c82e7 0x26c05f861101c6 0xc00280470afa 0x846a4409b80ea))))))) (q (q (q (q (q (q (w 0x7663548b4701c7 0x1fe4404851b10ee 0x29ec18e89fb101a 0x140417e82f30962) (w 0x83e19a8333066e 0x146c35480e30a71 0x20242a9826f10ee 0xc744fd880d0ff2)) (q (w 0x29ec33f81c30a02 0xcd419983370962 0x83c06f820f054e 0x84c0ec40df866e) (w 0x1f5c3f5851b10ee 0x38e3f687ef0fd2 0x6440e8887711e5 0xa4c08082650412))) (q (q (w 0x5cc0d8821100da 0x4b40ce87a30f56 0x1354341816702ba 0x108434284b114f6) (w 0x99c05f82fd05f6 0xbf407181630c22 0x18440c282fb05fe 0x1d404d80df017e)) (q (w 0x5fc3748005008e 0x4243ae84b114f6 0x5bc0db40758006 0x5fc3b4869b001e) (w 0x245443188fd120e 0x614160400f8afa 0x5fc3748047001e 0x3e00280750006)))) (q (q (q (w 0x23f417982fd1ae1 0xcd4199802110c6 0x16742e5409b915a 0xedc05740df8e5e) (w 0x18c38d8753092e 0x1e14199809b054e 0x218c47e88ad02fe 0x243c28d8b4710ee)) (q (w 0x24542588a7b120e 0xbf41358d7080c7 0x2fc308818505f6 0x2d1c01080df00c6) (w 0x3c487851b10ee 0x23f443189151a8a 0x29ec3ae8075120e 0x12c408486e90ed2))) (q (q (w 0x14023800302fe 0xc8c11880a6800b 0x1a1426a86830282 0x74c0fa83390842) (w 0x5fc37487330ac2 0x3c27688ee801f 0x5cc40983250fe6 0x23ec42f88ab03a6)) (q (w 0x9ec2ed400f8b86 0xa9c2c482670aa2 0x5fc30087850bea 0xc940124021800a) (w 0x15f400786490042 0x140078205000a 0x7c1b6400f8afa 0xbe4053401f8b32))))) (q (q (q (q (w 0xcec180402183ea 0xa7c40982cb025a 0x84c01087f3064a 0x1a0c37486850eba) (w 0x108408480bf03ea 0x74c26a817f0a36 0x2414455890d0672 0x192400188fb10be)) (q (w 0x8600785c3000a 0x1b242fc85a30d59 0xbf419282950d36 0x228432485f505e6) (w 0x168421d4025907e 0x16241a48493023e 0x2ec01280bf0746 0x1e4c1888b710bd6))) (q (q (w 0x12c42a586e90f0a 0x228c452848102fe 0x841028601107e 0x3e0028003001e) (w 0x40447d857d04ed 0x73448640219156 0x22ac48983390042 0x28ec0e88c648043)) (q (w 0x12ec1c484651406 0x2c5b38105181a 0xbf42d285a70382 0x2dc417581ff0bea) (w 0x29ec1888589083e 0x12c42a986e90f0a 0x228c453855702fe 0x81430088a1107e)))) (q (q (q (w 0x14001800f0042 0x2cc1458190800b 0x952007c4e50b9a 0x1b1a010ce190a02) (w 0x6a42b6402583aa 0x18e27588ac808f 0x1ff403ac0f50991 0x13b440a409b99ea)) (q (w 0x84031812d09d6 0xd5c0b880008043 0x33744bb84be80c7 0x216c1ef838704fe) (w 0x99c5b383310fbe 0x17c43a0818501ca 0x22b4080835b1102 0x1354341817f0dd2))) (q (q (w 0xa72053c4e501ba 0x1edc137826b0572 0x7fc2f880bf0b7a 0x29c45382a91102) (w 0x84002817f0f0a 0x228c455883f1142 0x29fc25f40a78006 0x25644f18386815f)) (q (w 0x18b41cd8b768177 0x37e15f864f1486 0x225401c82171025 0x6e2071c2a909ca) (w 0x1a403b826f04d6 0x1bc09081dc820b 0x47e272842102de 0x2ec1d08e3b03c1)))))) (q (q (q (q (q (w 0x694468850300da 0x244c082811f0f9e 0x204c3f98b6701c6 0xe410c80f501e2) (w 0xaa444a84e509ee 0x23ec42f891b11de 0x18fa071c0a70042 0x1645b386e5044e)) (q (w 0x1415484e502ce 0xe6c42d838682bb 0x37e06f84bf00a6 0x1ee20b1c06f03d5) (w 0x222c41d81630ac6 0x2d9c372874101da 0x5dc00b815d01be 0x1394374868301ba))) (q (q (w 0x59c154817f09aa 0xe9206fc0050006 0x1ba402c8b670e82 0x1354341817702fe) (w 0x8405380050552 0xfc0b1807a82bb 0x2244003873b01d6 0x5c209885711ee)) (q (w 0x24dc42d80ba800f 0x2ee06e87c7007f 0x2d1c28c8afb0315 0x374590800682e3) (w 0x223408f80ba800f 0x1b427288f3109e 0x5c426a868302ee 0x29ec25f83890736)))) (q (q (q (w 0x2ee27280dd0962 0x139406e8ce11355 0x5fc37480070176 0x1354341817709ca) (w 0x58c0d587b8800f 0x3b436b888b1076 0x1c5b386e50e82 0x1ba43418177002e)) (q (w 0xaa40bf84d509ca 0x59c06f815d0826 0x29c01080050006 0xdc1c3400781c6) (w 0x256405480ab00ce 0x1f4442d81a500b2 0x2d9c40a81630fea 0xe407580e504ce))) (q (q (w 0xaa444b806107f6 0x5c374868301ba 0x5fc26a84e500da 0x23f443188f109ee) (w 0x8400280e3000e 0x9244404007814e 0x225201bc0dd000a 0x21fa033c0dd0492)) (q (w 0x3b4445883b02c6 0x1e745b386e50e82 0x1c0b3803700ce 0x3740bf86e9000a) (w 0x13543418177002e 0xde01082a909ca 0x37401b8249112d 0x8400282a909ca))))) (q (q (q (q (w 0xbdc05f4007800e 0x5041548021912a 0x1c455833911de 0x19e2098058806f) (w 0x95403380a50bed 0x9bc453406782ce 0x1a6c1a48673064a 0x17c40c28121074e)) (q (w 0x2dc4450883f1102 0x1c324817f0dd2 0x189c17e8374814b 0xce403085610ce2) (w 0x2dc42be8077014a 0x5dc272817f0dd2 0x1a0c002803700ce 0x1c32482a909aa))) (q (q (w 0xf8c408842a80ef 0x12fc1cd885b070e 0x1dc21380a581ba 0x19c272817700da) (w 0x5fc26a86e90d06 0x1400386490552 0x4fc0eb815080cf 0x7fc3a08da71646)) (q (w 0xc451889f1102 0x3b47204077800a 0x222c27285cd0c4e 0x158433882fd0e1a) (w 0xaa403b833900c2 0x1ba4341867f16e2 0x2d9c0bf84d50962 0x1924002803700ce)))) (q (q (q (w 0x21742014037800e 0xb52030c44f1032 0x19ca033c1430606 0x3c40908151004a) (w 0xebc09f813b00ce 0x7fc5b881850692 0x22ac451889f1102 0x12c433f88a1107e)) (q (w 0x1c001817f0dd2 0x19f2012c0050552 0x2222033c70d0282 0x11400b807b06e6) (w 0x5dc17b81b30166 0xacc27285cd0c4e 0x1584520811500ce 0x1a0c25280250672))) (q (q (w 0x5fc37482a309aa 0xaa401b80070c92 0x22ac5b88076804b 0x19c3a0809280ef) (w 0x945b38077053e 0x1ba4341867f0546 0xaa40bf84d50962 0x960038649006e)) (q (w 0x3340a3834b0dc5 0x402580b101e6 0x1e4c37484d100c6 0x14bc2fc403782fe) (w 0x1a2c3dd40638a62 0x24a408086f7082a 0x6141c486e91256 0x10f4276869b0df2)))))))) (q (q (q (q (q (q (w 0xafc06e81a31136 0x30c3ce87990a32 0x9400386490006 0xaa444088ab000a) (w 0x50c1814067824e 0xf2c33f8349016e 0x2d9c07a84b1017e 0x2284002800700ce)) (q (w 0xc45188ab107e 0x19e15481ff1102 0x9400283c309ca 0x1dc1038b6680ef) (w 0x19e154888100ce 0x1e7408180ff0e79 0x19c415f8cf50296 0x2fc02b80c30072))) (q (q (w 0x1de0bf86e90672 0x234466c8061038d 0x3d45b2800100da 0x192442f8905112a) (w 0x2d9c26a868309a2 0xce405f8a4100ee 0xc00382a900ce 0x24a030c005004a)) (q (w 0x4b404d80610ce2 0x2d9c0bf86e9024e 0xce405f8a4100ee 0x1c01282a900ce) (w 0x3902012c003000a 0x189c27282fb0166 0x9401082f70b9a 0x2fc0fa879300c6)))) (q (q (q (w 0x19c19c81d302fe 0x1600280070552 0xdb437481610061 0x22b441f869b0ffe) (w 0x49c0368cd8800f 0x963a08b650043 0x87c03980f30391 0x1cd439386830b2a)) (q (w 0x1cc477403189aa 0x6f444f4061920a 0x3864030894300e6 0x5a412a85f70a02) (w 0x5fc3c9824b02ce 0x18603584d50e4e 0x1ac125877111dd 0x1de6ea8dbc80cf))) (q (q (w 0x59c0c780991016 0x29e00180050137 0x1c6c26384c30481 0x89c47886010aae) (w 0xff438387e711d6 0x92c0f280a70062 0x5fc3c987850326 0x12c4188876714f6)) (q (w 0x59c030806700d6 0x2312018c003000a 0x92c03080310ee2 0xc6001800500d6) (w 0x1860c98195020d 0x155c16485a500f9 0x19e19c86010bf2 0x23ac11385531c32))))) (q (q (q (q (w 0x5041fe87070fce 0x92c4a18e1500c2 0x1e143b48193032a 0xc443b3817f0f26) (w 0x1ac00181670962 0x1860188413000a 0x59c220837f0eed 0x154c03388f080fb)) (q (w 0x1c1c3f388eb044e 0x26c0af889f07fa 0xc4209806100fa 0x1e143c983110ece) (w 0x92c0bf84b10ed2 0x64c0ca800300d6 0x1d52018c00502ce 0x2c32f40618ac6))) (q (q (w 0x28c11a846707a2 0x135439a817f0f0a 0x92c37d877f0e86 0x64501400b80d6) (w 0x131c253817b0d1e 0x18340f440678952 0x1dc04c407d85f6 0xc4015800300ef)) (q (w 0x56204cc00502ce 0x59c018802b032a 0x134c14d409b800a 0x17da053c39106ae) (w 0x5ac0a080a7020e 0x64c0ca824b02d2 0x1354393809902ce 0x3702053c00500d6)))) (q (q (q (w 0xf5c0b680f30256 0x1c4c0f28d3f0866 0x12c453d84d50e6a 0x2a6035824b08de) (w 0x22b2055c1670631 0x2c63dd87df044e 0x1cd469f800b0a3d 0x338c5a388fd09aa)) (q (w 0xb7c2a9850111a6 0x59c015806b0496 0x242005c4b114f6 0x2a2048c0050156) (w 0x92c04a83d700ce 0x1a0c0bf876900d6 0x12c453d85531246 0x135439a82350146))) (q (q (w 0x7b46ea815280cf 0x1a0c0b3802b00ce 0x29c055800b09aa 0x1ac01880990136) (w 0x19e0488003000a 0x14c42978ae300c5 0x2c0488067012b 0x5fc3c987850ed2)) (q (w 0x26404d80a70156 0x2e00180050062 0x14043e885630fe9 0x59c0158193032a) (w 0x19e00580050062 0x1ac12580610ef1 0x131c30e829680c3 0x634028807d071e)))))) (q (q (q (w 0x25c19c8c45049a 0x1e1437480a308de 0x1084342817f0f26 0x12c453d85531246) (w 0x1ac0c981950496 0x2c0338061012a 0xac04d80a70156 0x1da404c81670062)) (q (w 0x1a0c0bf87930f0a 0x64c07e800509aa 0x140b380310056 0x2c10a80048017) (w 0x2e03b84d8800b 0xdc2018c54d0395 0x5e2028c2ef04de 0x15bc296406180f2))) (q (q (w 0x11642ee85df0b62 0x7c69e406784f2 0x59419c82eb0bfe 0x7e44b85bf16b2) (w 0x146c0fb8213064d 0x23d408b890e80ef 0x4a4185890880f3 0x1dc183407d9202)) (q (w 0x214c305886280ef 0xaaa048c1b1036a 0x197417782ed0462 0x1a419c85610a1a) (w 0x1ba442b88f7122a 0x1354341806102fe 0x95851e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,136354945515551),(2,16644522015),(3,343035533571541199243478917571377608515610),(4,139104932995150),(5,8486488649093051850783),(6,132506990543021),(7,19109822904841900322993826641530314778),(8,118211393142935),(10,2047628078051506941291794001784775734800301508877126688785),(15,5111783787106088913506412085559328),(16,1058466322847064079),(17,136904701501641),(18,708172734943746073946409402399),(19,14020966784797604536352),(20,1085496717980836020),(21,86871888511009),(22,1080939785864765552),(23,71032915135853724371771415),(24,1121528813870252146),(25,16174932113),(26,837755302798901281),(27,2442101759366151978968425057591092927604711451),(28,265742616732360733),(29,1823976541990764550),(30,1117021915707818015),(31,71032324934638755090907250),(32,34458297014635613919461382),(35,14228365457),(36,58830448975883),(39,14429650968),(40,1441214006856851488),(41,1085496716705767610),(42,1121525515335147634),(43,986406528108871734),(44,119861197521010),(45,1139543212648317134),(46,1134993977985957921),(47,136903493329049),(48,10551893424771143294983),(49,208915598712892),(50,14362787926),(51,5050916749440526446031913398444146),(52,247611886318976968973818789919),(53,1761313),(56,282267860447734166629275320337),(57,103367400792108542871592982),(58,3209999211993493667871),(59,18582440458197078118141972640854060856041682106559899751432224),(60,76170960229920369300398112),(61,23575307942155871548686342),(62,61481845719325617891637261857251524658),(63,4868357730336064831845895062315120),(64,7890565455356656166736593024065546),(65,9298140883638609731611),(66,5111677286176934997575028611407904),(67,32038157726939636452900870),(68,14698537099),(69,8560329705974331482318),(70,8670956121173276352647),(71,118211527426162),(72,138554169499683),(73,12215099446),(74,5111761466099827669776568462606367),(78,34758794281953104350126102),(79,139104932913266),(80,86871888756769),(81,6107578394),(82,8670938102372357783575),(86,34759827313132031034253338),(87,968390482010407062),(88,837737704304345104),(92,96722920717973624549802014),(94,1139539364089037007),(95,4026990624),(96,1139547611097423986),(97,8338914727845095194738),(98,129208120197234),(99,2150183023828508639873210566041629),(100,132504574214174),(101,11601353052495474909730381347532284220424931843977408671899665),(103,9187577553474702426318),(104,75264155653179249926963314),(105,792357796324554009355804409886),(106,1769933346462318598),(107,9187293788211378331798),(108,9187564032779678744752),(109,1121498023584948377),(112,13423067166),(115,76473745654669071705620632),(124,129208120205519),(125,563013729055604768),(128,174),(130,18777373877034661764033056755624828934),(132,416),(133,86446239720617418101612566),(134,827030392371196752716760342545),(135,1085493960878817304),(136,15503909071),(137,10551947481160811274251),(139,37783175091530654948974624),(140,139104395567159),(141,542280003749715227038449917975),(142,1053928081825472543),(143,18777373827515850492025972285337903119),(144,14351814606019314769930),(145,93702598165047054264844328),(146,2121223767992764304133457803596774729419829073878620192774),(151,86871620321313),(153,2072609),(155,623987673119892043589476409366),(162,1058472920723660914),(164,14351832620417824284678),(166,208923651973180),(167,371),(170,581898015011997952938223976583),(171,1450127),(173,14228791503),(183,62126165319697),(186,8855274910680699306016),(190,9150404802557564420126),(191,413),(192,132501889859614),(193,594280738806770214743078035488),(194,1441218405239021600),(195,109412398870107956041179215),(198,37783396483984737727635490),(203,2292159897098957734867316498489366),(204,126458267287752),(206,32438411845661),(219,138549002207248),(220,136122750940485778154724214206602305159174),(221,1193230081073897613502191620003070664092303370),(224,14905419600110310195234),(226,522480784801194034),(227,623996742056138865518175526967),(230,68727060914236),(231,194621209362531),(233,68723436552224),(237,1324114368224616454),(239,792357796619945124310748626976),(241,113813010899089),(242,1612415116274950179),(243,16926990841650492131721238),(246,927828394321231905),(249,63779392602162),(251,4036603680928788265304912242890043921801691168),(252,986390576868032528),(253,1558295504352665631),(254,421969577030705656456758333513648002187274),(256,1135009371148189728),(257,139104932995186),(261,39880612835046621321395870992745816074),(262,460562359671187540424050270239),(265,13355924648405873598509),(270,517972787127312463),(272,187),(273,113810057953313),(275,16979796113),(277,10551947467966604615705),(279,4612203994514123972650),(282,190221619118106),(283,8855491060922825105507),(285,11585037196439035723821),(290,5111707018196975146580953457221654),(291,986390583042785366),(293,14362001441),(294,11585118278274758623263),(296,3189129079498501617188107814150684140422447110),(297,123615579906890551083130902),(298,981886983817388059),(299,1058466322848489614),(301,120407127375905),(302,23575935203518019092471814),(303,1085454381278830623),(304,1400975),(313,277328793864097631546246447120),(314,16174522513),(318,16174547101),(320,563012079787958289),(321,1711436585461702715),(323,96723215973965198516518944),(332,1193225991038563485151610531389329626622017559),(336,1121523862779265176),(339,3758489632),(340,183),(341,2028387053007461865898507810070534),(345,450647957179610338971116322833),(346,13356005718149585920045),(351,15705358563),(354,115461137539186),(355,139102113751193),(361,13355924648407215857675),(363,2312474499490454489182211777249312),(365,16979836961),(366,1414163272303001611),(367,131951999451169),(368,120410348306460),(369,981871590655082529),(371,517972787932028935),(372,4036603680928788265304912132200573380002644002),(379,18136064266755552825303066),(386,1657452763560927249),(387,4868357695575536308212293714706464),(390,9335174029561348718773),(391,16980516897),(392,3449203),(393,1085487367500546072),(402,16174522521),(403,33801217365467661710479232388333880489371964375074),(404,96768433111182),(405,10469916705),(406,1504246261309063238),(415,247603725516224686323537100806),(423,136903493353586),(424,442401),(426,1058456975187476648),(428,111829918476949987696984103),(431,36574249064727902658232346),(434,4243016879569996300310),(438,175925887434784),(443,8670956121173276205203),(444,1711502556964683836),(445,65892287042749350055206967),(446,14698135585),(447,13892821145),(450,1121528814138876111),(453,8389492795),(459,12027664488512367419398),(463,17594266599438),(467,83566574952471),(468,837756402578964513),(470,9298280541413661278323),(471,968323949811458074),(476,891425031574052344718489354278),(477,16643981342),(484,93695994163116321102151711),(485,30790016974870),(489,562982392705581081),(492,3189142691458380711835854386085780607027331094),(493,96722109187342873920225336),(494,12175256455500821782538),(498,1035946126091075698),(500,86442144147048117584379915),(503,30829084315358019092299782),(504,65893319875754501448589363),(505,777461105199692869254003482673),(506,3501638965414092419356260011880152476537847839),(508,76170370253894177145102426),(509,5801393134317497750423480742182943),(511,18438295717155610491609113),(514,124258908258418),(515,596757829582484924594896044208),(517,76171477040524195503800350),(519,8855491099960185692214),(524,51509653890049997393332488773183012898),(525,136905372803229),(526,66528238829624),(528,432),(540,159),(545,563012631691485213),(547,963870379506655255),(549,75264524660120517112094834),(555,14228791441),(558,767579045237236939775961128998),(561,16174915760),(564,9187564043223227007144),(565,8855148803290304872478),(571,59487983428382150590640564383324520527),(574,74962256073004392680521758),(576,8634112156672665083962),(578,120410953375858),(583,563013732679901243),(584,1121514519010951282),(588,517946396431958042),(591,1121528812528042168),(597,37781108803955435071840278),(600,420),(604,28723617905),(606,37783174879837282938126358),(618,428),(620,120407127719969),(624,7505070978810781986970028349177906),(626,17594266632214),(631,70730646661362233630933022),(633,16980336840),(634,14698479773),(642,16980181149),(644,32438814507037),(645,4746623645332425819207001845456928),(646,68723436568618),(647,1053921485226065969),(649,563012083009781840),(650,16174547089),(657,129208120270962),(658,15705333875),(659,15436898419),(671,13892821137),(677,63779392733266),(678,136905372598441),(679,1139547610090717298),(688,1441220604195176480),(708,1693419988130267192),(714,4243215057748501389391),(734,544997684231733304),(735,136905372786872),(736,86446239720617418101612558),(742,32989308665882),(745,4612095891077415190557),(747,819742001720664094),(752,1666466566462398514),(753,136901345615986),(758,9187577554025263587538),(764,1711436585663037500),(775,136905641074802),(776,4026925088),(777,921139219441970303187357696050),(779,124259512524914),(780,139104932929767),(795,68727060914235),(801,136905574121529),(806,1121528813870293106),(808,1058473471284658290),(809,58829979664463),(814,517946946456313882),(819,1116992773749678110),(825,14315123789751604543522),(833,3514655),(834,3547451),(835,9187577556224219463794),(841,1080950781651591198),(844,136905372541104),(845,138550948626493),(848,139103993348269),(849,9335174026810422042738),(850,1441220604195110944),(851,9187537018878160076914),(852,14499591230488700059682),(853,66527433523256),(854,14794739135668052885538),(856,3187015),(857,139104932528242),(860,86445058993852977741291542),(862,30225285546889652440727562),(864,1135044011470151795),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(874,3547447),(876,3383611),(877,3416379),(878,13892845713),(879,1040451375120064627),(881,960756330244797695200460029984),(887,6368939089060312379133258705018920),(888,94906506713487256041439262),(891,10551893412126692392977),(894,1286289),(896,1135044009322422387),(899,981871589849776161),(900,1139547611030405333),(901,1058472916629209118),(902,8043618185727237677083),(903,16175030432),(905,3514703),(906,1657386792527716369),(915,3514711),(920,981902930159935603),(922,3514715),(923,8634112154473641828406),(927,14698094737),(928,10551929453568162258970),(935,13892722831),(942,3416427),(945,15089999657227509891106),(949,7505070978810781734718419558088734),(953,3416435),(954,10738704529),(961,1139547610090455154),(970,1441184869798633497),(974,120410952876146),(975,1558295503815794719),(978,9335174026812368273522),(979,9298240006267967594703),(982,355801964828901393),(986,1441182120080048145),(998,8486488680436113932402),(1004,9298127397581155958898),(1042,8043744285425212391538),(1051,1441184320109936669),(1052,16174686377),(1060,139104932995248),(1064,1504317179809054790),(1068,139104932405362),(1072,109412029908202684592807978),(1074,32989040082969),(1076,581900130853547722569569075361),(1079,517973337956999210),(1080,138555177107571),(1082,70730646787462470421659686),(1083,108203325485551235583762470),(1091,343),(1097,68723436617760),(1102,1135009372893020214),(1197,3547423),(1206,113812742217870),(1216,1139543212648317130),(1229,2580767),(1231,1134987379708313724),(1233,16980254927),(1234,16980238496),(1237,2072776),(1249,108207347069405839422177310),(1250,3416445),(1264,139104932995256),(1270,16712106041),(1274,8486484121853924925523),(1284,8633787858466026315806),(1302,950361788171845811),(1306,9298275992726473170974),(1308,1117021357562339383),(1309,13651153631026661179442),(1313,132505379938511),(1316,1058466322848465038),(1320,1139543212648317098),(1324,11585073225236054728730),(1341,3449191),(1350,1794248),(1354,1121530463741853896),(1357,1135044011469906035),(1360,16174973137),(1388,1135039612953886928),(1389,13356005721448725102666),(1398,12765628834200219279389),(1402,981871590654828571),(1405,1139539913509298381),(1412,10551893412126692425745),(1425,11437373169657520209951),(1430,13208413748962376736809),(1443,13208413754460270772294),(1445,136904701657257),(1458,10551929453568162258958),(1462,1121528264047263861),(1480,1638557),(1485,111829881547431942942285874),(1494,819754099772031030),(1498,1010267275345448851108805279782),(1517,16711614581),(1521,12618090908207934595091),(1528,9335137998015014060238),(1539,14430126103),(1541,1121523315976626377),(1554,1085496717980950733),(1555,14429634631),(1561,127008761258150),(1576,1121528814004502732),(1577,1121523315976560841),(1585,1058466322848276625),(1588,127008761233513),(1594,86441553801713007995387935),(1598,1139543212648112304),(1605,136904701190297),(1614,12214255646),(1622,13651113095330338922551),(1623,12212194965348715659298),(1640,111829918476942290041921591),(1642,11437499272096421175334),(1646,128107534688406),(1653,13892845725),(1657,1121528814205796553),(1662,7600896314770914394139),(1670,810742502202261534),(1687,138553096478876),(1690,1085496717980590253),(1695,1558304301049831450),(1696,1139544862318485692),(1703,4612208486017445126173),(1709,98967590600871),(1711,30225396254380090508771338),(1716,139104932765880),(1717,136903225057464),(1722,8486430102296889712670),(1723,71032878391039350506381512),(1724,1040418382992457758),(1725,11437499272096421175318),(1731,981870484633411611),(1750,94911671576630870917136428),(1752,711652309847171095),(1761,13959946393),(1765,1121512869139513513),(1770,10537345169),(1772,71335294263840300300902575),(1781,41875732783973988844894913459260096719),(1795,98967926169768),(1799,708177872841491411418101317646),(1800,6862891436128740794384),(1804,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25e0f881af07dd 0x34204cc7750f75 0xb6204dc48509d2 0xa3c6bd8139012e) (w 0x29e0218019012f 0x2a61cf84e505b2 0x201a055c06d0b81 0x8cc04340b386fe)) (q (w 0x126407581b1008a 0x10200bc0170cba 0x5541d94041836a 0x11612b8a49070e) (w 0x2ba043cc2710e9 0x461c3839b0022 0x2be06e811b048d 0x228c44f80731135))) (q (q (w 0x384205dc887016f 0x59c2728cfd0dee 0x153a066c4d50d06 0x1622068c783145a) (w 0xa3c3008cd506b2 0x1f3427687d881bf 0x282451a8cac81c7 0x144a075c81f1056)) (q (w 0x22b444d87bb086e 0x209c1bd844281db 0xcb2078c7f70682 0xf540c38535086e) (w 0x226c45280ed0f76 0x3b645388ad113e 0x9f43878d2f01c1 0x2a342b78ad881e7)))) (q (q (q (w 0x34d408040fd889e 0x40e0f1810081ff 0x402083cc630201 0x23408041159bb2) (w 0x46e1058100811b 0x40200fc01f0201 0x1ac125406780ce 0x49e28087f68203)) (q (w 0x4a633380bf066e 0x1440f840b0596 0x131c0c6412b8596 0x20ac41488170b7a) (w 0x1184192812e8273 0x1b5406f85170056 0x5fc21087730f0a 0x4e441781890212))) (q (q (w 0x199c41582db106a 0x207c09581010596 0xeea06fc439000a 0x1b2a06fc0df000a) (w 0x4e632286410bc2 0xfac12b82610b2d 0x2bec38483870e62 0x75c12e413b8a4e)) (q (w 0x5bc3a08b651646 0x256c40f88a3114e 0x4fe0d784210daa 0x140c68680db1b95) (w 0x6943a780d70652 0x1fdc06e8db10d26 0xa3c41b8d7b1646 0x99c22e81d1027e))))) (q (q (q (q (w 0x1b540bf86e9054e 0xb5a06bc4130842 0x20fc45088a7027e 0x14c429585ea81b7) (w 0x35e21c80d6827f 0x13ac40f80f50215 0xbc43ef82c7034e 0x10844ad86a101ae)) (q (w 0x1942938afb134a 0x50e16580df0276 0x201c6e18c750de1 0x140427589a30fa6) (w 0xbc41f98611066e 0x256c147813f01ae 0x12c418884210d0a 0x4ec57d80650286))) (q (q (w 0x1a8406f857d0596 0x13ac08540d78a4e 0x2c43dd80e50dfa 0x10dc08640e58c92) (w 0x229c44d881f01ca 0x2a5466e863c81cb 0x12ec23281f30bfe 0x4e41758d7b01ba)) (q (w 0x256c21c80e5051e 0x135438984210daa 0x35c06f84b10622 0x3d427580ba81cb) (w 0x4ee21c881e821b 0x39403280d7021a 0x89c6d840d78596 0x1b5403a8d7b08d6)))) (q (q (q (w 0x6bc15540758842 0x2d941e487410032 0xcd419b8127021b 0x1d417683f30c22) (w 0x108434286d512b6 0x12c4188828f027e 0x35c21c807505de 0x15f416580e500ca)) (q (w 0x8ac05840758266 0x256c40f87ff02de 0x1a8c1aa40d78842 0x8d423283cf058a) (w 0xf6c06b8af50146 0x5fc26a86e90e6a 0xbac28084eb02ea 0x10e416d86b310b2))) (q (q (w 0x1d606f864900ea 0x5ba051c7310759 0xdfc3dd87df05e2 0x3d435c80d78a7e) (w 0x1e9c44f80a300ca 0x12e434185270596 0x1d445680df114e 0x145c38083ac8147)) (q (w 0x9c40d587ba81cb 0x1a6c43286110fbe 0x226c0728143841a 0x1d4453881f0146) (w 0x5c27240a381be 0x45c41a8e0f1c32 0x12c44ad8311027e 0x1e9c00bc28f0842)))))) (q (q (q (q (q (w 0x28c29380750afa 0x205413881b6828f 0x2454469803900d2 0x4fc08b883510c6) (w 0xa3c0a384b10622 0x10e403a857d0146 0x1a6c432804e8147 0x396072819f0342)) (q (w 0x207c1d481950131 0x386405641478312 0x33aa056c101106a 0xf1c321414b8312) (w 0x71407080d30bfe 0x1dd428b83f90282 0x19741bd817f0dd2 0xdf4070c0ad0672))) (q (q (w 0x1d416f8147051e 0x28c080818901be 0x67c67540a38872 0x96012806482a3) (w 0x2241bb808d133d 0x20d401c8815004a 0x96210895b0596 0x8617b8021073d)) (q (w 0x19406e803f0fa1 0xfec03684e5023e 0x23f448a8e0f1c32 0xb2c03a883510c6) (w 0xfe210895b0146 0x171c464801b0a79 0xa041c5819700f6 0x18c0e984b114f6)))) (q (q (q (w 0xbdc09e839f0f26 0xce40bf86e90ac2 0x94c0208bb48037 0x6c48088cd00c2) (w 0x29ec4ad82f7027a 0xb3c16681b30962 0x1a1417686ef051a 0x15840e981f50842)) (q (w 0x5fc3c980630dd2 0x1e74032401b8672 0x10616580dd01ea 0xbc434d837f0fbd) (w 0x1eec138816f0c22 0x1b64538075020e 0x50c00080e300c9 0x1344036889b015e))) (q (q (w 0x20fc05182cb00ea 0x292036c8a71146 0xe9c032837f0156 0x42a03dc2cb01ea) (w 0x256c051807b01ae 0x19203dc8a70842 0x23616580f500b2 0x23408586f70131)) (q (w 0x1b403d889b0286 0x28c03a88a7103e 0x1bba036c42112b6 0x7d41768021059e) (w 0xce40e9856100c6 0x1ba403a857d004a 0x1084342817f0f26 0x65c469402180da))))) (q (q (q (q (w 0x6c43188fd122a 0x15f41658021015e 0x28c03a80df0c5e 0x1cfc3ea402180da) (w 0x20d419c83d30172 0x5fc37480750042 0xdfc3f3402180da 0x158417b81411b0e)) (q (w 0x1ba401f833907a6 0x184082402582fe 0x23f448a8e0f11a6 0x15f4012801b10c6) (w 0x256c05180750c5e 0x8403680df0842 0x2e46ea87d48037 0x20d4078833907a6))) (q (q (w 0x1ba403680210036 0x6e21c807502fe 0x6c21c814b0055 0x1b743dd40218146) (w 0x960c487ff0336 0x7ec3cf87c507b1 0x34c0b780f50282 0x1c1c1da8d6b05d6)) (q (w 0x7b40f284ed1722 0x51c16f87750a2e 0x1ba408081890056 0x1cd4210895b02fe) (w 0x10e42588a7b09aa 0x6c05180750042 0x1244008401b81be 0xf8c08a85dc8023)))) (q (q (q (w 0x32010c5b1088a 0x266c126400d8b66 0xe0c06c402b98ea 0x112c0228d7702ae) (w 0x191201fc43900a6 0x1a62022c34f18a2 0x145c2a68a8d10d2 0x1a0c0854053889e)) (q (w 0x296406486e101ea 0x227a036caf51a5e 0x192003c255000e 0xa3c03681e7180e) (w 0x127432082eb000e 0xe1c34d82550942 0xb2c54d80c91722 0x62400485c30afa))) (q (q (w 0x113c20980210a2e 0x37c00d852700a6 0x106c15040078872 0x34412406d835a) (w 0xcc01f806d0bc6 0x145c00384390022 0x37c16580210a9a 0x3502003c01b089e)) (q (w 0x20e470383310c46 0x13cc1088c7d063e 0x2144679401194a2 0x16bc4c084f3079e) (w 0xc4409f8084807f 0x12f2036c28f0962 0x13d203ac2f101d2 0xbac40180450702))))))) (q (q (q (q (q (q (w 0x234c41185610072 0x3040bf86e9000e 0x203dc0df0036 0x79441a890701ea) (w 0x1e52042c4b114f6 0x20d43fa82f107fe 0x662046c17f0dd2 0x445f840999536)) (q (w 0x149c02d80988023 0xfe01f8bf080b7 0xd2c39f88650fbd 0x2f8c37b82510f76) (w 0x10844ad80f500c2 0x134441f84d50e4e 0x29634d88648147 0x207c0d0819f0fbe))) (q (q (w 0x2ae456870f0146 0x2ac05b80f50275 0x16c0328391007e 0x6c16588a31136) (w 0x1c9c3898527000e 0xfd201fc0df09aa 0x4fc21086850daa 0x16e2588311051e)) (q (w 0x6840cf80a50fe9 0x1a6c041865c814b 0x20d4052870f04fa 0x218c04c806500b6) (w 0x4fc008811700da 0x1a14188803f051e 0x37c2be84210962 0xb2c00d8527000e)))) (q (q (q (w 0xfe07a84aa8023 0x16427680af0199 0x1eea02cc3e500ce 0x1bdc01b825504ea) (w 0x16403280f50e82 0x20fc1658439103e 0x256c44d88a31142 0x80c45680070842)) (q (w 0xde06f801b0022 0x80c02c80271069 0x5fc3c986e90872 0x309424f840480b3) (w 0xe4000810e80b7 0x19e2588a7b03ca 0x14640338d751385 0xa1416682cf00b6))) (q (q (w 0x7d417582ed0dde 0xce40e9856100c6 0x134403d808507a6 0x1e4c37482030afa) (w 0x29ec210868502fe 0xdc02c80650962 0x1c00884390596 0x20d202dc0df0036)) (q (w 0x19c462406d87f6 0x1ee210895b18ea 0x1ec07883250fa9 0x7d417686ef059e) (w 0xce40e9856100c6 0x19402d806d07a6 0x1e4c4ad868500b2 0x15f40bf84210dd2))))) (q (q (q (q (w 0xdc10182cb000e 0x37c008801b0872 0xde21c81468023 0x10e41bd40598022) (w 0x1c3c5f880590d36 0x440c480070a4e 0x440c4827d0036 0x9f419540078036)) (q (w 0x440c4800700b3 0x49c41a40078036 0x20a40be8117066e 0xf42be82cb103e) (w 0x1062008c439000e 0xcd419981ef035e 0x1b5405f82a719aa 0x12c4188813f0842))) (q (q (w 0xcd416e401b851e 0x76c35b80d50d52 0x3bc2af860508ba 0x107436d86d501ee) (w 0x42421083cb0d56 0xb6c41a405b851e 0x16c3b984a91476 0x175c08081090796)) (q (w 0xa3c41488170596 0x14cc419882f103e 0x10e40088007007a 0x20d451a80fa8023) (w 0x6fc6d6405b8a02 0xec35d86c30246 0x1b3436c86c7003a 0xd7c37481350262)))) (q (q (q (w 0x1fdc19b8837013a 0x20cc299857d00b6 0x4ba00ec28f102e 0x60202dc1890a2a) (w 0x175c40f801d0312 0x1c01e82cb1066 0x1c2a008c4390022 0x44003803d0872)) (q (w 0x765ed85ea8023 0x12742f6403d829e 0x18e36f83870c42 0xc442f583f10a95) (w 0x30cc4d5407b8962 0x186431e40839ab6 0x1a845a580830c46 0x18f42ff807a8107))) (q (q (w 0x18c03289ab0ad6 0x1c00880830a32 0x18e27e84eb0596 0x23c407a846d0489) (w 0xc24234407b906a 0x1ffa041c5bf1916 0x19041bf85ff1a9e 0x4417582f10fbe)) (q (w 0x2145c88136810b 0x18c456802301ea 0x19407c889f08da 0xb2c00380110222) (w 0x40c3e840238276 0x20d403d80cb079e 0x218c47e891511e2 0x194031862f0afa)))))) (q (q (q (q (q (w 0x1c00880f90222 0x1f9a03dc0230596 0xae015803f0166 0x11b41bf85d30fed) (w 0x1d401588270faa 0x3e4088806500f6 0x8c14782cb000e 0x54401240238872)) (q (w 0x52c1114025828e 0xe14011802b8872 0x7e2011c011000e 0x1a6c308886504e2) (w 0xfca01fc8a709da 0x18443428311027e 0xa3c21084b10036 0x15f401f84ed0d36))) (q (q (w 0xfe03180070a66 0x1b8a00ac0150f59 0x1dd434d810b0242 0x1c4c08980150f76) (w 0x1ba4346879312b6 0x5fc21084d50286 0x22b444f889b103e 0x14cc41f88a1114e)) (q (w 0x5c0118063000e 0x10e401f80630afa 0x15940318870802b 0x560038011002a) (w 0xa3c16f818901c1 0x404008814706fa 0x1b0421c8063002a 0x56003801100c6)))) (q (q (q (w 0x35e40d3802f0199 0xa8421c85170e7e 0xf9c1c3856b0116 0x26c3d38b4b0d4e) (w 0x1e942be80c5028a 0xb2c00380110a46 0x10e412d4017802a 0x1c00a8017018a)) (q (w 0xe1c1e08030802f 0x1a1c32880290c1e 0x148c00b856500aa 0xb2c0038011002a) (w 0x146c15a8612800f 0x25c176877d0372 0x1d045918149027a 0x1b544ad80f516ca))) (q (q (w 0x4fc084875d0842 0x462588311051e 0xa3c28d8b6d0bd5 0xd9200ac4b10622) (w 0xf240d781fd027a 0x40421086d501ea 0x18dc4174017851e 0x4243ae82b5002e)) (q (w 0x146c2f784710bd6 0x40414784b10622 0x8e0c18904802f 0x2d41358333067d) (w 0xa9c05f81af03ae 0x108436a8cd51af6 0x12c4188828f027e 0xa60bf86e900a2))))) (q (q (q (q (w 0x29ec42b80771201 0xa3c09f81090eba 0x21a017c4b10622 0x139403280dd05a2) (w 0x10844ad82cb0e82 0xd146af403f800e 0xbb413586bc80ab 0x13402a80bf0c22)) (q (w 0x13ac456822f15b6 0x120445288a700a2 0x5fc37488a11146 0x13600381090eba) (w 0x20342878dd5074d 0x232c01c8069032e 0x8dc4804063905a 0x1fac1bf880a80d3))) (q (q (w 0x6c41582f10072 0x13c086806480eb 0xf4c15a86090faa 0x1b544ad82cb011a) (w 0x4fc084875d0842 0xa3c25883110bd6 0x2fc4f68286809f 0xb2c1bf873f0d36)) (q (w 0x28d203bc17f0dd2 0x1dc027407b800a 0x17fc0bf86e900a2 0x12c4188851b0bd6) (w 0xaac32e4077851e 0xad430481f50026 0xc1c01683390ac2 0x1dc42b8915105e)))) (q (q (q (w 0x1ba403a851b0bd6 0x4fc084875d02fe 0x2242588311051e 0x13400384eb00f2) (w 0x4e422340138872 0x232401182eb032e 0x1a428d801b1056 0xa3c09f82cb036a)) (q (w 0x42016c4b10622 0x10844ad8b6505ce 0x20d419c80b880ef 0xf2400c8010810b) (w 0x33c032808516ca 0x244028804f0e7e 0x256c0bf86e90596 0x17bc23284210daa))) (q (q (w 0x1e401685eb0bfe 0x18bc14784b10622 0x20bc04a88cc8023 0xb42f5807b0022) (w 0x1c258831100f2 0x4c275804d051e 0x1cc454a40118872 0x17ac5cd85ff00ca)) (q (w 0xfc06b82548027 0xc4416580050026 0x229424088a30962 0x4ec44f88a7000e) (w 0x12469f40198022 0x125423981bb007f 0x135439a85ef0bd6 0x16742cf84b10622)))))))) (q (q (q (q (q (q (q (w 0x4243ae83d50b02 0xa2401f86bc8093 0xf542c0859f0092 0x1cd400c889b10c2) (w 0x2284084875d09aa 0x227c45284811146 0x1ba445380510022 0x203200cc00702fe)) (q (w 0x1c41680390a02 0x1bc201fc0190872 0x12600288270a02 0x1dc03287310029) (w 0x5fc37482cb00a2 0x212c413802f0c5e 0x146c024862f0026 0x192421c8075007e))) (q (q (w 0xc4421086850596 0xa3c00880070962 0x14fc40340158032 0x209c47583f90072) (w 0x146c2f5807b0026 0x1e4258831100ea 0x541658011051e 0x4e21c8019000e)) (q (w 0x5642980631211 0xfe16580050251 0x1dac07a81e5032d 0x29ec165806509c2) (w 0x12c4188828f027e 0x18bc067802f0093 0x17ac23285ff007e 0x4fc00a802d0bde)))) (q (q (q (w 0x19242588311051e 0x1c00880190026 0x28e4280850a802b 0xbac285404d800e) (w 0x13e00381390a02 0x125c09283b51355 0x165407480ef01ee 0xe44039846d19a2)) (q (w 0x134317804f00ca 0x214c46588ff11d2 0x1cd439387130596 0xc44147813f09aa) (w 0xe5a026c0070962 0xa40eb83b705a6 0xbcc43b8b470b7a 0x1ab4358877f0c26))) (q (q (w 0x4243ae8a7b0ce6 0x5fc3748051027e 0x12c4188851b0bde 0x13e19a8333051e) (w 0x6c442588611085 0x1ba40c283ba80c7 0x11dc270407382fe 0x1cc02784a51736)) (q (w 0x29ec165802300c6 0x4243ae84b10622 0x191a011c28f000e 0xa429c82eb0aa2) (w 0x19427082d30722 0x17ac23285ff019e 0x29ec165851b0bde 0x4243ae84b10622))))) (q (q (q (q (w 0x27d43294029851e 0x239c175813900ca 0x8c014801b1192 0x12c418882cb009a) (w 0x640098649051e 0x540b380070022 0xb4c08d8d7a802b 0x84c59682f3030a)) (q (w 0xc1c466802f00d2 0x192400a89011212 0x108436a817f0dd2 0x4243ae84b114f6) (w 0x560098019000e 0x11942ff80cf00f5 0xb402485ef0bd6 0x1e414784b10622))) (q (q (w 0x1c00a80110026 0x1f2009c4390032 0x4c03f81df01ca 0x4400c828f002a) (w 0xc440bf86e90596 0x21d2008c0070962 0x226c1c88b9b05a2 0x228c452889f0176)) (q (w 0x4cc0084013800e 0x1cfc3ba8034802b 0x4c44d87150f76 0x229c456859b004a) (w 0xc440bf8769114a 0x4040c480070962 0x3aa00cc0150022 0x1dd43e44023800a)))) (q (q (q (w 0x624416811d032a 0x136400b81b6804b 0xa0c41a4029832a 0xb7c0bf87930052) (w 0xa4005882a8053 0x5400c8439004a 0x239a005c0070022 0x2b4012821d002e)) (q (w 0xac14784e10202 0x642588311002a 0x1c008800b00d6 0x29c3a0400b8872) (w 0x461e480f516ca 0x4ea00acc0b1355 0x5200bc00b0006 0x2c00380158a4a))) (q (q (w 0x314c4d54019802e 0x9ac19f40298a4a 0x2c8c15382910512 0x18437b80b105e2) (w 0x1d0402180291136 0x192400580f516ca 0x20fc21086d512b6 0x1ba445380511142)) (q (w 0xb2c032800702fe 0x5e00b80190276 0xb2c00184390ccd 0x2f2001c5330036) (w 0xc143d8401982b6 0x1f5441182270c8a 0x540328011105e 0x5fc3b482cb0032)))))) (q (q (q (q (q (w 0x1c21086d512b6 0xbac0018d6905e2 0x2c29980170036 0x5621c82db0872) (w 0x115c27d869b0399 0x50c38a85170f76 0x5fc3b481111136 0x1c45288ad0b36)) (q (w 0x190434d8378802f 0xbac17887df06fe 0x14fc3dd4019915a 0x1e4c00c816f0402) (w 0x2294456859b02fe 0xa600388a7000a 0x105c1c48c690a25 0xb40518254805b))) (q (q (w 0x50c38a87bb0eea 0x2d943a080291136 0x207c2cd801700ca 0xb2c45288a7115a) (w 0x1da400a800b0a4a 0x1c210895b02fe 0xb65ed85f88053 0x108436a828f0151)) (q (w 0x20d4247882e805f 0x119425d80dd005e 0xa3c32085ff03e6 0xdea017c01b05d6) (w 0x1f5419c8dd50e7e 0x1940088835010a 0x1e400182f1005e 0x14cc16580290036)))) (q (q (q (w 0x5fc37480150016 0x1c21086d512b6 0x1dd43e840038872 0x62441a805d032a) (w 0x9416f82830017 0xc00a81470023 0x10e4003817f0f26 0x56002813a8007)) (q (w 0x1e0c06882bd0619 0x9600180070596 0x96012809f057d 0xa60038003002a) (w 0x1eec076801902dd 0x166c16586fd0186 0x229445384d50e26 0x1d740bf8793115a))) (q (q (w 0x1c15f80030212 0x6406d402f9146 0x1943c9859b0826 0x73434d881f005e) (w 0x229c456817f002a 0xa40018007114a 0xf5400040198596 0x1af42c280191136)) (q (w 0x3d45b287410086 0x166c451802f00ca 0x4243ae84d50d06 0xb2c0bf86e900a2) (w 0x7341a4869b068a 0x229c450883f002a 0x22b400388a50006 0x152000c81f0052))))) (q (q (q (q (w 0x2b6c2c187410096 0x14cc00b81cf00ca 0x1a0c2cd881f0002 0xb2c084875d09aa) (w 0xc0e687630e8a 0x14441f88a1114a 0x229c003817f0dd2 0x1eea000c029115a)) (q (w 0x67c44d87750e2a 0x73434d800102a2 0x22b42cd817f0ed2 0x1c45288a70052) (w 0xcdc3fb4001806e 0x10e423e817d008e 0xb2c00084f9000a 0x5e0018007004a))) (q (q (w 0x71c21c88931069 0x5c00082cb000a 0x1b40324019800e 0x145c04784ed004e) (w 0x203a012c37f034e 0x9440a880d0c6e 0x400182cb0072 0x5fc3c986e90032)) (q (w 0x1c00b842112b6 0x20bc31b882c8007 0x18dc3f74019906a 0xc04683d30fda) (w 0x1c00080170032 0x5e09980038872 0x408489c50021 0x10e400380170006)))) (q (q (q (w 0xc3c01f80148003 0x1aca001c4390002 0x463c180d10576 0x146c174823b064d) (w 0x1d7453d84210d0a 0xc44147813f0212 0x212200ac2ef0962 0x400182a704ce)) (q (w 0x18441a387fe802f 0x2c43ef8269064a 0x228c00b82f1064e 0x1c41f88a10902) (w 0x18bc32480010b86 0xc258831114f6 0x203434c8504802f 0xa9c41b81f704ce))) (q (q (w 0x42e180070036 0x5fc374862f0c92 0xa3c09f81090eba 0x33540d784b10622) (w 0x5c00184210daa 0xbac4f08000802f 0x41018003002e 0x20c07340178006)) (q (w 0x46416580170aca 0xe09980030002 0x10844ad806f07d1 0x48414883ca802f) (w 0x1d641dc81d70076 0xd243b181c10ce6 0x5fc374836d068a 0x241a00cc4b114f6))))))) (q (q (q (q (q (q (w 0x7da00ac863002a 0x1ba42b0801b10c6 0x4fc084875d02fe 0x6e2588311051e) (w 0x1eec3da80170031 0xdb434d827d0352 0x5fc37480010b86 0x1c45288a1107e)) (q (w 0x143178003115a 0x101c12a83ae8033 0x99c34c80fd113e 0x1f7c192869b0c22) (w 0x1204451801905e2 0x207c00280070006 0xb3c01e40258002 0x2bb444f873f019a))) (q (q (w 0xc943ff80251136 0x6417582f10fbe 0x1cd4000881f000a 0x1c24088a509aa) (w 0x8a00cc4391146 0x13ba011c0070006 0x19cc139808117b6 0x74c16e81b10462)) (q (w 0xbbc00a83390a1a 0x18bc00d82eb05da 0x1a144ad85c30046 0x4fc03c80010842) (w 0x12c41888019051e 0x5621c80070006 0x624000870f0025 0xc4400a802b0202)))) (q (q (q (w 0x1c3c17140138962 0x3cc12f824d0eea 0x108434280010016 0xa3c00a81890006) (w 0x1eea005c4390026 0xc940d483a700e2 0x41b6869b04fa 0xc0bf86e90016)) (q (w 0x190434d814c8027 0xbac17887df064a 0x5fc3c980050026 0x4ec0008003115a) (w 0xb2c002840a8027 0x166401640158006 0x6602284450bba 0x6e04683251029))) (q (q (w 0x30c170806700c9 0xafc00082cb0082 0x5041e980390016 0x1ba42b0833905ee) (w 0x1e009800702fe 0x640038313100d 0xbdc13382eb0282 0xce41e981d30ac2)) (q (w 0x2c00080390036 0xc0bf87930dd2 0x112003c013002a 0x158413382eb08c6) (w 0x54003883503a6 0xc0bf86e90016 0x1e21c80010026 0x2009ca431bd5))))) (q (q (q (q (w 0x1c0c4800b00b2 0x2e21c812a800f 0x145402d83250141 0x10e400581890002) (w 0x400186c08017 0xc2001c00b000e 0x2c001864d1542 0x2072000c001000e)) (q (w 0x225a001c0010552 0x41a84007881e 0x9bc15680c68017 0x18442e680bf0462) (w 0x560968337033a 0x224444588810afa 0x327400080930ffa 0xd4415480198002))) (q (q (w 0x171c29c401b8002 0x25b41e783890b02 0x9c43dc81030e9e 0x4242848a7b0eba) (w 0x1ff4446851b0962 0x4400340238126 0x223c01182bf000a 0x400d88811122)) (q (w 0xd441548001193a 0x9bc007401b8002 0x222c41d88810c22 0x27c003400f8002) (w 0x2074002812d001e 0x1ff419b88910036 0x6444788810126 0xd4415484390002)))) (q (q (q (w 0x17c28340078002 0x2407f8053175a 0x145c0d6854d0826 0x140198021089e) (w 0x40498007103a 0x178c0068bac801f 0x145c0d6800f0a4e 0xcc22780930a9a)) (q (w 0x4003881d000a 0x2400f400d8872 0x22040038413001f 0x3272006c00d0002) (w 0x40068019800a 0xf741458cae801b 0x21bc2c3831f0b42 0xc6c00e401b856a))) (q (q (w 0xbac0fa81410036 0x1d7435283390566 0x225c44e86850622 0x12c408480170dd2) (w 0x1cdc0bf80090842 0x223c445883b1102 0x260028001111a 0x1c3430b80570025)) (q (w 0x2400888970566 0x104c00280330f72 0xafc4478881000e 0x464e800d0002) (w 0x104c0078018800b 0x140008881000e 0x1600083510552 0x173405f826f0531)))))) (q (q (w 0x4b419b850909ca 0x24c40e87fd002a 0x220441d888b1122 0x2c21c82a90002) (w 0xab45848272800f 0x17344ad823103ea 0x10840ce80bf0c22 0x22143fe812d066e)) (w 0x4440883b1116 0x24c00385c3000a 0x2c00182a90002 0x2210872)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3947,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1000 82),(R u34 Z1924 34),Z2966⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R Z1232 u96 96),Z2096,Z3335⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,Z1418,(R u112 (R u110 Z2371 110) 112),Z3642⟩,⟨Z755,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R Z1984 u55 55),Z3003⟩,⟨⟨Z396,Z4057,Z396,Z396⟩,Z1274,(R u110 (R u98 Z2160 98) 110),Z3463⟩,⟨(R Z614 u108 108),(R (R Z1470 u31 31) u61 61),Z2513,Z3718⟩,⟨(R u112 Z810 112),Z1780,Z2761,Z3881⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3986,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1095 18),(R Z2037 u48 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z634,Z1510,Z2623,Z3771⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨Z275,Z4014,Z275,Z275⟩,(R u95 Z1169 95),(R u112 Z2057 112),(R u63 Z3266 63)⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,(R u95 Z1372 95),(R u110 Z2309 110),Z3595⟩,⟨(R Z695 u46 46),(R (R u95 Z1600 95) u96 96),Z2670,Z3813⟩,⟨Z953,Z1880,(R Z2911 u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2972⟩,⟨⟨Z342,Z4040,Z342,Z342⟩,Z1239,Z2106,Z3375⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1436,(R u63 Z2394 63),Z3670⟩,⟨Z777,Z1746,Z2732,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R Z2006 u111 111),(R Z3015 u114 114)⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,Z1287,Z2174,Z3488⟩,⟨Z619,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3724⟩,⟨(R u112 Z818 112),Z1790,Z2776,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u112 Z2042 112),Z3177⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2233,Z3559⟩,⟨Z651,(R u32 Z1515 32),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2875,Z3913⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4018 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1196 32),Z2067,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R Z1391 u123 123),(R u112 (R u110 Z2357 110) 112),Z3614⟩,⟨Z725,(R u32 (R Z1627 u31 31) 32),Z2680,Z3826⟩,⟨Z966,Z1888,(R (R Z2933 u59 59) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3958,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R u98 Z1950 98),Z2990⟩,⟨⟨Z347,Z4046,Z347,Z347⟩,Z1251,Z2117,Z3424⟩,⟨⟨Z559,Z4162,Z559,Z559⟩,(R Z1445 u96 96),(R u63 Z2401 63),Z3684⟩,⟨Z782,Z1763,(R (R Z2748 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2011,Z3085⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3495⟩,⟨Z624,Z1500,(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),Z2782,Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u112 Z2046 112),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1355,Z2276,Z3575⟩,⟨Z663,(R Z1549 u96 96),Z2647,Z3792⟩,⟨Z917,Z1854,(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨Z305,(R Z4024 u23 23),Z305,Z305⟩,(R u32 Z1202 32),Z2080,Z3321⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,(R u32 Z1400 32),(R u110 Z2362 110),Z3618⟩,⟨Z735,(R u32 (R Z1631 u31 31) 32),Z2691,Z3833⟩,⟨(R u18 Z972 18),Z1898,Z2946,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u23 23),Z1971,Z2995⟩,⟨⟨Z356,Z4051,Z356,Z356⟩,Z1260,(R u34 Z2132 34),Z3456⟩,⟨⟨Z569,Z4166,Z569,Z569⟩,Z1455,Z2488,Z3697⟩,⟨(R u32 Z789 32),Z1769,Z2753,Z3876⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3982 u23 23),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z2027,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),(R (R Z2218 u108 108) u111 111),Z3501⟩,⟨Z630,(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2053,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4118,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2300 u46 46) u61 61),Z3589⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),Z2655,Z3800⟩,⟨(R Z938 u23 23),Z1868,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨Z318,(R Z4030 u23 23),Z318,Z318⟩,Z1218,Z2089,Z3327⟩,⟨⟨Z536,Z4147,Z536,Z536⟩,(R u32 Z1406 32),(R u112 (R u110 Z2367 110) 112),Z3633⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1668 1) 34),(R Z2697 u114 114),Z3840⟩,⟨(R u18 Z985 18),Z1905,(R (R Z2961 u123 123) u125 125),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2968⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R Z1233 u96 96),Z2100,Z3337⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,Z1424,(R u110 Z2374 110),Z3644⟩,⟨(R u95 Z756 95),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z1985,Z3004⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,Z1277,(R u110 (R u98 Z2161 98) 110),Z3464⟩,⟨(R Z615 u108 108),(R (R Z1471 u31 31) u61 61),Z2525,Z3719⟩,⟨(R u112 Z812 112),Z1781,Z2762,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3993,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u112 Z2039 112),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),Z2226,Z3524⟩,⟨Z637,(R u32 Z1512 32),Z2624,Z3773⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2859,Z3908⟩⟩,⟨⟨⟨Z276,Z4015,Z276,Z276⟩,(R u95 Z1172 95),Z2060,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z517,Z4123,Z517,Z517⟩,(R u95 Z1373 95),(R u110 Z2311 110),Z3596⟩,⟨(R u110 Z701 110),(R u32 Z1617 32),Z2673,Z3816⟩,⟨Z961,Z1881,Z2912,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u110 (R u98 Z1942 98) 110),Z2977⟩,⟨⟨Z344,Z4042,Z344,Z344⟩,Z1242,Z2109,Z3385⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,Z1440,(R u63 Z2396 63),Z3680⟩,⟨Z778,Z1751,Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,Z1288,Z2185,Z3489⟩,⟨Z620,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3725⟩,⟨(R u112 Z821 112),Z1791,Z2778,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2043,Z3195⟩,⟨⟨(R u65 Z452 65),Z4109,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,Z2239,Z3560⟩,⟨Z653,(R u32 Z1516 32),(R Z2643 u119 119),Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R Z2880 u55 55),Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4020 u23 23),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1197 32),Z2070,Z3317⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,Z1394,(R u112 (R u110 Z2358 110) 112),Z3615⟩,⟨Z726,(R u32 (R Z1628 u31 31) 32),Z2681,Z3827⟩,⟨Z967,Z1892,(R (R Z2934 u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1032,Z1958,Z2991⟩,⟨⟨Z350,Z4047,Z350,Z350⟩,Z1254,(R u34 Z2119 34),Z3445⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,Z1447,(R u63 Z2402 63),Z3686⟩,⟨(R u32 Z783 32),Z1764,(R (R Z2750 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2014,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3496⟩,⟨Z625,(R u32 Z1501 32),Z2594,Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),Z2783,Z3898⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2047,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4113,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1363 u31 31) u59 59),Z2294,Z3578⟩,⟨Z664,(R Z1550 u96 96),Z2652,Z3794⟩,⟨Z925,Z1855,Z2897,Z3918⟩⟩,⟨⟨⟨Z307,(R Z4026 u23 23),Z307,Z307⟩,(R Z1205 u23 23),Z2083,Z3323⟩,⟨⟨Z530,Z4141,Z530,Z530⟩,(R u32 Z1401 32),(R u110 Z2363 110),Z3619⟩,⟨Z737,(R u32 Z1632 32),Z2692,Z3835⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),Z2947,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3963 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R Z1979 u55 55),Z2997⟩,⟨⟨Z378,Z4053,Z378,Z378⟩,Z1265,(R u34 Z2137 34),Z3458⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1464,Z2499,Z3703⟩,⟨(R u32 Z791 32),Z1777,Z2755,Z3877⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1088 18),Z2030,Z3112⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3505⟩,⟨Z631,Z1506,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4011,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1160 95),(R u112 Z2054 112),(R u63 Z3235 63)⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1368 95),(R (R Z2301 u46 46) u61 61),Z3591⟩,⟨Z668,(R u127 (R u95 Z1597 95) 127),Z2656,Z3801⟩,⟨(R Z940 u23 23),Z1872,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4031 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1224,Z2091,Z3328⟩,⟨⟨Z539,Z4149,Z539,Z539⟩,(R u32 Z1407 32),(R u112 (R u110 Z2368 110) 112),Z3635⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1669 1) 34),(R Z2699 u114 114),Z3841⟩,⟨Z995,(R u34 Z1906 34),(R Z2962 u123 123),(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u110 (R u98 Z1936 98) 110),Z2969⟩,⟨⟨Z336,Z4038,Z336,Z336⟩,Z1235,Z2102,Z3339⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,Z1429,(R u110 Z2375 110),Z3665⟩,⟨(R u95 Z758 95),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z1988,Z3007⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1280,Z2170,Z3465⟩,⟨(R Z616 u108 108),(R (R Z1473 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3721⟩,⟨Z814,Z1782,Z2767,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2040,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),Z2227,Z3546⟩,⟨Z638,(R u32 Z1513 32),Z2630,Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2871,Z3910⟩⟩,⟨⟨⟨Z287,Z4016,Z287,Z287⟩,(R Z1178 u119 119),Z2064,(R u63 Z3269 63)⟩,⟨⟨Z518,Z4125,Z518,Z518⟩,(R u95 Z1379 95),(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u110 Z713 110),(R u32 Z1618 32),Z2678,Z3817⟩,⟨Z962,Z1882,Z2920,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z2978⟩,⟨⟨Z345,Z4044,Z345,Z345⟩,Z1247,(R Z2112 u97 97),Z3392⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,(R Z1441 u96 96),(R u63 Z2398 63),Z3682⟩,⟨Z779,Z1752,Z2745,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,(R u18 Z1290 18),(R Z2191 u59 59),Z3491⟩,⟨Z621,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R Z824 u96 96),Z1792,Z2779,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2044,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1343,Z2243,Z3572⟩,⟨Z657,Z1525,(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u82 Z910 82),(R Z1850 u108 108),(R Z2881 u55 55),Z3915⟩⟩,⟨⟨⟨Z300,(R Z4022 u23 23),Z300,Z300⟩,(R u32 Z1199 32),Z2076,Z3318⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,(R u32 Z1395 32),(R u112 (R u110 Z2359 110) 112),Z3616⟩,⟨Z729,(R u32 (R Z1629 u31 31) 32),Z2682,Z3829⟩,⟨Z970,Z1893,(R (R Z2935 u59 59) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1043,Z1959,Z2992⟩,⟨⟨Z351,Z4048,Z351,Z351⟩,Z1256,(R u34 Z2125 34),Z3451⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,Z1452,(R u112 (R u110 Z2476 110) 112),Z3690⟩,⟨(R u32 Z785 32),Z1765,(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,(R u18 Z1082 18),Z2017,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4087,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1302 18),Z2211,Z3498⟩,⟨Z626,(R u32 Z1502 32),Z2597,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2787,Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,(R u112 Z2051 112),(R u110 Z3220 110)⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2297 u46 46) u61 61),Z3579⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),Z2653,Z3795⟩,⟨Z926,Z1866,Z2898,Z3919⟩⟩,⟨⟨⟨Z309,(R Z4028 u23 23),Z309,Z309⟩,Z1212,Z2086,Z3324⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,Z1403,(R u110 Z2364 110),Z3620⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1663 1) 34),Z2693,Z3837⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R Z1982 u55 55),Z2998⟩,⟨⟨Z384,Z4054,Z384,Z384⟩,Z1268,(R u110 (R u98 Z2148 98) 110),Z3460⟩,⟨Z608,(R Z1468 u31 31),Z2511,Z3706⟩,⟨(R u32 Z794 32),Z1778,Z2756,Z3879⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R Z2032 u48 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),(R (R Z2220 u108 108) u123 123),Z3510⟩,⟨Z632,Z1507,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R Z2802 u114 114),Z3904⟩⟩,⟨⟨⟨Z244,Z4012,Z244,Z244⟩,(R u95 Z1163 95),(R u112 Z2055 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1369,(R Z2302 u61 61),Z3593⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2664,Z3803⟩,⟨Z950,Z1874,(R (R Z2909 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨Z329,(R Z4032 u23 23),Z329,Z329⟩,(R Z1229 u96 96),Z2093,Z3331⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,(R u32 Z1412 32),(R u112 (R u110 Z2369 110) 112),Z3639⟩,⟨Z752,(R u34 Z1719 34),Z2700,Z3842⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2971⟩,⟨⟨Z341,Z4039,Z341,Z341⟩,Z1236,Z2103,Z3341⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,Z1430,(R u110 Z2380 110),Z3668⟩,⟨(R Z772 u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R (R Z2005 u111 111) u119 119),(R Z3012 u114 114)⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1282,Z2172,Z3467⟩,⟨Z618,(R u95 Z1474 95),(R (R Z2538 u97 97) u114 114),Z3722⟩,⟨(R u112 Z816 112),Z1789,Z2768,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2041,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),Z2231,Z3553⟩,⟨Z643,(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2872,Z3912⟩⟩,⟨⟨⟨Z288,(R Z4017 u23 23),Z288,Z288⟩,Z1182,Z2065,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,(R u95 Z1384 95),(R u112 (R u110 Z2356 110) 112),Z3613⟩,⟨Z724,(R u32 Z1623 32),Z2679,Z3823⟩,⟨Z964,Z1886,Z2922,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u110 (R u98 Z1948 98) 110),Z2989⟩,⟨⟨Z346,Z4045,Z346,Z346⟩,Z1248,(R Z2115 u97 97),Z3415⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R Z1443 u96 96),(R u63 Z2399 63),Z3683⟩,⟨(R u32 Z780 32),Z1754,(R (R Z2747 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R (R Z2010 u111 111) u119 119),Z3071⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u18 Z1293 18),(R Z2193 u59 59),Z3493⟩,⟨Z622,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2781,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u112 Z2045 112),(R Z3199 u61 61)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1344,(R Z2249 u48 48),Z3574⟩,⟨Z659,Z1535,(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1852,(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨Z302,(R Z4023 u23 23),Z302,Z302⟩,(R u32 Z1200 32),Z2077,Z3319⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R u32 Z1399 32),(R u110 Z2361 110),Z3617⟩,⟨Z731,(R u32 (R Z1630 u31 31) 32),Z2690,Z3830⟩,⟨(R u18 Z971 18),Z1894,(R (R Z2938 u59 59) u61 61),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1044 u23 23),Z1965,Z2994⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1259,(R u34 Z2131 34),Z3452⟩,⟨⟨Z568,Z4165,Z568,Z568⟩,Z1453,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3691⟩,⟨Z788,Z1768,(R (R Z2752 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z185,(R Z3981 u23 23),Z185,Z185⟩,(R u18 Z1083 18),Z2021,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3500⟩,⟨Z628,(R u32 Z1503 32),Z2598,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2788,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1157 95),(R u112 Z2052 112),(R u110 Z3223 110)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3582⟩,⟨Z666,(R u127 (R u95 Z1594 95) 127),Z2654,Z3799⟩,⟨Z937,Z1867,Z2904,Z3920⟩⟩,⟨⟨⟨Z315,(R Z4029 u23 23),Z315,Z315⟩,Z1215,Z2088,Z3325⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1404,(R u110 Z2365 110),Z3632⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1666 1) 34),(R Z2696 u114 114),Z3839⟩,⟨(R u18 Z983 18),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R Z1983 u55 55),Z3001⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,Z1271,(R u98 Z2151 98),Z3462⟩,⟨(R Z613 u108 108),(R (R Z1469 u31 31) u61 61),Z2512,Z3716⟩,⟨(R u112 Z807 112),Z1779,Z2757,Z3880⟩⟩,⟨⟨⟨Z194,Z3985,Z194,Z194⟩,(R u18 Z1094 18),(R Z2033 u48 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨Z633,Z1509,(R (R Z2620 u55 55) u59 59),Z3769⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4013,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u95 Z1166 95),Z2056,(R u63 Z3265 63)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,Z1370,(R u110 Z2307 110),Z3594⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1599 95) 127),Z2665,Z3806⟩,⟨Z952,Z1877,(R (R Z2910 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨Z330,(R Z4033 u23 23),Z330,Z330⟩,(R Z1230 u96 96),Z2094,Z3333⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R u32 Z1413 32),(R u112 (R u110 Z2370 110) 112),Z3641⟩,⟨(R u95 Z753 95),(R u34 (R Z1729 u2 2) 34),Z2710,Z3847⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z2965,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
