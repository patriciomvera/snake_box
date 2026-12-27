import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 548871) (lf 132503030849681) (lf 68725718605853) (lf 3514795)) (node (lf 3422773267) (lf 811075) (lf 1630362445917470794) (lf 827416)) (node (lf 8043618172539877081226) (lf 5436448781) (lf 134706483716307) (lf 16241279011)) (node (lf 1876141) (lf 120410953375891) (lf 3522841) (lf 16912449603))) (node (node (lf 13355786375) (lf 1368215) (lf 123709890928797) (lf 3482023)) (node (lf 14228299922) (lf 47834058006599) (lf 68726792478797) (lf 119857237147676)) (node (lf 88521357615255) (lf 131405666967755) (lf 942183) (lf 131953073193006)) (node (lf 102815948431499) (lf 16443416787) (lf 3359023) (lf 14362132566))) (node (node (lf 909820593553113227) (lf 1126003273486450842) (lf 1585320401054597152) (lf 3383707)) (node (lf 17044376608787) (lf 15638012103) (lf 8855504637150434525356) (lf 117658348077086)) (node (lf 18143888220177) (lf 62128917192721) (lf 9298289549712696230074) (lf 138550948364346)) (node (lf 11611234445) (lf 53332287348809) (lf 3506497) (lf 128657893703776))) (node (node (lf 5301854215) (lf 139100906021037) (lf 1908965) (lf 128652524994576)) (node (lf 120407060603027) (lf 113813212455051) (lf 132507057856721) (lf 1335363)) (node (lf 123156108132496) (lf 132506252353681) (lf 1139544861982818492) (lf 14362001475)) (node (lf 130853696299178) (lf 138003542139083) (lf 3293523) (lf 16912449638)))) (node (node (node (lf 1335431) (lf 63225878437907) (lf 68725718556701) (lf 3211625)) (node (lf 10403094675) (lf 1859779) (lf 131407546245347) (lf 16107044888)) (node (lf 85837127663781805736280076) (lf 15906480331) (lf 1126034063570518194) (lf 102266258800686)) (node (lf 56628003266567) (lf 8043744303020015894674) (lf 3359007) (lf 123159127523406))) (node (node (lf 9664798854) (lf 33539064422427) (lf 139103053717661) (lf 3342709)) (node (lf 47830836387863) (lf 113812943986823) (lf 110016824881924623227781164) (lf 128653330300956)) (node (lf 10671571094) (lf 130855844045002) (lf 2007273) (lf 12482797626)) (node (lf 129205167055019) (lf 1761367) (lf 3162419) (lf 138552827412566))) (node (node (lf 112709673787531) (lf 35738222026805) (lf 123709823778976) (lf 10939924496)) (node (lf 50029725442067) (lf 15638012041) (lf 16175194319) (lf 15369224222)) (node (lf 53328528777233) (lf 123709085573321) (lf 1711436585662906428) (lf 14362001472)) (node (lf 15906250925) (lf 12691760790363645214744) (lf 3195205) (lf 835685))) (node (node (lf 3288604689) (lf 138551150198956) (lf 7047274567) (lf 10469212184)) (node (lf 102815008776339) (lf 129207314800843) (lf 1085498367919587504) (lf 14362001443)) (node (lf 417827) (lf 8855446076609772716176) (lf 3187075) (lf 15033172035)) (node (lf 35737416622121) (lf 138003407790235) (lf 3211609) (lf 133057014022256)))) (node (node (node (lf 1597579) (lf 16308920467) (lf 139103322218715) (lf 3457387)) (node (lf 14161207443) (lf 1679561) (lf 9224444023324234498218) (lf 10940022812)) (node (lf 121508719730843) (lf 15906611405) (lf 2007157) (lf 113261375242286)) (node (lf 7046766631) (lf 5973385299) (lf 3490079) (lf 128656685744206))) (node (node (lf 221195) (lf 1414162721943142426) (lf 9298167940976811344028) (lf 3187075)) (node (lf 14429642899) (lf 963880284776317062) (lf 139104127639757) (lf 10603487262)) (node (lf 35736342749213) (lf 53331750412365) (lf 16980599003) (lf 119859250413626)) (node (lf 8633859947400709554314) (lf 5839151127) (lf 3391803) (lf 14630568026))) (node (node (lf 112711552966797) (lf 68723570860085) (lf 106994141352965631956762658) (lf 9664225296)) (node (lf 32437673615371) (lf 58829979623499) (lf 16040714415) (lf 133051511095326)) (node (lf 53330676293657) (lf 123709085573265) (lf 139105067180253) (lf 1876032)) (node (lf 8707709976289488486540) (lf 1558296054712647754) (lf 3162439) (lf 16108003440))) (node (node (lf 936845489248239752) (lf 175926223011872) (lf 1908841) (lf 12482723864)) (node (lf 120409073901723) (lf 8043708269824413548682) (lf 1990771) (lf 15033172003)) (node (lf 1466531) (lf 63228026183699) (lf 3350935) (lf 835651)) (node (lf 62125695688721) (lf 1126020867820175514) (lf 3490139) (lf 62125695688721)))) (node (node (node (lf 1105927) (lf 7852171315) (lf 139103053766861) (lf 3309933)) (node (lf 7748434236364146507923) (lf 1876173) (lf 9224444022773874507946) (lf 10469531676)) (node (lf 8117414157133615890572) (lf 1695823) (lf 16443662549) (lf 11677769774)) (node (lf 90068884532266470469812234) (lf 7852499029) (lf 3326245) (lf 119861129461846))) (node (node (lf 13624254603) (lf 138001260109979) (lf 1843297) (lf 3416479)) (node (lf 14429642887) (lf 5973352521) (lf 139104396091565) (lf 10603724830)) (node (lf 53328528793625) (lf 62127843434513) (lf 16846315707) (lf 12483084346)) (node (lf 7315234859) (lf 14430126230) (lf 3375425) (lf 138553095848026))) (node (node (lf 5301985297) (lf 68723839311925) (lf 860261) (lf 119856431841296)) (node (lf 87421711769739) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 12482723875)) (node (lf 123705863954577) (lf 132505178579089) (lf 1139548161054703836) (lf 16241279040)) (node (lf 131403519221927) (lf 1558295504352788506) (lf 3457359) (lf 16913309820))) (node (node (lf 1812111379) (lf 1597507) (lf 16175145161) (lf 13825064984)) (node (lf 8043492070650799079562) (lf 1679437) (lf 7718330451) (lf 835619)) (node (lf 434217) (lf 118211795902611) (lf 3383707) (lf 16107044931)) (node (lf 62126769446953) (lf 53332555817037) (lf 3375457) (lf 62126769446953))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 68725987057749) (lf 3539297)) (node (lf 5570256915) (lf 1630403) (lf 1630362445917470762) (lf 1875992)) (node (lf 1286173) (lf 7315628109) (lf 134706483585203) (lf 16241680498)) (node (lf 15302230178) (lf 133605092909203) (lf 3391773) (lf 16913031292))) (node (node (lf 11208417415) (lf 12013854871) (lf 139103322218701) (lf 3506545)) (node (lf 1237015) (lf 47834057990151) (lf 68727060930637) (lf 123155772080156)) (node (lf 87971601793174) (lf 131405532717255) (lf 942167) (lf 133052584837166)) (node (lf 129205167038635) (lf 14295916693) (lf 3408175) (lf 128657222615126))) (node (node (lf 9887797121270329483274) (lf 1126003273486385306) (lf 123709890896033) (lf 9663873040)) (node (lf 17044376608779) (lf 13490512009) (lf 9298226494919463764140) (lf 119857371365406)) (node (lf 35736342732825) (lf 123709085573325) (lf 2072701) (lf 548928)) (node (lf 15906218155) (lf 53332287348761) (lf 3522881) (lf 131956428636256))) (node (node (lf 5301985311) (lf 139100906021021) (lf 1941733) (lf 131951059927056)) (node (lf 102814874558603) (lf 129207314784459) (lf 132507057856689) (lf 1597603)) (node (lf 123156108116112) (lf 8855446076609906966728) (lf 2056431) (lf 14362894422)) (node (lf 130853696299174) (lf 121510733373595) (lf 3342675) (lf 131957099724906)))) (node (node (node (lf 1597575) (lf 11289920812058490978322) (lf 105180088500219139439820828) (lf 3342697)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 131407411962059) (lf 16241279000)) (node (lf 85837127663781805736230924) (lf 14832771277) (lf 1126034063570387122) (lf 11677466670)) (node (lf 10847144904496058220550) (lf 8929188018558074372242) (lf 3408159) (lf 13825253454))) (node (node (lf 13422895238) (lf 1414163272303001642) (lf 139103053652125) (lf 3252619)) (node (lf 47830836371475) (lf 118210990497927) (lf 139104396091627) (lf 131951865233436)) (node (lf 1318945) (lf 130855844044998) (lf 1999080) (lf 13087752250)) (node (lf 129204361715851) (lf 5973401683) (lf 3309875) (lf 123159932829786))) (node (node (lf 95118293049483) (lf 35738222026797) (lf 15101198496) (lf 95667175669776)) (node (lf 50031738724379) (lf 1044949476249747592) (lf 16175194287) (lf 10604036126)) (node (lf 53330676293661) (lf 132505178595529) (lf 1711436585126035516) (lf 14630469696)) (node (lf 12684992653) (lf 1794139) (lf 3227973) (lf 1876070))) (node (node (lf 114910844690577) (lf 138551150084252) (lf 7047274535) (lf 10603446296)) (node (lf 120407194820755) (lf 120410416439435) (lf 1085498367919390896) (lf 14362632278)) (node (lf 811043) (lf 1728595) (lf 3227907) (lf 15033983072)) (node (lf 62125695688745) (lf 1126020867820241098) (lf 3359067) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 133603213598867) (lf 123709890977949) (lf 3506539)) (node (lf 12013756563) (lf 1745097) (lf 8781713157805590528170) (lf 95667980976156)) (node (lf 121508719763613) (lf 14832738445) (lf 68727329415221) (lf 117659421818926)) (node (lf 7046832169) (lf 7852433491) (lf 3522847) (lf 131955220676686))) (node (node (lf 352267) (lf 103916399648923) (lf 9298167940976811278492) (lf 3219847)) (node (lf 10671546503) (lf 963883583311200390) (lf 139104127639725) (lf 10940039198)) (node (lf 53328528793629) (lf 53331750412361) (lf 16980598971) (lf 123157785346106)) (node (lf 8633913990596238000266) (lf 12617969311018801217558) (lf 3506491) (lf 128657491050586))) (node (node (lf 918820095555379338) (lf 68723570860077) (lf 1053967672365564066) (lf 13087408144)) (node (lf 50029859659787) (lf 58829979639883) (lf 1080995317913600174) (lf 138549069316126)) (node (lf 53330676293649) (lf 132505178595473) (lf 139104664527069) (lf 835648)) (node (lf 1433647) (lf 1558296054712647706) (lf 3162443) (lf 16241279077))) (node (node (lf 936845490254913676) (lf 1441187618913386528) (lf 62129454243913) (lf 524312)) (node (lf 120409073868947) (lf 8634004080183119200394) (lf 7852679251) (lf 15033720928)) (node (lf 1859747) (lf 102158438002440724053245970) (lf 3482023) (lf 1597542)) (node (lf 35737416605713) (lf 1126020317460381850) (lf 3539291) (lf 35737416605713)))) (node (node (node (lf 188423) (lf 7852236853) (lf 121510733389981) (lf 3375473)) (node (lf 15944596496403) (lf 1876181) (lf 1941613) (lf 13087506460)) (node (lf 1302559) (lf 5436465227) (lf 139104664576213) (lf 15369355310)) (node (lf 102816082665643) (lf 6241820693) (lf 3162407) (lf 123159664394326))) (node (node (lf 11476885643) (lf 138001260044443) (lf 1585320401323098192) (lf 3473789)) (node (lf 963857191810515078) (lf 7047094345) (lf 132507057627309) (lf 10603749406)) (node (lf 35736342749201) (lf 62128917192781) (lf 16846250203) (lf 128655343566906)) (node (lf 4094042157) (lf 14430027926) (lf 3408193) (lf 15033213024))) (node (node (lf 3154370571) (lf 68723839311917) (lf 893029) (lf 123154966773776)) (node (lf 102815008792731) (lf 99740291233316286277107722) (lf 1657386792527724592) (lf 12483584058)) (node (lf 123705863938193) (lf 132506252353737) (lf 1139548161054703804) (lf 16912449600)) (node (lf 131403384971431) (lf 121510733439179) (lf 3490127) (lf 15704342630))) (node (node (lf 3422724115) (lf 581699) (lf 131957033566408) (lf 14362001432)) (node (lf 8043618172539944263826) (lf 7315497035) (lf 7718199347) (lf 1335398)) (node (lf 434221) (lf 133605361361107) (lf 3326221) (lf 16107724912)) (node (lf 62126769446929) (lf 68725987057755) (lf 3408225) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 131953275011216) (lf 68725987057741) (lf 3309923)) (node (lf 5570453523) (lf 1663171) (lf 1630362445917274154) (lf 835608)) (node (lf 51131384569877) (lf 14027432139) (lf 138005018468531) (lf 16912449571)) (node (lf 1368103) (lf 133605361344659) (lf 3490077) (lf 117661569302606))) (node (node (lf 13355901063) (lf 11946737814) (lf 123709890863261) (lf 3539313)) (node (lf 17044108140563) (lf 98531217821732469624815622) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 10738720922) (lf 1071971074416656582) (lf 843863) (lf 138550143057966)) (node (lf 129204227498123) (lf 16443482325) (lf 3506479) (lf 131955757547606))) (node (node (lf 86321394720907) (lf 1126002723126591642) (lf 15101296848) (lf 85771570872336)) (node (lf 32437673631771) (lf 15638077641) (lf 9298240007367613317292) (lf 123155906297886)) (node (lf 53328528777241) (lf 132505178595533) (lf 1711436585663037532) (lf 1597504)) (node (lf 12685025453) (lf 53332287332377) (lf 3547567) (lf 133055940280416))) (node (node (lf 1187857) (lf 139100905906333) (lf 2007269) (lf 133050571571216)) (node (lf 120407060603019) (lf 120410282221707) (lf 132506789224625) (lf 13825064995)) (node (lf 319523) (lf 8265082710607389065360) (lf 2048238) (lf 14630469699)) (node (lf 130853629149350) (lf 138003407855819) (lf 3359063) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 12550824083) (lf 123709890978005) (lf 3359083)) (node (lf 10403111059) (lf 1646787) (lf 131407411962027) (lf 16912449560)) (node (lf 103914654638235) (lf 15906513101) (lf 1099011914909499570) (lf 11677491246)) (node (lf 11745419399) (lf 8929206032956583854226) (lf 3440927) (lf 15369617486))) (node (node (lf 1138699) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3342711)) (node (lf 10671546515) (lf 118211393151111) (lf 132507057873101) (lf 133051376877596)) (node (lf 18144022470681) (lf 130855776895174) (lf 16980599027) (lf 113262180548666)) (node (lf 129205167022219) (lf 5973401671) (lf 3326259) (lf 14630559834))) (node (node (lf 112710479093899) (lf 35738222026781) (lf 1859683) (lf 102264245534736)) (node (lf 32437673615379) (lf 1663051) (lf 16040943823) (lf 128653464518686)) (node (lf 35736342700049) (lf 114912858284177) (lf 139105067245789) (lf 15033172032)) (node (lf 15906349229) (lf 51133398212635) (lf 3293509) (lf 15705350250))) (node (node (lf 792721505079361672) (lf 35738221944865) (lf 6913024071) (lf 1335320)) (node (lf 102815008776331) (lf 129206509461643) (lf 1085498367650955440) (lf 14630469667)) (node (lf 1368227) (lf 63228026200147) (lf 3293443) (lf 1597541)) (node (lf 35737416622097) (lf 990912328639266970) (lf 3391835) (lf 138554706460786)))) (node (node (node (lf 1597587) (lf 1089973376418857106) (lf 139103053766869) (lf 3539307)) (node (lf 14161240211) (lf 1876169) (lf 9224444023324234301610) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 13724904574675183108148) (lf 119858445107246)) (node (lf 1400875) (lf 5704933397) (lf 3178789) (lf 133054732320846))) (node (node (lf 614411) (lf 103916399583387) (lf 9298154428528259072156) (lf 3375485)) (node (lf 118208171532423) (lf 1646665) (lf 130307900154029) (lf 95668115193886)) (node (lf 18144022437905) (lf 62128917192783) (lf 16846315755) (lf 12483076154)) (node (lf 1417261) (lf 118211661586583) (lf 3522875) (lf 131956025983066))) (node (node (lf 3154370577) (lf 68723570860061) (lf 1089996469384528034) (lf 113259361976336)) (node (lf 50031738740763) (lf 50033081278475) (lf 1974385) (lf 11677319203)) (node (lf 88521357631633) (lf 132506252353741) (lf 139104664527037) (lf 15704342592)) (node (lf 3288719403) (lf 1558296054712582170) (lf 3359055) (lf 16242221170))) (node (node (lf 936845490254913672) (lf 175926222913568) (lf 62129454243881) (lf 548888)) (node (lf 120409073868939) (lf 8634058123378647646346) (lf 7852679219) (lf 1335397)) (node (lf 368675) (lf 120410953392339) (lf 3514795) (lf 15704342595)) (node (lf 62126769446957) (lf 1810525) (lf 3244381) (lf 62126769446957)))) (node (node (node (lf 319495) (lf 1466535) (lf 139103053766813) (lf 3408241)) (node (lf 29138736029715) (lf 1026937276964864194) (lf 68727060930667) (lf 113260167282716)) (node (lf 2080595991) (lf 1504246261309063238) (lf 16980549845) (lf 11677777966)) (node (lf 96218878664843) (lf 7852433429) (lf 3309863) (lf 14362124374))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 1585320401323098144) (lf 3506557)) (node (lf 10330573015638421454868) (lf 7047159881) (lf 139104127393965) (lf 13087522846)) (node (lf 53328528793617) (lf 62128917192777) (lf 16846250171) (lf 131953878499386)) (node (lf 11879686315) (lf 118211594469526) (lf 3440961) (lf 15369764960))) (node (node (lf 5301854219) (lf 68723839311901) (lf 958565) (lf 15369109520)) (node (lf 120407194837147) (lf 120410416455883) (lf 1657386792259289136) (lf 524323)) (node (lf 88521290514576) (lf 123709085524113) (lf 1139548161054572732) (lf 13825065027)) (node (lf 96768768688294) (lf 138003542139091) (lf 3539279) (lf 16107044966))) (node (node (lf 3422740499) (lf 614467) (lf 1925227) (lf 14630469656)) (node (lf 8043618172539944263818) (lf 6241787981) (lf 138005152948451) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 3424531) (lf 16241279043)) (node (lf 97318524526737) (lf 53332555816989) (lf 3473761) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 68725987057693) (lf 3178857)) (node (lf 82814444134824463330082835) (lf 1728707) (lf 1630361895557480490) (lf 15704342552)) (node (lf 85837127663781805736280084) (lf 14832738507) (lf 1126034063570518226) (lf 16912769148)) (node (lf 56628003282983) (lf 8929206034056162730178) (lf 3522845) (lf 119860592590926))) (node (node (lf 13356032135) (lf 1531963) (lf 139103322218653) (lf 3309941)) (node (lf 17044108140551) (lf 118211393167559) (lf 110016824868412175078228012) (lf 10469818396)) (node (lf 10738720918) (lf 114363102478534) (lf 205616325640278) (lf 12482773050)) (node (lf 102816082649227) (lf 16443416725) (lf 3522863) (lf 133055269191766))) (node (node (lf 95117487743115) (lf 1548349) (lf 15101296800) (lf 86871082516496)) (node (lf 50029859676187) (lf 14027399305) (lf 16175194347) (lf 10604027934)) (node (lf 35736342732817) (lf 114912858316945) (lf 1711436585663037500) (lf 13825065024)) (node (lf 11879686285) (lf 53332287234073) (lf 3178821) (lf 138553498501216))) (node (node (lf 5435957261) (lf 103916332482716) (lf 7047274595) (lf 138548129792016)) (node (lf 120409073885339) (lf 129206375243915) (lf 1085498367919587536) (lf 13825761358)) (node (lf 352291) (lf 8855378520966094717072) (lf 3162371) (lf 14631329882)) (node (lf 1450033) (lf 120410684874907) (lf 3539287) (lf 138554169589866)))) (node (node (node (lf 1335435) (lf 16308986035) (lf 123709890977997) (lf 3391851)) (node (lf 12013723795) (lf 1745091) (lf 9224444023324234498250) (lf 86871887822876)) (node (lf 121506840682651) (lf 14027432077) (lf 1126033512673722546) (lf 13087653934)) (node (lf 95668720124038) (lf 8929206034056095482002) (lf 3473695) (lf 13825261646))) (node (node (lf 106507) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3449251)) (node (lf 118208171532435) (lf 927851487757353094) (lf 132507057873069) (lf 138548935098396)) (node (lf 18144022470673) (lf 1712209) (lf 16980599019) (lf 117660227125306)) (node (lf 6862972516324592599178) (lf 5973401623) (lf 3359035) (lf 15369715802))) (node (node (lf 112711552868493) (lf 68723839311931) (lf 63229100089443) (lf 9664200720)) (node (lf 50029859659795) (lf 50033081294923) (lf 16040943791) (lf 131951999451166)) (node (lf 53328528744465) (lf 132506252353743) (lf 139105067245757) (lf 827456)) (node (lf 15906218125) (lf 50033349713947) (lf 3342661) (lf 16107044965))) (node (node (lf 936836693155217544) (lf 175926223011888) (lf 6913024039) (lf 11677319192)) (node (lf 120407194820747) (lf 129207314768011) (lf 1085497268139327664) (lf 14631067738)) (node (lf 1400995) (lf 50033483997203) (lf 3326211) (lf 1876163)) (node (lf 62126769446959) (lf 1126020867820241050) (lf 3473755) (lf 62126769446959)))) (node (node (node (lf 873787397950750854) (lf 3557187605) (lf 121510733455517) (lf 3244397)) (node (lf 14161436819) (lf 1745101) (lf 9224435015574619766954) (lf 10469507100)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 16980549875) (lf 123156980039726)) (node (lf 58827831894059) (lf 7852466261) (lf 3309861) (lf 138552290541646))) (node (node (lf 10403029131) (lf 102816351084699) (lf 9298167940976408625308) (lf 3391869)) (node (lf 14429708439) (lf 7047028807) (lf 139104396091597) (lf 102265185058846)) (node (lf 35736342749209) (lf 53331750412305) (lf 16846315739) (lf 15369453626)) (node (lf 3288703019) (lf 14430126278) (lf 3350935) (lf 133055537627226))) (node (node (lf 5301854225) (lf 35738221977629) (lf 827491) (lf 117657408552976)) (node (lf 87421711769747) (lf 99739700883462732043010058) (lf 1657386792527921232) (lf 11678277678)) (node (lf 123705863954589) (lf 123709085556881) (lf 139104664395965) (lf 16107044928)) (node (lf 1360113478899417126) (lf 12765561280206010400794) (lf 3408207) (lf 16912449637))) (node (node (lf 1543675923) (lf 1441187618913386528) (lf 13282128667113555558440) (lf 1597464)) (node (lf 6862900449933387776138) (lf 8634058124478159274122) (lf 64329148424243) (lf 1876131)) (node (lf 368681) (lf 133605092925651) (lf 3547567) (lf 15705071722)) (node (lf 35737416572945) (lf 53332555817045) (lf 3318163) (lf 35737416572945)))) (node (node (node (lf 11208302727) (lf 1466519) (lf 139103322218709) (lf 3457393)) (node (lf 29139004497941) (lf 1630279) (lf 62129722712141) (lf 117658213859356)) (node (lf 1288047087694594070) (lf 114912858300615) (lf 1135041812513980628) (lf 128654538260526)) (node (lf 129204361732267) (lf 14832804051) (lf 3244331) (lf 15369683030))) (node (node (lf 13624500363) (lf 1126003273486450858) (lf 1585320401323032608) (lf 3539325)) (node (lf 1269787) (lf 14027399367) (lf 9298240007368016167116) (lf 113260301500446)) (node (lf 53330676293663) (lf 62127843385361) (lf 16846119099) (lf 133053390143546)) (node (lf 12684992683) (lf 53332287348821) (lf 3473729) (lf 15033221216))) (node (node (lf 3154370567) (lf 103916399599773) (lf 1876195) (lf 9664512016)) (node (lf 102814874558611) (lf 129206509478091) (lf 132507192074449) (lf 1335360)) (node (lf 123156108132508) (lf 132505178546321) (lf 1139548160517701820) (lf 13826023502)) (node (lf 1071953480082866342) (lf 121510733439131) (lf 3162451) (lf 16241279078))) (node (node (lf 5570224147) (lf 680003) (lf 59930564976683) (lf 15033171992)) (node (lf 8043618171440365453450) (lf 7315529805) (lf 138005152948435) (lf 16107462768)) (node (lf 1417379) (lf 133605361377491) (lf 3424537) (lf 16241942642)) (node (lf 132503030849709) (lf 68725718605909) (lf 3490145) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2a3f7c37f076d 0x193a3f8c1f103f6 0x1fc63f8864b03de 0xca23f9c3350639) (w 0x197a3fac32d057e 0x19042c447f780aa 0x16e23fdc5b90ff3 0x35408f47fd8c82)) (q (w 0x20061a383288fff 0x17022e1c5770b85 0x200e2c882750aea 0x1682402c0d50e65) (w 0x35439c48078c82 0x1fe42fc48098f62 0x16be32085ae9017 0x203636783410c8d))) (q (q (w 0x16823fbc7f70d95 0xba41f545a18ffa 0x2046156832c901f 0xa72409c6410c35) (w 0xa7240ac347069a 0x15dc2c9481785c2 0x172c31586168b27 0x792253c28b094e)) (q (w 0x7bc13a48198352 0x1ed41fe86aa9037 0x49c0468124903b 0x4fc09d865a903f) (w 0x5c410980169043 0x208e0ac81268427 0x16542d4c6310b51 0x4a2412c17d0416)))) (q (q (q (w 0x93c1374827816e 0x20ae00f802a9053 0x63a416c2bf0775 0xd1414e482f804e) (w 0x782418c2bf055e 0x20d60cf883383fe 0x20de0df81c30ab5 0x8ac41cc5af0b71)) (q (w 0x12ac273483b84e2 0x17d431585ca907b 0x142a205c40b0516 0x98c39345f58a2e) (w 0x18e42fd483f8eb6 0xd3c22548418c6e 0x1d8c37580169087 0x211e2bc8634908b))) (q (q (w 0x1704424c6010bfd 0x9cc426c43f1097 0x176631085d8909f 0x176a428c35b0895) (w 0x202c21f45db8c02 0x18dc31c85ba90a7 0x384072801690ab 0x216632085ea90af)) (q (w 0x15d42d9485b8bf2 0x16c631c85b090bb 0x21742f8485f8b16 0x1d9c377801690bb) (w 0x218642c86348ddf 0x218e3838783002d 0x1b7e3a286df002d 0x1bce379876b002d))))) (q (q (q (q (w 0x1b6e39586db002d 0x219620783490539 0x219e211841f0539 0x14c420c82dd07e1) (w 0x21ae425827290d3 0x3ee07e800d01f5 0x3f63a384d10e15 0x1d1c436c3430539)) (q (w 0x5407b486f8ea2 0x1bdc00b48718022 0xa1c1f546f7853a 0x81c1164873850a) (w 0x118c232855890eb 0x179632085e490ef 0x169a2c4c8130b11 0x6740f045a78aee))) (q (q (w 0x106620c829c90f3 0x18da43dc5e50bf1 0x15d42c8487d8c72 0x1e7c37581828aeb) (w 0x1bae2e3828a8b23 0x21fe23184650ab5 0x1c1e3ec87070305 0x15c60be85710b31)) (q (w 0x14222ccc5330ac9 0x3c4094488188ca 0x22161c083b89107 0x221e0b681710449) (w 0xef2444c0ed0251 0x1252445c283050e 0x1592446c53d0352 0x2dc093488f89a2)))) (q (q (q (w 0x224e28b85089123 0x1592423c8470ba9 0x19042ea48958a62 0x17b244bc5f90bab) (w 0xa9c19548998c72 0x227628b852a9137 0x10244fc2830561 0x3ee183840f01f6)) (q (w 0xcaa450c2eb07d5 0x1aba158c4d10562 0x1a9a451c24f049a 0x1cfa452c739049a) (w 0x1c92453c6ad049a 0x5a454c69304ba 0x5a455c6d70e1e 0x5a443c88b110e))) (q (q (w 0x141a373c75f0dce 0x782456c45f08ca 0x99408b48af834e 0xde41dc48b18856) (w 0x22d60b6818e9167 0x22de29285210f4d 0x1ce436580c50d4d 0x22ee2b9861e9173)) (q (w 0x1a8c3e384010f55 0x6fc0e68494917b 0x118c18684c4917f 0xa4c14b83689183) (w 0x1906320860c9187 0x231612a8197045d 0x1832463c1ed04e9 0x183624184d91026)))))) (q (q (q (q (q (w 0x9c2409c2ad0655 0x2bc00b48c990aa 0x118c26148cb816a 0x233e0cd81e0919b) (w 0x234613888390459 0x1654469c6310acd 0xa46ac17d0006 0x227a2b3c5690ace)) (q (w 0x21f430e4569857e 0x2366012832a91af 0x15a619685690651 0x6ca46dc83904e5) (w 0xe7c21b48dd837a 0x20e641c822e91bf 0x16d2470c34b0539 0x126c2a545778aee))) (q (q (w 0x5cc22f84548b6b 0x238e2d7863488ab 0xf424c48e5845a 0x15cc2df48e78076) (w 0x23a60d481e08ae7 0x10622b9c5730c3d 0x187e1f58419882a 0x1b14475c0550cb5)) (q (w 0x23be310861091db 0x23c60df81c503c1 0x183a479c1970909 0xd2c195460f8c72) (w 0xa1414383f291eb 0x171c31885de91ef 0x174e31885d28bbf 0xb5e14582d70b8e)))) (q (q (q (w 0x1112432c40d10c9 0x7b433148f9869e 0x74c0f788fb8e42 0x23ee3f888fa91fb) (w 0x14aa47fc49d0a95 0xa9c1dd490188e2 0x111418f83ba9207 0x240c1dc829d073e)) (q (w 0x14dc1bf83f2920b 0x242624e84da920f 0x1d1c3a2834910dd 0x242e153829c90df) (w 0x1112486c40f0539 0x95434b490f881a 0x8c01383bc9223 0x245626883289227))) (q (q (w 0x78248bc2a70649 0x3ac09449198076 0x247602c87469237 0x159248fc4d103c9) (w 0xab41de49218992 0x248e0cb8726877b 0x14aa492c39f0539 0x103448649278a3e)) (q (w 0xedc1ed8326921b 0x24a601e832887b7 0x24ae23885110a55 0x21b2496c47b0a55) (w 0x1344196486d8692 0x24c645a8224925f 0x19b633b866d002d 0x15e62bc86350a95))))) (q (q (q (q (w 0xa2c00188d30b8d 0x234e26784528b8f 0x249a499c35b0539 0x49249ac52b08ca) (w 0x83c112493781de 0x112c18584469273 0x24f610782449277 0x32c34f493f8ac6)) (q (w 0x56409249418f32 0x114e22f84529287 0x10ca435c86b0879 0x1102218c431052e) (w 0x180431144338682 0x251e1bf83b8928b 0x15724a4c3a50a0d 0xc4c038494b8822))) (q (q (w 0x2e400b494d8616 0xc1c1f7494f8162 0x2a408f495187e6 0x14e4107850e92a7) (w 0x255e31c858a92ab 0xb3e16782d50b8d 0x254c16ac85f045d 0x7342ac4959818a)) (q (w 0xfac01e82f292b7 0x974138495d87de 0x111c0ad836692bf 0x258614b8293088a) (w 0x902261c3110985 0x15e42f5496381e2 0x1274240457987a2 0x84161802a92cb)))) (q (q (q (w 0x17b64ab85ec8043 0x255e06a83d50ffe 0xf52499c3551265 0x130a4b3c2d3018e) (w 0x130e27684e70392 0xf4430886210bdd 0x47a308c2d3090e 0x14e42b24621818a)) (q (w 0x190c097866892d3 0x25ae2968558825f 0xca24b6c3fb07a9 0x216c21e496f859a) (w 0x12c4247497187a6 0x25142ff497385be 0x251610785088bff 0x25d6239833d09ad))) (q (q (w 0x25de0aa80dd0249 0x60a4bcc0570c95 0x12be28c892d095e 0x1a4a4bdc33509ad) (w 0x4e40a286b501b2 0x14d40d6893c92fb 0x25fe2928712927b 0x12ba4c0c1390cdd)) (q (w 0xa2a257c71b0dae 0x14d42b245cf8b9e 0x15924c2c4cd1307 0x21542a54987899a) (w 0x93c0a882711313 0x2636197843e9317 0x14aa4c7c34f0651 0x12242b2499189c2))))))) (q (q (q (q (q (q (w 0x264e197831c8913 0x265632580570d69 0x95411688e30a95 0x24c00b80f50e12) (w 0x215c34980bf040e 0x47a42bc6d70e1e 0x170c4af480b9016 0x4924ccc603132f)) (q (w 0x1a4a4cdc6b50256 0x941dc499d84aa 0x149438e499f876e 0x95411649a18e26) (w 0x269611f87089347 0xeda4d3c24704aa 0x192a4d4c99f055e 0x1a409581e700e6))) (q (q (w 0x1c4419a843f09b6 0x17ec30e8565099a 0x14442a286370c72 0x122439285350a0e) (w 0xc54186849b0a6a 0x1c941fd84ad0e42 0x1c3c257829d0962 0xcd426d40698e36)) (q (w 0x1a42228716862b 0x1c3c14e8311061a 0x1c52034c4af0e36 0xc2429a806907d6) (w 0x1c3c257829d0622 0x140c49640698e36 0x1c6c36b81828913 0x12c642d843e895f)))) (q (q (q (w 0x18de06a813f07a6 0x2696123824f1349 0x24b225ac4b5095d 0x1c6c25a829d0742) (w 0x1c22034c0690e1e 0x131c2b244b58486 0x1a629a80691357 0x11124d6c37f12fd)) (q (w 0x25fa4d7c311061a 0x19ba4d8c29d06ee 0xf0c33749b382a2 0x172e2e5828a936b) (w 0x25ba4dbc2ed0651 0x13344d449b9865e 0x26ee29a85650e1e 0x10fa4dec51712d5))) (q (q (w 0x260435a49bf8bf2 0x232e38786d71196 0xca24c0c95f0e15 0x2706266886d05be) (w 0xa724e1c0d50461 0x22a438549c19382 0x271e2228425138b 0xc2c22381571389)) (q (w 0x26ec4bf49c5938e 0x55c4ca49bb8e3a 0x272606a83d4938f 0x260a2e6c5cd0515) (w 0x177c14549cb898e 0x17c630085f08bbf 0x17aa4e6c0f507e5 0x1ff613885eb8ffa))))) (q (q (q (q (w 0x4a24ccc9990879 0x107c4b549cf817e 0x8aa4e9c51b13a3 0x219c4b549d5840e) (w 0x275e471854892d7 0x26ec38d85011259 0x63c11249d9898e 0x276e1828444831f)) (q (w 0x14d424b89dd860e 0xddc14e89d900d2 0x1c6c38789bb1342 0x122638d848880d3) (w 0xeec1128027031d 0x253c0d28182831f 0x1c3c38d86d7031e 0x26ec4d080690912))) (q (q (w 0xa2422a4069898e 0x114e0b98452831f 0xe2210ac1710429 0x119428f4389850e) (w 0xace14182b288ab 0x6ba1c6c2870719 0x5bc0d941af82de 0x6c60b781b08367)) (q (w 0xe1a178c28505e1 0xa1c1c54387850e 0xe3e143838e8717 0xbd2157c283055d) (w 0x118c26042f5850a 0xbce14282f28913 0x11ea17bc28505ed 0x118c262447b88c2)))) (q (q (q (w 0x12fe23184be8983 0x234a262c16f11b9 0x5b4417451f82e6 0xa9613d82a48daf) (w 0xb6216dc27d05b5 0x59c0cc42d984fa 0x66622c847682cf 0x82a23bc45d0a29)) (q (w 0x116c254420b82d2 0x129622d84a48953 0x62a1b9c27f06e5 0x5ac228418b82ca) (w 0x114602888b082d7 0x200228ac4d1115d 0x14c44a5482f89a2 0x20d626588349163))) (q (q (w 0x2092418c2831061 0x10844b0416982d2 0x3ee21280fa904b 0xb3a158c0110561) (w 0x222c48242cf84fa 0x237609a87fe91a7 0xa2b6c56d0005 0x15ac001456f8ade)) (q (w 0x21e2be80868007 0x5f22b5c59502f9 0x1724145417d8b2e 0x149e31685268517) (w 0x15fa2bec6390b05 0x18bc043457f8c5e 0x160e3008584810f 0x161a2c0c5c50b01)))))) (q (q (q (q (q (w 0x18c42e845858b8a 0x1656318859a8b0f 0xa145c6330515 0x18ac2e540038c56) (w 0x166e2fb85e08b2f 0x17322b6c5f70ad9 0x16dc2bd45c58bee 0x16b62db85ac8af7)) (q (w 0x5a2b7c5b70add 0x5cc00b416d82da 0x5be0b7801682e7 0x5a0b8c171002d) (w 0x1b8400b417f82fe 0x172637a80168b6f 0x5a2e5c6b3002d 0x1c0c00b45cd8df6))) (q (q (w 0x178637f80168ba3 0x5a2fbc691002d 0x192400b46018dfa 0x260048182802f) (w 0x60a007c00f0305 0x1b8c0c140138026 0x115c140816a8307 0x115e144845282d7)) (q (w 0x5ca28fc45f0a3d 0x9e42db41738512 0x17263b685c88b6f 0x263a0c1c76f0305) (w 0x14ec407462b8992 0x172e35e85ca8c5b 0x17422e6c7730b99 0x1dec2f045d18efe)))) (q (q (q (w 0x17de34d85f68bc3 0x5a300c7770c01 0xc4c07d40178ca6 0xac600282b081f7) (w 0x26c2317c12d12b1 0x260a318c71b0e1e 0x18c438e406980d2 0x18ce44c85d68c63)) (q (w 0xee231cc0cb1345 0x14344d08649843e 0x1464034870f08a6 0x1a46387871b053a) (w 0x1a4234dc52d0ac9 0x238c2a346318c62 0x7e00f88b48d23 0x1ace007800902e1))) (q (q (w 0x9c2370c2e10651 0x32c34946e3849a 0x1bd61fa842507a6 0x18e412a88db0e15) (w 0x1094275869303ce 0x4ac1aa84450622 0x1c2438d893b125a 0x14b429c82070e4a)) (q (w 0x114c283850d0ac6 0x1a438a86310e1e 0x17cc2e189808df7 0x132438882d307a2) (w 0xfd449d812b0aca 0xd5422284250d26 0x11fc2a546fd86d6 0x216443e822f07ae))))) (q (q (q (q (w 0x9cc2dc85bb0b5e 0x79c12a80cb0e16 0x158c29c84eb0e12 0x219c34987250dfa) (w 0x11141fa8311084a 0x24ec496812b06aa 0x1c7c318870f0e36 0x1c5437d836b00d2)) (q (w 0x1bee18884ea87af 0x1bf61aa834309a5 0x18e437fc20f0e11 0x1c9438a863f0aee) (w 0x114c28782070a2e 0x1c0e03483d70e1e 0x1c0c2a482550dfd 0x14441fa84250d26))) (q (q (w 0x143c1eb85170e4a 0x18c4034870f08a6 0xd0c4d4897e8dff 0x1c7437f8703888a) (w 0x16aa37fc6310e1e 0xe5410583730b36 0x1ec42c86f50a4a 0x15dc0838639042e)) (q (w 0x152431f86350b0a 0x109434980cb04aa 0x1c0c095871507ea 0x1c74278870f1276) (w 0x145c39285110c62 0x1bfc29c870907ae 0x10944ce854880f7 0xec0d8421787ea)))) (q (q (q (w 0x1c0488930872b 0x1c0e0df826a8dff 0x1db605f893f0482 0x269c120803b01f1) (w 0x18d42a48247138a 0x1db63b683d310b2 0x91412081bf0361 0x203e00680950edf)) (q (w 0x1bf622286fd0ac9 0xdac38a880f0ed9 0x109434983f50e4a 0x216437a476d8aca) (w 0x1db438482170c6a 0x85e392836b0e2a 0x136a114c2290909 0x1bf237ac2730ae6))) (q (q (w 0x1a43188517042e 0x1ec28184ff0a22 0xb84455406987ae 0x1ee1958329055a) (w 0x103c29b89db07d5 0x18c4034871d135a 0x85e16e832880d3 0x143a1ebc39f1291)) (q (w 0xf52318c5090742 0x72446646fd92de 0x12223b6c4e709da 0x2744407c55d039a) (w 0x236e12d8570919b 0x32c2a5886107a9 0x171a482c2550802 0x492150c2a30542)))))))) (q (q (q (q (q (q (q (w 0x2b40b942a381b2 0x15cc13949498166 0x10044b3494b849e 0x25660ad8978929f) (w 0x143a4b0c0970711 0x2d40934979889a 0x263e1b5850a9303 0x1c07f499d840e)) (q (w 0x81c1b589789347 0x2c405c88aa92f3 0xdfc18283ea934f 0x26b62078537088a) (w 0xb3a4d8c87d0a91 0x126c2a242cf86e2 0x170c13849c58c6a 0x276e43083d293b3))) (q (q (w 0xb4c2a288470639 0x21542a44847893a 0x1274169857893bf 0x27862f683d28af3) (w 0x278e39185210e39 0x276c2a449e580d2 0x279e12a80cb13b7 0x9de31f85c304ed)) (q (w 0x144f4c89f0655 0xca44f6c2f513d7 0x27c63fd827093df 0x47c35a49f3823e) (w 0x27de0e184c093eb 0x18624fcc48f0932 0x49a252c4a50b8a 0xf445546198166)))) (q (q (q (w 0x267c1f583ef011a 0x10044f348ab8772 0x27ee43e854693cf 0x18e24fec49d09ad) (w 0x100427d84f313ae 0x1474407855889e7 0x275e05f83ee901f 0x27fe16680bf07e1)) (q (w 0x27e2500c51d0ab1 0xdac1dc49f985d2 0x9d42b984dc9407 0x31c20083d2940b) (w 0x1bfe04b86fe940f 0x2240504a09871a 0x12a2044c119022a 0xdca08cc4810372))) (q (q (w 0x10ac14e41b98bbe 0x54413844298852 0x12a624e85448857 0xf4414f836b076d) (w 0xedc048838c8bbf 0xdac1e94a0b8776 0x1592507c0bf141b 0x5443854a118a7a)) (q (w 0x13ac16284e89427 0xdcc2cd860489d3 0xf44240808302d6 0x18d442c864112da) (w 0xddc28340838a8a 0xb6a0b5c52d0a36 0x20f201ac31d006a 0xdfc45542db898e))))) (q (q (q (q (w 0x15c4305459b8a6e 0x182e29d85648c0b 0x20f648380e5086d 0x20f2455c9d90c05) (w 0x26ec17782910526 0x394483483d86fe 0x285e2888508942b 0x47a49fc93f12d1)) (q (w 0x38c121485390a6 0x1ad250dc1ad1433 0xafc505495992b2 0xbcc1f84a1d8526) (w 0x25741c5800d012a 0xd7405b8994943f 0x285e2268a16932b 0x23524f0c9e1023d))) (q (q (w 0x7e405280a700ba 0x9d408f81bb04ae 0x6ee2e1859304e2 0x95e20d84170539) (w 0x123c24c831113ed 0x106e1608926882f 0xd601a85d30dd5 0x4924fbc2ab0775)) (q (w 0x21042a54a2182aa 0x101c12a843f1447 0x289e5108692944b 0xa72514c2150449) (w 0xefc21d4a2b88f2 0xe944934a2d8806 0xa4c23c8926945f 0x28ce12782709463)))) (q (q (q (w 0x9ca51ac0e107dd 0x9842af4a37849e 0xb144934a398966 0x283c0944a3b8526) (w 0x1fca507c0b70772 0xf3c51ec3b7053e 0x83411243cf86d6 0x151449584d6947f)) (q (w 0x17ec43e85fd1176 0x290e42c8a0e9483 0x2792522c12b024d 0x21741e94a478526) (w 0x252e4a584dc9493 0x12ba16dc93305b5 0xdb41674a4b84ca 0x28c05b89f4859f))) (q (q (w 0x27d6127886a86db 0xeda526c52f0ac9 0x192a4ddc9bb0582 0xcbc19b84eb0406) (w 0x26ce4d9870a949f 0x294644c85fb087e 0x294e49f81a3095d 0x266c52aca43137d)) (q (w 0x294c38480d50d6a 0xdac52883d3017e 0x131c39083351376 0x278c39283fb1306) (w 0x1522528c71d12fe 0x68c11f4a539192 0x91c1278709041e 0x12bc337815114a6)))))) (q (q (q (q (q (w 0x14ac28885350e16 0x1c944f183fb14a2 0x26841bf89ba94a3 0x20f44d383b894af) (w 0x1c544d0859b06fe 0x20f64f1871714a2 0x24b41bb8291085d 0x156c26382651376)) (q (w 0x12bc25989bd1306 0x14ac1e585350e36 0x1c7429287130a2e 0x1c5452b852a94a3) (w 0x278c41e851714a2 0x294612787fc907b 0x1c2c1e8870902a2 0x296610184ee94af))) (q (q (w 0x292c3494a5b8976 0x29761fa83fd0aba 0x157252fc4d30ac9 0x295c3374a61839a) (w 0x141c284836b041e 0xf5252bc3fb13c6 0x175442c83d1079e 0xcd424e84d70c36)) (q (w 0x10fa1e7c3fb05a6 0x19bc3858a4f02a2 0xa7444c84bb0bf6 0x26a41b5837707a2) (w 0xc6438d870f0ac6 0x293c2948a56949f 0x1c8423c8453095e 0xb4c4f1870f079e)))) (q (q (q (w 0x293e23883fb0e3e 0xf4252bc5ff087d 0x18d404188590722 0x29042a284690876) (w 0xcd424e83cf108e 0x20e1d483fb05a6 0x13bc2ec846d1325 0x70c0de85ef0c22)) (q (w 0xdac4d283d1032a 0x1c2429c8955041e 0x1c2c0a88a53049e 0x1c7422984af0cde) (w 0x14ac28880830e42 0xb4c4f184f10e1e 0x1c9452783fb0e3e 0x126c2ad40839342))) (q (q (w 0x22ec13884d7048e 0x10fc30185fd0b86 0xf3e337870b02a2 0x292c349814b0e15) (w 0x14b419a83ce908f 0x278c28b852b08e2 0x284c12389d8879f 0x19bc385855b0be6)) (q (w 0xa741b584b707a2 0x11e4229816b0a0e 0x1c6c38783cf0e42 0x14ac296871f05a6) (w 0x26844f180830a2e 0x20c28b852d14ba 0x20e41e871713c6 0xf3e188830907d5))))) (q (q (q (q (w 0x26a24c9c8490c25 0xc2c14e49a58582 0x292e10f850e9427 0x1c3c1bf83b908a6) (w 0x83c1204a4f8a6e 0x278c52789a094c7 0x20e41e80830e2a 0x156a41ec33513f9)) (q (w 0x2dc4ac49fd8972 0x11141dd844b086a 0x256652385250e26 0x258628389610a11) (w 0xb0414883cb12b1 0x20c034871d058a 0x1fbc4bf4a4f93c6 0x1c741608a4f0e2a))) (q (q (w 0x293e4f1808300d2 0x1114225815b0869 0xeec4ca895894cb 0x2566034871d0522) (w 0x299422589c70869 0x291c4ac82bf088a 0x20c4f180690522 0x22a452949599342)) (q (w 0xafc225812b0e16 0x1c942cd87ef0826 0x2684034852b0a22 0x26560958a529153) (w 0x25644f18a4f1151 0x166c4d048a98106 0x278c45483f512b2 0xf4c0dd85f29153)))) (q (q (q (w 0x2dc38586b5018e 0x1c8436a870d0e32 0x109c349812b08f2 0x19bc22284110e2a) (w 0xb1422582c10776 0x1a445485170a56 0x26ec1b589e30106 0x22a44f185170a56)) (q (w 0xc6452f871d12fe 0x145c29584790a5a 0x278c04180691152 0x14ac162844507ea) (w 0x20c03488a90a2e 0x289c35a408393c6 0x6ee05f80d50196 0x266c4be88cb024d))) (q (q (w 0x1a4e09581390d6a 0x24b20d7c1c3035d 0xb6236ac2930a3a 0xa7216cc6eb0ba6) (w 0xe8431645d38a3a 0x203c14e48a9874a 0x232e266860a901f 0xa724acc2e90651)) (q (w 0x25f629884191402 0xfc24cdc08f0481 0xa9c50549bb84ae 0x13344db49c78526) (w 0x2806149842e936f 0x289e0fa81f90ae1 0x293e04189870e21 0xcaa532c9e30a6a))))))) (q (q (q (q (q (q (w 0x93c3854a678582 0x1ad2385c5390e12 0x2fc534c0d5104e 0x83c38a870912e2) (w 0x141c284836b06fe 0x152c387870b08a6 0x17ec43e85450a22 0x1c944d0871f093a)) (q (w 0x1a4e349866e94d7 0x11da535c9b314d5 0x10f22e2c5c50c4e 0x1c5c5328a6b1366) (w 0x293a313c72113c6 0x29a438449b38a5a 0x1c541e980bf041e 0x141c284836b06fe))) (q (q (w 0x1c3c2fc885908a6 0x189c4d9852d0a2e 0x73c0374a4f93c6 0x12bc42382c90ab6) (w 0xd04325852b125a 0x10f421d812b065e 0x145c390871b149e 0x1c5c4f186270a5a)) (q (w 0x164c3ff443b9342 0x1c2c2a544af8c7e 0x1c7c24e85fb10fa 0x280c1e946278a6a) (w 0x18d42c9885906da 0x1c2c0dd854b0c7e 0x1a4c21f83410c96 0x14e438485250e26)))) (q (q (q (w 0x1c7c24e85370e2a 0x1c9439086270a6a 0xe5c2e2436d8e3a 0x151419d821b8436) (w 0x127452089750a96 0x1c3438c84cd0e3e 0x17ec43e85fd1176 0x13c404187110aca)) (q (w 0xdb438e87250e42 0x17f638b89e30876 0xee2313c0f51279 0x211e1c1870b8162) (w 0x1512527c5190a0d 0x144438486b5095e 0x141c4aa80a3016e 0x86c2a244af8772))) (q (q (w 0x22d449c421b8a96 0x1c2415683b514cb 0xf4c16681bb064e 0x6ee257836b07a2) (w 0xc8c2878857120d 0x1c543f7837f055a 0x86c31a88590376 0xae41a0833b0c96)) (q (w 0x1594349843f065e 0x261c38f8453093a 0x1c6438785250e26 0x1c7439084f10e1a) (w 0x1c44392836d0bfa 0x10ec4f187170106 0xc8e4f189b30377 0xb04284821f0775))))) (q (q (q (q (w 0x26d4389892d08a6 0x14b438b871b0e1e 0x278c0dd85170a56 0x20020ddc3230876) (w 0xc2419442df85be 0xdb61a288e08647 0x14641dc821f0a19 0xd1403d443b86ee)) (q (w 0xd2c23c876c80f7 0x17f6264829d095f 0x260c229843b00f6 0x132438d870f108e) (w 0x20c38889e30376 0x10ee1a5891680f7 0x141a325c3830771 0x1ec4d0469386f6))) (q (q (w 0x1c44264869a80f7 0x6ec4f1807b0106 0x7cc0fb816880f7 0xcac160876c82d3) (w 0xd2c14884c90a6a 0x7ce18389248377 0x11020fbc2070a11 0xfd42cd47098bfe)) (q (w 0xfec38a89e30b37 0x1c6638b807b0e4a 0x1c7e29b83851469 0xa7238cc7191341) (w 0x14b452e4721861a 0x1c5c03d871913c6 0x278c28b87188e2f 0x1ea38bc7150e2e)))) (q (q (q (w 0x1ee38b89e30b36 0x26822cdc2a90655 0x84c120407b80f6 0x1c6605681228e2f) (w 0x21b419582a71341 0x1c6c0418711148e 0x1c9603d89e50e1e 0x13c429189c70e25)) (q (w 0x200642e822e8edb 0x12d242bc5370ac9 0xc9c166803f12ae 0xa9c48180a3134e) (w 0x4ac38a85250e26 0x1a422283f50896 0x1c3c38d8a4710da 0x55c08781130d6a))) (q (q (w 0xa442258445086a 0x291c43689e300d2 0x158c387871b00f6 0x20c38887250e3a) (w 0x1ad615383b6896b 0x1a44bf871586fe 0x1ec38e84b513c6 0x219a25ac0830e22)) (q (w 0x21b439184450eda 0x1c6c0418711148e 0x1c7603d84b50e1e 0x14aa392c51712c1) (w 0x1c74034851714ce 0x1c3c38d8a4710da 0x12d403d80830e22 0x142410f89028edb)))))) (q (q (q (q (q (w 0x14b4523851712c2 0x1ec38e8069096a 0x1db4266870f08a6 0x1112229c0830e22) (w 0x12d4229871d8822 0x1c4403d8a4710da 0x1ee38d870f0106 0xf4a041c5db0c25)) (q (w 0x2440b644538196 0x2d409444b58046 0xab615683ba8bb7 0x22aa387c3fb13e9) (w 0x101c4cc4711849a 0x974203886a8e37 0xfec4268a368edb 0x21ae12a854a909b))) (q (q (w 0x2386117819503c1 0x91248bc989146d 0x15cc4844925835a 0x334068856e92ff) (w 0x93c41c8a369333 0x33c069856c9343 0x1094210829c81a7 0x9c24d9c445134f)) (q (w 0xff44b849b58492 0x279610081e093c7 0x27d60a981ed1099 0x13160f184c503c9) (w 0x28d61f8809507d5 0x492523c5330abd 0xc1417a4a5d82ae 0x29ae42d83d094d3)))) (q (q (q (w 0xc241784a6d887a 0x1122537c4990922 0x840374a7186a2 0x90c049823e80df) (w 0x29d60e284ea94e7 0x187a53bc0cb1189 0x238c47f461f8a62 0xfba471c255118a)) (q (w 0x143a53cc5310832 0x28bc2954a7b8a6e 0x249e23d8926945f 0x12d61db84b50775) (w 0x273253ec53f0ac9 0xa9c19649cd8a7e 0x2a0641c827294ff 0x284a047c08f02e1))) (q (q (w 0x284e1f983f1073e 0x29a64978a690655 0x2a0e0f2803b0989 0x28da542c37f0a1d) (w 0x792543c1fb12fe 0x24ba544c16f02da 0x1bba545c283050a 0x19f2546c0b5015e)) (q (w 0x51c1394a8f82a2 0xd4c32d4a91849a 0x2a4e0f781ed0f86 0x123a54ac3110981) (w 0x19b20d7c499035e 0x284a54bc67b015e 0x2a661968329057e 0x235254dc8b51451))))) (q (q (q (q (w 0x10ba0c4c189030e 0x23562ae855b0622 0x125254ec40711c5 0x13345084a9f8936) (w 0x2a8e18583689543 0x75a552c4cd1499 0xb041dd45a18b42 0x2aa602c865a954f)) (q (w 0x1152555c4c7035d 0x73c0204aad8aae 0xc4424b4aaf8386 0x2ac629d82e307e2) (w 0x28da559c1cd0981 0x10741f84ab583da 0x211255bc53101ba 0x2a7a55cc0b3015a))) (q (q (w 0xfc254fc4db032a 0x2aee4e6838b073e 0x23d255ec39f0715 0x12ba154c4c90552) (w 0x108443644af8992 0x12f42af48f58896 0x2afe18382f4897b 0x145c29689d112c1)) (q (w 0x2b06160889e93a3 0x41a561c49d0a8d 0x251204dc0c90136 0x139a064c5330a2e) (w 0x2b1e2648ac588f2 0x2b2624883090931 0x1cb432680570d6d 0x16403186469597)))) (q (q (q (w 0x1afc02a8654959b 0x1372566cacd159f 0x18c3624ad18672 0x2b5612e86a295a7) (w 0x1d3435c813d0c9d 0x2b5e29286ca827b 0x31434e4ad98d82 0x10f256dc72d0d7e)) (q (w 0x43c21a4add880e 0x1ea56fc4450896 0x18c35c4ae1959a 0x1742572c74715c7) (w 0x2b9e3ea800f0012 0x1cdc00780090db5 0x3c429f824495d3 0x5bc0b681de95d7))) (q (q (w 0x2bb60c1800f0012 0x90a574c01315d1 0x4c5764aef81da 0xf7c1cf838c95db) (w 0x2400785ca95e3 0x2bce36480130d92 0x51c200827711fd 0x4c36f427784ba)) (q (w 0x2bd63a88009001e 0x78257bc4cb1065 0x132c0ef4af9899e 0x3a407686de95f7) (w 0x2bfe478824295fb 0x892580c39f0711 0x67c2624b038126 0x66c57f4b0583ca))))))))) (q (q (q (q (q (q (q (q (w 0xcdc1a0879295ff 0xfec1fe86ae960f 0x295e52b84dc9613 0x2c2e2b1851f0a11) (w 0x13b2586c4d103c1 0x1643964b0f9266 0x1ccc1fe86949623 0x2c56169831c9627)) (q (w 0xbca58bc0270775 0x221a179c3f312a2 0x6341124b19816e 0x133c29e8a6e9637) (w 0x2c761bc829c94df 0x2c2435084070f71 0x2c7e26384569613 0x2c86223893b0869))) (q (q (w 0x181a591c5170ab5 0x8ec0f24b258b2a 0xc44244423b8aca 0x29be0d48a6e8913) (w 0x263a40cc4cf1031 0xa4c21a498f8a22 0x2c2445e4b278522 0x2c265938446917b)) (q (w 0x1572594c49d0d99 0xa72244c55b0912 0x2bca1abc35706ba 0x10642174b2b83fe) (w 0xe94214830b10ce 0x124c29a818e965b 0xa5c1b24493892a 0x2cbe19a843e86cb)))) (q (q (q (w 0x13ba598c20315e5 0x2cb42af4b3388f2 0x14843654b2d8ab6 0x29260658a48966b) (w 0x111259bc03d01ed 0x2cd43684b399266 0x2cf616986c29677 0xa7259fc2d307a9)) (q (w 0x1c1574b4186be 0x82a5a1c38d1416 0x16742d5818b02f2 0x8bc00e80810ada) (w 0x201c2d781d70456 0x5e60cb826f0b72 0xc62d78031045d 0x65c13781790b72))) (q (q (w 0xc60cb803082f3 0x1b0a2cec1970905 0xfd42af45ab87f6 0x40601e8100968b) (w 0x13b25a3c3510651 0x158c4f44b498992 0x10a4132856093d3 0x224e29688929697)) (q (w 0x1c625a6c0270969 0x8525a7c0ad1606 0x1f9a5a8c503012e 0xf0c3c24b5385a6) (w 0x221c4224b558cf2 0x26964d283b696af 0x2d663e083c30d0d 0x2d5a526c4cf1499))))) (q (q (q (q (w 0x2dc41380ed01d2 0x12be14884ae96b7 0x2d7614882f50fe9 0x26f2591c52d1645) (w 0x11842954b5f87ea 0x40c54b6188ca 0x181c30485950516 0x622c81910332)) (q (w 0x208432381530d89 0x181e20984468b2b 0x213a410c3350881 0x147a427c24d0296) (w 0xe94556451f8512 0x2bc604a8af0955b 0x2ae2446c4cf1119 0x165409e4ab9816e))) (q (q (w 0x7ce14381f2827b 0x2a122cac4d1168d 0x14f450d4a858a6e 0x28e62978a389437) (w 0x1aca52dc35914b5 0xd2c56346b38026 0x2c6e05c8b1a958f 0x2572518c2951461)) (q (w 0x14ec4fc495d90e6 0x6e613f81b893f3 0x171236ac29b0da9 0x9f416c45c588ba) (w 0x284e47b8a1285b3 0x2d2a3b6c14b0ed9 0x5940c44b478302 0x62629688cc82cb)))) (q (q (q (w 0xbc2466c873143d 0x287e2478491007e 0x1aca21dc4c90875 0x13344fc46b38306) (w 0x13ce12a84f293f3 0xbd213bc1fb04ed 0x2ba25a5c03d07c6 0x6345144ae98e6e)) (q (w 0x1400380f696c7 0x2c3e1008b0e81ef 0x294a5b2c5250e71 0x8c0934b6784ba) (w 0x268e00289a28047 0x24125b4c2e91531 0x118c50f4b6b85a6 0x2dbe15783ba96db))) (q (q (w 0x2dc62fd887d11fd 0x227a5b9c0d70e31 0x15a25baca6916ba 0xdac2874b77807e) (w 0x2dee0a2869696f3 0x2a22302c6050331 0x1e225bec0ad0166 0x13025bfc65b0672)) (q (w 0x2a22260c4911592 0x4a25c0c00f0026 0x76605681d91606 0x2c0e00282ed0ad1) (w 0x2c4228ab91115 0x142c29a84569117 0x2e1616983d89707 0x1d6a5c3c2d3090d)))))) (q (q (q (q (q (w 0x21842a44b8987f6 0xb240154a07940e 0x2e2e29c823e8593 0x8fa5c6c4b90abd) (w 0x7842b181dd043a 0x3c0098172971f 0x5b25c8c45f0012 0x60c0078b938026)) (q (w 0x2e5e1d08454972b 0x29cc121803d01f1 0x2e6e1d289269733 0xcaa57cc1a915f1) (w 0xdfc2834b9d804e 0x2e861bf899e973f 0x30606180c10add 0x101c061cb71165d))) (q (q (w 0x29e053856e96e3 0x235e47f88d71211 0x1aca4f2c4cb13c9 0x2e8e122824304be) (w 0x2e2a5d2c18f092d 0x14cc2ad4b8b841e 0x2ea629e8490974f 0xe225d5c18d03c5)) (q (w 0xf8c5cc4bad87be 0x2e66267849887c7 0x263e1e9898f0a91 0x115622a83a1133d) (w 0x2ebe01d803f120d 0x2a5e1d480b5152d 0x2ec605680b30cd9 0x14c44ad85310ab9)))) (q (q (q (w 0x2ece0cd8a7292b7 0x2ed6009800902dd 0x4c00780090dcd 0x14842e64bb78f1a) (w 0x1ec25ddc5d11773 0x2efe3db8bbd8a42 0x19325e0c0c50d41 0xb4c3d54b119622)) (q (w 0x1643264bc38f12 0x2f1e29087da978b 0x3545e04bc98fca 0x2f2e16989569783) (w 0x1e525e6c4cb00f5 0x1bca5e7c66500b2 0x2f4600780130012 0x2d36002800b1699))) (q (q (w 0x2f4e06580d50d1d 0x5a5eac0c70d29 0x1ef45e84bd7801e 0x2f4602c865c8f7b) (w 0x3c00980090b99 0x4c5734bd98f96 0x193402a86b695cf 0x198402a86cc97b7)) (q (w 0x2f7e16087ee97bb 0x2e2a5f0c2bf0fdd 0x2aa43c44be38346 0x2f960f782729553) (w 0x2f9e23581910331 0x82c23b85ad0c51 0x1fc43ab45ad8432 0x20a43aa47f191fa))))) (q (q (q (q (w 0x262441448fd8fce 0x262624e859c9053 0x281a0efc21d03bd 0x142a503c25d0802) (w 0x12340d84be9841e 0x20041ea41b18a3e 0x2566266895897d7 0x2fb632b80550d81)) (q (w 0x59a46dc25911b5 0x2ae409341678066 0x59e0b381d697df 0x2fc620284030b9d) (w 0x12620fbc51103ed 0xaf42204bf385de 0x1b0215ec33d09ae 0xcd416b44d780c6))) (q (q (w 0xaf41fd84050806 0x22ec42488ff1212 0x16ec2df85c110fa 0x272215ec49d04e6) (w 0xc0c25342d7859a 0x2fd61fd843e894f 0x1b02154c2a90539 0x27ec2dd4bf781aa)) (q (w 0x8bc4ff848693f7 0xca24ffc5af0c82 0x3442b34bf985d6 0x2fee1b084ea81a3) (w 0x25b25fec1ff0b21 0xb34174879901aa 0x3006267856497ff 0xb8e25682e30929)))) (q (q (q (w 0xd5a601c3510895 0x301622584470842 0x11da603c6570d3e 0x301c3cd44778c52) (w 0x4ac09f813b0262 0x2502314c7630f3e 0x2b424a0c0bf14ba 0x14445614ad183f6)) (q (w 0x143c31883889587 0x152c23f83d4980f 0xdac28889da9813 0x21f444c898e93b7) (w 0x1e9456187a2931f 0x1d8c26584cf1616 0x2c2e26585649587 0x2fd2605c57711c1))) (q (q (w 0xc344ac4bf58682 0x303e1ab844a981b 0x1dc00d82b90b8d 0x1524180802f073a) (w 0x41c08f843d087e 0x15d442486350212 0x8b42d985af0b06 0x6e12a80c5080e)) (q (w 0xbe06a83fb10a5 0x238203bc2650b21 0x126c5a241078b5e 0x22ec42484db087e) (w 0x223a084c5bf0b82 0x21b422243018a5a 0x160e1fe8452873b 0x99a470c0c50459))))))) (q (q (q (q (q (q (w 0x15725a2c9bd039a 0xca2608c52d0a2e 0x13aa551c7f51546 0x18c3c2498d931a) (w 0x30561b0844a9827 0x7b43d2865702b2 0x2ffc54c4c1783de 0x1e7c0318785099a)) (q (w 0x3543cc80bf0ec6 0x167450b854697ff 0x34606680d08b3b 0xdb250bc3fb0a91) (w 0xf5c4074c198a3a 0x306e2968293052e 0x15b602f805b0ad9 0x307625584c709d5))) (q (q (w 0x307e0ac83610891 0x109c610c157088d 0x111a611c24d0d3e 0x3544c74c2590ce) (w 0xec54c4c2787f6 0x21d46134c298932 0x30241174c2781aa 0x16bc42c887d1813)) (q (w 0x10fa615c5b90b76 0x17cc30189c91372 0x30ac51b81e71816 0x1e8c3cc83fb01aa) (w 0x93c2b289830a6e 0x1e6c09f872f0f52 0x16bc6134c2d89a2 0x1e8a617c5b90b76)))) (q (q (q (w 0xfec6158c2f0a6a 0xb4c4e44c2f81aa 0x302c3d185f31863 0x302e39780d51306) (w 0x133c3d280c30f45 0x28dc0f38c0b0996 0x1ea412783fb185e 0x1e143cd813f0e5e)) (q (w 0x24ac4bd4c0b985a 0x16fc43e88bb0a8e 0x1274138892b8b76 0x133c3d28c338f46) (w 0x1e6429b85650996 0x1cbc3d4824f1816 0x30b43c2879b027e 0x11cc23480349817))) (q (q (w 0xa2c2f483c8985b 0x17a660586c08793 0xb3431a88591391 0x13ac24d83290a96) (w 0x2ad40f3865706a6 0x93c1fd8c2f146e 0x302e264879b027e 0x302c3cc84c910ad)) (q (w 0x1ea436085e90e26 0x14643494c0b8e5e 0x6f40e484948d27 0xc415e8484986b) (w 0x16e43208197093a 0xc612781ef04e6 0x25644d0832f153d 0x22ec2dc885917fe))))) (q (q (q (q (w 0x93c0f782730b7e 0x1e8c17484cd027e 0x30bc3cc85370062 0x302c3d281ef04e6) (w 0x1ea4127879d0ec2 0x1e6c360813f0e5e 0x28aa15ec5e90e26 0x28ae27584ed0976)) (q (w 0x28ac54fc3591681 0x1c4c15e8c1297ff 0x263215ec6c10bd2 0x262c42485e98936) (w 0x9c433d81ff0b82 0x1ea4127879b0b22 0x215c3cc83fb0e5e 0x8aa4c6c7a90f36))) (q (q (w 0x8642528c0b832e 0xbfc1cb85c502f6 0x16bc43e854b0a92 0x1c3c2dc85bb0572) (w 0xfec1278273109a 0x21242f4854a8433 0x9c42dd85c110fa 0x2634389821903ce)) (q (w 0x1d8442b879907f6 0x1ea4127879b0f3a 0x17a626a84f10e5e 0x16432b82030b21) (w 0x101c18d884e931b 0x554237869f090e 0x190432b812503ae 0x16e402c80bf100e)))) (q (q (q (w 0x93c3cd82731342 0x2d04277431b832e 0x1674294849b14b6 0x8ac10386310a12) (w 0x16ec2d7864110fa 0x1e7c2c882710b72 0x1cbc0cb824f0ec6 0x263418d81ed0cae)) (q (w 0x1c4c3c287a10f46 0x132c2648b1f098e 0x1cbc3d485e90ac6 0x54433d422b857a) (w 0x8ae3cd822b057b 0x21f447f89830f45 0x1cbc12782710b76 0x1e641fd822b0f4a))) (q (q (w 0xc6e3d4879b10ae 0x13442678c330f09 0x1cbc3d4824f0f36 0x167618d822b0f4a) (w 0x252c25184031859 0xcd44958b2f109a 0x212426687850f42 0x16e42e087a30baa)) (q (w 0x1c4c0f782730062 0x1e743b0831b0b3a 0x1cbc3d4824f0f36 0x1e6c15e822b0f4a) (w 0x1e9c29087a08457 0x8ae3a4822b0637 0x2c8a2cec52d116d 0x12440c784b311e2)))))) (q (q (q (q (q (w 0x14bc2c884b3033e 0x24ae59188b68bd3 0x77a4c6c1c9038a 0x22dc28b8893106e) (w 0x115c2ce8591131a 0x8ac38985e90f42 0xcbc0e28c1c83bf 0x1704424843f0b22)) (q (w 0x26f412383f504e6 0x1e8445b84ab1646 0x17a6455843e8b3b 0x91c3cc869f07fa) (w 0xd64596897d00ee 0x30742748657065e 0x12ac2ce81e703da 0x13a63b1879f0a5e))) (q (q (w 0x22dc2d789d51125 0x16422cec2730b72 0x14b44c6c51713fa 0x20ea4eac247116e) (w 0x1cbc41dc893040e 0x27543978197116e 0x1e8427487a308ae 0x1b5421744e98f36)) (q (w 0xfd4597878505d2 0x12cc45f89bd060e 0x14843d3859100ee 0x212429787a50f42) (w 0x1e6c12382730b82 0x1d2427487a503de 0x24aa4eac22b03be 0x27543d085910966)))) (q (q (q (w 0x115c2ce492b8456 0x2756123859d8f42 0x1cbc3d1819703de 0x304420e896094b7) (w 0x14b45a0c5171836 0x1674126869f116e 0x1d8c3cf87a108ae 0x1e8c0cb87a503de)) (q (w 0x1e944958a5b0b3b 0x1d2439781df09d2 0x1d243cd82bd0456 0x1e9c5af8b2e83bf) (w 0x164429088490966 0x9d2274c2730b82 0x13a4123892b8212 0x1e143d081ef066a))) (q (q (w 0x131c26687130f4a 0x2cba274c563099e 0x2d141fa8a5b9156 0x1e841238077116e) (w 0x1e6c11584d10f0a 0x77c26587a50e92 0x1d8c3cf8b4080ef 0x1a7c3888b2e9683)) (q (w 0xc6c6088b4107ea 0x13443d2878500ee 0x158c39784cb0a3e 0x8ac0ef879b09d2) (w 0x91c41d40778e92 0x65c3d08457116e 0x1e8c39780770e26 0x1e6c11581df09d2))))) (q (q (q (q (w 0x158c4c6483b8e92 0x1cbc3d0859d116e 0x13a403b87131076 0x77c11587490f36) (w 0x1de3a4879b057a 0x1e6406a89410d81 0x77e397807710ae 0xc6a115c5a1146d)) (q (w 0x56c22542bd9306 0x195c3c284e986a2 0x263a41dc05500c6 0x1a7c103898d8802) (w 0x2d0606a883b045a 0x1e9c27d840108a5 0x20ec5a0822d0d3e 0x12743d24b4181aa))) (q (q (w 0x1f42d6854717fa 0x21f41ff87ff045a 0x30ac3fc85af020e 0x35412785b90b76) (w 0x1ea412782710e5e 0xaf43d187490e5e 0x2504397410789e2 0x1004610869e968b)) (q (w 0x2d7e1278c2b07ea 0x41c3608b4504e2 0x93c03b85650a82 0x1e8c3a4872f0f52) (w 0x16d2083c799057a 0xd8434f84eb0802 0x18d43d286571076 0x16bc0f381ef03da)))) (q (q (q (w 0x93c06a822f1342 0x26840ef85409077 0x20ec3608c170aca 0x1e640838713032e) (w 0x1ea403b87490e5e 0xc6a083c2bd0f46 0xc6a083c10710ae 0x8ba083c1070d36)) (q (w 0x77e3608c231282 0x274215ec4b90b21 0xb4c479483b88ae 0x20ec23c82da91e7) (w 0x1e7c28b896b13a6 0x306c4b042db8ec6 0x20ee28b87630f3e 0x16409281590cad))) (q (q (w 0x26824a0c9a1017e 0x135a4b5c94117ee 0x65c4b589d1982e 0x131c38987850f46) (w 0x13624b5c4cb0992 0x190445d896508ce 0x127451b85b90b7e 0x112c412835693a7)) (q (w 0x274c0fd865702b6 0xb4c24e89050d3e 0x133c3d087850f46 0x1e943b1879f09a2) (w 0xf345af482592d6 0x1e843d189d311fe 0x2d04360887d099a 0x158c2dd824f10b2)))))))) (q (q (q (q (q (q (q (w 0x7bc51b85b90b5e 0x25ac3d288250e26 0x195c0ac8446879b 0x2c9a4e9c07700b2) (w 0xb14225892d02ae 0x1524288852b125a 0xf343c289d307ea 0x216443e8b410d82)) (q (w 0x28dc2dc85bb0b5e 0x1e94412871303de 0x1dc3cf879912d6 0x1ea412781070ac6) (w 0x26221e6c7490e5e 0x8ac2dc846f0c82 0x1e8c0f78197146e 0x133438987a50f42))) (q (q (w 0x135a115c4d10992 0x1e8c0cb89d11282 0x1dc26584c70e26 0x41c3d4822b0f0a) (w 0x111a26bc72f0e92 0x20962258357081a 0x1b0402c865702b2 0x1e7c267871300c6)) (q (w 0x250611587850ec6 0x8b403e84f50b59 0x56436080c50c42 0xce4224840b0cae) (w 0xe6417e832f0576 0x151c48484d907ea 0x16bc43e88bb11fe 0x16e42dd85bf0ff2)))) (q (q (q (w 0x10e43ce8761146e 0x8ac3c283cb049e 0xf344a087a3093a 0x1cbc3a48077020e) (w 0x8ae26b87a50f52 0x314223815b0d3d 0x23fc10383f5045a 0x16bc45b887d1586)) (q (w 0x102e3d085b90b76 0x8b403e85a90415 0x26d406286210ad6 0x1ba43ce815b0d3e) (w 0x1d24397824f00ee 0x11da062c5af0ff2 0x23fc2a38a270732 0x14840628635136a))) (q (q (w 0x93c374879d0816 0x1cbc4a087a3093a 0x1e840fa81f90f52 0xf3441281ef0e26) (w 0x195c3cf8763020e 0x1e943a4822b03f6 0x1b02062c07709ae 0x195c41280c502b2)) (q (w 0x135c3d2822b03f6 0x1d243b1879f079a 0x20ec18d40c580ee 0x158c265851f099e) (w 0x15dc03181de83eb 0x1e9c22784870c2a 0x1e8c16d82d3032e 0x131c15e87850f42))))) (q (q (q (q (w 0x41c03b87490992 0x77e3978799018a 0x112c223835d10cd 0x18c36081f982b2) (w 0x1d8c3cf80590cae 0x1672105c4cd0f0a 0x82c3d1819713aa 0x1cbc0fa871303be)) (q (w 0x31408380770e92 0x1b042648c1283bf 0x1c4c0f78c170f4a 0x1dc3a481df03ea) (w 0x1642083c0c5020e 0x1e8445b851712b6 0x1dc06281070822 0x1084499844a80ef))) (q (q (w 0x1a7c1518bee818b 0x1b04095867b0286 0x1dc083c7490c52 0x77e0d38a1880ef) (w 0x9120fac1fd119d 0x1e5a105c2410e06 0xec4405422b80c6 0x278215ec971087a)) (q (w 0xaf615e83ab075e 0xb6e29285230fbd 0x1ea18dc1fd03c1 0x2b9403d439980c6) (w 0xf3602a86628763 0x198a205c0550ccd 0x10e65838655066a 0x34a227c0570cc9)))) (q (q (q (w 0x18c3ca447780be 0x15ae48e864e89af 0x16463cb80630da5 0x16760c1800f1769) (w 0x16a62328463174d 0x1ae4314c0550c9d 0x1ba613087bc8cf7 0x1aca381c57309b1)) (q (w 0x545dd47138406 0x2b9a3cec00b0022 0x16432c479f8faa 0x209603186ce9017) (w 0x125218ac1ef0629 0x14843df483b85de 0x2cba48ec7c5119f 0x25ea4a0c3150bfe))) (q (q (w 0x2b924adcb2f0bfe 0x16ac369496b83de 0x1aac12e87ea8b57 0x2cbc425881a92f7) (w 0x274e02a865893a3 0x27d215ec0d50579 0x18c35b49d5866e 0x193250cc72d13c3)) (q (w 0x18c3964ac380aa 0x27864f0807a95cf 0x1ec2583c5250cbd 0x14943c74b418a4a) (w 0x2e325afc063168b 0x32c34e4b8d84ca 0x14943df4ba78f0e 0x7560ea822e976b)))))) (q (q (q (q (q (w 0x2eee2e085b304e6 0x301a32bcb070cad 0x1c07c4bef82e6 0x206c4bd4bf7800a) (w 0x3cc373497b84e2 0x4c5eb4bfd81ea 0x91c0e84bd78012 0x305e1fd82bc9827)) (q (w 0xaba60dc055002d 0x9845f14c21800a 0x12cc1328b229847 0x52c0a986449857) (w 0x22dc16d87a0985b 0xf5416783d2985f 0x30ce359823e859f 0x12743c94c378b3a))) (q (q (w 0x1643334c398f22 0x191261ec7971877 0x4c2fb4c3f80b2 0x1782620c00f0012) (w 0x310e00780090026 0x31163f383fb0f65 0x1a5a623cb23185d 0x14943a4483f907e)) (q (w 0x65c4e147498ea6 0x31261fe86969387 0x2592625c3fd12cd 0x21842a240838106) (w 0x313e0de859c989b 0x1b2a628c0630d99 0x16432f4c5380c6 0x2096412879298ab)))) (q (q (q (w 0x1cb262bc6b3180d 0x65c3f149e193c2 0x4cc3104c598e7a 0x199c02b86d298b7) (w 0x23fa62fc79718bb 0xf343674c618c6a 0x4fc09c8672879b 0x4fc0a8866a98c7)) (q (w 0x319e292875298cb 0x315e0098b9118ad 0x4c00780090ddd 0x4e4099866898d3) (w 0x19ac0a2868e8273 0x1f4462141398272 0x31ae29087949887 0x1ebc6344c6d8f1e))) (q (q (w 0x2f5e32e8bd698d3 0x31be34e84070f2d 0x31c634683c30f51 0x1e62639c1cf00e1) (w 0x14943f047999682 0xf0c3424b418f52 0x1aaa63bc52518eb 0x152a63cc689028a)) (q (w 0x224a63dc7971872 0x18c56d4c7d8d66 0xabc1db4c7f823e 0x1ee2640c3b90172) (w 0x10b2641c74101aa 0x841dd4c858616 0x32260238070990f 0x15432c80d50c99))))) (q (q (q (q (w 0x3941f64c8b823e 0x1e5419b8664991b 0x1d040cb87e6991f 0x28a45ce8a9a9923) (w 0x28a40138a9a973b 0x1bfc1dc4c938dfe 0x1f7264bca9b192b 0x326e3f48c998a42)) (q (w 0x2e4a64ec5210fc1 0x2e4e00781830012 0x2aaa589cb130e61 0xd044844aab85d2) (w 0x1a2c2908684993f 0x18843ff86a09943 0x32960b784989947 0x1e8a352c6a51881))) (q (q (w 0x1e3a620c7db0a4a 0x1e92653c65f00b2 0x1ed2654c6890786 0x2d643d14cab91fe) (w 0x1f7429287a48f47 0x1a9c292869e8f4b 0x19c41e1872e8d3f 0x2d6624e8a248e5f)) (q (w 0xaa656c03d0ad1 0xb1e0368073058e 0x2d2a657c4c71421 0x14b40dd4b4b860e) (w 0x2e7e29b8b9e8377 0x1fc25f4c53917d1 0x4444547f183a6 0x2d6e1d48b5a9117)))) (q (q (q (w 0xb7a4a2c5391289 0x55415142df899a 0x2c0e2668b029963 0x28ea0c4c41f0311) (w 0x11643024295852a 0x129622d84a488b3 0x26ea22dc45b094d 0x4cc00d44a791ee)) (q (w 0x18160c08a2a8037 0x90a4ddc18117fd 0x5444543e387c6 0x62628d81889117) (w 0x26ea414c24f1051 0x52c38d49bb8406 0x28ae2688b748e37 0x5ba1b2c29306c9))) (q (q (w 0x2d6a51dc0b3015a 0x16725bac0b7162e 0x32c4f14bff8386 0x32ce24e87c093c7) (w 0x19e265ac41112c1 0x2a43104cb780ae 0x32ee14385069973 0x2e9424884cd05e1)) (q (w 0x32f606586ae85e3 0x32fe39884010d29 0x19aa660c1350c89 0x4b4310412f825e) (w 0x4bc0968cc09987 0x238e06588e29983 0x331635380cb0f61 0x119414d8cb510ed))))))) (q (q (q (q (q (q (w 0x8340b848778a5a 0x331e02b8666996b 0x1b2a664c4cf1305 0x1ce434286a71972) (w 0x7c432f4cb98f42 0x15c32f4ccb8fba 0x28462678a10999b 0x114a667c0570cc5)) (q (w 0x16bc42c822d133a 0x182e267860a933b 0xfaa668c0570da1 0x238a669c37f0a6e) (w 0x1b3434786c30802 0x26a2471c6cf0d6e 0xa141964cd586d6 0x5043234cd78506))) (q (q (w 0x4be660812f0d1e 0x190a660c0570c99 0x216c59f4cd980ae 0x336e06583fd165e) (w 0x337636586210d4d 0x78266fc19b0b39 0x5bc2604ce1975e 0x2216058888499c7)) (q (w 0x33960f081c1058d 0x339e6318c650d71 0x1d4038804502bd 0x53e0a7864e99d3) (w 0x1c624b5c96b03ad 0x22d45a7471982aa 0xca40e488c0969f 0x6ac17681e10926)))) (q (q (q (w 0x21244104493899e 0x33ae01f83289183 0x33b6174853b1469 0x33be11280971451) (w 0x28fa678c0e5094d 0x155c1f84a3f916a 0x115c01f8945180e 0x155e49e8241048a)) (q (w 0x14cc1218261001d 0x13445458a8899e7 0x155e107855699eb 0x106467bc34d064d) (w 0xbac1f983f1076a 0x33cc0d0800e99f3 0x34299855699e7 0x33e60088cf88aaf))) (q (q (w 0x21a615388690539 0x90c120820d02dd 0x3b4071868e99f7 0x16862d0827299fb) (w 0x2eea384c70909b9 0x15cc40d4cff8be2 0x53e0a786729a03 0x6be17484cd035d)) (q (w 0x221e0758ab9110d 0xb62681c0d90cd1 0xb661ea83d30726 0x1d2a1c9c1ab17e5) (w 0x4fc35f4bf39892 0x4fc3654c498e8e 0x2e143a34d058ea6 0x24c2683c7550e96))))) (q (q (q (q (w 0xe1453d4d09840e 0x18cc58a4a7b8422 0xe341498b6e8c67 0x65424d84849a17) (w 0x343e29087589a1b 0x13241964d118ea6 0x342e68583b89a27 0x143a68ac8270d71)) (q (w 0xe4a68bc2110dfe 0x1bfc54d43938a76 0x346e1b6832a9a33 0x2b3268ec4cb1129) (w 0xdb4192407380e6 0x23a60f388e89a3f 0x24c2652c8731949 0x3bc4434d218996))) (q (q (w 0x25428748878752 0x5544484d238126 0x54c0a886429a4b 0x1a5c0a4864e9a4f) (w 0x14ec5b44149985a 0x13241a98bf896d3 0x16c41278c269a53 0x2aae29d8aaa9a57)) (q (w 0x9c2696c0b1128d 0x55c07f4d2f8b82 0x34ce0cb89a09a63 0x2a4269ac0b30251) (w 0x131241cc1971072 0x34e60c68d3789a2 0x209a69dccdf03c9 0x56c5664d3d81e2)))) (q (q (q (w 0x350611c82249a7f 0x4a26a1c2eb064d 0x69c1224d4581de 0x352628c892c9a8f) (w 0xee26a5c0a1022d 0x353e4368d4d86ee 0x354610883830a1d 0x2aea244c2670911)) (q (w 0xee255dc00d01ea 0x2c764818015163a 0xfaa014c0290595 0xa0c1db42cb85ca) (w 0x7cc19442e5850e 0x2dc44381289aa7 0x355e04a88269aab 0x356614e89dd0651))) (q (q (w 0x139a644c2031911 0xfc2230c46108c6 0x8ba6adc2eb1252 0xb2c4ae4d5d8aee) (w 0x25760f784d88597 0xa7255dc2eb1575 0x14dc1bf88ad0e2a 0x10444ac85fc915b)) (q (w 0x219a432c40d10ca 0x2e6c4964d5f854e 0x358619c8a869737 0x19126b1c1470c85) (w 0x192a6b2c143029a 0x358c3344d67815e 0x338e0bf8ce29ac7 0x338a46bc1fb11ad)))))) (q (q (q (q (q (w 0x97447f4ce382e6 0x1a5439d873d0e82 0x35ae1bb89a89ad3 0x35b61cf83a50a19) (w 0x35be07480ed0bc1 0x35c65b083a51259 0xeda6b9c2f50659 0x97446b4d75857e)) (q (w 0x1f443bd829c91af 0x35e604580a09aef 0x5ba6bdc39f1351 0x12ac50f4d7d835a) (w 0x35fe61080fe8957 0x2c9c1dc83bb0706 0x14b422581570242 0x93c5f54d818a72))) (q (q (w 0x193416981971b07 0x195433086590cce 0x79c0f0807b03da 0x358e6b28d629b0b) (w 0x2cfa6b2cd7b1641 0x2cfc3dc46338c66 0xeda6c3c7e70f2e 0xb1415f852b09fe)) (q (w 0x36246b5829c9b13 0x36066c0830b16c2 0x32c03d8d851a65 0x2a2436f860110c6) (w 0x2a3436d816f0bee 0x4a409580af016a 0x14e429a852d0ac6 0x5cc6b64a8d82b2)))) (q (q (q (w 0x2bc05a8d33811e 0x2a3429681231642 0x1bda546cd8107ea 0x48c05780b51b12) (w 0x55c21084250896 0x1ee2091cd81151a 0x9dc39e46f7997a 0x1cec32687410d2a)) (q (w 0x71c10242778e62 0x32ae65587b2951b 0x48c00280b716dd 0x32aa65ec52d164e) (w 0x22646c38d8187a6 0x55c1514d8590fa 0x2daa091c123197a 0x1d1c3ad8b6b893a))) (q (q (w 0x1d5c34b874b0eaa 0x1a3c5b586ce997b 0x2dae36186bf0d9a 0x1fe42dc88a304e1) (w 0x65407d84349b0f 0x17c431a8d809b17 0x362c11785b30b5e 0x1bba6c0c36b073e)) (q (w 0x172c30086e71796 0x8925e5c0a30172 0x2d5c2828d8b969a 0x14d41d48bcb0772) (w 0x26ec0ae4bcb908e 0x158c2308d6b001e 0x14b45938d8d8886 0xfd4091812b1796))))) (q (q (q (q (w 0x28c6c083b89b1f 0xfd44518d871946 0x2dac5e085390a5a 0x14d42968cbd0a6a) (w 0x2dae1fa812b1796 0xb4c4ab80a316dd 0x1b4c3f387970f72 0x2f2c0028d8f16d6)) (q (w 0x2c9c091853507ea 0x362a5b5c12b0a5a 0x1b6c2828b6f8172 0x14e44238d8d1352) (w 0x36046b487269b03 0x1a544b388590c6a 0x1adc398872d0e76 0x14e429a83f516d6))) (q (q (w 0x2dae2968b270246 0x360609d81310c89 0x14b45938b6b1ac9 0x130c23c89a696d7) (w 0x28c4ab4d6588c2 0x191c6b086b89b0f 0x362e35f86cd0d9e 0xf4a6c6c0570cb1)) (q (w 0x56c6634d8f81aa 0x112c1ab8cc69b23 0x1b4c3cb8cc79b22 0x56c6604d918fb2) (w 0x33046c4844a9983 0x1cdc35b872d134e 0x1ffc2f68d8e9983 0x1b2402b865c9b27)))) (q (q (q (w 0x365649983610f1a 0x1d426b2c4211aca 0x1e343e6865d1ac2 0x1d2a32ec9b31aee) (w 0x1ecc32c87b51ac2 0x1d1c0fd88288ea3 0x1f3661c87930caa 0x1f8c33081fb11f9)) (q (w 0x1fe416985b90eaa 0xee405187ff12ae 0x14ac0518aa69053 0x20a41b584ff1b26) (w 0x1f343a885350a5a 0x110c0ad8d8b0cba 0x109421083f50256 0x14d40918b6b1aca))) (q (q (w 0xd9a27fc5630a5a 0x2d841ab43679b12 0x13fc22583670cbb 0x2dac6b284250842) (w 0x158c29685350246 0x1084091852d1b22 0x48c5b58cc116d6 0x43c41341238a72)) (q (w 0x14b409183678862 0x1d461b28c8489ff 0x89406c8b4d02d9 0x1f3628280b7104e) (w 0x48c21889a50706 0x14b42b184610986 0x2bc69948298a6a 0xd941cf8cb10772)))))))))) (q (q (q (q (q (w 0x2604414830b085a 0x14b4091843109fe 0x21642ef8b14815f 0x218a1b2c2d30baa) (w 0x13fe65889811ace 0x2b822efcd8d0d85 0x3c1cf860503fe 0xfd409e8bcb134a)) (q (w 0x1d4423084c3015e 0x14d429685630246 0xd7c6bd842c8ea3 0x31243c448298616) (w 0x1f0409f875491fb 0x2dae09f874a95c3 0x26ea319c0d50c65 0x26945798c49873e))) (q (q (w 0x14b42b184610986 0x31240074c858a6a 0x130c1fa8bcb134a 0x14d4296856308c2) (w 0x19fa5e5c0af0ea2 0x339c3a68c49826e 0x2bc0918c851796 0x48c29688290ea2)) (q (w 0xd944df40af8ea2 0x20a61b28c608ea3 0x359c05b87cd0771 0x1f36091852d0862) (w 0x1d1c12788c918f5 0x272443088fe9193 0x1f045e186c5049e 0x26fe3a687c30f56)))) (q (q (q (w 0x1b3c3ab8a511391 0x29461698751066a 0x2cbc24e824f1445 0x288e52887b50e96) (w 0x17ec0518a031b09 0x93c19a8b2f10a6 0x1ecc3aa87e301aa 0x14b44648a230d9a)) (q (w 0x20a2464c535137e 0x93c09f86cf066a 0x94423484589053 0x23fc0db8193056e) (w 0x18d4484883d090a 0x216431988bb11de 0x272419a849d0bde 0x20a435c87570dba))) (q (q (w 0x2dac361419385a6 0x64c57086cc836f 0x26fc46488fd036e 0x2bc29a83f50f9a) (w 0x13fc36941938246 0x4ac0a9813f0cce 0x1fac3ad83350ea2 0x1f1c3f387970f72)) (q (w 0x10c429a83f50326 0x2be057852d0246 0x55465889810db5 0xcdc0a987508327) (w 0x14e46b38192856f 0xe7c4dd8ae88327 0x1d4419784c3134a 0x1cdc0c986b7027e))))) (q (q (q (q (w 0x1cec15b864d0ac6 0x1ccc398872d0a6a 0x10c4057853907ea 0x14e4393852d0246) (w 0x8041cc4193815e 0x23fc1368726856f 0xd9430d86351212 0x64c39e83350ea2)) (q (w 0x1cc4396873b0e82 0xfd409180af0e66 0x2be29c85350a5a 0x2cfa091c859167d) (w 0x4ac44841938bd6 0xb4c5e98bea86cb 0x19cc09686b888b3 0x4dc334412d8d2e))) (q (q (w 0x32c12a8bea890b 0x1d2a3a8c2d309ff 0x127411447cd951e 0xb4c519875711fe) (w 0x216430185c3167e 0x17ec43e85f90c82 0x93c6554229887a 0x30c436748298e96)) (q (w 0x7fc03d483d8f6a 0x35a4430894e9193 0x26063a0873b0d2a 0x18e2057c2e5015d) (w 0x2a444da809b02d2 0x17cc2e185850aee 0x19e432a836b08a6 0x2c8409581591352)))) (q (q (q (w 0xfd4593869d1ad6 0x93c3c3878b09e2 0x55c428409b8f2e 0x26c3a34169934e) (w 0x30fa04dc78d02d2 0x1616169819709fe 0x2ad24dacbcd0ac9 0x1aa433084530bd6)) (q (w 0x65c3a845858b0a 0x16143aa86970d53 0x5644d4836b1016 0xfd46b58b210256) (w 0x2bc585807b0136 0x228c5f54585964e 0x1d6c37b8c9105a6 0xfd42c287e70f72))) (q (w 0x2bc585807b0136 0xd845e84585844e 0x16140ab81690896 0x2bc585807b0136) (w 0x4dc0af1356 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874275668825586860071),(1,14647012050793696149510),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(13,2535548817783202240660741470543901),(15,11678310537),(16,1630345),(17,91819959640199),(20,8560226109437932339334),(23,309514329630138465305336471574),(24,20771479611373918284407259527203119136),(26,454634856505781752285016908601761049657410),(52,1094498417932353582),(55,936858134638633100),(57,62871743471240591371763759),(59,14362820694),(61,1425454),(65,12359881541468409315402),(67,127242468005662085500534803),(68,8117522258918036971660),(71,873796744135131270),(77,343045006045295792289647333237252408205371),(83,1012654900665982928595003260938),(87,9261360021222312304846),(96,123615100178952994481725446),(97,309519165923789313519502458912),(98,72846193360510444545245341),(100,139104530219195),(104,117570471193471488694116358),(105,122407096840658888262115334),(123,837756402579759239),(125,68010231737543660301172875),(126,131396874534958),(128,8043694749126906568850),(131,14362001441),(132,6511279955996864819152294406127648),(140,7383693401798483610300883088785451),(145,15237492540627860709402),(150,86871888101409),(151,86871888756769),(156,86871888371745),(158,123155906691105),(164,85771571437601),(167,79171347284001),(178,2089335797133173826439968242941962),(179,747805852612901954708832616486),(181,1139544311555875029),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(188,18943669410322359606202808424385077282),(190,14905419600110310195234),(191,873793445264703622),(193,1597612),(196,76473524289237686672859340),(197,1324114368224616454),(199,1982691),(201,11843291631065303212058),(204,1621353597059530792),(215,619041052373507220360624717962),(216,1076485117055426698),(217,1053944578930204810),(219,981871586695659553),(220,282280555275775397087943393298),(221,1130537113307701449),(234,11584825526706122383386),(236,1076457629465960595),(239,9224218816400803995787),(249,1026942225236975816),(250,1071959527396843665),(251,1126033512672960563),(252,9335079445720152137873),(261,9298285015872740491418),(265,8965991420966902775942),(266,133053390676114),(267,1071977121797759181),(268,1393951762278700316422382197580195337890816032),(269,63140865383266934065693321275441217602),(276,39879375439696420898725024313182216224),(277,1135020364116910111),(285,1071959527396786331),(299,8412710713539151020189),(315,5111761502069281994993905250607162),(325,14499591248083033849922),(330,138554707157193),(336,16617114724944771795730637837180223498),(337,87971601817739),(338,12027736550504451858438),(340,72846193301955953479401607),(342,118211392749703),(343,113263121064070),(344,7896143326083057836171),(345,117661570228358),(347,1085464826706780191),(350,29319845736439718850330655),(355,792721505079361670),(356,15637487750),(357,75566497793053148128592011),(359,57491443542417847953778846112267059206),(362,1292566082363932698),(363,12766061180315008196639),(364,470970237928200221631537325737655631298570),(365,1982551),(367,129206509478033),(369,75566756128543770051977386),(370,1761475),(376,5071201635227226074951005039313034),(377,75566497788544600430035082),(378,1053962173263995018),(379,1053962173398212746),(384,139104530063535),(394,111225344855148633803726895),(397,1071952930192834705),(401,1071987017402409165),(427,8412728724089973784721),(434,14429708321),(435,76170591772482038731645087),(438,8892357580805304344770),(441,12470512451469814947858),(451,1089990970954121427),(452,981902380739747986),(453,1089988771796639890),(454,1089990970819895442),(455,1089990970954113170),(457,8781708649257690849419),(458,1053937981860438171),(460,11677589535),(462,8412728728488221728962),(472,113261375897664),(478,968389382498336903),(484,247614909629780805311978291224),(486,1080950781652107311),(487,1126030213669077197),(491,1126033512673812693),(493,8154447287109476278470),(497,619036820284448719183235235996),(517,1134986279256449055),(523,623997346519066714172261376202),(524,9335079443522806939842),(525,9298249009617991966919),(532,9335079443521531822237),(533,1441205211435073561),(536,1135030266232520860),(537,12987016787981636993041),(540,1080977169931051089),(541,1085485721589465289),(551,1089950282311917599),(552,9334975834338937225364),(553,12765561280206010277917),(554,1135041812513874055),(555,1917155),(556,3205006987011381251101328037863466),(557,307042076882487431396084695084),(560,132507124932816),(571,122407096840666035289055259),(573,16108036296),(578,702597278212546588),(580,626473226745220433958550208668),(585,9298240006266692165771),(594,277331515939597768003812868140),(595,75566276427611317466275994),(596,14020088509751939129436),(597,5132068672590077647826769537515724),(599,1135039612953682121),(600,1562802403186180128),(602,968382784556294282),(606,9335178522163913654445),(607,1135039063399416012),(608,623997346519066714172260974762),(609,623994626362167588914137374928),(610,8781704123664878059658),(619,1089984367172116511),(628,123708950945937),(633,4612203982417885093917),(639,37782326473734976247775261),(650,932347939015483531),(655,16040878255),(659,224308023312470),(683,9335146993666778939531),(691,14351864145614343323654),(692,1071974372951539846),(693,113259361861679),(694,14942159963120948469778),(695,15089733908562725388294),(696,15089887040847405711394),(697,3023169),(698,3514655),(699,3547451),(700,309519165923766794971811274812),(701,3350797),(702,3416349),(703,3449113),(704,3547417),(705,12765583798204147130397),(707,3187015),(708,3023135),(712,1135020366399242287),(713,3547423),(714,1013423729169260689),(715,14647165200672710262850),(716,16980492475),(717,1071971074416648327),(718,15302230187),(720,19647258394225192691089440),(723,3547439),(724,139103590383803),(725,9298140884736309698590),(726,526983834202693650),(727,3383611),(728,3416379),(730,1711498158918041660),(731,80273610948675),(737,3547457),(738,35365286459720864111280180),(739,2028448957264014187361744988487686),(740,80273610948709),(741,711649014735487006),(742,80273610948710),(743,15052993570294320398402),(744,1089951383434608754),(745,9335156008563756302530),(746,3383631),(748,3481935),(749,118208171556999),(751,981871589849776207),(752,1080944184179867760),(754,3383639),(756,3579082725450198777888),(757,2842945),(758,2842911),(760,3514715),(762,1139548160987381938),(763,702641815480746012),(766,623994626214566603730171035842),(767,3023201),(768,1053922586415644778),(770,72846562236837976755011757),(771,123709756276893),(773,15772377263),(774,34156139382775536758947882),(775,3416427),(776,32342381650910976496230442),(780,10738720903),(783,76472970792326687528386754),(784,10551803340134145040406),(787,1094503916765667467),(788,79169132552223),(789,132506252337354),(790,1058466873409683663),(791,26296350451642499535708185),(792,1126033512673747122),(793,264946977058590268120166260767),(795,240188176272891670370858786847),(796,11585118278274758623261),(800,3383659),(804,14430126259),(805,133605092409491),(811,14362476560),(814,1013426478418247825),(822,80273610948632),(829,86871082795055),(840,1418702609883955260),(841,1126033512673796309),(845,16980533486),(847,14362574876),(850,11544002588),(852,309517351981630540618521763869),(857,15302287532),(858,118211594543305),(874,16980508885),(875,13356089511),(877,837749804301860922),(879,80273610948672),(880,1071971074416681099),(881,1441187618846146589),(883,927821796849270862),(884,1139533863712153696),(885,14315123807345938333762),(887,981864992377716826),(889,1008886590141939808),(890,34156139261156903793066016),(891,9298140883638609731611),(893,8892402621749313249456),(894,104580864983707037479952410),(895,14161395859),(897,1445717610041507888),(899,16912842876),(900,34155991763778153507848224),(901,14430126227),(903,309514329630174497402702397472),(904,1589806406549372957),(905,1085492866535792785),(906,1094495120404373705),(907,619043469044415206315850285190),(908,716158662750658705),(909,563003285641371677),(910,139103322202320),(911,1094495670428213395),(912,8744783628215627874498),(914,76473782557161118972428500),(919,963872581348958266),(932,1753152),(936,309517351981630540618521722909),(950,4612122915974116933661),(951,75566497644411818020651146),(972,14631485530),(974,1982659),(975,16241754226),(977,1053965472469172313),(978,16107880560),(990,15033794656),(998,119853277724705),(1015,133605361377478),(1016,131951059410991),(1017,12322934001327489499206),(1018,130855776895177),(1019,86871083106351),(1020,3383583),(1021,2629919),(1022,190769629986848),(1023,10551947470165694996502),(1024,1562782060006162458),(1025,157784281055264),(1026,8264979067335235330075),(1027,3383599),(1028,981886980193509403),(1030,8855148803293056737310),(1031,5132068672287698587442025701376194),(1032,1071974922707353735),(1033,1071974922774503559),(1034,8412670175645416308881),(1035,68916594069877852527411339),(1036,129205167055014),(1037,1441214007527989280),(1038,8855419025868775497821),(1039,10738720915),(1040,12987016787981637378080),(1041,123705729663121),(1042,1080977170870698031),(1043,14429708442),(1044,940906974040123966614305194043),(1045,13423141001),(1046,118211527385238),(1047,932357836364963985),(1048,8892357580805304279174),(1049,1085498363825463466),(1050,132506923163821),(1051,1139548161054187691),(1052,2170378777931900061016850704842769),(1053,75566645439072128539639947),(1054,7018307999974621793804271076630587),(1055,851248503589388316),(1056,3121505),(1057,132506252337312),(1058,963850593868234838),(1059,16309215379),(1060,3514721),(1061,2892097),(1062,309514329630138468605683433504),(1063,29319845686888028321480733),(1064,132506252288160),(1065,29319845686869884500394006),(1066,3121473),(1067,16309403867),(1068,3383643),(1069,2892123),(1070,2842939),(1071,2580767),(1072,3121499),(1073,1134987379708313724),(1074,596756016009301575461699682498),(1075,9335079445721964413122),(1076,5132014196578408429393584810639514),(1077,14020088505352482938909),(1078,8412728724089973891266),(1079,1013426478417297472),(1080,878304192523108507),(1081,137453719216323),(1082,1414228693312036890),(1083,9335147001915733975254),(1084,1071953480082890891),(1085,2892119),(1086,3416445),(1087,139105000005820),(1088,1126033512875180210),(1089,120409073901718),(1090,14698602643),(1091,986406526565703814),(1092,102815008735371),(1093,13087531094),(1094,1062978718233223343),(1095,16778911919),(1096,14429716639),(1097,139104530219186),(1098,16980492507),(1099,2892111),(1100,3416411),(1101,1071974922774503625),(1102,16980533480),(1103,117661167575174),(1104,9224362949183415115915),(1105,1134992872366907451),(1106,837755299443515453),(1107,8929061886975671803965),(1108,1103511116020621519),(1109,194068164870176),(1110,73450324183883489157415106),(1111,1071959527463968907),(1112,1139544861244612796),(1113,118211795402899),(1114,11678310534),(1115,16242098279),(1116,837756402579324955),(1117,3481969),(1118,1135030266030686301),(1119,9224444022772263788717),(1120,15827815375332908326944),(1121,1080987070167130256),(1122,94905289007684416478355482),(1123,1441187618040840209),(1124,132503030833198),(1125,15772377295),(1126,5071201634622209731294083287728332),(1127,15033327712),(1128,2398346977998832664602),(1129,68917073721254765286482070),(1130,626473226745148367570164220060),(1131,309519165923766788923356061713),(1132,1071971074416238727),(1133,123617277192009961460531234),(1134,86441553675596823252877329),(1135,9298167940976341516444),(1136,11584825526706189361181),(1137,4868357726708106529163214493966366),(1138,1715904447336824858),(1139,9224444022773874122891),(1140,1071985916481232945),(1141,1008885487811026975),(1142,1008893187614048303),(1143,3481963),(1144,130854568714413),(1145,109411771653779054783848495),(1146,68917073748276362379264157),(1147,137453651910810),(1148,132506252443855),(1149,1080959577744744497),(1150,1008919576832491553),(1151,14020088508102268911676),(1152,1998953),(1153,118211393167510),(1154,4612172457219889520669),(1155,1094495120404332698),(1156,13577366650333239574576),(1157,68916704772862492213305538),(1158,8412728729038447247554),(1159,123709756711120),(1160,702630265642000443),(1161,118211594215559),(1162,114363102478511),(1163,309517654212968340240143351840),(1164,1071953480082743435),(1165,120407194779795),(1166,16242180192),(1167,113811198918822),(1168,16779190479),(1169,837728358858350635),(1170,9224430485583491711115),(1171,9298249016216135565512),(1172,1071971074416271499),(1173,5132068656567198230337482389848096),(1174,134156526584008),(1175,113813011087535),(1176,97868213043334),(1177,8892357587952331268290),(1178,138554707345620),(1179,120407261962379),(1180,133603213492374),(1181,15101173920),(1182,1094503914617913483),(1183,133603213525146),(1184,279807093454708262015361998880),(1185,123705729695889),(1186,134156727894203),(1187,133605361377430),(1188,124805241299082),(1189,309519165813032273038830600224),(1190,995408229403074696),(1191,104576695564619044209549341),(1192,1126020317460406426),(1193,10551929440923711389721),(1194,133605831098555),(1195,27808651491856696322809878),(1196,129207314809039),(1197,34156139369260889183739936),(1198,13577312604388730609711),(1199,1441220604597633053),(1200,75566866831521262576779476),(1201,9224358428539813773471),(1202,13356005721448725102666),(1203,104576031414278396255133725),(1204,16309403835),(1205,91281500151093737711550502),(1206,12765709902292852490266),(1207,130855844044875),(1208,29319845736440270149648410),(1209,76473782534648069174714573),(1210,13577312604388663763017),(1211,120407194837137),(1212,1126033504149856307),(1213,96723363809133160428855328),(1214,76473265980769211464089794),(1215,11843372707404541722672),(1216,343044507442723926747875334920051576225823),(1217,16309403883),(1218,16309379279),(1219,16779141327),(1220,109412398870107956040917039),(1221,37782916796576828725092377),(1222,8458383848191200402402401539301402),(1223,8458383848191200402402953375744026),(1224,134156593766609),(1225,2974049),(1226,5940414605465745891388),(1227,1950127362490499101),(1228,123615100291544634567647238),(1229,9224218816399394660499),(1230,68626466488985379665682959290887020570),(1231,14430126215),(1232,37781330205425513064038426),(1233,981886983818403975),(1234,1049456924771860674),(1235,8412728729037172129949),(1236,968389382431637698),(1237,16779190507),(1238,1094498419207758029),(1239,15906644173),(1240,1878069771875614780),(1241,8412728721890346549405),(1242,16779190318),(1243,129206576603275),(1244,130855775903819),(1245,8892402616800571138193),(1246,139104530301148),(1247,39881586512057762335782971745420148795),(1248,71032804631083553853604034),(1249,94904624852840169098043423),(1250,1855613346994094172),(1251,1089990971021189321),(1252,12765561280205473407007),(1253,16309428459),(1254,986403780672577675),(1255,10671538203),(1256,34155733486838174628306976),(1257,981863889644150815),(1258,309514329630133965006056054801),(1259,1126020867820240923),(1260,238048629981216),(1261,74054491540395679445123098),(1262,15101173963),(1263,1445724207648047164),(1264,927843789497942074),(1265,29319808829438023770046493),(1266,132502896590993),(1267,4612208486017445355549),(1268,9261229409685554659462),(1269,8781614063769106317451),(1270,4827792907501836431191471944196296),(1271,589330188904032767479427727560),(1272,157784281153568),(1273,2398346963154150572054),(1274,309514329630138468605683425297),(1275,118210990096519),(1276,76171182131347190535807180),(1277,1445724207648178236),(1278,9335178535360469106861),(1279,8377254202826782809875593961103402),(1280,8265136760399987286172),(1281,14429634643),(1282,4169432579004432777248),(1283,37783211917454912755327005),(1284,1089990970819895470),(1285,1089990971021230278),(1286,1558361475721682970),(1287,1558363679241240667),(1288,15772115119),(1289,75566276427615165891543194),(1290,8966104026352293486731),(1291,14020088509750865256508),(1292,927843788423381039),(1293,1058449279075721355),(1294,1089990971021205705),(1295,619041959436878880848242917580),(1296,87421711761553),(1298,37782916796570231252451357),(1299,123616834470152191827386402),(1300,1089973375546343570),(1301,70730204191756075540758662),(1302,12987070831177098764368),(1303,1135040162575450333),(1304,138554707419337),(1305,1441220604597854240),(1306,1126020867820175507),(1307,11806479192865622065184),(1308,1139539913106481325),(1309,873792346625597578),(1310,100953238983591281860141130),(1311,842268797897433222),(1312,13023964328122020233296),(1313,1860104854275063899),(1314,10671538209),(1315,1139540462862303419),(1316,11621863147636018077725),(1317,1126033512673722519),(1318,16980467887),(1319,1126033512673747154),(1321,4612208486566060326944),(1322,64985629305801505275248672),(1323,34155991763780352531103776),(1324,8892393620597372199057),(1325,34155733486838174628413472),(1326,123705729720474),(1327,1126031863943119022),(1328,9335178535360200933549),(1329,1126033510123397274),(1330,1094477525466398854),(1331,1071984818379153609),(1332,71939720325195463474405514),(1333,1589821252104241226),(1334,29319845736440270149992480),(1335,71032730812578761746538634),(1336,1013430876330262673),(1337,1126003273486385299),(1338,8892402629995650326701),(1339,94905289007702009469853725),(1340,76472970792326687394119834),(1341,133605831172243),(1342,15973703867),(1343,1071974922707353801),(1344,19647258443765338347929626),(1345,8781704123664878059675),(1346,1094498968963571890),(1347,309519165923712737481087778833),(1348,8781523973630522900614),(1349,13893132463),(1350,131953274781837),(1352,11806208973588706598929),(1353,67707557569739948162424879),(1354,1135039063399309484),(1355,968361341193633816),(1356,619041959141658907628417859738),(1357,8929061896873693036678),(1358,309519165923789295375412863002),(1359,8892357580805304238225),(1360,15772278971),(1361,72544330835984662687989904),(1362,16980467919),(1363,128107534688406),(1364,1008919575893114927),(1365,596758131666370375412440481930),(1366,134706416558269),(1367,1067464173972308107),(1368,8670987648569556943002),(1369,1135039063399170237),(1370,96718677547955175890878481),(1371,1139531115805270173),(1372,87421308977238),(1373,75566792936451978873495691),(1374,1089992620221554834),(1375,1053963823470960778),(1376,128107467563142),(1377,837748699420811295),(1378,1085498367919390921),(1379,132506990534857),(1380,9224444022773874532522),(1381,927843788424085562),(1382,113260302041135),(1383,927828394321231919),(1384,13577312602188029632529),(1385,1008893184392683567),(1386,8264843975289668640829),(1387,10603913246),(1388,14362591262),(1389,7600896314770914394139),(1390,12987070831177165439005),(1391,76170628652456088264343707),(1392,1053965465220816927),(1393,86866720718895),(1394,113260301385775),(1395,927843781712404511),(1396,12483657786),(1397,986391134678106271),(1398,1071982067452338348),(1399,9224218816400468467851),(1400,133055739748507),(1401,11544018974),(1402,1409088),(1403,132502896615594),(1404,129205167063215),(1405,1085464278964977830),(1406,842260551895662656),(1407,9224443996382172651674),(1408,995415378779332754),(1409,129206979256459),(1410,8781487944835316105354),(1411,9664389136),(1412,9298172442926029996188),(1413,16779190447),(1414,113811266068650),(1415,4888650044064862679554720643014801),(1416,927843787483856943),(1417,8265123232005697019962),(1418,12322906976431257542726),(1419,118208708395143),(1420,968361340858089606),(1421,118209446797447),(1422,8412683685344585105555),(1423,16175194339),(1424,9298172442926768193692),(1425,139104530301116),(1426,2957607),(1427,1135028616763613340),(1428,8633787863964255625246),(1429,1085464828720693278),(1430,626473226450018471840713294012),(1431,12987016787981905813536),(1432,1085464827579736094),(1433,1085497266528657584),(1434,10604142622),(1435,7490215850328657715346),(1436,8892357587952868163778),(1437,16241639454),(1438,8043492043707663343646),(1439,12765628834750780792858),(1440,16913186940),(1441,73148055835491684713087176),(1442,13825138766),(1443,76473561164692741804105885),(1444,1085495067505451184),(1445,128657693171867),(1446,14429773959),(1447,783714306764202118),(1448,134704335896755),(1449,9298212923638247186507),(1450,963883576465236046),(1451,675620217716523094),(1452,309519165923789306921090285597),(1453,118210050646150),(1454,8781704141259211874442),(1455,113255536517151),(1456,229),(1457,8929061897423448850567),(1458,12482961466),(1459,4612208486566060097565),(1460,71939757263726204841115802),(1462,619041959399958371103059591372),(1463,14429864071),(1464,309519165923789306371401580573),(1465,87971601817747),(1466,118210050711711),(1467,8781614063216934084742),(1468,1126033512673460307),(1469,702614872478982169),(1470,8781523973631395422346),(1471,8265069165717538734161),(1472,8781677106465160396934),(1473,1099011914976608434),(1474,12765628834200420999194),(1475,13355924648408021327914),(1476,1134960438653182016),(1477,133603280773290),(1478,9335178533709792256157),(1479,846779546095444138),(1480,1859756),(1481,15302230183),(1482,125355869659270),(1483,138554908754131),(1484,9224430507025579237546),(1485,9298249016216135639240),(1486,599234917775169005539369861266),(1487,1099011914909573335),(1488,133605361377415),(1489,9224398960385563271322),(1490,9224462037722743783594),(1491,8043708243427744768027),(1492,8781713157805590405290),(1493,130853696299143),(1494,8154424767462272884882),(1495,1094495120404078731),(1496,87421308977176),(1497,9224218816400804126867),(1498,15033172055),(1499,13825835086),(1500,80273610948723),(1501,129357461045743320324898842),(1502,14630674522),(1503,16242131034),(1504,981870484633411611),(1505,8265123242997524987979),(1506,837748700830187567),(1507,15704416362),(1508,16242262122),(1510,16175194158),(1511,1089984369185931311),(1513,711654509138894875),(1514,6862891406993494630427),(1515,11543904272),(1516,1409126),(1517,837756401773658159),(1518,1053929183887835183),(1519,1094502817254269129),(1520,1094495120404390089),(1521,1094503914685292717),(1522,11806425149670160719904),(1523,197919140020263),(1524,134156727763131),(1525,27808651491857247890653210),(1526,963857191340261423),(1527,619043469929976010495881199750),(1528,123315045737123898500644930),(1529,981870487184056384),(1530,106390084321065885076029457),(1531,981871590655615111),(1532,1071977121797759115),(1533,8892402629996791070865),(1534,8080601748622762098766),(1535,15906668715),(1536,16779141295),(1537,123708950970513),(1538,8412728714191080497297),(1539,75566829861467523177136274),(1540,63145348290970494991996903881989120026),(1541,11585037196439035723823),(1542,1067482319001608397),(1543,8412728724088966873233),(1544,139104530170044),(1545,8707655931444491026493),(1546,132506251952273),(1547,37782510941182860168790047),(1548,76473598080714281529761986),(1549,5387097863744825712671),(1550,1139543212648169648),(1551,1085491220019667089),(1552,113263121064075),(1553,1139544312159625389),(1554,9335079445720555077792),(1555,69292378575947752997978706248991203359),(1556,41543202663665025700566356593236000907),(1557,1139544312159510685),(1558,702640713217089569),(1559,1982678),(1561,9224398960936460058794),(1562,9224444022772263690413),(1563,1126025263786188972),(1564,8855491110951476633678),(1565,1134986279256711215),(1566,1135020365459718191),(1568,15705227370),(1569,16107536496),(1570,9298212975316300472413),(1571,139104060358844),(1572,1008859097451470879),(1573,104576031436796394391986205),(1574,1562817797959811164),(1575,15302271147),(1576,1053929181337477167),(1577,86868264345647),(1578,79171682951215),(1579,9224466536923183890604),(1580,8855491099955487432747),(1581,10551974491763392094230),(1582,1134993977180651599),(1583,1135020366399406204),(1585,6509830175),(1586,86867928686625),(1587,712768),(1588,14631141466),(1589,133054732230734),(1590,16242032718),(1591,9298086840441269624910),(1592,1135024762163830873),(1593,8744693536429454794888),(1594,56081603305559),(1595,6510288983),(1596,1080949679992872993),(1597,940910601039015841510602686524),(1598,1139544311690182828),(1599,5801279234161443803717103689916438),(1600,118211594535112),(1601,9298140900131283918875),(1603,14429634697),(1604,8892267487367984668808),(1605,708167595791243854139286085654),(1606,8117553796212875042955),(1607,8929151952371149709393),(1608,9298212957725321977899),(1609,8929174500610688794774),(1610,118209178157203),(1611,8929192507861567193222),(1612,16107069552),(1613,16242311280),(1614,16912449651),(1615,111225787599529899735777297),(1616,1982488),(1617,86446239585456102966550550),(1618,41543202663664421016295617641596403846),(1619,113259362172975),(1620,1080981565830078553),(1622,8781614063215860342918),(1623,16175161531),(1624,87421711687819),(1625,8634085101539662078048),(1626,873801144060690566),(1627,113251778232337),(1628,86446092146665936258908192),(1629,1126034063570518211),(1630,623994323983066660774645071931),(1631,8043618171438351753274),(1633,10551803339584254976022),(1634,981870487519322139),(1635,5111731788788034726834852946632735),(1636,16309379247),(1637,1080943082251624495),(1638,79171682951199),(1639,1080943082922958879),(1640,1089957978893312017),(1641,1094495670428688586),(1642,968387183005679699),(1643,15973605571),(1644,79170139054104),(1645,279806791223248854758038175773),(1646,86444025976190899132301334),(1647,125356876357803),(1648,73451025178174335816687755),(1649,5111786262684194522481567974113414),(1650,71937580309209434941431942),(1651,10603995169),(1652,67707520536674302524743816),(1653,1071971074416402571),(1654,1058466873409659027),(1655,1089987120783999126),(1656,75566276427611317466275979),(1657,1139536062600921227),(1658,932341339932147846),(1659,932356187030601873),(1660,42041906533665731933978472886006063243),(1661,75565021909394467343908998),(1662,842258351797813276),(1663,104876713198547079537098778),(1664,1661890389269143584),(1665,716157562231423000),(1666,86868264493089),(1667,104580717454789893650120730),(1668,95667579043891),(1669,73148055835488382084071558),(1670,1630433368712503370),(1671,16241188928),(1672,1982528),(1673,132505044336838),(1674,118207835275294),(1675,1126033512673427603),(1676,8929174493463057711238),(1677,72846562308897770688790722),(1678,139104395944111),(1679,596759038434490537482842063042),(1680,1085498913782415494),(1681,1126033512673271955),(1682,118208171581585),(1683,79171347292193),(1684,1085487920612253835),(1685,8458383848189244921429799096246303),(1686,133605361377427),(1687,235299850911776),(1688,557138910998504083376164716682),(1690,10671571079),(1691,8634008573885262643338),(1692,8634008573885262413959),(1693,1071982068190535846),(1694,120410953179295),(1695,8301962663213827072047),(1696,1130506321948532886),(1697,986402681496584331),(1698,120407194779787),(1699,9224214307853374275723),(1700,1094506666148929736),(1701,66498742345054909403119756),(1702,133605092925590),(1703,601707776166416069465973735574),(1704,1126033512673763475),(1705,71939498977779577536504008),(1706,120410952949894),(1707,118211661258899),(1708,589328375773548755368344617154),(1709,75566645367005737670795403),(1710,1950091627960025114),(1711,626466576952150699860255367362),(1712,309519165923708233881460408337),(1713,85771571175457),(1714,41875570517269519211360802294759407773),(1715,133605092483219),(1717,8966086010854541164738),(1718,1094498969097773234),(1719,8855279415932480438384),(1720,131956228137160),(1721,71939720325195463877247114),(1722,118211594559689),(1724,14228807829),(1725,8154429271611320893634),(1726,8670843515787013144710),(1727,539804124187729901333234540690),(1728,702640711069343775),(1729,309512818472836928721450778650),(1730,69291121041790809157195973726378098714),(1731,45640344301230065883283487),(1735,12765561280206010277919),(1737,27808651527885493341773846),(1738,72846082621492610867937438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc2f88cd508a5 0x1e44585807b118a 0x1e5c3c3869d174e 0x11660cb845882d3) (w 0x5a44da824f18a2 0x26c1fa80af164e 0x95422c89b48b0b 0x5a42c287550d2e)) (q (w 0xfd4057809b164e 0x161603189b488b3 0x2c9c0b484590d86 0x11661fa80af0136) (w 0x5a422c85850da5 0x2c9c04d80af07ea 0x1ea0b4c0af1356 0x3654265844b1a7e))) (q (q (w 0x1ea22cc4211aca 0x21440ad8b0b159e 0x2db22d9c78d134e 0x15c327480b88be) (w 0x2bc58548c58d72 0x21f42da8ac49447 0x93c3238ab50b76 0x21d643a898e8b6b)) (q (w 0x131c57180630b69 0x24cc1fa8a2300f6 0x21440ad812b0842 0x1094263880b134e) (w 0x56c2d98c5d015e 0x131c40589a710a2 0x2bc212809b08b2 0x2bc2b2409b82d2)))) (q (q (q (w 0xa44149842c82d3 0xd9e04d836688b3 0x302c243897907a1 0x21642d782d3032e) (w 0x1dd410c45b38c82 0x152422e85b30f82 0x28dc2dc85bb10fa 0x224210cc24f09e2)) (q (w 0x2fc413436786ce 0x19fc0a6865a8b6b 0x288c03d480b9a4e 0x1d1a4bcc367159a) (w 0x8645db48c5918a 0x79c100820300f6 0x10b4185831109d6 0x2bc1fa845707ae))) (q (q (w 0x8664bc809b09aa 0x294606a8cff1b1d 0x16cc547c5b91465 0xdac52886bf0d9a) (w 0x86426589a900f6 0xd9c22c80af07ea 0xe6210cc24f0136 0xc4415b84eb0996)) (q (w 0x115c1eb842d0616 0x2bc10c86c30f0e 0x8664bc809b06ce 0x804275849b0435) (w 0xcbc19883330996 0x18c21f843d00f6 0x2cfc42c85f90c6a 0x1d3435c875501aa))))) (q (q (q (q (w 0x1d3c3a587470e86 0xd9c27883f50432 0x1b1210cc9790136 0x65c5f542b799ce) (w 0xadc57080d505a6 0x93c0b484cb00f6 0xd9c10c88fd07ea 0x339c3a642b78136)) (q (w 0x86415b809b06ce 0xadc0db87aa856f 0x26e1b3809b0432 0x16e42dd85af10e9) (w 0x2bc4d5809a836f 0x8661018c688137 0x363a15bc30b0df5 0xada2d9c0d51002))) (q (q (w 0x161237dc307186a 0xd9c3698797015e 0x93c63d409b8136 0x35fc41343678e8e) (w 0x200605b83bb164e 0x7de11681f70a91 0x2dc413810f024d 0x25e61ae844a90eb)) (q (w 0x112a55ac5fb165d 0xb145198acf8256 0x2dae19981b895c3 0x216442483d1087e) (w 0xe5c51985b90b82 0x152425082d30452 0xcc45b543978a96 0x21241e8843f0722)))) (q (q (q (w 0xe5c31a863d10b2 0x8b2114c2d30452 0x1ffc114857700fa 0x34ac09f85f30b16) (w 0x1f3c367883d01aa 0x6dc138422989e2 0x1b3406a813f072f 0xafc22544a18eaa)) (q (w 0x20041dd89a702ae 0x2d841138d67016e 0x363c1038b788f9f 0x3542bb8859045a) (w 0xd9c35f863f0c6a 0x15dc31a81f686cf 0x3540fbc5f310b2 0xee25b5c6cf107a))) (q (q (w 0x15e45b54a4b9496 0x3540fb8d8e96d7 0x292c1b58b6b0d9a 0x2bc1fa845706ce) (w 0x281a0fbc7cf0136 0x26a4496836b0a22 0xd9e5b08b270d3a 0x1ffa570cae10a55)) (q (w 0xedc05182bf159e 0x21646c7836b0772 0x152431f86350b26 0x269c5708acf8a22) (w 0x1afc06a81b706ce 0x26c05783f50e8e 0x24b21b3c7cf16c2 0x2c9c5e989a913b6)))))) (q (q (q (q (q (w 0x191a4edcb6107ea 0x3540ad86cf15a2 0x16fc0db844b1176 0x14ac5708471058a) (w 0xafc4ca844a836f 0x7bc1374ad1876e 0xb3420b84cf00f6 0x14046c783d10d9e)) (q (w 0x170c42c8ad106d6 0x14442a4863f0c6a 0x2d844d383f5036e 0x112c0958d92836f) (w 0xb14051836b15a3 0x14aa570caa7134a 0x6dc35c8ae1159e 0x7dc1b389db134e))) (q (q (w 0x2d8404d80af07ea 0x313459f41b78f9e 0xafc56841f7893a 0xd9e1dc83b70146) (w 0x140450f84cf0761 0x1021b3c6b906ce 0x2b7c0d2804b0916 0x292c15f86df1306)) (q (w 0x69642383b7133e 0xf4c1b388591389 0x7dc3aa81a506d6 0x2b84295851115ea) (w 0x3542108425134e 0x1d1c3ab86b90d2e 0x1f3c0db824f04aa 0x26c05783f516c2)))) (q (q (q (w 0x69443a8430834b 0x93c06a8396836f 0xfd43a386bf11fa 0x12042368d0483ef) (w 0x17543208b2f162a 0x127419a86351482 0x1284169822911fe 0x1372114c3a9137e)) (q (w 0x1ec4b581ef08d6 0x1b142678195066a 0x105c24b86cb0d9e 0xfd41b585011b1e) (w 0x169c42c88bb1352 0x18d431d8311060e 0xe942a4842d0c7e 0x7dc11484590a22))) (q (q (w 0x2bc04d81a5036e 0x2d84496422987ea 0x69422c822906cf 0x218459f42298136) (w 0x339c597439791fe 0x14442a4863d1092 0x1d5c3a6836707ea 0x6dc0fb84590452)) (q (w 0x8a6057809b034a 0x21642fc8c63165d 0x26a41fa836b1b1e 0x1d3404d875708b2) (w 0x7dc114824f0d72 0x69605781a5036e 0x309a0dbcd5d0c7d 0x2ca436741f78b62))))) (q (q (q (q (w 0x14444ca8b208453 0xfd459383671a92 0x1d2c127809b0f5e 0x56c2ef43b1834a) (w 0x277c137441782ae 0x196429581fb0a22 0x105c2258357058a 0xfd41d88421134e)) (q (w 0x26c3da87870f5e 0xec60d2874b049e 0x180c20bc5c31465 0x1d2c250c43f0917) (w 0x1eac19a83f50f9a 0x6943da87870762 0x133c03d41a58136 0x1b4c09b8d928763))) (q (q (w 0x169e05180b70d1a 0x177e09f84b11391 0x294431dcb1b00f5 0xeec369812b055e) (w 0x81c2d388011642 0x114c2f98577045a 0x26a41b58383073e 0x2c9c35786f71146)) (q (w 0x1d6c3dc822707ea 0x331c36945a7834a 0x1f642d384210f9e 0x1b4a210c1a50f2e) (w 0xcd41b588750c6e 0x10c422c87c71352 0x1e5c3dc83f50842 0x26c0d287eb0eb6)))) (q (q (q (w 0x69609884848137 0x1ed2210ccb30f85 0x1f8a242c787066a 0xb4c4b245a7907a) (w 0x18f62658b0e8c6f 0x1f363c38d930d7d 0xeea3e7c1cb0ab5 0x209c05b80ff1842)) (q (w 0x20f61268d2e8fb3 0x2186065824d17d5 0x23f63c385830d39 0x1d3435181310d89) (w 0xa4450041398272 0x265605c89f692d7 0x2a9c22b821f0a11 0x14ac5b08867137f))) (q (q (w 0x359c3ec49c58a2e 0x1ec0e280729393 0xc4c585826702be 0x5ac21788d50616) (w 0x272428b845706ce 0x89c04d89c512d6 0x26fc2144073815e 0x14ac5b080af00e6)) (q (w 0x2762039c09b0a2e 0x1a3c35c85f3049a 0x5ae5e98d9307a6 0x1b0c12689f10c41) (w 0x2dc0b5874b0d42 0x2a9c22580a30256 0x2d841fa8867058a 0x99a0b5c5170a56))))))) (q (q (q (q (q (q (w 0xd9c0f984c7117e 0x89c0b5896b11aa 0xe7c1b58b610a2e 0x53e0a7874c82d7) (w 0x364c36243139016 0x293403d442f8f56 0x1b3c45fc9d10c43 0x28c6c987cd0d72)) (q (w 0x1d2c45f87b48f9b 0x28c21787cd0f0e 0x1d3462486c4885f 0x2dc21787cd99ce) (w 0x109c2148479154e 0x1cc4d2836b02d6 0x14ac5b080af07ea 0x1842039c09b0a2e))) (q (q (w 0x32c4ce409b832e 0x1ce172807282d7 0x1a3a217cb1100f5 0x4b40d2866b0286) (w 0x24e458b8a64825b 0x17ca308c0b7034b 0xb4c1e888bf932e 0x1cec3a086950e4e)) (q (w 0x1ae24cbc7310e5a 0x47c2a48cfd04ba 0x21642c986350b22 0x164605f83d30be6) (w 0x8644a682c909dd 0x4840ae80f90b22 0x14440d280a30172 0xc4410789450416)))) (q (q (q (w 0x265c5858069086a 0x115c4d4836b0706 0x2c840958b611266 0x2bc1fa80731ad6) (w 0x1ada10ccb270862 0x164639687271302 0x193419cc33911ad 0x1d0434a87270e7a)) (q (w 0x2f9246bc72d0e76 0x2c6c157494590aa 0x235c10581210776 0x8840ee412182b2) (w 0xeec11f826b038a 0x2fdc07c82af0076 0x297c09085910416 0x26a41c183670a06))) (q (q (w 0x1a845b3874a8243 0xd9c28881210f72 0x1cc05783f50256 0x48610c8431164e) (w 0x2c822c8cb611a91 0x2c9c10c85910242 0x2bc4d581218862 0x164630888008433)) (q (w 0x97436789df17c9 0x3e41054611940e 0x18443a046a1835a 0x1a8439886950e4e) (w 0x1cc05783f50b22 0x2c9c21880690256 0x14042478497099e 0x8641b385110a06))))) (q (q (q (q (w 0x7cc21a8b210622 0x26a46bd836b0706 0x2c9c2188b610242 0x77c38b4069815e) (w 0x8661018ae88243 0x298c01d80df02dd 0x245c044319716 0x2864692842e886b)) (q (w 0x288c034807300f6 0x2b7c0898a62885f 0x2d844d3893310a2 0x3c3b74425884a) (w 0x2e4218811104be 0x10b414c820f034a 0x1a4511842f084a 0xa66057845707ae))) (q (q (w 0x19b2212c0df02e5 0x9b4484442f9962 0x1904424861b165e 0x8fa136c3350c26) (w 0x48410980df02de 0x38c212412183be 0x109621087c683bf 0x16463ad8be50fd5)) (q (w 0x184607180df0dcd 0x176a350c94511fd 0x87c553471781b6 0x151428885090a56) (w 0xdac1e888590c6a 0x15161fa89a71496 0x19043f9846d0c6d 0x4fc59785f90baa)))) (q (q (q (w 0xfd439388750d6e 0x1cf4396873b05a6 0x12742a287330e82 0x1d0439e873905a6) (w 0x115c39b872d0e76 0x15160d3816e88db 0x2c6c2188111048a 0x134c4b44801841e)) (q (w 0x11b422b8d511002 0x2bc03980690532 0x1a46a8880088db 0x1cc2368731015e) (w 0x134c0b4446d88ae 0x22320b4c29908da 0x2fa214cc311060e 0x1932236c39f074a))) (q (q (w 0x286402c815712f2 0x1cc3968c0100f6 0x2d844d380af02d2 0x24f40b7480180d2) (w 0x20042188111127e 0x2d844d38847132a 0x4460b48069015e 0x10c64d4850106cd)) (q (w 0x2862280c4c70df5 0x1cc664807b10ea 0x123a034c16900d2 0xc4426385011722) (w 0x35f424b4501860e 0x69421888470172 0xa64183831108b2 0x444236842d0a02)))))) (q (q (q (q (q (w 0x1a603480af02d2 0x4461ae81590895 0x191a0b4c57f0b79 0x1b320d2c68f028e) (w 0x2e4463e4299967a 0x298c01d8b8a8863 0x11b63fd8be488b3 0x1afc3c98501823e)) (q (w 0x1ff41e8457f8e8e 0x141c46a836b048e 0x25ac0a584571af6 0x1c9c28b83f50d2a) (w 0x1cb4398873b05a6 0x2bc03489c50e66 0x87c44945bd80e6 0x10a42958aa708ae))) (q (q (w 0x1cdc03485170b7a 0x2dc50c45bd80e6 0x145c433852b154e 0x26ac1b346fb8e6e) (w 0x145c05786fb12d6 0x16f4664807b00e6 0x30ac57440af80d2 0x1a403985bd015e)) (q (w 0x115c6118b9080e7 0xb9403480730192 0x1ce6c081a480d3 0x1a44d48d7b1685) (w 0x111450e89a8815f 0xf641fa87c506d6 0x31c3bf89671896 0x22dc3db879505a6)))) (q (q (q (w 0x90445341a58fbe 0x14ac556854d04e2 0x2bc41c68aa7012e 0xcbc222839f015e) (w 0xeec1dc829f162a 0x16f63ca87b70efe 0x27941008d0d09d5 0x2cbc19787e90996)) (q (w 0x1bee16983fd087e 0x1ec37d85bd0f89 0x15c03180a30cca 0x176447785f9023e) (w 0x17bc42c85c30b26 0x40c45b81a50be6 0x1edc06381310fbe 0xc244f641a58f2a))) (q (q (w 0x16f61a784eb0652 0x2ba37dc4b90f3d 0x11145188801921a 0x21d63bf87d50f4e) (w 0x1562446cbcf0e45 0x1e7a45bc51d0df6 0x23563bf8991168e 0x1c8a46bc1e100f5)) (q (w 0x25363ca894580c6 0x13fa4b5c2891975 0xb4c0cb84ff8802 0x260609a864e92f3) (w 0x27a41948005157d 0x32c5f549978ac6 0x2cc1598028937f 0x18c35e4029816e))))) (q (q (q (q (w 0x271643888f68567 0x1112159c2b30ebd 0x18bc35349c9921a 0x18be34287390d96) (w 0x276e08f87ff17a9 0x101c3db88950fd9 0x9742a4489587fa 0x27b61fd87b693bf)) (q (w 0x112c43384111439 0x27de3bf87d5088e 0x28061e283c70b9d 0xfec35689770f6d) (w 0x80c4464a23880e 0x11e456284ef0996 0x1f542228867158e 0x22363bf879f0972))) (q (q (w 0x235429987d902b9 0x14744be88b706f2 0x24cc1aa84431352 0x22341a7836106b6) (w 0x1f544fb879f0972 0x3502446cc2f0efe 0x55c41387d916ea 0x15c3688565016e)) (q (w 0xe84223852b09be 0x19946bd837506f2 0xd8449989a90f2a 0x28c43bf87d5069e) (w 0x282226fcc2f111a 0xee40f9839f122a 0x226437e41f3816e 0xee4051811f0b16)))) (q (q (q (w 0x7cc36880c71aa6 0x243409586ad0f6e 0x112c4d984c907ea 0x28c426f8875088a) (w 0x1f7c6178525111a 0x2e6a0f9c77f0faa 0x137e3bf87d510ce 0x137c15383db138d)) (q (w 0xd440ae43db888a 0x28da1edc1f307b6 0x47c39f87f90b72 0x9d237ec0bf01c6) (w 0x71c3cf47d98b72 0x1ec28a81a70082 0x200c46e873f00aa 0x174464687b70dfa))) (q (q (w 0xedc05180b1063e 0xe843f684550772 0x21b4221892d0daa 0x4ac3bf87d50692) (w 0x19943ac81fb0d16 0xc7e0f987e902b6 0x11144d98413138d 0xf6c18f877f0faa)) (q (w 0x35c4436431f8da2 0xc7c223844b0692 0x30bc0f9877f0faa 0xf6e36884d7063f) (w 0xafc02b80710cc9 0x88464383bb055e 0x6fc0e581dd031a 0x1e54368879f038a)))))))) (q (q (q (q (q (q (q (w 0xf6c03d8c2f063e 0x16e43fc8cc287b7 0x82c356895f0e7e 0x22c41ee84130fda) (w 0x2bc4051821f1416 0x26942948aa70582 0x4dc1ed831f0efe 0xa4c3ac86d10d16)) (q (w 0xf6e0f98c2f09be 0x1f9450f84cf1289 0x104421386ad034a 0x14ac517854d0aa6) (w 0x1f5426f829107b6 0x63c18f879503e6 0x113a0d2c7590da2 0xd5c227435d86ba))) (q (q (w 0xd744d4892d0742 0x1e5461781a5088a 0x1dfc3ea86d1063e 0x3c451441a583e6) (w 0xabc04a8027071a 0x24b41d0886d104e 0x7cc3bf87d5105a 0x69405b83b90776)) (q (w 0x2bc409441f3985e 0x2dc1dc81f3088a 0x22420d2c1a5185e 0x31cc3cf41f382b2) (w 0x174218fc3bb0042 0x2e405882c919d2 0x13ac0d2831f016e 0x2c445942c989da)))) (q (q (q (w 0xd760f78758863f 0x843cf81c100e1 0x1e7a1edc77f096a 0x7840f183db033a) (w 0x1fa41ae807b07b7 0x884643444f8592 0x67402381dd00e2 0xeac0dc44df8f3e)) (q (w 0x2dc1dc41b98722 0xe461b583ab0f4e 0x204c2e88929104d 0x323c3f484c9185e) (w 0x17e421f832f0682 0x1f141c883d310b2 0x136a1d5c065034a 0x17e430d843f0606))) (q (q (w 0x2e415643038676 0x33cc5cb83668a2b 0x1ab41fe83d28aa7 0x2fc07a80e30f6e) (w 0x74c51f85d10aa6 0x216428a81a50f8a 0xa9c1dc836b0faa 0x1b4403187950776)) (q (w 0x74c1dc8d190aa7 0x1b4403187950a2a 0x1fb42988cf88dfb 0x6540eb846b1296) (w 0x114175833b0082 0x1ab43db86eb0a4e 0x330c3ff80d11332 0x1c043be87d30faa))))) (q (q (q (q (w 0x1e5402a866500be 0x47c05f87a700c6 0x1f143ac813f0146 0x11bc2414875834a) (w 0x75c3f2849f0fbe 0x1eda241c195035a 0x91c1fc82430a7e 0x170c4248be5087e)) (q (w 0xcec3ac86250c46 0x1f92446c1a50f8a 0x128c24f87ed154a 0xcec241888d09b6) (w 0x33da241c1a50f8a 0xbac4e684a7076a 0x33c35687b70a7e 0x1bac2e785670182))) (q (q (w 0x2fc43a873f0906 0x28c058811f0ba2 0x1fe440386410dfa 0x1c043be87d30faa) (w 0x6943e28759027e 0x16c02f868b09aa 0x1e5428a80550cca 0x3063d386d100c6)) (q (w 0x1d64241c5b91035 0x1d6409f82db0182 0x3060d287c50da2 0x180c253c5c304e9) (w 0x13241a982c88dfb 0x199403182030f2a 0x1b44164c0550f3e 0xb6c3d380c10fd2)))) (q (q (q (w 0x1e9e05885d08183 0x1e9a43ac0b7185d 0x223661787a78172 0x87c10e8cef0771) (w 0x223411248b1985e 0xeec18f8830911b 0x132c0ff84b909d6 0x11ee553847a9063)) (q (w 0x1ab445387fd0b05 0x1dfc3ea829d08a2 0x1f1434581510f3e 0x114639f8759034a) (w 0xf6c13a81fb0cc9 0xcd458a85dd0b86 0x114441682a70f2a 0xa7c1b580950116))) (q (q (w 0x5441dd86d50772 0x1d640d287c50d16 0x1edc52687e50fd2 0x63441885650a62) (w 0x88461787d50f3e 0x254045811687b7 0xfd444a83b90d5a 0x17041a08849087e)) (q (w 0x7f40e382750cca 0x1a2c0a883db03ce 0x1fa43ac81a50f8a 0x6341108c2f1062) (w 0x45a1edc7d50f3e 0x177c1fa855f039e 0x336c16986d10d5a 0x1f9419a87b7104e)))))) (q (q (q (q (q (w 0x1e5444280950116 0x158c26883b9099e 0x30bc41887e907b6 0x22340c6822102da) (w 0x1e7c3bf87d51162 0x6943e2868b02a2 0x1eda045c73f0eb2 0x1e5444287e919b6)) (q (w 0x6943e284d11a42 0x13ac23d41cf985e 0x10fc2a7832f0a56 0x1f940e788950aca) (w 0x7340e28151149a 0x21243cf82650d5a 0x1a2c123842b0b82 0x30bc3ac81a50f8a))) (q (q (w 0x634110821d02da 0x22e045873f0efe 0x33bc0e7c3b9185d 0x22e045888d043e) (w 0xcd449581e7171d 0x2bdc3f4891f0f2a 0x984299823f043a 0x5443cf808b0336)) (q (w 0x1d640d287c50d16 0x88441683628117 0x137c0ee81d1061a 0x79c0fd8665008e) (w 0x132c3f483351256 0x6943e2868b02a2 0x1e7c045819d0eb2 0x323c084430d8f2a)))) (q (q (q (w 0x7fc0fe82750fd2 0x1a2c0a8879f03ce 0x4263ac81a50f8a 0x30ba1b1c8790f3d) (w 0x22c0848363061a 0x1b541c64109911e 0x30bc0ff82210772 0x158c3cf81e103ca)) (q (w 0x67400681090a62 0x1992084c79f0116 0x35540af8cd100da 0x30bc0d287951a16) (w 0x30bc1108c8709a2 0x9940e588f103ba 0x340ce8109038a 0x22e3cf808b000a))) (q (q (w 0x27c08580670085 0xbfc50085c50af6 0x21f4424854b087e 0x294c2dd85c10afa) (w 0x101c4af83c7078a 0x1df43e9825d0e36 0x1d640d287c502a2 0x1fa426888328087)) (q (w 0x19e0328341191e 0x19c33281fd09bd 0x30bc0d287c5065e 0x45a04fc79f033a) (w 0xdd40ee80a1038a 0x341dd83b70442 0x426072804b033a 0x42415782930835))))) (q (q (q (q (w 0x1edc072804105d6 0x1f5421f83f507f6 0x1d640d287c502a2 0x10c356804b000a) (w 0x1fb4016819d185e 0x1e7c34581b50116 0x91c5c74043813e 0x28cc13881e70e7e)) (q (w 0x10c30185c304ea 0x6943e2868b02a2 0x67404587ed0eb2 0x2942b740438f3e) (w 0x1fa4647897e8097 0x79c0ff81fd04ea 0x20645c7891f0fca 0x1a2c0a8879f0336))) (q (q (w 0x1fb43ac81a50f8a 0x223204fc18d0116 0x4262e8818d042a 0x66c04f81c503b9) (w 0x1e7c2e8818d0212 0x27b447f40438086 0x1fa43f2887d110a 0x132c26785bb185e)) (q (w 0x1f1412388f10856 0x1a2c3cf8759034a 0x27e021808b0fda 0x1e5444289ed165d) (w 0x42661781a50f8a 0x24243db88cb0fc9 0x7f4332806717ea 0x42426881e103ce)))) (q (q (q (w 0x1f1434581510f3e 0x22c3f68759034a 0x21242df88bb0086 0x2e3c39f40678b82) (w 0x19c13a8a3303ce 0x5443cf8af70fd2 0x1d640d287c50d16 0x19e04f808b0fda)) (q (w 0x1b4406a88850f6d 0x8bc05f8c2f104e 0x93c51985b90b5e 0x19c0ca819b0e7e) (w 0x1e7c04587ed0086 0x6943e2868b02a2 0x39c5d140438eb2 0x22e021894c80cf))) (q (q (w 0x1f1404fc1510d15 0x1b42084c759034a 0xf14060410b90ea 0x1c8c0d287c5078e) (w 0x1bf422040c18086 0x7862538758832b 0x1e42e342158212 0x5a405e40798736)) (q (w 0x1df43e980791036 0xb405187590e02 0x180c21e805f0f4e 0x1c8c1ae80c1042a) (w 0x46c617868b0086 0x4240d287c50216 0x1e4401811e80f3 0x3040ca833d0676))))))) (q (q (q (q (q (q (w 0x1d640d287c506ba 0x1a2c08d81090146 0x1e608580430e46 0x1c8c03c82c90fd1) (w 0x1e6617810b0086 0x180a084c2750eb1 0x6943e2844103c2 0x79c2278c2e8217)) (q (w 0x7b433283530992 0x5a63ac80430e46 0x10c391810b09ae 0x170c0b482748217) (w 0x6943e2843d0c06 0x325a0cac08b0eb2 0x13242af85331026 0x27fc23781d683c3))) (q (q (w 0x356c55587e5032e 0x63c40380430e46 0x132453e873f0fbe 0x1c6848c0a842b) (w 0x85429d8b9d0fca 0x1edc53e873f049e 0x1d640d287c507f6 0x132403c80430e46)) (q (w 0x78210ac5af07ea 0x30bc03c80430df6 0xb2625c8a7483c3 0x14aa17fc4c90f3e) (w 0xbfc0f0430d8aaa 0x16e41fa82150fda 0x22c085832f0212 0x22c0b486d1032a)))) (q (q (q (w 0x5a4060408b8da2 0x135c045c08b0d16 0x30602187230da2 0x2fc35688bf07a5) (w 0x1d64448812902aa 0x6943e283fb00f2 0x19942da83aa8213 0xdd43db83fb0212)) (q (w 0x1f1461783b9063e 0x3041c88079034a 0x1bfc69e838c8213 0x30bc1dd83b91926) (w 0x30403c80430212 0x176c6798cfa8213 0x12e4130855f15e2 0x324c11285330d66))) (q (q (w 0x30bc1dd83b90dae 0x1e4021877f0faa 0x30408487ed0217 0x180c2e188c68213) (w 0x42e08580c082d3 0x1c6c35680db104d 0x30bc1dd83b91926 0x6943e2810b0fda)) (q (w 0x30403c80430eb2 0x2d6c61740c18212 0x16e41dc8c930aa6 0x30bc28a83bb1036) (w 0x1d64021872300f2 0x116a084c0c10fd2 0x1b4423f83c51446 0x18c18a8441179e))))) (q (q (q (q (w 0x22ec42481d70fe6 0x11ac0da88070baa 0x16e42df85c108e6 0x206c4e88a050f3e) (w 0x1d643be83bb053e 0xcd43ef872306ba 0x1fa43e281090f2a 0x1e40608c2f0d16)) (q (w 0x1d6404f81a50086 0x2492021c1a50f8a 0x2e9203cc0ed0a7a 0xfec1e8409f87c6) (w 0x83404682448183 0x42e2b18d3a8213 0x301c135811307e1 0x298c10784570aae))) (q (q (w 0x8ec09441138a72 0x6960358368832b 0xcac19384cd1695 0x264c31b41e18886) (w 0x354063883e841b 0x8ee2f683d8842b 0x2dda17fc8350869 0x27ba0d9c1b3000a)) (q (w 0x13ac5a484b708f2 0x265a1aec4c9183a 0x14a42ad85610a5e 0xd761ae847909c6) (w 0x1021b1c2610485 0xbac494839199d6 0xeae29685068737 0x11221edc4111199)))) (q (q (q (w 0x1c921f1c15906ae 0xb943b1441b8a5a 0x11464d2852a889f 0xe1a25bc8511849) (w 0x147429543879686 0x4400a801689af 0x13b623c84ec89bf 0x2d1c2b1851d1375)) (q (w 0x15822a7c4b9171a 0x14845ec45539322 0x12e42abc79f0aab 0x15ee264889d09ce) (w 0x2f6444985210f3d 0x12e42becb910d66 0x15f22e3c4c908c2 0x27aa2bec4c908c2))) (q (q (w 0x1022e8c929104e 0x147414e82e11252 0x22c29087f68bdb 0x80c2f68b47025e) (w 0x2c8c0ff807b038e 0x5fc2e884eb037a 0x11e42e3857d0592 0x22e26484610af6)) (q (w 0xd72097c5290ab5 0x4bc29886ff0e16 0xb242bd81ff0116 0x13242e384eb0afa) (w 0x22c4098c2e8117 0x13242be82c91646 0xa14193408b8b8e 0x344a045c08b0506)))))) (q (q (q (q (q (w 0x343a097c2850506 0x10fc39385f9133a 0x1a5c3a68261042a 0x1ae457a87530e96) (w 0x71e123813d0a86 0x1ccc0b585210f89 0x1ba43d587bf0d46 0x16e42e08849087e)) (q (w 0x91c09e81c704e2 0x212421f891c82d7 0x9c468841c78b82 0x5ac29681c7042b) (w 0x2d841b6897d0a3a 0x4f41a2834b065e 0x22c0978353069e 0x1384186416b848e))) (q (q (w 0x2bd42f487bc8593 0x91c197816b04ca 0xd3c1a9813d0592 0x1b8c351416b8116) (w 0x2292164c74d0e66 0xc3668888a70a42 0x8521aec5210e71 0x2c8c29981c7061a)) (q (w 0xcbc0c084b9165a 0xd4c1a7813d0696 0x16a461b41c7825e 0x1b8c57442158a66) (w 0x10fc30185c3042a 0x71c57a87bd0d4a 0xd4c1a7813d065e 0x10a428e8552838f)))) (q (q (q (w 0x71c5b0834b06da 0x5ae045812f02d6 0x71e65189db0e61 0x24c210ac4651831) (w 0x28c103851515ee 0x16bc651822d185e 0x2fca186cbc10ff2 0xc32164c2c904e2)) (q (w 0x1b0a186c1bf048e 0xc3434786c507fa 0x99458982c90b72 0x15644de85330aae) (w 0xd141a5899112fa 0x91c1a9834f027a 0xfd409782150aa6 0x4be045816b16c2))) (q (q (w 0x8845a38163024d 0x35ca0b5c1e315da 0x132445a8027000a 0x1c0598a288593) (w 0x15a418f8b18861b 0x32b409244e185ea 0x2a6c5a380b702c6 0xc34270800d001e)) (q (w 0xdb40b584c90592 0xd2c1a783530992 0x14c42978533068a 0x13944c88b610a5a) (w 0x14b43ce89210a56 0x1e7410a416b9242 0x4bc490852d02d6 0xc1450f408b8116))))) (q (q (q (q (w 0x11e420c416b891e 0x31aa10ac52b0ab2 0x2ba164c78f0a5a 0x212421e8b55042a) (w 0x219c3c482710b82 0x27f42ac824707ea 0x19e434e81430592 0x1d7c2958479168e)) (q (w 0x2be5db84b90f1a 0x1d1c057851718d9 0x67c18d40af8116 0xb265a28784842b) (w 0x12f2182c13712a5 0x4c434e431b84c2 0xd2e123825f04e2 0x12f61a984c909d5))) (q (q (w 0xfca270c53914c5 0xfec21e455385d2 0x15ee0e48af88aaf 0x21b22bec341087d) (w 0x16a6222855d0a3a 0x327a2e3c3fd07a9 0xe5411f45d183f6 0x348c5d643958482)) (q (w 0x90629c82410a1e 0xe7c1ef80950711 0x199612f8aec8bdb 0xefe1df83c10b9d) (w 0xfba2e3c0cb0b8d 0x1112345c3eb166e 0x4c437146a59002 0x1b8e5c58c9a8d5b)))) (q (q (q (w 0x310a374c7d119be 0x1e92374c6e904c2 0x253c3da8c9b150a 0x133c28f87930fc6) (w 0x16e442c88f109a2 0x35bc367813112be 0x1ba43f5818d0466 0x310c12f86ab0eae)) (q (w 0x1bee2678ba88dd3 0x6fc374893f1935 0x66c37146e99886 0x326a371cc430dd2) (w 0x351a371c6e31272 0x2b405985e11ade 0x4dc4f946e98dc6 0x9143678247017e))) (q (q (w 0x87c05186e9047e 0x1d5c621819b0dc6 0x1f4408546e98d12 0x42e37486e30442) (w 0x1b8e05880b90bc1 0x1ba63da80d50e79 0xbd237ec1ef03ad 0x1dd2380c5310a5e)) (q (w 0x120613e82810902 0xf62385c5210085 0x15cc18a471b86d6 0xbb40d58b988ae7) (w 0x1c961748c288e47 0x2f9239fc08d1335 0x133c47445738ae6 0x1d8e0d68aee8eb3))))))))) (q (q (q (q (q (q (q (q (w 0x1df61f888df07e5 0x285a3bfc1ff0d65 0x24223cac27310aa 0x1b54436479f83de) (w 0x108c299831a8f4f 0x108e4d48c2e8637 0x1d343e1842512b9 0x1f1665487c28f6f)) (q (w 0x27a3e8c3a10719 0x6840e8409f835a 0x31b43858c528fa7 0x1f7e2d586c48fab) (w 0x1b4c36181ef0f29 0x1f9636786c50d72 0x1f0a3f4cad50e99 0x22f23f6c43916fe))) (q (q (w 0xb1a409c0f501c6 0x1bea023c005008e 0x14943cd42c78352 0x1e2435486a28df7) (w 0x1ccc3d587c10f8e 0x2d8460746a9917a 0x20c60fe807a8f37 0x3544a987f9151d)) (q (w 0x14943a986851067 0x20fe2d78a8e906b 0x20d629288350d95 0x21b4266859b1381) (w 0xfc08981248b37 0x2dc5818b7c8227 0x32b242ac4d11516 0x13446564875800a)))) (q (q (q (w 0x2464035892890f3 0x20d43f0406b89a2 0xcaa41ac5250f32 0x13dc50b488d8dae) (w 0x2256051885289ef 0x313c453c52909dd 0x14e42848b8b0386 0x71445348b1841e)) (q (w 0x14e428488b1039a 0x18c44998bb7041e 0x1e341078539163e 0x1e364b484c90ebe) (w 0x138412083df00d1 0x255413084b9148e 0x90610785390c62 0x5fc2928b6f0f09))) (q (q (w 0x1d7c3c78d1708b2 0x14e4585820f163e 0x294a453c9690992 0x229c123825f18de) (w 0x9043cb867902a2 0x13243a3878d0f12 0x25a458f85090a22 0x13245db820f0a72)) (q (w 0x9449c424192d2 0x6fc39f478d804e 0x2e4444048a78212 0x14e449f81bf0b3a) (w 0xa1c4aa4881841e 0x1cfc458c16f02e6 0x1b1239fc5391716 0x1f9635c87e518ca))))) (q (q (q (q (w 0x24445381b112a9 0x42600685390212 0x29920d8c88109c1 0x4240d88d230a3e) (w 0x1e12084c539000e 0x4c408f80ab096a 0x167c07880030d7e 0x1bf40b387870066)) (q (w 0x1a743fc8807131a 0x97c2dc85bb0f2e 0x2e4413781b51846 0x1d1c5c581ef048e) (w 0x12343ae86e50f26 0x1400c847d1542 0x1ec45a84570dae 0x14e411382890a3e))) (q (q (w 0x8940c289690482 0xe0d880bf041e 0x199c32283c30ed9 0x6632d864f0c86) (w 0x2fb400c805515ad 0xc9c40a886d0fe2 0x3c424b84d30033 0x7341dd8c0707ce)) (q (w 0x42411a826104be 0x255414386310362 0x1194004878d00f6 0xce10785390a12) (w 0xf9c0788a470031 0x18c460385ed01ce 0x14242328955050e 0x14543c6820f0a72)))) (q (q (q (w 0x2e2c5f18bff09a6 0x25a408480090066 0x14e428484650362 0x1afa019c07b041e) (w 0xcc53240ab940e 0x1e5a019c0030482 0x98407687870156 0x2e543088bfd0d3a)) (q (w 0x134407e8b8b02da 0xcc0e981db031a 0xa1c1b5851108ca 0x6c400189550a12) (w 0x4241078539044a 0x16e41a5400392d2 0x1afc098811f0ff2 0x82c05f87470d3a))) (q (q (w 0x14e4130820f04be 0x2fdc1f380188067 0x14e4318878d0172 0x115c4aa8287041e) (w 0x1f9442988ea8033 0xcbc40a886d1026 0x3d401e83b5064e 0x4b400c817f0176)) (q (w 0x142431882870a22 0x133403d845712aa 0x28c084803309a2 0x82c05f8181048e) (w 0x14e4130820f04be 0x2cc05b8bee8067 0x82c01980ed01e2 0x83c29c826104be)))))) (q (q (q (q (q (w 0x1e408940338212 0x24fc458893f041e 0x3b40788bee8157 0x14e405980b70156) (w 0xc0198109041e 0x15fa055c24112d2 0x147c22b807b1542 0x38c135812d0192)) (q (w 0x90401982470146 0xc05f89690156 0x4dc280807a81fb 0x172c373866d09a2) (w 0x2fc07e86df0bc2 0x28c4b481090482 0x2ae05582470006 0x115c28484650b39))) (q (q (w 0x2ac49f88b1127a 0x90400180330212 0x2ae29c820f12d2 0x115c28484650011) (w 0x83c29c8bb7099a 0x44e26882c881fb 0x90401980fd0155 0x25a2019c00312d2)) (q (w 0x116439f80b90226 0x2ae00180330a72 0x3f61ca8aa1176d 0x6422b80e7180d) (w 0x2e4084820f0a72 0x200c18240198166 0x19e43c281ef026e 0x643c987470d7e)))) (q (q (q (w 0x6045f181c31646 0x2cc055807b01fa 0x2e2c05f873f0172 0xc01984e108b2) (w 0x14e4107824112d2 0xf6a00ccc2f0007 0xce2b184110b52 0x29e2055c0f11a69)) (q (w 0xa7207ec29306ea 0x132468f4113932a 0x59e2318bfe8263 0x6161c2837f0175) (w 0xe4a0dac4571509 0x14e422c41db899e 0x9be28b83aa846b 0x1d8a164c53b0aa5))) (q (q (w 0x14fc4b143058a7a 0x62614b81888697 0x2ec21c9c0d70e31 0x67457b43959a06) (w 0xb8e26382e28757 0x12d21edc2350e7d 0x117c43b43e785ca 0x117e0038a3e88b3)) (q (w 0x2d6a165c8a10595 0x14e40904463800a 0x123620087508243 0xe6a25ac2931ae1) (w 0x14fc033439b89a2 0xb1e2bd82c680cf 0x130a07ec29b01f9 0x2d8451744c388c2))))) (q (q (q (q (w 0x140643f8b2c89c3 0x35222a9c11b18fd 0x1c5a7457b8526 0xa0e14188688aff) (w 0x12aa2cfc2931af5 0x60c21a44ab8a5e 0x10d62688a688307 0xbfa2d4c4cd0e49)) (q (w 0x2d8449342ff898e 0x18465b08b9a8bdb 0x27a36bc2e51001 0x2c2cd409f9436) (w 0xb6622e82d88b37 0x300a2dec4c90b79 0x14ec17146e582b2 0x1c6629f8aba85c7))) (q (q (w 0x6ba14dc29b0af5 0xa3c2cf41af8a76 0x12ae26384aa851f 0x21e22bdc0110b51) (w 0x2c464a459f800a 0x1c960fe8ce48b53 0xbd204fc305013d 0x3d46a343058612)) (q (w 0x1fd439083288613 0x1cfe36b84448e43 0x142a3a8c83516c9 0xfec33e4763843e) (w 0x110421f83c318e2 0x2dc6a6476d8752 0x5ac62784ea8f0b 0x1ea0b5cac9095a)))) (q (q (q (w 0x213432c41f583ea 0x12b6326864f0cce 0x1adc369884d0d71 0x3545c247e58d86) (w 0x156653085589003 0x1aca401cb530f71 0x224c60889bd039a 0x5ae0b584aa90d3)) (q (w 0x1e24255cad300f5 0x30440e689bc90ef 0x196c21c84ac839b 0x1b3c0fd86468873) (w 0x1f963f284ad8d72 0x1d0243cc3fb0f2d 0x2206451869504ba 0x1d2a43cc8790f0d))) (q (q (w 0x357c1db48a39712 0x1862458c3a9089e 0x2af41f948b382aa 0x93c48b48b787e2) (w 0x23361758cf0917f 0x3ae07780eb0dbd 0x196a46ac99502fd 0x524351874d028e)) (q (w 0x1d5c19a8746828f 0x23761778a148293 0x143a46fc3350e79 0xfbc047808d02e6) (w 0xdfc4cf82ef0772 0xccc5f8408f99a6 0x19aa474c43d0882 0xa9c68d48eb816e))))))) (q (q (q (q (q (q (w 0x6dc2a548f18992 0x24ec598815c836f 0x152e35e86c91366 0xa742228d6d0e15) (w 0x1b2c35e86c90a96 0x16bc605454b88ae 0x9cc03d82070b72 0x13ac0f38b2b0a96)) (q (w 0x210c09585630d9a 0x1b4c29c86b7049e 0x1ae459a86d10a5a 0x138c26184448a97) (w 0xe7c3248d6c89c7 0x16f457984450c0a 0x1b44296854b09c6 0x1af436489c9166a))) (q (q (w 0x1112271c4570ac6 0xa4c56385fd0aa2 0x1af436484e30522 0x139c2a884c289c7) (w 0x1a9456c44e78ac6 0x138c22284e708f2 0x1502271c6bd0d92 0x13244b744e780d2)) (q (w 0x1b4c34788e309fe 0x243443389a70d86 0x1b340cb86bd0d92 0x206c68a44ff8d6e) (w 0xb341e885f30b86 0xc9c0f0836b0d86 0x1ec1fa83b70fde 0x4ac26486cf09a2)))) (q (q (q (w 0xc27f41e18896 0x133403d81e1054e 0x242a0f0c31909a2 0x784194832b060e) (w 0x78635e86c910da 0x2d9c35c4307896a 0x112c288812b096b 0x2f845ef868f0a56)) (q (w 0x104448684130da6 0x1af4364830700d2 0x1ca183cad907ea 0x1b5a039c12b1806) (w 0x272c59d44ff9086 0x12d628884b48a97 0x12d44b081e100d1 0x152c22b84e307ae))) (q (q (w 0x24341fa812b0886 0x269c34788670da6 0x78659d86c90d7a 0x1b240f084ff15b1) (w 0x108a0f0cb3b060e 0xa5c1a18291070e 0x157c222852d0a62 0x174a1a1c1c50392)) (q (w 0x30ba162c181058a 0x135c0c0829d143a 0x14c42b08343058a 0x7242af84450a5a) (w 0x157c296879d038a 0x1dca162c1c50392 0x282c62343438a42 0x6043ce88670582))))) (q (q (q (q (w 0x7140e48b23083e 0x311a211c2c50822 0x259a221c1c9038a 0x1d4c36582750bd6) (w 0x12d63858c6d0d4e 0x124426787d500f5 0x12d45e44491831e 0x2efc21383f50922)) (q (w 0x76437f44918822 0xa42b283b91a16 0x112c095849103f2 0x219c15f82a70556) (w 0x110c1d4844f1416 0x2c8c211852b0a9a 0x7140e4818103ce 0xb14208841f037a))) (q (q (w 0x31c5e986948053 0x1da0decbc10e62 0x65c3c841d98a46 0xb16292807683f3) (w 0x73a211c0a313e5 0x87c53985590fa2 0x9842af81c3047e 0x235440744438a66)) (q (w 0x110c43980f50066 0xc6c0c0851d0aca 0x29cc25c8a390ab2 0x14cc2af81c30486) (w 0x22c4617403384c2 0x107c1c681810887 0x14cc0e1826114e6 0x110a248c0330822)))) (q (q (q (w 0xcc208845f0fa2 0x12442ad888f0302 0x62221c53304c2 0x110c45387d11162) (w 0x9840c084910ab6 0x14cc18c80330822 0x63c04f82f08887 0xc6c29984b30346)) (q (w 0x27e019841104c2 0x98401b80290fa5 0x14c01481d085e3 0x87c17880f91046) (w 0x2ecc0cd823f0486 0xc6c299856509a6 0xcc208842704c2 0x73a029c443013e))) (q (q (w 0x159426981dd0446 0x107c539838d047e 0x110c02981c90386 0x9840198411013e) (w 0x24cc59940538a66 0xa43ce841f10ce 0x60401980530972 0x2e2c0e18b228067)) (q (w 0x2e2a019c2610066 0x28c2029c1cb0382 0x50c321409f89e2 0x2cfc2f9864f13b2) (w 0x193c12e84010196 0x7062668b6881f3 0x2c520e1cb610861 0x52c33941c9912e)))))) (q (q (q (q (q (w 0x1a8a0a5c6690cfe 0x32413341cb8286 0x4a20e7c1cd1822 0x7340e141d19252) (w 0x1b2c088865e8387 0x1f72178c06300b2 0x25643ed84af0d42 0x103c432431b8fc2)) (q (w 0x112c095831a8887 0x243420683f510da 0x1f8412e87cb0ee6 0x103620986a70822) (w 0x243420682f10f1d 0x228a178c7cb0ee6 0x1f32206c5370a5a 0x18b222fc12b0c32))) (q (q (w 0x7041bd80f704ae 0x3541ec40f78526 0x1f8412e86a68923 0x12d62688baa8967) (w 0xbd200cc3190031 0x1419484eb0976 0x56430c44d78992 0x13fe5b0800889c7)) (q (w 0x6340028019160a 0x20d403b451d89a2 0x15363a880768a97 0x1c4c09e854b17b5) (w 0xc43f0454b89d6 0x1dc43e487bf0e72 0x1e9462085250aa3 0x2d744cb455b80ee)))) (q (q (q (w 0x1d422afc0050ac6 0x21b422585618256 0x2c23285170a32 0x1584224446580ee) (w 0x115c283841b0abe 0xe2423280770b36 0x1126005886d000e 0xd9c315898505e9)) (q (w 0x142248293052e 0x1fec3ff42f588ca 0x4dc41944499466 0x1b2422c87af0e0e) (w 0xbd40c087370d06 0x2d8a17ac0770e92 0xbd46174459800e 0x18646988d3485eb))) (q (q (w 0x1454003800505ea 0x79c25a88fa85eb 0x110e22188f888cb 0x223c03d88390e71) (w 0x310429b865f114a 0x119416d85250d3e 0x232c05f8b610886 0x186469a84e302ae)) (q (w 0xbd403b87490016 0x18ba221c5150032 0x15432f84e9114a 0x1ce4447807b032e) (w 0x149456c8c410a6e 0x1d24221807705b6 0x145400c82f51196 0x118400582a885eb))))) (q (q (q (q (w 0x1a4a154c4c9042e 0x1dc15482db0a6e 0xca417484570032 0x93c0bc42a98992) (w 0x1ce43b886f90fc2 0x135c0f385251882 0x13c434d89830012 0x11841958027061a)) (q (w 0x6403b87490992 0x26154851d00f6 0x1a6c4c183050a95 0x11844468a29044a) (w 0x1ec00c8005000e 0x2415482f50a3a 0x145426488d90652 0x170c4638b06800f))) (q (q (w 0x1d2400383530c06 0x147403d801900ee 0x2617a851508be 0x24154cc770881) (w 0x1dc003832f176a 0xbd428a845f0032 0x145463a8076800f 0xc1618c80028013)) (q (w 0x1e62186c515185d 0x1f842ad855712b2 0x10f419783f5039a 0x2f6400488490882) (w 0x1dc40d85250b82 0x1c17a80190f4a 0x79c6094007861a 0x1a004c27504e2)))) (q (q (q (w 0x145428e40078a2a 0x1efc28a86fa8033 0x6403d82f5000e 0x1c28a8748800f) (w 0x1d5a003c2f508be 0x663a6864f0866 0xef20e6c0051a71 0x156413342f58172)) (q (w 0x2540d842678aba 0xc361078955180e 0x13341768ceb0929 0x24404682c8877b) (w 0x66c0ff8afa811b 0x1241c84433831a 0xe521c8c92905c2 0x8d4440439582a2))) (q (q (w 0x2cc2fb4235848e 0x212c4104443815a 0xb1c260445f9036 0x1b3c54386b8858f) (w 0x119642b804288c3 0x1fb20c9c19312bd 0x1b8224ac32f088a 0x1d8c1dc44b5868a)) (q (w 0x130614e83770a32 0xd6c26bc3771901 0xa4c26b435b9266 0x138e6ba8c8089af) (w 0x4a228ec3fb0f7d 0x2a1c321454b81b2 0x180401886de8ab3 0x218c2f085c90b6e)))))))) (q (q (q (q (q (q (w 0x1fb4543865a8abb 0x196407c86448abf 0x158663a87be81f3 0x29b22cdc15716e5) (w 0x56c60245bd8786 0x6a426782c68b93 0x214448641a98a7a 0x15ec0d742c7888e)) (q (w 0x158c4fe41af8a76 0x12e427784eb0a52 0x15ee2998c328a53 0x227c2b4803f16b9) (w 0x12e0258a008ba7 0x25b22fbc5331615 0x209a2f5ca370bd6 0x2c436f462f95fa))) (q (q (w 0x32c34b40b18172 0x19be031866e8d1f 0x23c2349c5c90c85 0xddc27146a58526) (w 0x23e42228b390d93 0x19dc341870b0da3 0x18f433746fb8d0a 0x19dc3418cb70c86)) (q (w 0x1a44a388eb0cf2 0x1b5c14784791462 0x1a9231ec6830df6 0x13246ac86770d06) (w 0x1a0c31e8677069e 0xe7c5c18d6c8cdf 0xe7c1dc821f074a 0x1c2c31e88f90cde)))) (q (q (q (w 0x23c403443a58d0a 0x1b444338411083e 0x328433b8683074a 0x1c2c3c683ba874b) (w 0x2a5c074866d0d0a 0x107e2318a970252 0x11fc3438a4d1261 0x1a34222832f0dea)) (q (w 0x114c10383f50802 0x16bc42c822d07b2 0x2a4412685b91502 0xdac33e866903f6) (w 0x3bc06c86430256 0x7cc09383b9017e 0x19c433980b7104e 0xe943448005083e))) (q (q (w 0x7cc54b812883e7 0x3fc5d08ca088a7 0x55c1dc80950cda 0x107c0f98a97024e) (w 0x4ec34941f388a6 0x19cc33b8683025a 0x363a20fc1f30cd6 0xee41b5844507ea)) (q (w 0x1ffc32180a306a2 0x7cc335867d00aa 0x21643fc841f0ce2 0x24344eb811e88a7) (w 0x251c29b87150146 0x1a0c3fc845306fe 0x32840f9866b0cee 0x19cc0f787d9083e))))) (q (q (q (q (w 0x114e1d28689083e 0x16e451983010d19 0x107c65086710ce6 0xca2180c45300f6) (w 0xfd442b867d05ae 0x1a0c14d839d10da 0x19c40f9866b0cee 0x1ec26883a51942)) (q (w 0xb5e180885908a6 0x1a44a3821f1509 0xcbc1ab85588603 0xc040e184450d1a) (w 0x1ec664868708ae 0xa6c16b867900c6 0x19ac33986770d06 0x1a2420f867103e6))) (q (q (w 0x1ea16bcca1074a 0x2f9413986870eb2 0x1fe443e85b911fe 0x28c096811f0b16) (w 0xe9434489470826 0xb5c0f9866b0ce6 0xc14034430187ea 0x1a3416b8301060b)) (q (w 0x104c18243019942 0xc2433643a585ae 0x2e8429c8847041e 0xa9c33c806300f6) (w 0x31c33e87ef121a 0x19ac33b86830cd2 0x32841d282d703e6 0xe9433440c78602)))) (q (q (q (w 0x1a3433980c704ba 0xc1465040c79942 0x31e16b80c70822 0x1a0c1a886c906ad) (w 0x336406384450cee 0xb5c00181f30cd6 0xfec6c140c79942 0xfdc1fc86ea83e7)) (q (w 0x18645b9842e84bb 0x19fc0a5812b18ca 0x2a14021414b9016 0xc060a5867285af) (w 0x1b5a0fbc1f70085 0x14e4021430596c2 0xe96287804286af 0x21ca20fc69b0085))) (q (q (w 0xa34640442f8822 0x2f7c4864453850e 0x17d4021450f80d2 0x1566001870a8a73) (w 0x1da2fac64b0085 0x32f4393463d98ce 0x1adc0a684608c97 0x19ac35c86d30c8e)) (q (w 0x191c09b864288c3 0x53409d866a8c87 0x93c11646438c86 0x187c249466981aa) (w 0x1f2c002856906ea 0x1dcc17584d10fea 0x4ce0998b588cdf 0x95e17582571919)))))) (q (q (q (q (w 0x1a9c5ac81450601 0x1f8433787db04ae 0xdd44e6861f0e72 0xca43fa832f102a) (w 0x165426887bf0ad2 0xbac00287cb0ee6 0x6a0a2cd290fba 0x63c28586cb040e)) (q (w 0x14ec4fc88a901de 0x1be454e87db0382 0xa5c3ee87c90ee2 0x187c3f089cd0e72) (w 0xbac14987cb06ea 0xd44487401b8ee6 0x6e694801b0f7e 0x4cc3f08419101d))) (q (q (w 0x3d43df86cb0e72 0x284c197835101de 0x227c3ed8563064e 0xa5c00d8b030ad2) (w 0x143e587730526 0x1ec69487dd05d6 0x227416d401b828a 0x3d439c41338f42)) (q (w 0x1a9c3f0877d153a 0x34a43ee81330f7e 0x25643ed814500f6 0xa4456083290ac6) (w 0x20541938005113e 0x1dcc3e586a70036 0xc6a099c78f05d6 0x1d4c1fa84110966)))) (q (q (q (w 0x4cc372839d025a 0x51403d8005113e 0x1a9c00d8815064e 0x1e3c17587730f96) (w 0x14ec39181ae8267 0xb6e1bf8042828b 0x10a1bfc5370085 0x141c02144b38a12)) (q (w 0x142628580428a0f 0x10a285c50d0085 0x84c021450d8a6a 0x13f627e80428427) (w 0x10a1c6c4f10719 0x145c021452d8a5a 0x146e28d80428a2f 0x10a1bbc3770085))) (q (q (w 0xdf4021437b86f6 0xe2e278838a86fb 0x10a1c7c4f1071d 0xe0c0214385870a) (w 0x140e28180428707 0x1502282c5050085 0x83c021453589e2 0x146628c8042841f)) (w 0x108c2110085 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874275668825586860071),(1,16308985934),(3,1695879),(4,96722773211589328304087072),(7,15302230155),(9,15302230163),(11,657604719695413264),(12,106394327572128235233214496),(13,542282120144496184293996077082),(15,11678310537),(16,1630345),(17,91819959640199),(20,139103321858221),(23,309514329630138465305336471574),(24,20771479611373918284407259527203119136),(25,139103321940141),(26,454634856505781752285016908601761049657410),(33,1982578),(35,792728652911616139),(37,136129065463146919049809389030130734678022),(41,133603213549709),(51,1026941124114464925),(52,1094496220117393614),(53,7637740264971633303691),(55,936858134638633100),(57,8301967165164052029473),(59,14362820694),(60,1058448728715944075),(61,1425454),(65,12359881541468409315402),(67,127242468005662085500534803),(68,8117522258918036971660),(69,16980517071),(70,1058466322848080019),(71,75566829902001019670945986),(77,264948790484262719457119920175),(79,138554639982707),(83,1012654900665982928595003260938),(85,120409073901703),(87,16980516942),(88,118207634554944),(96,12765709902292852555850),(97,309519165923789313519502458912),(98,72846193360510444545245341),(99,15101255704),(100,139104530219195),(104,117570471193471488694116358),(105,122407096840658888262115334),(117,986375739971518528),(123,40380067302790532244005400549629608071),(124,539789010548616072404778049552),(125,68010231737543660301172875),(126,9335038907827223019674),(128,8043694749126906568850),(131,14362001441),(132,133606703325331),(133,131953946124400),(136,123708548309137),(137,8412683688093364535431),(140,7383693401798483610300883088785451),(144,73449401725068867697614982),(145,15237492540627860709402),(150,10604478497),(151,139104395845790),(152,72846193301955953345216706),(153,542282420494383192432915890202),(156,123155906789409),(158,123155906691105),(162,71032804635591001771557003),(163,123155772473377),(164,1080977166776803392),(165,123149664657432),(167,123154966511649),(178,2089335797133173826439968242941962),(179,1941675),(180,1589806405744066577),(181,5132068672590077647827869586112718),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(188,18943669410322359606202808424385077282),(190,14905419600110310195234),(191,873793445264703622),(193,130857185960108),(194,8966104024150317392006),(196,9335147007963584798933),(197,1324114368224616454),(199,1982691),(201,2535566147433517388750227817865242),(202,8781492448434473656470),(204,1621353597059530792),(210,72543814259587258091184289),(212,9298240006267967332527),(215,71032804635591001771557038),(216,16308986010),(217,71939720307181064159592619),(218,1094503367010082994),(219,37782916774041237999403034),(220,34458075608697675058839570),(221,1130537113307701449),(222,8043618172539943247899),(224,8670996655768946098330),(225,16980533468),(227,86446239720617418101612566),(228,13023883251232220504134),(229,8264843959344669401113),(230,1053956124741853319),(231,1139544311555915932),(232,8781587041618364645515),(234,11584825526706122383386),(236,14362820723),(237,1058470171944280203),(239,1022419930287661190),(240,1013431425616298014),(249,309514329630111447007919161370),(250,1071959527262396462),(251,8458383812525527414428616496734239),(252,8634004010904221769771),(261,9298285015872740491418),(262,106692315775975040398090319),(263,12550824050),(264,12013690994),(265,7158178972145177116786),(266,1071985915675910289),(267,1071977121797759181),(268,1085469776657129530),(269,63140865383266934065693321275441217602),(276,8855491084563197567006),(277,1135020364116910111),(282,9298253473630300676157),(285,1292583126337929242),(288,133606837542990),(299,564566854351322172346376364171),(302,117269494288334069109948482),(307,9335178535359059804316),(310,7362824205291480153206371719323709),(311,139104530219218),(315,5111761502069281994993905250607162),(321,626466576730762747728709083290),(325,14499591248083033849922),(327,121510465020110),(330,138554707157193),(332,8634058098081557733406),(333,16309420245),(336,16617114724944771795730637837180223498),(337,87971601817739),(338,12027736550504451858438),(340,1585320400987488288),(342,118211392749703),(343,113263121064070),(344,7896143326083057836171),(345,113262785183791),(347,1085498366912733360),(350,29319845736439718850330655),(354,14362820711),(355,8892357587952800907424),(356,1058466323049865370),(357,9224426000128558121099),(359,57491443542417847953778846112267059206),(362,1292566082363932698),(363,1017933926738837618),(364,57491484122092335728539755907505143818),(365,120410953375858),(367,129206509478033),(369,1085496717511073962),(370,1761475),(376,8302030249090315984943),(377,75566497788544600430035082),(378,118211594543239),(379,1053962173398212746),(383,1085496718114963631),(384,15032655896),(385,15200626076826045120544),(386,1013431426623324360),(387,8966198607443301482526),(388,9224358427989453955211),(390,9224466535823672262843),(393,15033565217),(394,111225344855148633803726895),(397,343041017691944348731199927417390686920736),(399,14430150803),(401,1071987017402409165),(412,309519165923766788373600247825),(417,1597555),(421,986391685037965471),(427,16845856882),(429,601711705286055320747991744706),(430,12483190842),(433,9335178504019824165018),(434,14429708321),(435,16376529096),(438,8892357580805304344770),(441,12470512451469814947858),(443,118211795902578),(445,120410819158130),(446,117112149532786),(447,16846119026),(449,118211661160562),(450,120410684416114),(451,8929206032956583952584),(452,981902380739747986),(453,963886882650996851),(454,981901281160478835),(455,981902380672106611),(456,8781587041621451612299),(457,87421711704209),(458,48060520500441234064810012),(459,309519165923766794971609792538),(460,11677589535),(461,8080610766818475344011),(462,8412728728488221728962),(466,1126024165750882418),(469,132502896615563),(472,16040943662),(478,9224435015573411848331),(479,123314123386405015691821122),(484,247614909629780805311978291224),(486,1080950781652107311),(487,1126030213669077197),(491,1126033512673812693),(493,1094478076094636166),(497,68917073743775511530954897),(499,118210788909194),(517,1134986279256449055),(518,1130537103643091008),(523,1950127362490720288),(524,9335079443522806939842),(525,9335147000265929572564),(527,16980492402),(528,8855491120847081283680),(529,5571209477223560241178),(530,9298240005718076661856),(532,9335079443521531822237),(533,1441205211435073561),(535,1139548159779496131),(536,139104530235564),(537,1085470326278955143),(538,8634058125027579388042),(540,41875550200192758055287337251053502480),(541,1085485721589465289),(545,716158112793444380),(548,37782289463144990367801366),(551,1597526),(552,1098996520672936130),(553,14430093507),(554,1135041812513874055),(555,1917155),(556,1089973376150323335),(557,307042076882487431396084695084),(559,34155733468823776118824992),(560,623994322211908979632737222686),(561,118210050646155),(562,15973703794),(566,10588940040805330313248),(571,122407096840666035289055259),(573,131957033459862),(576,199027308986435),(577,1855545173246074912),(578,8855419053355559501905),(580,626473226745220433958550208668),(581,1589839392301080608),(582,37782879876059936313393181),(584,12765556771658043711519),(585,9298240006266692165771),(586,1080984870673580113),(592,37782510945682611908337696),(594,277331515939597768003812868140),(595,238048629882912),(596,14020088509751939129436),(597,1008901984646594639),(598,1080950781651591198),(599,1135039612953682121),(600,1562802403186180128),(601,1126034062429274226),(602,1085498365973209227),(603,9335137994166656057504),(606,1085497266461343889),(607,1135039063399416012),(608,75566829870473072493527234),(609,76171219038350535756062928),(610,8781704123664878059658),(619,133605092925646),(623,107212048482320),(624,138554707345629),(625,118211594559694),(627,623997648529084118404787978426),(628,123708950945937),(630,1085498366040285360),(633,4612203982417885093917),(635,940872213031940002235445379123),(638,138005152817266),(639,1409159),(640,76473782525626574523875516),(641,134704335839346),(642,138002870722674),(643,1126034062429536370),(644,1126034061355532402),(645,1099002567986659442),(646,16846250098),(647,601709287434416094788579868866),(650,14430101639),(651,16980549746),(652,16443416690),(653,139104664330354),(654,1008875042853593179),(655,16040878255),(659,224308023312470),(660,9335137983169056604333),(662,16980598898),(666,9298289545313575714931),(668,1139548158772527218),(674,7158178969948368552070),(677,87421711728779),(678,9298140915528608497696),(679,626470505776502419528648728721),(680,5111721873477040855380016698351648),(681,708163969013839053447290413078),(682,1409139),(683,12987070831177367224352),(684,12550201422),(685,5111761502069503482040066704269344),(686,41875550224929795667250472380984057888),(687,326708294806515845435940535640251162910752),(688,123152148144215),(691,14351864145614343323654),(692,1071974372951539846),(693,113259361861679),(694,14942159963120948469778),(695,15089733908562725388294),(696,15089887040847405711394),(697,279807093454649707523289243680),(698,3514655),(699,3547451),(700,309519165923766794971811274812),(701,9335079425378717368490),(702,12987016787981905428497),(703,95668250337427),(704,3547417),(705,12765583798204147130397),(706,137455127355423),(707,3187015),(708,3023135),(712,96723363809115567907266592),(713,3547423),(714,1013423729169260689),(715,14647165200672710262850),(716,16980492475),(717,123705729720467),(718,15302230187),(719,963884131456082059),(720,19647258394225192691089440),(723,7018308004812538888719964559761467),(724,14429831315),(725,9298140884736309698590),(726,526983834202693650),(727,3383611),(728,3416379),(729,27808651527886044909617183),(730,14429708315),(731,80273610948675),(734,240188176272914189469111025689),(737,3547457),(738,35365286459720864111280180),(739,12765583798203610259485),(740,1026944423119003793),(741,711649014735487006),(742,80273610948710),(743,15052993570294320398402),(744,111225787599529899735916561),(745,589330188904032766929134772358),(746,3383631),(748,3481935),(749,118208171556999),(751,240188176272882659873069162527),(752,1080944184179867760),(754,3383639),(756,3579082725450198777888),(757,2535541388329872973888874172645402),(758,1135040163112190152),(760,3514715),(762,118207567519858),(763,139104395681967),(766,623994626214566603730171035842),(767,3023201),(768,1053922586415644778),(770,72846562236837976755011757),(771,123709756276893),(773,15772377263),(774,34156139382775536758947882),(775,3416427),(776,1135040163112263880),(780,10738720903),(783,76472970792326687528386754),(784,16980467758),(787,1094503916765667467),(788,79169132552223),(789,132506252337354),(790,1058466873409683663),(791,968376734893260864),(792,1126033512673747122),(793,264946977058590268120166260767),(795,109412398870107956041179215),(796,11585118278274758623261),(797,118209446469678),(798,14362820672),(800,3383659),(801,86871082803233),(804,14430126259),(805,623994323983066660776659091520),(811,14362476560),(814,1013426478418247825),(818,71939498833651193173368989),(820,94905288935630121780789279),(822,80273610948632),(829,86871082795055),(837,619036518643388704525888225426),(839,702611573944311835),(840,1418702609883955260),(847,14362574876),(848,309519165923766780676683456544),(850,8892357582454437519554),(852,5111746643766496111482519551737903),(854,1441187618846138397),(857,15302287532),(858,118211594543305),(872,73451135899176675231588546),(874,16980508885),(877,837749804301860922),(879,80273610948672),(880,1071971074416681099),(881,1080982118203474032),(882,123708950962321),(883,927821796849270862),(884,8855419042361449373723),(885,14315123807345938333762),(887,981864992377716826),(889,1008886590141939808),(890,34156139261156903793066016),(891,9298140883638609731611),(894,11142342363015744405542),(896,1139548708125892746),(897,1445717610041507888),(899,16912842876),(900,34155991763778153507848224),(903,309514329630174497402702397472),(904,1589806406549372957),(905,1085492866535792785),(907,968376734893449351),(908,8929210537655454359691),(909,1558361475654434842),(910,139103322202320),(911,1094495670428213395),(912,71939831050698651388690626),(914,8781438404139030814854),(919,963872581348958266),(927,8412728725739174215880),(932,1753152),(945,1126034063570387095),(950,106394770266938567907999776),(951,75566497644411818020651146),(959,1085492866535792815),(962,133605092925599),(966,133604018970759),(970,309520072249192106574746091552),(972,14631485530),(973,1013426477411336337),(975,111225787599529898595065903),(977,1053965472469172313),(978,16107880560),(979,76473413554725100010987714),(987,911200040096166724809433808943),(990,15033794656),(994,1080987070233444441),(998,15033679905),(999,9335178535360133439629),(1000,1103514964244193426),(1004,226503757791264),(1007,9298167939323516395550),(1010,41875550185327804406229248822024077342),(1012,1008892086827352125),(1014,1080987069696835665),(1015,133605361377478),(1016,131951059410991),(1017,12322934001327489499206),(1018,130855776895177),(1019,86871083106351),(1020,3383583),(1021,2629919),(1022,190769629986848),(1023,10551947470165694996502),(1024,104576031409769848825667615),(1025,9298212975317508284491),(1026,8264979067335235330075),(1027,3383599),(1028,981886980193509403),(1030,8855148803293056737310),(1031,5132068672287698587442025701376194),(1032,1071974922707353735),(1033,9298167922280885215325),(1034,8412670175645416308881),(1035,68916594069877852527411339),(1036,129205167055014),(1037,1441214007527989280),(1038,8855419025868775497821),(1039,10738720915),(1040,12987016787981637378080),(1041,123705729663121),(1042,1080977170870698031),(1043,14429708442),(1044,940906974040123966614305194043),(1045,13423141001),(1046,118211527385238),(1047,932357836364963985),(1048,97318390079534),(1050,76170370379994962885828640),(1051,1139548161054187691),(1052,2170378777931900061016850704842769),(1053,75566645439072128539639947),(1054,1927576378602160157),(1055,1418702606461001760),(1056,3121505),(1057,132506252337312),(1058,963850593868234838),(1059,16309215379),(1060,3514721),(1062,309514329630138468605683433504),(1063,29319845686888028321480733),(1065,29319845686869884500394006),(1066,1058459723630895255),(1068,3383643),(1069,2892123),(1070,2842939),(1071,2580767),(1072,27808651491859996669722653),(1073,1134987379708313724),(1075,9335079445721964413122),(1076,1139544311690182876),(1077,14020088505352482938909),(1078,8412728724089973891266),(1079,1013426478417297472),(1080,878304192523108507),(1081,137453719216323),(1082,1071974372951154827),(1083,1008919577906888800),(1084,9298140911124588765262),(1085,2892119),(1086,3416445),(1087,139105000005820),(1088,1135009371148263485),(1089,120409073901718),(1090,14698602643),(1091,986406526565703814),(1092,102815008735371),(1093,13087531094),(1095,16778911919),(1096,14429716639),(1097,139104530219186),(1098,45640528773177699329105946),(1100,3416411),(1101,1071974922774503625),(1102,16980533480),(1103,117661167575174),(1104,9224362949183415115915),(1106,837755299443515453),(1108,1103511116020621519),(1109,194068164870176),(1110,73450324183883489157415106),(1111,1071959527463968907),(1113,87421711687815),(1114,11678310534),(1115,75566792936451978537681042),(1116,837756402579324955),(1117,3481969),(1118,1135030266030686301),(1119,37782916774043986778521632),(1120,15827815375332908326944),(1121,1080987070167130256),(1122,113260302041152),(1123,1441187618040840209),(1124,132503030833198),(1126,75566276427614066245345419),(1127,15033327712),(1128,2398346977998832664602),(1129,68917073721254765286482070),(1131,130853696258094),(1133,123617277192009961460531234),(1134,8966176086146227085451),(1135,8855274878243026100282),(1136,11584825526706189361181),(1138,1715904447336824858),(1139,9224444022773874122891),(1140,8276094665860160089353458796740640),(1142,1008893187614048303),(1143,3481963),(1145,109411771653779054783848495),(1146,68917073748276362379264157),(1147,137453651910810),(1148,132506252443855),(1150,856720401243413320762238025787),(1151,14020088508102268911676),(1152,1998953),(1153,118211393167510),(1154,4612172457219889520669),(1155,1094495120404332698),(1156,13577366650333239574576),(1158,8412728729038447247554),(1160,702630265642000443),(1161,118211594215559),(1165,120407194779795),(1167,113811198918822),(1168,16779190479),(1169,837728358858350635),(1172,1071971074416271499),(1175,113813011087535),(1176,97868213043334),(1178,138554707345620),(1179,120407261962379),(1180,133603213492374),(1183,133603213525146),(1184,279807093454708262015361998880),(1185,123705729695889),(1187,133605361377430),(1188,124805241299082),(1192,1126020317460406426),(1194,133605831098555),(1195,27808651491856696322809878),(1196,129207314809039),(1197,34156139369260889183739936),(1198,13577312604388730609711),(1200,75566866831521262576779476),(1202,13356005721448725102666),(1204,16309403835),(1205,137455330025667),(1206,12765709902292852490266),(1208,29319845736440270149648410),(1209,76473782534648069174714573),(1210,13577312604388663763017),(1211,120407194837137),(1212,37782879876059936313434141),(1213,96723363809133160428855328),(1216,648553532928286745),(1217,16309403883),(1218,16309379279),(1219,16779141327),(1220,109412398870107956040917039),(1221,37782916796576828725092377),(1222,8458383848191200402402401539301402),(1223,8458383848191200402402953375744026),(1228,123615100291544634567647238),(1232,37781330205425513064038426),(1233,981886983818403975),(1235,8412728729037172129949),(1237,16779190507),(1238,1094498419207758029),(1239,15906644173),(1240,1878069771875614780),(1241,8412728721890346549405),(1242,16779190318),(1243,129206576603275),(1244,130855775903819),(1245,8892402616800571138193),(1246,139104530301148),(1247,27808651491857247890653213),(1249,94904624852840169098043423),(1250,9224358432388037197980),(1251,1089990971021189321),(1252,8412728727938197422274),(1253,16309428459),(1254,986403780672577675),(1255,10671538203),(1256,34155733486838174628306976),(1257,981863889644150815),(1258,309514329630133965006056054801),(1260,238048629981216),(1262,15101173963),(1263,14020088509750529499165),(1264,927843789497942074),(1265,29319808829438023770046493),(1266,132502896590993),(1267,4612208486017445355549),(1268,9261229409685554659462),(1269,8781614063769106317451),(1272,157784281153568),(1273,2398346963154150572054),(1274,309514329630138468605683425297),(1276,76171182131347190535807180),(1277,1445724207648178236),(1280,123314123386405014953541657),(1281,14429634643),(1282,4169432579004432777248),(1285,1089990971021230278),(1286,1558361475721682970),(1287,1558363679241240667),(1288,15772115119),(1289,75566276427615165891543194),(1292,927843788423381039),(1294,1089990971021205705),(1296,87421711761553),(1298,37782916796570231252451357),(1299,123616834470152191827386402),(1300,1089973375546343570),(1301,70730204191756075540758662),(1302,12987070831177098764368),(1305,1441220604597854240),(1306,1126020867820175507),(1307,11806479192865622065184),(1309,873792346625597578),(1310,100953238983591281860141130),(1313,1860104854275063899),(1314,10671538209),(1316,11621863147636018077725),(1318,16980467887),(1319,1126033512673747154),(1321,4612208486566060326944),(1322,64985629305801505275248672),(1323,34155991763780352531103776),(1324,8892393620597372199057),(1325,34155733486838174628413472),(1326,123705729720474),(1330,1094477525466398854),(1331,1071984818379153609),(1333,1589821252104241226),(1335,71032730812578761746538634),(1336,1013430876330262673),(1339,94905289007702009469853725),(1341,133605831172243),(1342,15973703867),(1343,1071974922707353801),(1344,19647258443765338347929626),(1345,8781704123664878059675),(1347,309519165923712737481087778833),(1348,8781523973630522900614),(1349,13893132463),(1350,131953274781837),(1352,11806208973588706598929),(1353,67707557569739948162424879),(1354,1135039063399309484),(1356,619041959141658907628417859738),(1357,8929061896873693036678),(1358,309519165923789295375412863002),(1359,8892357580805304238225),(1360,15772278971),(1361,72544330835984662687989904),(1364,1008919575893114927),(1367,1067464173972308107),(1368,8670987648569556943002),(1369,1135039063399170237),(1370,15348200029416728420384),(1371,1139531115805270173),(1372,87421308977238),(1377,837748699420811295),(1381,927843788424085562),(1382,113260302041135),(1388,14362591262),(1389,7600896314770914394139),(1390,12987070831177165439005),(1393,86866720718895),(1394,113260301385775),(1395,927843781712404511),(1397,986391134678106271),(1398,1071982067452338348),(1400,133055739748507),(1401,11544018974),(1403,132502896615594),(1404,129205167063215),(1407,9224443996382172651674),(1408,995415378779332754),(1409,129206979256459),(1410,8781487944835316105354),(1411,9664389136),(1412,9298172442926029996188),(1413,16779190447),(1414,113811266068650),(1416,927843787483856943),(1418,12322906976431257542726),(1419,118208708395143),(1420,968361340858089606),(1421,118209446797447),(1422,8412683685344585105555),(1423,16175194339),(1424,9298172442926768193692),(1425,139104530301116),(1426,2957607),(1431,12987016787981905813536),(1434,10604142622),(1436,8892357587952868163778),(1439,12765628834750780792858),(1440,16913186940),(1442,13825138766),(1446,14429773959),(1448,134704335896755),(1451,675620217716523094),(1452,309519165923789306921090285597),(1453,118210050646150),(1455,113255536517151),(1456,229),(1464,309519165923789306371401580573),(1465,87971601817747),(1469,702614872478982169),(1470,8781523973631395422346),(1475,13355924648408021327914),(1476,1134960438653182016),(1477,133603280773290),(1481,15302230183),(1484,9224430507025579237546),(1487,1099011914909573335),(1488,133605361377415),(1495,1094495120404078731),(1496,87421308977176),(1497,9224218816400804126867),(1498,15033172055),(1499,13825835086),(1500,80273610948723),(1501,129357461045743320324898842),(1502,14630674522),(1505,8265123242997524987979),(1506,837748700830187567),(1507,15704416362),(1510,16175194158),(1515,11543904272),(1516,1409126),(1518,1053929183887835183),(1521,1094503914685292717),(1522,11806425149670160719904),(1523,197919140020263),(1525,27808651491857247890653210),(1528,123315045737123898500644930),(1529,981870487184056384),(1530,106390084321065885076029457),(1532,1071977121797759115),(1533,8892402629996791070865),(1537,123708950970513),(1538,8412728714191080497297),(1539,75566829861467523177136274),(1540,63145348290970494991996903881989120026),(1541,11585037196439035723823),(1542,1067482319001608397),(1544,139104530170044),(1546,132506251952273),(1547,37782510941182860168790047),(1549,5387097863744825712671),(1551,1085491220019667089),(1553,1139544312159625389),(1558,702640713217089569),(1559,1982678),(1562,9224444022772263690413),(1564,8855491110951476633678),(1565,1134986279256711215),(1566,1135020365459718191),(1568,15705227370),(1570,9298212975316300472413),(1575,15302271147),(1577,86868264345647),(1578,79171682951215),(1579,9224466536923183890604),(1580,8855491099955487432747),(1581,10551974491763392094230),(1583,1135020366399406204),(1587,712768),(1590,16242032718),(1591,9298086840441269624910),(1592,1135024762163830873),(1596,1080949679992872993),(1600,118211594535112),(1601,9298140900131283918875),(1603,14429634697),(1604,8892267487367984668808),(1605,708167595791243854139286085654),(1608,9298212957725321977899),(1612,16107069552),(1614,16912449651),(1618,41543202663664421016295617641596403846),(1619,113259362172975),(1623,16175161531),(1624,87421711687819),(1626,873801144060690566),(1628,86446092146665936258908192),(1631,8043618171438351753274),(1634,981870487519322139),(1636,16309379247),(1637,1080943082251624495),(1638,79171682951199),(1639,1080943082922958879),(1643,15973605571),(1646,86444025976190899132301334),(1648,73451025178174335816687755),(1649,5111786262684194522481567974113414),(1652,67707520536674302524743816),(1653,1071971074416402571),(1654,1058466873409659027),(1658,932341339932147846),(1664,1661890389269143584),(1666,86868264493089),(1667,104580717454789893650120730),(1669,73148055835488382084071558),(1672,1982528),(1673,132505044336838),(1676,8929174493463057711238),(1678,139104395944111),(1681,1126033512673271955),(1682,118208171581585),(1684,1085487920612253835),(1686,133605361377427),(1687,235299850911776),(1691,8634008573885262643338),(1697,986402681496584331),(1698,120407194779787),(1701,66498742345054909403119756),(1702,133605092925590),(1703,601707776166416069465973735574),(1704,1126033512673763475),(1706,120410952949894),(1707,118211661258899),(1712,309519165923708233881460408337),(1713,85771571175457),(1720,131956228137160),(1724,14228807829),(1730,69291121041790809157195973726378098714),(1731,45640344301230065883283487),(1735,12765561280206010277919),(1737,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a29bc9070085 0x13c449a418f89e2 0x19be4aa80428a83 0x10a338c9690085) (w 0x24e40214677937a 0x6260c480428d07 0x282a343c9ad0085 0xf5c021468989e2)) (q (w 0x18c6318804287af 0x10a349c9cb0085 0x13c414a469b8fde 0x1b262788a1c852b) (w 0x10a36bc9610085 0x13c44e346fb908e 0x1c2e4c280428dff 0x10a0ddc1bb0085))) (q (q (w 0x13c454d47158e3e 0x1c8e2788a288e3f 0x17b2064c0c90085 0x13c427045ed89e2) (w 0x1cde2788af089c3 0x10a3a8c8930085 0x2e7c02147599742 0x1e765c580428efb)) (q (w 0x10a3d7cb230085 0x13c422a47cb9306 0x1f4e5d7804288ab 0x10a3eacbe30085) (w 0x304402147ef928e 0x20ce60380429017 0x30ba423c98f0085 0x13c4636484b89e2)))) (q (q (q (w 0x215e664804290a3 0x10a432c4f11a21 0xa6c021488d94ca 0x224e6a880428537) (w 0x10a44bca7b0085 0x13c468c48a3915a 0x22b66a78042914f 0x10a458c4f11a15)) (q (w 0x34b402148cb99c2 0x1c66278871891ab 0x10a46ccd230085 0x484021406980d2) (w 0x238e61180428243 0x10a308c4f10c21 0x315c02148eb927e 0xe1e278838691e3))) (q (q (w 0x10a20dc41b0085 0x25ac021426f84de 0x227644e804291f7 0x10a001c0030085) (w 0x263402142418482 0x6c60d88042920f 0x10a1edc3db0085 0x1e1402141b5836a)) (q (w 0x42608480428f0b 0x1f420c2c1850085 0x1e3402147d189e2 0x242e52780428f1b) (w 0x10a45bc4f1116d 0x10c40214307860e 0x23e04780428863 0x10a434c8690085))))) (q (q (q (q (w 0x14c02148dd91ba 0x8d611a804280a7 0x10a206c40d0085 0x13c422c435b86b6) (w 0x13c63b1804288b3 0x10a0e1c1c30085 0x353402146278c4e 0x73e0e780428ec7)) (q (w 0x10a26bc4d70085 0x3dc021430d861a 0x1b46368804281ef 0x10a260c4c10085) (w 0x270c3aa40438a1e 0x143e3a586b90e4e 0x65605a8b170329 0x8cc11b887f0af5))) (q (q (w 0x158c2ed8b1b0066 0x115423d852a8af7 0x2d40c684cb0d06 0x1c5c0b144558af6) (w 0x115622a80b5024e 0x8dc0ee81fd0aa9 0x63422a86831636 0x2d60ca80b50bb6)) (q (w 0x3b405a80e91631 0x65616d82f2816b 0x302205ac0b5104d 0x8de065840104aa) (w 0x18e212ac1fd001d 0xe1c64042f39492 0x1d1c246869688ab 0x1484353448d8eaa)))) (q (q (q (w 0x1ec4290852c8af7 0x5440a547178a62 0x21fe06e8a5c8297 0x9a2487c0930a11) (w 0x8042764269838a 0x245647a844689db 0x1a248bc24704e5 0xd7c52c49198826)) (q (w 0x10a42a7435f88f2 0x60625c818106be 0x1d2a2a7c19d1619 0x1bc1db468f8d1e) (w 0x72e0a881ca80df 0xc040e58b7b0e99 0x2f940f787028397 0x85e1a282168603))) (q (q (w 0x5c37981530dbd 0x1cf44f186aa8e07 0x2204488875a923b 0x116605c84589223) (w 0x21ca492c3f5165d 0x181a438c8710826 0x1c641c7415b82b6 0xc1a303c3190006)) (q (w 0x2d8422281e10d4a 0x2d841438ad910da 0x249c6a18688924f 0x172c1da828710da) (w 0x2d840488ad90a2a 0x12b44808a04924f 0x111419783510c86 0xe841cf88f90d9e)))))) (q (q (q (q (q (w 0xdda256c6b9124e 0x10fa47ccad9166a 0x205c098492794d6 0x1d42098cb610d4a) (w 0xc43698817843e 0xcac22b84d100f6 0x1ae435d86c7102a 0x2d8436681310d9e)) (q (w 0x205e22b88169257 0x24ac406846188c2 0xe3436688eb0d6e 0xbac176803f007a) (w 0x4c425687cd0d8a 0x24428a85cb11f2 0x24ae1438ad9076a 0x1b34406800308c1))) (q (q (w 0xcb436584cd0a42 0x23e409884ad0d8a 0x14542e5892b050e 0xc6456c83b50122) (w 0x118640a83268263 0xed447c892b0262 0x4c65b0828715b2 0xd34256c3a106cd)) (q (w 0x344c193881511f3 0x2f1a495cb61050e 0x148439c8145032e 0x322a0a2cb61031e) (w 0x16e400181850ff2 0x15413a865f0a42 0x4c405183190c86 0x1ec31487f10a2a)))) (q (q (q (w 0x4c44958d13125e 0x8ee06a823a9257 0x156432c864d1916 0x190c02a865f0ab3) (w 0x1ec60d82eb0c52 0xb341b5831909a2 0x197c1758558925b 0x1541668319002e)) (q (w 0x2604063455986d6 0x24ac2ac813d0c86 0x28c04881310a2a 0x8ee11d87fe8ab3) (w 0x2a2401f822103c9 0x24428a892d050e 0x4c4495855900f6 0x14841bb45598146))) (q (q (w 0xa1c2e6832b102a 0x24b65b080910a2a 0x1fe436d87ff0ddd 0x14842dc8003030a) (w 0x132403d86e31036 0x173409b892d09a2 0x28c18c86df0cda 0x156428a81310122)) (q (w 0x108424e8c44830b 0x45c1238a530a8e 0x320c37484e9085a 0x1fe443e811f038e) (w 0x144400485b90b76 0x1d442598d79097e 0x1f441b3400986ee 0x132400780090dfe))))) (q (q (q (q (w 0x2d8422b8563048a 0x1d2c11d87268013 0x158c122836b0012 0x4ac22587cc8013) (w 0xb8416683210012 0xf401c82ed05d6 0x20541a988f88013 0xa1c05180090656)) (q (w 0x156410f81310122 0xfc5b0892b030a 0x2ea004c92b030a 0x260048091000e) (w 0x118201ec5250b99 0xf3403d413196c2 0xed401280ba830b 0x1c9a004c0910012))) (q (q (w 0x107a012c9111102 0x8ec3a041c7899a 0x145c1b343b58f72 0x1ec292831a8843) (w 0x9403b8c670637 0x24342088003111e 0xe7c580838b07ba 0x1114095815707ea)) (q (w 0x24414383190896 0xe7e5b08009016e 0x24403b86071571 0xe3a1eec009016e) (w 0xa1c26687cb0382 0x153c0d9446196c2 0x21b41a784ac8367 0x2d84143839f0692)))) (q (q (q (w 0x13440d98b0c8693 0xbac1bf8a988367 0x2d8414383890716 0xa5c0d282b08717) (w 0x4940d9838b0526 0x2a2442a86070b3e 0xd24048828709a2 0x69600480b70166)) (q (w 0x22ec424876d0f6d 0x1ed20d9c5bf0b82 0x2f9454987c5123a 0x2d643ad427384e6) (w 0x1d343aa87570e4e 0x72c48081b2873f 0xe7e1cf86968367 0x14b401281b304e6))) (q (q (w 0xf741b5837b0aca 0x2dc303832f00f6 0xa1c40a83a10122 0x241a48cb10396) (w 0xf742918b61034a 0x2404880b708c2 0x6ce00480b710ea 0x230c1c480ef0715)) (q (w 0x2dc1a480910366 0x156c3a941b38012 0x58c55b82738a4a 0x494509812b069a) (w 0x12b21a6cb6101de 0xd341c5c3890526 0x6cc2b184cd0642 0x2dc1a480910c0e))))))) (q (q (q (q (q (q (w 0x69403d83dd0012 0x2cc048803c8367 0x6cc190c3dd0012 0x110443d83b28367) (w 0x11860188672869b 0x9ca1c5c0910715 0x22dc092812b102e 0x158c1c582eb01de)) (q (w 0x181c03d83dd0692 0x6cc4db8091016e 0x1182139c1a50012 0x1cbc63886750d02) (w 0x11863e283c30f46 0x45c3f889170031 0x17e421e88bd1442 0xecc2f385e50b86))) (q (q (w 0xe8c095841f08c2 0xe2458081250072 0x24a4194829f071e 0x28c139832b17f2) (w 0x1ec1ee834906d6 0x26dc04880b70c0e 0x2ed40d280090366 0x6619083dd0692)) (q (w 0x41403a81550885 0x231c05e81e7002e 0x17e421e82750856 0x179c2f285c30b02) (w 0x28c14f80210766 0xf0c67a807b06d6 0x2dc3a4815107ba 0x24400480b31762)))) (q (q (q (w 0x8600c84c90656 0xd4c2208169002d 0xf0c0a88021065e 0x33d45d8874900f6) (w 0x2405b80b30122 0xaa2010c01907ba 0x27aa03ac153065e 0x2f65fc83890526)) (q (w 0x13242e0884900ea 0x1d60a981ed04ea 0x24405e8353160d 0x6426483dd016e) (w 0x60a05ec0090042 0xf7403a807b0756 0x2dc01080190992 0x2d8405e80910012))) (q (q (w 0x107c5c485bc80eb 0xb34175838f0e96 0xd32082c4c906d6 0xca4196832f053e) (w 0xc4c33983c3020a 0x8405e806500ea 0xd24048836b0146 0x13241ee8009016e)) (q (w 0xd241ee8bb50032 0x24242ff8bf48033 0x115c28540218682 0xe3403440658a1a) (w 0x2465b085c880eb 0x219a05ecb610539 0x2d84469410596c2 0x54e5b0841882a3))))) (q (q (q (q (w 0x4a0aacb6110d9 0x2d84007401396c2 0x5a65b085fc801f 0x26ca0d2cb61101d) (w 0x2d8421441b396c2 0xa765b08a1284e7 0x1aca154cb611531 0x2d8430f431396c2)) (q (w 0xcae5b08b388643 0x2bb2196cb6106d9 0x2d8447a434996c2 0xe265b0859c86db) (w 0x2c721c7cb611159 0x2d8414143a396c2 0xece5b087128507 0x269a1eecb611219))) (q (q (w 0x2d8417f441996c2 0x10a65b08a9e85ff 0x23c20c1cb610305 0x2d841f1442b96c2) (w 0x19e5b0806687c7 0x313a221cb610cc9 0x2d8440a446196c2 0x13a65b08b92897f)) (q (w 0x1cfa285cb610f4d 0x2d84390454796c2 0x44e5b081128ab3 0x2722218cb610861) (w 0x2d84434458196c2 0x16f65b08c048b3b 0x1dfa2e4cb611199 0x2d840e045e596c2)))) (q (q (q (w 0x5ae5b0816a8383 0xd6a1cecb610739 0x2d840d7435b96c2 0x3de5b080f6835f) (w 0x12da163cb61058d 0x2d8436844b796c2 0x10e5b080428bcf 0x312260cb610981)) (q (w 0x2d8412b40c596c2 0x17f65b086a484af 0x245212acb6104a9 0x236c13845ff96c2) (w 0x19603285088c0f 0x1d7230fc0630d75 0x9f4248466580c6 0x9f4060449184fe))) (q (q (w 0x22541dc40c184fe 0xf644e786ba8ceb 0x1a0613f827d0922 0x4fc32885bd0ed1) (w 0x9e435d812d0276 0x123a352c12b0e86 0x123e17489f9181a 0x2a02332c6650d75)) (q (w 0x1ca434c8197049a 0x3bc07a80e5025a 0x1ace3ba8743017e 0xb5a368c6770f01) (w 0x1d84371c2db0c92 0x215c3b884570a4a 0x228c05b86648e27 0xb6c14d86870772)))))) (q (q (q (q (q (w 0x9e426a85250ec2 0x19963b887130e1a 0xdfc33289ab0ef1 0x1a1e22b86e28ccb) (w 0x14943b046658cca 0x19963b886650e27 0x242a0d2c4150349 0x14943b8441586f6)) (q (w 0x316c34c47218ec2 0x189c46e86bb0e52 0xee42db80a3016e 0x221416d86650ed2) (w 0x1cbe3ac87208c4f 0x115c4b2826f0f01 0xb6c14086270eea 0x183c2ee85930e42))) (q (q (w 0x19943b487f30bae 0x1cbc13d877904fa 0xfd419786748c4f 0x1aec09f89590ceb) (w 0xb2440880bf110e 0x1d0c26682e90c5a 0x1c8416d86650ed2 0x1aca316c6270eba)) (q (w 0x19d41cd870d03de 0xdc07286bb0272 0xb2c29b80bf110e 0x1bec17a85b705d6) (w 0xb6c313875d0c5a 0xdfc3a187790e42 0x1aea09cc6650ed2 0x2fc44389290cea)))) (q (q (q (w 0x22842e48537185a 0x13242fe8d2905d6 0x1da41bf874304f2 0x1416d81390cca) (w 0x18c4f2870c85eb 0x1aec09c80570ca2 0x4e617a875d0fa6 0x4e417ac0b70fdd)) (q (w 0x172637d85b68273 0x1bec09c87590b6d 0x17f607881b08273 0x249a09cc1390e41) (w 0x1a2313c27f04fa 0x4e429681c31242 0x28cc394462d8e42 0x1d0c031813f0482))) (q (q (w 0x1d9406085f30b86 0x118c1f342418272 0x1ca4341888d0f1a 0x13243ba875d0136) (w 0x1aec2b280b71356 0xa04585870d0482 0x1d941fd872104fe 0x52c519409b8272)) (q (w 0x170c04d83570e52 0x18b43c080c10be6 0x1da409c87650e86 0x17cc09584168137) (w 0xfd403483d11086 0x9fc13c827d0bce 0x1c8409c87650e86 0x1ca431687810136))))) (q (q (q (q (w 0x18c4034832a8183 0x32bc00184570632 0x26c0608357041e 0x26e09c82790e42) (w 0xcbc3c080830639 0x9f413d84450386 0x1a404d87790502 0x1e02041c1390632)) (q (w 0x52c31383fb0386 0x1a40418769066a 0x26c3bc87650e86 0x4e43ba80030632) (w 0x20c22b830c8107 0x187a041c3570272 0x8841dd40c1816e 0x133c5a688b48297))) (q (q (w 0x892120c7210106 0x1c3439082410182 0x83c0018083099e 0x27d436840838ce2) (w 0x12fc3b486511546 0xca42ac832f02aa 0x4e43b2874304f2 0x1d7404187290136)) (q (w 0x1a94051823a8183 0xddc3c283b90d76 0x20c394827f04fa 0x1722120c1390eca) (w 0x1c26680c105da 0x30639082410eba 0x124405f88270d75 0x121c30985f107b2)))) (q (q (q (w 0x9f40608775032e 0x20c394827f0502 0x30639081390eca 0x4ac2f8883d0d31) (w 0x2dc09386810a96 0x1d9404187290e86 0x1e02120c7210272 0x12044b2849b0f5e)) (q (w 0x1de4140827d0eea 0x34bc12388570136 0x12442f785f111de 0x1d0c12086bb0d4a) (w 0x4e43b280830e52 0x1bec2db80c10e1a 0x306390875d000e 0x14943b080690889))) (q (q (w 0xc743b4832f0ee2 0x12442f785d90fe6 0x4e43b2827d04f6 0x30418c80830e52) (w 0x2a42120c09b0ef2 0x19442f981fb0b86 0x55c0ac83d90d32 0x2dc4138127017e)) (q (w 0x1de43a1827f04fa 0x1d9404187290136 0x1c4c12086bb0272 0x2fc41387608107) (w 0x175c44c83d90a4a 0x9ec04187690fe6 0x4e43b2827f04fa 0x1aec04d87790182)))))))) (q (q (q (q (q (q (q (w 0x1dc2041c7710482 0x934470409b8a42 0x20e04d80828183 0x26e04180a5014d) (w 0x1b7a053c65d0889 0x70a09cc8b31962 0x149403b824180d2 0x1d4c1e58319044e)) (q (w 0xe4c09c427990ca 0x1d6c246856b0273 0x65c23e831904f2 0x10a4275427995c6) (w 0x123433b875a84f7 0x9f618c847d032e 0xfd44df82470f5d 0x1d6c34b82d304fa))) (q (q (w 0xc6423e8197091a 0x1ae41f1856a84fb 0xfd428480630a36 0xf54103874d06d6) (w 0x17c411885c71a0e 0x23cc30a86130aee 0x1d14296827d0936 0xf2c347869705a6)) (q (w 0x11f40cb848d0eb6 0x4dc21142318632 0x20cc1d4866d16ae 0x2fc0ef85cb0dbe) (w 0x36c07180e701be 0x97c27f820f06ae 0x77206fc79d048e 0x133424741df83fa)))) (q (q (q (w 0x90c559849684fb 0x6b41778caf1562 0x9fe0e28204835b 0x1b9c2e58a890731) (w 0x133c57f81828503 0xf56412807a863b 0x1ae216ac2d5023d 0x190c339864f026a)) (q (w 0x1f1c09087e8826b 0x1f92090c2470ed6 0x35416a43d9901a 0x2b406b812885ab) (w 0x22cc658886287c7 0x11dc08f43938726 0x14cc1b144238106 0x7fe0ff860486c7))) (q (q (w 0xa8223bc5610f41 0x225c42242a18106 0x5c2109c21305ae 0x84c03b82d71126) (w 0x84e292852106fe 0x2352240c1d31261 0x302243c7a51932 0x10f2060cc5b10be)) (q (w 0x1282246c81d18f2 0x1f14246448f87f6 0x424338448d8f86 0xb4c08c8b868213) (w 0x47c02e809a8233 0x326437d87a48923 0x12862968538892f 0x165a28dc0830add))))) (q (q (q (q (w 0x20c37545398106 0x158604185ce8ab3 0x159a145c0830515 0x20c10d45678106) (w 0x15ae04185c48437 0x34a01ac0830069 0x20c4cc40d38106 0x59604181648adf)) (q (w 0x12920bcc08302f1 0x20c5f844a58106 0xc604180308b2f 0x3422b6c0830ad9) (w 0x20c22d40d18106 0x16de0418a0088b7 0xefa1e4c0830791 0x20c47443bf8106))) (q (q (w 0x976041825c8b8b 0xa025c0830095 0xe6400140838632 0x37e06f88ea8b93) (w 0x20c5ad810b07a9 0xf522e7c3bb0f1a 0x173c041810b016e 0x89e11380768107)) (q (w 0x6f21eac531085d 0x14f418e41bd8236 0x8562678214863b 0xc32217c11b0259) (w 0x1d4580430d86ae 0x316062844680eb 0x142a113c835044d 0x1434047450b869e)))) (q (q (q (w 0x5ae297816a811f 0xfca1adc34f06b5 0xbac0778d450032 0x197c41c87da8b9f) (w 0x4cc5818ccb114a 0xc6439c87530d4e 0x167c03d80e5017e 0xc099c0770a4a)) (q (w 0xca22cfc2db0632 0x442cf84c9065a 0xaa22cfc37b05d6 0xdfc17580110992) (w 0xbac29b863c8baf 0x1f322f7c3190006 0x1ea309c12d0826 0xaa40e084d10ab6))) (q (q (w 0x184c2eb85370022 0xfc420e85cf0bde 0xc64001837f05d6 0x2abc3e780408ab7) (w 0x24c45a88489106e 0x1415481c109a2 0x2418c80030022 0xdfc2e782eb07e6)) (q (w 0xa442ad84370bae 0xbac1f883f306f6 0x227c193400986fe 0x14dc0028009053a) (w 0xc6a004c37f05d6 0x1dc1fa82a909a2 0x184c18c80030a6e 0xfcc1bd81550b9e)))))) (q (q (q (q (q (w 0x104c11a801107ba 0xfc400484110bde 0x4ca004c37f05d6 0xc6400180111146) (w 0x1fd426482930522 0x1cea099c00905d6 0x1c9c39e87410d42 0x18d42a48590846b)) (q (w 0x8d411685af0b72 0x141c1d28511040e 0xe6c22b84c900f6 0xf3c18583bd1252) (w 0xfd40968037017e 0xdfc2e7800d0d16 0xbac0998321004a 0xc6400180110b3e))) (q (q (w 0x115a14ec00901ca 0xa7405e83d7130e 0x34072868b0266 0xc6400180090b3e) (w 0x26008837f0b9e 0xbac00283a90ad1 0x1341cd41338992 0xdd405e832d114e)) (q (w 0x4400282570032 0x136175843b0012 0x10fc301859319b9 0xee405180b7028e) (w 0xcb43df8375080e 0x1a9c5fc832f069e 0x148439c87e1009a 0x24008813300ee)))) (q (q (q (w 0xaa2026c4c91a52 0x44026853f01ea 0x1912026c4c905d6 0x2a02099c64d144a) (w 0x1ae435b8147828a 0xa7607780bf0012 0x2402a81470c99 0x18a43f8829d017e)) (q (w 0x9402687f1053a 0x197c54387e0828f 0xd7464c8521178e 0xe6c249832f10ca) (w 0x134004814700f6 0x148400d4147806e 0x20bc3fa80bd0af6 0x24175801109a2))) (q (q (w 0x7bc4d0401b817e 0x32640a287390fc2 0x13400480bf0a42 0x21940a3801b00f6) (w 0x6e077812d0012 0x148403b88270fed 0x8141a441458a46 0x2a345864147833a)) (q (w 0xbac26881470082 0x1040a2807a8083 0x10600d804d0012 0x142b48563116d) (w 0x1c7a0a2c2eb001a 0x158c1f981478032 0x24175800d000a 0xdd46b883ec840b))))) (q (q (q (q (w 0x1fd419484bf053b 0x241758145040a 0x104008801b009a 0xbac14e81448637) (w 0x1fd400880bd0012 0x10418d84d1105e 0x6e02682eb0036 0x95c0a283750bd9)) (q (w 0xbac00884d10fea 0x6c072804d0012 0x4453f82568083 0x20b4192425785d6) (w 0x95c00c88a6853b 0x3940048005040a 0x1040728009028a 0x1a8464e401b8036))) (q (q (w 0x2f1c0c2807b0cf6 0x6841894041827a 0x10602082470486 0x10409882a70c21) (w 0x64002893107ea 0x240c1ee40418022 0x173c02680408263 0x4c40c781ad06ea)) (q (w 0x14fc1f889cd0032 0x6c38c80f505d6 0xaa2020c0110012 0x14fc07a804109a2) (w 0x6e17580110036 0x3f400c82830775 0x4438c80f5139a 0x10600d800905d6)))) (q (q (q (w 0x54c14182050539 0xfcc1f880fd0032 0xbac0068011116e 0x10400d85310012) (w 0x1cdc35a8152809b 0x3f40a383ea81fb 0xbac0068011000a 0x10400d85310012)) (q (w 0x10400481d9009a 0x2600d8531111e 0x2429d8ced1949 0x14ec51a800902e6) (w 0x131426583668037 0xee408985030522 0x1e0c58d818d09ae 0x10605c82ad000a))) (q (q (w 0x2c6c0c68b050625 0x1060028041099e 0x1365a080b90775 0x8942b285050771) (w 0x13602680270172 0x218a07ecaf70e0d 0x1c1c07e819d0df6 0x14943d484cb009a)) (q (w 0x1e0c2de404d8fc2 0x4b409d87c70cce 0x1d6c08d812b027e 0x1f1c45e843e81fb) (w 0x1c4036832f02b2 0x1a0c03d801f1876 0x1c059879715f2 0x1e457580e910c6))))))) (q (q (q (q (q (q (w 0x7e06f88eb041e 0x7c3698af90b91 0x71413885c11092 0x1d6c0d187d5048e) (w 0x200c38d401f80a6 0x1ea40da83b90f72 0x16e405180a910b2 0x91c05f827113e6)) (q (w 0x66c00f823f11d6 0x83c1ab87070d1a 0x14e00185c90eb6 0x115c3c683bb0619) (w 0x6c407680e910c6 0x1c1c00f80530da6 0x97c076820a803f 0x2b405983db10c6))) (q (q (w 0x7a054c20f06ae 0x1b4c38380a90bfa 0x50c346401f80a6 0x1b4c0d880db0d5e) (w 0x7e3ad801f01fa 0x14e07680d90049 0x27741fa8d8702a1 0x1ee43698227088a)) (q (w 0x7c3a0862b059a 0x1b4c346813706c2 0x215c03d40a98eb6 0x134115807a81fb) (w 0x102a098c6d30227 0x1ec36981310152 0x1bdc41c40a9809a 0x7b43a086af004a)))) (q (q (q (w 0x55c06241318eb6 0x4c63c18131026f 0x1b944df82d30f2d 0xe4c1fa86af004a) (w 0x2a40988667183e 0x1f9c026807b1922 0x1ee400f87410d26 0x4c605685f48153)) (q (w 0x6340028b050305 0x4fe0c684cf1032 0x1d520a1c47b1139 0x8c67a41459246) (w 0x51e10388468047 0x256a0a8c5231089 0x14942274185893a 0x21120b7c5cd02de))) (q (q (w 0xa1c14685251902 0x21c447b419d8b9a 0x21cc20e89c48343 0x14ec0d5883a8347) (w 0x6b619e825c8357 0x189458a845b09b5 0x47a0dac4a70bba 0x66406784dd0b12)) (q (w 0x5d40bb809b0a36 0x161c30482a5036a 0xfe412e85b70516 0xcd41e383c507f6) (w 0xb3a067c06100ba 0x16320bac43f10b6 0x1c9a043c09d010e 0x4f204ec74b01aa))))) (q (q (q (q (w 0x31c33f417783fa 0x6661738c34818f 0x1a5a0dac383121d 0x5066b1864f0282) (w 0x7920fecd050f7d 0x1d520f1c1e308c2 0xd9409642058462 0xb9409585bc8417)) (q (w 0x4ec36f420b8416 0x4d200bc5cb002e 0x3a105c3650416 0x2541c6422b84ca) (w 0x7760ee807a812b 0x82e1b2820b0f99 0x192118c51106cd 0x97e1bb82578a32))) (q (q (w 0x240c1538019076d 0xa2e100807a8507 0x1ea146c2a70179 0x10cc03d419b8336) (w 0xa962458556853b 0x1ea153c31d00f5 0x20143d542a995ee 0xab44d087c6855b)) (q (w 0xa140b78498859f 0x121c2f042e7802a 0x7f629281fc85d7 0x10fa18dc1e711ad) (w 0x171218ec331080a 0x215c4f043258b6e 0x34741cc43278236 0x46c585887686cb)))) (q (q (q (w 0x4ac538813486f7 0x5ae263816a8727 0x25ca1cdc3fd10c1 0x34dc03d43cf8a5e) (w 0x19a427b8d8e87b7 0x16ec2d7885910fa 0x9c21f5c24f0b72 0xfc624d83ed93f6)) (q (w 0x3f21f9c2830831 0x226c05e441380c6 0x146c2f14419897e 0xb2c0b8437386e6) (w 0x1ea219c37f074a 0xfd404741cd839a 0x244666443b965e 0x2e417786da88b7))) (q (q (w 0xbbe3f78537110a 0x10da230c2010979 0x237434582e3051e 0xb6c1bf800d0fa6) (w 0xbc4dc8956851f 0x6d436f402f87f6 0xdfc07b88a90ad2 0x70426682e90012)) (q (w 0xc644ac886f0e8a 0x6d627e856481ef 0x289c1b88209010d 0x158402585670922) (w 0x5d406783f904ba 0xf1c1e2805d00c2 0x33e46f872c810f 0x5d621f88411051)))))) (q (q (q (q (q (w 0x183c29c86170231 0x8ec2c583f709f2 0x46616987ff12ae 0x132c2768459055d) (w 0x28c031807b0776 0x2f1c3e4865f0232 0xcdc26a85211096 0x46619783310666)) (q (w 0x1ec26582010691 0x197c03186a70302 0xb4c2ef805707fa 0x4642908bc70ee6) (w 0x150c0b5835d10a2 0xfac5194119831e 0x4641ae8c9d07f6 0xaf41fa81c28233))) (q (q (w 0x1ec120807715ce 0xd220b5c52d1616 0x8040c0c4cb1376 0x2b9c03d80570c9a) (w 0x1cac08d854d09ae 0x44a0e0c16b0e5a 0x280c6c7411382d6 0x2eec3ff85f10146)) (q (w 0x215c0fb807b0b16 0xfec12780d50a1a 0x2f5c32981fe82d7 0x113c0c042098996) (w 0xe640c0c2090402 0x7fc5db420980ae 0xee20ffc75f0996 0x9061b5823b8146)))) (q (q (q (w 0x1ec0cb85b305aa 0x93c104879103fe 0x5ae03b816b07f6 0x135c0b5832f0bd1) (w 0x93c60b83fb00ee 0x44e08c81c10226 0x14b42c24119977a 0x104c3c3416b8f0e)) (q (w 0xcbc19b81808383 0x826214818083ff 0xea402b87670cb2 0x4643c384d70732) (w 0x4640b5854d0226 0xaba089c11b0226 0x12c1dd83c9056a 0x5ae5268c9c8233))) (q (q (w 0x93c1fd8a5b1931 0xd74031807b02d6 0x904400416b90a2 0x9063fc88590ffe) (w 0xad415786d50d11 0x17e441080870792 0x177c1fb83f90482 0x1f2437c833505a6)) (q (w 0xea42908c99178e 0xfec2ef408781aa 0x21c3f0833505a6 0xd742908c99178e) (w 0x2142043c45910a2 0x21c03d825d80c6 0x2ef4425811302d6 0x28dc0fb85ba810f))))) (q (q (q (q (w 0x7bc0e18797049e 0x215c03d80630f26 0x2d020b5c50d00d2 0x29341cc42d5982e) (w 0x5ac03b8b4505aa 0x5ae0438113064e 0x61421f84670419 0x1a40e1874107f6)) (q (w 0x33c39d852500ee 0x83639c872d0e7a 0x163c1b585d91479 0x462171c7ff076a) (w 0x17e441082e30146 0x1c143eb83a90482 0xfe402e80610082 0x1fac19a85df07ee))) (q (q (w 0x169a08cc7e71006 0xfec52d811b0ffa 0x8340e18119049e 0x18fa08cc39900d2) (w 0x21e412788ff082e 0x70c3c887930f2e 0x46610680690232 0xaf41fa81c305a9)) (q (w 0x5ac106811900ee 0x60a08cc0870226 0x2764312416b842a 0x346068855912ea) (w 0x19f2106c24f13e5 0x212402e88210096 0x184068820d1a5e 0x5d424e84050806)))) (q (q (q (w 0x1a40e187b9049e 0x12143c387b50e62 0x1ecc3d886ed0f5a 0x21c08c87990382) (w 0x215c25540878226 0x21c3c4811b119e 0x15c104865a81a3 0x135c25583a90ed6)) (q (w 0x1efc16287890236 0x200403f83728227 0x34bc02e85f100c2 0x93c1cb83ff0892) (w 0xea437881c30f8e 0xb143d5878900d2 0x1f0446781130f86 0x1ccc3df82ad01a2))) (q (q (w 0x59c13d4087810e 0x132c32f89e50402 0x44e1ba8c8081a3 0x1484089805701a1) (w 0xe640438365013e 0x44c2f640d19096 0x289c28983ec8233 0x46608c82b50b2e)) (q (w 0x107459788a51155 0x8ac08b417587ea 0x35e40af80e5008a 0x3c165804706ea) (w 0x3264298817504aa 0x148422c85cd03b6 0x46437a4045831e 0x1f84127849d0186))))))))) (q (q (q (q (q (q (q (q (w 0x2f1c02b865f008a 0x46c22c85cd03b6 0x21c442835d031e 0xcd429086f90f92) (w 0x212c1cc80d11932 0x115a022c34310a2 0x33a2023c26f149a 0x1a6c27182550586)) (q (w 0xbbc4a88195017a 0x3461bf82db09ae 0x10ca08cc4cf02d5 0xb6c42983f50eb2) (w 0x46422b823b02d7 0x193406880bf032b 0x1dc16d86fb00ae 0x46c39c80cf0a4a))) (q (q (w 0x197a067c37f1616 0x18402b856f032a 0x1be43ee8527066a 0xb6c37d83a91616) (w 0x237414040d186fe 0x87c16b4195899e 0x10dc05c819508ae 0xdfc1f787ef12a2)) (q (w 0xb6c02384d70df6 0x6ac24d81328383 0xa040ca87ed0cce 0x4ce267813f0232) (w 0x3040b583350d55 0xee410980a301ca 0xb5c10380bf05b6 0x704099875908ae)))) (q (q (q (w 0x1bec02380d100ae 0xdfc585811b05b6 0x3060438045019e 0x8b2068c1750385) (w 0x81c28880bf0d22 0xdfc1d2850707de 0xa841df834c8267 0x184066811d0ade)) (q (w 0x2304697405d80ba 0xdac02e89f3075e 0xfd420184050266 0x115c3ed849d0186) (w 0x3445a0824f10ae 0x149419a87c90df2 0x33c06080770f4a 0x21c022837f1616))) (q (q (w 0x93c061877680bb 0x218c0b78b9907ea 0x1cac43981a30ef6 0x2c0088015050a) (w 0x46c585805d0512 0x176043804506fe 0x1142030c21f0fdd 0xe62060c2db0a2e)) (q (w 0xa3c22b405d80ba 0x18405c82d70dce 0x1d7c06086fb0fde 0x33611d811e80c3) (w 0x1e42030c11b00c1 0x1ec373803111ba 0x2b6c3f781c10172 0x1bec396878b017e))))) (q (q (q (q (w 0x2e63af80c10f2e 0x1fb40518c6f10a5 0x4fc08c83b9032a 0x1bec16d875f0236) (w 0xfd44728548819f 0xe940998511040e 0xdfc22b8c390efa 0x1d7c060879705b6)) (q (w 0x2eec2ba80cc81a3 0x2e406880cf00f6 0x1e4c0608797049e 0x1d7c08d82db00c2) (w 0x1743c782c50e5a 0x233c022c087008a 0x1741bf837a80bb 0x2a52030c045010e))) (q (q (w 0x6ac34584370332 0x133c37988dd1196 0x2e616d837f027e 0x10943be851107d9) (w 0x135c37d80b908ae 0x1dac06087c7049e 0xb1408d88770e66 0x11402e87bf00c2)) (q (w 0x13d41794045810e 0xb9a02ec9e70802 0x2a0a030c00b0022 0x1344092881f0046) (w 0x15ac0bd84a48047 0x2e60f88020810f 0x33624e840710d5 0x1ec46628b3f0fb5)))) (q (q (q (w 0xb1c58481e0819f 0x130a068c0c5088e 0xd3c2c0844508f2 0x67c03d411b8992) (w 0x5ae0c6807a823b 0x1ea0b7c1e500f5 0x74c2694175834e 0x636268807a82f7)) (q (w 0x1ea0cac2b100f5 0x74c38f41998a3e 0x69e544807a833f 0x1ea0d5ca8b00f5) (w 0x29bc03d41db960a 0x7c62ca807a83cb 0x1ea100cb7d00f5 0x22bc03d4209911e))) (q (q (w 0x856515807a841b 0x1ea115cbb300f5 0x284403d423b923e 0x9ee0e9888c8483) (w 0x6ba150c1d30afd 0x124c03d41af83a6 0xad6392807a8563 0x1dba15ecd1d00f5)) (q (w 0xbfc03d42c383a6 0x74e0e985a88597 0x1ea0c1c18300f5 0xeac03d42d5886a) (w 0xb9e221807a85c7 0x1ea085c10b00f5 0x1ac03d42ef8612 0xbce1a4807a80d7)))))) (q (q (q (q (q (w 0x1ea17fc60b00f5 0x179403d430990aa 0x6a60d4807a864f 0x1ea199c5f700f5) (w 0x95403d43378a8a 0xd262a7807a84ab 0x1ea1a6ccf500f5 0x2a0c03d40b5816a)) (q (w 0x77e0ef807a86cb 0x1ea090c12100f5 0x10403d404d809a 0x78e0f1807a8083) (w 0x1ea0bbc17700f5 0x7fc03d413f827e 0x46608c807a83ff 0x1ea0c0c18100f5))) (q (q (w 0x11c03d40238046 0xdc622c807a808f 0x1ea0e0c1c100f5 0x82c083407b88c2) (w 0x1861448060820f 0x1721b9c4b1167d 0x304034405d89e6 0x1b5405e437b8386)) (q (w 0x14ec13e43978dfe 0x111c14a861084fb 0xdb41c943998896 0x55c2ff436d8256) (w 0x27c08980bc8727 0x41608284448227 0x4b21d2c3d90d89 0xebe3a283ab86da)))) (q (q (q (w 0x5414281f1002d 0x5e1d5800b0022 0xeda0d2c2930349 0xf2c38b81a5051a) (w 0xa4416e8320834b 0x14d42b241a5834a 0x2124492867683e3 0x2f942b985c10936)) (q (w 0xfd424d8940850b 0xa14123880b0f5e 0x1b1436786bf050b 0x1af4068428d8d72) (w 0xa46464860481a3 0x13aa16ec21702d1 0xdfc20a43218646 0xc8c26482dc8647))) (q (q (w 0x5ac0ed818285bb 0x4a40c680d7069a 0x47418d40d78a96 0xfec1f58013146e) (w 0x1f8436587b10b9a 0x188429087390ea6 0x63c0c6827d000e 0x47646786210562)) (q (w 0x49c06b811902c5 0x1c208cc11d0612 0x2240b084bf1062 0xac14b827300a2) (w 0x14c400386ff072e 0x146132818d0aca 0xad432f87110af9 0x1440af86a707fa))))) (q (q (q (q (w 0x1d4c3b987bf17b2 0x326442585210e72 0x1c0c685650e2e 0x2444281a680a3) (w 0x7c43b98007031a 0x1444258521031a 0x13c03840518232 0xac0b18831097e)) (q (w 0x1bfc09380d7052e 0x6ac00380b7072e 0x6342b285310306 0x246c0d3411d83b2) (w 0x6ac0c680090402 0x14408e81f103b7 0x1460c68119000e 0x225c0d3411981fa))) (q (q (w 0x4760c68cd70012 0x79c12a80210c99 0x6341a482f283e3 0x1ccc0f887308403) (w 0x7c639d873d0e82 0x99645e884f0d5d 0x177c1fa81610229 0x40616681010072)) (q (w 0xda418781610111 0x1fd41948aa31186 0x199c1a082650202 0x1d2a044c75b0f72) (w 0x4063aa864f0042 0x4563d985d10cb1 0x23fc17d82b905b1 0x1c3c4268795117e)))) (q (q (q (w 0x4541fd80d50bd6 0x16fc42c887d1176 0x28dc12785b90b76 0xb418c80890202) (w 0x11fc45f4089874a 0x1ba41fd85eb1342 0x1d5c3f187b50fd6 0x31a044c3a50112)) (q (w 0xffc2b089f30136 0x1bd445f833f05fa 0x1f1c156865b049e 0x1bc43dd87ab084a) (w 0x7c4044874d0f86 0x79c1348255074a 0x1bec0d3802d0402 0x4740c68cd7083e))) (q (q (w 0x14408c8457000e 0x46422b811d0a9a 0x634028841f000e 0x35c03581628113) (w 0x2dc413834d024e 0x352a035c0070df6 0x1940b18519085a 0x9540b780190446)) (q (w 0xe4170812904d2 0x21d40928201007e 0x1ac2b48215001a 0x1c20f81db01fa) (w 0x360c680510112 0x49a01cc3eb146d 0x3409587cd0612 0x1ae43a812480a3))))))) (q (q (q (q (q (q (w 0x8a044c523020d 0x82c095818d00d6 0x235c2e982d48047 0x4740c181770692) (w 0x14401184570112 0x34003820b031a 0x1bfc18f85ec801b 0x335c0d3884b00a3)) (q (w 0xac40c7827d027e 0x6343e5818d0c42 0x1c04014820080d7 0x60c19489dd0412) (w 0x63466b800d0a16 0x87411080988053 0xe7414a8367074e 0xfa41f283e1088a))) (q (q (w 0xf6c0d388850ad2 0x335c01485350012 0x82403581cd031a 0x142c0824029801a) (w 0x3ea04cc2e50dfe 0xe740aa80bd19d6 0x1bec14d8283034e 0x34014806b039a)) (q (w 0x107c2a6818d19ae 0xa40c6856506fe 0xd341c781d08137 0x6ac0c686fb016e) (w 0x4a4110816e818f 0x15a410a8875007e 0xa404d81db018e 0x1ac006818d039a)))) (q (q (q (w 0xa401180168053 0x2f2006c00d00d6 0xb2a00bc09f063e 0x34011c18d19ae) (w 0xfe097800c8053 0x6340d380171095 0x26d401f85350012 0x85c01481cd001a)) (q (w 0xa401f8535031a 0x63466b800d136a 0x8c05785348053 0xa400389b503b6) (w 0x802011c00d0632 0xa6006800f1192 0x335c10a86fb034d 0xdf412b403f831a))) (q (q (w 0xdfc014803e80d7 0x8c00389b501fa 0x22cc4d1400d801a 0x67a011c0b30252) (w 0x2dc41384810126 0x2b410884808053 0x1bcc0568a44807f 0x72a049c12b0c32)) (q (w 0x8ba04dc14f0272 0xe5c42540c7907e 0x133429783cf00c2 0x35e006818f035e) (w 0x1ec43f083fb0071 0x6bc64c852103de 0x2cd4467800d031e 0xe61ae886501ae))))) (q (q (q (q (w 0x2b0a06bc7f50981 0xbb419480d7068e 0x34266850d00c2 0x8440da806481af) (w 0x35c36d88930706 0x1ce435b852500ee 0x133401c850d000e 0x3ee01c81c681af)) (q (w 0x38421b830b0651 0x8441c2806b0592 0x24174801b19c6 0x13342868061000e) (w 0x3863b1841880d7 0x28c02a864f05be 0x1d6c3a58227005e 0x18400686b90e9a))) (q (q (w 0x382017c4cd0a1a 0xda428c837709e2 0x1843fa8329017a 0x338c17684cd0a1a) (w 0x35c03582270df6 0x143403080fb000e 0x102a05ec4cd0072 0x274a070c6d305be)) (q (w 0x93c28681f705be 0x4060f78a370b76 0x38408082df07b1 0xb7c47640e1801a) (w 0x1ac006802f01c2 0x2f401c80d701f6 0xbc16f83cc805f 0x212a017c00d017a)))) (q (q (q (w 0x6bc01780398132 0x197a035c00d031e 0x1844222805506a2 0x1ac42585210dfe) (w 0xbc006818f035e 0x299c210406b966a 0x184017850b113a 0x2f6266806b0a1a)) (q (w 0xbc404683a30589 0x3dc00d8173081e 0x340d7800905d2 0x1ac01784cd000e) (w 0x130418883bc8037 0xe740aa86db011b 0x153414d86fb0506 0x1434030802f000e))) (q (q (w 0x6c05e84cd00d6 0x5540468ce281af 0xa6c37d8283073a 0x2f400d80d7044e) (w 0x1c035850d00c2 0x1f3400dc02f099a 0x1cc66b836c805f 0x133400d802f075e)) (q (w 0x6941c085cc8037 0x24003884b0a42 0xc43f0402f8036 0x2f1c290855080c3) (w 0x34432802f00d7 0x2400382eb0036 0x157429881a2811b 0x23400a872b0ed6)))))) (q (q (q (q (q (w 0x6c003800d0012 0x25c40d68440811b 0x29402584fb0ace 0x16bc42487ff1386) (w 0x206c2dc85c10ff2 0x1a1417c805f00b6 0x1f243df87b11012 0x212c29083970df2)) (q (w 0x3400d8c99178e 0x2cd4046886506ba 0x21940358c988097 0x12a02dc01b001a) (w 0x84a025c05b0686 0x1b6c2e6855d0346 0x241bf88970de6 0x6c22b8007001a))) (q (q (w 0x640a1405b8096 0x115c046c26f00d7 0x35e00d804b017b 0x75c2b681eb02f9) (w 0x217428740e182ca 0x1c9c03f807d1b1e 0x16c4287407d8e96 0x47c6c9858b010a)) (q (w 0x1d2c04e872700fa 0x25d416881b880fb 0x186c1e9896d087a 0x169440388991092) (w 0x94403e80e10b46 0x12741fd81b704a6 0x1b7c01680d70eb6 0x1d2c29280770df6)))) (q (q (q (w 0x1d540a2874d013a 0x1b743a787570ea6 0x16c00680070e4e 0x1da03ec01b0096) (w 0x21639c8525017a 0x1bf4235846f0c19 0x86c21e40bd83de 0xcec424887d01af)) (q (w 0x295c311861d067a 0x1fc1e940f789b2 0x15b43fc88590846 0x35a02fc05f01a6) (w 0x17c2fc86350606 0x3dc23a847302fa 0xfec11a825b04b2 0x7bc0428741093a))) (q (q (w 0x1cf439c87330e62 0x3436c87350e76 0x1b54035841a80bf 0x12c02d845704de) (w 0x216416c406b8036 0x16e43ca833d0676 0x93c426802d01aa 0x180462287b3146e)) (q (w 0x363a03fc7c10fce 0x158444c83f706de 0x1c2408f833d0b16 0x15c434685b7014a) (w 0x38424f846b030e 0x1c1401680bd0dfa 0xb60f781970fae 0x92c01688070905))))) (q (q (q (q (w 0x320c3dc8a810492 0xb6006819703de 0x93c22e87950f59 0x1c2ae802d0062) (w 0xb637d800d03de 0xb3c01687c900c1 0x153437d807f032e 0x3418c81ef00d6)) (q (w 0x16c03e805f000e 0x31a016c01b0096 0x2343f58061849e 0xb462c86e90f4a) (w 0x3402d807d00be 0xb6025801b08ae 0x5c400481430835 0x1d4436a80190422))) (q (q (w 0x1b3401886d304de 0x1ae435e86cf0d8a 0x12c01686b70d8e 0x3400d800708ae) (w 0x1a5c1fa8714805b 0x190431a80cd0952 0x14243ad85111312 0x225c1c2844d0942)) (q (w 0x241bf86df0422 0x2c040e1404b800e 0x8441c284a080b7 0x5cc0b884b280bf) (w 0x23ec003800900be 0x1bca02fc5170a5a 0xf54017406b8aba 0xbe0168039005a)))) (q (q (q (w 0x245dc88851095 0x28dc3f04039800e 0x1f63fc85b90a42 0xd441dc80a31915) (w 0x17b41b384450742 0x212c00686ff0c22 0xe443281ef00fa 0xbc016800d06ba)) (q (w 0x240c1b3402f9932 0x115c13786d70032 0x17c28b852d0312 0x68410985cc8033) (w 0x1c004837f112e 0x6c22b802f005a 0xfcc01281b68073 0x153414d839d07ea))) (q (q (w 0x5143ad809d093a 0x1c9c3a287570eaa 0xb40178019001a 0x324203ec0390036) (w 0x2f9454085bb1362 0x144401281bd046a 0xe741b383f507e6 0x7bc14d82e50506)) (q (w 0xbc00c854d001a 0x1f401c801b005a 0x18d428889de80ff 0x16bc1b383f50d56) (w 0x8bc141839d0122 0x154127829b0cc6 0x316437487eb0f4a 0x1f403f877b0e7a)))))))) (q (q (q (q (q (q (w 0xbc00c800d0072 0x2cd4017c01b005a 0x62c5928be68073 0x64415d801d08d6) (w 0x93c18086f50b42 0xe400c86d30452 0x1b3c36681ef032e 0xb401786b70d72)) (q (w 0x106a00dc00d0036 0x6a00ec05f0daa 0x300c26f402d8f9a 0xb41d7836d0276) (w 0x6c0958007085e 0xb41b68072805f 0x6c01786b90d7a 0x6c0458c9c8037))) (q (q (w 0x20fc0ea8a36805b 0x1efc3d883fb07d6 0x219412785211012 0x340d7835d005a) (w 0x4bc00d402d831e 0x173410b8016805f 0x1c00485211096 0xbc00d84c919ae)) (q (w 0x20240cb80608073 0x14845e387390fc2 0xb4017803910ca 0x13243e5402d801a) (w 0x17e01680398036 0x1922030c45705b9 0x1ce0b4825f06ee 0x153437d86db096a)))) (q (q (q (w 0x335c0178061000e 0x6c02f802d0992 0x1541c8866680fb 0xe44314407f90c6) (w 0x1bec03983450dbe 0x335c030807d044e 0x1324016802f00be 0x21600680070036)) (q (w 0x1324377839113a5 0xe445ee408b868a 0x79c190408d8c02 0x132404681971342) (w 0x354045408d868a 0xd1403f8085011a 0x1f411386fb00e6 0x1c017805f00c2))) (q (q (w 0x6c264800d19ae 0x17e59a802d805a 0x1b842e540618072 0x97c37d8073065a) (w 0x20fc605820715b2 0x17c01786d3049e 0x335c00380610d9a 0x1adc00d84c9001a)) (q (w 0x27a016c02d0d72 0xd3c18c8581015e 0x1862648cd700bf 0x27c02e81b30d4d) (w 0xd7429087b10fc2 0xd3c2648cd7025e 0x18600d802d00c2 0x1cc36d83911585))))) (q (q (q (q (w 0xd3c003854d0df6 0xbc01680390236 0x13240068cd700c2 0x2774315407d8036) (w 0x46c03e822700e6 0x132466b802f0072 0xbe030801b005a 0x2b64222828303c1)) (q (w 0xb400d834f005e 0xb41d587cd005b 0x6e00d84c919ae 0x3400380291095) (w 0xbe385802d8036 0x6c00e80b70285 0x2fc54e8696803b 0x2dc32781290272))) (q (q (w 0x14943a580770172 0x1d343a9875b0096 0x3439387570eaa 0xbc22b801d0036) (w 0xfec11a4039805a 0x1dc413873100a6 0x1d0436d85250012 0x6c00687390e66)) (q (w 0xbc22b801d000e 0x16e44bd404b805a 0x14c103822d0b5e 0x209c24080bf01b2) (w 0x1ac00d8039016e 0xb422b801d0096 0x1860068007005e 0x1494127851d0d41)))) (q (q (q (w 0x1e946208b410f32 0x1ac004806100ee 0x74003800d0096 0xe4016802f08ae) (w 0x340168007007e 0xa4006401d8036 0x6c3e58029800e 0x13243e581d90992)) (q (w 0xa420f4039803a 0x107c425801b0992 0x742014c01d0992 0x222c58c8073068a) (w 0x13241d480b70df6 0x27d432f404b800e 0x17344f5832f06a6 0x14943cc8b410e72))) (q (q (w 0x6ec232800718ce 0x1dc00684c90aca 0xe4014802d0096 0x3401f801b003a) (w 0xa601680070036 0x149420f804b00ed 0x7426487bf0a42 0x7601480390036)) (q (w 0xee4240850306cd 0xa600380b70506 0xaec17e84090001 0x1bd445f85a10d4e) (w 0x65c1c981ef0602 0x1dcc3a9849d049e 0x1e942928b410e72 0x6401480771882)))))) (q (q (q (q (q (w 0x6c006802d005e 0x12c4f44001803a 0x159420f870b0376 0x13241a7802d000e) (w 0x600e801b0002 0x24c09383951441 0x40c5b982a30e06 0x4ac30c81cb0136)) (q (w 0xe4c3728d62801b 0x463381068033 0x137c0a6866c803b 0x6400880150dca) (w 0x340958619003a 0x2cd2000c0010036 0x21940008019808a 0x2b9400ec0fd0037))) (q (q (w 0x400c80298002 0x1d14000837a8033 0x1b0c424843a805b 0x2b6451b884d0b82) (w 0xcd40f7828d0da6 0x1af435f86cf0d8a 0x6401480450d6e 0x1da00cc001003a)) (q (w 0x1d14000852506f6 0x2c41dc401d8ea6 0x1d1416d81c101ca 0x18ca014c001008a) (w 0x1d2c1fd818508d2 0xe7c29280770052 0x5243a9801d0eb6 0x1d5c3a3874d0eaa)))) (q (q (q (w 0x400c80450e4e 0x1df4034401d8036 0x107c0cc8ad90386 0x115c09940298a2e) (w 0x1f7c56c824f05b6 0x8a412780c307ea 0x1b1436680290da6 0x1adc35c86bf0d9e)) (q (w 0x6c0008019003a 0xa60228ae4803b 0x1b4a017c01d0002 0x1b143668031051a) (w 0x1adc36386b90d9e 0x6400d801d005e 0x355c45840198002 0xdc400083b91aaa))) (q (q (w 0x76400c801b816e 0x16409c864e803b 0x67c58b8722805f 0x1cb201cc0b703a6) (w 0x1cb201fc00103f2 0xee4597836b11fa 0x16e42e088591092 0x445e802517ca)) (q (w 0x6401c801c8097 0xa7c0e4401d83b2 0x1041dd875517ea 0x2c64405874b027e) (w 0x43c08680dd0c9e 0x209c3a381390a96 0x2dc00086fb024e 0x3ac09f839e80c3))))) (q (q (q (w 0x7441387450182 0x160a035c0190002 0x2cbc1b585f910b2 0x1ac3a58bf30772) (w 0x6405b80610d2e 0x40a487470e4e 0x1863a982c5003a 0xfec5978a430bf1)) (q (w 0x439687410e62 0x283c597878680d7 0x22f469785f11092 0x2d5c413854b00a6) (w 0x14e05b83a90002 0x2fc103824f11a1 0x14c2ed863b0082 0x1fbc03481c300d6))) (q (q (w 0x2dc03080010262 0x4a2020c019003a 0x16c10f859d07be 0x11c22b84b3012e) (w 0x14e29686210a2e 0x197a035c01d01f9 0x2894543869f12ee 0x1ce43c7849d066a)) (w 0x42928c411682 0x104029807700c2 0x1ce0358019003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,12550291534),(3,1695879),(4,14698537099),(6,15033688097),(7,1409163),(9,1409171),(11,76171218934751249101381747),(12,1080987068354773024),(13,968376185137291310),(14,1080987068354420768),(15,138551015473266),(16,309519165923789312967666040849),(17,981886984019648647),(18,138550948626493),(20,67707446794733997382696991),(22,1139528915707904064),(23,716158657716813871),(24,2535581007247792759326507889188896),(25,139103321940141),(26,55497419007053436558229603100800909382),(28,968376185137291311),(30,80273610948695),(31,1053944572620955691),(32,594278926635818634540078186528),(33,70428231022799047699742834),(34,8265069188804061167647),(35,139102314709038),(37,2810198824241443740461354587430458467459391520),(38,1135039605570945070),(40,76171182054779948750758003),(41,1139528364140150830),(45,9335034403677705224306),(46,563013181447299101),(47,8892344073854578606195),(48,594278925565578706693818531872),(50,134154512908402),(51,120409073991837),(52,995415378846400626),(53,8855495624450801778720),(55,7933045821976802893964),(57,594278926783392587129754599456),(58,8154442781860782784658),(59,14362820694),(60,1058448728715944075),(61,1085497266461089838),(65,1080982120619196528),(67,289712427711199624407951179848),(68,942113),(71,8670960626972464005234),(72,123708078530705),(74,981901281160552563),(76,9335065931074389008499),(79,138554639982707),(83,1013430876666085521),(84,9298244504369499177074),(85,120409073901703),(90,118210050646062),(96,9335038907826753257586),(97,309519165923789313519502458912),(98,1085491218274844829),(100,139103389048946),(103,856725237389413639797416255547),(104,9298244504365607141406),(111,102815746990194),(124,539789010548616072404778049552),(126,15771516974),(131,704545),(132,12550561906),(133,131953945608238),(136,123708548309137),(137,623994625661105731424992378995),(144,623989486545415906378987839534),(145,15237492540627860709402),(150,10604478497),(152,118208171499634),(154,10604380193),(155,1085491218274836637),(156,87421711687744),(158,123155906691105),(159,15771689006),(160,85771570913305),(163,8458383812525527391910618359816218),(165,14430027943),(168,963850593868234867),(169,1139532216458084546),(173,123709756252305),(179,1941675),(181,11208286254),(182,873790146729820294),(183,130853293572142),(186,102815813951534),(188,2312459644814704246859857712767010),(189,1080995317913600047),(191,873793445264703622),(192,8892285521003987451920),(193,15973318702),(196,9335133493865563725938),(198,16040714286),(199,1859699),(201,2535566147433517388750227817865242),(202,7896143326083057541166),(204,16040878126),(205,102815948431406),(206,927848735421055110),(208,9224385467180545163422),(212,9298240006267967332398),(216,12550619250),(217,1013424278791012509),(225,16980344946),(231,1139534965303902322),(233,14429610031),(238,96768433111086),(239,779216205164716078),(241,15973269550),(242,71032730812578761746235438),(249,309514329630111447007919161370),(250,1071959527262396462),(254,123155906224161),(255,72845602488165108917329966),(256,113811265773614),(258,579403090698790458997476909103),(260,16778911790),(261,1761313),(262,1071959527463673902),(263,12550824050),(266,70730204191756073057697838),(268,1085469776657129530),(275,9298140915526728638496),(276,8855491084563197567006),(277,9224218816400669696046),(280,16107765877),(283,940939013525403961419945697309),(285,113810863341614),(288,15772114990),(298,97316510982190),(302,113257415565343),(307,9335178535359059804316),(310,7362824205291480153206371719323709),(311,139103389237362),(313,1139532215182966941),(315,5111761502069281994993905250607162),(316,3948013102774939508783),(317,842255602683887663),(319,131954080358544),(320,71938687199414003157778566),(322,626432118433662489287721345056),(325,132503030603822),(327,343044673616599911954116883166103008796786),(328,72846562236837976754987054),(332,8634058098081557733406),(333,16107872370),(334,1085470326144426030),(336,87971601735727),(337,87971601817739),(338,37782510941183410327478304),(339,129205166882862),(340,132502762373166),(343,113263121064070),(345,113262785183791),(347,1085498366912733360),(350,139104395943982),(353,75566497644411816678342703),(354,14362820711),(355,1085491219952844960),(363,1017933926738837618),(365,120410953375858),(369,132502762119214),(371,8781501462231469236270),(375,9224358427989453660206),(378,120410952949874),(379,1053962173398212746),(383,15772377134),(386,1013431426623324360),(387,8855450586803382140958),(390,1017933376915988594),(393,1466540),(394,111225344855148633803726895),(398,12987070831176561827872),(401,124259512524914),(402,8276094665860160089348510792810521),(403,132503165083694),(405,1085491220020101314),(409,139104395681838),(411,7158178967747667476526),(412,309519165923766788373600247825),(421,986391685037965471),(427,16845856882),(429,8892344071655689568370),(431,1085497266058666129),(433,1139513521673158810),(434,8781704123664273989678),(435,16376529096),(440,968376183526678574),(441,264948488252807814700314394650),(445,1139528917050736754),(447,16846119026),(451,8043735295270669844595),(452,1409195),(453,1080983771699372183),(454,981901281160478835),(459,626470203471328100719833661555),(460,1135039062593503347),(461,29319808766378283138105373),(472,16040943662),(473,132503165083793),(491,1126024166489366642),(494,1013431426891710658),(497,10671595667),(499,118210788909194),(504,8744319704667785756704),(518,1130466185143099456),(525,9335070434673949311090),(527,16980492402),(530,9298240005718076661856),(532,1085484072456175761),(533,1126019767972757618),(536,16979951730),(540,41875550200192758055287337251053502480),(553,14430093507),(554,8043748806619307769971),(555,1917155),(557,8301908617815516635167),(559,34155733468823776118824992),(561,118210050646155),(562,15973703794),(566,10588940040805330313248),(571,123159664443481),(573,131957033459862),(576,97866602299439),(582,106394327572168925619912816),(583,37782510941179012280967200),(586,1080984870673580113),(587,16107331696),(592,139102315233394),(596,14020088509751939129436),(598,131955691249864),(599,1135039612953682121),(603,1139543211976966304),(619,118211795861618),(624,138554036166771),(625,118211594559694),(627,623997648529084118404787978426),(628,1409191),(639,1409159),(640,76473782525626574523875516),(646,16846250098),(650,14430101639),(651,16980549746),(652,16443416690),(660,9335137983169056604333),(662,16980598898),(672,138554036093043),(675,1013428127618678984),(677,87421711728779),(678,9298140915528608497696),(681,708163969013839053447290413078),(682,1409139),(687,326708294806515845435940535640251162910752),(697,279807093454649707523289243680),(699,3547451),(700,309519165923766794971811274812),(716,16980492475),(717,123705729720467),(725,9298140884736309698590),(726,526983834202693650),(727,3383611),(730,14429708315),(734,1013416579524960401),(737,3547457),(739,12765583798203610259485),(741,711649014735487006),(742,80273610948710),(746,3383631),(749,118208171556999),(755,8892344074404871290994),(760,3514715),(771,1012731670813146649328397598752),(780,10738720903),(784,16980467758),(791,968376734893260864),(792,1126024165952209010),(795,109412398870107956041179215),(796,11585118278274758623261),(797,118209446469678),(798,14362820672),(805,623994323983066660776659091520),(811,14362476560),(823,124258908332146),(824,15973441650),(833,102815478497394),(835,128657559052402),(836,981902930495455347),(839,981870484969185307),(841,16175161458),(847,14362574876),(852,5111746643766496111482519551737903),(854,1441187618846138397),(868,981902930294153331),(874,16980508885),(877,837749804301860922),(881,124259512541298),(893,14429610098),(895,981902930159935603),(903,309514329630174497402702397472),(910,139103322202320),(932,1753152),(936,139103388975218),(940,120410952753266),(966,109413957427314),(970,309520072249192106574746091552),(972,14631485530),(973,1013426477411336337),(974,103366643761266),(975,111225787599529898595065903),(978,16107880560),(990,15033794656),(998,15033679905),(1000,1103501769634365555),(1004,226503757791264),(1007,9298167939323516395550),(1012,1008892086827352125),(1014,1080987069696835665),(1015,120410952876146),(1016,131951059410991),(1020,3383583),(1021,2629919),(1022,190769629986848),(1024,104576031409769848825667615),(1025,9298212975317508284491),(1033,9298167922280885215325),(1037,1441214007527989280),(1040,12987016787981637378080),(1041,123705729663121),(1042,1080977170870698031),(1043,14429708442),(1045,13423141001),(1046,118211527385238),(1055,1418702606461001760),(1060,3514721),(1061,1753203),(1062,309514329630138468605683433504),(1064,13825368142),(1068,3383643),(1074,942144),(1086,3416445),(1087,123709756268701),(1089,120409073901718),(1092,102815008735371),(1093,13087531094),(1096,14429716639),(1097,1126024166086172786),(1099,124259511984242),(1106,837755299443515453),(1109,194068164870176),(1112,65894390196772981538078835),(1113,87421711687815),(1116,837756402579324955),(1117,3481969),(1118,1135030266030686301),(1122,113260302041152),(1127,15033327712),(1131,130853696258094),(1132,1126024162059640946),(1137,1139539910891774066),(1139,9224444022773874122891),(1141,102815746965618),(1154,4612172457219889520669),(1155,8458383828544200429253268336779290),(1161,118211594215559),(1164,8302030246898272804978),(1172,1071971074416271499),(1179,120407261962379),(1185,123705729695889),(1188,124805241299082),(1198,13577312604388730609711),(1212,37782879876059936313434141),(1213,96723363809133160428855328),(1221,37782916796576828725092377),(1233,981886983818403975),(1237,16779190507),(1239,15906644173),(1242,16779190318),(1256,34155733486838174628306976),(1258,309514329630133965006056054801),(1272,157784281153568),(1273,2398346963154150572054),(1286,1558361475721682970),(1292,927843788423381039),(1302,12987070831177098764368),(1307,11806479192865622065184),(1309,873792346625597578),(1321,4612208486566060326944),(1322,64985629305801505275248672),(1339,94905289007702009469853725),(1342,15973703867),(1347,309519165923712737481087778833),(1360,15772278971),(1364,1008919575893114927),(1370,15348200029416728420384),(1381,927843788424085562),(1382,113260302041135),(1388,14362591262),(1390,12987070831177165439005),(1394,113260301385775),(1397,986391134678106271),(1401,11544018974),(1412,9298172442926029996188),(1416,927843787483856943),(1420,968361340858089606),(1423,16175194339),(1424,9298172442926768193692),(1431,12987016787981905813536),(1434,10604142622),(1440,16913186940),(1442,13825138766),(1451,675620217716523094),(1455,113255536517151),(1464,309519165923789306371401580573),(1505,8265123242997524987979),(1506,837748700830187567),(1507,15704416362),(1510,16175194158),(1516,1409126),(1522,11806425149670160719904),(1525,27808651491857247890653210),(1533,8892402629996791070865),(1541,11585037196439035723823),(1546,132506251952273),(1566,1135020365459718191),(1568,15705227370),(1577,86868264345647),(1578,79171682951215),(1583,1135020366399406204),(1600,118211594535112),(1603,14429634697),(1604,8892267487367984668808),(1608,9298212957725321977899),(1612,16107069552),(1619,113259362172975),(1623,16175161531),(1624,87421711687819),(1626,873801144060690566),(1628,86446092146665936258908192),(1631,8043618171438351753274),(1634,981870487519322139),(1638,79171682951199),(1639,1080943082922958879),(1664,1661890389269143584),(1682,118208171581585),(1687,235299850911776),(1712,309519165923708233881460408337),(1713,85771571175457),(1730,69291121041790809157195973726378098714),(1735,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e3c12783fb0185 0x31045a087990e72 0x403580730a4a 0x104029807700c2) (w 0x18e2020c019003a 0x1a5c3478025028e 0x15dc02c864f0272 0xfec59786030bf6)) (q (w 0x1d54016850d0eb6 0x1d1c17a874b04f2 0x10400080190e4e 0x21343cb402d803a) (w 0x164000872d0f0e 0x12c69287ed0872 0xb40f782f506f6 0x641d480b71116))) (q (q (w 0xb60008041003a 0x45a2404b8c7a 0xf041d6803480a7 0x128c4248821145a) (w 0x28dc2ea85730b82 0xc442687d9049e 0x14945a087390f92 0x7bc0298335050a)) (q (w 0x7401680770096 0xfec52a402d8082 0x1aac3fe85c68063 0x93c01887ed1a4a) (w 0x1ed40e182d30fd6 0x1e4c05b87ef00d2 0x6439e87570f4a 0x1ac3f18001003a)))) (q (q (q (w 0x1fc44264031805a 0x1cf43ab80010fda 0x2832018c031005a 0x32c69783b90be2) (w 0xfec0188d250d56 0x1fac12780b70f6a 0x743bd801906f6 0xb43ab873d0002)) (q (w 0x6400e80b70fde 0x1efa016c02d0f4a 0x157a018c02d058a 0x2f0c48286a31a4a) (w 0x1f1c07e87c1084a 0x1f0c03487ab0386 0x1d34399803105ea 0x7401680190002))) (q (q (w 0x244c16d89a28063 0x8b410382250902 0x196c6928827017e 0x28dc2dc85af00b2) (w 0x1ccc1bd87c7049e 0x6400087890ed6 0x1f0c01881ef003a 0x1dc05b802d0e9a)) (q (w 0xb400c87bf0a4a 0x760f781788033 0xabc15f871d0a81 0xee423d83bb06ea) (w 0x22e445289f2805b 0x1d4c36584530122 0xc666680190002 0x28c29086cb0f1e))))) (q (q (q (q (w 0x640008371005a 0x363c45287fc805b 0x150422283f5084e 0xdac1bc8387057e) (w 0xee423d88b10776 0x1ce43a980190002 0x28c01840358f62 0x1484365878f006a)) (q (w 0xb60008371005a 0x212a018c15b1971 0x3bc2e6402d805a 0x208c4a180b3015a) (w 0x6e00d884a806b 0x664371402d805a 0x73a020c37f0aca 0x4565404b8822))) (q (q (w 0xb402082c480a7 0x1a7c2dc86ac80c3 0x1d4c01880910ff2 0x10466686cb0e72) (w 0x403086cb0f1e 0x64016837f0342 0x18602087a48063 0x1ae14d8069014d)) (q (w 0x1e42039c0011189 0x200203ec655150e 0x191c32c86610ffa 0x15c366407f849e) (w 0x14c03e807f150e 0x317c271836b00e6 0x1ac0e18445092a 0x3f4000806908a6)))) (q (q (q (w 0x14e018802d0032 0xb1203ec1890835 0x1ac667407f80a6 0x1b3c3d287930ef6) (w 0xb4000801900fe 0x1f4113407f8062 0x1ce402980fd08ae 0x64018807f0fba)) (q (w 0x358432f4031805a 0x1d4c39c878f006a 0x310402585251682 0x4020887f00ee) (w 0xdfc2b2819905fe 0xc4016801900c2 0x12e6b080f8806b 0x73c03e889300e9))) (q (q (w 0x115c29680470312 0x20ac0ee404781fa 0xdc01d8b0900da 0x173201dc94302b2) (w 0xa8c30c8b19058a 0x192a029c1570b36 0x2c62030c00104ee 0x8dc5a0406d8bb6)) (q (w 0x1b43cc8c410d3e 0x16bc42c887d00c2 0x250c13885b90b76 0x11c325802501fe) (w 0x4018803500a6 0x18600c802d01fa 0xce403b806b0c99 0x1a543a08cbf0a4a)))))) (q (q (q (q (q (w 0x1cf439687390e76 0xea03ec0010c96 0x20b4157403b84aa 0x1a405b84450776) (w 0x1e3c02587a480ff 0x1dc6208b410a4a 0x192c002803b00fe 0x14c000804700fa)) (q (w 0xb401a80fd0062 0x12c3c740058032 0x31045a088230a4a 0x1bec056849700ee) (w 0x192c03e800500c2 0xc40008053008e 0x6401680fd006a 0x4400a819c800b))) (q (q (w 0x4002800b8016 0x460008a18800b 0x2b9200ac0911599 0x314c428402d8002) (w 0xc600280010a42 0x1112008c0110009 0x1201ac2db09c6 0x5600c8001002a)) (q (w 0x28c5f287fb0aa5 0x406087ef004a 0x9342368cb88077 0xec03b869f0a4a) (w 0x1400088248077 0x14018802d0076 0x2b62008c011002a 0xc40088307006a)))) (q (q (q (w 0x972008c0190002 0xc600280158002 0x40358b5f00ed 0x4401880050032) (w 0xc60028001159a 0x2b64290806b1599 0x6400880310d96 0x415980050002)) (q (w 0x45884011800a 0x241c25087e08063 0x16bc116838b040e 0x14343cc8cc5024e) (w 0x1f6c49b85b90b76 0x229400e85cd17ca 0x14943a987390df2 0x1dc42587a50d3e))) (q (q (w 0x24430c82a11122 0x64008800502b2 0x111c0ab89a2803b 0x1fbc034807f0bb6) (w 0x14842928077016e 0x7462a403b8002 0x64008803b0f1e 0x400580050002)) (q (w 0x4441ee8446800b 0x224002401182b2 0x763e680048033 0x4ac00e85bd0259) (w 0x4d4002401d800a 0x14643cd401d803a 0xe2c10f8064808f 0x82c00c8047024e))))) (q (q (q (q (w 0x4ac00e800d0022 0x14c0064019800a 0x19ca00ec005003a 0x6400e8d630282) (w 0x40054005800a 0x40224005800a 0x7603485e68033 0x602022c37f0a99)) (q (w 0x135c02b80730852 0x1d4c292852100ee 0x6400280010e8e 0x109c23c84e08033) (w 0x422285471232 0x26bc5fd4047800a 0xaf40ae81130516 0x145e68001058e))) (q (q (w 0x76020801c8097 0x12c0898355008d 0x12e0028001057a 0x2f6414584b917f5) (w 0x1743f084b702ba 0x12c3d8845b0d4e 0x442885210e72 0x740028019179a)) (q (w 0x6600c80050002 0x212c4da841f0089 0x660028bcd0032 0x154a00ec0010052) (w 0x1fbc051802d13e2 0x179c0238069004a 0x1400a837b06b6 0x5600e80010032)))) (q (q (q (w 0x1dc00c800116bd 0x123c3614015802a 0x135c232804d03fe 0x1ae435b852106f6) (w 0xea436580010d7e 0x6600a8005179a 0x1041bd84e70bcd 0x144da800101fa)) (q (w 0x643628521003b 0x172a00cc0150d96 0x141bd828f0eb2 0x148434380010df6) (w 0x21a014c0150d96 0x294c1e383c50662 0x93c152848f1316 0x16b2016c4d508fa))) (q (q (w 0xa945298041878a 0x302c5f58081049e 0xb43668299032e 0xa436185ab107e) (w 0x14841bd86d3049e 0x1afc35c86b70d8a 0x6433586cb0002 0xfc200cc005002a)) (q (w 0x574295835f0a22 0x11c0218af3049e 0x179c06886d30a8e 0x6459a837b06b6) (w 0x1ae435b80050002 0x5600a8ad9002a 0x7f200cc31d0649 0x4ac083812d018a))))))) (q (q (q (q (q (q (w 0x6c00ac005002a 0xa611081e28037 0x5400d80391095 0xb64558adc8037) (w 0x1ee44018c910735 0x8143a540398d5e 0x10e00087270e8e 0x4a40ff80bf06e5)) (q (w 0x149403b80b709ae 0x119420687530e96 0x43a38bcd136a 0x6c00a86930eaa) (w 0xbd41624045800a 0x11e00a801b0ea6 0x114023802f0085 0x1a4c00087470e9a))) (q (q (w 0x5400680050036 0x22cc658803c805f 0x1e3c44b803d98aa 0x13bc25c84308087) (w 0x1d440a983b308f2 0x1161918429039e 0x1145a084770059 0x1a7c45280590cbe)) (q (w 0x14943c787bf0086 0x26d458f82f500ee 0x6c000837f08ca 0xbc00a800d000a) (w 0x1b40b58364805b 0x6c00a86931632 0x10e37d8005179a 0x5400d80b70a96)))) (q (q (q (w 0x8c65886da808b 0x541f1802d0062 0x11e02d826e8063 0x99c58f83d70835) (w 0xdec2968517083e 0x12e002801b0002 0x2d043df84770549 0x1dc29287390f32)) (q (w 0x345e68045083e 0x6c00a802d005e 0xc60188045800a 0xdec20f8b1f008d) (w 0x11e00d80050002 0x1c3c3ca80810081 0x20fc0f68c0b045e 0x1e4401f86550cf2))) (q (q (w 0x30f4127800d0f0e 0xb402283e3008e 0x1400d80150d26 0xfe01780310002) (w 0x196416985b503e5 0x1982020c0590cc2 0x1040cb87b313aa 0x1a4c61e803f0083)) (q (w 0x11c018802f0036 0x3494016800107c6 0x2aa40028045002a 0x5400080451a4a) (w 0x149401e878e8063 0x1141f1803100ee 0x3a018c0150002 0x6c021400f85c6))))) (q (q (q (q (w 0x1ce43fe80ce807b 0xf403b85250f1e 0x22f4017800d0002 0x3c018804b004a) (w 0x5400d8693005a 0x321c038400f800a 0x2d5c4138037007b 0x2f1401182190852)) (q (w 0x135c1d4802d0e5a 0x2dc00d81310002 0xfe002800f002a 0x1e1c3c8883f14ed) (w 0xf2021c69d0f2e 0x120441380370766 0x104011842916ae 0x4c401f80430072))) (q (q (w 0x341d480b709ae 0x400786a9005e 0x1a4c018802d0096 0x8e002801b002a) (w 0x14943c789790e71 0x1e646208b410d3e 0x1a4c000802300ee 0xc402580050036)) (q (w 0x1ce2007c00f005a 0x8e00a800f0076 0x54007803b0ea5 0x33142008122805b) (w 0x310434f85b90f1e 0x94138803b0f32 0x740008693026e 0x8c007841f0152)))) (q (q (q (w 0x6c5e68465005a 0x358a00ec015000a 0xb400e812b182a 0x54002800f026e) (w 0x4401d8ca6803b 0x400a801d001e 0x1f6c4bc86a68023 0x8c01d878f0f62)) (q (w 0x7434980010152 0x4dc008804b0036 0x2c0028015001e 0x162cc80018002) (w 0x2005c2a70001 0x8e4000400f8a7a 0x5607a80008023 0x200dc0f30001))) (q (q (w 0x3c4000401d81ce 0x9607680008047 0x2016c2330001 0x36c000402f81c6) (w 0xde07480008063 0x201cc23f0001 0x14cc000403b8486 0xfe1318000807b)) (q (w 0x2020c2450001 0x14fc0004043847a 0x11e1ab8000808b 0x2025c20f0001) (w 0x5d4000404d8336 0x16e130800080a7 0x202ec66f0001 0x1a0c00040618ce2)))))) (q (q (q (q (q (w 0x1a6064800080cb 0x2036caa10001 0x834000407183ca 0x1de3ce800080e7) (w 0x203ec22b0001 0x32bc000407f83ea 0x21612080008103 0x2043c27b0001)) (q (w 0xb0c000408b9112 0x2464758000811b 0x203cc0790001 0x19c000409394fa) (w 0x25e173800080cf 0x204dc10b0001 0xbbc00040038006 0x28e0558000813b))) (q (q (w 0x2052c1b10001 0xd2c00040a79026 0x2ae3c680008153 0x2019c0330001) (w 0xc3400040ad8352 0x2c614e8000815f 0x2059c4630001 0x238c00040b98c5e)) (q (w 0x3061998000817b 0x2062caeb0001 0xcdc00040c79106 0x2d605a80008193) (w 0x2065ccb50001 0x48400040cd81be 0x3461b18000819f 0x2069c1090001)))) (q (q (q (w 0x20c000401f803e 0x20e02282088003 0x173206ac04d0711 0x6c42585210c76) (w 0x3540228041013a 0x91c5b887e081af 0x3332068c03b01a2 0x54065816b03be)) (q (w 0x2f1c36586a701a2 0x35c189852110a2 0x19c04d82ff008a 0x77a041c0d50106) (w 0x20c46740d182d6 0x7140b581dc8107 0x27413580d782fe 0x12c034889700ee))) (q (q (w 0x11406a80670106 0x19e3e682ff08ae 0x19a041c32711ad 0x1c2033c045136a) (w 0x1c600783b111ce 0x2561dc86d50129 0x26d206cc273022d 0x1c10a40db808e)) (q (w 0x2c4189863a81bb 0x18844da80ac8163 0x1fc0c140ad801e 0x63403f40df831a) (w 0x197c0fd802080ff 0x1f843a98bd900fe 0x2b42908bc70f62 0x26c0c68005031e))))) (q (q (q (q (w 0x1fe06f813c8043 0xa2c03d816711ad 0xd14148407b831a 0xaa427440e1852e) (w 0x38e064818d02de 0x38600b80e117b1 0x1484070800701c5 0x63400280211096)) (q (w 0x86467806700fe 0xf4009805b00f9 0x197c06888b080fb 0x16c01c8057043e) (w 0x148442886cb17b2 0x212c03e80d5007a 0x216427c83d08073 0x2cbc13685f90c6e))) (q (q (w 0x1d4c16983fb0186 0x21445e387b10fc2 0x19c04d80390a42 0xe60c780ad0042) (w 0x12ec02782b7062d 0x173400b801306b2 0x197c145807305ee 0x214405886cb00ae)) (q (w 0x2f34060884b0a42 0x63c05680670072 0x4e04488cf0042 0x91c45e8d851569) (w 0x24403b80cd017e 0x1d4402e836b01aa 0x12c033808508ae 0x36c04d80030632)))) (q (q (q (w 0x29c2bc40178026 0x1340bf80cf0122 0x7c37d863b06d6 0x1d44057805d0f7a) (w 0x1eac04284570f82 0xc0258067002e 0x1f3400980db0136 0x14c51d80c68027)) (q (w 0x87c04580ca802f 0x5e0518017018a 0x235a010c0b51095 0x1dc2158199038a) (w 0x3540108047015e 0x4c00bc017016a 0x1b241c384e28027 0x8636484e3095a))) (q (q (w 0xa4c27082c10d11 0x860108547088a 0xc64001818f0159 0x6c00a82808073) (w 0x2c01c813f0762 0x1c40c780fc809b 0x2e0058039009a 0x2406580d50081)) (q (w 0x85201cc045000e 0x1c02980c900a2 0x63400283190006 0x1f4401483b8809b) (w 0xc02886ff06ce 0xa60c680050632 0x13e005803901ba 0x10c027827f0401)))))))) (q (q (q (q (q (q (w 0x2c01c80df009a 0x13c10e823a809f 0xe601c800b009a 0x1bfc22581b302b9) (w 0x4c02f807b069e 0x372026c3190006 0xc64001801300be 0x13c2578194809f)) (q (w 0xe41a78005009a 0xe60058013031a 0xc4c0e2821d03b9 0xee022803b0082) (w 0xf401983130081 0x106010884a807b 0x354048803b007a 0x25a01dc0390026))) (q (q (w 0xe840ae852b09ca 0x320422a844706c2 0xe404f83050a8e 0x2f34049800500c2) (w 0xec06a80430026 0xec5e680611096 0xec5e680d50106 0xe60198554800b)) (q (w 0x5600d80150b99 0x18ec00a80290041 0x4c01c884b0a42 0x35c03b4015800a) (w 0x1ac0ae8b208037 0x9ac00d809d015e 0x18c406688d90412 0x5402380770ea2)))) (q (q (q (w 0x4c002800b08ae 0x5741cc401581aa 0x1406a801d03be 0x12c1898033043a) (w 0xcc02080150026 0x12c00883130412 0x560098005002a 0xd3c0268929009d)) (q (w 0x2f34002800b0026 0xabc0a54005802a 0x212c058816f013e 0x36c06a80c1000a) (w 0x1600b8015179a 0x18c002400b95ca 0x5612e80048027 0xcbc23884e10889))) (q (q (w 0x181a00bc79f12ba 0x16e42fc801903d2 0x5600a8b348033 0xbc06c401b80da) (w 0xe34037815f007e 0xa5c02483470142 0x140e983970132 0x7600a80090dfe)) (q (w 0x1efc1fd82310951 0x16fc43e88bb002e 0x1f743f0849d0b76 0x197c00e87dd1036) (w 0x6c5e3886500aa 0x173400486ff0f62 0x1c290800503a6 0x322200bc84b002a))))) (q (q (q (q (w 0xac02a865f06a6 0x2437f801717b2 0x148442581d30b9a 0x2cd400a8007000a) (w 0x31c04a40098112 0x2442580b7104e 0x24413884a802b 0x1d4c4e887be802f)) (q (w 0x22f429088511932 0x5400b80230062 0x54200ac009000a 0x9401b801b9632) (w 0x2400a8007002e 0x3c4d580158112 0x12e42808528801f 0x80c0b1401d89fe))) (q (q (w 0xc400a84ff003a 0xb400881270556 0x2c641dd8027044a 0x2405b8037004a) (w 0x1a9c0c987e08023 0x14844288bc70f62 0x2fc00888bd10ca 0x2400b80230062)) (q (w 0x2c62007c84b001e 0x5c01b80250a2a 0x542008c00f0012 0xdc0078011000e) (w 0x340048017004a 0x186400d400f8012 0xdc012800f02b2 0x2142007c009002e)))) (q (q (q (w 0x14007852118aa 0x94003801a801f 0x2400b800f006e 0x13fc05d8086800f) (w 0x1405e80d306f6 0x4c0014009800e 0x1a4c367400f800e 0x1c00183c308be)) (q (w 0x23c3ef4011800a 0x1a4c00089d107ea 0xc00280110d82 0x3c362866b000e) (w 0x2600487cd0016 0xc1c323803500d5 0x140018ad900b2 0x2400780070102))) (q (q (w 0x2e003837a8013 0x8a40008d010629 0x1a2008c007000a 0x2b62009c00708ae) (w 0xa005c00f0016 0x9d2008c0070022 0x17cc42c85c30032 0x1b0c3ef829907a2)) (q (w 0x2c7c02e82d706d6 0x12c02380050aca 0x4436386b10006 0x19ac003801f0d8a) (w 0x2c00786b915b2 0xcaa005c0090f9a 0x17416b863100ea 0x11c03080d3163e)))))) (q (q (q (q (w 0x1592008c0070096 0x1c008804702f6 0x260058009000a 0x26004800f15b1) (w 0x194005c0ab07cd 0x2405980b70172 0x2f4218400f800e 0x8c0524011800e)) (q (w 0x3c3a44015800e 0x5e0038692801f 0x2ba00cc0150011 0x44009401b88ae) (w 0x1eac3f489068023 0x16ec4e880138d46 0x2fc0188275117a 0x1400080a503de))) (q (q (w 0x7c001804b008e 0x2cbc0094001800e 0x16ec2e08849091a 0x2fc01888bd12f6) (w 0x12c0238005014a 0x4003801f0006 0x2400780190022 0x5b2000c009001a)) (q (w 0x23403280370016 0x11c00280b3016e 0x182006c0070096 0x3400c80af163e) (w 0x1c0008009002e 0x1940058b568003 0x141d480b703a6 0x16432b400b800e)))) (q (q (w 0x2bc4a4812702b2 0x12c03c80150016 0x1600380050006 0x2a40df887f04d5) (w 0x6c003804b018a 0x1c0088005001a 0xa000c0010012 0x600380010632)) (w 0xa1c00040038512 0x14290805c800b 0x87730006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h91 h92 h95 h108 h111 h115 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1218,Z2339,Z3763⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3932 u76 76)⟩,⟨Z670,(R u34 Z1918 34),Z2946,Z4011⟩,⟨(R u82 Z912 82),Z2103,Z3439,Z4101⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1375 91) 92),Z2368,Z3830⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z1751,Z2761,Z3951⟩,⟨Z751,Z1987,(R u63 (R u59 Z3029 59) 63),Z4030⟩,⟨Z1057,(R u98 Z2151 98),Z3536,(R Z4118 u115 115)⟩⟩,⟨⟨(R Z244 u71 71),(R Z1496 u95 95),(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨Z619,(R u98 Z1828 98),Z2802,Z3970⟩,⟨Z788,Z2031,Z3175,Z4064⟩,⟨(R u82 Z1108 82),Z2228,Z3618,Z4136⟩⟩,⟨⟨(R u7 Z318 7),Z1535,(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z651,Z1882,Z2897,Z3991⟩,⟨(R (R Z828 u76 76) u96 96),Z2057,(R Z3229 u128 128),Z4081⟩,⟨(R (R Z1179 u71 71) u95 95),Z2310,Z3704,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1254,Z2348,Z3794⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),Z2727,(R Z3936 u76 76)⟩,⟨Z695,(R u98 Z1937 98),(R Z2960 u123 123),Z4018⟩,⟨Z936,Z2112,Z3460,Z4105⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z1455,Z2374,Z3849⟩,⟨Z519,Z1779,Z2779,Z3956⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z2008 u71 71) u111 111),(R u124 (R u92 Z3112 92) 124),Z4051⟩,⟨Z1064,Z2170,Z3553,Z4123⟩⟩,⟨⟨Z277,Z1501,(R (R Z2485 u111 111) u128 128),Z3899⟩,⟨Z625,(R u98 Z1841 98),(R u127 Z2840 127),Z3974⟩,⟨Z792,Z2042,(R (R Z3200 u61 61) u64 64),(R Z4068 u96 96)⟩,⟨(R u82 Z1115 82),(R Z2247 u60 60),Z3633,(R Z4141 u115 115)⟩⟩,⟨⟨(R u7 Z361 7),(R (R Z1548 u90 90) u96 96),(R u59 Z2602 59),(R Z3918 u76 76)⟩,⟨Z656,Z1892,(R Z2907 u128 128),Z3995⟩,⟨(R u18 (R u1 Z838 1) 18),Z2063,Z3318,Z4085⟩,⟨Z1187,Z2322,Z3726,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1277 91),Z2358,Z3806⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2748,Z3942⟩,⟨Z707,(R u98 Z1948 98),Z2965,Z4022⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),Z3465,Z4109⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1473 u31 31) u61 61),Z2378,Z3866⟩,⟨(R u91 Z554 91),(R Z1796 u115 115),Z2787,Z3961⟩,⟨Z780,Z2013,(R u127 Z3153 127),Z4055⟩,⟨Z1072,(R u59 Z2186 59),Z3591,(R Z4127 u115 115)⟩⟩,⟨⟨Z293,Z1507,Z2512,Z3904⟩,⟨Z632,Z1860,(R u127 Z2852 127),Z3978⟩,⟨Z796,Z2046,Z3211,(R Z4072 u96 96)⟩,⟨Z1126,(R (R Z2297 u47 47) u61 61),Z3642,Z4146⟩⟩,⟨⟨(R Z402 u71 71),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2647,(R Z3924 u76 76)⟩,⟨Z660,Z1900,Z2912,Z3999⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3328,(R Z4091 u115 115)⟩,⟨Z1192,(R Z2326 u111 111),Z3739,Z1192⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1297 18),Z2363,Z3816⟩,⟨Z455,(R u98 Z1740 98),Z2752,Z3947⟩,⟨Z723,Z1958,(R u124 Z2994 124),Z4026⟩,⟨Z1048,(R u34 Z2134 34),Z3496,Z4114⟩⟩,⟨⟨(R u65 Z227 65),Z1492,Z2435,Z3875⟩,⟨(R u91 Z558 91),(R u34 Z1810 34),Z2794,(R Z3966 u96 96)⟩,⟨Z784,Z2021,(R u127 Z3163 127),(R Z4059 u115 115)⟩,⟨(R u18 Z1083 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3614,Z4132⟩⟩,⟨⟨(R u7 Z310 7),Z1513,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z646,Z1875,(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨Z812,Z2053,(R Z3224 u128 128),(R Z4076 u96 96)⟩,⟨Z1162,(R (R Z2302 u47 47) u61 61),Z3684,Z4152⟩⟩,⟨⟨(R u1 Z411 1),Z1659,(R u124 Z2690 124),(R Z3928 u76 76)⟩,⟨Z666,Z1905,(R u59 Z2926 59),(R Z4005 u115 115)⟩,⟨(R u18 Z891 18),Z2094,Z3341,Z4095⟩,⟨Z1200,Z2331,Z3758,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,Z2341,Z3764⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨Z671,(R u34 Z1922 34),Z2948,Z4012⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2106,Z3452,Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1381 91),Z2369,Z3831⟩,⟨Z512,Z1764,Z2767,Z3952⟩,⟨(R (R Z773 u95 95) u111 111),Z1996,(R u63 (R u59 Z3030 59) 63),Z4031⟩,⟨Z1058,(R u98 Z2152 98),Z3538,Z4119⟩⟩,⟨⟨(R Z270 u2 2),(R Z1497 u95 95),Z2476,(R Z3895 u76 76)⟩,⟨Z620,(R u98 Z1829 98),Z2804,Z3971⟩,⟨Z789,Z2039,Z3177,(R Z4065 u96 96)⟩,⟨(R u82 Z1109 82),Z2230,Z3619,Z4137⟩⟩,⟨⟨(R u7 Z320 7),Z1536,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨Z652,Z1886,Z2898,Z3992⟩,⟨(R (R Z829 u76 76) u96 96),Z2058,(R u127 Z3254 127),Z4082⟩,⟨(R (R Z1180 u71 71) u95 95),Z2311,Z3706,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1259 u27 27),Z2351,Z3800⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2738,(R Z3937 u76 76)⟩,⟨Z697,(R u98 Z1942 98),(R Z2961 u123 123),(R Z4019 u96 96)⟩,⟨(R Z941 u27 27),Z2114,Z3462,Z4106⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z1469 u31 31) u61 61),Z2375,Z3854⟩,⟨Z525,Z1781,Z2781,Z3957⟩,⟨Z777,(R (R Z2009 u71 71) u111 111),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z4052⟩,⟨Z1065,(R u59 Z2173 59),Z3560,Z4124⟩⟩,⟨⟨Z281,Z1502,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3900⟩,⟨Z628,(R Z1850 u108 108),(R u127 Z2841 127),(R Z3975 u115 115)⟩,⟨Z793,Z2043,(R (R Z3201 u61 61) u64 64),(R Z4069 u96 96)⟩,⟨(R u82 Z1119 82),Z2276,Z3635,(R Z4142 u115 115)⟩⟩,⟨⟨Z399,(R (R Z1552 u90 90) u96 96),(R u59 Z2603 59),(R Z3919 u76 76)⟩,⟨Z657,Z1893,(R Z2909 u128 128),Z3996⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3321,Z4086⟩,⟨Z1189,(R Z2323 u111 111),Z3733,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1280,Z2359,Z3808⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2749,Z3943⟩,⟨Z713,(R u98 Z1949 98),Z2972,Z4023⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3467,Z4110⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1479,Z2379,Z3868⟩,⟨(R u91 Z555 91),(R Z1798 u115 115),Z2788,Z3962⟩,⟨Z781,Z2016,(R u127 Z3154 127),Z4056⟩,⟨Z1074,(R Z2192 u47 47),Z3595,Z4128⟩⟩,⟨⟨(R Z295 u66 66),Z1509,(R Z2537 u115 115),Z3905⟩,⟨Z633,Z1866,(R Z2855 u115 115),Z3980⟩,⟨Z797,Z2047,Z3220,(R (R Z4073 u96 96) u115 115)⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3661,Z4147⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1630 u31 31) u64 64),Z2653,(R (R Z3925 u76 76) u96 96)⟩,⟨Z663,Z1901,(R u59 Z2915 59),Z4000⟩,⟨(R u82 (R u65 Z866 65) 82),Z2088,Z3335,(R Z4092 u115 115)⟩,⟨Z1196,(R Z2328 u111 111),Z3741,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1306 18),Z2364,Z3826⟩,⟨Z460,(R u98 Z1742 98),Z2753,Z3948⟩,⟨Z724,(R u7 Z1962 7),Z2997,Z4027⟩,⟨Z1051,(R u34 Z2135 34),Z3498,Z4115⟩⟩,⟨⟨(R u65 Z237 65),Z1493,(R (R Z2456 u47 47) u64 64),Z3877⟩,⟨(R Z560 u76 76),(R u34 Z1811 34),Z2795,Z3967⟩,⟨Z785,Z2025,(R u127 Z3164 127),Z4060⟩,⟨(R u18 Z1087 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3615,Z4133⟩⟩,⟨⟨(R u7 Z314 7),Z1515,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z647,Z1877,(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨Z818,Z2054,(R Z3225 u128 128),(R Z4078 u96 96)⟩,⟨Z1168,Z2307,Z3686,(R Z4153 u115 115)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2696 u84 84) u115 115),(R Z3929 u76 76)⟩,⟨Z667,(R u34 Z1911 34),(R u59 Z2928 59),(R Z4006 u115 115)⟩,⟨(R u18 Z894 18),Z2096,Z3380,Z4096⟩,⟨Z1202,Z2332,Z3759,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1234 u84 84) u96 96),Z2343,Z3773⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),(R (R Z3934 u76 76) u115 115)⟩,⟨Z690,(R u98 Z1932 98),Z2957,Z4015⟩,⟨Z917,Z2109,Z3456,Z4103⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2370,Z3832⟩,⟨Z513,Z1770,Z2776,Z3954⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z2005 u111 111),(R u63 (R u59 Z3035 59) 63),Z4033⟩,⟨Z1059,(R u98 Z2160 98),Z3542,Z4120⟩⟩,⟨⟨Z275,(R Z1499 u95 95),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3896⟩,⟨Z621,(R u98 Z1837 98),Z2805,Z3972⟩,⟨Z790,Z2040,(R (R Z3198 u61 61) u64 64),(R Z4066 u96 96)⟩,⟨(R u82 Z1113 82),Z2236,Z3620,Z4138⟩⟩,⟨⟨Z353,Z1546,(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨Z653,Z1887,Z2904,Z3993⟩,⟨(R u18 (R u1 Z833 1) 18),Z2059,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4083⟩,⟨(R (R Z1181 u71 71) u95 95),Z2319,Z3716,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1273 91),Z2356,Z3801⟩,⟨(R u65 Z443 65),(R u98 Z1730 98),Z2739,(R Z3939 u76 76)⟩,⟨Z700,(R u98 Z1943 98),(R Z2962 u123 123),Z4020⟩,⟨(R u91 Z960 91),Z2115,Z3463,Z4107⟩⟩,⟨⟨Z194,(R (R Z1470 u31 31) u61 61),Z2376,Z3857⟩,⟨(R u91 Z550 91),Z1790,Z2782,Z3958⟩,⟨Z778,(R (R Z2010 u71 71) u111 111),(R u127 Z3151 127),Z4053⟩,⟨Z1069,(R u59 Z2178 59),Z3561,Z4125⟩⟩,⟨⟨Z282,Z1503,Z2488,Z3902⟩,⟨Z630,Z1852,(R u127 Z2846 127),Z3976⟩,⟨Z794,Z2044,Z3209,(R Z4070 u96 96)⟩,⟨(R u82 Z1120 82),Z2285,Z3639,Z4144⟩⟩,⟨⟨(R Z400 u71 71),Z1620,(R u59 Z2608 59),(R Z3921 u76 76)⟩,⟨Z658,Z1894,(R Z2910 u128 128),Z3997⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3325,Z4089⟩,⟨Z1190,(R Z2324 u111 111),Z3735,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1286 u90 90),Z2361,Z3809⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2750,Z3945⟩,⟨Z721,(R u98 Z1950 98),(R Z2989 u60 60),Z4024⟩,⟨Z1023,(R u34 Z2126 34),Z3488,Z4111⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1481,Z2380,Z3873⟩,⟨Z556,Z1799,Z2789,Z3963⟩,⟨Z782,Z2019,(R u127 Z3161 127),Z4057⟩,⟨Z1076,Z2211,Z3596,Z4129⟩⟩,⟨⟨(R u7 Z308 7),Z1510,(R Z2538 u115 115),Z3906⟩,⟨Z634,Z1867,Z2859,Z3981⟩,⟨Z805,Z2051,Z3221,(R Z4074 u96 96)⟩,⟨(R u7 Z1132 7),(R (R Z2300 u47 47) u61 61),Z3680,Z4148⟩⟩,⟨⟨(R Z404 u71 71),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2654,(R Z3926 u76 76)⟩,⟨Z664,Z1903,(R u59 Z2916 59),Z4003⟩,⟨(R u18 Z886 18),Z2091,Z3337,Z4093⟩,⟨Z1197,Z2329,Z3745,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R u91 Z1369 91) 92),Z2365,Z3827⟩,⟨Z462,(R u98 (R Z1745 u66 66) 98),Z2755,Z3949⟩,⟨(R u7 Z735 7),(R (R Z1979 u47 47) u55 55),(R u124 Z3003 124),(R Z4028 u115 115)⟩,⟨Z1052,(R u34 Z2137 34),Z3505,Z4116⟩⟩,⟨⟨(R u65 Z238 65),(R Z1494 u95 95),(R (R Z2458 u47 47) u64 64),Z3878⟩,⟨(R Z588 u28 28),(R u34 Z1813 34),Z2799,Z3968⟩,⟨Z786,Z2028,(R u127 Z3165 127),Z4061⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3616,Z4134⟩⟩,⟨⟨(R u7 Z315 7),Z1516,(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z648,Z1880,(R (R Z2884 u55 55) u64 64),(R Z3987 u96 96)⟩,⟨(R (R Z824 u76 76) u96 96),Z2055,(R Z3226 u128 128),Z4079⟩,⟨(R (R Z1176 u71 71) u95 95),Z2308,Z3688,(R Z4154 u115 115)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2700,(R Z3930 u76 76)⟩,⟨Z668,(R u34 Z1916 34),Z2943,Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,Z3405,Z4097⟩,⟨Z1211,Z2333,Z3761,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2345,Z3793⟩,⟨Z429,(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),(R Z3935 u76 76)⟩,⟨Z694,(R u98 Z1936 98),(R Z2959 u123 123),Z4016⟩,⟨Z924,Z2111,Z3458,Z4104⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2371,Z3848⟩,⟨Z517,Z1777,Z2778,(R Z3955 u115 115)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z2006 u71 71) u111 111),(R (R u59 (R Z3042 u27 27) 59) u60 60),(R Z4050 u96 96)⟩,⟨Z1063,(R u98 Z2163 98),Z3543,Z4121⟩⟩,⟨⟨Z276,Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3897⟩,⟨Z622,(R u98 Z1838 98),(R u127 Z2834 127),Z3973⟩,⟨Z791,Z2041,(R (R Z3199 u61 61) u64 64),(R Z4067 u96 96)⟩,⟨(R u82 Z1114 82),Z2241,Z3632,Z4140⟩⟩,⟨⟨(R u7 Z357 7),(R (R Z1547 u90 90) u96 96),(R u59 Z2596 59),Z3917⟩,⟨Z654,Z1888,(R Z2906 u128 128),Z3994⟩,⟨(R u18 (R u1 Z836 1) 18),Z2060,Z3317,Z4084⟩,⟨Z1182,Z2320,Z3724,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1274 91),Z2357,Z3803⟩,⟨(R u65 Z446 65),(R u98 Z1732 98),Z2747,Z3940⟩,⟨Z701,(R u98 Z1944 98),(R Z2964 u123 123),Z4021⟩,⟨(R (R Z966 u84 84) u115 115),Z2116,Z3464,(R Z4108 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1471 u31 31) u61 61),Z2377,Z3861⟩,⟨Z551,(R Z1795 u115 115),Z2783,Z3960⟩,⟨Z779,Z2011,(R u127 Z3152 127),Z4054⟩,⟨Z1070,(R u59 Z2180 59),Z3589,Z4126⟩⟩,⟨⟨Z289,Z1504,Z2499,(R Z3903 u96 96)⟩,⟨Z631,Z1854,(R u127 Z2847 127),Z3977⟩,⟨Z795,Z2045,Z3210,(R Z4071 u96 96)⟩,⟨(R u82 Z1121 82),Z2294,Z3641,Z4145⟩⟩,⟨⟨(R Z401 u71 71),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u59 Z2609 59),(R Z3922 u76 76)⟩,⟨Z659,Z1898,(R Z2911 u128 128),Z3998⟩,⟨(R u82 (R u65 Z862 65) 82),Z2071,Z3327,Z4090⟩,⟨Z1191,(R Z2325 u111 111),Z3738,Z1191⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1296 18),Z2362,Z3813⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2751,(R Z3946 u96 96)⟩,⟨Z722,Z1955,(R u124 Z2992 124),Z4025⟩,⟨Z1038,(R u34 Z2131 34),Z3495,Z4113⟩⟩,⟨⟨(R u65 Z225 65),Z1490,Z2381,Z3874⟩,⟨(R u91 Z557 91),(R u34 Z1802 34),Z2793,Z3965⟩,⟨Z783,Z2020,(R u127 Z3162 127),Z4058⟩,⟨(R u18 Z1077 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3613,Z4130⟩⟩,⟨⟨(R u7 Z309 7),Z1512,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z645,Z1874,(R (R Z2880 u55 55) u64 64),Z3982⟩,⟨Z807,Z2052,Z3222,(R Z4075 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2301 u61 61),Z3682,Z4151⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1632 u28 28) u64 64),(R Z2671 u60 60),(R Z3927 u76 76)⟩,⟨Z665,Z1904,Z2922,Z4004⟩,⟨(R u18 Z890 18),Z2093,Z3339,Z4094⟩,⟨Z1199,Z2330,Z3756,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1370 91) 92),Z2367,Z3829⟩,⟨Z471,Z1746,Z2756,Z3950⟩,⟨(R (R Z747 u31 31) u47 47),Z1985,(R Z3016 u90 90),Z4029⟩,⟨Z1053,(R u98 Z2148 98),Z3521,Z4117⟩⟩,⟨⟨(R u65 Z239 65),(R Z1495 u95 95),(R (R Z2459 u47 47) u64 64),Z3879⟩,⟨Z618,(R u98 Z1826 98),Z2800,Z3969⟩,⟨Z787,Z2030,(R u127 Z3166 127),Z4062⟩,⟨(R u82 Z1107 82),Z2224,Z3617,(R Z4135 u115 115)⟩⟩,⟨⟨(R u7 Z317 7),Z1534,(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩,⟨Z650,Z1881,Z2891,(R Z3988 u96 96)⟩,⟨(R (R Z826 u76 76) u96 96),Z2056,(R Z3227 u128 128),Z4080⟩,⟨(R Z1177 u95 95),Z2309,Z3697,(R Z4155 u115 115)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2710,(R Z3931 u76 76)⟩,⟨Z669,(R u34 Z1917 34),Z2944,Z4010⟩,⟨(R u82 Z902 82),Z2102,Z3434,Z4098⟩,⟨Z1212,Z2335,Z3762,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
