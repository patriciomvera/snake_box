import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 90067113590792198824411146) (lf 120410416455883) (lf 1085497268139327664)) (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 120410953392339) (lf 3416479)) (node (node (lf 14429708439) (lf 1982693) (lf 14429708439) (lf 14429708439)) (lf 35737953558581) (lf 51133398278171) (lf 3547567)) (node (lf 1581213) (lf 614467) (lf 127558852821190) (lf 3187075))) (node (node (node (lf 4764852231) (lf 1876003) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 15906480331) (lf 8121131061)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 32439284441139) (lf 6241853525) (lf 3244315)) (node (lf 1269787) (lf 16711622839) (lf 6241869853) (lf 3178833)) (node (lf 1417379) (lf 1876169) (lf 132506789404841) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 114363102478534) (lf 136905641238745)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (lf 4094107701) (lf 48934106587159) (lf 3211559)) (node (lf 120407060603027) (lf 12550758555) (lf 6375989279) (lf 3375457)) (node (lf 56628540137479) (lf 127008023109831) (lf 15906726115) (lf 95667980976156))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 132505178595533) (lf 7852630077)) (node (node (lf 10537312403) (lf 16242098262) (lf 10537312403) (lf 10537312403)) (lf 31339772796951) (lf 66526426882133) (lf 3424567)) (node (lf 17044242358287) (lf 103916399665309) (lf 860261) (lf 3391851)) (node (lf 3825606697) (lf 15638012103) (lf 132507057627309) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 120410416439435) (lf 16443662563)) (node (node (lf 81605370723245044522893318) (lf 13087801408) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 106114751783057) (lf 133604958691475) (lf 3547567)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023605) (lf 12765570287955624935450) (lf 3293509)) (node (lf 1335331) (lf 1663171) (lf 1908841) (lf 3416479))) (node (node (node (lf 11208302727) (lf 15704342563) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 8707854109071898132620) (lf 134706483601589)) (node (node (lf 6420178585566483398790) (lf 1876035) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816619602099) (lf 7852433429) (lf 3359007)) (node (lf 32437673615379) (lf 136902151184553) (lf 121510733455517) (lf 3342675)) (node (lf 1876137) (lf 1630279) (lf 136905372803241) (lf 13087408144))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 1712209) (lf 136905574121656)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 12617996333166656798742) (lf 3359023)) (node (lf 120407194820755) (lf 35738222026797) (lf 193520355475536) (lf 3490145)) (node (lf 100616656707719) (lf 7896134315035445444742) (lf 15772442795) (lf 13087506460))) (node (node (node (lf 95118293049483) (lf 16241836086) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446959) (lf 132505178595473) (lf 208914994659388)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 8120901717) (lf 3326265)) (node (lf 10551960965571011592206) (lf 1581121) (lf 1908965) (lf 3375473)) (node (lf 12416524455) (lf 14027399305) (lf 62129722695729) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 1335363) (lf 1597579) (lf 1597579)) (lf 8633913991695816810658) (lf 5436448843) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 12885729344) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 8043744303020015894674) (lf 3162383)) (node (node (lf 118209782210711) (lf 16242262122) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719541) (lf 14698504347) (lf 3162443)) (node (lf 811043) (lf 696393) (lf 66527500755017) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1982499) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 44535523106831) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 15436636262) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133603213631667) (lf 14295916693) (lf 3522847)) (node (lf 50031738740763) (lf 33539064487963) (lf 778327) (lf 3539287)) (node (lf 1026919682631073954) (lf 47834057990151) (lf 1925227) (lf 9664503824))) (node (node (node (lf 9597722763) (lf 16241770542) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 5436465169) (lf 1990891)) (node (node (lf 10403111059) (lf 16242032718) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 119311441649815) (lf 3522863)) (node (lf 120409073868947) (lf 4094124077) (lf 13060754226330580041762) (lf 3260771)) (node (lf 127005338427527) (lf 5436416071) (lf 7584194667) (lf 15369207836))) (node (node (node (lf 17043571204103) (lf 13087752250) (lf 17043571204103) (lf 17043571204103)) (lf 35737416572945) (lf 1080978823360118928) (lf 3187075)) (node (node (lf 47830836371463) (lf 136354072559706) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 14564384981) (lf 3506491)) (node (lf 87421510402190) (lf 175926223011888) (lf 57731273482279) (lf 3506545)) (node (lf 15637815465) (lf 50033081294923) (lf 1657386792527921200) (lf 10604027934)))) (node (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 7315529805) (lf 133605898215603)) (node (node (lf 113811198713999) (lf 131954281152576) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607889) (lf 5973385299) (lf 3490065)) (node (node (lf 1777815) (lf 16644980856) (lf 1777815) (lf 1777815)) (lf 12953526455) (lf 6241869901) (lf 3440975)) (node (lf 1859747) (lf 1679555) (lf 108807751456828358694338600) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 102266258800686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 12322848423038629232654) (lf 1693419988130267224)) (node (node (lf 14027202705) (lf 16107724912) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 16443416725) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 6376087631) (lf 3391835)) (node (lf 56628540153895) (lf 118211393167559) (lf 1630362445917470794) (lf 16241524752))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 7583965257) (lf 1925307)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 118761685827734) (lf 3162419)) (node (lf 10478164998020038606868) (lf 4362575917) (lf 8929260084949279064226) (lf 3424615)) (node (lf 8486322021408760414342) (lf 7047159881) (lf 7584194605) (lf 16241623068))) (node (node (node (lf 25840603750411) (lf 12483076154) (lf 25840603750411) (lf 25840603750411)) (lf 91882494582086001678942224) (lf 50033618231379) (lf 3285391)) (node (node (lf 12282159251) (lf 15705350250) (lf 12282159251) (lf 12282159251)) (lf 828762948696850582) (lf 16711885013) (lf 3408193)) (node (lf 1302673) (lf 12953526449) (lf 1612345848116068390) (lf 3252619)) (node (lf 58827026571307) (lf 58829979607051) (lf 132507057660081) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 129206509478091) (lf 132506990543024)) (node (node (lf 43433863536647) (lf 16241868858) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783081) (lf 133605092925651) (lf 3449251)) (node (node (lf 12282159239) (lf 16643981413) (lf 12282159239) (lf 12282159239)) (lf 35737953558569) (lf 51133398212635) (lf 3178821)) (node (lf 12953297041) (lf 680003) (lf 127558852821158) (lf 3219847))) (node (node (node (lf 2617434119) (lf 1335397) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 13758980237) (lf 13724918087123332661300)) (node (node (lf 113810124955783) (lf 14362894422) (lf 113810124955783) (lf 113810124955783)) (lf 32439284424723) (lf 7852466261) (lf 3375389)) (node (lf 32437673631771) (lf 12953526453) (lf 761941) (lf 3162451)) (node (lf 1482915) (lf 1745101) (lf 136904835915977) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 117659421818926) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417102) (lf 114363102478478) (lf 136905641107641)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 48934106488855) (lf 3162411)) (node (lf 102814874558603) (lf 846779546229620890) (lf 6241853521) (lf 3408225)) (node (lf 88859811120682653817520134) (lf 118211393151111) (lf 15906726059) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 12214640694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189333009) (lf 114912858316945) (lf 7315628093)) (node (node (lf 14295474325) (lf 136353804124246) (lf 14295474325) (lf 14295474325)) (lf 30239992635415) (lf 5973401673) (lf 3522871)) (node (lf 1288081172555055126) (lf 106115557138589) (lf 893029) (lf 3457387)) (node (lf 7046832169) (lf 13490512009) (lf 1080994218402152620) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 129206509461643) (lf 16443662547)) (node (node (lf 96216999387275) (lf 113262583201856) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607919) (lf 133605361377491) (lf 3383707)) (node (node (lf 118209782145171) (lf 16242229350) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 12765570287405265141786) (lf 3342661)) (node (lf 319523) (lf 1728707) (lf 66528037642343) (lf 3539325))) (node (node (node (lf 13355786375) (lf 15704809578) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 1695823) (lf 136905641074869)) (node (node (lf 7600770206283894702214) (lf 1597541) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 100617462112403) (lf 14564368595) (lf 3408159)) (node (lf 50029859659795) (lf 16711688377) (lf 121510733389981) (lf 3408215)) (node (lf 1482925) (lf 56630151028807) (lf 8855486620552901755048) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 5436465229) (lf 136905573990584)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 12617996332616565440534) (lf 3440943)) (node (lf 102815008776331) (lf 35738222026781) (lf 193520355442768) (lf 3514795)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 15772246187) (lf 113260167282716))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 132505178579089) (lf 208914457788476)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 8120901705) (lf 3359035)) (node (lf 10671579287) (lf 35738222010417) (lf 1941733) (lf 3408241)) (node (lf 11342766217) (lf 15638143177) (lf 62129722499121) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 6241755211) (lf 16309313747)) (node (node (lf 113809185431687) (lf 15369502784) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 8929206032956583854226) (lf 3244303)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 12416639157) (lf 990912328639266970) (lf 3293515)) (node (lf 1368227) (lf 696397) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 11208417415) (lf 1982627) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 12322848423588720623686) (lf 66528306077785)) (node (node (lf 10035389090457605750792) (lf 15704342595) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133602945163411) (lf 14832836821) (lf 3178789)) (node (lf 50031738707987) (lf 33539064422427) (lf 778319) (lf 3178841)) (node (lf 1368103) (lf 56630687883271) (lf 59930565173323) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 62127843434513) (lf 1990875)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 118211661586583) (lf 3178801)) (node (lf 120409073868939) (lf 4094124061) (lf 13060772240729089523746) (lf 3309923)) (node (lf 127005875298439) (lf 5973286983) (lf 7315742797) (lf 126454307012636))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 1080978823360086160) (lf 3195139)) (node (node (lf 47832447049751) (lf 15435874405) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 136903762043081) (lf 3522875)) (node (lf 1302685) (lf 175926222979120) (lf 56631493189671) (lf 3277173)) (node (lf 15637881001) (lf 58829979623499) (lf 1657386792527724592) (lf 15369224222)))) (node (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 5436448781) (lf 1099011914909499570)) (node (node (lf 96217938911371) (lf 16241918016) (lf 96217938911371) (lf 96217938911371)) (lf 8855234388183685070992) (lf 6241820755) (lf 3211543)) (node (lf 14564139157) (lf 136902151184567) (lf 761947) (lf 3457359)) (node (lf 434221) (lf 1745091) (lf 108807751488355205353373736) (lf 85771570872336))) (node (node (node (lf 1188989886728839174) (lf 105564793733166) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 26941189349391) (lf 114912858300559) (lf 1693419988130267192)) (node (node (lf 7674638247921714299016) (lf 1982531) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 9003002018649834406036) (lf 3309861)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 6376087583) (lf 3490139)) (node (lf 30239724199943) (lf 127007486189767) (lf 1630362445917470762) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 5436416017) (lf 1794235)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3277107)) (node (lf 10478164998020038606860) (lf 4362575901) (lf 8929278099347788546210) (lf 3457383)) (node (lf 8486322024707295297670) (lf 5973286921) (lf 110016382146554406048989228) (lf 136349911810076))) (node (node (node (lf 43432789794827) (lf 15369453626) (lf 43432789794827) (lf 43432789794827)) (lf 91882494649641645356941328) (lf 50033618214931) (lf 3293443)) (node (node (lf 14429642899) (lf 16107044965) (lf 14429642899) (lf 14429642899)) (lf 101167352037526) (lf 16711885001) (lf 3473729)) (node (lf 1581215) (lf 106115490054320) (lf 1612345298024710182) (lf 3375481)) (node (lf 58827831877675) (lf 99739700883462732043010058) (lf 132506789224625) (lf 16241639454))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 113813212455051) (lf 132506722107568)) (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 97318524493969) (lf 118211795902611) (lf 3482023)) (node (node (lf 14429905047) (lf 16644874360) (lf 14429905047) (lf 14429905047)) (lf 66524816023607) (lf 12765570287955625001034) (lf 3195205)) (node (lf 1581201) (lf 811075) (lf 127558852591782) (lf 3375485))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 15906513101) (lf 136905641320661)) (node (node (lf 113811198697607) (lf 14630469699) (lf 113811198697607) (lf 113811198697607)) (lf 11289650596080848748562) (lf 5973385237) (lf 3391773)) (node (lf 50029859676187) (lf 136902151184565) (lf 761933) (lf 3277139)) (node (lf 1417385) (lf 1876181) (lf 136904835915945) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 114363102445710) (lf 136904835801273)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 12617996333166656897094) (lf 3244331)) (node (lf 120407060603019) (lf 1548349) (lf 1585318752055656528) (lf 3440993)) (node (lf 100617059377319) (lf 127007486173319) (lf 130307900137643) (lf 102265050841116))) (node (node (node (lf 9887797121271134789642) (lf 128655075131446) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695688745) (lf 132505178595529) (lf 208914994790492)) (node (node (lf 14295670933) (lf 14630559834) (lf 14295670933) (lf 14295670933)) (lf 1396146674501828646) (lf 8120901719) (lf 3211577)) (node (lf 1288081172555055118) (lf 106115557073053) (lf 958565) (lf 3309933)) (node (lf 7046897705) (lf 14564335817) (lf 1067481769849749676) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 8634058123378647646346) (lf 16443662515)) (node (node (lf 113809185431691) (lf 117660629778496) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 120410953375891) (lf 3293449)) (node (node (lf 100615985488007) (lf 136354877866086) (lf 100615985488007) (lf 100615985488007)) (lf 11511056563710617616424) (lf 14698569931) (lf 3162439)) (node (lf 352291) (lf 1859779) (lf 62129454243913) (lf 3359103))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 44535523139655) (lf 1103514964915290292)) (node (node (lf 1187857) (lf 1876163) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 14832804051) (lf 3473695)) (node (lf 32437673615371) (lf 16711622825) (lf 121510263619740) (lf 3424599)) (node (lf 1876141) (lf 56629748359175) (lf 9150634525732254580904) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 5436465225) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 119311441748167) (lf 3457327)) (node (lf 120407194820747) (lf 4362575931) (lf 193520221225040) (lf 3539297)) (node (lf 100617059360903) (lf 8486466154191170060422) (lf 1062978719843958954) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 132505178546321) (lf 3129438)) (node (node (lf 47830836371475) (lf 131956025983066) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957927) (lf 12691900403601495457864) (lf 3391803)) (node (lf 10671579279) (lf 1441187618913452080) (lf 2007269) (lf 3457393)) (node (lf 15637749927) (lf 15638012041) (lf 62129454063665) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (lf 8633913991695749628042) (lf 7315497035) (lf 16309313715)) (node (node (lf 96217938927759) (lf 126456722931776) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 8929206034056095482002) (lf 3326223)) (node (node (lf 7896026205551422750854) (lf 16242311280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 1810525) (lf 3342667)) (node (lf 1400995) (lf 11953940565911115726914) (lf 66528037642313) (lf 3473791))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 12322848423588720623630) (lf 66528305946681)) (node (node (lf 114908697059465) (lf 15705071722) (lf 114908697059465) (lf 114908697059465)) (lf 6863008549520194945170) (lf 16443449557) (lf 3195173)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 778271) (lf 3211609)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 59930565173291) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 7583965261) (lf 1990843)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 118761685926086) (lf 3211569)) (node (lf 6862900449933387776138) (lf 4362575925) (lf 133606435250403) (lf 3342691)) (node (lf 6715398561535624495238) (lf 5973352521) (lf 7315742765) (lf 128653330300956))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 1080978823225868432) (lf 3227907)) (node (node (lf 10256777044238822162438) (lf 15436914790) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101167352135846) (lf 14564384969) (lf 3350935)) (node (lf 10671595665) (lf 12953559225) (lf 1612345848116297798) (lf 3309941)) (node (lf 15637749897) (lf 58829979639883) (lf 1657386792259289136) (lf 126454441230366)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 7315628109) (lf 2007157)) (node (node (lf 113810124955787) (lf 136352327729216) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827363070096) (lf 7852433491) (lf 3277079)) (node (lf 1777849) (lf 12416639145) (lf 6241869853) (lf 3490127)) (node (lf 10773348927599370633250) (lf 1679561) (lf 136905372803303) (lf 86871082516496))) (node (node (node (lf 9731907719) (lf 11677491246) (lf 9731907719) (lf 9731907719)) (lf 26941189316623) (lf 114912858267791) (lf 1693419988130136120)) (node (node (lf 1204243) (lf 1982659) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 1761367) (lf 3326245)) (node (lf 87421711769739) (lf 12685107379) (lf 6376054863) (lf 3539291)) (node (lf 56628540203047) (lf 113812943986823) (lf 1630362445917274154) (lf 86871887822876))) (node (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 7583965201) (lf 133056612221114)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 1777753) (lf 3309875)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 1876069) (lf 3309929)) (node (lf 3288670247) (lf 14027399367) (lf 132507057873101) (lf 10603487262))) (node (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 106114751783085) (lf 12470386349580669698066) (lf 3326211)) (node (node (lf 10671546503) (lf 16108003440) (lf 10671546503) (lf 10671546503)) (lf 100617260679318) (lf 1117012018962530504) (lf 3506497)) (node (lf 12953313425) (lf 1597507) (lf 128108608643239) (lf 3424633)) (node (lf 58827831894059) (lf 99740291179273090748661770) (lf 132506990739664) (lf 136350046027806))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 129207314800843) (lf 1085497268139327664)) (node (node (lf 81605370723237347941498886) (lf 12885450816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849705) (lf 133605361361107) (lf 3514795)) (node (node (lf 100615985488019) (lf 128658296356966) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136297) (lf 12765570287955625000986) (lf 3260741)) (node (lf 105563720745104) (lf 1630403) (lf 127008761233574) (lf 3391869))) (node (node (node (lf 9597689991) (lf 15436374118) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 15906611405) (lf 136905641320629)) (node (node (lf 113811198828687) (lf 14631329882) (lf 113811198828687) (lf 113811198828687)) (lf 11289668610479358230546) (lf 7852499029) (lf 3490077)) (node (lf 50031738724379) (lf 16711622837) (lf 761885) (lf 3293523)) (node (lf 1482921) (lf 1026937276964864194) (lf 136905372803273) (lf 105562780467216))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 113813011087502) (lf 136905574121688)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 12617996333166656897046) (lf 3309867)) (node (lf 102815008776339) (lf 35738222026805) (lf 193520355475544) (lf 3473761)) (node (lf 127005338443943) (lf 127008023044231) (lf 15772442827) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 114912858284177) (lf 208914994790460)) (node (node (lf 954862087519248530) (lf 15369715802) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828630) (lf 66526426882121) (lf 3277113)) (node (lf 1288081172555022350) (lf 851282596235411612) (lf 1876195) (lf 3285391)) (node (lf 11879653543) (lf 15638077641) (lf 1974385) (lf 105563719991326)))) (node (node (node (node (lf 1335435) (lf 1597475) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 1679437) (lf 134706483716307)) (node (node (lf 87420906365063) (lf 119859653066816) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 133605092909203) (lf 3326221)) (node (node (lf 118208171532423) (lf 131957099724906) (lf 118208171532423) (lf 118208171532423)) (lf 11511308765289750364200) (lf 120410684874907) (lf 3211591)) (node (lf 417827) (lf 630857) (lf 62129454243881) (lf 3383707))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 44535523139599) (lf 1117027413064843444)) (node (node (lf 10035244958226898321416) (lf 15435874371) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 102816619585683) (lf 16443416787) (lf 3490079)) (node (lf 50029859659787) (lf 1531963) (lf 778331) (lf 3490135)) (node (lf 1876149) (lf 56630687948871) (lf 9150666052578913616040) (lf 119856431841296))) (node (node (node (lf 5033517067) (lf 131953073193006) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 7583965263) (lf 136904768684216)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 119311441748119) (lf 3506479)) (node (lf 120409073901723) (lf 4094124085) (lf 1859683) (lf 3162467)) (node (lf 127005875364007) (lf 1646665) (lf 1941613) (lf 119857237147676))) (node (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446957) (lf 941365585509941392) (lf 3162371)) (node (node (lf 30238650327047) (lf 16242131034) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957911) (lf 136903762043093) (lf 3473723)) (node (lf 10671546511) (lf 175926223011896) (lf 1892455) (lf 3482023)) (node (lf 12416589993) (lf 1663051) (lf 1657386792527921232) (lf 119857371365406)))) (node (node (node (node (lf 873787397950750854) (lf 13825761358) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417261) (lf 6241787981) (lf 16309182643)) (node (node (lf 113810124972175) (lf 128655746220096) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 1744981) (lf 3375377)) (node (node (lf 1237141) (lf 136355548954736) (lf 1237141) (lf 1237141)) (lf 106115288719529) (lf 6241869909) (lf 3359055)) (node (lf 1466531) (lf 1646787) (lf 66528037642281) (lf 3506559))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 12322848423588720590862) (lf 66527500640313)) (node (node (lf 14026940559) (lf 16107044931) (lf 14026940559) (lf 14026940559)) (lf 8929061900174174208146) (lf 16443482325) (lf 3227941)) (node (lf 85232590831888008332066826) (lf 1414163272303001626) (lf 6376087639) (lf 3359067)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 59930564976683) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 105565330604086) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 5436448785) (lf 1925339)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 118761685926038) (lf 3244337)) (node (lf 8043618171440365453450) (lf 35738221912093) (lf 8634112179769926238370) (lf 3359079)) (node (lf 8486285992611741450374) (lf 7047094345) (lf 7584194637) (lf 131951865233436))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 91880723694654925561987088) (lf 1728595) (lf 3260675)) (node (node (lf 10671546515) (lf 15704342629) (lf 10671546515) (lf 10671546515)) (lf 101167352135830) (lf 16711885015) (lf 3375425)) (node (lf 12953313437) (lf 12953559217) (lf 1612345848116297766) (lf 3342709)) (node (lf 1400875) (lf 50033081278475) (lf 132507057856689) (lf 128653464518686)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 14027432139) (lf 8121131093)) (node (node (lf 113811198697611) (lf 13826023502) (lf 113811198697611) (lf 113811198697611)) (lf 1466419) (lf 5704933397) (lf 3162395)) (node (lf 972878684649324680) (lf 136901614297257) (lf 6241869909) (lf 3539279)) (node (lf 1384611) (lf 1745097) (lf 132506789404873) (lf 10939924496))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 25841409253391) (lf 113813078204559) (lf 1693419987324829752)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 48934106587207) (lf 3162407)) (node (lf 102814874558611) (lf 12550824091) (lf 6376054815) (lf 3318163)) (node (lf 56628003266567) (lf 127008023060679) (lf 1630361895557480490) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 101553901283135817486237712) (lf 7852630109)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 31339772796967) (lf 5973401685) (lf 3326259)) (node (lf 1302559) (lf 106115557187757) (lf 827491) (lf 3342697)) (node (lf 3825541159) (lf 14564270279) (lf 132507057873069) (lf 10940039198))) (node (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 97318524526737) (lf 12470404363979179180050) (lf 3350935)) (node (node (lf 12282224791) (lf 1982565) (lf 12282224791) (lf 12282224791)) (lf 1515577) (lf 51133398278219) (lf 3522881)) (node (lf 1286289) (lf 581699) (lf 128108608413863) (lf 3449251)) (node (lf 58827831861259) (lf 99740291233316286277107722) (lf 132506990739632) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246e13582751075 0x246c3d082690f4d 0x247629984329237 0xe142ba491f889e) (w 0x6442bb492186fe 0xf941d349238316 0x111c1ee8442924b 0x15d41d484d4924f)) (q (w 0x24ae3c787569253 0x1bdc354c78f0d51 0x24be3c786f6925b 0x14bc498c13102c5) (w 0x23c43fe88851267 0x1bfe34486fe926b 0x160249bc77f0ef9 0x13d41d349398aaa))) (q (q (w 0x24ee3c786c889eb 0x1df63be877f0e89 0x18e249ec5350a95 0x4c443e493f8b16) (w 0x1aa43a0494191d2 0x19b24a2c1671287 0x1d02345c68b0f1a 0x1e3c3c649478f1e)) (q (w 0x252e33689498e82 0x1e3c375494d8a96 0x1fe422e879c8dd7 0x1d6e342875a929f) (w 0xbda364c92f0d91 0x7b42d7495185fe 0x2556016844492a7 0x1114492c41f1249)))) (q (q (q (w 0x25663c7876892af 0x119c1d3495b8f1a 0xacc17b446388c6 0x10141d3495d81f2) (w 0x258634486b092bf 0x90234cc74b0d31 0x24ec3b44963837a 0x259e134837292cb)) (q (w 0x25a6476851d0fad 0x1e624b5c7970cd9 0x1ac6358866d0d12 0x25b6366876f0d59) (w 0xbda4b7c34b0fad 0x14c446a497181d2 0x4c40b249738a5e 0x255e4ab844692eb))) (q (q (w 0x25de29785350fdd 0x1f944bcc1fd0485 0x18dc2fa497b8fc2 0x1da41b9854b12fb) (w 0x23a24bfc6f70e82 0x1b624c0c8d50782 0x67415286b30f02 0x260e08881708db3)) (q (w 0x16b24c2c30505c9 0xdb24c3c3e10afe 0xb543174989869a 0x18841a786669317) (w 0x9942cb85f0931b 0xf741f284d8931f 0x1d5e4ac87569323 0x17442c585790bde))))) (q (q (q (q (w 0xf2c23083a692b3 0xb2415a499387ba 0x265e37586f6932b 0x193a4ccc59d0bfd) (w 0x24b40b3499b89ee 0x1e243a1499d86e2 0xcac1bd499f8f0e 0x228c40d80169343)) (q (w 0x26963a587489347 0x26a62a489a78dfa 0x1c7238dc76f0e35 0x26ae367871d8e96) (w 0x1522370c6830dc1 0x1e2437c49ad9286 0x14dc3f749af8f0e 0x26ce3c787369363))) (q (q (w 0x1a1c37849b58e82 0x26e63c486ec936f 0x26dc39d49bb8d56 0x229c40f8016936f) (w 0x22244068016903f 0x21c44048016901b 0xe5433f870a9013 0xf0422049bd8d7a)) (q (w 0x1e4e3c9866c937f 0x231227ac4f109e9 0x1b324e0c81f013a 0x540aa49c38d0a) (w 0x14bc47341558022 0x1cb63bf872c938b 0x201642d8805002d 0x19b4366876f0f29)))) (q (q (q (w 0x1b424e3c2450d9b 0x82412946d18d12 0x217c18288e29393 0x73c17e49cb911a) (w 0x217c272886a939b 0x27463c48786939f 0x192a357c6870d5d 0x7b40d849d389ee)) (q (w 0x1b943c186b493ab 0x1d242a446e5833a 0x29c12946878d0e 0xa9c33c86da93af) (w 0x206c0d846798d72 0x1c0c1ca46db91b2 0x67433f86bc9037 0xe54161870b0cff))) (q (q (w 0x15b431389d48587 0x1af60c9864b0c9e 0xdc24eac52f103d 0x123426b49d9934e) (w 0x64c0cb82fc93b7 0x52c0a3881e93bb 0x26c0b849df829e 0xe1c1c584da93c3)) (q (w 0x2796053817093c7 0x1c5a4f3c28b06f5 0x1e3e3a087178f1e 0x1cac4f4c7890e71) (w 0x1a0c3ac85788e57 0x237c2ce88da8d07 0x110402d80a893d7 0xe1c1e649ed888a)))))) (q (q (q (q (q (w 0x21344ac884a93df 0x1fb24acc853109e 0x14ec46a49b19362 0x16124d8c9b10a7e) (w 0x73c12b49f1839e 0x110c1e6806113e7 0x1e324fac09f088a 0x27de3368371125e)) (q (w 0x226a4fcc6550ff5 0xe342c349fb8caa 0x194444d49fd870e 0x28062c5857893ff) (w 0x1b9648186e5061d 0x2006400883f002d 0x27764f189dd002d 0x205e44f8817002d))) (q (q (w 0x39a501c5350ff5 0x83412940e7859a 0x1812503c09f140b 0x121426b4a099326) (w 0x64c0eb4a0b89e2 0x17fc1f385ac83af 0x183415b4a0d8c06 0xa0c12a4a0f859e)) (q (w 0x48c3e94a11838a 0x1e5a509c87d0fea 0x1ac40b347978e96 0x15a42b686488d63) (w 0xf941f58604942b 0xf9420f8474942f 0x1db250cc445088e 0x139442946858d0a)))) (q (q (q (w 0xe8c23a476d9086 0xf142224475873e 0xd4c0fe83389437 0x287e1338372943b) (w 0x1112510c77b0c7d 0x15ac2f24a238892 0x289e37b836e944b 0x28a61b78997066d)) (q (w 0x1acc515c7810cdd 0x1e92516c19d0006 0x28be43987e5012e 0xdc2518c1fd048d) (w 0xd34364c2430d92 0x19bc0014a3384ce 0xf744f7466f8ce2 0x1dae4e8876a8ce3))) (q (q (w 0x110a51ac0350889 0x84a338c4470ce2 0x265c19c4a37844e 0xa541b3837a932f) (w 0x28ee0d281a71473 0x28f644281fd10a5 0x231251fc53311a1 0xe9a520c52f0a66)) (q (w 0x6f41234a4388ca 0x1a2634486f2948b 0x1bce29383530cd1 0x15660cc85670ab1) (w 0x230a523c6eb0f09 0x14cc4b984070a62 0x292e18283729493 0x293622e826b0be9))))) (q (q (q (q (w 0x17d2527c34b1451 0x1f9a528c58b08ba 0xc144604a53860a 0x1dbc3b14a559112) (w 0x8a411782528ec7 0x1dbe0f38252845f 0x1d8252bc1fd0b79 0x119422247618f12)) (q (w 0xd14376833894b3 0x1a2419a46818d02 0x25964b282428ddb 0x10ac051852f1381) (w 0x14bc43b49c19482 0x51e0a4814714b7 0x23aa52ec5cf0bf9 0x1e043914a5f8a5e))) (q (q (w 0x1c42530c7030e47 0x99c3db47118f02 0x8dc1348a63909e 0x298e48d8a6294cb) (w 0x226a533c5d10cd5 0x29ae4478a698ca6 0x29b6051803302e1 0x1d62537c5d10be5)) (q (w 0x7a417b47598efe 0xf04223477f83ae 0x29a4297888e94e3 0x29d602b844294e7) (w 0x110a53bc3530f8d 0xee42204a79814e 0x180c0f885ac94f7 0xf0c26d4a7d8bfa)))) (q (q (q (w 0x2a06051844694ff 0x191c32782d50c59 0x162430e86469507 0x2a1e2c4864e950b) (w 0x191c32581f30b55 0x17d43ab85789513 0x2a2e10782568eaf 0x111a546c7630b79)) (q (w 0x7a40eb4a8f814e 0x2a4e3bf82fc9523 0xe540018a2b0e05 0xa841518a2c8e07) (w 0x67e0cf80169457 0x67254ac2b105f9 0x159c2ab49bd937a 0x2a5e1ef83c88aaf))) (q (q (w 0x152a4ecc9d90a8d 0x1d2c3b84a9988ba 0x2a6e24584d68ee3 0xbda33cc6790339) (w 0x1e243554a9d8556 0x252e4a58546953f 0x1414550c9e90f21 0x14bc28d8aa38cda)) (q (w 0xfc41fb8702954b 0xf9c1ee858487e3 0x16164dd833887ef 0x1792553c35b06dd) (w 0x16743024427884e 0x1ce654f87388bcb 0x24c609885091262 0x2a7e23d84790e05))))))) (q (q (q (q (q (q (w 0x18142fe8231084d 0x195c32884929553 0x2ab64a1854a9557 0x136a557c12302c5) (w 0x146c2844ab18782 0x1dbe3b782569567 0x2ad6222802f13d9 0x151a53ac05f14e9)) (q (w 0x1d2255bc507136a 0x9cc2f847498ee2 0x1cfc35d819d0b1e 0xb1c1ac83950e12) (w 0x1e14332866b0946 0x11642f747718ed2 0x2ab40b14ab98b1a 0x2aee22785ee955b))) (q (q (w 0x75a55ec44d0a95 0x1e5c3974abf83ce 0x19b23cbc4c90cda 0x149c4a54ac18f22) (w 0x72418e82fa9587 0x2b1628d894a863b 0x1e1e3c387890f21 0x2b1e33287918cda)) (q (w 0xe52072c0e5023d 0x1e14333470b8e16 0x2b2e4d7866a9593 0x1d04566c4490a91) (w 0x251c2a24acf8886 0x1d2c397478d8f1a 0x19b43c3866a8e5f 0x1e5e07987968f0f)))) (q (q (q (w 0x1e624a3c4490865 0x19b419d8ad18d12 0x1b8e38086e295a7 0x1c0633682e70f32) (w 0x2b5626a803509ad 0x110256bc3210c99 0xcda56cc4430062 0xf2c26a4adb86a6)) (q (w 0x2b641e64add95aa 0xcc0eb43cd8882 0x2b4a56fc2f505ee 0x3cc0b14ae18262) (w 0x256e4ad866c95c7 0x16942c181e90c9d 0x160c01b83c895cb 0x254c2c34ae78b02))) (q (q (w 0x167432349538b02 0x2bae017844495d3 0x2bb622483ef0799 0x16aa577c1310675) (w 0x4c42844af183da 0x2bd608284da95e7 0x19b2384c7090729 0x1e343364af78a76)) (q (w 0x10d43c785488f1b 0x29841ca478f80ea 0x2be627c864a94c3 0x19b239dc74b0e75) (w 0x24bc39b4ad195a2 0x24be07982e68e6f 0xcda071c0e30975 0x25242a444bb95a2))))) (q (q (q (q (w 0x141a4a4c51b15ee 0x10ca550c66d1542 0xebc48f4af7875e 0x2bee1e084d4923f) (w 0x59257ec59d0bf9 0xc6c3254aff80ea 0x15661c685589603 0x155a067c0cf01cd)) (q (w 0x65c15b40e78332 0x7560c981d4856f 0x12420edc19303b5 0x15b431644918716) (w 0x156e0cc855a8aaf 0x124a1e4c3870791 0x65410844938716 0x84e0ca82128423))) (q (q (w 0x76224ac38b0929 0x15a44c341d98326 0xf2e1c383ca8c5b 0x262a15ac1970569) (w 0x15b431749878ada 0x8560ca82148c5f 0x2492206c3890819 0x15a42d549258712)) (q (w 0x16be2b485ae8b57 0x16b22f1c56b0bc5 0x65c4ca45ad8ad2 0x26560cb8a0e9317) (w 0x25da507c36914c5 0x65451b49c19382 0x298e1c38a96946f 0x80a54bc38b1555)))) (q (q (q (w 0xe041ff4203831a 0xff61c083fc87ff 0x8121fdc38107f5 0x15842cc4205831a) (w 0x166e2b0859a8b33 0xa9a311c5650c45 0x63c15242a7831e 0x176e2b185da854b)) (q (w 0x11f223fc38308fd 0x634100447d8706 0x70e0c581c28403 0xed21dbc37f076d) (w 0x6442a843b586fe 0x154e0c885528aa3 0x2a2a505c0fb1415 0x40c18e4aab8136))) (q (q (w 0x2ace2978ab2863b 0x25d24c9c3871325 0x63c36c4b038a6a 0x1b9641a86e48db3) (w 0xfc24fac01113e9 0x14bc56243f18702 0x2a7e1c18a9e958b 0x2ada556c5351559)) (q (w 0xe1c5044ab78a5e 0x252629a89489413 0xa582c45d0a99 0x19f4001467b8cf6) (w 0x19ce33980028cfb 0xa33ac6750005 0x1acc0ce40038cee 0x1ace35a819c8cef)))))) (q (q (q (q (q (w 0x67235ac6b70339 0x1aec0ce46b78d72 0x1ae63828394833b 0x19b21cac7070729) (w 0x1e5433646bb8f32 0x1a963c486a48cdb 0x1d3a353c74b0d4d 0x1e0438647058f02)) (q (w 0x1a463c086908e0f 0x1afa34fc7810d3d 0x1e0436146bf8f02 0x19ce3c186728d87) (w 0x1ae2359c7830d65 0x1de433a46b98f06 0x1ad63bc86b48ceb 0xa386c7670ea1))) (q (q (w 0x1d9c35b40038ece 0xe563b383948d6f 0x1c4a346c73f0d19 0x1cfc39347138e7e) (w 0x19ee39f867a8e4f 0x1a3a384c73f0e11 0x1bd434a468f8dea 0x1b7e37a86de8d2b)) (q (w 0x19f2374c6f50dd1 0x64c00b467d8dea 0x68e0d180168327 0x5a0ccc199002d) (w 0x65400b41898312 0x65e0cb8016832b 0x5a0d0c1a1002d 0x208c00b46f59022)))) (q (q (q (w 0x1d2e3ef80168e7f 0x5a3a7c827002d 0x20bc00b47519066 0x1de63df80168ecf) (w 0x5a3c0c837002d 0x1e7c00b47839056 0x2600481b0802f 0x6c2007c00f0361)) (q (w 0x204c0d840138026 0x15461c285508363 0x15422a9c3850aa5 0x157c2a945518abe) (w 0x1e261c680e68aa7 0x18b22adc5670ab5 0xe340cc462d83da 0x62640781888333))) (q (q (w 0x1cfa1bec37d0de9 0x22b40d846f59156 0x1cfe3f4874a8363 0x1d423a5c8b10e9d) (w 0x22e43b3474f917a 0x1d9e3e487788ea3 0x1e0a3bcc8c10f01 0x1ea400b4781916a)) (q (w 0x1e0e29f8ae2802f 0x27d23cac53b1261 0x14fc3cb4799800a 0x139c27087088f2f) (w 0x139e1fa8af689c3 0x8c40d285ad0c09 0x49c56d479f944a 0x199c1b5863a8f53))))) (q (q (q (q (w 0x1a144e8877b0be2 0x1efe3368ac10d16 0x1f260078009032d 0x26f23efc34b06dd) (w 0xbf22c8c5910b26 0x35454945939522 0x1a2c37b480f800e 0x204e4ad85f29023)) (q (w 0xbda411c3330b79 0x19ec36e4827899e 0x20be20083cc9057 0x1114220805b0819) (w 0x18141188a249067 0xd6433f48378bfa 0x22b63128ae89157 0x1242458cacb06e1))) (q (q (w 0x20441b9493181aa 0x2a4633e872893eb 0x3c00980091001 0x55e003815695b7) (w 0x1e1a571c1fb1379 0x2bde426884f0ba2 0x2c1e159810705ed 0x22c24a8c29f12a1)) (q (w 0x17f430285cf04b2 0x174440948b18b3a 0x2c260f382f49027 0x136a585c6531089) (w 0x1abc0b14b0d878e 0x1e143344b0f92d6 0x2c4e408836e9623 0x16c00289ef0889)))) (q (q (q (w 0x2c5e07484d8962b 0x25c258cc02f0325 0x1c243ae4971853e 0x2c6e07683f08ebb) (w 0x176e2ed87090ec9 0x26f23b2c05b1001 0x17ba58ec5d90bae 0x17442f74b1f92b6)) (q (w 0x2c8e23b84d69643 0x141a592c61d0c95 0x203a593c1250a42 0xea426d480f81b6) (w 0x2cae2c485fc9653 0x11f256dc84915b5 0xfd45514a6194c2 0x141421685449547))) (q (q (w 0x1cb44f489a5098a 0x2cb63c98ac112d6 0x135a3c6c44f0f19 0x1a1c4b54b2f8202) (w 0x2cc61498ada8d0f 0x124a599c5d10cc9 0x2cd626c84d501aa 0x2cde1df859f0b01)) (q (w 0x213259cc3bf0b01 0x2cf62e88b3b8ca2 0x1f84095872508f9 0x112c5978509072a) (w 0x2b04343847713d2 0x20f442383f51546 0x139427584dd1676 0x214c428876d09d2)))))))) (q (q (q (q (q (q (q (w 0x214259fc78d165f 0x12743324b418ca2 0x11342258a610b9e 0x269428485450196) (w 0x2b044b589e913a2 0x2d0442683f51546 0x2d0e25e883d108e 0x298424e8b2b0c71)) (q (w 0x32c224844d0896 0x27a44d285090a8a 0x1e4c560896b126e 0x2d0442683f51546) (w 0x20f442384bd1686 0x2cfc4278b2f10a6 0x132400e84389657 0xebc2a843b18762))) (q (q (w 0x11402584390b7e 0x206c3a983b10cde 0x1514226844b0e12 0x1d8438e89a50a12) (w 0x2b044b5872d13d2 0x2d0442683f50f26 0x210c596847b08f2 0x20f44238b2b0763)) (q (w 0xbda595cb2f0ffe 0x41426c4b2d855a 0x2cae28d8b2a965f 0x2cfe20b84130865) (w 0x10cc024801d0cf9 0x31c23f4b43886e 0x21425a2c4c50992 0x2cac5a3c8450ca6)))) (q (q (q (w 0x2d264c682009657 0x10dc219804907fd 0x2c360898b0c87ff 0x151a3afc67f0ebd) (w 0x269c2a34b4b933e 0x33c08f4b4d86de 0x161c1f08582819f 0x2d461e384d8969f)) (q (w 0xdca5a9c9ad02c5 0x35c17b4b558dee 0x2d661a689f696af 0x19a2411c8230a11) (w 0x175c2f74b5b8c6a 0xe7c1df8b348baf 0xe742cf883696bb 0x2d7e0748b228b3f))) (q (q (w 0x1dda5b0c2b105e9 0x149c2a44b638cfe 0x14ac29483a696cb 0xbfc30e86488a57) (w 0x1bfc4e8836f0cd2 0x11242a4874d0e86 0x1b1410148b19162 0x167445842038d6a)) (q (w 0xffc388881a8d8b 0x2d9e18d837a9163 0xd4c2a4899f0cd5 0xdc0ea499f8a4e) (w 0xada5b4c5830b02 0x2dae17e82fb0592 0xbfc5b6c4dd0c95 0x2dc617f837296df))))) (q (q (q (q (w 0x2b5426b81091001 0x2496255892496e7 0xe9a5bac2ff0c91 0x13bc1d34b778b4e) (w 0x168c59c4b7989e6 0x2d460898b509673 0x2dee27d84f9074d 0x2df61cf85a71505)) (q (w 0x193a5bfc5570c95 0xd341b7432b8656 0x2e0e1a683709703 0x15e25c2c2af05f9) (w 0x2a142f74b878b12 0x27443a386850cca 0xc5432547478e86 0x2e2616b8556950b))) (q (q (w 0x2e2e2d581a70aad 0x2a125c6c34d13b1 0x2b945b44a858c4e 0x1b161a686c495cb) (w 0x2b6a5c7c3e50b3d 0xc843254adb8bc2 0xec427b8b2a9723 0x1ffc41e88470a36)) (q (w 0x113c59043b189ba 0x21441d88b0a9643 0x19942248a5c8763 0x146c3a087850a8a) (w 0x2ba430e868b14bb 0x2cac3c6884f0b3a 0x2cea3c6c51b0762 0x1a2c42787691642)))) (q (q (q (w 0x2cac2c4859d1727 0xf4c2194b9590a2 0x12640658a61089a 0xfd455185d31566) (w 0x18743328651109a 0x1e1438e873b0c8e 0x20f4423868b12d6 0x146c1d88b2b10a2)) (q (w 0x2b723c6cb950f1a 0x2b764268aa308ee 0x2e4e42885891725 0x2e4c2d3865115b9) (w 0x2cac428842b107e 0x1e34421851b0762 0x187459e86648f1b 0x21441d8878d0c8e))) (q (q (w 0x1a2c3c2851b1656 0x12641e98a6095bb 0x2cc259ec5450866 0x114430387a103de) (w 0x2acc0658b3d0892 0x21341fa8aa30ba6 0x173c56e884f1682 0x193c30e86270cca)) (q (w 0x1c7439d878d0c8e 0x1a2c4b587410f0a 0x2cac428883d108e 0x1c0a3c6c51b0762) (w 0x11342258045003e 0x2acc21c847908f6 0x146c1fa8aa309ce 0xebc4b5873b0e3a)))))) (q (q (q (q (q (w 0x1d641d785791676 0x16245ca87931096 0x21443ff883d108e 0xec43238b2a88f3) (w 0x17f425f89468763 0x1e1433285cf14ba 0x2a8c2e8884f0a36 0x19945a0884d07ea)) (q (w 0x1e1438e83b10c3a 0x11e428d868b12d6 0xec64288b0b0f1a 0x2ce223cc35f06f5) (w 0x5d43e044e78aaa 0x1e3609881270fc2 0x16022eec5dd074d 0x2dcc3f049478782))) (q (q (w 0x2acc282813108ee 0x25d40b987e094bb 0xec4420844300da 0x9e435986d495bb) (w 0xf0c4aa84d88dab 0x2c2e046844692ab 0x1c4640d871107f9 0x2cae2d4859d03ad)) (q (w 0xd3412c89a11075 0x2bdc2e885f1068a 0x21342c4859d109e 0x2b924d0c68b0ed2) (w 0x1112572c64f0642 0xf044df89550eca 0x187417f864c8ecb 0xd4015811e9663)))) (q (q (q (w 0x1d242f9402b93de 0x26fc20184f49673 0xec44208849107e 0x131401283b69677) (w 0x35426c43b7898e 0x1d9657d83c10eca 0x2cf61cf83b91669 0x1d925b9c0590885)) (q (w 0x2cee1d888411676 0x2ac25c9c9551001 0xf9c4a94b958216 0x1df63be8546972f) (w 0x19fa5ccc6b90e1d 0x59a5cdc26f04e6 0xaec36c4b9d81e6 0x2e861f78442973f))) (q (q (w 0x2e8e38487750c45 0x155449c8b971675 0xec442083c11092 0x191c3048ae49273) (w 0x195432888391342 0x1b422149a189ba 0x26864d0885295cb 0x208c25183f31745)) (q (w 0x1cec3b08ab90cca 0x2b041a787690f0a 0x174457b868b12d6 0x194441c8845109a) (w 0x20f442386550ca6 0xfce4d0884b109e 0x2e8a4d0cb630c45 0x110257bc2c70946))))) (q (q (q (q (w 0x42c26b4b3b87c2 0x2bdc3324b63891e 0xfcc4284af78cd6 0x18cc2f743f39296) (w 0x1e4434586650ed2 0x213c49c884d0ba2 0xec442087650892 0x1e46318876d09ba)) (q (w 0x1e843b881851075 0x1da42f7845d08aa 0x2d0442685d10d16 0x13ac3ff883d108e) (w 0x252c3c8884b0b16 0xfce1f9884f10a2 0x26fc2f7c4210bf9 0x1f823b8c4610b3a))) (q (q (w 0x110c036809d12ea 0x11845214791880a 0x2bec30789469273 0x186a521c59d15d2) (w 0x189426b864b05de 0x1e445c94b418906 0x169c41b4b9388c2 0x29ea5cbc3a708ca)) (q (w 0x7bc56d4a7b88ca 0x17f430288370c4e 0x2b6e2ce8ae90c9e 0x2c545d2c6530819) (w 0x2e9e5cb839f079a 0x2bdc06685b70675 0x152424c83d514c2 0x27443a085070a12)))) (q (q (q (w 0x1aac35489b913d2 0x2743f0813112ea 0x194c221884500da 0x20e45cb8405081e) (w 0x2d8c32a8b411002 0x12f441e88471092 0x2134521883f01ce 0x13744aa88530ca2)) (q (w 0x24a23f0c3b11082 0x2e4c52e848f0b66 0x194c41c88450f22 0x173c2fe85890caa) (w 0x211c2a483d515ee 0x1a2c3c28741107a 0x1d644b5873b0d5e 0x2134521884b0f26))) (q (q (w 0x210442984dd0ca2 0x262a3c8c40f0762 0x192c30d865501a6 0x120c312880189ae) (w 0x21243f08791172e 0x290c41f865101ce 0xec4420885309ba 0x18945a088008f23)) (q (w 0x1e442308b970906 0x20fc521865101ce 0x214c1d888411092 0x6c057479189ba) (w 0x1e8433e8065003e 0x20e43c68135024e 0x1a3c3ff883d0caa 0x12fc2c482590af2))))))) (q (q (q (q (q (q (w 0x14242fe860308f6 0xfbc21085d50a0a 0xf343858af7108a 0x20fc1ce840f105e) (w 0x137c271883d108e 0x1d645d3884b1086 0x1e4c34b87850e76 0x213456d868b12d6)) (q (w 0x1e44424883f0ca2 0xec4420885309ba 0x2be224868680cb 0xfcc428894b00ca) (w 0x4d60f7860480cb 0x24e223dc4dd1295 0x20fc57d87650906 0xfbc56e44bf9092))) (q (q (w 0x19ac1a988230f82 0x15242248a7d0b9e 0x1d844f486311092 0x1a3e35d89611582) (w 0xe7434bc3b91065 0x1e142a4868f0892 0x2114426868b0e82 0x195432986511072)) (q (w 0xec61d88841097e 0x252a25fc4210f3d 0x20da347c6310eda 0x12fc53e45ef8bde) (w 0x1d961f78446897f 0x194441983e1106d 0x1db6232839d0ca6 0x214423d83b10d1d)))) (q (q (q (w 0x152a032c06507e6 0x13942a543b18e92 0x136c21f851287e7 0x1a3e1e28446887f) (w 0x196032851b168d 0x2bea3c6c4ab0925 0x1e461e084d901aa 0x1e7e06c80d11561)) (q (w 0x1f062c083eb12a5 0x11023f0c1e703a9 0x17b41b947ff8842 0x24dc37b854b0c7e) (w 0x25ac3c9868b134a 0x208e3a485f49003 0xbd241cc9b70671 0x1a2419c483d853e))) (q (q (w 0x2106194864e907f 0x1924423c4b50aad 0x117459c8a989093 0x213625885129097) (w 0x17d2494c1270a0d 0x2c9433449538b12 0xcc06a819292eb 0x26de1e184d89317)) (q (w 0xb0a521c51b1719 0x784110841b094a 0x2e0a110c15b02b2 0x19aa161c51b1352) (w 0x7dc12944a586a6 0xf0c28784469353 0x12ac4ab4a5d94fe 0x2a6653f83c309b2))))) (q (q (q (q (w 0x16562ca85971639 0x110a2cbcacb1705 0x4b433e4acb813e 0xd541b74adb8252) (w 0xb143344add8612 0x19da592c35506de 0x2e0a59cc25b04c2 0x19ea4cbc34d132e)) (q (w 0x6725a0c12b025e 0x1f825a3c25b04c2 0x21a23f0c02f0496 0x24412a4b8d8ca2) (w 0x2e9e14682529727 0x94a5d4c5cb04a5 0x17ec12a45f98bf2 0x2eb614082529757))) (q (q (w 0x21845d7c65310d1 0x2ece04f84469763 0x95a5dac4ab0921 0x21925dbc76f03b2) (w 0x28dc12b4b8d971a 0x84c1284a3784aa 0x2eee14682549773 0x11125dec5c30c05)) (q (w 0x12ac4984bbf814e 0x2f0620f840c9263 0x1cae285872b0989 0x5925e1c1ed03b1) (w 0xe9a5e2c1250a76 0xd141b843bb8776 0x25dc3298a02978f 0x1bac3c286f292ef)))) (q (q (q (w 0xf0c04984448de7 0x2f260d982449407 0x2a0e5418b8b1511 0x1362544c6d11791) (w 0x28325c5c4d51316 0x25925e4c1a50502 0x28fa4b2ca6f03fa 0x5c251fca410ca6)) (q (w 0x1362520c1090292 0x1e361e18a7f0f1a 0x28da5e5c0d3032d 0xd40198a8f1492) (w 0x29264bb8005021e 0x2edc0ec81a50425 0x2edc02e8bcd946e 0x2f065e08444979f))) (q (q (w 0x17451b4bd1951e 0x249426c4bd384ae 0x29fc5478925888a 0x17543334bd58786) (w 0x2f661ef83ca97af 0x28b25edc4db09ae 0x73c17d421b8436 0x29c080817097bb)) (q (w 0x2f7c32988e097bf 0x2f7e4bb8a3f0a62 0x2f86329853111c1 0x2f8e0ca819304ad) (w 0x2f961c38389151d 0xf0c53f850f151d 0x5245f18a4917c2 0x29c5ef814f029a)))))) (q (q (q (q (q (w 0x53e4bb8a3f17ca 0x143e053810f17a9 0x2f34524c11d05ed 0x29245db4bcd8b96) (w 0x35c06c84d7179a 0x277c02f881f0f3e 0x235428780a702e2 0x14bc0a788e70a62)) (q (w 0x135a5e6c977147e 0x5c406b80d91492 0x14c446a850f103e 0x29c297814f11ce) (w 0x23ba524c977147e 0x29245e78bd58ca2 0x2f3454783c113be 0x29c0b888e70a1e))) (q (q (w 0x53c46a8977147e 0x1d5a524c5310a5e 0x118447888ed0b16 0xea45f284f509ee) (w 0x235454784491302 0x14bc0a788e70a62 0x94c12c82570366 0x29e40b88a4900ba)) (q (w 0x25dc51f80a7179a 0x2f3e166811e8eaf 0x277c1768617056e 0xf045db8257001a) (w 0x29e412980b9007e 0x143c5e68a8f0772 0x292402e876f11ce 0x25dc51f80a702e2)))) (q (q (q (w 0x53c46a875709ae 0x23b205cc5310a5e 0x24ac14085790b16 0xdcc18986f7001e) (w 0xde41908a7311e2 0x96405c82f705fe 0x1dbc5db82530366 0xf04524805d04ae)) (q (w 0x2f3454783a91302 0x235428780a702e2 0x14bc0a788e70a62 0x2eda05cc977147e) (w 0x111422183c100c2 0x235408080b88a1f 0x25dc297814f0a62 0x161c0f681d48173))) (q (q (w 0x11a43d7414f8b02 0x756134826711da 0x16fa3abc4210885 0x28c50d492b8a9e) (w 0x29261e0858693bf 0x1d3a547c3c1029d 0x5340a48bcd8ca6 0x7a415b82f697bf)) (q (w 0x2f9e5b581d7034e 0x173c5f4c5270949 0x1ebc13588ed0bfe 0x7542c48a7302fa) (w 0x1e14120857904b2 0x1bbc37589c30eb6 0xea405c884512ee 0x287425e852f1302))))) (q (q (q (q (w 0x211409088eb03fa 0x19440eac0b90a5e 0x29d42238981037a 0x1f3c422805f097a) (w 0x2f7c2978877027a 0x1bbe4bb814b0172 0x293c4c0c17b14e5 0xbf417d829f05fe)) (q (w 0x111c32881d50366 0x1f3c02f812114ea 0x21840a58877027a 0x25dc0b58bdf0dde) (w 0x275429788ef0a5e 0x28b20eac97717be 0x23aa0dbc1bf036e 0x2872377c52f17aa))) (q (q (w 0x23bc30d861d0de6 0x1f3c37785b101ce 0x35c06c852f108a 0x7543cf81470276) (w 0x278c09080b917be 0x2a62073c97702d6 0x5ac07389e3138a 0x5ac0738a5d12ee)) (q (w 0x5c44bb40e792ee 0x285448240e781ce 0x19442ac85cc828f 0xdfc5cc83b482d7) (w 0xdfe29788ee83ab 0x1eba377c6d10481 0x14bc42246f38a5e 0x15a44a388f48f3f)))) (q (q (q (w 0x2e43cf48458ace 0x29c44928ab08f3f 0x13344ab49258782 0x157c51644cd8956) (w 0xa4423c49c5870a 0x296c32a837e93ab 0x296e328837e949f 0x39e4bb810101cd)) (q (w 0x136252ec4090e9d 0x28fa5ccc3eb07c2 0xc45ec40e781ce 0x161a5eac4db09ae) (w 0x28ca5ecc02f0062 0x2f344e04bdf83fa 0x39c51f80a3013a 0x117448a49c192ee))) (q (q (w 0x1ee4554854d179b 0x26942bc85891202 0x291436586cf0eb2 0x28fc04b806d03fa) (w 0x6f428a897701ce 0x196c44186531222 0x194c05c88510ca6 0x5b421f86531216)) (q (w 0x28fc26d843d0752 0x270424684d709ba 0x2ebc4bb80e702de 0x153408e82fa8a9b) (w 0x39c0b7848d09ae 0x135a08ec9c112ee 0x1a5a259c4850966 0x26022a6c39d1322))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c03681fd1466 0x39c51f80970de6 0x293c08e8a5f12ee 0x99c5c1411d823a) (w 0x47432b8a5a8d2f 0x664246837e823b 0xf0455885870c26 0x28c04e816f023a)) (q (w 0x4764bb80e7147e 0x64c558848f06fd 0x278c51f80a3013a 0x39c08e897702de) (w 0x2a4c159837e8d97 0x64c05c86cb03b6 0x278c051809d023a 0x39c51f897702de))) (q (q (w 0x213c5ef890e86ff 0x28ba365c8810f6e 0x1bdc1b8834d160a 0x57c367893b134a) (w 0x135c26e85150856 0xdec53986cb141e 0x6941dc852b06ce 0x7a40ed8a930556)) (q (w 0x79c21f84b31412 0x75c0d481ed09b6 0x196c32b848d1562 0x27408e819306fe) (w 0x5bc0b689e30146 0x1b44bb8a3f012e 0x2562379c0b901ce 0x1bcc12287a108ba)))) (q (q (q (w 0xdec5398a0f0d96 0x155c295864906ce 0x7a40f681e71412 0x2a4c15581a50352) (w 0x75c25983a90772 0x2ac421f84db03b6 0x123432d86570ca6 0x4740d9819306fe)) (q (w 0x28fc04e80970146 0x1b40b6816f13c6 0x2e605c897701ce 0x39e08681071345) (w 0x2e605c8be112e5 0x20f208ec4491741 0x1a2412083350366 0x4345e5416d8da2))) (q (q (w 0x29620edc2fb05ea 0xf8422242ab877a 0x160a1bfc465106e 0xd3c19a443f8b3a) (w 0x285c2ee44658542 0x14ae1f089ee8967 0x27ba2eec5d10ccd 0xd0412b43df87be)) (q (w 0x1dc042879c8683 0x1fac03987aa8d97 0xebc21b46cb8d96 0x1e7e22985f48de7) (w 0x1c623d0c44f0869 0x1bb435d46838d06 0x1b1a41ec34d0e33 0x226a100c2010cf6))))) (q (q (q (q (w 0x1d3a4acc7b90512 0x25ce480800f0012 0x25de141827d0011 0x2606141827d0f91) (w 0x9424e0c2290425 0x6c40078009032a 0x285e00780090326 0x21ec00780091011)) (q (w 0x285e0d88a16945f 0x94c12880571631 0x28be0098a2e9467 0x1cfa50bc013142d) (w 0x4c3f98009001e 0x4c40647f38fe6 0x28fe4498009001e 0x2892522c0a11019))) (q (q (w 0x17fc3028a4f884a 0x291604d8a4494b3 0x95410480a10329 0x18f252dc28104a2) (w 0xf1401c463d8efa 0xf165a783c88073 0x225a1e4c5550b0d 0x7a4128477d93fe)) (q (w 0x12b424849ff83de 0x297e26c8490895b 0x233a539c0a102e1 0x95a554c45108ba) (w 0x2e642d64b05839a 0x2ebe21e84da9633 0x15425efc51d0f89 0x10ca5f0c67f0eaa)))) (q (q (q (w 0x123c5ed443387ea 0x25404d801697d7 0x4444ee4bed8142 0x2fc60e682fc97df) (w 0x2fce087803102e1 0x2fd628d85270f9d 0x1fda5fbc2830361 0x74412a4bf98ba2)) (q (w 0xcc12a4bfb97b2 0xa043f94bfd805a 0xfac5784bff850e 0x193a600c6490c96) (w 0x155c25a839f15e2 0x6c01d4c039802 0x1a340ce401b87b6 0x2c4059821d0036))) (q (q (w 0x11c41ce84728037 0x2c61d1846e8077 0x1cfa059c24905e9 0x152210ec08d0126) (w 0x16410943db889e 0x7a40d289ff04aa 0x162c2f841e983de 0x4d62d4813488e3)) (q (w 0xe9a239c3f50a11 0x2945e5468d88da 0x95417a82fb013e 0x2c7e2e88b1e93ff) (w 0x16ea521c0b91485 0x146c3f74c0583fa 0x30262d28582980f 0x1fda605c4070885)))))) (q (q (q (q (q (w 0xc6c23c4c0d8cae 0x304618d82f4981f 0x2832609c0371715 0x305e0d68c158466) (w 0xada60cc31b0c9d 0x1846167861101b6 0x94a60dc2f304ad 0x30761f385ab0bf6)) (q (w 0xbda60fc2cf05e9 0x27744d14c218c22 0x16602c82509847 0xbec17a80d3056d) (w 0x309e32887fa984b 0x1e743de845d16c9 0x143a5b2c1850302 0x16412a450f813e))) (q (q (w 0x192425a84b280b3 0xbd2259c64f14b2 0x952614cc25067a 0x1112615c1f103da) (w 0xdfa616c52b183a 0x1034493437f873a 0x16a452c4c2f873a 0x30ce04d8a049863)) (q (w 0x30d649f868b0ef5 0x30de433844f10b9 0xb6a035c05500d5 0x19a406f829f0c3a) (w 0x26e44e88159066e 0x156a06fc3530d4a 0xe2c4c5455b871a 0x24c626789309317)))) (q (q (q (w 0x109a5c4c4b71711 0x15a457844278ad6 0x39e08880e695e3 0x2bca10ec0970439) (w 0x4c3e44af38a76 0x2fc60898bf08f93 0x2bfa593c53b164d 0xe845be45418a82)) (q (w 0x2bfe05c80648743 0x25aa29fc53f1739 0x6444e24b7d8a6a 0x29861c18a60938b) (w 0x1c425cec5651745 0x1428747118702 0x8060c682008a1f 0x3002266c38b0999))) (q (q (w 0x6946184ba3942a 0x20be1ce882e9803 0xb0a58ec5631639 0x14dc39542c38a5e) (w 0x16562b085948e57 0x6da54cc00b1531 0x15842c841b78316 0x1f260d887c88b23)) (q (w 0x1e82279c4f31679 0x14cc1ed47a18a66 0x2cf60d68bc887b7 0x2f42551c5391545) (w 0x5ec5b24bc9814e 0x2f463b78c2c96cb 0x21a616c34b13ed 0x28ba618c6750d26))))) (q (q (q (q (w 0x7345b54a2f90f6 0x27064e0824e9873 0x2f0a0abc00502ad 0x30f601b8c3b8afe) (w 0x30fe3cd84510f95 0x184620c22d0425 0x29e412985c58b8a 0x1646204c43814e)) (q (w 0x194c3f74c4184a2 0x311e188837a988b 0x2032624c39d1449 0x952625c011002a) (w 0x75a626c06d0366 0x30a4627c2b7000e 0x15ac2ff4c518596 0xf2c26c4c538ad2))) (q (q (w 0x315e30a8bd898ab 0x16b262cc02d05f5 0x27445334c499892 0x194c4474c5b8e86) (w 0x317e0e78ba298bb 0x318608382b305f9 0x8240d04c63948a 0x312c15682b3147e)) (q (w 0x30be61789ee9897 0x1843384bc99792 0x319e62f82fa98cb 0x1caa634c5cb0819) (w 0x1cae22183a907de 0x16ba635c5c90ab5 0x23c22d7c583169e 0x31143fd4b4f8ca6)))) (q (q (q (w 0x31b604c8444988b 0xaaa2ccc75f0b31 0x75c17d475f8146 0x7340c94a7f94fe) (w 0x4345f14c6f83b6 0x27c39f4c71820e 0x29451a4c73814a 0x192416782f698eb)) (q (w 0x189c62f82f498ef 0x162c48c4c79855a 0x4c5f14c7b9216 0xa0c0d88977001e) (w 0x4c3a54c7d84fa 0xa0c13e8977001e 0x3c009877898ff 0x161a640c9050012))) (q (q (w 0x1da453743c5878a 0x2d5e0838b569907 0x3216002840b0ce1 0x31bc6388b5713c9) (w 0x278a638cbe5014e 0x321e00589a301ce 0x2ea314c6290c35 0x18b42224c898132)) (q (w 0xd7450b4c8b84aa 0xa446074c8d86be 0x324632c855a991f 0x25ca649c10505ed) (w 0x6624b9c9010026 0x159c004800f0026 0x325e0e785ae992b 0x64a64cc2a90f91))))))) (q (q (q (q (q (q (w 0x6c40078c9b8026 0x11e613e8478993b 0x23c264fc4af0aad 0x23ba650c7db0a42) (w 0x2cea651c7d90a42 0x1a3a59dc5ab07ce 0x316c1ed468f814a 0x329615887fa98b7)) (q (w 0x1dae533876b14dd 0xd861b082a90685 0xbda653c4dd1831 0x32a601981c91932) (w 0x3162655cb9b0e15 0xf943274c59805e 0xaa42ab43e587ce 0x50c1b04cad8562))) (q (q (w 0x32be135879c86c3 0xbda624cc4914b1 0x73c17a4cb18216 0xbec0e58c989967) (w 0x212460c4cb585ee 0x2c4265bc5a91093 0x19443fb4b118d16 0x211c3274cb98ff6)) (q (w 0xca43244cbb8c92 0x32fe0888bdc997b 0x192465e83251929 0xc5418f8c94997b) (w 0x2cd42578ad49983 0x2cd60538c8a95ab 0x4c00780090f01 0x240ca4c8b91f2)))) (q (q (q (w 0x2440b4cc38026 0x23264648013001e 0x1f3a662c10305f5 0x5945818cc78246) (w 0x2da62ce8b689993 0xcdc0fe81230fa9 0x332435589b9066a 0x166e3ae859a9997)) (q (w 0x1e523aec131198d 0x7f44324cc787ea 0x2c6094ccd90aa 0x84c1294c13800a) (w 0x1ef2667c005005e 0x1f12668c1270262 0x25b45814cd3824a 0x26ac21a496d8486))) (q (q (w 0x1cc4b649ab8486 0x1bbe37786ba92db 0x251266ac4690c09 0xba24a2c3db010a) (w 0x12d44c34cd781e6 0x33661348370930f 0x1dda2d2c5a51081 0xafc15286230dbe)) (q (w 0x210630e8b6c8dbf 0x2d61f480b5007d 0x15b62b685690c8d 0x10d41d783f5120d) (w 0x246c44c4647886e 0x6f4483491b94ca 0x2db6122897910ca 0x301266dc989112d))))) (q (q (q (q (w 0xc144fa4cdd8ba2 0x76e02c81da93eb 0x59241cc8390a11 0x33860988cdf80e6) (w 0x249a4b6c1fd12d9 0x1abc4618b0300da 0x20e437883ef07ea 0x148c38449278672)) (q (w 0x22ae1aa88aa99c7 0x1dda2ebc4550bad 0x11c1024ce59736 0x1494291870a840b) (w 0xb14672862299cf 0x904102824499cb 0x2af62758abc840b 0x1542671c52519c5))) (q (q (w 0x7c0e14ce98ea6 0x19dc35f82410486 0x1afe0748162803f 0x2e82675c06d0889) (w 0x194c46a4ba180da 0x28160458a0499db 0x1522677c7630b75 0x27c1294cf18a36)) (q (w 0x33d65ec83c499e7 0x95267bc0a5146d 0x252a67cc0a5039a 0x33ee345878516b6) (w 0xdbc55e867f19ce 0x33f6345874115ba 0x289e3458cfb144d 0x33ee34586f719f9)))) (q (q (q (w 0x110a203c40715b1 0x33fe0468cfd8812 0x19ba680c49908f9 0x16743244d03825a) (w 0x71e0e38c089a0b 0x2962604c1230f99 0x19b2683c999045a 0x1aea677c5d119de)) (q (w 0x14d4589483f907e 0x342e22887ac9a13 0x19a2686c0b90d15 0x146c56288419082) (w 0x22341b782ff1396 0xd3468686f70f0a 0x272e32988d5111a 0xdbc687cd0d0ded))) (q (q (w 0x1422689c34d1a23 0x21d268ac66b0b6e 0x26a24e5c8e11396 0x26a60b2833900da) (w 0x1daa68bc06d04a9 0xa2446f87ad08ba 0x26a23b5c2590516 0x1aec4d4c9610d12)) (q (w 0x2374098851b0ed6 0x3466328865311aa 0x34641a981810f99 0x272c43a86531362) (w 0x23724d8c8e10fda 0x14843b54d198ca2 0x194c32888d511ba 0x21d40c087cd06a6)))))) (q (q (q (q (q (w 0xc94325476b9396 0x11746784d1b8c4e 0x1174293868699e3 0x1dac4704d1d8172) (w 0x230c62186028ed7 0x3474224845111be 0x1eb43e685270d0e 0x272c0be81770172)) (q (w 0x19ba3b5c76b1362 0x299c68c49b181de 0x741ea87029887 0x106c02184a9017e) (w 0x58c2a385490cd2 0x1e140ad815902ca 0x1bac35386af134a 0x48c29383370de2))) (q (q (w 0x2d4a021c53506a6 0x2fe29a81310a36 0x279a0adc13119d9 0x181220dc2cb0592) (w 0x2f0a1f4c3ed07d2 0x147449444a9805e 0x2b3656686029a3f 0x3422690c51d0d0d)) (q (w 0x34961a68d2385fe 0x349e30e84dd15d1 0xdba694c26916b1 0x15446024d2b8dfe) (w 0x56c19c4d2d8baa 0x1eb20adc8dd03fa 0x91c697c0730306 0x180a46dc8db037a)))) (q (q (q (w 0x237c2e78663015e 0x1d542a88cdd180a 0x91c12c81b50cfe 0x1b4440c88d712f2) (w 0x7f42328ac10ec2 0x34bc1a886bb0d12 0xd4c3e688db0ade 0x194446e81fd02b6)) (q (w 0x272c3b5884310be 0x2e435d86890da2 0x58417540af90ea 0x2bc470415b848e) (w 0x4a468140af8fda 0x6d442fc6770ed7 0x11940ad83510376 0x1b8c3688ad3066a))) (q (q (w 0x26c20adc6bb0d12 0x154c2bb48db81d6 0x340e27585449363 0x2be4e5817b015d) (w 0x1c624e5c51b0cd1 0x1d54696471983fa 0x34be12c82449a5b 0x34c603f80790cf5)) (q (w 0x289a699c0b90d75 0xd3405c88d50a36 0x2384471865310ea 0x274468a8338944f) (w 0x1bdc37c86eb1366 0x15244938aec9a6b 0x1e2c0e78d1515e6 0x26a44ff873d0e9a))))) (q (q (q (q (w 0xdbc5c182ff04b2 0x235428d81311a6a 0x228c328865311ba 0x2bc43a834d0172) (w 0x146c69a8d18924f 0xfd457949ff8262 0x26a446e873d15db 0x96443a81310ca2)) (q (w 0x2e428d89ff1706 0x249c4618875069a 0x1cd4276492799da 0x249c3f646b98d72) (w 0x1e144d98af28e6b 0x173c1e6866b07de 0x11a466a86030b4e 0x2e0c34b82590f5a))) (q (q (w 0x228c28d89ff0d8a 0x21d4676834d0172 0x1cd442187ed144e 0xdc44ff8cec924f) (w 0x2e449388df04d2 0x210c3f68875069a 0x33436f49278e6a 0xcdc2838669093a)) (q (w 0x1aac4dc89e913a2 0x26a628d81311606 0x180c30285e116ed 0x1a36235868c93ff) (w 0x26a46764b7793fe 0x210c49388c3010a 0x2e416e87ed0e6a 0x289c3188875069a)))) (q (q (q (w 0x173c5664735815e 0x289c19080ae924f 0x1b6c26e8a849353 0x96414082871486) (w 0x186a566c0af10ea 0x189c59682f31262 0x94c10486db0d7a 0x26c56681db1802)) (q (w 0x1e244d48b0718de 0x146c36288a30ca2 0x2bc39a865311aa 0x1af643a8a270172) (w 0xafc2ed81fd0669 0x10642518b9d0336 0x1bac4e8866b0cd2 0x290c37b86f907aa))) (q (q (w 0x146c1a683710586 0x2694493866a8337 0x176e37c86fd13a2 0x16a436d82ad15bd) (w 0x249e30186050bbe 0x27443348b251341 0x15241d38743092e 0x11ae224846b08da)) (q (w 0x7f43c5829f0dd9 0x16a446e866b15be 0x180c30289270b9e 0x176c1b7846b05fe) (w 0x99c130825b0f5a 0x1af4421819b04b2 0x194c46a851b0d8a 0x206446c88d71142)))))))) (q (q (q (q (q (q (q (w 0x21d41a680b91146 0x179c0578a270c62 0xcd40648b9e88d7 0x2744621446d8672) (w 0x82436d45db8df2 0x31bc5f681c504a6 0x9d463c8b0703b6 0xdbc5c182ff04b2)) (q (w 0x21d41a688a30bb6 0x235428d846b11be 0x2bc51387350ca6 0x76c694884283b7) (w 0x11ac46f80b910ea 0x1645fe8bca83b7 0x11ae0e78bdd05ea 0x176e5d182cf1805))) (q (q (w 0x76e44681db11c1 0x268a35ec0591771 0x6cc17c46ed81f2 0x1d0e236836e8e6b) (w 0x210e2c5895b0be9 0xc842d184fb0c9d 0xb2c16882f489f7 0x23660428b029147)) (q (w 0x2d1a493c07312f1 0x71461249a19a62 0x26a65d085bc9347 0x223a259c4b30bfd) (w 0x20ac1534a27958a 0x292e1338a4a959b 0x1524272845111a5 0x1a8409c4b2d8a8e)))) (q (q (q (w 0x95403241398cea 0x96403681b3047a 0x63c0648acc8d43 0x2e861388372959b) (w 0x27c3b74bb98606 0x14e029815c8edf 0x267613380731339 0x2cb42a384e50f75)) (q (w 0x1f6c61f83f2965b 0xfa1f9cb2d0a4e 0x113c3db43ed87da 0x1a1a554caa90f56) (w 0x12dc6564b2d88ba 0x310e03a86b0896f 0x2c4263cc4511189 0xa5c3024b118a36))) (q (q (w 0x59a676c4690b52 0x71412a4d19810a 0x9a44fb4d35850a 0x6c40078cc29a6f) (w 0x1cec26085069987 0x271e0de89c69a73 0x252c4b58d39161d 0x34ee22a87029a73)) (q (w 0x99c3dd83050f45 0xbd269ec37106de 0x1dc3d34d3f8326 0x208c1ed4d419116) (w 0x146c3d74823889e 0x35161ad87d69a87 0x351e3eb812511d9 0x22aa544ca8905f5))))) (q (q (q (q (w 0x4c469c4d498616 0x35360988b0e9a97 0x1ac435d80e91511 0x231409387ca9513) (w 0x35460e58c249a9f 0x2c0a6a9c3d11689 0x2d6441f86af0476 0x8ee098834d12d6)) (q (w 0x35562b285610c71 0xdcc0d982ff05f5 0xc145894d57848a 0x193a589c7fd0fc6) (w 0x3cc4304d598b3a 0xe1c2c04d5b91aa 0x4ac69d4d5d871a 0x137c2718d390d0e))) (q (q (w 0x27a420885089a77 0x357e28c8ac10d0e 0x23bc3ec81251a71 0x24c0e980389ac3) (w 0x2b7a01cc03d0206 0x22ac673403d9932 0x359629387d89ac7 0x30926b3c13110a9)) (q (w 0x65c69f4d6983da 0x23c428d8d4a9a7f 0x28f651e89129ad7 0x324a34dc69b01e9) (w 0x1b926b6c313055a 0xf5c5ce4d6f8576 0x35ce13489f49ae3 0x1f526baccad0c95)))) (q (q (q (w 0x1cfa6bbc7cb07ea 0x11346814d7981f2 0xc9c313864a9a07 0xc14272863e9af7) (w 0x23342e888ce9afb 0x217418288d29aff 0x138c226894c9b03 0x2400987509b07)) (q (w 0x22944de4d85801e 0x26f26c3c8e5103a 0x362641688fb116e 0x362e2ff823314b1) (w 0x252a6c6c51b11d5 0x189c3244d3b9a76 0x21b40fe8ae09b1f 0x2b12570c29f0562))) (q (q (w 0x7f45774d9189ca 0x364e11985fe95df 0xfe609783f90a15 0x5926cac2271985) (w 0x33843d54d978246 0x2146644d998fd6 0x366e43b88c50fde 0x367644281fd1225)) (q (w 0x367e28e89ad1789 0x2872657ccaf0ff1 0x22143ed87fd0246 0x366e5e28d9a9b43) (w 0x368e44081fd121d 0x33e08280cf1925 0x36960d381ab0535 0x1f3446185271289)))))) (q (q (q (q (q (w 0x1fb4074810511be 0x366c3e24945820a 0x302443a4d9b9992 0x369e3c28a669813) (w 0x36a66a58cd31a71 0x2f7c28e8ce10f35 0x36ae4b58da90d5e 0x19a4060849f0dbd)) (q (w 0x27440ac87a9164e 0x1aac35289b913d2 0x3061a98073178a 0x4c0078009103d) (w 0x127e47e8d8482b3 0x1e920acc8e702b1 0x149c3ed46a580e6 0x1ea629387ca8dbf))) (q (q (w 0x1fb2593c5270fad 0x212266fc7ad19be 0x69c0f381f116c2 0x176c17d4b61862e) (w 0x36b64518c249b0b 0x37c17b86ab0d7d 0x194c46846bf8246 0x36c60a387c89b5f)) (q (w 0x36ce4768d4b1101 0x1f326dac6591221 0xa44021837b06ca 0x206445088d710ea) (w 0x12d426b48198db6 0x136c01b8bda896b 0x113c4a648a185f6 0x1174135896491af)))) (q (q (q (w 0x209c580496580e6 0x186a305c60b0c2e 0x1602413c6490afa 0x3062320c4d50c82) (w 0x182432084d10afe 0x182c17b8c11104e 0xbcc26885868c83 0xbec2bf84da904f)) (q (w 0x18345808649104e 0x182e30586410c2a 0x19061488d9306f5 0x252a413c7c109b1) (w 0x4c43d24d9397ea 0x59c0b180730f5e 0x42c08981989b6f 0x36ee1b18c469b73))) (q (q (w 0x244a6dec0730d61 0x16744244da19b42 0x314618d82cb18a2 0x36fe18d8c771091) (w 0x370646884510f71 0x91436789a50a96 0x17ec26e8ab50d96 0x2d9c58082590532)) (q (w 0xdc15b82cb059e 0x6cc11b8b2b000e 0x21cc6cc88c48d9f 0x136425589389657) (w 0x2ac41e08845156a 0x1f6a6ccc9e30ade 0x22fc41a89030086 0x21144134dc3910a))))) (q (q (q (q (w 0x259448b48278782 0x371644287bb1226 0x25346e3c45d0f71 0x209e2b788269b93) (w 0x25ca6a8c1a71aa1 0x323c01e4dcb86ba 0x160201ec31b142a 0x361456f4dcd8ad2)) (q (w 0x2dfa6c2c31b142a 0x21242d5839f07d6 0x212618d8adf0552 0x2dfe18b81a7196d) (w 0x2d846018c2916cd 0xcf41bd4b61834e 0x373e1e084d8996f 0x3c0d880091935))) (q (q (w 0x6c63458a208013 0xe244ab4a218b16 0x29c61e08a711937 0xf25efcbdf10ed) (w 0x13445314dd196fe 0x194c6c94a63806a 0x10c3eb4dd38302 0x220445b882d11f6)) (q (w 0x337e6048cde916f 0x111a6eac0430f35 0x375e0368c9b9936 0x36fa6cdc6cb1b35) (w 0x36fe2ce8c190232 0x1e6c3ea89270f89 0x1aec4a586d10a4e 0x35944a5492784b2)))) (q (q (q (w 0x2a726b2cdd30302 0x167460c4a9d81f2 0x1aac340837a9ba7 0x7f44b68ce104b2) (w 0x185c26b46818262 0x23c24b6c1051926 0x21d2670c4e51b56 0x23743d688d50d02)) (q (w 0x6140c0896d19c2 0x13746e986510ca6 0x366417d46819aca 0x238435781051b36) (w 0x60411b8ce112d6 0x33860c284dd1ba6 0x1f6c47881230181 0x3382060c8850f76))) (q (q (w 0x33863408d650cae 0x135c01f8481019d 0x36660828b51166e 0x2872568cad11b41) (w 0x302443a86ab1372 0x139466f88dd0f9a 0x6140c08d9915a2 0x3544670855b0cba)) (q (w 0x359426e8dd30d02 0x369416b8b668d03 0x47c6b08944943b 0x12e423a803f156a) (w 0x30942ab81d30afe 0x19446a88237143a 0x13ec26e864b1832 0x1a040c0865717ea))))))) (q (q (q (q (q (q (w 0xada27dc1851aca 0x36c54b803f01ca 0x324c5a884d716ba 0x30427288e1020a) (w 0x137416e865717ea 0x1eea072cd510302 0x251648b86df165a 0x2a5e15b803f179d)) (q (w 0x13ec32880e51ac9 0x259443b40e5830a 0x36a46d988eb0f5e 0x60427dc65317ea) (w 0x21d2568c0e50d02 0x23743d68b2d92ca 0x30642b78ad113d6 0x359426e80e50c16))) (q (q (w 0x3a4358460b830a 0xfc55a811f0d96 0x74c2bf84b908ea 0x8dc50e8c250aae) (w 0x169460c85a30c96 0x182c3408d6509ba 0x2cb446f4475830a 0x33a2d1c8dd0f5a)) (q (w 0x72c1df8181007e 0x135c17d84d90906 0x13942d1810516a2 0x35940c284dd1b8a) (w 0x182e23a80e50d02 0x135c1df80db152d 0x4146498b5109b2 0x13746e284e50b46)))) (q (q (q (w 0x11d430581851aa2 0x3966b2868101ca 0x36c4167847b1601 0x2fd46288b670522) (w 0x195c5bf818115be 0x30921dfc6310ca2 0x2c0223aca151806 0x28746c2847b8232)) (q (w 0xefc3288475034e 0xefe0c280e5046e 0x2f9a305c58b1499 0x135c17d803701b6) (w 0x1a060828c9309b2 0x252c26e84e511c2 0x195c0c08bf50182 0xefc11b82dd0ca2))) (q (q (w 0x29fc45040c181ca 0xdc0eb43bf820a 0x1f6c0398d969143 0x337c27288850f76) (w 0xe542ec8ab893d7 0x188418686e70d6e 0x1dec49f81b10c3e 0x1a2c3b4858b0bae)) (q (w 0x2b7c6278c24861b 0x3060c280c0872b 0x21f448389650f65 0x174423845d99212) (w 0x24fe3da87b70dcf 0x25963d287190f69 0x22bc47980430fa5 0x192a50ec87d104a))))) (q (q (q (q (w 0x2b7c27b83bf0c22 0x168e40c85a2877f 0x1cc3298ccb10ed 0xa445b3834512ca) (w 0xefc2d184fb1b56 0xab406086311b62 0x60411b8adf053e 0x10c3e843bf81ca)) (q (w 0x28bc2ae88211152 0xdea27dc29f0f92 0x13ec0d68291182a 0x8dc56f83bf055a) (w 0x1e92148c0e50302 0x248c49087b11baa 0xa4445b858b0c16 0x1a2c3c987690eb2))) (q (q (w 0xa7c50e83bf1b86 0x3940c0823715be 0x1da4039893e8523 0x30646e1868b0d62) (w 0xbd40748119053e 0x7c40f385d905f6 0xd9c1bd8259052a 0xa4414ac1a7034a)) (q (w 0x6140c080e50182 0xefe2e889108523 0x46414d86cf05f5 0xb2c5808649188e) (w 0x2b7c1ca82cf0356 0x3040728237052a 0x27aa14dc1810522 0x311c49384dd0d02)))) (q (q (q (w 0xa5456f83950596 0x8dc14d896b0d5e 0x60414880e50182 0x117453740c1830a) (w 0x1fbc668883e81cb 0x6043de83530ca6 0x1f9432887f703fa 0x30606087fb0182)) (q (w 0xa461a981fd107d 0x1f3a060c3190181 0x36f214acaaf1266 0x61465a87bb01d2) (w 0x19540a389d51b7e 0x1744563429b8632 0x192c30e891509f7 0x2fd4488894b09ba))) (q (q (w 0x196418c81810cb6 0x6144a2455d8182 0x195414d855d0302 0x1954060429b8182) (w 0x37445b088488abb 0x30418c8237142a 0xa6e14d855d1232 0x6cc1bd86cb1a5d)) (q (w 0xbec19e81850782 0x23840828c9309b2 0x252c36884dd09ca 0x2fd414d86550d76) (w 0x30418c81810cb6 0x72c0f885828b47 0xdc55f837a8397 0x324c26c82fb067a)))))) (q (q (q (q (q (w 0x137427288e1020a 0x8dc32d8bf51296 0x157406083190302 0x2c9a14dc29b0b46) (w 0x252c4a687b908ba 0x237c68e87cc867b 0xcf619e84e50f5a 0x306060829b13f1)) (q (w 0x34fa14dc1a51471 0x30fa204c3890812 0x15764a5894d0a4e 0x1f5a2d1c6150395) (w 0x23b22ecc79b08ba 0x2b0c2ec468194ce 0x5ec06045d9929a 0x1b3e04e89248183))) (q (q (w 0x1ec63dd807711a5 0x2d240cc09d02e1 0x29c6394027804e 0x208611b891a816b) (w 0x31fa424c011190d 0x14f437948a991ea 0x10ce29c84328a7b 0xfe2379c52f1a3d)) (q (w 0xe6441743f98a76 0x20be18a8c768733 0x33c245bc5331579 0x314c50648f58a5e) (w 0x16662b085989237 0x2d4a493cc531411 0x14dc32345358a6a 0x191e0c78a2a8a6f)))) (q (q (q (w 0x2dda4a2c1ad13fd 0x14bc6cf4965835a 0x27ae50a8c0293ab 0xfca2edca150bb5) (w 0x314c25943f38a62 0x6e0c6801a8967 0x340a298c0151091 0x14e423945338a66)) (q (w 0x14e6149896488e7 0x2b82297c52f1621 0x114421a453b8a76 0x2c61cf80b09093) (w 0x25962f885d10f69 0x35a24fcc22d1985 0x27fe58c81a7062e 0x6c2504c71b0a79))) (q (q (w 0x1a142384a0d98f6 0x1f640398bc4943b 0x28ae3fd87b911de 0x23a21afc35f1b95) (w 0x1abc6644a39875e 0x157c5f04a4d92d6 0x174466e898f131a 0x263e229853c931b)) (q (w 0x23ba53fc1c51851 0x13944704a97958a 0x2af62728874956b 0x24640c081850679) (w 0x73c4518c28867b 0x73c4fe846a957f 0xc644f3806495a3 0x3232570c0c1067a))))) (q (q (q (q (w 0x3044288c5314fe 0xd741bb8375067a 0x312448d4a7f95c2 0xfe1f4803e9623) (w 0x2c4432b8bf50f0d 0x28ec48d85cf0466 0x29fc0328abf0302 0x2b841a2837506ee)) (q (w 0x321219ec33d0182 0x283448a4375813e 0x19414485d887d3 0x9f414186db09ca) (w 0x1afc3fc478780ca 0x24fa506c8810fae 0x13ec4834a5194a2 0x1a2c3b48a0d14a2))) (q (q (w 0x194416d8bf50c3a 0xab417b81170ca6 0xa241bc82590f0e 0x30419e865500ca) (w 0x1afa08bc18102f6 0x1b7c3ed87fd055a 0x60408b88851902 0x9f4141837902f6)) (q (w 0x30419e865500ca 0x73c30a82f4822f 0xa0c08b8c9705b7 0x30419e806506f2) (w 0xc641bd411786ee 0x2b0c3e24117822e 0x2b1432988ec8d7f 0x1f3468e87ac8f0f)))) (q (q (q (w 0x6040c285d909ca 0x237c27285d8941b 0x17660c08185141a 0x245c48986df14cd) (w 0x60434587850bb2 0xcf43288117068a 0x27f418c846a822f 0x194c65045d9839e)) (q (w 0x305c58844a5894a 0x1b7e14589e71476 0x2c440f6c1ed0d79 0x315c17e4a0d94b2) (w 0x28ee0e7825517fa 0x279c36f83651419 0x194432a80650516 0x1941458ad094a3))) (q (q (w 0xcf408b831914a2 0x1cc54441178182 0x29fe0608850867b 0x2bd2544c1c512e5) (w 0x1b9c24f4abf870e 0xa0c12c88a91916 0xea458b449f84fa 0x324c1588a7e8dcf)) (q (w 0x2a22570c1170632 0xbec1548ae108f2 0xc6464982b1020a 0x256c24f4a89822e) (w 0x112467e8780893f 0x1e7c2fa85d11afe 0x15e24adc58b08e2 0x6cc17980db1652)))))))))) (q (q (q (q (q (w 0xb2e1658c25056e 0x322c55783650fa9 0x187c0ea4ae190fe 0x199c20b843107a2) (w 0x842e88a67163e 0x2abc1b187d48c3f 0x157c30f887f15c2 0x1fec2bb85790d62)) (q (w 0x3a408881b3038a 0x162c16582f705ea 0x1e1435d8961097a 0xd143c987590d16) (w 0x26f2165c90b122a 0x24622c6c58f0b1a 0x2a2453f837b0596 0x256c49f42cb822e))) (q (q (w 0x1a2c3b4890b122a 0xa2412c849f153a 0xbec32e824b039a 0x45c1658a7f020a) (w 0x6046e142cb9512 0xa7c0bd82cb0ffa 0xc6454481171926 0xd145fa8a668597)) (q (w 0x60c22e8d42893f 0x299c2c58b1f093e 0x9641bd8653068a 0x10a24fc5d108e2) (w 0x1d046498b65053e 0x1f52021c8f70d16 0x127c43f80430302 0x1e143ac89211246)))) (q (q (q (w 0x162c34587930ed2 0x10e1658a89022e 0x7f44c6835102d9 0x1946b688a882db) (w 0x5b6412825902da 0x299c329851b11d1 0x1e140b6837b068a 0x1aec34586850ec6)) (q (w 0x10c43e89070cda 0x10e1658a89022e 0x25b20b6c0c100c9 0x1f5c08b8ac309ba) (w 0xc6416580430302 0x127e25287da8087 0x60c3dd88f5169d 0x127c3458741122e))) (q (q (w 0x1744442868b0f0a 0xb2c02189171226 0x6146e340439512 0x10c32b8bf50a92) (w 0x194448a868b0e82 0x280448540438086 0x127e0d389a28597 0xd961b2827d06f5)) (q (w 0x23ba021c1810085 0x72c23544a58cb6 0x73c64b89fd062e 0x10c32c855b14fe) (w 0x22a618b8d508c3f 0x2f7407486b10ff5 0x9440368379197e 0x325c2ad85c913e6))))) (q (q (q (q (w 0x22a408b8a7f039e 0xcda30fc0430c3e 0x16ba454c3530246 0xbd423586150506) (w 0xbf22d7c1cf13fa 0x325c02c86151b72 0x73c2d7831706f2 0x10c08b861f02da)) (q (w 0xc5c141846a8087 0x2aa40988aac8b5f 0x23de26e8b228c3f 0x24fe357865b1455) (w 0xa6e0d383170535 0x1b6436080010385 0x3012000c18f0d66 0x774000855f0ac6))) (q (q (w 0xce4123821f057a 0x270c0fe897915de 0x1aac35689b90ec2 0x4943ec41c38262) (w 0x1b7a359c8ef0d5b 0xc4464943198632 0xc642ef8a170836 0xa2c14d891b18a6)) (q (w 0x10c08b816d1512 0x11bc2408bae8537 0x27fc3028991074e 0x310412982f113c6) (w 0x2cf41b2822d0bc2 0xa2c629865d141a 0xc6618b849e8623 0xc442ef8dbb142d)))) (q (q (w 0x246c629829b0306 0xa2c08b8a890632 0x186a14dc04302da 0x26441d38483096a) (w 0xbb44f18b190c0a 0x2cf42f08c4105e2 0x29443c48a0d062e 0x45c14d86510caa)) (w 0x5b41458c53046e 0x1178086 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252569993152190516990543462439),(1,14794586003383372562438),(4,1026919682631073959),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,370243832365260900545653935147338757709838),(15,411078048925814595148352666896638757109794),(19,114910240563337),(21,69521204585161304848138388),(28,1040445325658169479),(29,131955422773392),(30,616566985831122729758635704488),(31,8892123369431062618246),(33,1117024661936726110),(41,66497856824778177679360139),(44,96768768655499),(50,11677712430),(53,918845935957803149),(87,117660227911766),(88,117112015798416),(89,6789226075725338370219),(90,932341339932188702),(92,95),(95,409871550515503126),(96,106115153772591),(103,65289927314005958895829128),(111,1032498819066746058076244385818),(113,9003002018649834406045),(114,1657386792460353553),(115,824246153117778006),(139,1117019164378587230),(142,113808983597131),(154,1121528812326559913),(156,1825580289944514897476308764278790),(163,15369437304),(167,8523413684433464967302),(170,878304192523108507),(171,981886983818403975),(172,981883686357368922),(173,16617256657240110539194005292897812511),(181,1062978720112394410),(182,106115154427998),(196,80273610948643),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,2434166481233503471115705558368303),(206,14905419600110310195234),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(216,544992735825428536),(219,2089335797133173826439968242941962),(225,5821316506247402456388216608251918),(227,1121523315976298665),(229,1040455771018895529),(234,247614002861602096447494873094),(235,1035923583082487942),(236,1035927981128999046),(237,117660630597718),(244,1053944579802652841),(246,70730757467960454830981289),(256,163425616307353245215308726278),(257,2150183021712667094620374800023562),(258,747805852612901954708832616486),(264,1053944579064430763),(265,1053944578930204810),(266,1053944579064422538),(269,16616688737389691836617105506075492358),(270,932325396946477086),(272,25942769225122153660684405521167855167062856146970),(279,103915594293390),(285,3468397749161574129695),(328,3948026602577564246042),(330,86446239585475346231975958),(338,1378131176279400466),(339,1378133375302656018),(341,1085481323139809415),(346,837769598330101906),(347,1089973376486105234),(353,409871550918385712),(357,108207790115535428891754534),(365,8966158076143683952815),(390,164715443024510483849960891166770870943778),(396,8929093428670369226921),(398,12282306695),(405,136904768684225),(414,55617339633968676138639377),(416,842269348727054478),(431,1089977225380847784),(432,6899906541816393212043),(434,869295894897729693),(442,8671005660219421614219),(446,80273610948675),(447,1085496166949920910),(458,599232499111769452597506064552),(460,8486488679886492393677),(464,1121529364297220297),(472,202866204278864),(474,12027664488512367419398),(475,6937391252185562137352696987500616),(477,69823878752919380542677186),(479,133056611360877),(482,8523413693231168536710),(484,1094503917571063974),(485,1035941177416278150),(486,69521130771167260737863874),(493,193521630543951),(495,1035947225669755014),(498,136903225057464),(500,614091408353108351236677763128),(502,1049431081818857606),(504,2028466290842674116885172300431366),(505,12987624833859280044119),(507,127007620407462),(508,12765628834200420605963),(509,12175256455500821782538),(510,12175328513094859710474),(511,6775141880085588885621298107613254),(515,1058466322915647623),(516,66196326490279354777616518),(518,1053962173263995018),(525,1085473625216540847),(531,130307833176236),(537,12322906976431257542726),(543,1121528813870399654),(561,8412670175645416308881),(562,1414162722278776874),(565,8523269561548874842287),(566,6368924221690545855929420603539496),(568,13577348635934797389872),(569,12765628834750780792858),(570,616567288431679147526644490420),(572,869297544769167533),(573,1121530460587352215),(574,1522263958689046546),(575,1522266157712302098),(584,981902380739747986),(585,1089990970819895442),(586,1089990970954113170),(594,16241877082),(596,1049465169229701263),(598,995415378779332754),(601,75264524646595972656660652),(603,1103503417291497651),(605,423371354281492506),(607,614091105900292577526392905928),(614,8412692696942356586638),(624,122408203798455938494070850),(627,9187573052624927908041),(633,9187568539678377894089),(634,1026940026482163906),(637,522479686363365468),(647,7933036814229268979851),(661,1049465171377447046),(663,7785373756),(664,107214665932886),(665,1585333595462557769),(666,414375148263784470),(667,827014676888993628745944915982),(668,9187564032778806075537),(669,4929100957977402162727608291549215),(670,12322888959833724805134),(671,1288077325875011598),(672,1288072926217846801),(678,8634058129426230091926),(680,23757373539),(681,23757406307),(683,134706416484532),(684,16242229475),(685,16242262243),(686,927827294809735256),(694,16711983320),(706,1292566082363932698),(710,18777475348516194467834805788690710562),(712,2454431560583041301546289728946210),(713,69520060747405050101547142),(714,299615645683329272013247643682),(715,3984911086825136152624),(716,297137347494716228791800496162),(717,2434166482744992868098160277864488),(719,1085496168560591049),(721,8966158051954092548265),(722,1121523315305357481),(725,1080992019110232232),(726,1117020816129196200),(727,8523269566496677159081),(738,130305752514731),(747,202317723664461),(748,1040437629077029039),(749,75264561576132708304052391),(750,1711431637659377724),(753,131957302050988),(754,1121528813870252208),(759,1085496168627699915),(764,8892398111550401233038),(773,13577348635934461386769),(776,134704335896755),(783,594273483849764854530989875222),(785,1675405039931916340),(788,8966135550450710519986),(790,136355079839911),(791,136355885252788),(798,4464634535077707710520),(800,1085495066498629805),(803,2028404386284037923462673126735878),(822,3473502),(823,14351864145614343323654),(824,8486466158039661658246),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,247605539200151558541587791890),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,114856808282388700995469372),(833,1508763056686546982),(834,3481969),(835,6308986960),(836,3547451),(837,3383390),(838,8892357580805304238225),(839,1040445326933483655),(840,3186959),(842,3350799),(843,1441187618846269457),(844,3514641),(845,14462634693044599930886),(847,3186971),(848,51680335159311),(850,6862837345655286128655),(851,3514653),(852,3383583),(854,1089956877837787163),(855,3514655),(856,51679127060494),(857,1089990967060324379),(858,14647165183078376472610),(859,14794739135668052885538),(860,297135835857889432578000748610),(861,3539038),(862,8633913992795529773222),(863,837755298906832954),(865,3186987),(866,75264524642037391272976443),(868,2398346971951317467150),(869,927828394320977935),(870,2482270),(871,69823878766430176404488331),(872,3547439),(874,2271877479334687806636249575604240),(876,30225137972940911122120722),(877,963869287847886934),(880,3449143),(881,3547447),(882,74957828291419568188260392),(883,118761684787223),(884,3350841),(885,3383611),(886,7896030705301886910550),(887,423364756406353958),(889,1558295504352665629),(890,80273610948709),(895,3547457),(896,423369154989801494),(897,2028448957264014187361744988487686),(898,3187043),(899,3187015),(900,14942313105852063088706),(901,15052993570294320398402),(902,3285347),(904,262473514573395310948597170186),(905,3318091),(907,3383631),(908,3948026603128125538351),(909,3481935),(910,3514703),(913,3187027),(915,3318099),(917,4219253764885110406635521900691482),(918,3449175),(919,3514711),(922,828762948696719399),(923,2842945),(924,2842911),(925,3514715),(927,711649014735487006),(929,53175488755619836656185225464959549480),(931,106696891032379381192032336),(932,3023201),(933,1035908187906162790),(935,133050705985670),(936,1080944184179867760),(939,1067467474789310606),(940,3449191),(941,3481959),(942,981870484633411611),(943,1085481323139948679),(944,3416427),(945,3481963),(946,113812742193227),(947,702641815480746012),(949,117570471193471488694116358),(950,133606837706953),(951,932341341543014539),(952,9187564043225576104141),(956,1116972981198831736),(958,12885770304),(959,69519986937908557633470598),(960,1053922586415644778),(961,1288077325875011610),(963,133606769819736),(964,15705358563),(966,73148055835488931839885447),(967,28413151322184754028339217),(968,1040450275608486035),(969,3440734),(970,3394610777814538117142),(971,396364600662482975),(972,64685206127272410331078795),(975,13577312602188029493265),(976,1504264403250921486),(980,113260167405646),(984,9150512881256066572303),(991,36574286196933771651694657),(992,74962256293719262833090758),(996,1026919683100868776),(1007,1441187618846343197),(1008,100067437764751),(1017,810742502202261534),(1023,1067467474789310662),(1024,4464621024278556975160),(1026,819735405792378934),(1028,837749804301860922),(1030,864771402066083904),(1031,1035943925054292115),(1032,2629726),(1033,508965588073840688),(1035,927821796849270862),(1036,932332544376094859),(1037,14315123807345938333762),(1039,981864992377716826),(1040,1080969473349263407),(1041,508963938672173104),(1043,74962256293718162583183510),(1045,11326598117525976858630),(1047,1121523862846480534),(1049,8634058125577939419334),(1051,1085496168627699916),(1052,232760536037143348928926007322),(1054,423374103060561962),(1055,423371354281426970),(1056,14020646993487718981692),(1057,4464621029226762076208),(1058,125908511481958),(1059,134706416525492),(1060,12322848423038628798478),(1061,4169450601101067157521),(1062,8117553797862142460053),(1071,16616688732437931716369072554770653190),(1104,1035937327380496551),(1105,103916131229862),(1108,1414162721943052317),(1109,15089887047995372142626),(1110,9187573055923462799573),(1112,3724368744495445259213762556098501381221564482),(1115,193522167308361),(1124,927840490828922958),(1131,62128715923535),(1132,10551947481162623344671),(1133,117570471175457090184601610),(1146,193521630535697),(1147,118207567044691),(1165,9150670557827942449320),(1166,1504246261309063238),(1167,12322934004626561294410),(1168,196819561537603),(1169,196819561537571),(1170,8523422700980246069390),(1171,72846340956976084891861126),(1172,104575551798932480008347677),(1173,1630427866859126826),(1174,2629919),(1175,11437373169657520209951),(1176,119861331779735),(1177,1288079525166702614),(1178,86447346669393529881427990),(1179,3449209),(1180,8892357580805304344770),(1181,3383599),(1182,193519952723999),(1183,129666223220060656617259055),(1184,8486484160886587252763),(1185,2892063),(1186,75264524556531677361733805),(1187,1044962122311327951),(1188,6107562015),(1189,6308986968),(1190,6308954192),(1191,1080950781651853342),(1192,100615380738099),(1193,1657452763560935472),(1194,972895730972352647),(1195,68916778559838786648817806),(1196,1089968428347293712),(1198,133603012305043),(1199,68916594069877852527411339),(1200,3547423),(1201,11142297321521979711530),(1202,111229809129352855871160336),(1203,1441214007528063023),(1204,1080983767806247005),(1205,3506270),(1207,8855139778499468304443),(1208,101167351095319),(1209,133052987965608),(1210,14020647011086079066172),(1211,8412584591307564245127),(1212,11142315338119512449038),(1213,747772005199160331514836926478),(1214,111225640025567413313937456),(1215,124523824041331083014840368),(1216,564559297937638673671957897362),(1217,968374535870169230),(1218,11437526296992653131814),(1219,136355885293753),(1220,1441187618846343216),(1221,116009685147786),(1223,100949475365900790123339790),(1224,118211527385238),(1225,72846267160992591470190726),(1226,134702658117778),(1227,292766414593671194),(1228,1121528814205984944),(1229,136904768676024),(1230,28412155107915186093342737),(1231,486440442171711517),(1232,16616688747293212372292601788047179791),(1234,3514721),(1235,2892097),(1236,109415461452963107158966287),(1237,232756908816962640674497576974),(1238,157786227572816),(1239,3121473),(1240,13209463089325224550438),(1241,3383643),(1242,2892123),(1243,972895730904776839),(1244,3416379),(1245,2580767),(1247,1040449725382910154),(1248,579413066993516285054074077322),(1249,3481903),(1250,29922832695026112912244742),(1251,3800452647788931833870),(1252,792729753295634571),(1253,208914994651196),(1254,1040432131183337622),(1255,1117010367546597430),(1256,3416445),(1257,136905573982392),(1258,409871548636438542),(1259,932341891634380959),(1260,3468402265405987979312),(1261,986407080079573139),(1262,7932924192900087103622),(1263,1040445877024710791),(1264,788217356300238987),(1266,932341340804694166),(1267,1085473625686343855),(1268,3416411),(1269,75264561576132708304060583),(1270,62871780463815627174445190),(1271,1035945575462789254),(1272,1044962120432017583),(1273,1040432130981970062),(1274,544987236320862256),(1275,51681409073200),(1276,1067478468093370536),(1277,12886433856),(1278,15503745190),(1280,13208413754460270542886),(1281,968388282986668167),(1282,842269899086766219),(1283,932347939015483531),(1284,15680196381248863199246),(1285,14430150803),(1286,614091105900292554434501009580),(1287,1080959577744744497),(1288,869295345141883022),(1289,8486340030308973068315),(1290,16711983288),(1291,8412526042313250930856),(1292,8855414550312466382990),(1293,1040445877024571527),(1294,15680277460337686274096),(1295,1441187618644942865),(1296,4464621029226762141752),(1297,113812742193233),(1298,130307833036972),(1299,119859653050432),(1300,2398346977999235465242),(1302,2028404384168011861222355525255174),(1303,837768498281513018),(1304,11142315338119445266446),(1305,7158129430352400441490),(1306,936862532081139847),(1307,8633913992245169733770),(1308,8486484108109022879815),(1309,8966158051953891205255),(1310,9150639005139001606187),(1311,864790096045736000),(1312,986406526565638286),(1313,409875948964896816),(1314,7084337941660231131200),(1315,3121467),(1316,1040455773166624934),(1317,11806461178466844139537),(1318,8043483029360240484366),(1319,130307833077932),(1321,7084261359569871495198),(1322,1116999922856960055),(1323,13355929156954310008879),(1324,1085496168627437740),(1325,72844938756707060769087634),(1326,8929210533806894891142),(1327,65894427117316265315844242),(1328,30226318708694410943070226),(1329,119310837670039),(1330,1080943079768596527),(1331,1711429987989159996),(1332,14698414144),(1333,12885639232),(1334,932336942758183047),(1335,1657386792460615728),(1336,69823878775441777262977166),(1337,788217356300238983),(1338,114363102093451),(1339,864776894657568827),(1340,936862535503962271),(1341,1085485721589465289),(1342,74962293209726508034818248),(1344,932356186828955783),(1345,616567288431679170618536394952),(1346,1121529912375042229),(1347,136903694680169),(1349,1058442130840731787),(1350,1914089222441615402),(1351,69823804979453883109982342),(1352,12507189738243388162054),(1353,8486326530506415587462),(1354,1094477526070509718),(1355,16242131032),(1356,8412683685340961161351),(1357,1094495120471548054),(1358,101167352160403),(1359,2028466291749516060052333485178886),(1360,423388948615282714),(1361,481935743771099215),(1362,6107578442),(1363,175926222979101),(1364,131955220938833),(1365,1058442130840871051),(1366,396360749754302486),(1368,1040449725517127830),(1369,190221619118106),(1370,133055269249113),(1371,414381199403401242),(1372,1657386792527913033),(1373,1657386792527921231),(1374,963872582959571002),(1375,118211594444983),(1376,3407966),(1377,6308954141),(1378,745560),(1379,63778922938460),(1380,226507180834876),(1381,936862535503962251),(1382,19949416080169151672434694),(1383,15201049472919740858460),(1384,1040432681274704047),(1385,423370803921633306),(1386,74055635657431192826331271),(1387,1121530463204868279),(1388,114363102478471),(1389,123615100291544634567647238),(1390,175929981149237),(1391,8486331036855090659496),(1393,145657470096019569166547312004427082432546),(1394,114363102478351),(1395,70126220951341723301773506),(1396,1121530463808970968),(1397,936862535235461255),(1398,104576031414278396255363103),(1399,94904624852840169098043423),(1400,1080992019110232231),(1401,12765561280205473407007),(1402,118211594469559),(1403,7707612787641750145155759992275010),(1404,136905573966008),(1405,1040450275608510671),(1406,1121528814205984976),(1407,1425454),(1408,1121530462130938039),(1409,1288079525166702606),(1410,824254950485901447),(1411,1094475876803010707),(1412,828762948696940713),(1413,932356186828841099),(1414,1040449725516931207),(1415,51679127093270),(1416,74962293200719305290121384),(1417,74960116142570261642182686),(1418,69521130771167260804972683),(1420,9150634525731381903510),(1421,136128068501605072126751667825461470355462),(1422,279807395206457740615961870370),(1423,508965588745044048),(1424,1657386792460812367),(1426,1711543786435780661),(1427,131951865233501),(1429,5801308950768048777645504607141935),(1431,118761685827767),(1432,1121523865060548665),(1433,1711431637659377756),(1434,74961997935707891241967775),(1435,1085494518957662409),(1436,117269494144196338226946082),(1437,8855486620551492485288),(1438,9150670557827942441133),(1439,12322848430735546228806),(1440,122407096840658888262115334),(1441,67963555842068352477073370509482319890),(1442,846853144571350802404473471046),(1443,122105197422654854925770786),(1444,7708053498225039626522321135951882),(1445,209463274078296),(1446,3468402265405987979320),(1448,1040450275608289415),(1450,226503757856816),(1451,828762947421692051),(1452,51681409065008),(1453,14020070482157679116345),(1455,118761684885527),(1457,1094493471136735379),(1459,1121502422705299632),(1460,75264524642109965081100456),(1461,8929061901822569136274),(1462,747786514375139103323181146126),(1463,136905572950073),(1464,175934276116528),(1465,936862535503929483),(1466,136905574121529),(1468,9187505488733838868674),(1469,1121521666105114818),(1470,3506207),(1471,9187568552321285021865),(1472,175926223003704),(1473,175926223003696),(1474,842273746773524627),(1475,1612416766616059942),(1476,134706416558269),(1477,7969961822627082592394),(1478,12214681654),(1479,1085496168560664777),(1480,136905573990583),(1481,792729752825897095),(1482,8523364151436311453843),(1483,616566985978854322080776290498),(1484,128107534688406),(1485,123616834470152191827386402),(1486,36272091504896278249619508),(1487,30225248662412552634171410),(1488,1441187618644893713),(1489,9187577558973266985127),(1490,1094503366003351690),(1491,1085463728873414798),(1492,1058457524674879630),(1493,8892380097151891718286),(1494,1085463729074946190),(1496,12214550582),(1497,932356186829086859),(1498,981904030141407378),(1499,8486322025257252274310),(1500,1441187618577784849),(1501,1085463728604979342),(1502,1085496716772638891),(1503,936862535235526815),(1504,70730204160228680669446282),(1505,1049465169229701254),(1506,1288079523287638030),(1507,175934544551984),(1508,38884584370724171464149310769110007942),(1509,873796744135131270),(1510,133057013751825),(1512,576949579437753854169768378502),(1513,8633913992245169840270),(1514,8486470663288824971407),(1515,1711431637256339501),(1516,127008760782983),(1517,8486470663288824971398),(1518,1040432681274695830),(1519,981886983817895994),(1521,7158124910807975280774),(1522,113812541137055),(1523,599232499111764944048062873734),(1524,208914457518109),(1525,73450730012249808406995078),(1526,788217355763310608),(1527,7932924197847889428614),(1528,968374537145409671),(1529,968383331963191431),(1530,14631010397),(1531,7195099482442733838508),(1532,1053929181807484958),(1533,1040455770549117063),(1534,96768768532615),(1535,8892141388779454971934),(1536,1121528814071316649),(1538,13355929156955920621615),(1539,119857371389982),(1541,1058466322915647630),(1542,120407127310366),(1543,9187347846252058771629),(1544,1121502422369714342),(1545,118761685573767),(1548,1121523865061171383),(1549,6752314571529672384654),(1550,70428415436174596618125454),(1551,1103483076057931942),(1552,9039854957905986379926),(1553,6752183951195412414550),(1554,8929061902373466046630),(1555,15771877406),(1556,8929075413172348158118),(1557,128104850071694),(1558,423374103060545565),(1559,4746653365566915461945481910894726),(1560,1582191371073917348503010435743750),(1561,842269899086880907),(1562,4464634545523806421080),(1563,1080977172481056822),(1564,73146875099735434166681735),(1565,1049448126799470726),(1566,128106460790951),(1567,927827294809628700),(1568,8744810635517526139046),(1569,423381797762678801),(1570,10603937822),(1571,869298094457921712),(1573,4929100957977402469016370397888576),(1574,96768767614991),(1577,16175112368),(1578,69521204589668203077222534),(1580,101167351849095),(1581,508965587939614780),(1582,133603548414016),(1583,75264635363083714307678375),(1584,1094475325906346131),(1585,601696894284332867983982583872),(1586,69521130766643865874161798),(1587,75264635363083714307678358),(1588,981896882577301642),(1589,16242204843),(1590,936862535235526801),(1591,58639691477383589835980938),(1592,7637780809464249835658),(1594,936862533691826311),(1596,981897974504890385),(1597,1117025763930808425),(1598,8412584591307564245134),(1600,1116991675178483832),(1601,1855545176064917552),(1604,62871780364736984255660168),(1606,68915893012529460567990440),(1607,9187564022332975931565),(1608,16242204859),(1609,118209849516210),(1610,124806650757288),(1612,8412557571359201657000),(1613,8412692695292820635790),(1614,8412526040113757872262),(1615,134706416476340),(1617,133055537971293),(1618,842273747646005278),(1619,1121523863517585497),(1620,68915671629080378624761991),(1621,18777373889419200718953653516160606242),(1622,1103498469489172659),(1623,8855148803289835233310),(1624,968375087236792467),(1625,1040432681274720431),(1626,69823878640316744065187990),(1627,869297544769200304),(1628,10604068894),(1629,1121529363692978356),(1630,9187577554575019221164),(1632,1121521114201645228),(1633,1026919682631098536),(1634,101167352037511),(1635,32342160285471893740576790),(1638,8633913996085943459883),(1639,70729023428980979902242951),(1640,711654509138894875),(1641,6862891406993494630427),(1642,1085495067438088337),(1643,11437373169657520111647),(1644,1441214007528095791),(1645,96722699510146236577939504),(1646,13355951674954057474095),(1649,1824012830908153922),(1650,2434178864563237361124119297794082),(1651,1837523629790265410),(1652,27112816739),(1653,114363102445583),(1654,1121528812259319953),(1655,508965588342390826),(1657,932341891634380939),(1658,8523413693231168536719),(1659,70729798237268071574225031),(1660,932345739992227975),(1661,20106601909963823850564341812846460962),(1663,986402681496150155),(1664,1522265608090705938),(1666,1121530463808970936),(1667,75264524655624065786445995),(1668,35738154893343),(1669,963849490866511951),(1670,413),(1671,321),(1672,4362567736),(1673,4362559544),(1674,7708172336237054321208571025776666),(1675,96768768655375),(1676,10551960991960700018710),(1677,1121529912375124149),(1680,51683154067485),(1681,101709188136991),(1682,101709188128799),(1683,1121528813869506649),(1684,508958439301931055),(1685,238048629981240),(1686,123323789525342780716867629),(1688,122406174417886809864421391),(1689,432),(1690,824254950418817166),(1691,508958439301939247),(1692,3468402267056731578394),(1693,153824247104985808150614576926944166756358),(1694,96723215973965195295293487),(1695,7158165463545855164550),(1696,7600923328665922953231),(1697,119856431865872),(1698,1080949679992610877),(1699,8855419025868774957083),(1700,123617129618057371784257570),(1701,3468402267056731807775),(1702,423388396711567382),(1703,8043708243427744768027),(1705,6937420960328505773297446674899017),(1706,206716307021912),(1707,792372905794208187097280798734),(1708,1121528813870317752),(1709,8043744286519219970071),(1710,15571148995),(1711,51683154042906),(1713,247616118039010515035940519970),(1715,6863008500583537827867),(1717,74961444137006784366207007),(1718,133605092679861),(1719,74957828291419568121151528),(1720,297140974382909596262176669748),(1721,4464621024277013389359),(1722,75263602219316446341030067),(1723,8634004053787322966044),(1724,6752219982741210447902),(1725,136905506881717),(1726,13872496536164938293303),(1727,1080992567254687822),(1728,9150512902143969075257),(1729,51682885623881),(1731,539769061058762446553242501160),(1732,594245071879327059109264850984),(1733,1085496168627544240),(1734,128657491050589),(1735,1121529913448792245),(1736,8120918103),(1737,119857237180504),(1738,1026919682966642856),(1742,9150639005135377129515),(1745,8855491099955487432747),(1747,1855545176065015868),(1750,8929075414271926919334),(1751,14698528846),(1752,6789212565475876470904),(1754,16241877098),(1755,708167595791243879978815971350),(1760,133054732566609),(1764,1089950282244931672),(1766,127008962789574),(1767,1040450275608486038),(1769,9187564043225643098295),(1771,8412692695292820635663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45a14dc48f1729 0x10c0b6828b0bb2 0xe2405484468087 0x2a600583870022) (w 0x2b7a08bc97b0fed 0x1394640416d9612 0x139446f42ed8db6 0x2af44424311922e)) (q (w 0xf6c4da8472862f 0x1fba237c1270a3a 0x236224fccd10eba 0x32c225ac0850386) (w 0xe2c55f45d9855e 0x23d44a18b028bbf 0x1b060e280588bc3 0x276a36dc2b31961))) (q (q (w 0x1dfc54a46df8216 0x194c43b477f8562 0xabc0858a9291b3 0x25b60bf87d892b7) (w 0x23b24bdcdc91586 0x25ee4bd8ac50cb6 0x338c4558b4713ed 0x2c724c6c94b19ce)) (q (w 0x308a459c8291166 0x32ac23849a3820a 0x175c41888bb1216 0x13a42b28633077e) (w 0x17443df43bf89d6 0x2b741df8c7b1222 0x226c34587690dee 0x25ec48a80430cb2)))) (q (q (q (w 0x201c58e43bf8caa 0xc242f8834d10de 0x259c69b86370616 0x13a434587690dee) (w 0x27da238c26909d6 0x1c2c0ce8b9b0692 0x248c61a84a70e12 0x3554485858b1242)) (q (w 0xc2c184845508b2 0x25344a5877b0eb2 0x220c345879307d2 0xfa602183bf1136) (w 0x1efe28d8b4b1395 0x220a1f4c3e91229 0x25ee1b7886f869a 0x36c5b549b58c6a))) (q (q (w 0x1d6416549bd85fa 0x6cc26c83a90f26 0x41426e84d7137a 0xfa402184e503b6) (w 0x2872165c915077e 0x288433685d103c2 0x202c44a8897061a 0x2362186c8871122)) (q (w 0x194c6c343e9958a 0x1164139826f15ba 0x2d6437b85250a46 0x1a2c4a5894d158a) (w 0xb74328830d07d2 0x1e1c02183bf0596 0x4cc337430d8596 0x2804283881b037e))))) (q (q (q (q (w 0x1a143ad873b0bae 0x19b4020851b12d6 0x21b4406888f0b16 0x221c448880b112a) (w 0x13ac274806508e2 0x13641d4847716c6 0x76c08284d70916 0xb2c18684dd09ca)) (q (w 0x2b2a099c043077e 0x2c7c1f7888b0892 0x162c28d8aa51546 0x6fe44a888f112e) (w 0x1c2c17d8b9b16e1 0x28042eb855f0366 0x162c49089230aea 0x146c53343e995ba))) (q (q (w 0x21f44748907069a 0x1da43c2875907d2 0x13a434587930dee 0x137426c83a909d6) (w 0x10c27281db020a 0x4cc32889dd037e 0x135c245847716c6 0x137427281db020a)) (q (w 0x10c1df82cb061a 0x19ac2d985748267 0x14bc3c287590c66 0x243c552868b0f26) (w 0x23b41a6851b0ca2 0x4cc44c89091102 0x136423b848b0752 0x13940ed810509ae)))) (q (q (q (w 0xefc165830d09ba 0x41437641338086 0xb2e07f8d78837f 0x21f43fa8d4d11d1) (w 0x21cc6a688c4861b 0xec61d885f4877f 0x137427284d703b5 0x52407389dc87d3)) (q (w 0x141c24e871081cf 0x3fc0b844718a12 0x206a2d9c09b093b 0x1a7407a45d78d22) (w 0x2c0c00e80c70006 0x2adc3a689611266 0x21a07ac1310a8e 0x268a2ebc4590bae))) (q (q (w 0x116c043469d897a 0x19d438586931b06 0x1bb600e80ed0cfa 0x244a388c6551231) (w 0x34a4442475b8ca2 0x245c4298043113a 0x1c423c3c1330e22 0xaec65547118266)) (q (w 0x357c25d84590932 0x3484379836f1296 0xd2c28e8c2d024e 0x25ac39d868b0dee) (w 0x1304376894c91b3 0x352c6af850b0a2e 0x1ff449a81311606 0x238c33883ef02e6)))))) (q (q (q (q (q (w 0x1cec3578041046e 0x23c446c87db12d6 0x20d445f8903110a 0x163c37244c1813e) (w 0x1b963b4845d0bea 0x19d41f780c70a15 0x21c033869300c6 0x2b4c0fb86e50f76)) (q (w 0x3a400e82f7053e 0x1ff449a81311606 0x10ac04f84c11306 0x1043c3823705ba) (w 0x1f6c4b5873b0d5e 0x22fc48188f111b2 0x27dc1a38349106a 0x1a2c37b837305fe))) (q (q (w 0x1c444428917121a 0x13060218133113a 0x17d428c85170b19 0x1304469844f07b6) (w 0x20d44fb8349068e 0x10c44e8903117e 0x243434587690e82 0x23c43888885122e)) (q (w 0xae464044c18266 0x94c34982090d6a 0x20d421580871a6a 0x22c02082371206) (w 0x2c6c48f458d8f76 0x145c4b5871d1b06 0x1b96345874107b6 0xf2c4c883e30175)))) (q (q (q (w 0x137437281db09b2 0x742c688d311ae 0x1ff449a8b0301d2 0x1eec045817500ce) (w 0x96413a826f04e6 0x23c446c87db0982 0x227448188bf106a 0x25ac35787870086)) (q (w 0x245c4868711110a 0x194c48c40678266 0x19e03380bb8266 0x3d21f1c0c714c1) (w 0x23c444288bf106a 0x101456740f58ffa 0xee428383a71366 0x135c26c84770906))) (q (q (w 0x1e5408e85348983 0x3d426e84c101d2 0x4c402088c1120a 0x3d647888850ffa) (w 0x19fa260c45d0bad 0x26c4c145358692 0x175e08389e48b1b 0x11dc06e82b31231)) (q (w 0x38433883ef0a16 0x4c458180e900da 0x1e1c2eb87fd126a 0x1cec35780670ef2) (w 0x23c446c87db12d6 0x10c44e8711110a 0x20d445f8903122e 0x7426540e18266))))) (q (q (q (q (w 0xf6c26f84ff07e2 0x360c1d7853d123e 0x384469844f11ae 0x2f4481883511e2) (w 0x1d0447180670ef2 0x25ac397871d0d16 0x2ec0998917121a 0x252c47b85068177)) (q (w 0x142a070c96b0e76 0x206c024872308fa 0x25ac39d84590982 0x13745b1891887e3) (w 0x38428b83f1129a 0x357c3578b03003a 0x240c45f896b1a9a 0x4c408584bd017a))) (q (q (w 0x2d8c08d80dc87e3 0x42c159848f0db6 0x1de405d891901bb 0x34ea033c13300ce) (w 0x20d44718b0f01e2 0x38205dc903117e 0x2ec08dcb0f01d2 0x1ff43ed88f10a3a)) (q (w 0x245c0a5814302a6 0x19c02081210266 0x1164271894c8177 0x3b428b87028983) (w 0x1ff449a8d4b01e2 0x23646af87db027a 0x240c45f883511e2 0x25ac35780410242)))) (q (q (q (w 0x35ba27fc8850982 0x12ec684826f04e6 0x1ff43ed834b185a 0x238c27f814d028a) (w 0x1ff227fc8850242 0x48408d80e10222 0x227403380bb09fe 0x23c416e89170086)) (q (w 0x4cc478851b0266 0x12ec074895089ff 0x1ff4372cb0f1a12 0x227444287db0696) (w 0x5340a288f78086 0x48409980bb09fe 0x34e447140bb80ce 0x2b4c1a382a489ff))) (q (q (w 0x1b7433e8047107e 0x3c428b87090e16 0x1ff449a84ff1606 0x130435787db0276) (w 0x238c4b588d91abe 0x48448188bf106a 0x13064788885017a 0x1f6c1a5851d1699)) (q (w 0x23665ab813b05fe 0xfc2482c9870c35 0x23643fe8787046e 0x135c5ed84dd0856) (w 0x245c16e88f10982 0x3640688043113a 0x221403380bb0ef2 0x23da1f8c1330e22))))))) (q (q (q (q (q (q (w 0x1c441f881490282 0x48409980bb0ef2 0x27424e406780ce 0x230c0bc8d0a8177) (w 0x2ec343894b09ca 0x57205dc6551946 0x204450f41338972 0x1fec0b980ba87e3)) (q (w 0x12ac62a40bb8caa 0x2f5424ec493073e 0x1634088809d0efe 0x2ec3fd800d1306) (w 0x2ad456240bb8caa 0x195447786550983 0x2fd4356811a8e23 0x2dca356c7110176))) (q (q (w 0xbfc19e477f80c2 0x1ee219ec26707e2 0x19444d833d02fe 0x2ee35680bb0086) (w 0x3a19ec08b174d 0xf2c503876f0502 0x1364249839f074a 0x2b1426e810509ae)) (q (w 0xd84388800d00ce 0x195435680bb041a 0x1a7205dc65511de 0xf2e05d84c112b6) (w 0x20441b98259124d 0x136424286ad9136 0x42c56284dd09ae 0x71458c85d905fe)))) (q (q (q (w 0x130434e810b170a 0x2ec03380430796 0x2ee32a88ef0caa 0xf2e3e581730fd5) (w 0x10c2eccd9103b5 0x2f9a3c3c0bb0e23 0x343c38811820a 0xf4454f48c38176)) (q (w 0x132426388310766 0x12745ed43b39216 0x23660068810893b 0x220c41886ed1605) (w 0x146428b896b0d5e 0x8dc02087fb1296 0x35541d980e913c2 0x1cbc49b85191176))) (q (q (w 0x25ac3c9894b129a 0x1fda1d9c4e50082 0xecc0ed46ed82e6 0xb340ae87d88767) (w 0xd1417f82f7056e 0x96444d89f706e6 0x1dfc221825300aa 0x1124082849d013e)) (q (w 0x252c4a685150a3a 0x1a2c37b83b3001a 0x1a1c28c8590856f 0x1dfc66184490572) (w 0x96410f82530412 0x1fec31b8d0906e6 0x15ec2bc8191070a 0x1a2c37b87930eb2))))) (q (q (q (q (w 0x2e82166c09f09d2 0x19fc04383858616 0x1c2c1a483470d22 0x357c372801d1036) (w 0x1fd418681311606 0x209445788f310fa 0x6cc0e283a5059a 0x2dac24983a90856)) (q (w 0x135c26c889b093a 0x137427484eb020a 0x1a2c35786f7056e 0x8dc020800d12d6) (w 0x10c05d83b30b1a 0xc4c00742b79186 0x110c2fc85cc859b 0x83e107840b013e))) (q (q (w 0xf2c55186ed0fa9 0x1cec37980e10262 0x185c549430d92d6 0xadc388810507d2) (w 0xe9656280430176 0x2a8c1f78acb10e5 0x112426b8477154a 0x1a1c26e8317020a)) (q (w 0xece43f851b158a 0x2a9418683ef1595 0x112408283e908ee 0x2b1428d80430d0e) (w 0x10c1d98d9103b6 0xadc32880bb074a 0xc3614386c0856f 0x32c431682ff0d59)))) (q (q (q (w 0x136424280db137a 0x42c56284dd07d2 0x2ec02187870d3a 0x1a7206dc067056e) (w 0x36c2ec80dd81ba 0x36e05d8043056e 0xade14381c504a1 0x354a1d2c0db11dd)) (q (w 0x9845a3898d0e4e 0x252c5ac852315ba 0x1a2c37b84e5129a 0x2394452896b0e5e) (w 0x15e21d9c877103a 0x22942c88d8707a2 0x5fc3d743cb903a 0x1640d983cb04da))) (q (q (w 0x257440f448584b2 0xdbc17f830b090a 0x2fd4292852315ba 0x25345ac86f70eb2) (w 0xd3434587931296 0x13941d98065090b 0x21dc474888f03b6 0x11b411c83ca8767)) (q (w 0x148c1b7825b04c2 0x23941a68b5915ba 0x1e4c3ac868b0dee 0x253420b86bb0d12) (w 0x10c44782dd1296 0x338c334423991d2 0x2b741b78b470c6a 0x1e1437b834d16b2)))))) (q (q (q (q (q (w 0x8e41e5c4eb0d16 0x2394452888f00ca 0x8e60218877103a 0x173c24189930c01) (w 0x199c1f484d91632 0x137412c8635020a 0x12145ac8d090f0a 0x16343f7834d0d16)) (q (w 0xecc11c80dd061a 0x239c4748877074a 0x10c05d80db111e 0x131c47040bb80ce) (w 0x22ec4188cfa81b7 0x20c44c643a591a2 0x196c05d44859176 0x22ec41883ca8927))) (q (q (w 0x36a1e5c88311fe 0x203c5f380e9020a 0x25ac397851308ee 0x121206dc94b0a2a) (w 0x6c425f830b079e 0x2b742f785890ad2 0x25346aa844901b6 0x1dec37b80671136)) (q (w 0x19405d86570d16 0x204206dc0430926 0x137427281db0dbe 0x124c05d804301b6) (w 0x18b422083a481b7 0x180c30282171882 0xdbc12c830b141a 0x1bdc441834d16b2)))) (q (q (q (w 0x1dec6aa894d0892 0x7ec33f43a58d16 0x20c44888ce70b7a 0x197c1e788831176) (w 0x6c431c84bf0616 0xfbc2f785890ad2 0x112456e8d55074a 0x253437b877b0ec2)) (q (w 0x226c3458ac11296 0x2ec24980db0cae 0x246a0d8c04300ce 0x2d6433382590b9e) (w 0xc344da8883069a 0x1a7434587850dee 0x13940ed84dd0dbe 0x124c06d889b0362))) (q (q (w 0x36e02180670176 0x36a0d8c34b0671 0x110205dc0bb0ca6 0x4fc6c940db9272) (w 0x2ec0a18d92827f 0xf3e26088ee874b 0xe941e7813f0d39 0x41426b413f8176)) (q (w 0xe9609f84dd156a 0x1fec5fa811b11dd 0x12544d1814b0286 0x4fc27283a501b2) (w 0x127208dc0bb0242 0x46c32e413f820a 0x5440a9874e8237 0x52e29387c68287))))) (q (q (q (q (w 0x20fc0fe8ac30fa9 0x1afc4a5814b069a 0x15742248a7482a3 0x544032833d129a) (w 0x546090805d028a 0x7840a9c2190db1 0x20fc1b782198576 0x35541a684bb13ee)) (q (w 0x252c37b877b0296 0x2f40a0868b0d7e 0x48416e81510e9e 0xa443e341518286) (w 0xa461e5886d112e 0xa44032833d030d 0x514021805d0242 0x349417c4065829a))) (q (q (w 0x64c404880d0e7e 0x19407381bf032e 0x13940ed85df0dbe 0x46c0a1815109ba) (w 0x19605d80670086 0x364447740e78cb2 0x46e02180e703b6 0x46e08d80e711b1)) (q (w 0x76c08d820f027d 0x10c0068a9709ca 0x39c03380650ab2 0xce418581528237) (w 0x1bfc344836f066e 0x151c2b286210e9a 0x290c1a6851b0f7e 0x2f409088831136)))) (q (q (q (w 0x46c3a782dd11de 0x4fe05d804301ce 0x6fc1f480d90d39 0x46c09f84e503b6) (w 0x195c07380bb0086 0x31e43d7406580ca 0x17c02b867081cf 0x4fe32a80648237)) (q (w 0x76c2728ac50765 0x50e09f80650086 0x414070c51b01c1 0x8e40a180bb0242) (w 0x2d6443b4151827e 0x10c08280e1111e 0x15c02e825304b2 0x50c05d81210d3a))) (q (q (w 0x32c202bc13f02a2 0x3645b180e1920a 0x2ec0a1805701ae 0x194329878900ca) (w 0x246402bc0650ca2 0x19540cd888480cb 0x179c3dd826700ca 0x23c448188bf00ce)) (q (w 0x10c02b889d10a6 0x15c3bc85b302f2 0x35e17f87348177 0x1941598593160d) (w 0x1a1a06cc0bb020e 0x234c3dd84510a36 0x5c406c85d7012a 0x15c47880bb020e)))))))) (q (q (q (q (q (q (q (w 0x2ec32980648177 0x3662348cfe8177 0x1ff432a823b1109 0x214c021889d0176) (w 0x194c02b88f100ca 0x27c07a413f80ca 0x150419e87ba81eb 0x1cf441c896103ee)) (q (w 0x1d6c098847307ea 0x35ac27f80f511a6 0xb7447881310a36 0x2274442834d0ffa) (w 0x194c03380570086 0x1de409f80650caa 0xcda07ac0bb00ae 0x1bf4378836f12a2))) (q (q (w 0x22146b588e2827f 0x1ff4032865501ba 0x3d400680570176 0x2ee0e68cf680cb) (w 0x1e3206ec65511c1 0x16c22240f5800e 0x31f44e4800e8287 0x54e156862882a3)) (q (w 0x61e1c383890881 0x66e1c5838709a9 0x64c0cb80ff05f9 0x12fc2b485ee841f) (w 0x33e19080ce8473 0xa462b4856b0bf9 0x292217ccdcd0f81 0xf043c88b8b0332)))) (q (q (q (w 0xece0de8984874b 0x24221e5c5d11165 0xce21d9c8670766 0xd6c53343cf9a9e) (w 0xece1d9884e87d3 0x16742c181e71801 0x374057448596d2 0x3761068bb6815f)) (q (w 0x5c2249c40d088d 0x1a0447544958146 0x12fe6208602893b 0x1362260c0b91625) (w 0x1eba27fc031005a 0x2e46a686b100ea 0x141a1dfc0b9077e 0x25aa283c0b90262))) (q (q (w 0x15764d285598172 0x28ba260c34d0981 0xd4c41c457b8a72 0x16361fa80b9024e) (w 0x1fe22c8c0b91295 0x2ba22c9c8ed15da 0x27445ad45b38c4e 0x2e4560894b1a12)) (q (w 0x6f436682468b9b 0x26b42a045d98172 0x25d22a0c0b908a2 0x6e417445df85fe) (w 0x23d43d34307860e 0x185e1908c928bf3 0x23b2314cbf90ff1 0x243a316c8c5089e))))) (q (q (q (q (w 0x1bcc3e545938b26 0x7f44954639918a 0x1a064b788988cbf 0xf660c85a90079) (w 0x1a2e05c84510f1d 0x28ba348c1d11725 0x2982149c293052e 0x7442c3469d89d2)) (q (w 0x6f443343c7878e 0x2e455046ad9212 0x1afe49882f68d77 0x28a231ec0b90c79) (w 0x2f7417e82ff053e 0x2e40b146c1839e 0x59e05c816682c7 0x152a262c0b90989))) (q (q (w 0x2e42a3454b8172 0x59605c81648a8f 0x14220b4c0b902d1 0x2e428245098172) (w 0x152605c85488a0b 0x13222a2c0b90a89 0x2e426544c98172 0x131e05c84c68997)) (q (w 0x25fa285c0b90a15 0x2e421a46cd8172 0x10de05c8436886b 0x1ac221cc0b90871) (w 0x2e44ec46b18172 0x1b9605c87008dbf 0x2b02376c0b90f25 0x2e433647018172)))) (q (q (q (w 0xffe05c83fe8cdb 0x2b4a388c0b91685 0x2e45a247278172 0x1cf605c8b0e8e6b) (w 0x1b123adc0b9167d 0x2e44cf46c58172 0x1e3605c88b08f0f 0xeda3c7c0b91095)) (q (w 0x2e45ac43b78172 0x1e4e05c894c8f23 0x24a23dfc0b91079 0x2e458f47c18172) (w 0x204605c8c2c901f 0x26aa343c0b90d0d 0x2e456348258172 0x12ee05c84ba9073))) (q (q (w 0x33ba41ec0b913e9 0x2e468a484b8172 0x1c6605c8718909f 0x34a2409c0b91025) (w 0x2e44fb48538172 0x56e05c815a915f 0x1bba458c0b91a41 0x2e46a546ef8172)) (q (w 0x230e05c89c69167 0x357a350c0b90d41 0x2e441f48d98172 0x238e05c899c907f) (w 0x8ea47bc0b91885 0x2e46b9423b8172 0x243605c8d36920b 0x13ea060c0b90181)))))) (q (q (q (q (q (w 0x2e459544fb8172 0x248e05c8a4c923f 0xa52424c0b91091 0x2e46db42958172) (w 0x24c605c8ac29253 0xec2021c0b90085 0x2e402b43b18172 0xfc605c83f080af)) (q (w 0x235a033c0b900cd 0x2e440048d78172 0x210e05c88429003 0x3532238c0b908e1) (w 0x2e468c49358172 0x19605c80649297 0x132205cc02d1609 0xab46d8494d8e5e))) (q (q (w 0x1afe35f861a92b7 0x7624aec25515fd 0x2ac12a496b805e 0x285a4b7c1d900b2) (w 0x94a194c329064a 0x2372254c2510952 0x334a29bc3f50a6e 0x2c024bac1631266)) (q (w 0x59a4bfc31b1842 0x1294441498780ea 0x264627f83a4931b 0x1522373c6e7086d) (w 0x146c47749439286 0xfd40fe88249327 0x2c0c4968b80904b 0x9642358afe933b)))) (q (q (q (w 0x196c441499f85fe 0x33644cf836e9347 0x307c325499f86e2 0x32441e249ab862a) (w 0x11ac61282270172 0x23ba235c1cf17ba 0x26d609389ad8cae 0x11124dec6571221)) (q (w 0x286c52e49c7811a 0x10742f949c98886 0x11543a087690a92 0x26de08989b693b3) (w 0x276e22585190a91 0x2776089810b0e9d 0x5724f1cb990b55 0x48c0b24235846a))) (q (q (w 0xc5460f8d0493eb 0x1aa43a0854a93ef 0x28060ef824093ff 0x12c01181df0435) (w 0x59412282430186 0xb044b086d102ce 0x146c5c1898c8187 0x281e2d386048437)) (q (w 0x8c657e82310bc9 0x7a2ccc1e50b31 0x30c1b84a1b9402 0x355a061c6ff06e6) (w 0xbea50ec6ff0da2 0x136432783e115e2 0x1d3a1f0c4f70642 0x234207bc0fd01ee))))) (q (q (q (q (w 0xea42644a1f8882 0x28a64b08d329443 0x2eb2515cc190085 0x27443804a4d8136) (w 0x29760fb883e94a3 0x111a393c1fd0e4d 0x15c44e4a7f9782 0x2a560e785869513)) (q (w 0x20321a0c34102e1 0x142a087c10f0212 0x101403147398e72 0x1404f8c6480c7) (w 0x193a550c2110426 0x1cec2394135826a 0x2ad62ce8d5c955f 0x2ade2ce8d5d15cd))) (q (q (w 0x2af609887391605 0x59255fcd0d16a9 0x230c42a4ac180e6 0x21a2561cb6d10fa) (w 0x21da563c579037a 0x29fa14ac29512ea 0x4142354975800a 0xf742c0446b97ba)) (q (w 0x1a143364acb95ce 0x2b4e6c0888a959f 0x19b455f868512f9 0x132e39784ca92fb) (w 0x2aa29bc5370869 0x2b7e50881c500b2 0x2b860c681910b7d 0x10a573c4690c05)))) (q (q (q (w 0x2a343364aed8636 0x2c160c081da951b 0x19aa584c51b0a8d 0xfd43454b0f8446) (w 0x16862d086048d17 0x21c4453846f0ecd 0x5445c889f116a 0x2c4e1928d8e88df)) (q (w 0x2b2258bc7630cd9 0x942564c5d11a1a 0xeea4b5c25312d6 0x118c22184450802) (w 0x2c6622e85488777 0x19e258dc0c50cf1 0x113c2a54b1d857a 0x2c8e28e8508963f))) (q (q (w 0x1562072c27501c9 0x211c6ac4b298e3a 0x99c45748479a0a 0x1f863f084449657) (w 0x279a546c3f51519 0x294433543238646 0x1264024870294a3 0x23643e08af3018e)) (q (w 0x1abc0b2801d0e76 0xf54091873d0ab2 0xfea381c6870b22 0x7ec51643fb8822) (w 0x59419c8047003a 0x26e42ac86af0e7a 0x138c38544118e02 0x149c3434a2d89be))))))) (q (q (q (q (q (q (w 0x2c8e0938b22965b 0x25361d7894d0ab1 0x206a528c34d14a1 0xce259fc45708b6) (w 0x27a44e88b43909e 0xd4c58186ab1372 0x194432a890f1102 0x2d2e32a8914968b)) (q (w 0x16412b808b0539 0x14843ea4b4d841a 0x16fe58b85be969f 0x2c5e442830510d9) (w 0x2d4e47681311101 0x32325aac2690481 0x26ec0b44b57838a 0x3072454c8a90246))) (q (q (w 0x26ee0538a7500ba 0xdd45e8820d1541 0x31c400289bb1306 0x6ac0d380a7062a) (w 0x1dfc5e18baa86eb 0xd024c1c0a7000a 0x172c29582130212 0x9542fd8443177e)) (q (w 0x29c5f28bc3032a 0xd0410949bb9306 0x2efc63a85cb187a 0x31a21a0c0a70886) (w 0x30f453684470a22 0xd0423085fb04aa 0xd0605389831376 0x95c60e8c3d177d)))) (q (q (q (w 0x29c2ce83750682 0x16aa1a0c1ab034e 0x19240d3837587d6 0x129c311451188ea) (w 0x1e141a68a510cce 0x249447045cb9a1a 0x2ce41a387429307 0x96c13080230ed6)) (q (w 0x25e4358824702ca 0x1b4468686f703fa 0x1d0e699868912c2 0x240407480f31305) (w 0x6fe08181be9307 0x306417781f1196d 0x29b60608afe9377 0xaa44dd87c908f2))) (q (q (w 0x26ee08c82ef142a 0xac465d81f100b1 0x7c617982ef0552 0x44423846b1699) (w 0xfac6ba446b813e 0xac465d85ab073e 0x1f22423c2ef0552 0x211c1288281142a)) (q (w 0xaa415881f108d6 0x26ec10682f305de 0x11ae14087c883e3 0xade15482b704a2) (w 0xabe15782b10e9d 0x211e1b889af1395 0x17c2157c103055d 0x1aa314c7f90c52))))) (q (q (q (q (w 0x83415b406b8846 0x108e359873c856f 0x196c1588ca501d2 0x1b403186ca8d67) (w 0x2dec1d185390d62 0x285400880e90c96 0x12dc0998cac80c7 0x30a4359806900c6)) (q (w 0x1f241058aff067e 0xac46528cbb0b52 0xbbc50a82b70552 0x18e07f82f3055e) (w 0x1a604e820d04ad 0x7c4157820d1835 0x1ac43fd4133855e 0x82e21187fa83e3))) (q (q (w 0x343435887690c51 0x3a40bf820a855f 0x1cc4b287b68417 0x82c41082af0c52) (w 0x3a468687690cb6 0xaa41778cbb0b12 0xac407f89bb15fe 0x18e03181330cb2)) (q (w 0x4ce18f85a91975 0x4cc17d8cb50bb5 0xaa415887c9063e 0xc8450a413380c6) (w 0x2aa44a181668417 0xaa6545809f00da 0x1a2a157ca291605 0x146c45942b18a36)))) (q (q (q (w 0x4c40e18164856f 0x14e427c88ac8387 0x108e2298436867f 0x12de18a86271a09) (w 0xab431386bf1509 0x2ad445c4629862a 0x81c194837a8d17 0x46a103c253191a)) (q (w 0x13cc5e8411b800a 0x92c08c8a2b1506 0x13ce0218033039e 0xbdc23c81c51931) (w 0x18342ed46b385f6 0xbec17b8c6717ba 0x1faa35fc0430636 0x93c036816f1152))) (q (q (w 0x22a6074829f05e6 0x304462f861d1591 0x8a432888cd1152 0xdec23a87cb068a) (w 0x6ac13e836515a2 0x21cc35f80430636 0x2aa440948a9919e 0x21cc1df8657119a)) (q (w 0x3fc3f54943919e 0x311c12c82891286 0x71462f88c905ae 0x1afc07480430636) (w 0x187c3f548c99152 0x195c4f988c502de 0x16ac2c3855b18d6 0x1374531864907d6)))))) (q (q (q (q (q (w 0x26044ad89ab059e 0x285431882890506 0x34c44f80e90636 0x231230fc0431822) (w 0x1fac55480bf0ca6 0x21cc1b3818302ee 0x187c1bd88a31b5a 0xc6c43988a91192)) (q (w 0x5de35f80e90086 0x187e50b81c50d79 0x1ac43c285dd0fed 0x14845a245dd9a1a) (w 0x1fe44768d470fae 0x18742ee88a98ca6 0x9444eb806d18be 0x187c1b28229045e))) (q (q (w 0x194432987890c52 0xd1456880e9142a 0x1776021831b06f6 0x36b462f82d708e9) (w 0xc6c568837b0bba 0xf7c4ab45dd8086 0x19c45e883891456 0xf7e021831b142a)) (q (w 0x28ac27984091675 0x18ac1ef8cb10232 0x317c124824b08ea 0x285401982f3039e) (w 0xf7e14180430636 0xf7c61281191355 0x31f21efc0430636 0x304462f824b0c4e)))) (q (q (q (w 0xa0c13e83df12b6 0x18c435f81770bba 0x5de021831b142a 0xe261c38389088d) (w 0xf7e223841f0889 0x2bc20bbc17714d9 0x346c5898c1107d6 0x4646e943eb855a)) (q (w 0x2284575416d82da 0x194446841d783ae 0x1b422489d48813 0x8cc11787cb0c06) (w 0x19743148a1706ca 0x1e245b38c53118a 0x10c18d8ad10812 0x107e0bb8a6d0516))) (q (q (w 0x177639e89710975 0x293220fcdaf083d 0x2c1c50b8c6f0452 0x1fac46886530c52) (w 0x314c2048789083e 0xc6c5688b67113e 0x5dc0218a6d0516 0x6942d484b28813)) (q (w 0xa2c021831b0812 0x102644f817714da 0x106c16b847b05ed 0x10c57689e7083f) (w 0x207c4ea876688f7 0x540aa87e90a26 0x13e45bd852d0716 0x28cc068811e82ab))))) (q (q (q (q (w 0x2e24289839b0972 0x3463298c9f0aae 0x24e400a8b2d0ecd 0x2c04068865d0c4a) (w 0x118421d816b02aa 0x294301803f0892 0x275c0368099013e 0xd94114822f0466)) (q (w 0x314c021847b142e 0xa2c5768ad113ce 0x187c3288c28807f 0xfc0d381a5038a) (w 0xa2c57689e718a6 0xfe0bb8a6d0812 0x92432d84f311a1 0xd7462383eb0c56))) (q (q (w 0x317c0e681cf193a 0x1acc09982f5038a 0xc6c50a8a6d08f2 0xbea068c03f0086) (w 0xc6c608806380c6 0x5ae32a803e82ab 0xd7462389e702d9 0xbdc0b58b7f193a)) (q (w 0x55464781331952 0x34401f831b142a 0x13942a3403f8086 0x18e03182f481a3) (w 0xaaa0b5c5a90c09 0x15ac4fc416d8126 0x10264e389ec82ef 0x2a72165c1030595)))) (q (q (q (w 0x824526447b8626 0x66e0cd8b8a8967 0x29f2279c5210b19 0x61c1e642918522) (w 0x33a289cb15079b 0x374c01e40cf89ee 0x14b66ae8aca807b 0xcfa101c18d0405)) (q (w 0x14204433f956a 0x155e0538bc88813 0x11c22b6c56d1505 0x18c402b44718aca) (w 0xf8608283e080af 0x293a2c6c28315bd 0xcfe4cc85e5067e 0x18f207ec0fd14e5))) (q (q (w 0x294c3f1463d89ca 0x1afe12c8d168cbb 0x1352450c0eb054d 0xd445eb460f8c1e) (w 0x10dc51c88d486a3 0x2417a45378a6e 0xc6c31881471b62 0x172451b42f58086)) (q (w 0xbd205cc0b90b0e 0x10c6078b6706ba 0x316401a80b886bb 0x2f740aa89fd1796) (w 0x10c18d81cf1966 0x265428889aa8173 0x51c3288bfd18fa 0x55453680b90c62))))))))) (q (q (q (q (q (q (q (q (w 0x316460882fb01a6 0x1922288c0430636 0xc6416789ab06ea 0x29b405c831b08ea) (w 0xc6602181551822 0x25dc1bac9c116cd 0x18c40a38c590a22 0xc641f581550636)) (q (w 0x14460218a6d0172 0xdd6021815506e9 0x1d9a2e4c27d17ed 0x5bc3c380ab0306) (w 0x113c2e885c906ea 0x34fc40487510f02 0xc641f585110ca2 0x30440aa82fb01a6))) (q (q (w 0x10c18d803f0856 0x14da069ca6d0172 0xf6c22787410e2e 0x5bc69f88a90216) (w 0x194c5fa82f708de 0x187c4f583650c1a 0x92c5b3835d05ae 0x10ac318814700da)) (q (w 0x2e8c0e681c5007e 0x29b405c831b01a6 0x17443c3410b8086 0x9f41178b668497) (w 0x71402183eb05ea 0x42c53680b901a6 0x1e3c26e856c8217 0x1e0400b83970ba2)))) (q (q (q (w 0xa2423d81930ea2 0xb5c315837b04b2 0xc6c5d1810b13d6 0x34c0e680430172) (w 0x301c343410b94da 0x3a444183bf0633 0x195c2ed82f71552 0x11d416b837b0512)) (q (w 0x2e8c08586510cb2 0x10c18d80b901a6 0x3fc01f842b14da 0x42c32885db05ee) (w 0xc6c53680b901a6 0x2ca44c740b98086 0x3a44f1882e81a7 0xc6c23a81a70d62))) (q (q (w 0x69e329810b8086 0x1f4a1bac03f00ea 0x1f321bdc24b0302 0xdec069824b160a) (w 0x1d42158aa906ea 0x69c46e424b807e 0x1d4125890701a6 0x248a125c657007e)) (q (w 0x25fc5ed43758302 0x261c58f80e909ba 0x1c7c38b89610e82 0xdee021803f0856) (w 0xbdc5ed861118cd 0x10c18d803f0856 0xdd21cbc0b9000a 0x92e01f80750496))))) (q (q (q (q (w 0xdd601f807506e9 0x242446f8a090cd9 0x1d41258375034e 0x69e01f842b1552) (w 0x203c3c98589194d 0x2aa43da824b8086 0x195c3db803f0856 0x3a41cb87ac86eb)) (q (w 0x1ebc6a180bf1166 0x10ac55481a706ea 0x69e0608aff007e 0x1fe418c824b1819) (w 0x10ac554817b034e 0xfd443b41a7807e 0x194432987a110fe 0x34c43a810b06f6))) (q (q (w 0x21f444080b9000a 0x1f9401f87a500ea 0x208a069c17b034e 0x2fd408c864f0b12) (w 0xd741b082590cb6 0x1acc23c81c505ea 0x51c536820d1696 0x18c01f80b90c62)) (q (w 0x34e021831b01a6 0x29b40e2828906b9 0x34c021831b00c6 0x71416b81508217) (w 0x22c31881471746 0xc6c1448b670172 0xd9a0a8c0d30086 0x544451824f0412)))) (q (q (q (w 0xa240458b670306 0x42c06980b90086 0xaa43fc40d394da 0x14421485151046) (w 0x171c5558a8b16f6 0x16242c3855b0b82 0xec4d5864914c6 0xa244c0899512b6)) (q (w 0x2b442d7825904fa 0x55417d80e914da 0x51c01f842b1822 0x44021831b0c62) (w 0xee06980b9001a 0x34c01d81cf14d9 0xa2c5ab89e68077 0x18c01d8631028e))) (q (q (w 0xf2028c0430636 0x4cc17b80510232 0xc6c3188147191e 0x150201ec03b0086) (w 0x1f3409180518a4e 0x14f2031c7ed0f5a 0x1f4a05cc3af0d06 0x284c3fa87b300a2)) (q (w 0x2e4031887480a3 0x9c05880cf00a2 0x16240d98449016e 0x190403682510c06) (w 0xd9411782290466 0x279c01f842b034a 0x30457f828b15a2 0xec021831b007a)))))) (q (q (q (q (q (w 0x279c20f8366804f 0xc6c01e80c115fe 0xf6013803b0086 0x60c1b1858d05e9) (w 0xfc2158c59007a 0xec0608aff13ce 0xf601380430636 0x94c508841f1985)) (q (w 0x18c40a38027007a 0x30457f828b13ce 0x5ec021831b0076 0x1e9c16187ae804f) (w 0xb0c3f3403b8f4a 0x21ca01ec7ef0fca 0xfe3f588c50262 0x15dc1e9855f0d71))) (q (q (w 0x2aa021c9210af2 0x1a1a028c007001a 0x1264530406388a2 0x30613a897c8173) (w 0x2152067c65d0ff9 0xc1448b40d3962e 0x1c0a085c8671132 0x1abc0b241198a3a)) (q (w 0x51e1828b808267 0x2aa401d415191e2 0x1fe413a879c8077 0x59201ec03d0fce) (w 0x1d4157415593fe 0x223c44587a710da 0x71613a88ae834f 0x1f120d3c1a70fcd)))) (q (q (q (w 0x28da117c34d06b6 0x146c46241d183a2 0x92e28d888e8467 0x165a127c28708d5) (w 0x9c0574289869a 0x113c44541db83b6 0x113c44042a99132 0x5ae143816a85eb)) (q (w 0x247420983810f19 0x152c2268ce68633 0x2c3c13c431b8a8e 0x9e6226844f19ce) (w 0x29ea110c3d50441 0x50e1dc89390286 0xd7613f82850fe5 0xd863358a470671))) (q (q (w 0xacc36d86430c35 0xa6c3c480e116c6 0x3865b182b3091e 0x1f121b2c3f50869) (w 0x1d7443b812519a2 0xdd60fe88cc86cf 0x21821bdc1fd107d 0x137458443979ace)) (q (w 0x111402d83a487d7 0x20fa1d2c955137e 0x2faa20fc1270696 0x14740734429800e) (w 0x39e2c88793187e 0x11ae3ed81750f75 0x11be4cc84250bc9 0x11d61d38939140d))))) (q (q (q (q (w 0x11e624184f109ad 0x1bbc37b82df1311 0xd340fe8d0d0e32 0x1446272879288f7) (w 0x95c5db803712e9 0x29d440c453d814e 0x15b638e84388a83 0xfb22c6c313147d)) (q (w 0xc8466241f583ea 0x92e329824a87db 0x1c9a2cbc0271135 0x125417e8121053e) (w 0x5d43e345af821a 0x19322e3c7e70b83 0x139444e83210c4a 0x15122e4c02709ba))) (q (q (w 0xc742d585c90496 0x112468687410072 0x2224449846308ce 0x9c406802708d2) (w 0x151632885968073 0xe456c83a3174a 0x9c406888d0b2e 0x14ec59185c68b93)) (q (w 0x223c2ac8aff0e76 0x100c2008897146e 0xd417e85c9074e 0x11141f783bd006e) (w 0x1954436803915b2 0x223444488930b2e 0xe6013880d0126 0xef644c882114dd)))) (q (q (q (w 0x1124013824b0d0d 0x192c31583948807 0x139444e831d0642 0x224c49c879309ba) (w 0xc7622480271112 0x217a1cac0bb15fd 0xa7c38c8727069e 0x98c081825d05fa)) (q (w 0x16bc3f3807312f2 0x6440588871122 0x225c436866d1386 0x100c18e425d804e) (w 0x72437781d71042 0x7f412e81b303a6 0x225c43687a7046e 0x9c4068395004e))) (q (q (w 0x2b3c2fa425d8a8a 0xe44fd825c84c7 0x30a01cc027111a 0xfa212ec26700e6) (w 0xc7648887d90a4e 0x2afa1a7ccf915fd 0x7341f64395941e 0x100e12e8d3287d3)) (q (w 0xf9432584b9074d 0xf7c1058b7b023e 0xc84081800b03ae 0x7240e9802f07d2) (w 0xa61f68029006e 0xbe5c0892d1265 0x28d20e4c0071871 0x1405d41d3805a))))))) (q (q (q (q (q (q (w 0x75e13483b08177 0x376002809f01b9 0x1e4434385eb14a1 0xec61348abe8417) (w 0xf96134897d0f25 0x34442c886350a5d 0x258c6988ce887d3 0x15421f6c1fd12f2)) (q (w 0x6743828d310bb2 0xfb412f82650cee 0x19da1f6c1fd19ba 0x5a43b58adb1a5a) (w 0x25840ad846505c6 0x6d433687630d12 0x34cc36882470376 0x218c42c841082d3))) (q (q (w 0xaec0c680c505c2 0x20fc25d873d04e2 0x9c61a687911a22 0x1de229dc0c5173d) (w 0x2cda09dc13d0276 0x20dc1d383dd0c1e 0x22b457483a709ce 0x2ad4629846f16f2)) (q (w 0x325421f43dd8b3a 0x17ec3f044e78012 0x15161e089471492 0x4d22d7c3df074d) (w 0x42455841358b52 0x28c04e86130332 0x16ba084c56714e2 0x28da2b3c3c1108a)))) (q (q (q (w 0x32322d7c1990142 0x146c34345c786ee 0x172a2edc4490b93 0x11942e5cb9b0eee) (w 0x17ee69986890ba2 0x17c2306c3011701 0x1a1423285fb1ae2 0x129c69986890cda)) (q (w 0x294420b834d1592 0xf5c57145fb8ba2 0x17c418184170bf6 0x19b434289891026) (w 0x2b242538d330dfe 0x172c2e88a51069a 0x174448188bf106a 0x1bfc30688851226))) (q (q (w 0x1daa2fdc8851a66 0x18360b3816300e2 0x6340278b490d69 0x1b0c2a885bb0b72) (w 0x9dc36986d70e0a 0x87c0f185610b16 0x204c407876313a2 0x13e2e8866d0e02)) (q (w 0x156213bc64b1231 0x21440bd8181127e 0x5ec3fd45b9830a 0x1ee403982ae8c1f) (w 0x220c42887fb030a 0x18ae0bd88ef0b72 0x26a231acdc11659 0x190633686b10ec6))))) (q (q (q (q (w 0x7f42ec80730c1d 0x214448586571222 0x16e4441802710d2 0x183e0c287b90c56) (w 0x22ec41881fd02d1 0x1fec03989bd11fe 0x9c434885102f6 0x1ee431585b91106)) (q (w 0x1ce307856f030a 0x2e040b4c36b08d9 0x26b22dcc89b11fe 0x196c437460f8a36) (w 0x2144039889b121a 0x1cf4063850a8c57 0x24941f08066818f 0x3b443488e101ea))) (q (q (w 0x4ac39e80e901d6 0x25b207ac8ef1202 0x226c428890d06ae 0x128c599435780e6) (w 0x8141ea8a2d0d72 0x2c2411d851b1292 0xd5c0ce81df0616 0x19b44e18559134a)) (q (w 0x34344ec870113a2 0x23bc1d8890d0582 0x1b1c03f80790cfa 0x234431580f51a62) (w 0x30c2f3806d010a 0x23fc13488bb1a66 0x20c442880731136 0x1cec09580c681eb)))) (q (q (q (w 0x12e413b40c78ab2 0xe9c470802b09ca 0x27243a7816d1406 0x31c47780d90802) (w 0x111445e8901017a 0x2454234844307de 0x226c55f82ff01ea 0x2442015c4dd00e6)) (q (w 0x196c605888314ae 0x206c28c841d11de 0x1d8c42888ff1176 0x6dc021416d8cda) (w 0x24646ac890b06b2 0xe3c27583d909c6 0x1284015866f02da 0x26942a4879309ba))) (q (q (w 0xfbc37687590ab2 0x3d448a84690886 0x2afc45782c105fe 0x22ec061807f00f2) (w 0x226c47f88311a66 0x21a2021c85100e6 0xf041e1830500ae 0x1cc44d88e109da)) (q (w 0x344311883882db 0x117c1c9841902da 0x15644d283d50a86 0x146c39a416d8856) (w 0x15644d285470e5e 0x154c11285bc83bf 0x15e42ba823f036e 0x77c47083c11216)))))) (q (q (q (q (q (w 0x105c22f839107ae 0x1ccc392816d0a8e 0xc3a987750e42 0x26940568d310cde) (w 0x1d8c37687590ab2 0x110c1f7842b0cda 0x245423484450752 0x2afc45782c101ea)) (q (w 0x22ec061807f00f2 0x226c47f88311a66 0x10e021885100e6 0x280c47080ed0991) (w 0xac47780d90e9e 0x1cbc02180bd018e 0xea422183ef0ab2 0x3d448a8469088a))) (q (q (w 0x1e43a189a28057 0x302c39289110006 0x22ec41888ef08fe 0x1cc44d885111fe) (w 0x3b4078849b0a36 0x1cbc3cb84c9098a 0x26942a384450752 0x282c1d340438ab2)) (q (w 0x36420080f18e9e 0xf0c1dc851b11de 0x24042a3804311c2 0x110c2ac89a5117a) (w 0x3d448a8469088a 0xf0c1dc80f08087 0x2b1a078c8bd1202 0x242c4f785890052)))) (q (q (q (w 0x24642f285ef06fe 0x100407888e109ca 0x110c42880d91816 0x36623484450752) (w 0x146c284812512d9 0x96402180d911de 0x1cec22183ef0056 0x11a437687590ab2)) (q (w 0x25b2015c0f5122a 0x1b42ac86af178a 0x27d44d140438056 0x10c477817f0fb2) (w 0x1564357802b00da 0x4944fa898c8057 0x5940bf80438fb2 0x1abc01588d1010a))) (q (q (w 0x100a015c8510ab2 0x214447f88bb1062 0xac3dc80731136 0xac0bc87fa8057) (w 0x36459587b881b3 0x366039889b10a2 0x226c1ad81730fb1 0x36401587fb00e6)) (q (w 0xf6431b859a8057 0x15fc2d6407383ca 0xdfc2f789730682 0x29e45df809b0966) (w 0x5d418e40d98056 0x245422e87b912b2 0x1a1c3c2844901b2 0x196c477851b1a1a))))) (q (q (q (q (w 0x33cc034876f0cb2 0x1a607b802b041a 0xac61982591025 0x234407b8915089e) (w 0x264c34340d980d2 0x36419e8dc10cb6 0xac07b820d1222 0x1cf2034c65900d2)) (q (w 0x11244a940d98242 0x15142878947122a 0x9642ad811501ba 0x8346798d0d0ed2) (w 0x1a4002800d0056 0x2f1c1a140dd8cb2 0x37401382f31136 0x96412b8d0d0dee))) (q (q (w 0xac1068cf3013e 0x3a403487fb01b2 0x17cc331837081b3 0x9644ac83db089e) (w 0x1b45d38a05122a 0x1ee437b87410ed2 0x234447b8d0d0d62 0x1a43fd80e901b2)) (q (w 0x226a06cc02b041a 0xd141af80dd86e2 0x79c0198bcb0686 0x1b4129825704b2) (w 0x1cf435886f70242 0x3a401588bd1a1a 0x3c61248a588067 0x2a7c0bf80710f71)))) (q (q (q (w 0x174c552849914c2 0x20c4221864107de 0x114036891111fe 0x25241ea84490d62) (w 0x23bc09287d9158a 0x2a7c05c40f58e7a 0x234404089db1546 0x2b1428d83d501ea)) (q (w 0x23fc41888ef1292 0x11468687411222 0x7dc32d873d0d62 0x3643a780bd0066) (w 0x2e603487fb01d2 0x37041ed828d1229 0x1a1c2248c7511a2 0x3d668687410056))) (q (q (w 0x154422683ab0865 0x19bc3a985bf1036 0x2d0428b850311a2 0x23bc53f812b0a32) (w 0x244447f88bb1062 0x11432d85590e3a 0x2ff439e86b101ea 0x2e400c8035005a)) (q (w 0xcc0fb80e90056 0x196403487fb01b2 0x9643c889588067 0xfbc2de81f704a6) (w 0xac3dc80990886 0x1b405381f080d3 0x2b4443440b98056 0x344412c82ff060a)))))))) (q (q (q (q (q (q (w 0x220c1a6802b0f22 0x3dc0b387fa81b3 0x1ec41540f581d2 0xb9446882bd054e) (w 0x3ac03686a11306 0x20c439e816501de 0x34cc37189611176 0x2b3409784a481ef)) (q (w 0x94a092c32f1176 0x48c1a9802b14ba 0x5b644187d90ff6 0xde41bb852701bd) (w 0x1c043c8889b18fa 0x48c12c802b1202 0x220c3ec87fb02da 0x1b451489f481bf))) (q (q (w 0x220c06f87d90ff6 0x48e2248b2c81bf 0x181c09085d71875 0x171401b883f0e9e) (w 0x94c12a81f70efe 0x29c22184451106 0xa2c06e416d8056 0x1bfc091816d04b2)) (q (w 0xd4c01589151a66 0x37606f88830fb2 0x1d044ac85271631 0x9640158d0d0f22) (w 0x34346d341238fb2 0x20fc4da891102db 0x48c12981f70a4e 0xd4c01580a701ba)))) (q (q (q (w 0x37606f88830fb2 0x3743ec81790c69 0x5143a740dd81be 0x5943fd41238282) (w 0x506015806d014e 0x3720a2c34d107d 0x226a0dbc32f0302 0x7b20a2c1b7028a)) (q (w 0xa2c5e641b7834a 0x77e015889b12b2 0x2f720f2c2c91399 0x18453f41e781fe) (w 0xb1468841ed888e 0x8165cd88ab1592 0x226c2c484dd0655 0x1e4c1ec8ce7040a))) (q (q (w 0x203c0f188bb0d0e 0x2444686876914de 0x108a106c83111fe 0x13c46887fb00ea) (w 0x2b241d4894702e6 0x1394319858111c2 0x814106891918f6 0x16241ec81e319ce)) (q (w 0x2cb44078a6f0fb2 0x22ec418855b1222 0x1da4015823711fe 0x1e4c336871b1a1a) (w 0x172447786570d0e 0x8163078686809f 0xc14106c65912f5 0x9de2ce8d06847f))))) (q (q (q (q (w 0x1a5456d83af0111 0x840cd8ce711c2 0x16242bc83a907a6 0x20c411682090bfe) (w 0x137411b88ff1176 0x51402282550366 0x220c036825303ee 0x146c477802b0cb6)) (q (w 0xd440f081688113 0x226c5ce8b810f22 0x15e416e802707a6 0x333c2c482b903b2) (w 0x242c0448a5912e6 0x9540fb81b304ee 0x23fc45d806d04a6 0x34343c286f70eb2))) (q (q (w 0x18c448887011372 0x814600865b1106 0x1bb43c984a10a4a 0x23bc02789150056) (w 0x5a2044c6870a36 0x187433381e10446 0x192c1a68b810f22 0xb7401383151136)) (q (w 0x84c002805903b2 0x1bdc01588ff12e6 0x1c044dc8d0d0f0a 0x7c20b4c1f71106) (w 0x66c47084c302e6 0x1d640d985790752 0x23420cdc4dd0dda 0x7c61d784c30172)))) (q (q (q (w 0x27740b7893912dd 0x136426a848109fe 0x24041d481f111c2 0x242c01584dd117a) (w 0x10ec42640b7816e 0x2dc21b88d11272 0x5742c4819b04aa 0x82411586030bfe)) (q (w 0x4840b4822d0452 0x22f448081f7028a 0x145426e866d0e36 0x814600865b1106) (w 0xac3c98b2d0fb2 0x146c477804f122a 0x22648580890d0e 0xd4433385b50b71))) (q (q (w 0x78432585770c3a 0x2e043c882ff00e6 0xb74013889b069a 0x224128896b0366) (w 0x1d6447f88bb1216 0x26e468687850dee 0x220c48884dd0e02 0x14941028c010cb6)) (q (w 0xac37687930942 0x146c477804f122a 0x12e411a40738d0e 0xe9c0918d8b14b2) (w 0x2fec2ce899915d2 0x24041d0807308de 0x1e4c28a84dd117a 0x156c015804f122a)))))) (q (q (q (q (w 0x23bc59687d9040a 0x226a027c6870a36 0x196c06c80738302 0x22ac1828d108113) (w 0x41432d81c8816f 0x2284172412380ae 0xc1418381b91702 0x23fc4188add016e)) (q (w 0x343437b86ed0dc2 0x242c091886900e6 0x5cc36e87fb0112 0x13ac4708ce319ce) (w 0x23bc027891909ca 0x22ec596851b0fb2 0x1a1c3c9802b11fe 0x17cc15c8594809f))) (q (q (w 0xa0c48a89730bea 0x22ec418828b04fa 0x2afa039c2590056 0x1cc44d88af1a92) (w 0x23fc45d883119ce 0x1a1c2508d0d0ed2 0x1e4c275804f04b2 0xbec01b805680e7)) (q (w 0x246201bc4d917ba 0xc94543407380e6 0xa0c48a89730bea 0x1da4015828b04fa) (w 0x9643c984dd1a1a 0x226a039c073009e 0x13c12c80730436 0x13e68686f70d0e)))) (q (q (q (w 0x7d447083c315a9 0xc0c455811f145a 0xb3c16c82f710d2 0x192c327865b08ae) (w 0xa1c3dc8dc112e6 0x22ec418828d0502 0x22bc027802b11fe 0x220c0198abf05fe)) (q (w 0x137468686f71706 0x2bdc2e88db480e7 0x23fc45d891513b2 0x1bdc5c188830f0a) (w 0x13c2a183d51a1a 0x18742e788388113 0x1124039864b0c06 0x150c26e8abf05fe))) (q (q (w 0x1ce3188089009e 0x20f4470803710d1 0x1374039891909ca 0xcc55f82ff0056) (w 0x343437b8b831106 0xcc56284a48067 0x343437b8b831106 0xea42168a1e8067)) (w 0x1bc3ef0892 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,252569993152190516990543462439),(1,14794586003383372562438),(4,1026919682631073959),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,370243832365260900545653935147338757709838),(15,411078048925814595148352666896638757109794),(19,1581239),(20,136903090692231),(21,1982638),(23,3357600187830268846102),(25,16240877616),(27,133046343393351),(28,7896138809285666750528),(29,594277112915074881002636967952),(30,594277112398539009947842773022),(31,8043708259925788049435),(33,10552627567035674746894),(39,1982544),(40,927828394523099279),(41,66497856824778177679360139),(43,126456119214201),(44,96768768655499),(49,6174662673),(50,9150621008333282427014),(51,1117024664419754118),(52,896341736129479843258883858448),(53,111611974221965),(84,932352336927637648),(87,14362787926),(88,117112015798416),(89,6789226075725338370219),(90,932341339932188702),(92,133054799667222),(93,8634008573885799587975),(95,409871550515503126),(96,4464621021529241034769),(97,8782530966338704686193726175043598),(99,50032745373715),(103,9150449851754554531870),(104,193522167414871),(105,9150449853955188408377),(107,824256598410469415),(108,1089998115899908161),(109,72846193301955953345216706),(110,16241868956),(111,133053390504092),(112,8966171580347039801491),(113,9003002018649834406045),(114,1657386792460492817),(115,981897978934591576),(120,72846414752939236207714471),(122,1288162544469491726),(123,4908915070820112911949702419963930),(126,96217939001479),(132,601708682934576767230818246815),(133,9150666030035837517881),(135,7932964730244871307328),(139,747786512751789650465547075598),(140,30226503095057157787475997),(141,1035945575932190859),(142,113808983597131),(146,73146911403183852692398086),(153,235847324745742),(154,1121528812863619241),(156,1825580289944514897476308764278790),(157,9150301219222755262584),(159,129361814882671981649944602),(160,1288162548227629082),(161,596756015640326154993389813899),(163,1441218405574598711),(165,105563586011200),(167,8523413684433464967302),(168,96723216136065095066673207),(169,8966135550450710536373),(170,396360749754302478),(171,981886983818403975),(172,981883686357368922),(173,2028404386284037918960722901221407),(177,157232243359766),(178,157232243359758),(179,157232243326990),(181,1121528812326477993),(182,62129588371516),(187,130304208887976),(195,13960339651),(196,80273610948643),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(211,65894058092349051997651008),(216,11584848044703789326362),(219,8634125667475641458857),(223,100615448510550),(225,264949999373044715355489165326),(226,62126769537041),(227,1121523315976298665),(229,1040455771018895529),(232,70730683680983608022089863),(233,114363102060679),(234,247614002861602096447494873094),(235,4169432583403486060591),(236,1035927981128999046),(237,14362820694),(239,133052785893440),(242,8523229028602338467990),(243,1040432681274695839),(244,1053944579802652841),(246,8634058125027579355278),(248,8928868203052959195207),(256,163425616307353245215308726278),(257,262473513392659557448776220682),(259,616563055457122893113695993998),(261,62128581517371),(262,1441284937436635192),(263,7158160946752088260742),(264,1053944579064430763),(265,1053944578930204810),(266,1053944579064422538),(268,30225248662412552969740306),(270,932325396946477086),(272,3166841946426044148030950735741819418986127386),(279,102265050898493),(280,1121528813870252205),(281,119860592615502),(284,74962293200719307437859016),(285,409863304178425887),(287,11807006207484673663031),(293,133603548438592),(295,8892357563211104788655),(302,1072086299601892661338254336017),(305,62129386946608),(312,55010072688463814745866257),(315,9187564044875917033643),(316,4549869300210659228695084278820079158966943760),(324,486439341653450800),(328,9150670557827942711496),(329,8892168412026620747834),(330,10552519497145680912406),(333,8966158069548157690003),(338,1378131176279400466),(340,1080977173152145472),(341,1085481323139809415),(343,50031738740750),(344,481935193209561105),(346,837769598330101906),(347,50033618018335),(353,409871550918385712),(357,100615448510494),(358,8412548564159477121163),(365,8966158076143683952815),(374,9150548929847785488473),(378,1080966170586767418),(380,9150666051479267909830),(387,11437526317883373985814),(390,1085468127255666827),(392,1117024663345430617),(395,1117010367815032890),(396,55497419007054343473973257905663180870),(397,15054128486197316149314),(401,1085473625686319279),(404,75264044855604722401665196),(415,75264598474126657527873681),(423,932345739991900206),(430,6641625099887354978334),(432,3984911084076289835034),(434,12322906976431257542670),(435,8043618172539943247899),(442,8634004010904221769771),(445,481918149437284378),(446,80273610948675),(450,1441218405574451217),(452,13893132430),(458,1080959577744744504),(459,8043618185727237677083),(460,8486488679886492393677),(466,69823436044572960352682178),(472,62126769504303),(473,6288141257870824840332470433357874),(474,12027664488512367419398),(475,846849518089030855946956030024),(477,571997215002192502084613578894),(478,911196411547415061556288290863),(479,65894058065304357844541462),(482,8523413693231168536710),(483,1040455773166362759),(484,1094503917571063974),(485,70726329902555008782991400),(486,8486466158589753508040),(487,777492238729148972721857060906),(493,193521630543951),(494,9187573055923462791344),(495,113813212414094),(497,30226318708694410943070231),(498,544997682688041007),(500,544986138554146876),(501,23624097883),(502,33069842110962066949564936252948412168814977081362),(504,35737886384145),(505,12987624833859280044119),(507,127007620407462),(508,12765628834200420605963),(509,12175256457150223441930),(510,12175328513094859710474),(511,827043686533867342118183862342),(513,30225580753343275612758033),(515,1058466322915647623),(516,7674777888649368551563),(518,1053962173263995018),(520,145657469730896578290034604044681771958290),(525,1085473625216540847),(527,409863304178384925),(529,12322933991431280402446),(531,130307833176236),(532,8966153565948462940307),(538,1504246261309063182),(539,1504246261309030414),(540,1504245711217672206),(543,1121528813870399654),(561,8412670175645416308881),(562,1414162722278776874),(565,1116980126815584272),(566,6368924221690545855929420603539496),(567,1121528813870227632),(568,57491484122092335728539755907505143818),(569,12765628834750780792858),(570,616566985757421332853243265200),(572,133605092925590),(573,3947895998188907528239),(574,1522263958689046546),(575,1522266157712302098),(578,75264524655623515695136942),(584,981902380739747986),(585,70730204160229230425260170),(586,932332544376094855),(590,114856808354507317928738876),(591,981871590654828571),(596,8597218666330316988586),(598,995415378779332754),(601,1085463729074856075),(602,264949999373134790097285537823),(603,9187573055923462529205),(605,32989308665882),(607,72846414644858892733243558),(608,9150404802557900185630),(611,1540279456911474710),(612,1540279456911376406),(613,1932092074401251350),(614,8412692696942356586638),(624,122408203798455938494070850),(627,75264524642111064458494120),(633,3948013102774603825181),(634,1026940026482163906),(637,63779258589276),(639,118761685377159),(642,1558296054712647754),(643,12765561280206010277919),(644,1558296054712582170),(645,1558295504352788506),(648,8120885328),(649,8486466158589753491595),(661,1049465171377447046),(662,8560329705974331482318),(663,7785373756),(664,107214665932886),(665,1585333595462557769),(666,1012665177679282912195445588002),(667,827014676889565655717609332750),(668,9187564032778806075537),(669,30225248662412552634171415),(670,579425459663898571157869510815),(671,1288077325875011598),(672,936862532618076299),(675,23623073880),(676,23623073872),(677,23623041104),(678,8634058129426230091926),(680,23757373539),(683,4746653365566915461932288912212102),(684,428),(686,353),(691,571993285735001815661434486886),(694,1932087675817869326),(701,5050916742488428102899810526437434),(706,1292566082363932698),(710,7084382990852389404736),(712,753752),(713,7018308004812538888719964559761467),(715,16241844288),(716,297137347494716231541116469282),(719,1085496168560591049),(720,1085494517749383337),(721,8966158051954092548265),(722,1121523315305357481),(725,1080992019110232232),(727,579424551788798115483334361226),(729,9187573055923462799541),(735,58830449360938),(736,864778549360853020),(739,8412584596256037658792),(740,745552),(741,2434168959531765717991941845950498),(742,544986136809275423),(748,463901001343385614),(749,1712219),(750,6789226010846232305690),(751,14020647011079904788537),(752,4169374020662122913806),(753,131957302050988),(754,1121528813870252208),(759,1085496168627699915),(764,12987372598192400719936),(765,74962034730069013874352183),(773,13577348635934461386769),(774,963203791195364248658964037649),(776,134704335896755),(779,136903627563186),(783,579424854020289055635369484460),(785,1675405039931916340),(788,9187573047676252905653),(790,1080983771161509969),(791,136355885252788),(796,104580127104908851625443387),(798,544999332760969272),(800,62871780058454819286016022),(803,2028404386284037923462673126735878),(815,13356465085309967097903),(822,424),(823,14351864145614343323654),(824,8486466158039661658246),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,247605539200151558541587791890),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,8855301932278463569979),(834,3481969),(835,753744),(836,3547451),(837,136904701403248),(838,8892357580805304238225),(839,1040445326933483655),(840,1040428282691068039),(843,1441187618846269457),(844,3514641),(845,14462634693044599930886),(846,299611715936460192578043183122),(847,3186971),(848,3288653839),(850,6862837345655286128655),(851,3514653),(852,3383583),(854,8855473083357954695207),(855,3514655),(856,2080555022),(859,14794739135668052885538),(861,50583642456090),(862,8633913992795529773222),(863,96218407903247),(864,571983612963129057768741756954),(866,9187564043217320550459),(868,2398346971951317467150),(869,927828394320977935),(870,15200662114419358572592),(871,69823878766430176404488331),(872,3547439),(874,2271877479334687806636249575604240),(876,30225137972940911122120722),(879,414379548592275504),(880,3449143),(881,3547447),(882,30790016974870),(883,100953275899579284265820174),(884,3350841),(885,3383611),(886,420),(887,26391433527334),(889,1558295504352665629),(890,80273610948709),(895,3547457),(896,416),(899,3187015),(900,14942313105852063088706),(901,15052993570294320398402),(902,3285347),(904,8296332496021207130562548075782162),(905,3318091),(907,3383631),(908,481918149437308975),(909,3481935),(910,3514703),(913,3187027),(915,481917599077490714),(917,4219253764885110406635521900691482),(918,3449175),(919,3514711),(922,103375627981416972908396614),(923,2842945),(924,1292583126337929242),(925,3514715),(926,2080587798),(927,711649014735487006),(931,106696891032379381192032336),(932,3023201),(933,1035908187906162790),(935,133050705985670),(936,1080944184179867760),(939,1067467474789310606),(940,3449191),(941,1504253408134668358),(943,1085481323139948679),(944,3416427),(945,3481963),(946,113812742193227),(949,117570471193471488694116358),(950,133606837706953),(951,932341341543014539),(952,9187564043225576104141),(958,12885770304),(959,114363102224523),(960,1053922586415644778),(961,1288077325875011610),(964,15705358563),(968,4362559536),(969,720976),(970,3394610777814538117142),(971,396364600662482975),(972,64685206127272410331078795),(975,13577312602188029493265),(976,1504264403250921486),(980,113260167405646),(984,9150512881256066572303),(991,35738087735338),(992,12765561280206010277917),(996,1026919683100868776),(1007,1441187618846343197),(1023,1067467474789310662),(1024,544997683224911928),(1026,819735405792378934),(1028,837749804301860922),(1030,864771402066083904),(1031,62129588469840),(1032,35738087718941),(1035,927821796849270862),(1037,14315123807345938333762),(1039,981864992377716826),(1040,1080969473349263407),(1042,264946674421302480245042307086),(1043,74962256293718162583183510),(1049,8634058125577939419334),(1054,66524816007216),(1055,32989308600346),(1056,14020646993487718981692),(1057,544997684231667760),(1059,522467588916609072),(1060,1504245711217238030),(1061,62129588420650),(1063,940939005888303287318314573850),(1065,62126769528879),(1109,15089887047995372142626),(1110,9187573055923462799573),(1111,4362567728),(1112,6107562013),(1113,414381199336103967),(1115,193522167308361),(1121,463901001410535438),(1131,7584022607),(1132,6107537434),(1133,117570471175457090184601610),(1137,2398346971400487747601),(1146,193521630535697),(1154,544997681681326127),(1158,62126769537071),(1165,9150670557827942449320),(1166,1504246261309063238),(1167,708167596529302829302429630511),(1170,8523422700980246069390),(1171,72846340956976084891861126),(1172,86446239720610822038478870),(1173,1630427866859126826),(1175,11437373169657520209951),(1176,720925),(1177,1288079525166702614),(1178,50031738740758),(1179,3449209),(1180,8892357580805304344770),(1181,3383599),(1182,193519952723999),(1184,8486484160886587252763),(1186,75264524556531677361733805),(1187,1044962122311327951),(1189,1288072927291629590),(1190,463919145969901590),(1191,1080950781651853342),(1192,100615380738099),(1194,972895730972352647),(1198,96768164479022),(1199,68916594069877852527411339),(1200,3547423),(1201,11142297321521979711530),(1203,1441214007528063023),(1204,1080983767806247005),(1205,8486322025807343861928),(1212,11142315338119512449038),(1218,11437526296992653131814),(1219,1288072926217814033),(1220,1441187618846343216),(1221,116009685147786),(1222,16241082426),(1224,69823436044572409724002442),(1227,292766414593671194),(1228,1121528814205984944),(1229,136904768676024),(1230,3357600187830268846094),(1231,96722588838731328396992572),(1232,16616688747293212372292601788047179791),(1234,3514721),(1235,2892097),(1240,13209463089325224550438),(1241,3383643),(1243,972895730905047175),(1244,3416379),(1247,1040449725382910154),(1249,3481903),(1250,29922832695026112912244742),(1251,936862535235281035),(1253,208914994651196),(1254,1040432131183337622),(1255,1117010367546597430),(1256,3416445),(1257,136905573982392),(1260,226506979254320),(1261,193520154042445),(1263,1040445877024710791),(1264,788217356300238987),(1266,932341340804694166),(1267,1085473625686343855),(1268,3416411),(1272,1044962120432017583),(1273,1040432130981970062),(1275,9187564043223428407462),(1278,15503745190),(1280,11142090152090762821673),(1281,968388282986668167),(1286,614091105900292554434501009580),(1292,8855414550312466382990),(1293,411078048925822023393198867443441444667426),(1294,130872972157190267312922638),(1296,1540340479873966102),(1297,113812742193233),(1298,130307833036972),(1299,119859653050432),(1300,287),(1302,15052993573043837698114),(1303,837768498281513018),(1304,11142315338119445266446),(1307,8633913992245169733770),(1309,8966158051953891205255),(1310,9150639005139001606187),(1311,864790096045736000),(1312,986406526565638286),(1313,409875948964896816),(1314,7084337941660231131200),(1316,1040455773166624934),(1317,11806461178466844139537),(1320,59379802447931),(1322,1116999922856960055),(1324,1085496168627437740),(1325,72844938756707060769087634),(1327,65894427117316265315844242),(1328,30226318708694410943070226),(1330,1080943079768596527),(1331,1711429987989159996),(1332,14698414144),(1333,12885639232),(1335,1657386792460615728),(1339,864776894657568827),(1343,8634058125027579117706),(1344,932356186828955783),(1346,1121529912375042229),(1348,9150620994039631102016),(1350,486447589735653418),(1351,69823804979453883109982342),(1352,12507189738243388162054),(1353,8486326530506415587462),(1354,1040455772025577647),(1355,16242131032),(1356,8412683685340961161351),(1357,1094495120471548054),(1359,2028466291749516060052333485178886),(1361,481935743771099215),(1362,6107578442),(1363,175926222979101),(1364,131955220938833),(1366,396360749754302486),(1367,15827788350986566361114),(1368,1040449725517127830),(1369,190221619118106),(1370,136905372786883),(1371,75264524642109967228846280),(1372,1657386792527913033),(1373,1657386792527921231),(1374,3357676757270472679438),(1375,4362534960),(1376,1288055334031802385),(1377,747786514375157185341655736334),(1378,745560),(1380,63779258589244),(1382,19949416080169151672434694),(1384,1040432681274704047),(1385,9150512907648506642489),(1387,1121530463204868279),(1388,114363102478471),(1389,123615100291544634567647238),(1390,175929981149237),(1392,199018785882147),(1394,114363102478351),(1395,1085497266461343889),(1396,1121530463808970968),(1399,94904624852840169098043423),(1400,1080992019110232231),(1401,12765561280205473407007),(1402,118211594469559),(1403,7707612787641750145155759992275010),(1404,136905573966008),(1405,1040450275608510671),(1406,1121528814205984976),(1407,1425454),(1409,1288079525166702606),(1411,1094475876803010707),(1412,23623065688),(1413,932356186828841099),(1414,1040449725516931207),(1416,74962293200719305290121384),(1420,193521630543889),(1421,247605539200151558541587791895),(1422,247606446115877198397983440914),(1423,193521630511183),(1424,1657386792460812367),(1426,1711543786435780661),(1427,131951865233501),(1430,655389),(1431,118761685827767),(1432,1121523865060548665),(1434,74961997935707891241967775),(1436,117269494144196338226946082),(1438,9150670557827942441133),(1439,14315123807346273828881),(1440,122407096840658888262115334),(1441,7708172398799445101611547265294362),(1443,122105197422654854925770786),(1445,16107659376),(1447,1053928081825964123),(1448,1040450275608289415),(1449,8855419042361449373723),(1450,11142342363015744405542),(1455,118761684885527),(1457,1094493471136735379),(1463,136905572950073),(1466,136905574121529),(1468,9187505488733838868674),(1469,1121521666105114818),(1470,3506207),(1472,175926223003704),(1473,175926223003696),(1474,842273746773524627),(1475,1612416766616059942),(1478,12214681654),(1479,1085496168560664777),(1480,136905573990583),(1483,616566985978854322080776290498),(1485,123616834470152191827386402),(1486,36272091504896278249619508),(1492,1058457524674879630),(1496,12214550582),(1497,932356186829086859),(1498,981904030141407378),(1499,8486322025257252274310),(1500,1441187618577784849),(1501,1085463728604979342),(1502,1085496716772638891),(1503,936862535235526815),(1505,1049465169229701254),(1513,8633913992245169840270),(1516,127008760782983),(1518,1040432681274695830),(1519,981886983817895994),(1521,7158124910807975280774),(1522,113812541137055),(1524,208914457518109),(1526,788217355763310608),(1527,7932924197847889428614),(1528,968374537145409671),(1529,968383331963191431),(1530,14631010397),(1533,1040455770549117063),(1535,8892141388779454971934),(1536,1121528814071316649),(1538,13355929156955920621615),(1539,119857371389982),(1545,118761685573767),(1550,70428415436174596618125454),(1553,6752183951195412414550),(1555,15771877406),(1557,128104850071694),(1559,4746653365566915461945481910894726),(1560,1582191371073917348503010435743750),(1563,1080977172481056822),(1566,128106460790951),(1568,8744810635517526139046),(1570,10603937822),(1573,4929100957977402469016370397888576),(1574,96768767614991),(1577,16175112368),(1581,508965587939614780),(1582,133603548414016),(1584,1094475325906346131),(1585,601696894284332867983982583872),(1590,936862535235526801),(1591,58639691477383589835980938),(1601,1855545176064917552),(1604,62871780364736984255660168),(1613,8412692695292820635790),(1623,8855148803289835233310),(1625,1040432681274720431),(1628,10604068894),(1630,9187577554575019221164),(1632,1121521114201645228),(1635,32342160285471893740576790),(1638,8633913996085943459883),(1642,1085495067438088337),(1643,11437373169657520111647),(1644,1441214007528095791),(1645,96722699510146236577939504),(1649,1824012830908153922),(1650,2434178864563237361124119297794082),(1651,1837523629790265410),(1653,114363102445583),(1654,1121528812259319953),(1657,932341891634380939),(1658,8523413693231168536719),(1664,1522265608090705938),(1666,1121530463808970936),(1668,35738154893343),(1670,413),(1671,321),(1672,4362567736),(1673,4362559544),(1677,1121529912375124149),(1681,101709188136991),(1683,1121528813869506649),(1685,238048629981240),(1688,122406174417886809864421391),(1689,432),(1694,96723215973965195295293487),(1696,7600923328665922953231),(1697,119856431865872),(1698,1080949679992610877),(1706,206716307021912),(1708,1121528813870317752),(1709,8043744286519219970071),(1713,247616118039010515035940519970),(1718,133605092679861),(1723,8634004053787322966044),(1725,136905506881717),(1726,13872496536164938293303),(1727,1080992567254687822),(1732,594245071879327059109264850984),(1734,128657491050589),(1738,1026919682966642856),(1742,9150639005135377129515),(1745,8855491099955487432747),(1760,133054732566609),(1767,1040450275608486038),(1771,8412692695292820635663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11744688c6d0f71 0x1ce224802b089e 0x6746718af70b21 0x1ee4136845b08ae) (w 0x9540bb80990572 0x20c40d981dd04a2 0x34343c288ff1176 0x180c2e7816b0c62)) (q (w 0x112401982590056 0x2b144c64089809e 0x75438581f115b6 0x943dc849708ae) (w 0x2e40a0809908ea 0x2efc22284210ff6 0x15e41d483d10882 0x22ec418842b0112))) (q (q (w 0x1d6445e890111fe 0x180c2ac86af0dda 0x18142c485e51216 0x96402784490056) (w 0x123454b40258066 0x3a426c84db09ba 0x2543a787fb0d62 0x226015808b0122)) (q (w 0x7dc5de85bd1221 0x10c4470808904a6 0x1d8c1d48037075e 0x173c2f2890b0cda) (w 0xcc12c802b0c06 0x946e088d10892 0x1b4c13c4089809e 0x2714337867d043e)))) (q (q (q (w 0x594358804d0046 0xae43a787fb017a 0x10e40bb8091012a 0x1a84128805904aa) (w 0x15e42ba81b303ba 0x23446e084510112 0x18144858589004a 0x20c40b585e50c06)) (q (w 0x1d6411b88ff1176 0x1c6c68687850dda 0x11242ac86af0cda 0xac0198259009e) (w 0x2e041fa81388047 0xc140778911154e 0x13445d8831047e 0x3640e78b84804b))) (q (q (w 0x3d4012886900ae 0x10e405e81650d62 0x254468874f0ff6 0xac04c808b0122) (w 0x19b438d8d0d0dee 0x8c48c85590d5e 0x13a42c8402580da 0x115c0ce8ce30e12)) (q (w 0x2b741c2826d08b6 0x15a044cd0d0dee 0x242a045c1cd039e 0x3bc2bc812501ee) (w 0x5d436a87fb03c6 0xba43ec8883043e 0x26145538b8106de 0x6cc0458869060a))))) (q (q (q (q (w 0x1b8411b802504aa 0x179c12c86ed0eb2 0x343437b8add0056 0x8c48c80890f72) (w 0x22ec47f804f0066 0x11c10040259062 0x198409285bd02ca 0x261417480ef01d6)) (q (w 0x78c0ee87fb0c76 0x220c10f86d502ea 0x2a9c5c0836f0fb2 0x20c411f83051222) (w 0xac11b88ff1176 0x1d8c37686e1126e 0x2b742ac86af0cda 0x2de3dc8d0d0dee))) (q (q (w 0x15c07c8b8501b1 0x16412a80910e9e 0xdc05b88690116 0x246404487b9004a) (w 0x22ec41885e70046 0x964027802b11fe 0x3642e540238066 0x196443483011106)) (q (w 0x242c48881cf041a 0x6cc0fb85790b7a 0x110c12a825307de 0x23443dc83a90132) (w 0x11742f585ed00e6 0x9640118915089e 0xac47f88310066 0x343437b86ed0eb2)))) (q (q (q (w 0x13c224866d0ec6 0x5f42e380de8047 0x8b419489e70306 0x5ac2f286030952) (w 0x9c01589010c0a 0x60c0358c88804b 0x1a2019c1a503d6 0x220c5d489110ba2)) (q (w 0x110c12a8033040e 0x245422788d10132 0xac48087b9004a 0x77c224866d0ec6) (w 0x96011889b009e 0x279c2e3836301b9 0x12a411681770652 0x18140b585e50c06))) (q (q (w 0x2404012845d122a 0x13c0ef84490056 0x96011889b004e 0xce01181851135) (w 0x111201bc04f1b82 0x10a034c255187a 0x1a40a0806d0302 0x1fec01580270c0a)) (q (w 0x117448a8605166a 0x9401b80330f72 0x1124011889b03be 0xac2ac86af009e) (w 0x2e0c39b8ab28047 0xae0348604804b 0x1cf468883310dc9 0xde32880228067)))))) (q (q (q (q (q (w 0x9445fd81f31895 0x10e0e7802715a2 0x203415980f91399 0x165c052809f009f) (w 0xb32034c0271076 0x2ac035c0590502 0x1ce013802d1126 0x10a044c02718c5)) (q (w 0x2734164824f0c2a 0x1a444981f300e6 0x20ec0e785970112 0xc340354043804e) (w 0x10c4f880310156 0x73c2cb80891126 0xc601380691076 0x32cc56882ad049d))) (q (q (w 0x20ec44980310087 0x2032018c0270b2e 0x20ec0e780591476 0x3172035c0270b2e) (w 0x1e7c3b4871706ca 0x1e9c44c84530b12 0x108c38b8c8280e7 0x96403989f10752)) (q (w 0x20ec2cb8037112e 0x222c018889908a6 0x1ac01387a700d2 0x73c2cb808900a2) (w 0xc601380691076 0xa740e581ef05b5 0x9544f982270b2e 0x9c41d81cf0062)))) (q (q (q (w 0x224c189804280d3 0x89c0348287147e 0x73c018825513e6 0xc6013883b0b2e) (w 0x1a60368655146d 0x1ae01381ef0b19 0x1ac65985a31895 0x1a40028255044e)) (q (w 0x1b44f981cf0b2e 0x9c01b883b0062 0xab40358cb28063 0x20ec13f8285147e) (w 0x1a60188597004e 0x73c02c804f0b2d 0x20ec01880690d22 0x49c3e34031804e))) (q (q (w 0x1a632a8022809f 0xa42035c6530045 0xe7c0a140738b9e 0x24614f8cb28113) (w 0x2e02055c2750f21 0x261a05bc34d0bbe 0x8a03ac0750dce 0xf2401140b98906)) (q (w 0x145c28c881a817b 0x111c01b840c81b3 0x37e0fe815a81bb 0x1d8c15082a307d9) (w 0x34cc33680df0da2 0x3d638f843681bf 0x8a07bc61109ad 0x191c19a411f8c4e))))) (q (q (q (q (w 0x49631280228247 0x8a09cc5550045 0x2540b841419a36 0x4ce0998558812b) (w 0x139a0a1c4290045 0x4ca0a2c2310b66 0xab41ae4085810a 0x1f92099ccb315a2)) (q (w 0x26720adc7e71312 0xd3419b416980da 0x122c011416f8262 0x66e156802282fb) (w 0x8a0e4c61b0045 0x184c01141cb8c32 0x77e30a802283ab 0x8a0f5c6090045))) (q (q (w 0x122401141f1890e 0x7d6247802283e7 0x8a100c2b30045 0x2c1c0114205915a) (w 0x8365b18022840f 0x8a10dca850045 0x35b401142278eda 0x54e0a980228453)) (q (w 0x8a115c4b70045 0x18a40114235867e 0x93e14d8022847f 0x8a070c0e10045) (w 0x92c01141098212 0x94654d80228497 0x8a13cc4790045 0x3184011427d87ba)))) (q (q (q (w 0x10e02180228507 0x8a0a2c1450045 0x4cc01142919af6 0x4ce34088808047) (w 0x185c08284f701ed 0xa0a07bc32113a6 0x29c492429b839e 0x14845578558853b)) (q (w 0xab65f78804854f 0x49c29083531685 0xa1413f800e8567 0xa162e88a8c84ff) (w 0x222c44782a70f8d 0x1b3c090814d027a 0x225c449810113c2 0x203452281d0829b))) (q (q (w 0x146c03187a683a3 0x1e1415987c702ea 0x26e42ac873b1a1a 0xa9e034886d0e02) (w 0x1e9c1d48451086d 0x123404a806d09b6 0xa9c44781491482 0x222c2ac871d03a2)) (q (w 0x225c0a6810f053a 0x25601b80691126 0x29aa087c0631115 0x4f44f041498566) (w 0x5260a487c6827b 0x23c2029c05d00a5 0x2f0c52c405d89ca 0x14013828b00b2))))))) (q (q (q (q (q (q (w 0x10fc1248276829b 0x3c6078858283a3 0x92662085f70b05 0xa764398a8d10ed) (w 0x21fa153ca8d10b9 0x13cc3e342b9853a 0x1f2a162c8971116 0xb262908b4f151a)) (q (w 0xb243358d2b0f15 0x14c15c82c5045e 0x5dc168842705a6 0x8b4109821103d2) (w 0x7dc2e1806900d6 0x35dc28242c98b9e 0xc8c16442cd8f82 0x7a40bb82d10bc6))) (q (q (w 0x1a42e1822d0422 0xb3e12c8abe8593 0x34343c28bf50cd5 0xb2443b87cf06a6) (w 0x5dc16882d300a6 0x109c10885cf03d2 0x1ac11685c30426 0x66c059405380d2)) (q (w 0xc3402181771622 0x1a410882130ad6 0x2ce11685c30bc6 0x26240f4c2591419) (w 0xb2643b814d111e 0x137407484d903b5 0x1d4c31f82e909c2 0x15442c481b3187a)))) (q (q (q (w 0xb242b780f10492 0x1b8c3b185bb0a9e 0x34cc33686f70ef6 0x239447588611a1a) (w 0x84c0fb85cf114a 0x289420785e30422 0x1a403585c3045a 0x2192078c0530166)) (q (w 0x297c0e44249854e 0xb94174829f01d2 0x1b8c30e84dd0492 0x1ac699863b0c7e) (w 0x6cc61e857d001a 0x173c2c485f700b2 0x84c2f1821103ee 0x8b451283a300d2))) (q (q (w 0x3c402980b30b86 0x2624445400d8ef6 0x14e15c8cdb151a 0x3452c82590516) (w 0x1ac0fb85cf0dee 0x170c2f180690422 0x3668680f1045a 0x34cc37f81e900a5)) (q (w 0x173c078800d029a 0x178c108821303ee 0x1a4035822d0b86 0x2b4c5468896801b) (w 0xa7454683ce81e3 0x21fc5a782cc83d3 0xd8c0e4847703d2 0x5dc2be841b05ae))))) (q (q (q (q (w 0x16452c81b71786 0x178c10881f70b9e 0x8b42e18213000a 0x1cec6998689068a) (w 0xa2c034806b0ab2 0x92418280f113ce 0x178c10881f70b9e 0x2cc03485c3045a)) (q (w 0x20fa078c00d05fe 0x5ec0c08345093e 0x2184182888f13ce 0xbfc05980f110ee) (w 0x84403581f7001a 0x170c11685e300d2 0x244c54688f0801b 0x7dc2e7800d11a6))) (q (q (w 0x8fa006c06b0b86 0x14a059c22b0f12 0x32f412c82ff1a1e 0x7442ce82771a0a) (w 0x8440b58177023e 0x178c0068a25084a 0x170c034806b045a 0x14a078c5cf03ee)) (q (w 0x1bfc12c85f716ea 0x5340ec8d331882 0x140fb85cf01e2 0x5dc059811f0426) (w 0x1094034821102d6 0x8b42f1800d144a 0xdb2029c5c300d6 0xd3412c85f716ea)))) (q (q (q (w 0x5340ec888f1882 0x1d8c2dd854f03a2 0x21dc699866d0dfe 0x47c059805311d6) (w 0x1094006816b02ee 0x84451285e3000a 0x173c034806b0426 0x3611685c303ee)) (q (w 0x11843bf80690425 0x3411685c3144a 0x362e1822d0bc6 0x288a029c6f30fb5) (w 0x2f7c2c840f180da 0x5de39686ec829b 0x33ca029c05311e1 0x13c44741b78412))) (q (q (w 0x202458180b4809f 0xe9a0e8c06d103e 0x7a627e8ab508de 0x2872108c2671021) (w 0xb54273422b80ee 0xa1c1408d5915d2 0x926182836e845b 0x34213bc22f14ed)) (q (w 0x23e214ec249134e 0x2ec02b42a7806e 0xb2603588e68573 0x314c22482590586) (w 0x28fc2b585690bfa 0x21ec0d781ad0352 0x139440042cd80d2 0x146c16442d1860a)))))) (q (q (q (q (q (w 0xd3416688fd02da 0x6b40d781a9147e 0x6a603482a710f6 0x1e1415981810fa1) (w 0x21ec38089e91a1a 0x1ac4738d330d12 0x1a401b88f90352 0x13940bb84c68353)) (q (w 0x12bc5c887ed0ffa 0x11dc0748bb50922 0x36a0bbc06b01aa 0x2260d4808912be) (w 0x1ac20bbc10502ed 0x4c439c41ad80da 0x1ebc3d28929035f 0x6be0d78932854f))) (q (q (w 0x21b2164c9e90e01 0x2b5a0d7c88f035e 0x119c17684af0b56 0x1114263846308d2) (w 0x100c036872d002e 0xe423b86b10dda 0xdf40c486f5033e 0x6a41c581a30342)) (q (w 0x67e0d68be28313 0x62435884ab1bad 0x40c0df819f15fe 0x5dc06a838b01d2) (w 0x124a0c4c1a9020a 0x2f624883a3017a 0xf7c1fb81f1074d 0x6a4016838b03a6)))) (q (q (q (w 0x161c0cc802d017a 0x262c08280d50312 0xbc43268064817b 0x27cc12b876f183a) (w 0xe7c5da80050f32 0x3540828491095e 0x2f402f805b00c2 0x1f3c0fe81b080c3)) (q (w 0x142c44788eb10ee 0xd9c35589b913d2 0x238c0d74189852a 0x5740bf8345054e) (w 0x17c0308aff0312 0x3a41f7840b00aa 0x12b40bb802708ee 0x2f403484910962))) (q (q (w 0x24a202ac0d5020a 0x2ecc02fcaff1452 0x3a403480551616 0x1560358177017a) (w 0x76a030c4cb0ab1 0xea403040bd80d2 0x134c07480bd08ee 0x1434223405580aa)) (q (w 0x35408a802d006a 0x144444e40bd80aa 0x9dc117886c82bb 0xd400280dc82ef) (w 0xe8c02a8115005a 0xd606a80bd0922 0xd205ecd430a91 0xb453f40dd82fa))))) (q (q (q (q (w 0x37426980d50e7e 0x1412016c037006a 0x134c23b8c070eca 0x3742ac873b0fde) (w 0x32bc4614115806a 0x1b404f821d15fe 0x1fd406a802d022a 0x1cfa016c0550fc6)) (q (w 0x2e4044893912aa 0x133c06a838b005a 0xb60d4803509a6 0x262c4c883f70acd) (w 0x134c26783a50ade 0x7544a340898716 0x15bc08ac56707ce 0x2a3a0bec38b0172))) (q (q (w 0x140be80b503aa 0x15406a80b90112 0xb426984cf074a 0x1ac2016c0350716) (w 0x2eda044c0e919d6 0x1b44948aff03da 0x142ac86b10d5e 0x15bc04f811482fb)) (q (w 0x2e41c5846302fa 0x224231805f0352 0xdc06e80e900d2 0xd426980b9005a) (w 0x1560d480550716 0x17e3d285070f5d 0x3a4358806d14fd 0xb401b80dd09a6)))) (q (q (q (w 0xec2016c03500aa 0xd63fc87e7019e 0x23d202ac0ff0059 0x1242044ca6f0e92) (w 0x2212067c3a30802 0x1124343405380a6 0x1841d4883317ea 0x2bc074817308ee)) (q (w 0xb408080cf00aa 0x33e286803701aa 0xea423b80e900c1 0x15602a84d3015e) (w 0x110206ec7470a91 0x354035881f0bb6 0x111a06ac0cf00aa 0xb40678055013a))) (q (q (w 0x40454080d48203 0xb602a80cf005a 0x326a02ac45d0111 0x2260d484d109e2) (w 0x33e01b87890391 0xe9a06ac5a91335 0x6a427a41018352 0x4e0d48012822b)) (q (w 0x2e5a007c1a9001d 0x6a45bc417d8352 0x67e0d48b7a8313 0x24920d0c1a91531) (w 0x6a43e441a38352 0x6be0d484cc835b 0x36a0dfc1a91271 0x6a434640db8352)))))))) (q (q (q (q (q (q (q (w 0x8760d48d9483ab 0x22117c1a90c3d 0x6a41dd40098352 0xa9e0d484e684ef) (w 0x512021c1a90085 0x6a413f41458352 0x7a60d481e884ff 0x11fa0d4c1a90459)) (q (w 0x18424c80cb1522 0x11404083af129a 0x3392030c6b10e7a 0x5b468888af094e) (w 0xb46e7416d9592 0xb360c4822d95f6 0xcc449742d38ee2 0xb5e05281a085ab))) (q (q (w 0x22941c183811549 0x137405b42d980d6 0xbb61f580b685b7 0x59a178c03701c1) (w 0x1bfc4b083730d7e 0x1ec097816485e7 0xc7630e8b6e862b 0x1f9c09882c91565)) (q (w 0x15cc51842c987ea 0x1b440ba8d410872 0x156469985bf0e3a 0x22542d8842b058a) (w 0xb2616483f503fa 0x10ac2d881fd0589 0xc8e13a8abe858b 0x5c2192cb4b1101)))) (q (q (q (w 0x28c0d0408f811e 0xcae2348a028653 0xf2198c58502c5 0x1e5c057403d929e) (w 0x220219ec3a90782 0x22644338917028e 0x33640858d10867f 0xec21a0cd0d0dee)) (q (w 0x19ba1a1c8cf15a6 0x1f616c808300fa 0x42c1ca81751a89 0x20e11b83690682) (w 0x34c4123804b02c9 0x2d1c041803511b6 0xba406282bd1672 0x1b844e186af0766))) (q (q (w 0x19b42ac8341107a 0x23ec11b86ad0dda 0x42c48b8867105a 0x1d4201ac2d906d2) (w 0x68c046809303ea 0x14fc07480af1562 0x156435788670d62 0x236c15e86768107)) (q (w 0x8f403c82e905ca 0x96c53282610106 0x1bb41a0883d0dc2 0x245c433882d11f6) (w 0xb6401a83690216 0x20e2e880dc806b 0x36206ec4e50a95 0x1abc226831511b6))))) (q (q (q (q (w 0xb642ac87930b22 0x1aa43a08b08847b 0xbe61e082f88683 0xdc41b781e108d9) (w 0x2cfa1a8c6ff0d12 0x1bba1abc2d90c1a 0x19b44e18a311342 0x1a8c110435b85b2)) (q (w 0x151c6868d111022 0x23ec41689690a92 0x49c0bd81331132 0xb6447688810fae) (w 0x1574035806902e6 0xd764d2813e8267 0xc921afc9510975 0xc960138899069a))) (q (q (w 0x22641008d2305ed 0x3e409987f9004e 0x3cc39e40f9864a 0x1fe407c886711be) (w 0xd043c140f98266 0xc46188886705ef 0x23b2192c34102c5 0xd062c8806b0a36)) (q (w 0xd0426e80fb09ad 0x19d207cc0f903ea 0xb64001434185b2 0xd8e16c867a8007) (w 0x206a1b2c2d90cf9 0xb64385436d85b2 0xde616c866e86ef 0x1c421bec2d90ce5)))) (q (q (q (w 0xb6457b437f85b2 0xe0e16c8b9c8703 0x2b6a1c7c2d91681 0xb64671439185b2) (w 0xe5616c8ce68727 0x236a1cfc2d91a61 0xb6432343a185b2 0xe9616c876a8747)) (q (w 0x30a1d3c2d91599 0xb6420840c385b2 0xece16c8a2c8757 0x30c208cc2d90231) (w 0xb6411043b985b2 0xc6e16c831a8443 0x9721ddc2d90805 0xb6406f425d85b2))) (q (q (w 0xf0e16c8d6281bf 0x362091c2d90245 0xb6403040d985b2 0x1fe401a8afe80c3) (w 0x2e43a88109013e 0x209c0d18ab103ea 0xb6604f87508213 0xefa1b3c15f06cd)) (q (w 0xccc121432f865e 0x1bfc368816506e2 0xefe2ac8d330d5e 0x1f9c3ce8267022d) (w 0x6940ec411795fe 0x16461e8a58834b 0x21fc0a389128793 0x13221e7c865112e)))))) (q (q (q (q (q (w 0x72c58643d78862 0x11dc55e41cb8f12 0xf7e51b8afe87bb 0xf8613380770485) (w 0x1a1a1f3c1cf13ed 0x15c42f843eb8826 0xfb668686ef0ed2 0xfde0e780991775)) (q (w 0x100608382f10285 0xcda201c1130341 0x1cf2025c3350096 0x76a170c4bb05c2) (w 0xa1434543358346 0xad440b81c90c5e 0x207c12681ab0712 0x53c2c382130f02))) (q (q (w 0x6640fb803700d6 0x6541cd83870716 0x2a5401b8214829f 0x6541c38199029e) (w 0x1a410a414f80d2 0xabc40f41ab806e 0x2f9439f880900d6 0x6ac0ca838900da)) (q (w 0x7260ca889f00d2 0x69610981a5146d 0x53c0d582dd006e 0x29441118350842b) (w 0x203428d834d0f22 0x7dc10a885b004e 0x207c69988090dea 0x1ac034806d032a)))) (q (q (q (w 0xebc2b68558842b 0xfd401b88b48447 0x2c0c3f485310446 0x20242ac86af042a) (w 0x654035881f00d2 0x88e0a7874b0392 0x2bcc4248bed0fd1 0x1e040d2851b07ea)) (q (w 0x1c7410a8223006e 0x1a440485590e76 0x6540d5806b103e 0x53e00a814f0392) (w 0x2c7c16083d90b31 0x1bdc3a0837106e6 0x6960f28bdc832b 0x10d20d5c45901b1))) (q (q (w 0x156438e844b07d6 0x79614b85a08393 0x17d42f982250329 0x2d1c5688afe842b) (w 0x27c457f422384b2 0x223c098886c844b 0xf4c1bc80d8849b 0x140c48e84350042)) (q (w 0x1a6a06cc3150256 0x2c0c499808106fa 0x13a41b64285862a 0x1abc18a83a1047a) (w 0x1ac60342978ab2 0xcde1be870e856b 0x2260d180890459 0x87202fcd4300bd))))) (q (q (q (q (w 0x7be12a825703de 0x16210ec4dd0459 0x95e0d281cf04fe 0x2e4067c125019d) (w 0xe2e04c8afe86fb 0x50a1cdc67f06ed 0xa3457f40fb81f6 0xa3622785c88287)) (q (w 0x2c9422684a30705 0x172456289cb07d2 0x274446c834d0a36 0xfae68686f70e02) (w 0x6be26c81af09b5 0x102e2c8806b1b19 0x103639e8b5f0d75 0x1ac4758d8d0262))) (q (q (w 0x102c26e806910fe 0xa5a205c17b0fee 0x34343a0893513b6 0x10460798934881f) (w 0x2194208806910fd 0x23740bd87f7004e 0x152a205c8eb0816 0xe541d984c907a2)) (q (w 0xd941d944138a4a 0x102e035840a882f 0x1cf220cc0810721 0x784500441b8256) (w 0x3b4261837e83c3 0x1cec074813e86ff 0xa061408afe827f 0x18640e806111d1)))) (q (q (q (w 0xdc220ec3491435 0x112455643718692 0xc9609883248847 0x1564358872f07ad) (w 0xd9420943d78f26 0x1644280881d11ca 0x131c0658045134a 0x1cbc26480210e7a)) (q (w 0x1792010c6b10ab2 0xdb2065c44904b2 0x148c22687350e46 0x1e4c396871b0eb6) (w 0x104e376866d0b22 0x22ca0b5c16b15fd 0x21da212c8eb1b1a 0x2d1a055c7af0156))) (q (q (w 0x62c123436386c6 0x4643e14247831a 0x356c431880310aa 0xd9c0ed873d01e6) (w 0x109e0f78bdc8233 0x82a214c34d02d9 0xc840f3442d980e 0x2194214886683cf)) (q (w 0x215c431880310aa 0x10ce12d83508863 0x10d63c881fd1a66 0x35544814437869a) (w 0x73c0d284268873 0x1a1c2178508884f 0x3a40368426885f 0x1564357873d02ca))))))) (q (q (q (q (q (q (w 0x215445b82968877 0x26944ed8879110a 0x146c21742978ab2 0x11062ac86af02ca) (w 0x344299869d1545 0x2c2443c888510fe 0x4c409589db0a36 0x27a401b8441088f)) (q (w 0x114e2ac89a50e02 0xbfc43083930445 0x9242e688b715ba 0xd344d286ff1a12) (w 0x23c42ac8d330f22 0x20744728877111e 0x3a4360422388a6 0x5bc17f809088a7))) (q (q (w 0x24cc35589b9005e 0xbe098834d08a6 0x1112048c21d03b5 0xbc57f421d8e56) (w 0xe7c36e402f8476 0xaf41d342a5854a 0x1cf4372806f00e2 0x2922037cd110d62)) (q (w 0x11a405444538326 0xbc44540a9830e 0x117c5698d1088bf 0x88c4458873069a) (w 0x27c0f689f288bf 0x119e05d880908c7 0x11a419589c71011 0x9743a68b088657)))) (q (q (q (w 0x119c57f832b0f4a 0x8b41e0824f09ba 0xdc436880710f2 0x8040cb432b88be) (w 0x3a412c89cd00b2 0x73c37f82f306e6 0x11b618b8b0888cf 0xcae1958d0d0e82)) (q (w 0x2ec54a84630331 0x1b41ee8af488c7 0xf044df844507de 0x2ac40748aac87bb) (w 0x11d622481bf0172 0x8b426e813107ba 0x76a1eec32b08be 0xcac1ee8479856e))) (q (q (w 0xe1c54a80a88657 0x117c0af832b071a 0x36c21086008657 0x45412c8589037e) (w 0x24dc1b9863f09e2 0x2c243a687450dfe 0x21b444280d309ba 0x27a428d8af2822b)) (q (w 0xfbc0368b030d56 0x11d41e089bf088a 0x454098822d09ba 0xcac22f822d0782) (w 0x35f40f18678822b 0x24dc1ac8373125e 0x4ac31086ff0dc6 0x18f43a68745053a))))) (q (q (q (q (w 0xc5c236851b05ee 0x2214403887903b6 0xcac436885501a6 0x5a208ac11508f2) (w 0x21c41c4885b14aa 0x117c19581151112 0x6cc0368a30822b 0x118a0b4c587088a)) (q (w 0xeda14ec3c1049e 0x1c1c39180ed08fe 0x116c291836d06ae 0x17406e80d108ae) (w 0x76c47888e5103a 0x1d3437b86a9053a 0xbfc233836f0e62 0xfdc02180bb0f5e))) (q (q (w 0x21dc1a688a70ade 0x2bfa17bc8c5006e 0xdc47582f7086a 0x88c47282dd069a) (w 0x88e08a888f10ee 0x88c43083051a25 0x45443b888f11e2 0x88e21d8afe822b)) (q (w 0xbde0fe83fd018d 0x8f2111c0850445 0x267a11ec40f09d6 0x1174366432b869a) (w 0x8b418b435784ea 0x1b40aa436d89ba 0x139411681da82ab 0xf7640083b789ba)))) (q (q (q (w 0x229c69986ff0655 0x34c400432b91da 0x2221fbc36d110a 0x24d21fec2af00da) (w 0x88c433823d847a 0x23ec4168881119e 0x4545a9891711da 0x113c0ca85f4881f)) (q (w 0x109e2138afe832b 0x221421ac1310445 0x1c7406c445b91a6 0x156446b868712c2) (w 0x201c22782231a66 0xe7a06cc43510f2 0x67400f871305ee 0x1e4184830b0692))) (q (q (w 0x1b441d8890d04d2 0x10ec69988d915fe 0x2054439803f055e 0x57c22d80d9118e) (w 0x207a00fc2dd0ade 0x83408287af04ae 0x3040ed8aff16a2 0x235c28883e509ba)) (q (w 0x7c31688f1118a 0x306146840e803f 0x1cec46683f90771 0x7401b80eb14c2) (w 0x24d446c85590646 0x21cc40a88c7055e 0xb4440084eb09d2 0x234c42e834315a6)))))) (q (q (q (q (q (w 0x7c0af80c1007e 0x21da060c115081e 0x23c443083051a26 0x103c08a801f0182) (w 0x30617c822c803f 0xcea017c02f1101 0x87436c8a9f031a 0x139422484590872)) (q (w 0x34cc34488d901ba 0x366686877b0e82 0x2106c36d1589 0x1bbc0f08349068e) (w 0x267c4b38aef04d2 0x1b443448aff147a 0x244c699843b0dfe 0xb742b789031182))) (q (q (w 0x3b406c40018262 0x1b407481a303b6 0x24d4184830b0692 0x9a41df807f00f2) (w 0x10ec57f83b1121a 0xdc10681310002 0x7c16e8115005e 0x15842b185f08003)) (q (w 0x41958876805f 0x2640444001822a 0x3664e788008113 0x7c08a83f71101) (w 0x29408441e18002 0x2241928a1901d2 0x2bfc11683c109ba 0xc440ed4035806a)))) (q (q (q (w 0x400f8115006a 0xcd201ac1e10262 0x24d403680e901e6 0x4264358089855e) (w 0x3b41bb85350755 0x24d446c851708b2 0x200c43288b30a22 0xc14184830b10c6)) (q (w 0x104406c421d8262 0x4241fe81db043a 0xdc000801f006a 0x29416c403583c2) (w 0x1ebc04c81a2814b 0xc8c57f80e91ab6 0x218418289050066 0xd443b88f111da))) (q (q (w 0x608a801f0002 0xb7401884b50ef9 0x7e436888f0ade 0x222c00f823d10ad) (w 0x21b444788911016 0x108a00fc001113a 0x1b40d1844501d2 0x137409c88970386)) (q (w 0x15bc11683c10182 0x22ca019c03105ba 0xde4448815d0356 0x24d403f807901da) (w 0xc401981db055e 0x21b4126888f1016 0x7c08a80011132 0xcc04488568067))))) (q (q (q (q (w 0x4447886d003e 0x112c29285488003 0x1c7426e8074803f 0x34cc2ac879312c2) (w 0xd63b481948067 0x1d041c8801f0765 0xf5c686873d0102 0xdc401a40898d62)) (q (w 0xf4439a40358dee 0x2ce45a387230726 0x1734184872f0a46 0x14446848b7d0f22) (w 0x552060c4e5069a 0xbfc55f40d98892 0x226079808881db 0xca084ca9515fd))) (q (q (w 0x158c55d403388a2 0x13a418d41158ac2 0x4e600f88b706ee 0x59a000c06b0001) (w 0x7f41a8415581de 0x2d54416415d84b6 0x106439e418b8316 0x3ac1b241958d62)) (q (w 0x10ca0d5c19501de 0x368c0f0c791069a 0x876699888111f6 0x17ea111c09904ed) (w 0x76a085c10b060a 0x100c02b423d8a22 0xe94472867684af 0x1ec0b242778262)))) (q (q (q (w 0x1cec0988440851b 0x17542dd42d18ab2 0xae457f41fb83f6 0xb6655c83948573) (w 0x261217bc9b700ad 0x6fc22241b98372 0xc1604582fa85f3 0x2fc417d819b03dd)) (q (w 0x1772089c113039a 0xd94394431185fe 0x2ec57f432388fa 0x2e0c06282188177) (w 0x1bdc0b783391702 0xd3435586a91372 0x641b242198262 0x2b12192c0570272))) (q (q (w 0xbde17b832b89ba 0xd3a188c3111a21 0x1e4412c80570182 0x4bc0e083a68183) (w 0x34c3c18cd7125e 0x443e887710aa 0xcee3a08446866b 0xfa1a1c8771a1a)) (q (w 0x22140af834305ee 0x147c191434390ee 0xfd423980c70a16 0x59400e873b00f6) (w 0xc8e39e85590d5e 0xd0c19182f710e5 0x201c442887710fe 0xbde25e80370002))))))))) (q (q (q (q (q (q (q (q (w 0xc1400c836315fd 0xbfc184810500ae 0x207447287911a22 0x4c4096812911e2) (w 0xbdc1a68311069a 0x11b443b40198002 0xc16686874105ef 0x4a409687410649)) (q (w 0x4c468688e5103a 0x4a4060803e8253 0x4c4478881d11ca 0xc141a6831102be) (w 0x66000801903b6 0x3061838b1d05cd 0xe841d381b90ced 0x4bc09580c101de))) (q (q (w 0x2b1426e840c8183 0xd6406081298a36 0x21540698add0492 0x201c442887d10ee) (w 0x1bdc37686e110f2 0x600c80011a1a 0x3061cb813102a1 0x741dc828510c1)) (q (w 0xb840c780c5008e 0x12ec41f816506f6 0x2e0406082710e7a 0x1abc25e8001069a) (w 0x343437b83cf0ab2 0xcd2000c019006e 0x2182069c88515ba 0x3043c1812b856e)))) (q (q (q (w 0x1b8400081db01a6 0x156437686f70d5e 0x603580191a1a 0x662b285630ccd) (w 0x10ba060c2d50f05 0x222c15785590e76 0x2fc08e879481a7 0xf8c35d411d8a36)) (q (w 0x146c15b84eb09d2 0x236449a8891144e 0x21b4126889d111e 0x512000c06b0002) (w 0xc9c3244135826a 0x7ac55b4145823e 0x514153832d1a0a 0x8c42cf813509ee))) (q (q (w 0x4d600080370b3a 0x269448f80750179 0x1bdc37e86a90e2e 0x9640d4837315fe) (w 0x356417f815f04fa 0x1d40f5852c80eb 0x4d4224859d15d2 0xac443f40758002)) (q (w 0x2e0c3d2887710e6 0x1d3423786ff04b2 0x13745c7893d0202 0x4d422480b100ea) (w 0x1d60008037156a 0xa9c08f80ed0c91 0x8c42f281e504b2 0x2c603a80010b3a))))) (q (q (q (q (w 0x192411a82ff059d 0x1d405881d5024a 0x42ce8ab5006e 0x1b4412380c280eb) (w 0x2f613983728163 0xfaa061c2f510e5 0x8cc10540ed8262 0x18b406180ed119e)) (q (w 0x2f618180bc81db 0x1722040c08102a9 0x10a447540ed81da 0x43188037026b) (w 0x21dc47688e5103a 0x1d603a80ed028b 0x86c2e782930c05 0x113426e83810f4a))) (q (q (w 0x18c3c284490896 0x146c68685c9158a 0x18e318887910e6 0xd72076c0f703b5) (w 0xadc076415181d2 0x2031c00100c6 0x150c1bf40ed81ee 0x137c00f80b706ee)) (q (w 0x1e1438e84dd09c6 0x156420986f70e82 0x76c03083af1a1a 0x207447288c501da) (w 0x1d4031887711d2 0x54405f40638002 0x2cc205bc44f07b6 0x203c5648b810b12)))) (q (q (q (w 0x30c2e440ed869a 0x164c09f8cc681ef 0x2dc098815f121e 0x3dc098834d0a36) (w 0x24cc29d816e816f 0x1bfc4b086891702 0xa243c5827304de 0x8cc1a68d7f14ce)) (q (w 0x2dc46688cf118e 0x18c01b80f705ba 0x180a031c063028a 0x356c03040b7801a) (w 0x3de07b887680c3 0x12f45628d011549 0x3cc1d984c8827f 0x1c9409f81db075e))) (q (q (w 0xc54040800306ca 0x1abc39780c713b6 0x34342ac83f50e82 0x21f4439885510fe) (w 0x4a2001c879100e 0x11e400180c78262 0x85c0ac413f8006 0x13dc14880d504ee)) (q (w 0xbfc17083030602 0x1bdc40e834d1702 0x156435780811a1a 0x1840ed40d5918a) (w 0x21dc462886101aa 0x31c07b4061827e 0x18407b847900c2 0x239409a88ec818f)))))) (q (q (q (q (q (w 0x18407b80c7103a 0x1d40008631006e 0x1642031c06b00c6 0x34343c286f705b6) (w 0x31e30e89d280eb 0x34343b48215115d 0x644425882881ab 0x60c3d74135831a)) (q (w 0x220209fc933052a 0xa3c13e80c30106 0x1e940a085a5145e 0xdc20582b109ee) (w 0x20e43b88730a36 0x1abc19780ad027d 0x61402f41418ab2 0x1cec26b84770066))) (q (q (w 0x141a019c0e90ab2 0xcc23b88c50a36 0x50407484f709ae 0xce04185590e76) (w 0x20420d89db082d 0x21e4403887707ae 0xfc02287410d5e 0x1cf468685590282)) (q (w 0xcc0ed80f30d62 0x1d0409c403382be 0x239440e8d0d032a 0x24d447888c5126a) (w 0xcec39e405f8066 0x21dc43980371a1a 0xa3202fc03300be 0x239409c81ab0722)))) (q (q (q (w 0x1d0416888f1103a 0x3bc2ac86af1a1a 0x231401f81288103 0x17c019815f0102) (w 0x21dc14b88728103 0x9c02f8081100e 0xf5c462405f8066 0x21ca02ec93500ba)) (q (w 0x3cc02e831707ae 0xce019805f03b6 0x218442e82d110a9 0xce03580270066) (w 0x1e4a02ec19908a5 0x17e19e86b101e2 0x76c040c4f70459 0x13bc2b3408381e6))) (q (q (w 0x3c61c4856f045a 0x1ac013812b10a9 0x2ecc02e412b83b6 0x70c1f78aff0d1e) (w 0x1b423b81f5157a 0x68c558886110ca 0x4ac1e0806b006e 0x216c019856f01d2)) (q (w 0xe5a02ec02710aa 0x17439e812b80d6 0x49457c405d804e 0x9c272805e8273) (w 0x1740a0c0f30066 0x3cc035893511e2 0x76a0a2c05d03b6 0x514442805d0282))))) (q (q (q (q (w 0x2f6432f8afe8283 0x16c157881f05ae 0x26fc03681f507de 0x11240d18ab10816) (w 0x1e4c3b080e9006e 0x174013870100be 0x50411684dd00d6 0xcac116405b8066)) (q (w 0x1ac43b80330282 0x6041b3405b80b6 0x76c079873d0283 0x16c040806b00ba) (w 0xb1c1c140338066 0x17655a82d280b7 0x11a457387ff1065 0x51647980de8103))) (q (q (w 0x546132825f0745 0x55615b812903b5 0x9c035839710c2 0x207447280de82b3) (w 0x15da06fc13116a6 0x5140a885610abe 0x1bbc0c786ed0eb2 0x4a4476414583fa)) (q (w 0xb8c03c814502a3 0x1c9c0b281db01de 0x1abc06f87830e7a 0x102c01981590ab2) (w 0xe0206fc06b15fe 0xfec2de414588aa 0x127434383db0666 0x1e143a08715072a)))) (q (q (q (w 0x239438087611a1a 0x1c409f41838ba2 0x60c1c880ef0d62 0x2d4c40e85d11572) (w 0x4c4096806b1282 0x1abc68687690816 0x4fe01981590ab2 0x21a0c1c12911d1)) (q (w 0x1a4c1ca83db1632 0x16f2043c34106ca 0x23940438049008e 0x1d042e881291572) (w 0x1c043b08d0d0ed2 0x11e2ac86af02ca 0x3ac11b840b026a 0x60c0a8873d01de))) (q (q (w 0x4fc3c181db00d6 0x5642ac86af01be 0x502043c0370066 0x191448d40df80d6) (w 0x2f0c61589e71826 0x3441f85ff068a 0x1b4129825503ee 0x1abc079816503b6)) (q (w 0xa2c01385590e7a 0x4fe04380df0066 0x4620a0c0270255 0x1ac43081290302) (w 0x46609f8141004e 0xae23480990055 0x58403585d911d1 0x26403589288133))))))) (q (q (q (q (q (q (w 0x156435781fd0262 0x249a09fcaff0066 0x96413c83a9170e 0x1b437781af0342) (w 0x1ecc3d580e903b6 0x1cf43c1816505c6 0x4fc39380851582 0x1d642ac86af03fa)) (q (w 0x4fe57f80330dda 0x252c0af806b007d 0x4c404c85590d5e 0x190201fc03303fa) (w 0xfc2348ae70b9e 0xcc0fe81310132 0xea40d7403f8532 0x4a447488c50af2))) (q (q (w 0x1b4c10f827b03c6 0x1e41d086ef00d6 0xb8c07481db00da 0x1cf43c18165031e) (w 0xfc393808506f6 0x1abc3ac813f015a 0x179c1b485590dda 0xfe57f81fd0066)) (q (w 0xa940b240858282 0x1cf435780c5057a 0x2662ac872706f6 0x2bfc01f8803010a) (w 0x21c013840b0232 0x1ac462682ea807f 0xfa042c6ed0dc2 0x1ac023403f806e)))) (q (q (q (w 0x1e0c07780eb03b6 0x201c11b80df0e7a 0x1abc43f885510fa 0x220401980270ab2) (w 0xcdc1da4047807e 0x15e407980ef01d6 0x17442e48ab90bda 0x201c0b0812f1186)) (q (w 0x1d64686876910fe 0x21dc43e81bd0dda 0xcc013885500d6 0x3dc2158129007e) (w 0x3cc0ed806b10ee 0x11c57f802710aa 0xe9a043c03f1102 0x1fc03c80ad8576))) (q (q (w 0x1cf435882eb05d2 0x2bfc0de808700f3 0x1b8442a887d008e 0xfc01980270dda) (w 0x15e41d480da808f 0x180c08085890842 0x21e0df854d0c0a 0xe035800310ed)) (q (w 0x96414c86a51585 0xcc0138d330da2 0x1ac13c8086818b 0x3a4079800303b6) (w 0x6f4376875910e2 0xcc43e802710aa 0x1e401f8047018a 0x1b8442a887d037a))))) (q (q (q (q (w 0xcc013803f0dda 0x6fc0d984be80f3 0x76c0358279010e 0x21c407480f30006) (w 0x1bb43ac885510fa 0xa2c0198027007e 0xce023807915fe 0x1c4043c0ad05d1)) (q (w 0x61412a87a50366 0x1ac4042806d008a 0x2bfc14580330e7a 0x1bb4370885500f2) (w 0x9e0238027007e 0x6f403f808705d5 0xdc0134033808a 0x59402687a0804f))) (q (q (w 0xcc0b3403f80f6 0xce4b086e302c6 0x242023c20d10ed 0x15644d2859101a2) (w 0x1e9447a8880809b 0x9ac02a407190ee 0xebc08a831880f3 0x138c26f844f07b6)) (q (w 0x1fe27288d680f7 0x1e643b80790f49 0x24c2042c5d117d1 0x1e1429383531082) (w 0xacc62240879a1a 0x102c0c087bd0123 0x1a242ac873b0fca 0xdc68687851a66)))) (q (q (q (w 0x2cb2013c17b004e 0x1e943e2887308a2 0x3160e68afe815b 0x2bfa050c0a115fd) (w 0x73c57f40db850e 0x26e04d8afe81bf 0x2bfa04fc09f15fd 0x82457f40a7814e)) (q (w 0x45611b8a9281ef 0x2bfa08ccbe315fd 0x2f9457f412f967a 0x5065ff8afe827f) (w 0x2bfa0a8ca5b15fd 0x2d457f405980b2 0x5664f28afe816b 0x2bfa0b0cc6f15fd))) (q (q (w 0x155c57f416393e6 0x59e1868afe82cb 0x2bfa0bdc2370909 0xf1c57f4181838e) (w 0x6162598afe8307 0x2bfa0c8c9cd15fd 0x8bc57f419592d6 0x68e6598afe8343)) (q (w 0x2bfa0d7c2370811 0x14f457f40fd81fa 0x6e62d78afe8367 0x2bfa021c04315fd) (w 0x22c57f40238046 0x6a60d48afe8117 0x2bfa0e1c27f15fd 0x74457f41b7836e)))))) (q (q (q (q (q (w 0x25604a8afe838f 0x2bfa09ec13d15fd 0x1af457f41cd97a6 0x7461798afe839f) (w 0x45a0f1c29b15fd 0xf2457f4117846e 0x7d61f38afe83cb 0x2bfa0f3c1e715fd)) (q (w 0x69457f41ef83de 0x2a611b80a8834b 0x2bfa015c02b15fd 0xa7457f40a5814a) (w 0x8361118afe8413 0x53a089c11315fd 0x402008c00b0022 0x2094622414f8b4e))) (q (q (w 0x85e03588a6842b 0x1e9a10dc1790f49 0x29a444788f502f2 0x88e0358a26843f) (w 0x24c4117c1730fb5 0x214c11d88ec846f 0x223c12681288477 0x21e0438136848f)) (q (w 0x1bdc28d82db1589 0xbb209bcd0d0f0a 0x1bac4d286f70f0a 0x53c32742538de2) (w 0xaa0a7c19f0272 0x55c24a402b8286 0x2243f3419f83a6 0x34a044c80b1116)))) (q (q (q (w 0x1f9c447824d0a36 0x5e405640d3804e 0x43c3d340ad82e6 0x74e0b981790296) (w 0x227444c807f1115 0x95642988ce80ff 0x1b1201ec0270079 0xf4c1ff426b8a36)) (q (w 0x6aa139c71506ee 0x1c746998961007e 0xe2c3d3403f8ab2 0x223c05f811d08ba) (w 0xb641ed40bf9132 0x1f9c44b85d1007e 0x202c44a88991116 0x6ae68687690e82))) (q (q (w 0xef20c5c18d0315 0x63644c87a708ba 0x1f9413bc3570435 0x9c4368001110a) (w 0x128c311427b9a1a 0xa1627d859104ff 0x11643c983d9101d 0x22ac3bb82850786)) (q (w 0x9ec318816d06aa 0x9c4368879100e 0x21b468686f7017a 0xdc43f8881004e) (w 0x9ee0138062817b 0x2e0210fc21f0fcd 0xb7468686f70216 0x87c01380bd006e))))) (q (q (q (q (w 0x343437b8741067e 0x42e013800105ba 0x87e013806b048d 0x2bc079806b017d) (w 0xb740af81ab043e 0x9c01b8891017a 0x223c0ba85f88357 0x6ac01387e714d2)) (q (w 0x1d043c280850f8e 0x225c44c80bd1a1a 0x2fa0d5c027006e 0x42c05e80270106) (w 0xdda041c06b0356 0x7c01f852307b2 0x222c46b83db1642 0x224440580bd0106))) (q (q (w 0x1da43a088971132 0x7e01380371a1a 0x1f1c00f81730fcd 0x2f46868785010a) (w 0x9c01b88971132 0x13e40f880e2803f 0xfe10681250a52 0x1adc1c987730509)) (q (w 0x1194132825f033a 0x1da434483ed1572 0x22546868d331096 0x2244405810b0c62) (w 0x7c0fe88990ba2 0x9c01b8897017a 0x1dcc12582848107 0x1a242a884650e1a)))) (q (q (q (w 0x15bc0fe8d331096 0x42c31880bd0106 0x9c01b88971132 0xeb42bc401f803e) (w 0xf2c2f489070382 0x10a429182030246 0x4d4105826f0b96 0x1bb43ac8d330d12)) (q (w 0x1e141a680190f22 0x1bdc5c083030602 0x1ac5a940839a1a 0xb840968083017f) (w 0x18c405e834d1702 0x343437b801f0216 0xb7c4d840e3806e 0x12c2f48755120e))) (q (q (w 0x20c2e58b9b0852 0x1d646998689026a 0xd3400c87910dda 0x1bdc5c083010f0a) (w 0x128c6c4404b9a1a 0x19a413683d508ae 0x2c9c3db8931165a 0x1e140b981790fae)) (q (w 0xc0c1808791069a 0x1fe468686f71702 0x42c318801f0096 0x12e0718037017a) (w 0x1e4c01f82731afd 0x22d46c687d50f6a 0x148c28d85250bd6 0x172c5cd84290a4e)))))))) (q (q (q (q (q (q (w 0x18c409a820b038a 0x642ac871d0f22 0xfe1a68d0d0f0a 0xd3468880bf05c1) (w 0x1272041c01f017a 0x1f5c593806b0566 0x1e1404187f902e6 0x1cec69986891a1a)) (q (w 0xc0401f890f0ab2 0x42c025834d1a22 0xfe01b80bd003e 0x1fe2025c2b518b5) (w 0x214c05e408382f2 0x20a05fc03f003e 0xa8415182df06b6 0x23ec41687bf1a22))) (q (q (w 0x368c23d8a65069a 0x7c05e80bf121e 0x52200fc037007e 0x1f9c44b803f82e6) (w 0x29c0e681588107 0x2fe0ba87a4817b 0x23c203ec07d1461 0xb7c03e40e380d6)) (q (w 0x22bc38c8b390546 0x1f61808d330da2 0x42e0fc825b12c5 0x32e3c980cb157d) (w 0x67443b838f0251 0x3bc05781dd00d6 0xb74372892f05ca 0x21e44038d330dc6)))) (q (q (q (w 0xdbc1ac8355157e 0x9c4368d0d0dee 0x1bc075867881df 0x1be68686f71772) (w 0x1bc3d2802b0005 0xdbc1aa835901de 0xdc68686f705ba 0x9c4368879100e)) (q (w 0xa044a2406f803e 0xe64079802081d7 0xa444e984dd015e 0x5ac0758a2f023e) (w 0x53c09c82dd037e 0x7c03782ff10e2 0x182010c0270002 0xb74000802100d6))) (q (q (w 0x9c4368037003e 0x1860b981768043 0x343437b88850492 0x652037c02710da) (w 0x28ba05bc16b016e 0x5ac05b82810522 0x1724562844909ba 0x1f94037806b10ee)) (q (w 0x8600f82dd0042 0x9e427b82910af5 0xc0798ced015e 0x97401987a501d2) (w 0x34cc00f82dd0002 0x21c443c8807006e 0x8443e802710da 0x1e940ba81768007))))) (q (q (q (q (w 0x21b44428a4b0492 0x98458d4033804e 0x2afc17282e906aa 0x1b8c68686f706de) (w 0x25c3ab40ef9a66 0x14bc43b409795ce 0x1374325861d00d6 0x75404b88730636)) (q (w 0x22bc12c82670f4a 0xc04181867f0e82 0xbfc438814f0272 0x34cc368810b01de) (w 0x21b443e81bd10fe 0x7c4038879004e 0x8400187e50066 0x25e01b8d0d0dee))) (q (q (w 0x110c1d48b870bdd 0x2fa094c1bf05f2 0x1b4094887300ee 0x25c0bb836b1586) (w 0xc3f280330272 0x343437b801f05ba 0xbfc43886ed0eb2 0x42c43c81bd01de)) (q (w 0x21f469986d10042 0xdc43f802710da 0xadc5354003900e 0x9c3f3821f015e) (w 0x1302010c00305ba 0xce16e80270002 0x108433380c70799 0xe7423086030b9e)))) (q (q (q (w 0x34343c28097829e 0x7c013806305fe 0x2e041a6879104b2 0x85c0018d0d0dee) (w 0xd345c082e10262 0x840198d0d0dee 0x4dc62240bf8006 0x8401980bf018f)) (q (w 0x1e1401f40218006 0x1cec69986891a1a 0x225c01080030ab2 0x38a01fc027006e) (w 0x1adc3b9827f0a5e 0x5e411b87bb04da 0x2e0441a83010606 0xd3400c81470f22))) (q (q (w 0x2fe68687850dee 0x38e01f80210006 0x14dc03ac23300e9 0x25740a8806d01f6) (w 0x25c07e81d9039e 0x1e1403585590e3a 0x343437b8b8105fe 0x48400880b70892)) (q (w 0x30040ca81f7107e 0x964010801f01c6 0xd3401b82dd0f22 0x25a008c03f0006) (w 0x4dc0434097916a 0x2ce4518869f008a 0x1c640c782a305be 0x34cc368809706f6)))))) (q (q (q (q (w 0x9643c2834d0032 0x2e0418082ff0f22 0x23aa022cd0d0dee 0x1f403a4087826e) (w 0x1140438719031e 0xd3400c8b8100d6 0x1e1437b801f01c6 0x4400180371a1a)) (q (w 0xe01f802102be 0x1e14000808310d9 0x156439d8d330d12 0x4601b80271a1a) (w 0x9c00080330fc9 0xce008806f0043 0x4401980bf0041 0x1e4c69386668023))) (q (q (w 0x17944cc84490b9e 0x88a010cd0d0f0a 0x8601081a909ba 0x2540358143034d) (w 0xc008805d04fa 0x3562019c027003e 0x30402f82ff09ba 0x5cc3f3808901e6)) (q (w 0x840bb8033015e 0x2244001801105ba 0x21b469986e312c2 0x1a1a010c027003e) (w 0x6d40dd81230cc6 0x9644bc82410092 0x173c57e89990892 0x153c0fd8c050b7e)))) (q (q (q (w 0x1d84010817b03fa 0x34cc38086d10d12 0x9c4368891112e 0xc01b801f05ba) (w 0x2ee41e140218022 0x1e942e7866509c6 0x8d44cc861d015e 0x137412c8ae904fa)) (q (w 0xb740658d11157e 0x840088003003e 0xdc68687850dee 0x28ba019c879100e) (w 0x266c0f4828101b6 0x34145c78125023e 0xdc01982ff1ab2 0x7c00180110b3a))) (q (q (w 0x1bdc5c08020807f 0x1e42022c03f1a1a 0x494080846f04b2 0xbfc6ac8d05171e) (w 0xdc01f80450093 0x7c2f380110d16 0x341201fc0210006 0x5ec01982ff03d6)) (w 0xb74001801f007e 0x19c0370022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,15436562487),(4,98967590600871),(6,1941675),(7,98967590600843),(8,16644522039),(9,98967590600851),(11,657604719695413264),(12,25502195772),(13,370243832365260900545653935147338757709838),(15,16107651127),(16,12482773047),(17,69822255308809562912833566),(18,3357640723525651529754),(19,1581242),(20,136903090692231),(21,1085481321864765486),(22,14161666199),(23,202317723639856),(24,127005874454574),(25,12482723895),(26,8356649896469834601656662903619618),(27,235),(28,7896138809285666750528),(29,594277112915074881002636967952),(30,8855419042364537307166),(33,1085494516138827822),(35,9150625511934520672314),(36,616566985978867822974523105337),(37,5829680092879285354526),(38,1040445325859299420),(39,8043645193032022056987),(40,927828394523099279),(41,104581233963612967367802962),(42,508965587872251921),(43,126456119214201),(44,96768164454446),(45,4427745545031283966013),(46,1121528813870309583),(48,105565599817789),(49,927847088837369887),(50,9150621008333282427014),(51,1117024664419754118),(52,187),(53,219),(56,12987588811661344112698),(57,9150670554527931367533),(60,65893320006373185904132143),(61,61151628041264717849776154984189714511),(63,9150666037733089796160),(64,72846414689906435355443345),(66,1711429987988889629),(67,9187532510874042900539),(69,100616522113070),(71,716157013214765191),(72,940939013525552580205501202461),(76,32340942633712248833695770),(77,87420772114478),(79,113809051181102),(80,87420772081710),(82,8855369480777396781102),(83,113810124955694),(84,1085481322737287215),(85,8043618164840476655681),(86,113262181212218),(88,130869909614858717284786190),(89,9187564044875044675765),(90,932325396811464734),(92,14430150867),(93,8634008573885799260206),(94,70729798237263123302236206),(97,1080977172749492282),(98,100616522227758),(99,1121483172996407326),(103,1121522765348356274),(104,193522167414871),(105,8043708259925787934779),(106,297139765346391501691985199138),(107,824256598410469415),(108,941330943107653658),(110,193522167373904),(111,127005875298350),(112,1053960524197716115),(114,1657386792460492817),(115,981897978934591576),(117,75264524556531677361709102),(118,792356888744416792031225454651),(120,9187518998432672448654),(122,1945599024791339022),(123,95119232557102),(124,131951261253658),(128,116561924391106),(132,1040455772025577518),(135,927847082529128465),(137,968374534729162798),(138,8486326530504804843567),(139,6125867114276492267946252133711886),(140,7157994304219489812526),(141,1035945575932190859),(142,7637591607694579720214),(146,16712114389),(149,837769589873172507),(151,9150670557827942424622),(153,16107430000),(155,136895305097275),(157,9150301219222755262584),(158,716158662482157614),(159,113812541005870),(160,8892141388778313203742),(162,7707612789153202603609672972378184),(165,105563586011200),(166,981886983817855034),(169,1017930627868450997),(170,837719562429653018),(171,981886983818403975),(172,932332544376094766),(173,96721149956651034312310814),(174,8782548307775124202291716688322607),(176,58639691477374792870477870),(177,1040432130646196270),(178,4746653365566915461923491409870894),(179,1085468126852767790),(180,6125859696912937899834266526113839),(181,1121528812326428718),(182,36271944034539673672450082),(183,11584965141593776865311),(187,105565599793213),(190,75264524655613069059784898),(192,1121523315976249390),(193,1040455773166034990),(194,1085462628623540270),(195,13960339651),(196,1121515618656944322),(197,1360219033223684131),(198,111230030706471565131251759),(200,1040432131183132718),(201,873790146729820294),(203,873796743799586950),(204,124804368777350),(205,12282405043),(207,65894131946879341313622151),(208,70729023460508926341382190),(209,1040432681274720302),(210,1040432131384459310),(214,98968060395688),(215,7674777888648294653999),(216,11584848044703789326362),(217,579425459663898571157533876270),(219,932341891499909166),(220,579424551788757579237524848686),(223,1085484072456282306),(225,810745249437671470),(227,5801308951070280178505419569807406),(228,5302231054),(229,8634098661821265633415),(232,130872344585080844925001750),(233,113262583865408),(235,4169432583403486060591),(237,14362820694),(239,1859763),(240,130869909614864765068632106),(241,1040432129908039726),(242,596757828438624641545248268334),(243,1121523313090486318),(246,8634058125027579355278),(247,833264898251276334),(249,14295916691),(250,9187564043223428407342),(256,12282388627),(258,1121528813870317781),(259,101167351980179),(260,579425761895389517356815802414),(261,62128581517371),(263,7158160946752088260742),(264,292766414526455825),(265,1053944578930204810),(266,3204885660726802241957493167341582),(268,710607809052898831351599587351),(269,102265252167696),(270,72544183090835354257113135),(272,386577386038335467288713041540026365878298),(274,1044962120432017454),(275,16174932169),(276,14429905077),(277,1072111387911765729568161652753),(278,127008090284239),(279,136350113136668),(280,1121528813870252205),(284,74962293200719307437859016),(285,8855418975837439254559),(286,117660227412048),(287,1121520566660423861),(293,12885663808),(294,8043645209524696244251),(295,1040449725315604627),(296,120411020517526),(297,11622570213327875088443),(298,8855364939789139140655),(299,8486470661638013960313),(305,62129386946608),(309,9187564043217253441595),(312,55010072688463814745866257),(315,124526222325241093737160762),(317,113262180442143),(320,132503030833198),(321,100616455315603),(324,486439341653450800),(329,8892168412026620747834),(340,1080977173152145472),(341,1085481323139809415),(342,7932816104309470052406),(343,50031738740750),(347,50033618018335),(348,70730646882077102843043886),(353,409871550918385712),(354,475416127140564098874016751663),(356,569510450458629531428922548271),(357,100615448510494),(358,9187518998432672481474),(376,118211393020051),(379,12987624840460242468922),(398,136897050124345),(404,968387730009669767),(408,2213875024314985824278),(424,1072086299564976661791110430762),(431,6752183903911110189082),(432,3984911084076289835034),(442,8634004010904221769771),(445,481918149437284378),(446,1121522765482598578),(450,1441218405574451217),(452,13893132430),(453,113809185431598),(459,8043618185727237677083),(461,247613398103517349159771635746),(472,62126769504303),(473,1837523629521952844),(475,1040445325859299417),(476,193132550029904561722414415878),(477,3689641574558494613521),(482,8523413693231168536710),(493,193521630543951),(494,69823103872527409321877560),(495,8633913987295756763182),(496,11142189240628413808657),(498,544997682688041007),(500,544986138554146876),(504,35737886384145),(505,12987624833859280044119),(512,1035946124077424787),(513,968387731620216967),(515,1058466322915647623),(526,27586980878749665626088987342541916282733447168034),(527,409863304178384925),(530,8634058069494792151071),(531,1040432129304018990),(532,36271944034539673672441890),(534,8043492047005258571806),(536,72544183117897641803841590),(537,8782530966036288813392776984387626),(539,3948053627474668863535),(543,1121528813870399654),(565,1116980126815584272),(567,1121528813870227632),(568,57491484122092335728539755907505143818),(572,963872580946059295),(586,932332544376094855),(637,63779258589276),(639,118761685377159),(643,12765561280206010277919),(648,8120885328),(649,8486466158589753491595),(661,1049465171377447046),(663,7785373756),(664,107214665932886),(668,9187564032778806075537),(672,936862532618076299),(675,23623073880),(678,8634058129426230091926),(684,428),(712,753752),(736,864778549360853020),(740,745552),(749,1712219),(752,4169374020662122913806),(759,1085496168627699915),(773,13577348635934461386769),(776,134704335896755),(779,136903627563186),(796,104580127104908851625443387),(824,8486466158039661658246),(834,3481969),(835,753744),(836,3547451),(837,136904701403248),(843,1441187618846269457),(844,3514641),(851,3514653),(868,2398346971951317467150),(869,927828394320977935),(872,3547439),(876,30225137972940911122120722),(879,414379548592275504),(884,3350841),(885,3383611),(890,80273610948709),(896,416),(910,3514703),(915,481917599077490714),(919,3514711),(925,3514715),(927,711649014735487006),(936,1080944184179867760),(943,1085481323139948679),(944,3416427),(958,12885770304),(960,1053922586415644778),(964,15705358563),(968,4362559536),(969,720976),(980,113260167405646),(984,9150512881256066572303),(991,35738087735338),(1007,1441187618846343197),(1028,837749804301860922),(1030,864771402066083904),(1032,35738087718941),(1039,981864992377716826),(1040,1080969473349263407),(1042,264946674421302480245042307086),(1057,544997684231667760),(1059,522467588916609072),(1063,940939005888303287318314573850),(1065,62126769528879),(1111,4362567728),(1112,6107562013),(1131,7584022607),(1158,62126769537071),(1173,1630427866859126826),(1181,3383599),(1191,1080950781651853342),(1212,11142315338119512449038),(1227,292766414593671194),(1234,3514721),(1241,3383643),(1244,3416379),(1247,1040449725382910154),(1256,3416445),(1260,226506979254320),(1263,1040445877024710791),(1268,3416411),(1278,15503745190),(1294,130872972157190267312922638),(1296,1540340479873966102),(1299,119859653050432),(1303,837768498281513018),(1313,409875948964896816),(1320,59379802447931),(1330,1080943079768596527),(1331,1711429987989159996),(1333,12885639232),(1343,8634058125027579117706),(1348,9150620994039631102016),(1364,131955220938833),(1369,190221619118106),(1370,136905372786883),(1372,1657386792527913033),(1378,745560),(1388,114363102478471),(1392,199018785882147),(1394,114363102478351),(1395,1085497266461343889),(1400,1080992019110232231),(1409,1288079525166702606),(1430,655389),(1431,118761685827767),(1449,8855419042361449373723),(1450,11142342363015744405542),(1472,175926223003704),(1473,175926223003696),(1478,12214681654),(1496,12214550582),(1524,208914457518109),(1527,7932924197847889428614),(1529,968383331963191431),(1530,14631010397),(1539,119857371389982),(1553,6752183951195412414550),(1555,15771877406),(1559,4746653365566915461945481910894726),(1563,1080977172481056822),(1628,10604068894),(1632,1121521114201645228),(1638,8633913996085943459883),(1642,1085495067438088337),(1644,1441214007528095791),(1658,8523413693231168536719),(1670,413),(1672,4362567736),(1673,4362559544),(1689,432),(1694,96723215973965195295293487),(1696,7600923328665922953231),(1697,119856431865872),(1734,128657491050589),(1742,9150639005135377129515),(1745,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a2c01980491a25 0xc00f80210bce 0x812001c0370022 0x1a2c0df801189f2) (w 0x64c21f401f8bce 0x10b43f240218332 0xce01387f90fce 0x219c430851b0415)) (q (w 0xc013885710aa 0x1f8c15c87fc807f 0x11601380010006 0x19a01fc06b007d) (w 0x12601b803f0176 0xf744a782ff0045 0x1ac10481db0a22 0x1f8c3fc87fd0fce))) (q (q (w 0x9c0008049006e 0x2b1443040238006 0x17e43583b700d6 0x109a037c0030092) (w 0x8c053806f01fe 0x9340aa40238092 0x126013886d111e 0xe2c15780ab11d9)) (q (w 0x3634105406f80da 0x3342834075921e 0x1a244d983b902de 0x1e2c3c281ff003a) (w 0x86453383611606 0xe5c08e851b04e2 0x219403585d110c2 0x218c401842b006e)))) (q (q (q (w 0x21541a687e310ce 0x76001802710ae 0x9d422e82c31761 0x219c00e838b0f46) (w 0xc013885710aa 0x2b1455c8144803b 0x21dc2e8851b0b92 0x21e443f888110fa)) (q (w 0x1f668687850ed2 0x9640e180550f49 0x2260db81a08107 0x21fc440808310ed) (w 0x2bc4308864c8107 0x41427b82fb09ae 0x223a04ac6170642 0x15644b87a700aa))) (q (q (w 0x25e47580e50f5d 0x299c20a83d508e1 0x290c16188470512 0x25c28d8131004a) (w 0x1bec4d989d10d0a 0x2e0c1a686f70df2 0x104215802700aa 0x16dc1444041807a)) (q (w 0x2d4c28d8025132e 0x10444c890f11da 0x70c041803d004e 0x38408c808904b2) (w 0xa4035823f0712 0x7401180370f12 0x10a41a68018804b 0x1d845708d0d0f0a))))) (q (q (q (q (w 0xadc47640418e02 0x1240ed80750082 0x19c41f7803300fa 0x18c401b806b004a) (w 0x76011801d0052 0x29440f85e1002d 0x5e04f838b00da 0xdc03e806f0091)) (q (w 0x741c5806b007a 0x1e2a00ec0230c62 0xa24335826f06a2 0x7dc1a685d10a36) (w 0xdc43081b3171a 0x2154431886700d6 0x74001802710ae 0x4442a68094804b))) (q (q (w 0x562019c03700d6 0xcc0b2811b01fe 0x94014806b006e 0x3c200ec023003a) (w 0x10c2012c2cd073a 0x8c01b80270c62 0x137c02d40338006 0x5b427d83d508aa)) (q (w 0x21dc28d85c9158a 0x201c43c887f1102 0x6b40ef81808083 0x3dc19081a30336) (w 0x37c01b816307be 0x156011801d0066 0xbfc07481d11a65 0x5c10081a30322)))) (q (q (q (w 0x10402a838b007a 0x76c01880290c62 0x37c01b806b0412 0x79c00e80330046) (w 0x5e011801d0066 0x68a00ecc2f14fd 0x4ac138402383be 0x215c00b802b0f46)) (q (w 0xc4328855004e 0x9640f2402b806e 0x215c09787910426 0xc60018855004e) (w 0x215c42a813710c1 0x7b40068031004e 0x1f8c03581b3014e 0x5c01b80030056))) (q (q (w 0x21ac1db8ac4801b 0x1ac430826b0006 0x9c42b8855001a 0x112006c0170006) (w 0xa04044402b806e 0x3e00b8167001e 0xe2400e80e10231 0x27444278330803b)) (q (w 0xd34098851b13d2 0x203440f86ab0432 0x2d40e386f51012 0xc600180270f02) (w 0x4a019c1f3019d 0xcc0df80eb02d6 0x1ac05980150402 0x3c00e8031006e)))))) (q (q (q (q (q (w 0xa401b806b0166 0x4e00680170056 0x89c01681530201 0x46c3388159080a) (w 0x1ac00e800f0452 0x5c01b80bb0f12 0x34009813f014e 0x80416581908027)) (q (w 0xc4c00740158e7e 0xdc05d8043002a 0x3400b80270002 0x3fc05e400f8026) (w 0x4c06f8037001e 0x10f4118400f801a 0x10fc660822503de 0x10c007859d03ea))) (q (q (w 0x5c006801301be 0x23c0ba8156801b 0x182c03387a7021a 0x9c44c8895113a) (w 0x41c1008114801f 0x215442988668027 0x56013800310ae 0x5fc4a74017801a)) (q (w 0x9a442188110f7a 0x1ff43f287e70fea 0x3401380010ff2 0x21fc429890e803b) (w 0xec406b8b548057 0x1da4035800e805b 0x5c00e800d1a1a 0xc60338016801f)))) (q (q (q (w 0x343444082771109 0xa7c016821c8067 0x1b4401981fd0e4e 0x43401580031a66) (w 0xc408684950242 0xdc006801d001e 0x195c603400f802e 0x1ff412b81db01a2)) (q (w 0xc3f18559134a 0x1e7200bc0270002 0x1f9400b80930d2e 0x15c68686f70fce) (w 0xc3f187fd001a 0x16f200bc0270002 0x112456c83ef00e6 0x95c15581db0a22))) (q (q (w 0x3c02b87010ec2 0x7f400187e30ffa 0x1f9400680170fee 0x45a00ec0270002) (w 0x5c00e806d0126 0x1ff469986d100ae 0x400680030fc6 0x8842a34017804e)) (q (w 0x1f7c28e81271162 0x2694353834b1022 0x7668686f70ab2 0x1f0c1a581791a79) (w 0x2154013885702e6 0x3468686f70006 0x9c544402b802e 0x743ed402d8056))))) (q (q (q (q (w 0x240c41a88f10276 0x221200ec05700ca 0x72018c02b00ae 0x99c121401d80d6) (w 0xc2019cd9d0f76 0xb40158017003a 0xb60868328803b 0x74016865705ed)) (q (w 0xac2ac89a5002e 0x99c408822e8063 0x112423485110f76 0x101c0b9819e807b) (w 0x3401e8017003a 0x14016803903b6 0x740158031000e 0x2b62016c00f002e))) (q (q (w 0x76c28884490472 0x3c3af888504ae 0xb400b801d0146 0x1d7c11c40318056) (w 0xb40ed803d15b2 0x100c01c8031001a 0xac00780170146 0x3e00e8007000a)) (q (w 0x5e0138001184d 0xec436883470839 0x761348d33121a 0x26fc0b483ef1255) (w 0x56a015c1fd0782 0x175436c830b04c2 0x301c2978a51057e 0xdec064806b0fde)))) (q (q (q (w 0x1fc43fe834d0f7e 0x1bdc3f281fd0fce 0x3400b87f71a1a 0x5e01380010006) (w 0xb6007800300bd 0x2882018cd8d0099 0x2742a0844501d2 0xbfc1f88d428073)) (q (w 0xe4107820702ea 0x61c4ef802b03b6 0x1b443b08bf50892 0x11c02687930e5e) (w 0xc42ac8d330e02 0x3401383b7144e 0x5c016800f006e 0x784699400f80d6))) (q (q (w 0x2214481889d1b3a 0x340018027001e 0x94c19c400f806e 0xd3443083970a36) (w 0x2154013885700d6 0xdc0068ccd001e 0x5e00187e30006 0x202c44b824d0131)) (q (w 0x34001802710da 0x3c318807c8057 0x34035802b0476 0x214c3fc402d806e) (w 0xb4018c7e50fce 0xaa016c00d004e 0x202201cc03700d6 0x1e41278025011a))))))) (q (q (q (q (q (q (w 0x21fc035804103b6 0x5c014863110e2 0xe40168037001e 0x137406c403d801a) (w 0xf041168025035e 0xf4429800c804b 0x9423c40398072 0x340358b5311da)) (q (w 0x9644088b9001e 0x1d440358b5301f1 0x5c0148039004a 0x9c018802d001e) (w 0x1b40584025801a 0x33542f782590886 0x34cc1dd87a508d2 0x9c403887910da))) (q (q (w 0xbbc26b402d801a 0xc6325837d0172 0x14e404081250a56 0x1e9426e8a2f0526) (w 0xb41dd8ac50b52 0x21e440380b30052 0x1ac43b802710da 0x5c012800d0152)) (q (w 0x4940184017801e 0x5a018c17d0312 0x642194017806e 0x27440fe834d0f22) (w 0xac3808d33010e 0x3401b806b0006 0x110a00bc017001e 0xadc447402b8bde)))) (q (q (q (w 0xdc008817c8073 0x94007800d0152 0x2b943644011802e 0x11bc23082590bde) (w 0xe41a680110b3a 0x1ac016842503fa 0x167402e81db006e 0x940068027002e)) (q (w 0x31c0074011801e 0x4401387e70fca 0x5e472815c8023 0x225c04285c10319) (w 0x34013886d1132 0x18448640258022 0x1da43c280250022 0xdc013800d1a1a))) (q (q (w 0x1f5c0ba8a64805b 0x23b46d1841f0f22 0x1e14012802d1102 0x1ac0088d0d0ed2) (w 0x1f0a012c00d006e 0x2b9c2e7817517d2 0x1e1412c82670f46 0x215c42a8d0d0f22)) (q (w 0x440068003004e 0x11842a0402d804a 0xbc429882ad0062 0xc601484bd0222) (w 0x203401cc5db0a25 0xe4404403d911e 0x89c035802910ee 0x9401680370062))))) (q (q (q (q (w 0xe6001800f0022 0x4dc1a680170f21 0xf46998039010e 0xdc00680030062) (w 0xa4008806b044e 0x9c012800f005a 0xa4008800d0026 0xaa006c00f005a)) (q (w 0x2ad40104013803e 0x5c04e8012802f 0xb400880370052 0x3c012800d0b3a) (w 0x2400f82308027 0x4c1038283063e 0x9403580b3001a 0xdc007802d0022))) (q (q (w 0x18c03580488013 0x12a006c0270012 0x1fac3fc87f7069a 0x9c00687e50fce) (w 0x1ea2006c009006e 0x5cc3e9400f82e6 0x3c2e48b2d00f6 0x1da43a087930d0e)) (q (w 0x3e2ac871d1a1a 0x2aa410581750f51 0x34004844f0186 0x241ba88728023) (w 0x5e50e80f48027 0xf6c23b863910e5 0x13744d989a509ae 0x336436f86f70dfa)))) (q (q (q (w 0x240138bf502ee 0x20d406a401f84d2 0x86227826907ca 0xecc2c786e9061d) (w 0x113c46b826301aa 0xec448682c113b2 0x9a46868769005e 0x2401381d2804b)) (q (w 0x2840894029801a 0x2fd40ba80708057 0x3443983db00d6 0xb60048d0d0e82) (w 0x94400884dd0f25 0x3401f81110052 0x4f40158bee805f 0xbc008868717ea))) (q (q (w 0xfc20081110052 0x26c611402b801a 0xac0f184270142 0x3425e803f0222) (w 0x218c40184288057 0x30dc01b88650a22 0xa4004800310aa 0x7ba017c02b03b6)) (q (w 0x2840b082fd0336 0x1c00580c5021a 0xbc0068067000a 0x6440ef8cf4800b) (w 0x1407f80df084e 0xbc015800d0012 0x137407680ac800b 0x4437b8793001e)))))) (q (q (q (q (q (w 0x240ed80291a1a 0x1e006802b000a 0x644050809b032d 0x3304011400f884e) (w 0x6e404d816301ee 0xdc007810d078a 0x1c06f81e313fa 0x24015802f000a)) (q (w 0xb0c4304005801a 0x215461b806b04d2 0x24001802710ae 0x223c164877c800f) (w 0x9c436888b00d6 0x952008c0050012 0xec0168d330456 0x44400fc01f02ea))) (q (q (w 0x1c03580270012 0x140088269001a 0x5600a8004800f 0x8e004802700fd) (w 0x162c0bc8aa903ad 0xa646988cb09ca 0x1e4c27281790f61 0x9a408683af002e)) (q (w 0x8c0148021089e 0x76c004800500ce 0x560068015000e 0x86004825510e5) (w 0x34cc368818b0049 0x4401080238006 0x1c0ed80150c62 0x5cc1624007800a)))) (q (q (q (w 0x225c26e8251111e 0x21aa008c111006e 0x240018c3707ca 0x20846a08824802b) (w 0x223c010c2c502ea 0xaa401b889700d6 0x24013886d1116 0x244298872804b)) (q (w 0x444035801e8053 0x9c0128269007e 0x7e0048005001a 0x24445802110d9) (w 0xaa4002877d004e 0x29ac00680270012 0x1400a8021804e 0xc009801c802b))) (q (q (w 0x24463881510e6 0x86a009c56f006e 0x3743a68a1d00ee 0x3413481db110a) (w 0x8400a8013089e 0x760028007003e 0x5c423581210361 0x1bac4bc83e100da)) (q (w 0x367448980351276 0x113c1348511106a 0x340ed856f006e 0x1c00f80210026) (w 0x5407f801d000a 0xa40104007801a 0x18c40114013800a 0x76c01080070026))))) (q (q (q (q (w 0x32002c005003e 0x1f7a002c0050266 0x1e6c1a5812706be 0x31417d40078f5e) (w 0x13fc0f7400d8206 0x13740ed800d0452 0x22c02b87930a22 0x43fe80030fc6)) (q (w 0x243f58451004e 0x9c000817f0f3a 0x13ac274839a801b 0x1e4c184830b0692) (w 0x1ff41f881c9115e 0x114413387f10fba 0x243ce86cb0fd6 0x9c00087e70fca))) (q (q (w 0x60a006c17f001a 0x309c02c81970396 0x109c0c8814100a2 0x140048105034a) (w 0x8f400187e301be 0x243f587fd08a2 0x9c000817f0f3a 0x85465c400d801a)) (q (w 0x1b2c3f587e508a2 0x1f9c00682670012 0x9c000817f0f3a 0xdc04887f6801b) (w 0x1c044dc89e913a2 0x1ef401380010fca 0x60138001001a 0x9c436806b01a5)))) (q (q (q (w 0x2413d400d8012 0x31c3f2400d801a 0x3400080270fce 0x1e4c184801a8003) (w 0xfc41c283e1048a 0x1e9403b826708a2 0x1a64004887910e6 0x1b4468686f70ab2)) (q (w 0x8443e5400d9a66 0x1ec401940138f56 0x560048027113a 0x5a006c00d1109) (w 0xea403b826708a2 0x76c07f8b2f000e 0x137468686f709ca 0x24073800d0026))) (q (q (w 0x1ebc20f879a800f 0x3669986d107c2 0x218428d834d07d1 0x2154013885700d6) (w 0x4e001886b0006 0x5200bc1730001 0x1e69986d1000e 0x14c02b815717e5)) (q (w 0x137426b84d908ee 0x1cec004817901ce 0x1ac00b81110ab2 0xfca00ac0010026) (w 0x34343a0801702f2 0x540ed80090002 0x52c2728590802b 0x3a00dc027113a)))))))) (q (q (q (q (w 0x5400081e301fe 0x440ed400f8026 0x21b44458a270036 0x40098009004e) (w 0x46007801700d6 0x5c01b8179000d 0x3c03580010026 0x215c09b80078022)) (q (w 0x1ac4308855004e 0x5d4027400f8006 0x43c39d87a71566 0xfd4125886d0ab2) (w 0xdc44b806b111e 0x9c004888b0002 0x81c0c281608023 0x2e0412c82ff0342))) (q (q (w 0x1ac05980110f22 0x140078001006e 0x60038d0d0dee 0x534688831d0a5d) (w 0x1ac008800710ee 0x16013801702ee 0x6421b40018002 0x1e140028177010e)) (q (w 0x9c00b80011a1a 0x4400380370006 0x18c3f4400180d6 0x401388890012) (w 0x9c09b8888800b 0x230403588a710e2 0x442d800b00ae 0x5e400640078006)))) (q (w 0xdc45a81fd02e6 0x1ac00280070212 0xc42d8387071a 0x227c43880271112) (w 0x3480090002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h62 h76 h80 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1044,Z1880,(R Z2908 u119 119)⟩,⟨⟨Z318,Z4061,Z318,Z318⟩,Z1212,Z2091,Z3331⟩,⟨⟨(R u76 Z545 76),(R Z4148 u57 57),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1395,Z2283,Z3620⟩,⟨(R u80 (R u76 Z815 76) 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R u62 Z2978 62)⟩,⟨⟨Z343,Z4081,Z343,Z343⟩,Z1236,(R u34 Z2128 34),Z3445⟩,⟨Z618,(R u76 Z1430 76),(R u62 Z2339 62),Z3689⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z2680,Z3900⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z3111⟩,⟨⟨(R u1 Z414 1),Z4100,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1299 18),Z2174,Z3500⟩,⟨Z651,(R u125 Z1493 125),(R u63 Z2402 63),Z3758⟩,⟨Z937,Z1789,(R u125 Z2731 125),Z3943⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,Z2040,(R u62 Z3195 62)⟩,⟨⟨(R u76 Z486 76),(R Z4121 u57 57),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1344,Z2226,Z3575⟩,⟨Z735,Z1532,(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2795,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z1893,(R u125 Z2943 125)⟩,⟨⟨Z326,Z4066,Z326,Z326⟩,Z1216,Z2100,Z3339⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,Z1407,(R Z2300 u61 61),Z3639⟩,⟨Z830,(R u98 (R u65 Z1692 65) 98),Z2647,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),Z1955,Z3001⟩,⟨⟨Z347,Z4088,Z347,Z347⟩,Z1262,(R u34 Z2137 34),Z3460⟩,⟨Z630,Z1438,Z2362,Z3706⟩,⟨(R u82 Z909 82),Z1746,Z2691,Z3905⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2011,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3536⟩,⟨Z657,Z1502,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3762⟩,⟨Z951,Z1794,(R u125 Z2744 125),Z3948⟩⟩,⟨⟨⟨Z281,(R Z4047 u57 57),Z281,Z281⟩,Z1191,Z2047,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2235 48),Z3587⟩,⟨(R Z750 u31 31),Z1606,(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u82 Z998 82),(R u98 Z1838 98),Z2872,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3991,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1071,(R u34 Z1906 34),Z2948⟩,⟨⟨Z332,Z4071,Z332,Z332⟩,Z1223,Z2112,Z3382⟩,⟨⟨Z557,(R Z4159 u57 57),Z557,Z557⟩,Z1421,(R u125 Z2322 125),Z3661⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1720 34),Z2655,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u57 57),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z1965,Z3071⟩,⟨⟨(R Z377 u16 16),Z4092,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1274,(R u98 Z2152 98),Z3467⟩,⟨Z634,Z1453,(R u63 (R u48 Z2388 48) 63),Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),Z1764,Z2700,Z3910⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4031 u57 57),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2020 48),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u57 57),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),Z2205,Z3543⟩,⟨Z663,(R u62 Z1509 62),(R Z2512 u57 57),Z3771⟩,⟨Z962,(R u34 Z1800 34),(R u62 Z2755 62),Z3954⟩⟩,⟨⟨⟨Z305,Z4052,Z305,Z305⟩,Z1199,(R Z2061 u112 112),Z3318⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,Z1375,(R u76 Z2253 76),Z3595⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2598,Z3831⟩,⟨(R u82 Z1009 82),Z1854,(R (R Z2881 u55 55) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R u18 Z1077 18),(R u34 Z1917 34),Z2958⟩,⟨⟨Z336,Z4075,Z336,Z336⟩,Z1228,(R u34 Z2119 34),Z3397⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4165 u57 57),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u76 Z1426 76),(R u48 Z2331 48),Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),Z2671,Z3886⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,Z1130,(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4096,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1288,(R u98 Z2163 98),Z3493⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3735⟩,⟨Z926,Z1777,(R (R Z2721 u55 55) u61 61),(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u48 Z2028 48),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨(R Z694 u16 16),(R u62 Z1515 62),Z2538,Z3787⟩,⟨Z967,(R u34 Z1813 34),(R u62 Z2768 62),(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z314,Z4057,Z314,Z314⟩,Z1205,Z2065,Z3324⟩,⟨⟨(R u76 Z541 76),Z4144,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1391 u123 123),(R u76 Z2265 76),Z3615⟩,⟨(R u80 (R u76 Z808 76) 80),(R u80 Z1649 80),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z1027,Z1872,Z2901,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z1881,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z319,(R Z4062 u57 57),Z319,Z319⟩,Z1213,Z2093,Z3333⟩,⟨⟨(R u76 Z546 76),Z4149,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1399,Z2285,Z3632⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R Z2989 u57 57)⟩,⟨⟨Z344,Z4082,Z344,Z344⟩,Z1247,(R u34 Z2131 34),Z3451⟩,⟨Z621,(R u76 Z1432 76),(R u62 (R u48 Z2341 48) 62),Z3697⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z2681,Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4023,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z3113⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),Z2179,Z3517⟩,⟨Z652,(R Z1494 u95 95),(R u48 Z2446 48),Z3759⟩,⟨Z941,Z1790,(R u125 Z2735 125),Z3944⟩⟩,⟨⟨⟨Z244,Z4042,Z244,Z244⟩,Z1188,Z2041,(R u62 Z3197 62)⟩,⟨⟨(R u76 Z498 76),Z4122,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1355,(R u48 Z2228 48),Z3579⟩,⟨(R (R Z747 u16 16) u31 31),Z1538,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R Z2801 u126 126),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z1894,(R u125 Z2944 125)⟩,⟨⟨Z329,Z4067,Z329,Z329⟩,Z1217,Z2102,Z3341⟩,⟨⟨Z554,(R Z4155 u57 57),Z554,Z554⟩,Z1412,(R Z2302 u61 61),Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),Z2652,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),Z1958,Z3007⟩,⟨⟨Z348,Z4089,Z348,Z348⟩,Z1264,(R u98 Z2145 98),Z3462⟩,⟨Z631,(R u76 Z1439 76),Z2364,Z3718⟩,⟨(R u82 Z910 82),Z1752,Z2696,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,(R u48 Z2013 48),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3539⟩,⟨Z658,Z1503,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3763⟩,⟨Z952,Z1795,(R u125 Z2746 125),Z3949⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2053,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2240 48),Z3589⟩,⟨(R u80 Z751 80),Z1617,(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),Z2875,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,(R u34 Z1910 34),(R u125 Z2955 125)⟩,⟨⟨Z333,Z4072,Z333,Z333⟩,Z1224,Z2115,Z3385⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,(R u76 Z1423 76),(R Z2324 u111 111),Z3668⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1723 34),Z2656,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R Z1979 u55 55),Z3085⟩,⟨⟨(R Z378 u16 16),Z4093,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1277,(R u98 Z2154 98),Z3488⟩,⟨Z637,Z1455,(R u63 (R u48 Z2390 48) 63),Z3725⟩,⟨Z917,Z1766,Z2706,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),Z2021,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),Z2211,Z3545⟩,⟨Z664,(R u62 Z1510 62),(R Z2513 u57 57),Z3773⟩,⟨Z963,(R u34 Z1801 34),(R u62 Z2761 62),Z3955⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,Z1200,(R Z2062 u112 112),Z3319⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1381,Z2257,Z3596⟩,⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2610,Z3847⟩,⟨(R u82 Z1011 82),Z1860,(R (R Z2883 u55 55) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R Z2962 u123 123)⟩,⟨⟨Z340,(R Z4076 u57 57),Z340,Z340⟩,Z1231,(R u34 Z2122 34),Z3424⟩,⟨(R u76 Z607 76),Z1427,(R u62 (R u48 Z2332 48) 62),Z3684⟩,⟨(R u18 Z894 18),(R u98 Z1732 98),Z2673,Z3896⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4019,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1132,Z1988,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z402,(R Z4097 u57 57),Z402,Z402⟩,(R u18 Z1290 18),Z2166,Z3495⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3739⟩,⟨Z934,Z1778,(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4037,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,(R u48 Z2029 48),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨(R Z695 u16 16),(R u62 Z1516 62),Z2539,Z3789⟩,⟨Z969,(R u34 Z1814 34),Z2776,Z3959⟩⟩,⟨⟨⟨Z315,Z4058,Z315,Z315⟩,Z1208,Z2077,Z3325⟩,⟨⟨(R u76 Z542 76),Z4145,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1392 u95 95) u123 123),(R u76 Z2269 76),Z3617⟩,⟨(R u80 (R u76 Z809 76) 80),(R (R Z1654 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z1032,Z1874,Z2904,(R Z3978 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,Z1882,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z320,Z4063,Z320,Z320⟩,Z1214,Z2094,Z3335⟩,⟨⟨(R u76 Z548 76),Z4150,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1401,(R Z2297 u61 61),Z3633⟩,⟨(R u80 (R u76 Z820 76) 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R u98 Z1943 98),Z2994⟩,⟨⟨Z345,Z4083,Z345,Z345⟩,(R Z1259 u57 57),(R u34 Z2132 34),Z3452⟩,⟨Z622,Z1433,(R u62 (R u48 Z2343 48) 62),Z3703⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z2682,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z3117⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3521⟩,⟨Z653,Z1500,(R (R u48 Z2456 48) u64 64),Z3760⟩,⟨Z948,Z1791,Z2736,Z3945⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4045,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1189,Z2043,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4125,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2229 48),Z3582⟩,⟨(R (R Z748 u16 16) u31 31),Z1540,(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R Z2804 u126 126),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,Z1903,(R u125 Z2945 125)⟩,⟨⟨Z330,Z4068,Z330,Z330⟩,Z1218,Z2103,Z3357⟩,⟨⟨Z555,Z4156,Z555,Z555⟩,(R Z1415 u12 12),(R u125 Z2319 125),Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),Z2653,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z1959,(R Z3016 u126 126)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,Z1265,(R u98 Z2148 98),Z3464⟩,⟨Z632,(R u76 Z1440 76),(R (R Z2381 u112 112) u126 126),Z3719⟩,⟨(R u82 Z912 82),Z1756,Z2697,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R u48 Z2016 48),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),Z2198,Z3540⟩,⟨Z659,(R u62 Z1504 62),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3764⟩,⟨Z960,Z1796,(R Z2749 u119 119),Z3950⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1196,Z2056,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,Z1369,(R Z2247 u12 12),Z3591⟩,⟨(R u80 Z752 80),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2878,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1075,(R u34 Z1911 34),(R u125 Z2956 125)⟩,⟨⟨Z334,Z4073,Z334,Z334⟩,Z1226,Z2116,Z3390⟩,⟨⟨Z564,(R Z4162 u57 57),Z564,Z564⟩,Z1424,Z2329,Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),Z2664,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R Z1982 u55 55),Z3087⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,Z1282,(R u98 Z2157 98),Z3489⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3726⟩,⟨Z922,Z1768,Z2707,Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2025 48),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3546⟩,⟨Z665,(R u62 Z1513 62),Z2525,Z3774⟩,⟨Z964,(R u34 Z1810 34),(R u62 Z2762 62),Z3956⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,Z1202,(R Z2063 u112 112),Z3321⟩,⟨⟨(R Z536 u12 12),Z4142,(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R Z1389 u95 95) u123 123),(R u76 Z2258 76),Z3613⟩,⟨(R u80 Z805 80),(R u80 Z1644 80),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R u82 Z1012 82),Z1866,(R (R Z2884 u55 55) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),(R u34 Z1922 34),Z2965⟩,⟨⟨Z341,Z4077,Z341,Z341⟩,Z1234,(R u34 Z2125 34),Z3427⟩,⟨(R u80 (R u76 Z610 76) 80),(R u76 Z1428 76),(R u48 Z2333 48),Z3686⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2678,Z3897⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4020,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1135,Z1991,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z406,(R Z4098 u57 57),Z406,Z406⟩,(R u18 Z1293 18),Z2170,Z3496⟩,⟨Z646,(R u125 Z1480 125),(R u63 Z2399 63),Z3741⟩,⟨Z935,Z1779,(R (R Z2724 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,(R u48 Z2031 48),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,Z1341,Z2223,Z3560⟩,⟨Z722,Z1527,Z2541,Z3799⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2782,Z3961⟩⟩,⟨⟨⟨Z316,Z4059,Z316,Z316⟩,Z1210,(R Z2088 u57 57),Z3327⟩,⟨⟨(R u76 Z543 76),Z4146,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1393 u95 95) u123 123),(R Z2270 u112 112),Z3618⟩,⟨(R u80 Z811 80),Z1659,Z2624,Z3860⟩,⟨Z1038,Z1875,(R (R Z2906 u119 119) u128 128),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z1892,(R Z2911 u128 128)⟩,⟨⟨Z323,Z4065,Z323,Z323⟩,Z1215,Z2096,Z3337⟩,⟨⟨Z550,Z4153,Z550,Z550⟩,Z1403,(R Z2299 u61 61),Z3637⟩,⟨(R (R u80 Z827 80) u112 112),(R u98 (R u65 Z1689 65) 98),(R (R Z2646 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),(R u98 Z1948 98),Z2995⟩,⟨⟨Z346,Z4084,Z346,Z346⟩,(R Z1260 u57 57),(R u34 Z2134 34),Z3456⟩,⟨Z628,(R u76 Z1436 76),(R u62 (R u48 Z2345 48) 62),Z3704⟩,⟨(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),Z2690,Z3903⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3524⟩,⟨Z656,Z1501,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3761⟩,⟨Z950,Z1792,(R u125 Z2743 125),Z3946⟩⟩,⟨⟨⟨Z275,Z4046,Z275,Z275⟩,Z1190,Z2044,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4126,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3585⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1551 u126 126),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2859,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,Z1905,Z2946⟩,⟨⟨Z331,Z4069,Z331,Z331⟩,Z1222,Z2106,Z3380⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,(R Z1418 u12 12),Z2320,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),Z2654,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z1962,(R Z3017 u126 126)⟩,⟨⟨(R Z374 u16 16),Z4091,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1273,(R u98 Z2151 98),Z3465⟩,⟨Z633,Z1447,(R u63 (R u48 Z2385 48) 63),Z3722⟩,⟨(R u82 Z914 82),Z1763,Z2699,Z3908⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),(R u48 Z2019 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2200,Z3542⟩,⟨Z660,(R u62 Z1507 62),Z2488,Z3765⟩,⟨Z961,Z1799,Z2753,Z3951⟩⟩,⟨⟨⟨Z302,Z4051,Z302,Z302⟩,Z1197,(R Z2059 u112 112),Z3317⟩,⟨⟨Z529,(R Z4130 u57 57),Z529,Z529⟩,Z1370,Z2252,Z3594⟩,⟨(R u80 Z755 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2594,Z3830⟩,⟨(R u82 Z1007 82),Z1852,(R (R Z2880 u55 55) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3994,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1076,(R u34 Z1916 34),(R u125 Z2957 125)⟩,⟨⟨Z335,Z4074,Z335,Z335⟩,Z1227,Z2117,Z3392⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4163,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1425,(R u48 Z2330 48),Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),Z2665,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R Z1983 u55 55),Z3091⟩,⟨⟨(R u80 Z388 80),Z4095,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1286,(R u98 Z2160 98),Z3491⟩,⟨Z640,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3733⟩,⟨Z924,Z1769,Z2710,Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4035,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2026 48),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3547⟩,⟨Z669,Z1514,Z2537,Z3784⟩,⟨Z966,(R u34 Z1811 34),(R u62 Z2767 62),Z3957⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,Z1203,Z2064,Z3323⟩,⟨⟨(R u76 Z539 76),Z4143,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1390 u95 95) u123 123),(R u76 Z2259 76),Z3614⟩,⟨(R u80 Z806 80),(R u80 Z1646 80),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨Z1023,Z1867,Z2898,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R u62 Z2977 62)⟩,⟨⟨Z342,Z4080,Z342,Z342⟩,Z1235,(R u34 Z2126 34),Z3441⟩,⟨(R u76 Z615 76),Z1429,(R u62 Z2335 62),Z3688⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2679,Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1141,Z1997,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),Z2172,Z3498⟩,⟨Z650,(R u125 Z1492 125),(R u63 Z2401 63),Z3756⟩,⟨Z936,Z1780,(R (R Z2726 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2034,(R u62 Z3194 62)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,Z1343,(R u48 Z2224 48),Z3561⟩,⟨Z724,Z1528,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2783,Z3962⟩⟩,⟨⟨⟨Z317,Z4060,Z317,Z317⟩,Z1211,(R Z2089 u57 57),Z3328⟩,⟨⟨(R u76 Z544 76),(R Z4147 u57 57),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1394,Z2281,Z3619⟩,⟨(R u80 (R u76 Z814 76) 80),(R u34 (R u1 Z1663 1) 34),Z2630,Z3861⟩,⟨Z1043,Z1877,(R (R Z2907 u119 119) u128 128),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
