import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2546038 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1015928) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 133605361361107) (lf 3178821)) (node (lf 7674638256168252833928) (lf 1482805) (lf 8389369941) (lf 3187075)) (node (lf 120407194820755) (lf 11658900734476825231388) (lf 59930565173291) (lf 95668115193886)) (node (lf 1876137) (lf 58829979607051) (lf 3187075) (lf 126456320278586))) (node (node (lf 13355835527) (lf 11142112670088899674126) (lf 16443416787) (lf 3342675)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 6376087631) (lf 100065222246416)) (node (lf 1302559) (lf 12685025441) (lf 68727060930605) (lf 12214255651)) (node (lf 127005338443943) (lf 7315628109) (lf 3211543) (lf 119860592590926))) (node (node (lf 112161730035853) (lf 11215841098488869093392) (lf 712729) (lf 3162467)) (node (lf 100615985488007) (lf 66524279136309) (lf 1089997568963535010) (lf 1335320)) (node (lf 87421510402190) (lf 1876173) (lf 1666395641519816754) (lf 917539)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 3309863) (lf 14362312790))) (node (node (lf 96217938927759) (lf 63225610002451) (lf 12765570287405265141786) (lf 3342701)) (node (lf 50031738724379) (lf 103916399648939) (lf 127008828350631) (lf 86871887822876)) (node (lf 319523) (lf 1035941177416278150) (lf 112434528969722038816768052) (lf 113261912113206)) (node (lf 58827026554891) (lf 7583965261) (lf 3424567) (lf 983141)))) (node (node (node (lf 10872832134) (lf 12684992683) (lf 133605092909203) (lf 3342661)) (node (lf 5570224147) (lf 4094107701) (lf 8389369885) (lf 3416479)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1630362445917274154) (lf 113260301500446)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 3285391) (lf 12483231802))) (node (node (lf 7305658333200028598407) (lf 97318524510351) (lf 1761367) (lf 3391835)) (node (lf 17044108140551) (lf 11437260579666835947558) (lf 778321) (lf 117657408552976)) (node (lf 17044242358287) (lf 1515681) (lf 130307430383788) (lf 1335363)) (node (lf 127005875364007) (lf 13758980237) (lf 3408159) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 8120868889) (lf 3424615)) (node (lf 819742003734659206) (lf 66524279021593) (lf 860261) (lf 548888)) (node (lf 2214846493) (lf 43435608825863) (lf 134156727894226) (lf 1335416)) (node (lf 12416524455) (lf 114363102478534) (lf 3244331) (lf 128657491050586))) (node (node (lf 113810124955783) (lf 102816619602099) (lf 120960977617098) (lf 3482023)) (node (lf 50029859659787) (lf 846779546229620890) (lf 127008761233574) (lf 102265050841116)) (node (lf 1368227) (lf 663625) (lf 134705476960436) (lf 15369420854)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3211577) (lf 128658296356966)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 1089990970819895442) (lf 3244363)) (node (lf 12013707411) (lf 12685058227) (lf 121510666338508) (lf 3441023)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 129758144315562) (lf 15369224222)) (node (lf 56628540153895) (lf 128656686547147) (lf 3449251) (lf 14630469699))) (node (node (lf 1006739467) (lf 96768768688270) (lf 14430126278) (lf 3342685)) (node (lf 30238650327059) (lf 101717107957927) (lf 1585318752055590944) (lf 126453501706256)) (node (lf 86441664369572064459407374) (lf 614467) (lf 1657386792527921232) (lf 14630469667)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 3178789) (lf 13825441870))) (node (node (lf 43432789794827) (lf 797232803100295312) (lf 8120770585) (lf 3309929)) (node (lf 963870386419851398) (lf 101717040857256) (lf 1908965) (lf 827416)) (node (lf 18143888220177) (lf 98531217821732469624815622) (lf 2007157) (lf 11677491246)) (node (lf 15637881001) (lf 113813011087502) (lf 3440943) (lf 14630748250))) (node (node (lf 927837190414786694) (lf 102816619585683) (lf 120410617757850) (lf 3391859)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 62129454243881) (lf 119857237147676)) (node (lf 434217) (lf 15638077641) (lf 68727329366077) (lf 12214796342)) (node (lf 129205167055019) (lf 63227623530515) (lf 3473723) (lf 15436054630)))) (node (node (node (lf 9597689991) (lf 26941189349391) (lf 761941) (lf 3490127)) (node (lf 14161207443) (lf 12416622741) (lf 778331) (lf 9663873040)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 62129722712109) (lf 133051511095326)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 3383707) (lf 917571))) (node (node (lf 2885902347) (lf 62125695688749) (lf 118211594469526) (lf 3473761)) (node (lf 84023517546404981246148614) (lf 101167352135830) (lf 106994141352965631956762658) (lf 9664692240)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 1990771) (lf 15435874339)) (node (lf 3288670247) (lf 43435743043599) (lf 3309861) (lf 128657222615126))) (node (node (lf 81605370723237347941498886) (lf 63225878454323) (lf 50033349713947) (lf 3539307)) (node (lf 32437673631771) (lf 11584834534455804051498) (lf 1612345848116297798) (lf 917528)) (node (lf 88521357631633) (lf 118211393151111) (lf 68727329415253) (lf 15369355310)) (node (lf 58827026571307) (lf 5436465225) (lf 3211569) (lf 15705350250))) (node (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 8389369947) (lf 3252619)) (node (lf 102814874558611) (lf 68723570860077) (lf 66528037642281) (lf 10469965852)) (node (lf 1417379) (lf 50033081294923) (lf 1711436585126035516) (lf 117660227125306)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 3244349) (lf 16241279088))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 120410819158163) (lf 3195205)) (node (lf 1543675923) (lf 3825639475) (lf 6241820701) (lf 3219847)) (node (lf 120409073901723) (lf 12685107381) (lf 59930564976683) (lf 100066161770526)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 3195139) (lf 128655343566906))) (node (node (lf 11208417415) (lf 11142112670088899641358) (lf 14295916693) (lf 3424599)) (node (lf 116560313360530) (lf 1499191) (lf 6376087583) (lf 102264245534736)) (node (lf 18144022454295) (lf 1548465) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 100616656707719) (lf 14027432139) (lf 3244315) (lf 13825253454))) (node (node (lf 1171471) (lf 11216124826914660876304) (lf 8120885273) (lf 3309923)) (node (lf 118208171532423) (lf 66524279136297) (lf 1089999767986790562) (lf 11677319192)) (node (lf 1318945) (lf 1876181) (lf 1666395641519685682) (lf 1335408)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 3326247) (lf 14630559834))) (node (node (lf 113810124972175) (lf 92484965266054652776169490) (lf 121510733439179) (lf 3285391)) (node (lf 32437673615379) (lf 103916399648923) (lf 127558852821190) (lf 10469269532)) (node (lf 352291) (lf 1646665) (lf 112434676557187076642734132) (lf 117659958689846)) (node (lf 58827831861259) (lf 7583965257) (lf 3473719) (lf 1876088)))) (node (node (node (lf 1105927) (lf 11611234445) (lf 133605361344659) (lf 3211591)) (node (lf 3422773267) (lf 7852204085) (lf 105181121517887267174711324) (lf 3359103)) (node (lf 981886983952621714) (lf 103916399599773) (lf 1630361895557480490) (lf 117658348077086)) (node (lf 1368103) (lf 129206509478091) (lf 3293443) (lf 12483264570))) (node (node (lf 9740205143287027277830) (lf 96218744414351) (lf 5839052823) (lf 3473755)) (node (lf 30238650343447) (lf 11437260579666835947542) (lf 761937) (lf 119856431841296)) (node (lf 86441664369572614550798358) (lf 1450145) (lf 62129722695761) (lf 13825064995)) (node (lf 127005338427527) (lf 14832771277) (lf 3473695) (lf 13825343566))) (node (node (lf 43432789811215) (lf 11879702673) (lf 991305) (lf 3457383)) (node (lf 963857191810515078) (lf 11511025036863824265240) (lf 893029) (lf 13825064984)) (node (lf 18144022437905) (lf 56630687948871) (lf 134156727894194) (lf 1015843)) (node (lf 15637749927) (lf 936862535504150670) (lf 3309867) (lf 14630649946))) (node (node (lf 113811198697607) (lf 133602945179827) (lf 120960977617050) (lf 3506545)) (node (lf 50031738740763) (lf 103366643826858) (lf 1908841) (lf 10469531676)) (node (lf 1400995) (lf 860233) (lf 8121131113) (lf 126456051843126)) (node (lf 102816082665643) (lf 114912656949392) (lf 3359035) (lf 15435956326)))) (node (node (node (lf 4764852231) (lf 15906349229) (lf 696403) (lf 3342667)) (node (lf 14161191059) (lf 12148170901) (lf 121510666338460) (lf 3473791)) (node (lf 85837127663781805736280076) (lf 4228341815) (lf 129207784521898) (lf 126454441230366)) (node (lf 30239724199943) (lf 128657491853515) (lf 3482023) (lf 1876035))) (node (node (lf 1812062219) (lf 96768768655502) (lf 118211594469526) (lf 3318163)) (node (lf 47830836371475) (lf 101717107957911) (lf 1859683) (lf 128652524994576)) (node (lf 88521357615255) (lf 680003) (lf 1657386792527921200) (lf 14631067738)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 3195173) (lf 119861129461846))) (node (node (lf 25840603750407) (lf 1466419) (lf 1794139) (lf 3359083)) (node (lf 1269787) (lf 1531963) (lf 1941733) (lf 1875992)) (node (lf 2214830105) (lf 118211393167559) (lf 68727597867123) (lf 113261375242286)) (node (lf 15637749897) (lf 1712209) (lf 3457327) (lf 15435874405))) (node (node (lf 1187857) (lf 133603213631667) (lf 1810525) (lf 3424627)) (node (lf 87421711769747) (lf 102816283967642) (lf 66527500755017) (lf 15369207836)) (node (lf 434221) (lf 14027399305) (lf 1711436585663037532) (lf 12214829110)) (node (lf 837765199746654370) (lf 63228026216531) (lf 3506491) (lf 15704391786)))) (node (node (node (lf 10134560903) (lf 26941189316623) (lf 958549) (lf 3539279)) (node (lf 12013756563) (lf 16443187381) (lf 778327) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 4228309023) (lf 68726792478797) (lf 10604183582)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 3211529) (lf 983107))) (node (node (lf 5033385995) (lf 62125695688745) (lf 712789) (lf 3490145)) (node (lf 100615985488019) (lf 101167352037526) (lf 106994141370980030466244642) (lf 10469212184)) (node (lf 87971601793174) (lf 1679561) (lf 64329148424243) (lf 15436374118)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 3326245) (lf 14362214486))) (node (node (lf 87420906365063) (lf 63225475784723) (lf 12765570287955625001034) (lf 3178861)) (node (lf 50029859676187) (lf 11584834534455804051482) (lf 1612345848116297766) (lf 16241279000)) (node (lf 10805829789) (lf 127007486173319) (lf 68727329415221) (lf 11677925422)) (node (lf 58827831877675) (lf 7583965263) (lf 3277107) (lf 917605))) (node (node (lf 7674566190327676371080) (lf 8929043885775664726162) (lf 6241869853) (lf 3375481)) (node (lf 120407060603027) (lf 68723570860061) (lf 108807456308923179341512744) (lf 10469998620)) (node (lf 1482915) (lf 58829979623499) (lf 778303) (lf 119859250413626)) (node (lf 3288703019) (lf 102158438002440724053245970) (lf 3309885) (lf 983152))))) (node (node (node (node (lf 1335431) (lf 7315365933) (lf 133605361377491) (lf 3227973)) (node (lf 1812127763) (lf 4094074931) (lf 8389369933) (lf 3375485)) (node (lf 120409073868947) (lf 12685107373) (lf 1630362445917470794) (lf 102265185058846)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 3227907) (lf 12483166266))) (node (node (lf 13355901063) (lf 11142112669538808283150) (lf 16443482325) (lf 3490135)) (node (lf 1237015) (lf 31339772698647) (lf 6376054815) (lf 9664225296)) (node (lf 18144022454287) (lf 1548449) (lf 110016824868412175078228012) (lf 12482723875)) (node (lf 127005875314855) (lf 14832738507) (lf 3490077) (lf 15369617486))) (node (node (lf 17043571204103) (lf 11879702701) (lf 991317) (lf 3342691)) (node (lf 118209782210711) (lf 66524279136281) (lf 1876069) (lf 12214255640)) (node (lf 18144022470681) (lf 125358554317000) (lf 1666395090623021106) (lf 16241680498)) (node (lf 89464347826477860678582280) (lf 114912858300615) (lf 3424553) (lf 15369715802))) (node (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3375473)) (node (lf 50029859659795) (lf 103916399583387) (lf 127558852821158) (lf 10940022812)) (node (lf 417827) (lf 598087) (lf 134706416615636) (lf 119858981978166)) (node (lf 90067113590792198824411146) (lf 7583965201) (lf 3506487) (lf 1015909)))) (node (node (node (lf 1006706695) (lf 15906218155) (lf 981902380739747986) (lf 3342663)) (node (lf 5570256915) (lf 7852236853) (lf 121510733455517) (lf 3383707)) (node (lf 1286173) (lf 12685058205) (lf 129758144512202) (lf 119857371365406)) (node (lf 30239724216359) (lf 129207314800843) (lf 3326211) (lf 13825065027))) (node (node (lf 92918464454791) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3490139)) (node (lf 47830836387863) (lf 11437260579666835849238) (lf 761889) (lf 9664503824)) (node (lf 86441664369572614550798350) (lf 103366442483872) (lf 62129722695729) (lf 13825761358)) (node (lf 127005875298439) (lf 15906513101) (lf 3490079) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 11879686289) (lf 598041) (lf 3539303)) (node (lf 963870386419851410) (lf 12416639157) (lf 958565) (lf 14362001432)) (node (lf 2214846489) (lf 56630151012359) (lf 134156727763122) (lf 1335420)) (node (lf 12416589993) (lf 114363102478478) (lf 3326251) (lf 133055537627226))) (node (node (lf 113811198828687) (lf 102816485367955) (lf 120960977551514) (lf 3539313)) (node (lf 50031738707987) (lf 103366643826842) (lf 66528037642343) (lf 113260167282716)) (node (lf 1466531) (lf 14027399367) (lf 8121032761) (lf 128655075131446)) (node (lf 129204361732267) (lf 1728595) (lf 3391803) (lf 133056342933606)))) (node (node (node (lf 2617434119) (lf 15906218125) (lf 6241820755) (lf 3359055)) (node (lf 10403111059) (lf 16443154611) (lf 121510666272924) (lf 3506559)) (node (lf 121506840682651) (lf 4228341807) (lf 1941613) (lf 128653464518686)) (node (lf 56628540203047) (lf 5436448843) (lf 3514795) (lf 15435874371))) (node (node (lf 2885804043) (lf 96218677297294) (lf 14430126230) (lf 3375457)) (node (lf 30238650327047) (lf 100617327796375) (lf 63229100089443) (lf 9664593936)) (node (lf 88521357615247) (lf 811075) (lf 1657386792527724592) (lf 1876003)) (node (lf 8486322024707295297670) (lf 1695823) (lf 3227941) (lf 15369683030))) (node (node (lf 43432789794823) (lf 32439284441139) (lf 51133398278171) (lf 3391851)) (node (lf 17044376608787) (lf 33539064422427) (lf 2007269) (lf 15435874328)) (node (lf 2214830097) (lf 127008023060679) (lf 66528306159701) (lf 117659421818926)) (node (lf 1400875) (lf 5436465229) (lf 3522863) (lf 15436914790))) (node (node (lf 114910844559501) (lf 133602945163411) (lf 6241869909) (lf 3473779)) (node (lf 102815008792731) (lf 1548349) (lf 66527500754985) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 1711436585663037500) (lf 12482797626)) (node (lf 1053937981860438178) (lf 50033618214931) (lf 3522875) (lf 15704457322)))) (node (node (node (lf 10134610055) (lf 25841409253391) (lf 7852433429) (lf 3162451)) (node (lf 14161240211) (lf 16443220149) (lf 778319) (lf 86871082516496)) (node (lf 8117414157133615939724) (lf 4228243487) (lf 68726792478765) (lf 10604216350)) (node (lf 100617059377319) (lf 7315529805) (lf 3211535) (lf 1015875))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 712777) (lf 3514795)) (node (lf 118208171532435) (lf 100617260679318) (lf 133606435250403) (lf 10603446296)) (node (lf 87971601793166) (lf 1745097) (lf 63228563054643) (lf 15704342563)) (node (lf 7046766631) (lf 100948774286038799349235726) (lf 3162407) (lf 133055269191766))) (node (node (lf 96216999387271) (lf 32439284424723) (lf 12765570287955625000986) (lf 3244397)) (node (lf 50029725442067) (lf 11584834534455803985946) (lf 1612345848116068390) (lf 983064)) (node (lf 10805829777) (lf 127008023044231) (lf 68727597867093) (lf 102266795671606)) (node (lf 32438747488267) (lf 5436465169) (lf 3309875) (lf 1876080))) (node (node (lf 7674638247921714299016) (lf 8929061900174174208146) (lf 68725718605901) (lf 3424633)) (node (lf 120409073885339) (lf 68723570810909) (lf 128108407095464) (lf 10603487262)) (node (lf 1417385) (lf 58829979639883) (lf 25636356158) (lf 12483076154)) (node (lf 4094009387) (lf 120410953392339) (lf 3350935) (lf 1015920))))) (node (node (node (node (lf 1335443) (lf 11879686315) (lf 120410953375891) (lf 3293509)) (node (lf 3422740499) (lf 7852171315) (lf 6241755165) (lf 3391869)) (node (lf 981871590655615122) (lf 12685107357) (lf 1630362445917470762) (lf 10603749406)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 3260675) (lf 133053390143546))) (node (node (lf 13356032135) (lf 97318524510375) (lf 14832803989) (lf 3359067)) (node (lf 17044108140563) (lf 30239992635415) (lf 6375989279) (lf 113259361976336)) (node (lf 18144022421519) (lf 1515697) (lf 110016824881924623227781164) (lf 12483584058)) (node (lf 100617059360903) (lf 15906480331) (lf 3359007) (lf 126457662455886))) (node (node (lf 43431850270727) (lf 11879702697) (lf 696345) (lf 3359079)) (node (lf 118209782145159) (lf 66524279119897) (lf 827491) (lf 12482723864)) (node (lf 18144022470673) (lf 1630279) (lf 133605898215603) (lf 983075)) (node (lf 11879653543) (lf 113813078204559) (lf 3162411) (lf 126458467762266))) (node (node (lf 96217938911367) (lf 92487031319405306755432466) (lf 120410684874907) (lf 3457393)) (node (lf 32437673615371) (lf 102816351084699) (lf 127558852591782) (lf 100066027552796)) (node (lf 811043) (lf 7047028807) (lf 134706416615604) (lf 12214640694)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 3522871) (lf 1876092)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 1089988771796639890) (lf 3195211)) (node (lf 5570453523) (lf 12416622771) (lf 121510733389981) (lf 3408255)) (node (lf 51131384569883) (lf 12684992669) (lf 129758144512170) (lf 10604027934)) (node (lf 56628003282983) (lf 119860593524939) (lf 3350935) (lf 14362001475))) (node (node (lf 109962438189190) (lf 96768768688294) (lf 118211661586583) (lf 3244381)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 663585) (lf 15369109520)) (node (lf 86441664369572614550765582) (lf 581699) (lf 62129454063665) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3522847) (lf 13825409102))) (node (node (lf 25840603750411) (lf 11879653521) (lf 991257) (lf 3178857)) (node (lf 963870385950048390) (lf 12416639145) (lf 1876195) (lf 14630469656)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 133605831098546) (lf 100067235512366)) (node (lf 15637815465) (lf 114363102445710) (lf 3408175) (lf 14630715482))) (node (node (lf 927828394321764486) (lf 133603213615283) (lf 990912328639266970) (lf 3359091)) (node (lf 85231410240267290920763402) (lf 103366643761306) (lf 62129454243913) (lf 117658213859356)) (node (lf 1859747) (lf 15638012103) (lf 1693419988130267192) (lf 12214730806)) (node (lf 129205167038635) (lf 63228026200147) (lf 3440955) (lf 15436021862)))) (node (node (node (lf 4765048839) (lf 1433647) (lf 7852433491) (lf 3457359)) (node (lf 12013723795) (lf 12685090997) (lf 121510263619740) (lf 3539327)) (node (lf 121506572230797) (lf 4228341791) (lf 68727060930667) (lf 10604118046)) (node (lf 56628540137479) (lf 6241755211) (lf 3547567) (lf 15704342595))) (node (node (lf 5033287691) (lf 1450033) (lf 14430027926) (lf 3408225)) (node (lf 47832447049751) (lf 101167352135846) (lf 106993846205060452603936802) (lf 9664659472)) (node (lf 88521357582479) (lf 630857) (lf 1657386792259289136) (lf 1876131)) (node (lf 1384489) (lf 44535523139599) (lf 3260709) (lf 126458199326806))) (node (node (lf 43433863667727) (lf 63225610018867) (lf 51133398212635) (lf 3457387)) (node (lf 17044376608779) (lf 32439015923739) (lf 1892455) (lf 15704342552)) (node (lf 2214797329) (lf 127008023109831) (lf 66528306159669) (lf 119858445107246)) (node (lf 32438747504683) (lf 62127843434573) (lf 3178801) (lf 15704342629))) (node (node (lf 114910844690577) (lf 133603213598867) (lf 6241869901) (lf 3309941)) (node (lf 120407194837147) (lf 68723570860085) (lf 66528037642313) (lf 10469900316)) (node (lf 1384611) (lf 1663051) (lf 1711436585662906428) (lf 113262180548666)) (node (lf 1053944578930204834) (lf 63228026183699) (lf 3178813) (lf 15704490090)))) (node (node (node (lf 11208351879) (lf 11142112670088899674150) (lf 14832804051) (lf 3277139)) (node (lf 14161436819) (lf 16443154581) (lf 778271) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 1548473) (lf 68727060930637) (lf 11678277678)) (node (lf 96218610196615) (lf 5436448781) (lf 3244303) (lf 117661569302606))) (node (node (lf 112710479126669) (lf 62125695672337) (lf 991319) (lf 3539297)) (node (lf 118209782145171) (lf 1515577) (lf 1053968771944571042) (lf 286744)) (node (lf 87971601760398) (lf 1745101) (lf 1666395641519816786) (lf 15704809578)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 3211559) (lf 14362280022))) (node (node (lf 113809185431687) (lf 63225878470707) (lf 12765570287955624935450) (lf 3309933)) (node (lf 50029725442059) (lf 11584834533905444192282) (lf 1612345298024710182) (lf 1015832)) (node (lf 10805813393) (lf 963883583378350214) (lf 68727597867061) (lf 12214362166)) (node (lf 58827831894059) (lf 62127843434513) (lf 3359031) (lf 16242221170))) (node (node (lf 7674638256168252850316) (lf 8929061901273685835922) (lf 68725718605853) (lf 3449251)) (node (lf 102815008776339) (lf 11658617006051033448476) (lf 1925227) (lf 10940039198)) (node (lf 1482921) (lf 50033081278475) (lf 3162371) (lf 15369453626)) (node (lf 7315234859) (lf 133605092925651) (lf 3547567) (lf 16241328242))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea401c4050861 0x201e1ed8805893a 0x2026197833509b1 0x202e0b0816709b5) (w 0x20361e8836d0799 0x169a407c68d0c8d 0x19fc2e845a78d1a 0x113c36a48118c92)) (q (w 0x1b6240ac4ed1027 0x20663fd8817889e 0xf3240dc09505d9 0x204c3f7481d87ce) (w 0x19f633f867c9027 0x207e3e380eb0f01 0x208609785a70c69 0x165434ac6950af9))) (q (q (w 0x4bc412c5ad1047 0x1664345857c904f 0x1a2a415c67b1053 0x15f4416c6350d1a) (w 0x17ae34685ea905f 0x20c63f583e50d61 0x20ce38b83e50d39 0x137c41ac5930c95)) (q (w 0x20e60e482b8906f 0x15ba41dc38d08d1 0x72c27e482b9056 0x20fe00e83ce907b) (w 0x1a2c420c68d0cc9 0x13b42be85370d17 0xf9c1f483449087 0x16be2cb85ae908b)))) (q (q (q (w 0x149430286790cb9 0x7c411a45258672 0x21260ca821e908f 0xbaa425c2730571) (w 0x19a42d5484d84e6 0x25409e484f8ba6 0x29415c4851827e 0x126424d87b290a7)) (q (w 0x215e080846a90ab 0x1c3242cc0eb0259 0x88242dc499093e 0x6ac273485d83be) (w 0x5b413b800890bf 0x218e062814090c3 0x15a2432c3ff0869 0xbdc2ba48678536))) (q (q (w 0x13e429948698abe 0x2104323486b8476 0xa3c13c46478a62 0x21b6194813e9083) (w 0x4f2437c1a909c9 0x1cbc004487180da 0x1c8e391800890e7 0x18ea43ac74d0011)) (q (w 0x19a430b48778c7a 0x186631e86188c2f 0x2243cc5910bc1 0x1a34313487b81f6) (w 0x17ca43ec6350c4f 0x1a242f6487f8b2a 0x21fe43f862c9103 0x21ee393887b0ef5))))) (q (q (q (q (w 0x3e4399c7330011 0x1a1243dc87b01fa 0x1c9c00448838c4e 0xce42c786088e4f) (w 0xd5c1e448858b76 0x1a46348857c910f 0x21ca444c5930ba5 0x1cdc004488b8936)) (q (w 0x223612982da8e6f 0x1a4a311c67f0c45 0x174e2be85d30cd2 0x165c2ea488f8446) (w 0x22460d482bc8bab 0x16b2449c6890d0d 0x16242ed45958b2a 0x6222c4c5b704ce))) (q (q (w 0xce22d6c7b50e5e 0x1d340c445b78c02 0x163c2dd472f8fce 0x13542a5458f82ea) (w 0x126439945bb899e 0x1ed624d87788e9b 0xaf244ac4070869 0x1cca44bc16902da)) (q (w 0x144244cc10301fe 0x1b40a0489b83e2 0x227e25a86d4913b 0x4ea450c49d0d95) (w 0x40409d48a38652 0x18563468614914b 0x1a2431448a78c6a 0x22ae25e854e9153)))) (q (q (q (w 0x22456c4ed09b9 0x225c004471f8e3e 0x1cb63968008912f 0x22be24d849f0e15) (w 0x1c52458c49f0e25 0x127c38c88b3896a 0x22de24f8710916b 0x152245cc49f0dfd)) (q (w 0x4ba45dc4cf09aa 0x213e18e8223109e 0xbaa0d8c1690361 0xae245ec30304d2) (w 0x164c33348bf84e2 0x134c1d685288ccf 0xcf419f83ea9183 0x231634686529187))) (q (q (w 0xb72463c35b079d 0xb42464c2fb03be 0x11c2465c17d0306 0x19ca466c37707da) (w 0xe8c1c946738cfe 0x19be346866e919f 0x11ac23883a50721 0x1f1a468c06d0d1b)) (q (w 0x1a12469c765032a 0x199246ac505118a 0xa5c176466f8cde 0x1a042bf48d7851e) (w 0x5d400085b111b3 0x23760ec81e111b7 0x19c246fc5530e35 0x77c11246718d12)))))) (q (q (q (q (q (w 0x237e46f871c91c3 0x15fe2c0857f0001 0x16062cc86530a0d 0x150a329c025079d) (w 0x81c0fb48e38aa6 0x17b434485ce91cb 0x125e20f849691cf 0x1d82474c49d0f59)) (q (w 0x12743d748eb893a 0x126424e87a091db 0x23c61a3843291df 0xb7a479c2c50d79) (w 0x89247ac57b04be 0x165c2fa48f7832a 0x17d61c6850c8b2f 0x130247cc19509bd))) (q (q (w 0x1a12260c16f099e 0x1a409f48fb8bd6 0x23fe244857291fb 0x1e7a480c38d07a1) (w 0x21541c689038936 0x8f429b4855893a 0x127c384490587ca 0x216c1c68907893a)) (q (w 0x242e0ea82349213 0x1b2a486c1f10461 0xf9429b490f858a 0x244e12f85449223) (w 0x11c2481c49d1205 0x23da48ac105080e 0x26409d48f78af6 0x22e645c8008922f)))) (q (q (q (w 0x1c5248cc10508d5 0x19a432b491b893e 0x23d428585f10caf 0x82410782308cd3) (w 0x247e0e38230923b 0x1cb232ac6890ca9 0x165c16c4921893a 0x23bc034874c9247)) (q (w 0x249e24c877a924b 0x1f22494c4990f8d 0x12743d3492b8932 0x23b416288a0925b) (w 0x1876340861c9143 0x154c3d848ed8c02 0x1a4036871e925f 0x24ce1c684709263))) (q (q (w 0xf4249ac5170af1 0x8c0a0493780d2 0x1014238493980d2 0x24f628b85349277) (w 0x6c2324c67f0c91 0xd5c1e848399072 0x8c0138438927f 0x250e03683cc9283)) (q (w 0x11aa4a2c027086d 0x4040a04947874a 0x136c28085329293 0x12d43344501843e) (w 0x252e1ac84388cd3 0x14024a6c41f0689 0x164c33285d10c96 0x17842f185990b22))))) (q (q (q (q (w 0xb1427682ad0bbe 0x140611e81950af6 0x14222c8c8d50af1 0x1b41e845938cae) (w 0x177e41c82bc8b33 0x18022f0c6c10011 0x178e19c800111b2 0x180612a825d11b5)) (q (w 0x22325c29d0ad1 0x9cc15e417782ee 0x235647388f48d83 0x5d246cc30505dd) (w 0x133c25f4885910a 0x239e24e87a8897f 0x33a4a7c49d0ea5 0xcfc24a49518132))) (q (q (w 0x18f433544938926 0x19ae2028434892b 0x11ac4a9c4250a91 0xe341e449558802) (w 0x16262c4817492af 0x153a4a3c94708e1 0x1a242d4495984e6 0x2576454868e92b7)) (q (w 0x11e44afc57d08b6 0xdfc2f149618932 0xdb4273496386f2 0xe44234496586e2) (w 0x25a628b850492cf 0x25ae07583170255 0x117c4b5895b0c51 0x364095462981d6)))) (q (q (q (w 0x64017495b862e 0x10e200cc08100fe 0x11e422f496d86ae 0x247e48f823492df) (w 0xe142c685fd0c25 0x125431d49718002 0x18ee139854a892b 0x25ce27783e30a61)) (q (w 0x15324bac0f70279 0x14c24bbc29b051e 0x20944b5497987b6 0x25f6347857c92f7) (w 0x1a3a4bfc44f0d85 0x1a1e2be86870d12 0x182419c468f8ae6 0x1d3e18d874e8c13))) (q (q (w 0x15f2411c8230c59 0x191c26c46938d26 0x189631e86248c8f 0x15f416f85970d2d) (w 0x179e2ff85e685bf 0x17fe2be82ab0d2e 0x9421a4981858a 0xf4c1e449838862)) (q (w 0xf3401083c8930b 0x261e00e83d08793 0xb6a4c4c94b06b2 0x179c157498b85f6) (w 0x260c1b08430931b 0x153c14a856886c3 0x8c0d8498f8a92 0x264e15b82b91323))))))) (q (q (q (q (q (q (w 0xadc15c817f1321 0x265625e898e9323 0x4aa4cbc87d0961 0x1a2c2be4999816e) (w 0x266e27684d88d17 0xce24cec2cf056d 0xd6c27446058c0a 0x138c41e84e8933f)) (q (w 0x17b4344897c907b 0x117a344c2dd0bdb 0x181c19c49a181d6 0x268e251857c8c0f) (w 0x14924d2c4b30a91 0x229c25849a78406 0x26ae02589a9877e 0x18b2476c8ed0671))) (q (q (w 0xe3c286462d8c7a 0x17b62f682da935b 0x12c2380c74f0e01 0x1d3e23c89a3105a) (w 0x20b62be895d08b9 0x4ea4aec30705d9 0xd5c21849a3812e 0x26c60c584da935f)) (q (w 0x12fa4d9c04b0259 0x5b413e44bf82de 0x6be0b481ae84fb 0x15920dac1690369) (w 0x5bc261456589aa 0x9ee0b6827a8987 0x7da0f9c16b03e5 0x5ac0fa41f782d6)))) (q (q (q (w 0x6ce0b481b283eb 0x159a13fc16d04fd 0x5b413c456789aa 0x219e26a886684f3) (w 0x13f22b4c4d50ad1 0x134c29444fd89a2 0x21060b688408a53 0x2392492c92510b5)) (q (w 0x109432548e582d6 0x79e0b181e68c97 0xd4227dc4c909f5 0xcc41c34351865e) (w 0xe161988384870f 0x7a21c1c3310705 0x13342b141e982c6 0x158626685608ac7))) (q (q (w 0x992133c16504cd 0x594131426582ca 0x149e265852684c7 0xfe2291c4cb0a45) (w 0xccc1fd43f98666 0x7960b181e487f7 0x6620cdc1610335 0xcbc1a7419982c2)) (q (w 0x12e60b384b8869f 0x12ea25bc167096d 0x128c4b544bb82ce 0x25be24c896e92d7) (w 0x25c24ccc31b1331 0x58c46e49718662 0x258e198896291bb 0x23a7c49f0e9d))))) (q (q (q (q (w 0x1634000458b8b16 0x160e2c180008b1b 0x22c2c5850001 0x16c40ba40018b0e) (w 0x16c62d981748b0f 0x5d22d9c5b502e9 0x17140e241758b72 0xce63018338838b)) (q (w 0x7122bec6970af9 0x18f42d241c58cfe 0x16d634086408b4b 0x171a2dcc6810b79) (w 0x1a0c30745bd8d02 0x160e34185828b8b 0xce22d8c6830b61 0x19e42c243398d06))) (q (q (w 0x16ce33c85b28b0b 0x22e3c6790c09 0x18cc2c540018cc6 0x180e31986068b17) (w 0x17322e1c5fd0b85 0x17f42c645cd8bfa 0x5a60b480088b1b 0x220bdc17b0011)) (q (w 0x5ac004416f82de 0x5b60b6800882d7 0x220bcc1790011 0x1bfc00445fd8e52) (w 0x181e39d80088c0b 0x22307c7450011 0x1b9400446338e86 0x19063a480088c7b)))) (q (q (q (w 0x22331c73f0011 0x140c440098d3e 0x1e0038188800b 0x12da0c4c3350971) (w 0xcd425d44b7866a 0x62626381888973 0x12e225bc4c7096d 0x133c26144b9898e)) (q (w 0x130e26a864a8977 0x2322325c4a51331 0x128c3144679862a 0x10b409483c28c53) (w 0x22a4311861708c2 0x188e4be86910d26 0x5b233fc0e11315 0xdf44af4681800a))) (q (q (w 0x1a5e1b488848d07 0x1a7e00180990bbd 0xbcc176820903e9 0x14d237fc09d0dcb) (w 0x162c2ee47298d16 0x1cfe20f89528e77 0x1d0e2a584210a9d 0x2692345c68b0a61)) (q (w 0x27c206474587da 0x1d261f6854c881b 0x422412c8250255 0x2ec15c48c98006) (w 0x145c394495384ea 0x34c1f6846a8e53 0x262e1ae843892bf 0x144c4ccc20d0a51)))))) (q (q (q (q (q (w 0x29421b49a58a1a 0x26de00f8168936b 0x197a429c25310a5 0x81610285230c06) (w 0x4fa291c5150be9 0x147c442465f80b6 0x40438f49b98a42 0x26f628b85309377)) (q (w 0x26fe1bb80d308d9 0x10d24e0c38d1349 0x11fc22e49c387da 0x27c34f49c581b6) (w 0x271e01084388d3f 0xfea1a8c60b06a1 0x62c27243fb91da 0x19862c7866091db))) (q (q (w 0x13e429b81bf0add 0x272e28b85729393 0x27361a383ed0861 0x10424e7c80708b6) (w 0x104621b84310132 0x15ca4e8c4b30a81 0x12f428649d38aba 0x275e1aa84e693ab)) (q (w 0xeec01b800f0b19 0x3dc23649d98782 0x171c317848a93b7 0x277632184b68c5f) (w 0x262a4efc3a900f5 0xe844d3498b818e 0x269e27685310a6e 0x14124f0c347086d)))) (q (q (q (w 0x272a4f1c3a1072e 0x25fc3ad49cb8aa6 0x25fe1bb83be8eb7 0x13924f2c5510a95) (w 0x15a24f3c4e906de 0x219c4c849e9867a 0xa742b449918ad2 0x27541d289ac853b)) (q (w 0xd7421b49ad897a 0x27b6148827a93d7 0x103a4f7c2f305de 0xae2207c46d013a) (w 0x34c44649f18136 0x1bfa4f9c46b0a9a 0x147c29846ff813e 0x270a1ebc3d713eb))) (q (q (w 0x9cc15b49c3814a 0x279625989e493ef 0x123e247848d0689 0x143428983af1331) (w 0x27e606189ea9333 0x6ba417c82f0961 0x27ee27284e3004e 0xaf415d828f04f9)) (q (w 0x27fe06081ad13fb 0x11a2500c0c713d5 0x3ec235440f881e 0xbbc04d827a9407) (w 0x16f40f24a0585d6 0x19cc29f45bd8b0e 0x9c415e4a078d22 0x189c4e74a09817e))))) (q (q (q (q (w 0x2ac09549cf8c2a 0x28361d583449417 0x152a4dec3db1379 0x264a206c549081a) (w 0x4a422e4a0f84e6 0x266419f840e9423 0xd5c271440f9382 0x2856031813c9427)) (q (w 0x10da50bc20d03e5 0x158a41fc359107e 0x158e29f8545050e 0x108621284211075) (w 0x1502207c38d081d 0x15da2adc55b04ae 0xce43054a198aa6 0x13d40c884da9437))) (q (q (w 0x287605b812e89eb 0x106c30186770ac1 0x2fc21a441b851a 0x106c2b945618812) (w 0xe2c40e441b8af2 0x207620484348717 0xbca50fc29104f1 0xe944a64a2184ee)) (q (w 0x98e2ed82629447 0x26ba2edc40b1405 0x28961ab84370132 0x289e04e809512d9) (w 0xbb2514c4ed0a6d 0x2ec09d4a2b90c2 0x28be031813e945b 0x28c62af855d1371)))) (q (q (q (w 0x20f2519c0e108b9 0x2640b44a35897a 0x113c3624a378046 0xf1c2384a398ee2) (w 0x10da51dc4070872 0x28fe00e8a3d8042 0x1dc2520c1f105e5 0x8c0b54a43889e)) (q (w 0x8ca522c2310466 0xf9c1c94a478496 0x232c1964a4987a2 0x293623383d09497) (w 0x26e2527c359086d 0x293a528c4f709f2 0x39c2c64a538186 0x3a42c54a5581c6))) (q (q (w 0x40c2384a5781ca 0xbbc14882f294b3 0x1da400387228523 0x297607e82ee94b7) (w 0x8ca52dc00514b5 0x2b43624a5f80ba 0x247c0d9823494c3 0x25c601b897094c7)) (q (w 0x8d2532c0270469 0x11a2472c23311ca 0xf3a533c46d013a 0x9bc1754a6980da) (w 0x143c1d3838e94d7 0x1da452d4a6d8a26 0x29be13b82ec94b7 0x2040e983750031)))))))) (q (q (q (q (q (q (q (w 0x2062b585728033 0x25a2538ca3d027d 0x68411747458e8a 0xbbc04d82ea94e7) (w 0x36c251812c94eb 0x22bc527890694ef 0x29ee0aa86e094f3 0x11c404a89831171)) (q (w 0x216c1a283fd086a 0x10c253ec8b7115e 0xff44838a7d078a 0x216c45788b7068a) (w 0xf1648383e707d2 0x216c23880951171 0xf9e45784351306 0x13b425a84a90c8d))) (q (q (w 0x23ec49a44a98e36 0xf2a323c2fb0cf2 0xf9a53ec35900be 0x22e4457885b080e) (w 0xf1448388af14fa 0xd6402f83ce94fb 0x1c62540c8b914ff 0x26c2a784a98952)) (q (w 0x2a0e203871d0a2e 0xd1454189550951 0xd4c45884bf1172 0x22dc1a3835706b2) (w 0x241c42d8389115e 0x246c38b871d0a2e 0x10c2254ca7d1212 0xf144578a81080e)))) (q (q (q (w 0xf16254890710b6 0x22ba254c2ed0e09 0x25423848b18862 0xfaa4aac8b9086a) (w 0xbec25443eb8756 0x1c5c28b859105ea 0x10d445a80970e3a 0x1194247873f0dc2)) (q (w 0x135c25f891b08e6 0xd4c1c4834506ee 0x216c1f388b9116e 0x241c45788b106b2) (w 0x11ac541871687cf 0x135c25f891b07ce 0xd6442d88b9068e 0xf9e48388af1162))) (q (q (w 0x13b429f866f0a61 0x29e2232c71b11be 0x145c23244a9803a 0x1c6445a871707ca) (w 0x246c1f383ed080a 0xf1434e885b115e 0xd6445c43c58e3a 0x255a1f3c907115e)) (q (w 0x144c10683e71182 0x101c20284c10a1a 0x242442d8907115e 0x8344c48954841b) (w 0x241c45783c51212 0x10da106c4d710b6 0x13a41e2c431146e 0x83438983570976))))) (q (q (q (q (w 0x200c4838909115e 0x834389835710b6 0x22e21f3c8af120e 0xf4421884a9080e) (w 0x834389890706ae 0x127c457885b07ce 0x25c00e816c841b 0x10c604b843487cf)) (q (w 0x8ca232c0bd1291 0x228415444a98656 0x75447a85ef10f2 0x164612f832b0462) (w 0x5b22f7c32b0461 0x107c5064719812e 0xdb61b6847108da 0x8c2cc885511c9))) (q (q (w 0x215610680c3004a 0x153c2a4829504f1 0x228646783ce90b7 0x14742ba48af8b32) (w 0x22d606189209163 0x23bc1068465027e 0x2f445248b79206 0x22dc03389211173)) (q (w 0x22de48188ef041a 0x153a460c4050a9d 0x233e2028549052a 0x101446782790a9d) (w 0x10142c888e891eb 0x15ec254818b1282 0x40c3bb80d3116e 0x126c3cf80c30282)))) (q (q (q (w 0x127410688ef00ce 0x241e1f287aa8b23 0x83439680bd1129 0x23bc24d849d0f3e) (w 0x40449045918b22 0x12fa484c8ef041a 0x69c254491b89c2 0x22dc10681351212)) (q (w 0x225a45bc59111d6 0x22dc4318067112a 0x164447580c511de 0x126c24e879f041a) (w 0x22de0d482ba8b23 0x1b344a0c44f0f7d 0x8d24aac49b1293 0x1194506c16b02d2))) (q (q (w 0x8342c8806d12aa 0x255401184a892ab 0x834036813d0282 0x19a43de49558b22) (w 0x7dc0c182790a9e 0x17bc3dc876303aa 0xddc1c68467097e 0x9c0d585990f6e)) (q (w 0x126c3da84a9034e 0x283442a813f01a6 0x1b44aa81030202 0x16622f7c20d0b22) (w 0x17bc1ac894b08ce 0x40c0808a0d10aa 0x8342c8806d12aa 0x19a604e84348bdf)))))) (q (q (q (q (q (w 0x1b40a08a530e66 0x17bc3d9820d0b22 0x1cca3dbc49b0932 0x294c3db8855817a) (w 0x12642c885ef0f66 0x21522c8c20d0936 0x72c0d745ef8186 0x1f3a0d7c4e309d2)) (q (w 0x4fa3dbc6cf089e 0x12643db48558186 0x2556259850a9297 0x94c12f82bd11d5) (w 0x15ec46a822091d7 0x144c50b850c91ab 0x29e605e813a942f 0x13ac33389050f55))) (q (q (w 0x13042a284e70cea 0x77c47385130966 0x12742c8875303aa 0x8f43d5467591d2) (w 0x27f451c867511aa 0x119c20288e911d6 0x84353843907da 0x24243bb805b003e)) (q (w 0x34c08181010272 0x1e7c021894b041a 0x12742c887530936 0x19d409d820c8ceb) (w 0x7405e872c8ceb 0x126c106879f0cea 0x113c3204675893a 0x235605e89408ea7)))) (q (q (q (w 0x1d4a474c25f0e4d 0x183a46ac49b11aa 0x222e445816f11ea 0x83433a806911a9) (w 0x1b3405e85e091ab 0x25061ab84e891d7 0x1a424d88d511d5 0x252a46ac20d0cea)) (q (w 0x229646a820d114a 0x94453ec2d10659 0x225c08180f70622 0x5dc0bc817b0276) (w 0x18c03488d5114a 0x252c2c8820d0cea 0xc461a384de84a3 0x19d6128813f0419))) (q (q (w 0x12243dd86470f69 0x4f43e080d30206 0x8341e8838d0f72 0x1d5448182511296) (w 0x1bba3aac49b0b22 0x834012875512ea 0x1d5624d82511296 0xdb61e8836d0799)) (q (w 0x19d424d875510e5 0x1ed617d88748eab 0x30c24d875311d5 0x22961aa834490e7) (w 0x83433a88730ea9 0x19d4080813c8ceb 0x9464a5820d04a2 0x144a33ac357035d))))) (q (q (q (q (w 0x12d43aac663071a 0xb6c2f8883509be 0x97c0b7857b0f6a 0x293421c45f1832a) (w 0xd5c2f886068f6b 0x23d430787b5068e 0x1c9c0b588970e46 0x4044dd863d02de)) (q (w 0x17c6069810301ee 0x5fc0e4827d0571 0xaea3dac9fd0362 0x17c43a648738652) (w 0x8342c882510266 0x94410681330cd2 0x9441068133149e 0x191e24486468be3))) (q (q (w 0x23561978a1b069d 0xf441e6835307d5 0x30c05e864086a7 0x8342f881411207) (w 0xd4e1a9846c9377 0x178433185010011 0x5741a9838d0e3e 0x2f405282510b22)) (q (w 0x8342f881410186 0x218c51c89bb1296 0x150a1a9c20d0be2 0x175410f45018ce2) (w 0x26ee24c86aa9297 0xaa250dc4990ead 0x284c3ea4a4d84be 0x6ba540c4cf09a2)))) (q (q (q (w 0x218c303835702de 0x50423280c30b22 0x2a0e2f8820d06a6 0x83406180bd0e99) (w 0x12643b2474d9506 0x286e2c88a1a950b 0x24a41ab874d086d 0x10da1a9c3531506)) (q (w 0x12643e5474d86ae 0x1f3624c87cc9507 0x236e19a84c711b5 0x139a543c4990f9d) (w 0xd4c5414a8986ae 0x119406186329517 0x17c41a98a8b0282 0xdbc21b4353841a))) (q (q (w 0x17c60ca84b686df 0x253c47386470f61 0x191e24e87ab0b22 0x191c20284c1142d) (w 0x119c06980f70dda 0x40c24e8777086a 0xd4c477820d0282 0x24b2323c4d70b22)) (q (w 0x504484864713d6 0x22d2323c353041a 0xd4c1068647017a 0x142c466854486a7) (w 0x23dc2e786550ce2 0x28f44904647896a 0x83409b8435080e 0x22d6477835304a2))))))) (q (q (q (q (q (q (w 0x14a2466c99908d9 0x7c4fe48e78426 0x77c32348ef8f6a 0x7c01084e88c8f) (w 0x24262a9856e91ef 0x12ea490c355086d 0x97c323492d8812 0x181c393888b0eaa)) (q (w 0x24c4391867505e6 0x225c0b6816f02d6 0x4d402185911476 0x22d40348251026e) (w 0x2a0a323c20d06a6 0x13723aaca1b047a 0x2a1c26ec4ed13c2 0x192412881371506))) (q (q (w 0x26ec3aa82230ba2 0x65410688b500c6 0xd4c021857b1436 0xf1c50b45d18c8e) (w 0x9d404f84c10872 0x174451c85df04e2 0x94409b85911252 0x249410688b500d2)) (q (w 0x22d451283530c8e 0x222e3238353124a 0xd5c4b6892d09d1 0x17444398a38925b) (w 0x2494445892d1252 0x22d412881370c8e 0x26ea2e8c20d06a6 0x8341a980630eaa)))) (q (q (q (w 0xc941764647916a 0x12cc2a2825f124e 0x4d42c882a3035e 0x1f3404f83ed06ae) (w 0x1a40b4896d0812 0x9441068137116a 0x191c11185cf0ce2 0x15ec50d85d10316)) (q (w 0xae22e7c3530086 0x27c2e78a850652 0x1a42e8816912da 0xd4c45a8251026e) (w 0x285c49545cf841a 0x24a40c584df096a 0x9d43e684c104e2 0x27c21c83c7068e))) (q (q (w 0x16442e781b50bbe 0x4dc03485d102d2 0xd4c45a8251041a 0x17543aa8222836b) (w 0x286c4dd81b50c9a 0x62c03180430af6 0x8341a988b50ba2 0x1a42e881691476)) (q (w 0xd4c09a8137116a 0x126c4a48251041a 0x40404c8140826f 0x83601284e8836b) (w 0xaec15b80c10e31 0xd4e04c854c84a3 0xc4c12a82f705b1 0x126e28b8574878f))))) (q (q (q (q (w 0x16462c185bf0335 0x144a2e7c4b50a81 0x1a721d3c50f074e 0x1a9a2e8c04d00ae) (w 0x17462e887090092 0x1c0a323c3df0a6d 0x209a326c31d0632 0x364376475580ae)) (q (w 0xefa3e6c7770e12 0x239c177487387b6 0x15f2445c3a70a1e 0x265c22f48b59246) (w 0x172a473c57b08f6 0x183a0f2c1e50b16 0x12491c7df000a 0x1a02492c247048a))) (q (q (w 0x1c9a493c247048a 0xbca494c77f000a 0x19c09f492b8206 0x5ac0b4822e925b) (w 0x26dc117494f800a 0x1c49449978462 0x19363268700936f 0x253a380ca75132d)) (q (w 0x7ac380494f800e 0x1c4400286049377 0x219a388c711000e 0x239a4f0c54b0e86) (w 0x5ea50dc37d07ba 0x19c0b54a8380ce 0xf741be89a8950b 0x279c1af457b8af6)))) (q (q (q (w 0x26a625e84e886bf 0xbaa543c4bd09c9 0x7241174297852e 0x26c15e41cd839a) (w 0x2a3623d857a9517 0x2a3e0f5891d05dd 0x241a14bc28f052d 0x11ec37d490787ba)) (q (w 0x286c3bd4a9188f2 0x1e0c3bb86a30dd2 0x2a4e06980ff0202 0x18f43938a1b1131) (w 0x2a4c00486630e5a 0x10140844a9381a6 0x2a5e1ed8784952b 0x2a660628669112d))) (q (q (w 0x2a6e37c844f0d75 0x228e54c80c51145 0x1b1c54cc44f0f11 0x19c3ad8315153b) (w 0x3144518329027e 0x24a41898a5a9147 0x2a7e23d86e89253 0x1c52d83130efd)) (q (w 0xc4e1898a389543 0x622451ca9d1146 0xeea551c58f0c8a 0x3cc53c43bb86fa) (w 0x92c0b58230954b 0x4fc05e80c30012 0x29e607f8a78954f 0x2aa603380610011)))))) (q (q (q (q (q (w 0xca44518a79154e 0x30c0338140954f 0x101c46884649557 0x7c40818aab02d6) (w 0x2ab6062889691a3 0x2a12557c1a70579 0x30c0b54a8594f2 0xca453c8a85027e)) (q (w 0x30c5064a859146 0x2ac64518a79027e 0x18f40a88a6d1525 0x1cc169810301ea) (w 0x17840b78a85154e 0x29e4558806700da 0x1c6417941519146 0x2ac403381510276))) (q (q (w 0x54619488a3150a 0x2a16062805b112d 0x1d9251eca3d112d 0x1c8a549c7570632) (w 0x1f4238fc71f0632 0x2a9e54886f10912 0x1c7a3d6c92f0f59 0x30c538471f955a)) (q (w 0x1d6a556c32914e3 0x2ace51c8ab18632 0x29e40a88aad0e3d 0x28e238fc8a30652) (w 0xf9c17648a38632 0x12d43b543e7827a 0x1b3421f86dc955b 0x19c09f80c3156b)))) (q (q (q (w 0xc6c35e4ab79566 0x2ade55b8ab98d8a 0xbca55dca0d1565 0x2ad255ec22902da) (w 0x9b41744ab594f2 0x91412380070606 0x55454642298452 0x2ae455a85e085d3)) (q (w 0x268c1764a8d956e 0x1c4418d8a5a956b 0x19c55e832c94b7 0x1c7c067813a956f) (w 0xc1c09e8067156e 0x29b238fcab301ea 0x5dc4a74ab983e2 0x2af455b83050606))) (q (q (w 0x1cdc09d80cf02a2 0x33e09e8ab300ce 0x211c55bc023027d 0x2afe0f88512957b) (w 0x283255ec0671579 0x2af40b78a6d1262 0x1d22498c21703e2 0x110c3fa47498aa2)) (q (w 0x4fc0618a6d8f72 0x2acc498866300ce 0x24c60678103151a 0x1aa450dc1531435) (w 0x2af6220879f0dde 0x2af43e7843f0f65 0x4fc0618025115e 0x40c069871f151a))))) (q (q (q (q (w 0x19c49884ff019e 0xcb2457cab30496 0x8cc172802310da 0x19c06788af132e) (w 0x286c396486d9566 0x1ccc069806d1552 0x21b431e8abb0206 0x2acc38f80cf1262)) (q (w 0x3fc09e40cf951a 0x245c346471f819e 0x22be07f8ab490db 0x15ee0ab857b14d9) (w 0x15ee2bd84410d51 0x15ec3d784430f3d 0x1eca2bdcaa70086 0x29e4546857b0882))) (q (q (w 0x21b4457830700c2 0x2acc38f806d03e2 0xbca2bdc0cf01fe 0x33c07f857b1346) (w 0x15ee18d8a42819f 0x15ec354c44f0e35 0x1c52067c0cf151a 0x260c064457b8a2e)) (q (w 0x6ac119471f886a 0x245e0cf8a5e915f 0x24c600e80230465 0x6fc144839b0d2d) (w 0x15d42b985310402 0x17c30246978a66 0x286e1ed84b09347 0x7de0be81f70399)))) (q (q (q (w 0xefa521c4ed0a65 0x12841be86950c32 0x29b6339854494bf 0x117a546c37d0e19) (w 0x145c3454aa986fa 0x2ace0ef85068d17 0x1af255ac4790e19 0xae255dc6e102a6)) (q (w 0x1d0c2b44abd93c2 0xe341e64ac18a96 0xadc02e87189587 0x1a4a562c2330576) (w 0x13f241bc4b5106e 0x5a4128437186e2 0x10fc22086dc958f 0x2ec5458a2c9593))) (q (q (w 0x252656489489517 0x27c44b415182a2 0x2aac564c4350572 0x25c13e4aab818a) (w 0x1af213ec2bb056e 0x69c0b44acb8d52 0x10d415d809d159b 0x5444a480c51556)) (q (w 0x1d6c18983171596 0x2bc35e4151862a 0x73c0e582328627 0x2aae05e8a0c862b) (w 0x31443180ff112d 0x282e0a28a0a959f 0xbb245fc0bb117d 0x11ac5534ad18e32))))))))) (q (q (q (q (q (q (q (q (w 0xf6c3b04ad388e6 0x29843b14ad58ede 0x1824027858c8ec7 0x268e03189a294c3) (w 0x1a024d0c4a31341 0x31c5574681800e 0x24a65508928955f 0x26ca4e2c4a31389)) (q (w 0x128c42c49b3894e 0x12962528a1c8947 0x263a42cc16711b5 0xccc1fd48db9176) (w 0x263e00189fe87f7 0x21b20f2c16303c9 0x132c4dc486d8202 0x27fe2648a509373))) (q (q (w 0x188a50ec4cb1461 0xc0684623894e 0xc5c25140cd819a 0xc5e18d84a481a3) (w 0x286a251c49d10e5 0x1284341449d893a 0x16142cf8058894b 0x21ce3bf89b68d07)) (q (w 0x1b1a4dbc01d138d 0x286e3ae89c78156 0x136a518c47308d5 0xe341b64a51896a) (w 0x1ec41ee86b886db 0xb3c166894e9543 0x10c0c5823295af 0x2b6e00e82ba95b3)))) (q (q (q (w 0x13f2079c0f31459 0xb2a56ec4e513ce 0x102165c5b10bd2 0x13b440040418752) (w 0x27c451643a98fe2 0x7cc28740bb8176 0x27c60608ac68bd3 0x1812128cacd04a1)) (q (w 0x55c35e4a2d80d6 0x143c1d38528958f 0x2b7e0038a0c959b 0x2b861228247124a) (w 0x91449280070c0d 0x1c3204ae3848e 0x13a2572c7e3000a 0x154c3e0435f86be))) (q (q (w 0xdf428547bd8f7a 0x2ba60f8870095cf 0x253e1828303129d 0x22f60c181f51179) (w 0x2782164c2c91109 0x69425f4aeb84e6 0x133c56b4aed9582 0x1f7c2a987e695af)) (q (w 0x154c4914aef8fc6 0x14003864110ea 0x1c0b74af195de 0x1a02579c4cf000a) (w 0x154c3fc4af584d2 0x19bc2994af78ffa 0x19be25a84ed0a82 0xbfa57cc1fd0b79))))) (q (q (q (q (w 0x28e22d9c5b30bf2 0x1dc22fccacb0636 0x41c1774afb8aa6 0x13b42b7410794ea) (w 0x2bfe195870095fb 0x260a580c4050a91 0x3542c64b03880a 0x2a42c640d581ae)) (q (w 0x2c1607e846c81af 0x2bd2583c31b1595 0x2c2617982ef0616 0x2c2e126824f15e9) (w 0x9cc4fb80230571 0x2c3e00e8604961b 0x2c4625f835d09cd 0x8ba56dc01f15b5))) (q (q (w 0x145c3374b13924e 0x2b34108850e962b 0x2c5e1bb84708423 0x28c258cc0bf0571) (w 0x69457a4a3187da 0x1c5a58dc2b90576 0x1a1c50c4b1d87b6 0x11743a485768d0f)) (q (w 0x20a431686850e93 0x4dc3434b1f8d2a 0x2c8e1238a729643 0x2c8a592c105132d) (w 0x97c1554b2783e2 0xa5c0e68af29653 0x54406786c6839b 0x10a406188ea9657)))) (q (q (q (w 0x1b4c00385e091d7 0x198a596c6d3000a 0x2cbe3ec8007000a 0x2cc6003800502d5) (w 0xb3c599caf31581 0x1c002872c966b 0x6543b04b378f4a 0x3643784b398f4e)) (q (w 0x1f1a59dc12d01a2 0xc643ae4b3d896a 0x25344c14b3f82a2 0x2dc05586cc929b) (w 0x1d740ef876c8d9b 0x2d0e05284349683 0x1cca5a2c44f0db5 0x1a625a3c63d08f6))) (q (q (w 0x29320aac15502a6 0x1b343b14a4d82a2 0x1d8e05586d48d9b 0x143034b49832a) (w 0x248a5a5c7d5000e 0xddc2844923800e 0x252e4a5857c969b 0x2d3e24e80571041)) (q (w 0xcb25a8c1510d25 0x5442f64b53857e 0x2d5638c84348bdb 0x4ea426c1ef1099) (w 0x2d6609e8b57803a 0x2d6e13a83530571 0x14a21a9c71906a5 0xa2c0ba43b38766)))))) (q (q (q (q (q (w 0x5a2145c4cd0376 0x15c42745299036 0x46401f849096bb 0xc74565403f8236) (w 0x2d8628b8ab296bf 0x2d8e17582b1045d 0x10c25b2c2730a99 0x22fc1284b67813e)) (q (w 0x2da60cf8232917f 0x9425b5c1371051 0x120430142518176 0xf9e1f3813a96db) (w 0x1c024fac3e113e9 0x143c56682110426 0x7545a64b6f83e2 0x19411883cd169b))) (q (q (w 0x27dc51b884a96e3 0x1204304495992b2 0x2bac4ac4481890a 0x2db62428b6c92b3) (w 0x267a5b9c6430311 0x440cd499f8356 0xbba0cdc21f0442 0x2d3607e846d169a)) (q (w 0x2b725bac0150331 0x1c2a5bbc4e5062a 0x2db40404b798d9a 0x2dc61258b7096f7) (w 0x2df616182c10b1d 0x1c625bfcb6d0ae5 0xc5445b82b70042 0x6a42748add03a2)))) (q (q (q (w 0x2341fd486f90de 0x2e0e2b885329703 0x66e2c385b90335 0x14922dcc05f118d) (w 0x160433d45258742 0x231e17a832c8b03 0x12c25c2c6570a0d 0xe345334b8788f2)) (q (w 0x2e2e1bb84a29713 0x274a5c6cb7d0c11 0x27d41f1860316da 0xf8e34286650a62) (w 0x1a141f184f716f5 0xf8c434817487c7 0x145c5b088c50d0a 0x1ac47243e38472))) (q (q (w 0x2b6c0d3823293a7 0x2e3e1c683c896f7 0xf9a57fc32515fd 0xf9e18380f502b6) (w 0x2d425c8c0e70afd 0x117a5c9c517170a 0x1d22281c5790a06 0x5d23a4c8931152)) (q (w 0xf945c34b9596da 0x2e5e05a857e970f 0x20c00783690bc5 0x15dc1cf8031083a) (w 0x444096812b0962 0x165443b86850226 0xb6c2f985eb0b4a 0x54417d80d90912))))) (q (q (q (q (w 0x11ec5194031893e 0x4461f285348107 0x44e40683eb0799 0xe7e161818d0551) (w 0xfae1128129055d 0x107655989e50ae9 0x161c24fc0e31721 0xfac17c8193031a)) (q (w 0x175416f82d9078e 0x5442be85970bce 0x16960588b96878f 0x17ae0a881df1169) (w 0x1e22f9c23b1439 0x16d425b48b58036 0x155c2a049e58b0e 0x2e463218175096e))) (q (q (w 0x2e5e029804f0b15 0x1d2213cc09f04f1 0xd7a3a4c47901d6 0x22343a4435f897a) (w 0x26823a4c15101d6 0x77c16c488d86fa 0xadc49887189733 0x20925cdc1a9116e)) (q (w 0x1341df4b9d90a6 0x19863308526809b 0x20a25cfc05701a1 0x29415d4ba182a2) (w 0x2e8e112812f0316 0x1f3a133c73b04cd 0x3c239dc80108f2 0x8ca078c5850b46)))) (q (q (q (w 0xccc2164ba580d6 0x8cc3ad4ba7865e 0x10c0c5821b1753 0x22c133421b846e) (w 0x1ac457408b82ca 0x22be1a383ca84cf 0x8d25d5c4790aed 0xf6c35a4bad80d6)) (q (w 0x20ba483c9070d4e 0x12c4134baf87ca 0x10a436683129763 0x223e0ca888e8627) (w 0x104c1ca805314c1 0x117422f8a7707ee 0x15f445483690b5e 0x36c23d897d105e))) (q (q (w 0x2ece45d87de94c3 0xada491c7df1245 0x12544bc4bb582d2 0x11e43554495893a) (w 0x2ad438e4bb78d72 0x121c2418608956b 0x1e4425287968907 0x94c2f644878666)) (q (w 0x9f60d2827c9773 0x8125ddc59514ed 0x8162b98577073a 0x20bc454839508bd) (w 0x1d721cec47712fa 0x5b45da457381d6 0x2efe52a8480977b 0x2e2408c8110449))))))) (q (q (q (q (q (q (w 0x97c2f640b98b42 0x16142d180ee8b43 0xbb22d1c08d01df 0x145c3d54bc184de) (w 0x1c3194bc38f52 0x1e644424bc5800a 0xc02442c7410fb6 0x11cc2374bc792de)) (q (w 0x2f260ca8a5088df 0x1bc402b81491675 0x1bc63bd87a10e1a 0x2f2e0a4814f0d35) (w 0x1a725e6ca770de1 0x1c1253dcbcb14f6 0x256a5e5c77700ae 0x2f343744bcf8292))) (q (q (w 0x1af259dcb3b179b 0x1b2c36786c7173e 0x1c002873297a3 0x1a641268b2c97a7) (w 0x1b725eac14f029a 0x52435d4bd7815a 0x2aee55d8bd9829a 0x1eba5e2c7dd1789)) (q (w 0x2cea5edc6cb089e 0x5842c84b3b96be 0x8f429b822309f2 0x1f3c07587888b23) (w 0x2f4e3e28bd297bb 0x2f6c5e88b9f1531 0x113c34c4a998f6e 0x241c2584bd18d6e)))) (q (q (q (w 0x1aec0ab869a97bf 0x113c400415582aa 0x2f2c5e64be18dbe 0x122437c4bcd8e0a) (w 0x1bb424487b097c7 0x1ff424486f697cb 0x2f7c23c8be097cf 0x1b7c22087c097d3)) (q (w 0x2f8e5f1880097d7 0x34c07e812d0e19 0x2f6c1ed881897db 0x53c5634bef8962) (w 0x1a740a68698958f 0x2f0c3d84bf1958e 0x2fd61588adc97e7 0x15e25fbc4790dbd))) (q (q (w 0x28a5fcc7b11786 0x47608c811d084e 0x9360af824d0659 0x14d2213c38d142d) (w 0x25625fdc53713fe 0xc144264bfd897a 0x3006585899297ff 0x265443282b51181)) (q (w 0x101445d84bd15ba 0x301606387189807 0x2ed2603c993086a 0x10144c58c099632) (w 0x10144c5816c9817 0xd82605cc0b04ea 0x19aa606c867067a 0x1014606854d0566))))) (q (q (q (q (w 0xcfc2128966981f 0x302c603496790ce 0x301e10b8949080a 0x225a605cc03181d) (w 0x12fc13a82b31316 0x302c4b385490a9a 0x259e6038949080a 0x5da603c7190575)) (q (w 0x10d4605c0c7017e 0x259e4b38949080a 0x301e0d88c071325 0x5e2607c42110cd) (w 0x2bcc607854d04ea 0x300c4cc8c07059a 0x10141c6883b1312 0x2c0c38c88c09807))) (q (q (w 0x219625f88db10ca 0x300e2028c03135e 0x5ba210c4210ad1 0x26244cc842116b6) (w 0x2194202838d1076 0x300c0bf82cf135e 0x85c4b38949080a 0x18d424e87ba8843)) (q (w 0x1e7c23c8b9f0b4e 0x1e7e3d987c10ef2 0x16bc5e6896b0de1 0x11e431447b38c7e) (w 0x18a65e9872f10e6 0x2d7c55387b317dd 0x2cec50886f08f67 0x18fc31a85af0c4e)))) (q (q (q (w 0x2d7c55387b317de 0x2cbc1be86288de3 0x1eda314cbd3166e 0x113c572483b97d2) (w 0xb343408b3490cb 0x25ae0d6816892cf 0x102425e8a1195ba 0x1744410883a966f)) (q (w 0xc34314482196be 0x2d7411b832d061e 0x62c410815f17b6 0x18a615c82b7014a) (w 0x2cdc31485471421 0x1bc4220879f0812 0x28460a6842107da 0x139c01e83710031))) (q (q (w 0xaf4052842f1042 0x2fd200cc40912d6 0xc9c43280190a8e 0x1bc450882cd0652) (w 0x1104210879f07da 0x18a43d94019829a 0xae42a780a5097a 0x936187824c8c53)) (q (w 0x1a045a187b31042 0x22ec314826b061f 0x262c2b081788c53 0x6445d862912ce) (w 0x53422084210f3e 0x18fc2d78a988033 0x219412686299076 0xc3a3d9c14d0de2)))))) (q (q (q (q (q (w 0x9ac3d983ed1176 0x10843cf82171326 0xc3e00c814d0882 0x18a23d9c0270789) (w 0x42c01f4629829a 0xffc37880a30c52 0x10843cf83ed0812 0xca4166814d0882)) (q (w 0x10d2314c30f063e 0x18a4606854d0566 0x10843cf8019061e 0x13a200cc14d0882) (w 0x225a187c547085e 0xae415d82750346 0x641678c0b0347 0x1084220814d0f3e))) (q (q (w 0x1e2c07587d08033 0x20645c386b68843 0x18a65f0844f0f6e 0x2ed415a830f135d) (w 0x264a15ac0bf018e 0x31c05f82b502da 0xad600c8949042e 0x6c4187c3590789)) (q (w 0x252415a82bb0e9a 0x2cd215ac019042e 0xacc06380bf02f2 0x293c2ef42b3859a) (w 0x225a378cabd097a 0x225a3cfc275149e 0x25b40d688218812 0xaf455e86f1097e)))) (q (q (q (w 0xad44a482b30f3e 0x302c00cc019042e 0x6416781a31292 0x5fc576899c8033) (w 0xace1668b348347 0x25244ac8b1902dd 0x9cc5ff82b3161a 0x2fc063816e856b)) (q (w 0x6b441084388de3 0x12fc37886c109c2 0xad445e89491582 0x85c00c84e184e6) (w 0x1e7e1ed8be68033 0x26ba1b8c371079d 0x1d4a410cadd146e 0x21964a480bf018e))) (q (q (w 0x4b45f780a9177d 0x18542d78635025e 0x15c1ed83c10c36 0x10dc1a3835717b6) (w 0x1f8440087fb089a 0x5343c4879b0e8e 0x21945af8949089e 0x27f401387b49177)) (q (w 0x22ec21a84370d3e 0x6410b894910ca 0x9f60bf827c8033 0x20823dac7550f5d) (w 0xbba432c9490de2 0x57c19648bb82d6 0xec2f14959860e 0xd1c1e183c1072a))))) (q (q (q (q (w 0x29c054812d086e 0x2f6c3da8057014a 0x25242268447029a 0x113c3f087470f36) (w 0x185c4bf846c8153 0x2f8c2d587b710f6 0x2d3c097847308f2 0xf6c02b8be105a6)) (q (w 0x1edc20388968b57 0x185431a8bef08f2 0x10d421b83470782 0x15c1ed85ab014a) (w 0x25243fd8bdb1402 0x640a68b5f17c2 0x21943a645ab889e 0x19022d5c5ab1292))) (q (q (w 0x2bd23dac0c7017e 0x1a7c1ac85df02f2 0x2a43da8435086e 0x1f8c34a85950c32) (w 0x2d7c10b85ab1292 0x25222d5c44f0032 0x69458d82b7180a 0xb3c0c081a582fa)) (q (w 0x1a7c1ac86408bbf 0x2a43da8435086e 0x252434a85950c32 0x6422785ab0bbe) (w 0x1e8200ccb5f042e 0x4ac02b8bcb01d6 0x1dea054cb5f025e 0x57c08d45ab953e)))) (q (q (q (w 0x1a7e1278c008bbf 0x1aa23dacbf513c1 0x8e40ba40198032 0x213425f8aea8d53) (w 0x1954129841c909b 0x20a44be85eb0d0a 0x96612c8b90883b 0x21960a780491745)) (q (w 0x16a62d488810cf1 0x644b5c5610bc1 0x16424bfc9491402 0x88c0ee8085002a) (w 0x8f4432812d104e 0xa8c0a7804907ca 0x1654414866509ae 0x562be85d50d2a))) (q (q (w 0x2fba2c8ca250bc1 0x2fec2558591095e 0xa04186832d046e 0x1a64126815f165a) (w 0x20a431a8665002a 0x1b744a484451402 0x1afc5af897f04fa 0x1b6436386df0d92)) (q (w 0x2e7401840158032 0x545ec86bb01b2 0x1afc36486c70dbe 0x5600c8b5f0da2) (w 0x1fec5f18baf0d6d 0x1646276890484fb 0x1b5441486650db2 0x645af86dd0d32)))))))) (q (q (q (q (q (q (q (w 0x9ac5964905802a 0x2c0c4b5497f9326 0xbd43a486cf1292 0x57c4bf824f065a) (w 0x15f42cb897d049a 0xc44298bce92d7 0x1afc3688bd90d76 0x14542f440318d92)) (q (w 0x154c2b784450d2e 0x1b6426086db09da 0x1654018824d12d6 0x1a54332867b0d0a) (w 0x1b7c36e86d51052 0x1b4435f86c90d8e 0x5400c8b5f042e 0x231c20e45e9920a))) (q (q (w 0x1b644bf8517049e 0x85c482824d02be 0x1b5c36f86c716be 0x107600a80190bd2) (w 0x1aec01880d90b51 0x12d45c986d88063 0x77c018841d0db6 0x1b1c36f86d70daa)) (q (w 0x5600a85e90032 0x1acc35a85171485 0x2bdc2e740318d72 0x126a20ec7f90fe6) (w 0x1fc43f687e90aa6 0x5435e45a98fd6 0xf8c0cd40158032 0x1994342886b10d2)))) (q (q (q (w 0x2d8432c88c50baa 0x12f436b81df0a2e 0xa8c26b87b50966 0x1b2435f86d116be) (w 0xb3459681f90dba 0x1b6436386df059e 0xaa0cdc019002a 0x8ec0e28223001a)) (q (w 0x157c2cd8175031e 0x27d42b783390c06 0x1754222844b0b22 0x15f434886650cf6) (w 0x66c36a84ed1052 0x1b4415f8b5f0db2 0x7e436e86c90d7e 0x1b7c16782cd165a))) (q (q (w 0x26e2006c019002a 0x1a1c2ba8b6d04b2 0x19c441486850aa6 0x26e45bf402b92fa) (w 0x145c015418f82ea 0x13e40c782f710d2 0x19ec342856f09da 0x1b6441484450896)) (q (w 0x2d7c00686db0aa6 0x1b2435f86d1057e 0xb3459681f90dba 0x5436386df059e) (w 0x6436e400d8032 0xae28b868e802b 0x21945f681d51611 0x66e5af8049170e))))) (q (q (q (q (w 0x206c15b802302f5 0x9345858b1b165a 0x1b4c0cd869912b2 0x31c4a4419b860e) (w 0x1b4c0d2819a838b 0x1a542ca88290c6a 0x2d7c006857d0baa 0x13820cdc0190db2)) (q (w 0x221a0d2c00d042e 0x252436b8bef071a 0xac367863507a6 0x154c5308829105e) (w 0x1aec24481a50db6 0x545af86d90336 0x1b7c36486bf0da2 0x1a7c4ac419b8032))) (q (q (w 0x20a433285910d32 0x1b4c0068b5f042e 0x96600c86d90daa 0x9cc50782b50345) (w 0x1b5c2fa8bee856b 0xac36786350a2a 0x154c53088290d1e 0x122415a86db0982)) (q (w 0x66c36c82590d76 0x540068b5f042e 0x1b7c36486bf0da2 0x29d42f0419b8032) (w 0x21ec17642b583de 0xac56e84790562 0xb4c15a86d70976 0xbf434342b18db2)))) (q (q (q (w 0x63c15886bb0912 0x1a14500856f09f2 0x2524222844b0cf6 0x69436d85531052) (w 0x1afc368801516be 0x7e415f86df0d92 0xb341678b2d060a 0x6436c800d0336)) (q (w 0x1b6c2a9882a831f 0x1b5427681a5909a 0x2cb418286d9031e 0x66c15f82cd059e) (w 0x1b7c00a800d16be 0x7445a418f8032 0x178401e81ad0d82 0x68c07c8bd5165a))) (q (q (w 0x9cc5fe82ed117a 0xc1c0a786990286 0x8c294403d97b2 0x9345858b1b056e) (w 0xac20cdc307065a 0xb3c4a48b2d1402 0x1b6c2a9819b059a 0x1a6436f86d3007a)) (q (w 0x2f641838143029e 0xb3c0d28b2c807b 0x13b412c82bf059a 0xc1c36c803d0daa) (w 0x85c36f818f17b2 0x54006801916be 0x560b58512801b 0x1fea01ec8311279)))))) (q (q (q (q (q (w 0x1af2088c6b70222 0x1eea006c019001a 0x1f2a00cc6d90882 0x11043bc418f926a) (w 0x1104377419b8d8e 0x21fc33f41a38d76 0x1a62041c7b70106 0x2ef20d2c44f0b22)) (q (w 0x27c40fcc13f15b6 0x966006895302b6 0x20a158c0c50869 0xae433583ed04a6) (w 0x2a744a480c50562 0x9640068be11536 0x9660a88a9c8107 0x3140fc40838106))) (q (q (w 0x31456441f981e6 0x34041898f1292 0x56c0fc89488563 0x69440c41f9801a) (w 0x7e40aa827d1026 0x96415886930cce 0x7e6060865e834b 0x6940ae80f3177a)) (q (w 0x1224343427d801a 0x21d431e864102a2 0x18f417d860f0e4e 0x4fa158c72710ea) (w 0xac215aca85018a 0x9f404181f90176 0x20e0d2800d02ba 0x56c07987530bc1)))) (q (q (q (w 0x10dc4a441a5801a 0x30409f802103f3 0x306006815b034a 0x225a0d2c3290105) (w 0x262a13ec071144e 0x4fc13e8003152a 0x85c4a480c50276 0xac60d280c1001a)) (q (w 0x6c600181b11515 0x225c1f1c405136d 0x31409d813f0212 0x69415881b11292) (w 0xb3c00682170182 0x5e44b340c18106 0xba158c737059e 0xbe03c807f06e6))) (q (q (w 0x5744a485610569 0x4fa03cc00d0182 0x2524062813b04fa 0x1e40068217131e) (w 0x23bc09f407f834a 0x1fc4a480c50362 0xb3c0068217034a 0x4ea03cc0790106)) (q (w 0x252406282b50cd2 0x1e6006807902ba 0x28b203fc2150765 0x4e4587408380da) (w 0x6960b0828a8183 0xb6a0d8c2a30625 0x54416e421582a2 0xa2e0a882d884fb))))) (q (q (q (q (w 0x2b8a16cc15110b9 0x12841dd42db8faa 0xc4e04b881a85bb 0xd4a1b9c31b1415) (w 0x12645c343538006 0xeee0b185bc8767 0x1492270c16315f1 0xc6444745258996)) (q (w 0x166e26586608a53 0x180216fc15105bd 0x129c3aa45bd82ca 0x17a60a88688894f) (w 0xfaa300c15113e5 0x12643a443eb863a 0x126624c8a608c1f 0x30232cc15b12e9))) (q (q (w 0x54459440c1812a 0xe7e18c839e8cc3 0x2e62250c4a11551 0xc74253467f82a2) (w 0x12660a48498894f 0x4fa343c3dd077d 0x2ef2344ca79147a 0x10743f5469f84e2)) (q (w 0x2b6c0b4441d8ff6 0x31415d82b904e2 0x251456746d390c6 0xaec36980c5026a) (w 0x1e40068329018a 0x31403c86891292 0x1f2a006c00d1292 0x1f1c35587cf0b22)))) (q (q (q (w 0x2ec56d889680f3 0x257205dc0c5027e 0x2b44ad40c581fa 0x1240a38a76826b) (w 0x1c7435c87d10df6 0x110c2d6414796be 0xc0c5724689965a 0xc1c52e46d3860a)) (q (w 0x1bee3448ae48ddf 0x131c5514737859a 0x145c5b0886b10d2 0x1d4e5d3878e8e93) (w 0x1b5a3aac2131599 0x1f523bcc7b90886 0x1f9c3ef87dd162a 0x1f641298af515de))) (q (q (w 0x6a456e47b595ea 0x145c25a85808f73 0x98e00082628b03 0x1f7e0a880d91049) (w 0x1f9e18281f11599 0x1a2618183050d11 0x256c25a842b1335 0x110c35d86bd0db6)) (q (w 0x1ef424d87c08887 0x20a434287790886 0x1a542ca86910c92 0x4d437b444382a2) (w 0x110c3dd86d90e2e 0x1a5434285950b52 0x1a240cd81511052 0x1f7c3c4413585ea))))))) (q (q (q (q (q (q (w 0x1b7438d80ad0da6 0x2b609a87bf0df2 0x244209ac6890da5 0xada018c03109da) (w 0x1994129880f1362 0x136c00b88d48887 0x1fac11e86b08937 0x15bc2768b4a8b53)) (q (w 0x26d2344cbc515e2 0x110c52146bb868e 0x12d427685170cde 0x1e143c187810aa6) (w 0x110e0a8878b0f0e 0x136c1b3860d069d 0x20dc5d8804514aa 0x1fac35a8785096a))) (q (q (w 0x19243fc87990fe6 0x183641288270d22 0x15bc29b85f30a61 0x17ce27688091016) (w 0x25043a681cb1041 0x51436e41cb9426 0x19be0ce82b6828b 0x12823bcc47b0f9d)) (q (w 0x38423d849d10fa 0x1eee0c588e48f0f 0x2c623dec00d0eb5 0xd1c4cd47c184e2) (w 0x1fb65bd8bbc8fbf 0x2b423fcc32b0652 0x1fe2404c0cb012a 0x22fc40482b904e2)))) (q (q (q (w 0xca41958b7b064a 0x94612887bc901f 0xb3c19389bb0e6d 0x1ef44078251063e) (w 0x2bd43da87e284a3 0x91412382b70e6f 0x1ed649881a7046e 0x32c05682710cdd)) (q (w 0xcb2056c7b51012 0x32e3f381f10422 0x32c1288a7b0159 0x2b63de84c1101e) (w 0x92c562819d0269 0x203c056824b065a 0x69c34f40ad8f7a 0x1ef405682bb0572))) (q (q (w 0xadc11382ea815b 0x9141238737026b 0x2b4183832d046e 0x1ef440784c10196) (w 0x1cbc2c08688815b 0x2b945e28b2f1696 0x2d8c0ea81eb1246 0xc9c167831f15d2)) (q (w 0x2b4128c2bf059a 0x2545de40ad8f7a 0xc14599458185da 0x2c340ce85810606) (w 0x1606139884b13ee 0x160418f884d0565 0x32c39b42b384e6 0xcac1228247026a))))) (q (q (q (q (w 0xcb415984c1046e 0x32c19187ec8197 0xacc05687c10ff2 0xacc12840ad8f7a) (w 0x249a056c7bd015a 0xadc5cd827104d2 0x7ac5b140cb8352 0x32c193831f15ae)) (q (w 0x1ef4056886f099e 0x5442218788815b 0x1fd428b81108197 0x2b1c34c41119002) (w 0x4443fd4135829a 0x1fc401e87e88223 0x107401ec1110062 0x25f434986710cce))) (q (q (w 0x301415d41118196 0x94c0888211044e 0x1832128c4c1046e 0x1a4c0b28667007a) (w 0x89c56680cb0222 0x29456581350316 0x2ec12882b9056e 0x2b426089490852)) (q (w 0x92c122832b046e 0x199c488403d8f7a 0x1a042768b510d5e 0x21cc16d8ae5178a) (w 0x92c122823704d6 0x2abc60440bb848e 0x1ef401e89490176 0x2d9c5de403d815a)))) (q (q (q (w 0x1ef401e894916f6 0x2dec60489488177 0xf605d803d0f7a 0xadc45b80971779) (w 0x71401e87bd0352 0xf601e87bd116e 0x19ec36d84ed1211 0x113c4098be11032)) (q (w 0x5ac56640bb9052 0x2b412c80ba8197 0xf205dc03d057e 0x2ec2b080bb0562) (w 0x2fc44a40bb9292 0x1adc0ab862902f2 0x1b7416782cd15ca 0x5444148635007a))) (q (q (w 0xba088c0ad0f12 0x1f3a017c2310416 0x101c1ed814d0e9e 0x18421a8bdb1596) (w 0x190405f802f00ca 0xc9c3de89490222 0xb3c1668ae50652 0x5443fd803d0dba)) (q (w 0x2ec40080ad0f12 0x8449881f8805f 0x1ef419381a70466 0x2522017c03d005e) (w 0x2b5c0f684bb0ac2 0x1ee419381a9045e 0xf416787bd005e 0x151c4c58948815b)))))) (q (q (q (q (q (w 0x2b41588931057a 0x8bc56b81ed0976 0xbc3dc83270352 0xbe01e82cf0f7a) (w 0xf613988390d81 0x26e2056c3d3115d 0x266453340bb8512 0xf6c16e40bf871a)) (q (w 0x3fc07a863c8223 0x71621a8948826b 0x15120fcc0ff0c81 0x8c2113c16502ce) (w 0xddc4c242118422 0x26c04e854e84a3 0x1c54250870884d3 0x2b9a158c70d156a))) (q (q (w 0x1cfc24842b3896a 0xae65758b0c856f 0x283215dc1a713a5 0x5bc4a042bd80da) (w 0xb361ab8a25078a 0x2de2167c4071231 0x288c4cc41b18362 0x197a16dc73f11b6)) (q (w 0x2f440e431f8186 0x32e0bc80ca864f 0xca60b4817715b9 0x32a205c40b10ad) (w 0x229440140cb82de 0x158607f86328887 0x502049c0930145 0x1432051c0c300d2)))) (q (q (q (w 0x12843e843ad875a 0x1f222c0c7f70f62 0x2ac36f418f831e 0x1c2425287148c1b) (w 0x3ac22e46298e1a 0x12c35c465f826e 0x1c340a686ce8cdf 0x1a660a686de8d13)) (q (w 0x4dc411469f8e3a 0x24d236dc4a10d5f 0x1a1428484a105aa 0x1a5441486570c5a) (w 0x4dc28b815116a2 0x223438b473786fa 0x30c38c47b58f96 0x5445dc8b1e8f73))) (q (q (w 0x255442d47bd826e 0x1f064be83ed0caa 0xcee19d833d0921 0xb4c0a887c112c1) (w 0x13435c433d826e 0x13609b87b11542 0x4dc0ca85d30449 0x12f41d782b68ba7)) (q (w 0xfec32f42b7935a 0x22a40588369088a 0x25f44bd874f073a 0x1f0609b80eb02a2) (w 0x1ef617d80e10f79 0xc9c0ad8a710e59 0xcb45b388408fcf 0x50c0a786a70496))))) (q (q (q (q (w 0xb4c21487610f82 0x6a458946a78f46 0x754353826b04ea 0x12fc5598b930eb6) (w 0xfb42a4854d0966 0x15443f387090cbe 0x1ebc5fc868f05ea 0x1e945e187ab0f52)) (q (w 0x224c32a88a90a72 0x6a609b815112fa 0xb5c36c80a51301 0x1dbc1f6833d086a) (w 0x1cdc25284a10ff6 0x5444be88a906fa 0x1b5a135c137064e 0x9ac13ac7f5089e))) (q (q (w 0x1ed2135c137005e 0x15c0f3433d8e6e 0x2242e682df0262 0xbe41fd8609011e) (w 0x183c222837f06f2 0x112c07589a10cbe 0xcf43eb87f50e2a 0x22a40d4848704d6)) (q (w 0x15f44be85af0b2e 0x4dc0a885390852 0x1a2a047c4730926 0x4dc1ed802b0ad6) (w 0x1f2c3e787c90353 0x544239808f0f42 0x9ae2258a1c811f 0x65c456433d8e72)))) (q (q (q (w 0x13b4405826a86f3 0xfb422d8331067a 0xab2135c13706c2 0x204c51c82c30322) (w 0x179c2bc857704d6 0x25f444988a90afa 0x2940a886910c92 0x7cc2884191826e)) (q (w 0xbd408e81831506 0x4ec00e86330322 0xbc169815b027a 0x116c1bb845d01a6) (w 0x25f4454836107da 0xde208ec13702a2 0x112c2228963069a 0x1c4c38486fd0e06))) (q (q (w 0xec408e87170e1e 0x116c24880ed075e 0x102420f865f08ba 0x11cc017836107da) (w 0x25f4454833b0926 0x23c15b86910c92 0x2fba08ec13702a2 0x4dc38486cb029a)) (q (w 0x11341a689628323 0x10c36e83c1088e 0x1c6c06980ed027a 0xfb432f845d08b6) (w 0x1ebc3f0874706c2 0x12740a181370fde 0x4743d787fb07b6 0x1a54454861910ee)))))))))) (q (q (q (q (q (w 0xcec0a8847312fa 0x3b609b808f056e 0x26e42bb82890add 0x12e426d81b9143a) (w 0x14dc22285b70b6a 0xf5c1ed89790896 0x224c332867b0c92 0x11cc4be88290d22)) (q (w 0x1e4427f81510a72 0x13b43d087310f86 0x1f2c04782b70f8e 0x23e09b80ed0f9e) (w 0x3b649a88830941 0x1c5a08ec8810c1d 0x4dc4e741b98af6 0xc9c4fc887484d7))) (q (q (w 0x9ac31a849d0d3e 0x11cc15b87f706fa 0x23c3d887fd0fa2 0x4f451f887484d7) (w 0x25f4454845d01a6 0x4dc0a8847302b6 0x18d434c849c867b 0xcf438e865f0c4e)) (q (w 0xcec1b083ed0812 0x1f44239826b0926 0x23e04787b10ffa 0xad2135c137105d) (w 0xdf44b440f381e6 0xcf62528274856b 0x133c0c084d113f5 0xdfe09b8bee86f3)))) (q (q (q (w 0x10d442d80970a9d 0xf5e58e87088763 0x9ce31d82731321 0x129432a85510e89) (w 0x121e1be897d0056 0xf636089450079 0x1b1a243c137090d 0x36c1b94577858a)) (q (w 0x1b7437c871b0ee2 0x27143844373826e 0x654350457b8dda 0x7ac34045cd8d62) (w 0xf744d5460f84de 0x197e218871e8c77 0x168a34cc0ab094d 0x116c2508033008e))) (q (q (w 0x18d430a8627077e 0x4dc1be83dd0962 0x168e09b863a808f 0x183e177860f05d9) (w 0x18a415884451701 0x1b92158c71b0e1e 0x22a4158462990c2 0x9ac1ea83d912fa)) (q (w 0x11141fd42b1826e 0x6b406386c087f7 0x1a1404089bc818f 0x6b628b88c50cca) (w 0xac231dc0f902dd 0xac629c8429094e 0x141a34fc35d10bd 0x1a9e3d887a91786))))) (q (q (w 0x13a61ae81ab09d1 0x218407c816b05d5 0x18a239bca2b0d83 0x2cfc24346298d82) (w 0x1e0c3c587850eb6 0x102439344878eee 0x12cc39f88db09d2 0x1e241be81ad12d2)) (w 0x1ddc3c1878b0f0a 0x74588e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(3,1026919682631073939),(4,80274013601808),(6,12281692207),(10,1058470170803191942),(12,1753200),(21,37783212016547850399481918),(23,1499230),(24,111229809129357254522101808),(30,73450730012239365261344918),(31,539805937133561809179447034001),(32,111611974221965),(35,145656141010008077302787823518537167896593),(38,12323352861934378106927),(60,13577839586020957044783),(63,1941645),(64,14020088512500382638172),(65,932341339932188702),(69,282270278373146871828672757766),(71,8966113035201688485947),(73,116562393989269),(81,968387730009702535),(84,47524322924691855586246767918727815190),(86,932356183070220359),(92,118477903405421912725274630),(93,20771479616320841815933116225465679906),(95,1058470171944542355),(96,85222285762590),(98,120409074057373),(99,8966158069546815512711),(101,15771779206),(102,117659959279767),(103,102816552321087),(104,10551947470165694996494),(106,123615100178952994481725446),(107,1012654900665982928595003260938),(118,309519165923766794971609792538),(119,1338782645162543749576811622776838),(120,1825580289944514897476308764278790),(121,7932924198398517813393),(131,8043627195683057156252),(136,12322934006825852985414),(137,995409330659524750),(142,126039482375444899532595231),(154,842260551895662620),(155,95),(162,65972912513053),(163,86446239594516636052193327),(168,516155),(170,10470162465),(180,11208376454),(181,11476811910),(182,12013682822),(183,15234908294),(186,14905419600110310195234),(187,11342594182),(188,11611029638),(189,12147900550),(196,194621209362531),(199,114856586921469712085499964),(200,1585380329136029774),(204,10847144907794660253702),(205,14362820666),(209,14362574876),(210,1819518574713471015),(212,37783396483988587360673854),(214,109714630361043709492691023),(215,8523413684433464967302),(216,963870386419064855),(217,1035927981128999046),(218,986404327542382734),(220,1053929182612791326),(226,1720470),(229,127008761372879),(230,8375664084311025746090),(242,163425616307353245215308726278),(243,10994736874783114616842),(244,10994736881380184383498),(249,102266259734699),(250,128654538801323),(251,1053944579802652841),(252,842260551895662712),(258,517249969260297448407461202620828797698114),(262,1040455769877831815),(264,1058470168991449230),(266,1414163272303001626),(269,3288653839),(275,203417369329699),(276,68915671597550781978534031),(294,101166680875153),(296,113812741693515),(300,1523775),(305,1338782651207984607975840436797446),(306,11289920813158069854226),(307,1040445325188653191),(308,133605830647955),(309,50582904094752),(313,73450730061792705326276782),(314,1917034),(316,950361788171845811),(317,1089971177462849682),(318,1414163272302936090),(319,1089973376620322962),(325,1414163272303001642),(328,102816485294234),(331,102816753819818),(334,16443408573),(344,2709859082142732823381186284537402241663107094),(345,109412029908202684592807978),(346,109412398870107956041179215),(347,8966176092743700005070),(348,1094498966815826055),(349,8634008573885799587975),(350,932341340804628614),(356,164713282643592123120496281013406914592793),(357,247605237042488134778759692312),(358,127008023109766),(359,990912328974688403),(364,11142315338119512449038),(365,8966176091094768132296),(366,12322906976431257542726),(367,423370803921633306),(372,32342123337931752686624782),(391,118211392888967),(392,1612398074918617126),(393,103366643605651),(394,128104850071694),(395,10551929453568162258958),(399,968361891486376071),(403,133605092483219),(404,127008760807558),(412,14499591248083033849922),(413,14832845001),(414,8633490607695070879806),(423,12027664488512367419398),(424,14462706768234112671750),(425,134156727279763),(431,73450914551752541345202310),(432,1035946125889749192),(438,8670996655768945770638),(439,128107534688406),(440,1049452525919731854),(441,10552357352165933514843),(444,127008962429102),(447,193527871668256),(449,12175256455500821782538),(450,12175328513094859710474),(451,12175328519691929477130),(453,1058459725644046478),(462,3468397755758845100058),(463,11437526291494759424041),(467,129207784546474),(468,126452159619177),(470,1058470171273437386),(472,8966135551550222188726),(473,12987070839973459787793),(477,247605539200129040543652315146),(482,14430027943),(483,170157800717126471842226497721177003540511),(484,114363102478471),(491,113260301525022),(497,1094495120403849351),(499,12550660253),(501,6288294709540321106910483858055195),(508,12470404365078758055954),(509,299615947582657213401764790290),(517,1094495670428229779),(518,9003105606939157643476),(519,8929282601847367581903),(520,1089990971021230278),(525,63140865398124028221031242143631999042),(526,13651680614313188261938),(528,981886981669904411),(531,8670987648569691291822),(536,118211594313875),(545,73450766964291902170104012),(562,986406526565638286),(567,986403780672307293),(576,15053106169082238533698),(577,15052993575241854238749),(579,4929204951892284189687453171015738),(583,1026942225773822109),(585,14832844956),(586,4169450606598893985824),(587,121510196510876),(588,2332724719933296820508474810294301),(589,487301631484064890391735115939970007236679),(590,1585329197416046624),(591,117570471193471488694116358),(592,12765628834750780792858),(593,1504264403250921486),(594,3948017612972844769342),(595,355810211233259542),(596,96218408820878),(603,194620672491619),(604,194621209395299),(605,16242262243),(607,15705358563),(608,16242229475),(609,16443482301),(622,108206793631067478386597926),(624,247606446115881703097323814922),(628,1040455773166362759),(634,13208413748962376736809),(637,13282160193960348811304),(638,15638003880),(640,1878064824006098994),(641,63145347823023719496319548222385512474),(657,1058470171944542317),(658,307042076882487431396084695084),(659,13429788193594314162220),(660,3800452647788931833870),(685,13651153627726985224245),(688,842260551895662704),(689,921139219441970303187357958226),(690,16443654356),(691,16443654324),(692,16443408564),(697,6863008500583537827867),(699,837736055037173815),(701,856716772695067061192363753550),(702,28991799358),(703,14351864145614343323654),(704,104580717454789896468922394),(705,14499438098204019736582),(706,14647012050793696149510),(707,14315123789751604543522),(708,2312442300355490579888528234397714),(709,14942159955973048975366),(710,15089733908562725388294),(711,15089887040847405711394),(712,13577348635934461386769),(713,1914089222441615402),(714,3514655),(715,3547451),(716,932356186829086879),(717,307042983687456028022492430370),(720,4243174508307478405146),(721,3394556734617197731857),(722,117570471175457090184601610),(723,3383583),(724,1035907085977919535),(725,981886983817895994),(726,963869287847886934),(727,3547423),(728,14499591230488700059682),(729,247606446115881701997610811420),(730,3187043),(731,14315123807345938333762),(732,1040445877024596103),(733,16309330098),(734,2028404386284037923462673126735878),(737,3350823),(738,3219787),(739,14647165200672710262850),(742,8486322008206566809616),(743,13651113095330943262770),(744,927828394320977935),(745,3800308532600788828174),(746,3547439),(749,1094495670428213395),(751,8117414155484147122321),(752,9798991896),(753,2028448957264014187361744988487686),(755,3547447),(756,423371354281426970),(757,3948026603128125538351),(758,423371354281492506),(759,981902926938300506),(760,13060772240176380764199),(761,511845831598309714870363812961930837426223),(762,1062978719844098255),(764,12215107647),(766,9798991939),(767,3468267139824309649430),(768,777500098112323837167787278395),(769,14942313105852063088706),(770,86871217586206),(771,126453636186214),(772,15052993570294320398402),(774,68173412163607),(775,73450656103665879947215002),(778,3383631),(779,3481935),(780,3514703),(782,3187027),(785,225331384312137681361747558431),(786,3514711),(787,3383643),(788,73450877464594764394635398),(790,3514715),(791,2515266406971510306941989988876316),(793,9798991984),(797,1022419930287661190),(798,85771705958428),(800,9798991992),(803,13577312602188029493265),(804,3449191),(805,10551929453568162258970),(806,100067236364351),(809,936862532081139847),(810,3416427),(811,3481963),(812,120407194837134),(815,968389380820852894),(816,11437499272096421175318),(817,128652659441770),(819,3481969),(820,118207903088787),(821,133605361377430),(823,648586521364127759),(824,3416435),(825,3449203),(826,69823804979453883109982342),(828,94905289007684416478355482),(830,3449209),(831,11585037196439035723823),(832,1026919683100868776),(833,1582191371073917348503010435743750),(835,12322848423038628798478),(836,119857371365409),(837,37783101309060161110409278),(838,1053962723422486682),(839,4612208495364099768382),(840,28186492990),(841,28454928446),(842,28723363902),(843,4237642504136466491770432380115202040134049826),(844,2914833287466285522969),(847,1044962121572802695),(851,13356496664934795034666),(852,1000289707586574404256400736290),(855,2842686),(861,14428987415),(864,8965964399367662297222),(870,117659958239255),(873,103916399558776),(877,3948017612972643303450),(882,1053945129088696474),(887,120409073991837),(888,124808999657623),(893,117659825176744),(895,1053958323832209555),(896,846779546095444138),(904,810742502202261534),(908,12013723782),(911,968389380820680850),(913,100065357119542),(915,102264380375098),(916,37783101309054662612598832),(918,113259496652878),(919,98967590600828),(921,119856566419546),(923,1094478076094685318),(925,14630715485),(927,133605831188693),(929,133605831123122),(930,40380047027809173364739533862785998906),(932,34714767716475112885402438281566097306805923577890),(934,127008023109782),(935,4612095889978104741919),(937,1540348726613663766),(938,1067482319471222954),(941,1425454),(945,1035883993079472151),(956,119854821253149),(963,34156102417216048789192733),(975,85768148754511),(982,1089984367642452046),(985,14429773959),(987,1785946),(988,118209513775255),(989,1053944579131293735),(990,8965680620359905665053),(998,7600896314770914394139),(1007,13208765039629923311714),(1026,1504246261309063238),(1027,1504264403250921542),(1029,196819561537571),(1030,113813011112078),(1032,13245041493941697167374),(1033,1884262),(1034,126451958292585),(1035,991344),(1036,112),(1038,133605092409491),(1039,8486484160886587252763),(1042,3468267126628559306774),(1043,3468267126628559273998),(1044,27716730942),(1046,3468402267056396288026),(1049,86871082934302),(1050,3481959),(1051,34760565381074805980643366),(1053,12987489725869653213216),(1054,1040456873416392902),(1055,118211460325511),(1057,36574175471425634928410672),(1058,1026937277300465809),(1059,1058448728514674830),(1060,91277699689437103546294314),(1063,232747236229651964539936358414),(1064,87971601735822),(1066,968361891486351495),(1068,29922832695026112912244742),(1069,8966135548799832473746),(1071,1044962120431952007),(1072,133603213598854),(1075,16443408569),(1076,14020088512500382261301),(1078,8634062628074900676755),(1080,932341340871843994),(1082,9798991996),(1083,3514721),(1084,3449143),(1086,2892123),(1088,3416379),(1090,33853022344527157685223464),(1092,3481903),(1093,1058470169796755610),(1096,1040432131183337622),(1097,3416445),(1098,120410952876179),(1100,842260551895662682),(1101,1062978718233223343),(1102,932341340804694166),(1103,1035891143395270680),(1104,8634058125027915120782),(1105,12214329391),(1107,2892111),(1108,3416411),(1109,1094503917571162290),(1110,13208413754460270542886),(1112,14020088509751536091181),(1113,8633787858466026315806),(1116,986406526632845459),(1117,846779544618811526),(1120,1094498968963571890),(1121,14295900304),(1122,3383659),(1123,101166882226237),(1124,981886983818403975),(1125,12416630957),(1126,1058470171944501402),(1127,1094498968963571893),(1128,8080642281020750913695),(1129,8486484158686758821927),(1130,247614002861602096447494873094),(1131,102816753819802),(1132,102815948423322),(1133,133605831114962),(1134,2170465435547780508135207559380998),(1135,86869271273502),(1136,91277847263391892178780174),(1137,13651153631026661179442),(1138,1053944579131490446),(1139,27506014208585616442236954),(1140,6862846394640546324531),(1141,118208171532312),(1142,127558852821031),(1144,118211594076231),(1145,711635265403674654),(1146,73450582456316567458594962),(1147,127008760782983),(1148,13208332681418425950255),(1149,3121467),(1150,932333094467453063),(1151,1711436585663037469),(1152,1058466322848465038),(1153,118208171532408),(1155,13825605713),(1157,96218408665131),(1158,1058448728581857422),(1159,927808048926761015),(1161,13651108582383788974135),(1162,986406529451647123),(1163,792729753027223687),(1164,990912328639144083),(1165,128658095792295),(1166,103915594293390),(1167,96218677321870),(1168,127008023060630),(1170,1026919682966675591),(1171,8412526043962652614802),(1172,6863008549519725232191),(1173,986391134678106271),(1174,788217906391597191),(1175,927808051544481870),(1176,96768768532615),(1177,1058466323049865370),(1178,14020088508102268911676),(1179,932356186828955783),(1180,932336942758183047),(1181,1094495120404332698),(1182,13577366650333239574576),(1183,1040449725315760270),(1184,1040455773166624934),(1185,936862535503962271),(1187,120410617782426),(1188,214),(1189,3468267135425726201894),(1190,8412710711340396249223),(1191,8412566580757278351528),(1192,963886330949066886),(1195,1058466322915647686),(1196,842274297200484497),(1198,102816283861146),(1199,120960976576539),(1200,562999986703908926),(1201,2028466290842674116885172300431366),(1202,127007620407462),(1204,13356005721448725102666),(1206,1040449725517127830),(1207,1558314196654440474),(1208,262466865186225991416331493382),(1209,1657386792527913033),(1210,986376289995956366),(1211,133604757151925),(1212,1657386792527921231),(1213,28413114347620815381717014),(1214,27918057534),(1217,14430126215),(1219,932356186828890247),(1220,968389382498762887),(1222,15975159621249294188566),(1226,8966176092744169717970),(1227,96768768688274),(1228,129207784677578),(1229,13208413754460270772294),(1231,1040455772629491847),(1232,12765561280205473407007),(1233,932325396946477086),(1234,129207784538314),(1235,4103505916690493054526937070523963172245274690),(1236,1094503917571063974),(1239,127008023134415),(1241,86441110967250403264249873),(1243,118211594018951),(1244,2535581007851665260734022372622370),(1246,13577366650333239771215),(1247,120960976511003),(1248,1058470171944542412),(1249,14429085719),(1251,837701420219359255),(1252,113652604392412726822567977),(1253,114852565094406983399596124),(1254,14429085767),(1256,1666456664482406450),(1258,1094504467595583690),(1259,1044962121573015718),(1260,67963555842068352477073370509482319890),(1261,990912328102043805),(1262,222108463186019),(1263,62871706699349633019265160),(1264,133605830893746),(1265,1630361895557636173),(1266,262474119626695491017844785186),(1267,127008761258150),(1268,16443318452),(1269,127008022642823),(1270,1089975025887764626),(1271,8929066404872709161106),(1274,1657393389933232205),(1276,127008022716551),(1277,8560329705972183711912),(1279,2535600816102142132265419658395682),(1281,990912328638898323),(1282,8929070911221921120426),(1283,4280162592940142247998),(1284,968376736504135827),(1286,96217066487942),(1290,932333094467485841),(1291,1058470170803519662),(1292,14020088512500852293692),(1293,837769590141607959),(1295,851282596369686674),(1296,1094477525197996179),(1299,1040449725315375251),(1300,13577348635934461657136),(1303,932333094467453073),(1304,120406858768467),(1305,104575551798932480008347677),(1306,8966176092744169619654),(1307,14161338519),(1308,1490998),(1309,66196621656182437750923407),(1311,14429577351),(1312,1058448728716075162),(1313,13577348635934797389872),(1314,792729751819272334),(1315,96218408689806),(1316,70730204169238078947467406),(1317,846776797316358304),(1318,11437499272096421175334),(1319,118211392749703),(1320,13208386729564038815782),(1321,118211392823431),(1322,123615100291544634567647238),(1323,122407096840658888262115334),(1324,986403780672577695),(1325,6715425585332479049791),(1326,986391685037899933),(1327,3948013103325701980174),(1329,8486322025257252274310),(1330,896312544523829383),(1331,120960977551507),(1332,936862535235526815),(1333,1094478076094881962),(1334,1896078671618916402),(1335,1094478076094660755),(1336,118208238706823),(1337,1040428282691272873),(1338,103366643761299),(1340,968376734960574611),(1341,86871888756769),(1342,6936795525814831874208),(1343,968388282986668167),(1344,125908511481958),(1345,815247750492995727),(1347,1094503917638443174),(1348,1044962121573064870),(1350,8043492043707663343646),(1351,842269349196808334),(1352,10469744731),(1353,981884786002575423),(1355,102260017848378),(1357,1277980),(1358,1523770),(1362,968361891486474387),(1363,14631010397),(1365,7932888169051206041734),(1366,8486321992267675230262),(1368,11677458487),(1370,119857371389982),(1371,752189109372567687),(1372,8670987648019868377263),(1373,10604478497),(1375,1058470170803527855),(1376,133605830852786),(1377,1058466322915647630),(1381,1294366),(1382,129207784276138),(1384,846779544618852486),(1385,115459191160925),(1386,113261912137782),(1388,96768767614991),(1390,127008760987814),(1391,68915413334124902462111878),(1392,1026919682966675598),(1394,98967590600824),(1395,13355924648408021327914),(1396,1058449279075877039),(1399,16242221173),(1400,1089970077414260853),(1401,124806650757288),(1403,133049028092016),(1405,819723859510845494),(1406,13872496542763753201720),(1407,102816082641057),(1408,1099011914909573335),(1409,133605361377415),(1410,990912328102273181),(1411,10603716663),(1416,8634121186418619629703),(1419,120410617364555),(1424,4612231017210392854588),(1425,127005338452137),(1426,8080516174183870578843),(1427,1058472918575866025),(1429,100066296061976),(1430,98967590600728),(1432,1026919682631098536),(1436,8486430115490425069607),(1438,8486484121854260568154),(1440,8633913996085943459883),(1442,16241336434),(1443,981870490472726621),(1444,8485749997727039873047),(1445,1035926881885814886),(1446,896335087443214807461178212459),(1448,28454928443),(1449,103365905481785),(1450,118211594313862),(1451,720663361889624199),(1452,87971601793159),(1456,109412398870107956040917039),(1458,1099011913835569335),(1459,14429872275),(1460,792729753027199111),(1461,3383358),(1462,14942425704639981224002),(1463,129207784399023),(1464,109415461452999943349174379),(1465,222109000056931),(1466,10847144907794660253719),(1467,1040455770481934478),(1470,123617129618052973334986786),(1473,111225787617547597250011184),(1474,1914089222441812010),(1476,1058466873409659027),(1477,1504313883555913742),(1478,20106601885204116591857456178595725346),(1479,1058466322915647623),(1480,549957784193497929607120731413282958934050),(1481,37783101309056862575353898),(1482,2535548816574497813501294384840738),(1483,122406174417886809864421391),(1488,27716730939),(1490,932341891634348167),(1492,96768164479022),(1493,1711436585662898236),(1494,932341341542989959),(1497,15369650290),(1499,119856431865872),(1501,129660651740331165289259022),(1504,1094478076094881946),(1507,7018496128474099116123375454617626),(1508,108203104088588605979025455),(1509,7600896314764337471503),(1512,1179664),(1514,810745250980306975),(1515,65976536391703),(1517,1687630),(1518,981886981401468955),(1519,12987435648585908846624),(1520,124),(1521,10469965917),(1522,113260167405646),(1525,1753212),(1528,10604380193),(1529,128656685768782),(1531,6241869848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546038,get4 s2546038 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546038 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4541768547136d 0x91c18a81d1065a 0x6ac27484e709fa 0x1d14183873706ba) (w 0x1d6c0068486862b 0xc1c3144487826e 0x23c19d8315090e 0x642314c49308e6)) (q (w 0x1d1609b88290c6a 0x6c158807b17e1 0x27ac51f83ab014a 0x45c239833b129a) (w 0x1ee2398745022a 0x1ec17685471079 0x31c326875b060e 0x260c239808f090e))) (q (q (w 0x12441a0833b06ba 0x121c1f38983083e 0x23c249833b062a 0x1c0203dc62908e6) (w 0x13f4283824703aa 0x6ac2748b110966 0x6a2063c3070e6e 0x31c3ab800d1526)) (q (w 0x1f3c28b833b035a 0x1f443bd87c90f96 0x23c239807b0f42 0x168a03dc1370926) (w 0x199c4de40c7829e 0xdf4276845b0c56 0x1e2c3c287890f02 0x4dc23987770f06)))) (q (q (q (w 0x18d419e8190822b 0x1cdc15c85f91052 0xf9c09b8307097e 0x124c0478473022a) (w 0x12fc39f88db07da 0x2a7203dc7b700f6 0x8e45c64115811e 0xebc1d2889a822f)) (q (w 0x6b620f83608323 0xcec15b81910922 0x260a158c11500f6 0x34c360845d07da) (w 0x4dc183847305da 0xb6c2a389828573 0x25f445482b910c2 0xcec09b83e70c9a))) (q (q (w 0xac4249811500f6 0xd041a184908573 0x9cc378803c862b 0x1ec15b833b035a) (w 0x107c2128b64807b 0xc5401e82b884e7 0x1dba01ec1150562 0x1b1a08ac7eb032a)) (q (w 0x204426d42b1829a 0x1d5c0ea819500ae 0xebc1d281910a22 0x6b427684b30922) (w 0xb6c38685f90f8e 0xf9c19d82b70f96 0x1f1403d84930f9e 0x1d94047877b0f42))))) (q (q (q (q (w 0x343ab41ad807a 0x6b413984910322 0x23c03d803d0ef6 0x1114442400d826e) (w 0x1ee09b882c807b 0x1eba047ca8d0e29 0x23ec50c41918f5a 0x4dc09541ad842a)) (q (w 0x4be09b812e8257 0x4c2096c1370259 0x4dc22f4131826e 0x9ce09b845c842b) (w 0x12c215bc13708b5 0x4dc21642b9826e 0xc5609b846085b7 0xf0219dc137077d))) (q (q (w 0x4dc1de433d826e 0xebe09b83c2874b 0x213a1dec137104d 0x4dc2ff43bf826e) (w 0xf0e09b857c8783 0x25f2212c1370d21 0x4dc34a442d826e 0x117609b869288b7)) (q (w 0xb7a22fc13713b1 0x4dc41242df826e 0x121e09b8ba088c3 0x1a2a248c1371465) (w 0x4dc41b4493826e 0x15f609b8a068963 0x17b22d1c1370d1d 0x4dc5a845ed826e)))) (q (q (q (w 0x18a609b8b928bff 0x17aa281c1370a05 0x4dc39445eb826e 0xf1e09b83c68c57) (w 0x14a2326c1371295 0x4dc1ce4529826e 0x17a609b85e8873b 0x1682345c13717bd)) (q (w 0x4dc01545a1826e 0x1a1e09b86868057 0x2a2347c1371075 0x4dc3a940a9826e) (w 0xbe09b802e8d23 0x25ea349c1371085 0x2eec22d4137826e 0x1b060ca83be8d2b))) (q (q (w 0x6c636681b10e05 0x4ba00fc01f0365 0x7c408346f18096 0x1cde51f82cc8e53) (w 0x182235dc6bb0679 0xcf2223c447089a 0xe8429a444d868e 0xf8431a86650572)) (q (w 0x1d165a287fe8e7f 0xae23a9c0570679 0x4b23abc3d508ee 0x29c2c647ad81b2) (w 0x1f0645382b88f6b 0x1f9e07a81590275 0x4c203ac075023d 0x16bc1e147ed81a6)))))) (q (q (q (q (q (w 0x10b23ffc1310ff3 0x7c448f48039126 0x203e0ef82de9013 0x11b2219c44d0865) (w 0x2eb40b6444d8206 0x206e45083d09023 0x4b2410c3f30629 0x2b7a30dc61b0b5e)) (q (w 0xa5c5024005800a 0x186e30d833a852f 0x1092411c0490259 0x11cc15c48258ce6) (w 0x1ef623f87bc904f 0x1182414c8030ae9 0x1404216482b816e 0x58c0b3850a8a03))) (q (q (w 0x4c41dc82da905b 0x200c49a4131862a 0x164e2c9845c85b7 0xbba063c37d018d) (w 0x9143804803860e 0x1172182c1eb060a 0x145c41447018cae 0x8c400f822e9053)) (q (w 0x20be23c849c803f 0xae2418c09f04f5 0x6ac5d6483787ca 0x20ee30c845a9073) (w 0x3522c9c37d0b25 0x356096812f016a 0x178a41ec47904d5 0x26840448413006e)))) (q (q (q (w 0x3c316839d0922 0x118422d8595025a 0x366135836901b2 0x18221b4c3950705) (w 0x9aa1c1c43b087a 0x19c42a43958912 0x178e2a985a28923 0x1e12380c7010a15)) (q (w 0xf0a420c7cb01d6 0x97c16f4843931a 0xcd428287969097 0xe8c4ef484d8662) (w 0x20361c6880c909f 0xefa03ac07700e9 0x125c23840778092 0xf6c31543bf88da))) (q (q (w 0x1c5c4de871c892f 0x9aa429c7150e12 0x7c42874855956a 0x3463fc80d090af) (w 0x1ffa09bc151026d 0x22723ffc121160e 0x25241ac88990bde 0x21762cc81510ef6)) (q (w 0x9447e815d0225 0x296423481010e4e 0x1b42cc815108e2 0x1c9c1ac89488227) (w 0xeac1df486382a2 0x6d4431844d0206 0x19644a185990226 0x94506411380da))))) (q (q (q (q (w 0x1b4438813f012a 0xfb40e241b58b32 0xae431a862704e6 0x2174069813307a6) (w 0x250c0ad81130b56 0x44e0a881b50286 0xd640dacaab1139 0x166403689490226)) (q (w 0x2f44a441139596 0x1b40128a0d04e7 0x9c25443ab9596 0x50407f8a0d089b) (w 0x33c2cc806d0756 0x44e0898acb0546 0x4cc568832b1261 0xeae0368a448267))) (q (q (w 0x4ce1d583210265 0x33c09983250625 0x113406741338546 0x7c457f43218546) (w 0x2834190881b0757 0x4cc0a0810301fe 0x4ce03682a3019e 0x8c464815b11f9)) (q (w 0x5441c687271272 0x1c9c529819a8547 0x25409f432182a2 0x1dea226c06d10e2) (w 0x544069810111ce 0xc84195844c8b57 0x142428b87848643 0x122415c8635118a)))) (q (q (q (w 0x56c1e986e90f16 0x9c47e8a690286 0xa8c39387830046 0x754119837702a2) (w 0xa8e03683210462 0x2272190c3e50f09 0x1ba419085ab04e6 0x50c0ae815b0d46)) (q (w 0xddc09982a3089a 0x2f6c56581510226 0xbc51c41139562 0x17e2089c1130267) (w 0x44c0908273805e 0xf441d183ce8227 0xc860ae8a2e8547 0x1eb2195c3191091))) (q (q (w 0xba408943a382a2 0x2a609080a885d3 0x126206ac31b01a9 0x54406c431d863a) (w 0x126618c85d281b3 0x1d6a023c0c7008d 0x130c2a640c780ae 0x73c03583708b57)) (q (w 0x99e1ad885f04ce 0x5e21b8c84514fd 0x22c22e9c1f5147e 0x19bc38e46e985f2) (w 0x2fac1ca81a28cdf 0x1eb65b586348347 0x1d92424c0ab0d95 0xdfa42ec6cf0156))))))) (q (q (q (q (q (q (w 0x3ac3bb47ad8f5a 0x7a431c7090f42 0x9dc2a741ed83da 0xc03748658812) (w 0x1fe63fc812c90d7 0xcea2fcc5f910a9 0x113c3654855824a 0x19f440a856e90df)) (q (w 0x2bf438d467d884a 0x11ec06c48158e26 0x21c623c87b081b3 0x21ce38b80570f55) (w 0x1e8243dc10b0235 0xf6c5f9487190e2 0xb2243fc5370a66 0xb1e2248451058e))) (q (q (w 0x111422580bb1755 0x2540b7854e8177 0x260c21a846b0e32 0x25c13f42c9880a) (w 0x11461be833a8893 0x1d92441c1df0bd1 0x20fc16645738ae6 0x126e24d84d8859b)) (q (w 0x3740fd821903c9 0x142449e801301be 0x231433382dd0942 0x18d431c86150c4e) (w 0x1ad44838517093a 0xdf424483b50d4a 0xed4483826a81bb 0x185422840df8912)))) (q (q (q (w 0x12743c3863501ba 0x12241da86b5120e 0x55406f40dd8286 0xbc06e80cf021a) (w 0x38407686b481bb 0x11fc06e86a305f6 0x37e1f682b681bb 0x3b60e181bb09b5)) (q (w 0x279a0e1c4bd04d1 0xd5625e8355078a 0xf161ff8b550e85 0x1a963c184b50f01) (w 0x206a3c3caad0ed9 0x77c1954887804e 0x7a62e581e8911b 0x2f02447c8611481))) (q (q (w 0xc0c53548978606 0x100c2478a029137 0x3dc5ab89748807 0x123e46f881481ef) (w 0x205635a80490e2d 0x24ca329c01d0ca5 0x852450c099012a 0x11b4553485590aa)) (q (w 0xd4c40e48a588e6 0x20764c1894886a7 0x2dda106c0230419 0x2b72453c8f70356) (w 0x13f2457c4e503a2 0x14020e9c37503a6 0x1d54287437587da 0xcac5cb8b728eab))))) (q (q (q (q (w 0x622458c1df05b2 0x5d42da8b970932 0x22c411c823b0b0e 0x1c5a0c4c1df16c2) (w 0x16aa249c71d0926 0x55c00445ab943e 0x22c605e80c311d6 0x22d64a0830f0ce9)) (q (w 0x1b7245bc2a30689 0x2a0445b48bd8156 0x21f415b48b786ae 0x1d6c01788a290fb) (w 0xbc1d580ce9147 0x23221d5c2591146 0x30c09f814102b6 0x23260ad8aa4917f))) (q (q (w 0x2b84108889b0981 0x1fd2108c1f1121a 0xbf427048db889e 0xd404680ef0382) (w 0x142429a85790026 0x128415b882d109a 0x199c44982dd08a2 0x18dc30a8627118a)) (q (w 0x4840a886350c72 0x2a9c1d588a3042e 0x574483845302b6 0xbc12c80cf076a) (w 0x44c1be84c904e6 0x236c24e80ef8a2e 0x2a9c0a183ab0226 0xbc12c80cf02b6)))) (q (q (q (w 0x125217ec45304e6 0x56c55381430a2e 0x964067811308a6 0x236c24ac273005e) (w 0x125217ec2fd0756 0xeac36b82b901de 0x114c0ad8aa70286 0x44c1da815d120e)) (q (w 0x9cc0178259019e 0x37435940ef85fa 0x33c0ae83ab0226 0x376139802f04b2) (w 0xdf416e89cd056d 0x1854089894911b6 0x50c15c86350c4e 0x3741ee802f019e))) (q (q (w 0x33c0ad8aa70226 0xeac12c8453005e 0x2b9c39e40dd84e6 0x1bd217ec16302ce) (w 0x1b8c375869b008e 0xeac089815101ba 0x56c553815d0286 0x9cc0178259019e)) (q (w 0x11e07786d908a6 0x4bc0958045093d 0x57409e404582a2 0xafc1e040dd80c6) (w 0x96603488be81df 0x116c43b8757088d 0x125601289008757 0x39423080890629)))))) (q (q (q (q (q (w 0xcea250c45b0c5a 0x11ac1bb84730f82 0x209c234447188e2 0x186c2d383770c6a) (w 0x11a623880d3025a 0x11c6011801d108d 0xe52270c2c50559 0x2cc09845a787b6)) (q (w 0x1ed4223413187ea 0x73c0e384e687eb 0x73e0a586f0838f 0x171c12d83f10a89) (w 0x166c32d865d0afe 0x80c0e0852d0a4e 0x19341b380370026 0xf0c2ea8a51044a))) (q (q (w 0x10b4338845d106a 0x80e25a87010732 0x96e36f80470d9d 0x20a21ccc4050c01) (w 0x20ec16e43f18aa6 0xad625a82b485bb 0x139e02586bb0de1 0x16da293c9a90e89)) (q (w 0x1782296c47508ee 0xf1a2cdc31f154a 0x128c36c43c783be 0x1ffc16b84988b8f) (w 0x1b2c0528057055e 0x137c1a389010872 0x12cc25e86d5032a 0x1b1400183e311ea)))) (q (q (q (w 0xf0c2f384050d8e 0x171a1f1c45d106a 0x24cc1bb86cb00ae 0xf8c2f080fb1276) (w 0x1014017845b0c32 0x95412e818887c7 0xf1c2ea865704be 0x1d120c4c3c308ba)) (q (w 0x257c28042559182 0x29f212ec25f1096 0x10e6017814317aa 0x185c28880571715) (w 0x29fc2ff86d70d96 0x1b0c0f985e10312 0x1b1c12580fb00fe 0xcb42ef811f00ea))) (q (q (w 0xa5414d829f018a 0x1b4436486bf0306 0x1b7c0178b2b0d8a 0x176c38f40758db2) (w 0x1d403fc567080a 0x50c2cd86bd005e 0x1d4186807e80eb 0x1d60a1859b005e)) (q (w 0x1b0c01583e30dad 0xa5419680c50496 0x1b642b488670aca 0x1d4239848d0986) (w 0x1b7c0178b2b0aa2 0x1d60a1859b0d7a 0x1fe202865f0a99 0x225413f40fb805e))))) (q (q (q (q (w 0x294077411f8892 0x101c05084350542 0x2841ba871e8143 0x1d14363825f023e) (w 0xdd432f40a18d8a 0x28407e82ed04a6 0x2cac07d87450aa6 0xbc36e86df0b36)) (q (w 0x11144ff80808143 0x19ec2a9856f095a 0x282040cb6b0d0a 0x1392050c14300ea) (w 0x19f4339825713a2 0x1d142a984250102 0xafc0e481d100fe 0x1b7421c824f065a))) (q (q (w 0x1b2435f86d90142 0x1b7c0178b2b0d8a 0x1d40a1859b0d7a 0x153421885aa80ff) (w 0x28617a84050732 0x2c842a180d31461 0x1d142a9825f0b42 0x10942cb86730142)) (q (w 0xc1c36386dd0786 0x1b1403a807f05ea 0x50c36f802f1656 0x1fe45c85e080eb) (w 0x50c03a8bf101ee 0x55418f807e80eb 0x1d60a180751576 0x10ca03fc31f0bc1)))) (q (q (q (w 0x1b641ed845b0c32 0x10c031809d0d96 0x1fc05e813f0276 0x50c0178b2b1576) (w 0x294478875280ff 0x116c3ff83ed0c32 0x1b1402b83db00f6 0x161a050c6bd005e)) (q (w 0x16942f682a90512 0x8ec0fd81dd0b7a 0x1b545a485290932 0x1ffc05280b512da) (w 0x179c36886c90d7e 0x22b436e40ef8786 0x1b540ca83d1068e 0xddc0778043127e))) (q (q (w 0x19241f6862d042a 0x1b14212807b08b6 0x3ac0a1802f1656 0x28436580750d9e) (w 0x3ac0a1802f1656 0x1b6435e80750d9e 0x2860a1807f0b36 0x1684077c11d0e89)) (q (w 0x13b45c140fb81d6 0x176436a867d0482 0x7240fb85b1150e 0x1b4435f81b703a2) (w 0xafc3618b6b0cca 0x4744bb8b2c823b 0xafc46580810e8a 0xbd417c82f7065a)))))))) (q (q (q (q (q (q (q (w 0x11e403d83ed01f6 0x1b0c12586d90dbe 0xb4c03986c90d7e 0x10b42cd86bd01d6) (w 0x1fc36e80750d9e 0x50c0178b2b0d8a 0x3ec5fb80a081f7 0x1eba050c0750d9e)) (q (w 0x1ada07dc6b70096 0x1b0208ec71b029e 0x1243fe87f1047a 0x7de2a78744823f) (w 0x230438084b50e89 0xb9c3fa84bf1036 0x44c3f781d503e2 0x1ac1e88377076a))) (q (q (w 0xc3c5d6424186b2 0x294c08542418482 0xd6403580031202 0x15042b888008217) (w 0x117433986570a0a 0x97c25a85a1084a 0xaec47a87710e8a 0x1fbc3fa84bf1036)) (q (w 0xc06983b50226 0xd6403583d106ee 0x42e120810b0f12 0x4b4017804314c5) (w 0x44c069845b0b2a 0x3fc38d8003076a 0x51437c424189ae 0x3fc38d824104ff)))) (q (q (q (w 0x20ac3b8424181f2 0x289c44887bf052b 0x1c6c13f82410fde 0x25404d80ff01f2) (w 0x9061da811301a6 0xa5213fc8390c81 0xed408980d3005e 0x9fc320810b0f7e)) (q (w 0x1b4097871a84ff 0xa561da81130086 0x210a14fc6d305dd 0xed408982eb04a6) (w 0x62c01787710da6 0xa845d686408543 0x8ba150c29f0482 0x19043f182410452))) (q (q (w 0xa52114c91f00d6 0xabc2f28595029e 0x44c1798253117a 0x1adc036871b076a) (w 0x1904120818b00ca 0x6743b8891f00d6 0x2dc3df419d8452 0x1c6c00f896d0542)) (q (w 0x2b943b8889d041e 0xa441388719013e 0xc1208a7505e6 0x1ac0bc401f833a) (w 0xa441778ae5123a 0x9fa107c01f033a 0x92c35b4229803e 0x8a436e814b0483))))) (q (q (q (q (w 0x52e00f820f132e 0x1dc415080af0db9 0x20e408581a70f7e 0x1c6c04181f9046a) (w 0x7c0ce820f0296 0x1fd452f87ce803f 0x1b4c0cf822e8107 0xbbc14887e3124a)) (q (w 0x27b2085c2f310c2 0xbbc001810b005e 0x52c53a86408297 0x195c15a87fa833b) (w 0x1fbc3d7880108ba 0x69e00f810b0e8a 0x1fd40d3868d0f9d 0x7c0a58641013e))) (q (q (w 0x11cc2bc8800834f 0xebc1a587bf059e 0x84c57288090086 0x2ae442b83770a2a) (w 0x186434281a7157e 0x1fbc3d7845b16d6 0x9b408584c1003e 0x67417a814b0c82)) (q (w 0x1a3428a8856834f 0x18dc3e788930af2 0x2f8c400868b008e 0x2c1c0a1815d060e) (w 0x67417a81a7019e 0x1904138809f0ee2 0x52c08584c1003e 0x7c414f410b85e6)))) (q (q (q (w 0x52c593810a8297 0x2ac0e7414b83e2 0x191c33686dd0b5e 0x217c275831b0ff6) (w 0x2ba411b801f0f5e 0xbc0f887710d6e 0x13045b7419d8e36 0x69c1378926834f)) (q (w 0xb8c574809b0fc6 0x174010819d0296 0xb8c04d864100ce 0xc0c492409b8296) (w 0x1f8c037886b132e 0x7c404d82eb003e 0x67603381f88137 0x116c2ca81450259))) (q (q (w 0x17432080f90df2 0x1c6c06980430136 0x674139814b033a 0xbc3b8409b8296) (w 0x11043df414b960e 0xba43e7868d080e 0x33c0ad86f90dba 0xed43fa8043005e)) (q (w 0x190435b814b0226 0x52c0338061033a 0x27c495414b8136 0xf7c3fd41a78d1a) (w 0x101c0a181a2839f 0x20c346886d07ce 0x1ebc32086b7039e 0x1b40338061033a)))))) (q (q (q (q (q (w 0x1860a5809b0086 0x2dc37c81450779 0x101c04f87bf12ba 0x1a340178771020a) (w 0x1c6c0a58043020a 0x19020a2c09b00c2 0x26fc4d9419d80ba 0x11cc30b85950d0e)) (q (w 0xf74135845d08b6 0x1ebc38d814b0086 0x5140ce811d0d6e 0x28843a2414580c2) (w 0x20c1ed87fa833b 0x5143d7814b0086 0xa7453740838136 0x9dc134854b0e86))) (q (q (w 0x282445e87708137 0x18438d8bd70f7e 0x1ac320801f0456 0x4741de41458106) (w 0x20c03281450e36 0x20e021814b00c2 0x1fe208ec37d10a9 0x55c2f0414580ae)) (q (w 0x11f428f85a28297 0x4c607281308347 0x210a0e7c30915e5 0xc64425825f043a) (w 0x83e202874483f3 0x1d12109c26f0e89 0x15243a242298a96 0x9a62a687448457)))) (q (q (q (w 0x1d12137c4bd0e89 0x14e425d427190c2 0x9fe2a3874484ef 0x1d1213dc53904f5) (w 0x10043a2429587fe 0xa7e2048744853b 0x1302150c93b0e89 0x26543a242b58a72)) (q (w 0xb3e29c84108577 0x1d12171c9d50e89 0x28d43a242e7881a 0xc2629c840e85d3) (w 0x1d12187c5db0e89 0x233c3a2431b91ea 0xdd629c89ee86b3 0x1d121ccca6f0e89))) (q (q (w 0x2b043a243df93c2 0xffe581874487c7 0x2bba200cb010e89 0x14e457b44058a72) (w 0x103629c8af08813 0x1d12207c85b0e89 0x14e420e44118cd6 0x360068744883b)) (q (w 0x1d121d8c3b10e89 0x110c3a244318c1e 0xc9e19387448867 0x64221cc7bd0e89) (w 0x102c3a241918a72 0xa5e29c82968817 0x1d12221c5391409 0x2a1c3a244499156))))) (q (q (q (q (w 0x12b62dd874488fb 0x1d12164c2c90e89 0xd543a244bb90ca 0x12f644b874486ab) (w 0x1d12260c89b0e89 0xd4c3a241c38386 0x130e447874486a7 0x20c21e2c3c50e89)) (q (w 0xd7c3a244e58a72 0x26e04d874486bf 0x89433181df0e4d 0x22fa275c13f0086) (w 0x1ecc254451180ce 0x19e03380c3027e 0x12a607f816f16dd 0x2bcc59382b50985))) (q (q (w 0x7c42548291060a 0x22ea254c06716de 0xe6603383250732 0x6d6033806d0369) (w 0xbc46881a706e9 0x113c03041a78952 0x17bc023887480c3 0x96c0308141017a)) (q (w 0x6d40d38aa70f5a 0xe640ad814300ce 0x240c22788ea80c3 0x186030813b034f) (w 0x6d6023847f0db5 0x226409a80d310ea 0xaf439684a90cc6 0x18603080ff00ce)))) (q (q (q (w 0x9f2033c6af0629 0x38423f82fb0a06 0x96e203868c81c3 0x2e1213ec25f0781) (w 0x141a17dc45d096a 0x117432b8593167a 0x1e0c25887808733 0x12a6243866488ff)) (q (w 0x1d72281c4ed14a1 0x141e3c187811792 0x129a29cc25f101d 0x9bc5b745478362) (w 0x152e02485288a93 0xab404382870b11 0x2dd415442878552 0x344381454d8556))) (q (q (w 0x18f22a7c75d0eca 0x7e43ff45658292 0x63411d822283f3 0x49e09385a50b0e) (w 0xa2418082010441 0x6942a0456785aa 0xa2c2f581d7096e 0x162c32185fb0ace)) (q (w 0x49407181950326 0x7e41e082af01ce 0x165c2f385d504be 0x49621286730786) (w 0xa3452685f10a81 0x162c09386430512 0x168442581d703ba 0x2d40588123101e))))))) (q (q (q (q (q (q (w 0x17542f38673024a 0x48e12f83c3084a 0xc6c12a80970821 0x64e2c68446824b) (w 0x46c149809104f5 0xa5c196425585da 0xfcc280428b805e 0xa4e0808726851b)) (q (w 0x17d214bc51705f5 0x2eca18dc4d3099e 0x9e60c384ad04f2 0x138c3d283470221) (w 0x134426787d51502 0x18245be85f28223 0x180c2fd82fe89c7 0x25cc1bd80db0402))) (q (q (w 0x258403d87111486 0xb9c1f680610222 0x272c2af855d1766 0x1f1423c802b05b6) (w 0x13141a184d5099e 0x19943f182d30f26 0x117430b8b6b0d0a 0x6140c0872f0a2e)) (q (w 0x100437d4111830e 0x1cbc26a84cf1396 0x1f8c0c381850302 0x2d3216dcb6b0d0a) (w 0x11cc24486f3060e 0x145c216865505b6 0x61c0c281810e5e 0x27d408b82a885b7)))) (q (q (q (w 0x654521897304a6 0x2d2c2ae84ad09da 0x1d6c4fd802b1396 0xb6c3e2811108f2) (w 0x134426284cf0a2e 0xbc3b487930e6a 0x61c0c281810e5e 0x2dac34286650fc6)) (q (w 0x1822088c3c30bce 0x8ac2c683ef0896 0x25bc1f6808d0066 0x135426787c512c2) (w 0x1cbc3c98735098a 0x2360c381850302 0xf6c222844b09c5 0x4c046831b0f4a))) (q (q (w 0x65411c89f5115a 0x2d2c24c832b09da 0x1d6c1bc81d506ee 0x1f6442b850f0a1a) (w 0x175432488a90222 0x109421686650cf6 0x13142678b6b0786 0x1da43c9873509a6)) (q (w 0x6140c0872f005e 0x2363ee87e3030e 0x215c0818391077d 0xed43ac87c502b6) (w 0x296c18c8047019e 0x134c1a084cf0226 0x604397802f0ed2 0x11e0468187030a))))) (q (q (q (q (w 0x2a0425a840d0a81 0x1dfc3b4827904be 0x11c49484250ce6 0x6040c3802f030a) (w 0x61c0c286fa811b 0x1ba45ca40cf8302 0x10140d4886909ee 0x1e4c39a84c50fc6)) (q (w 0x24a424b81c10d0a 0x33c04687a512f2 0x9e43bf84870cca 0x1cbc28b802f008e) (w 0x1f740c381850302 0x15bc16180ba811b 0x13b42f1867b0d0a 0x1e4c39a8a81090e))) (q (q (w 0x24a43bf87dd0ed2 0x11c13c84050fc6 0x27043e28479005e 0x133c1a0808d0fb2) (w 0x61c0c281810e5e 0x2ec14685ac8177 0xd0426789c10f8a 0x6040c381851252)) (q (w 0x1f643bf876904be 0x11c13c8405011a 0x26e44bc408d805e 0x1e4c39a82c10ada) (w 0x61439784450ed2 0x19ec4e48181030e 0x10143bf84870cca 0xf6c017804704f2)))) (q (q (q (w 0x112c3ee808d0f4a 0x23b43ea408d8fc6 0x179c0468afd149a 0x101424383c30cf6) (w 0x1dfc49482790fc6 0x133c0c387dd008e 0x1da426881850302 0x8f42a54047805e)) (q (w 0x2943f680c0811b 0x21f415c40bb8086 0x33e02483bc8183 0x124a088c11f0d71) (w 0x1c5434e871707ca 0x1de11e8076822f 0x302088c1110ee5 0x194c1e883d306ee))) (q (q (w 0x332060c01d004a 0xdc406440cd805e 0x33414a802f0132 0x53c03b411f808e) (w 0x1c3435587cb11a6 0x44423c80c080ef 0x2fc405285f900ee 0x149c08f83ed0eb6)) (q (w 0x20fc21783d30046 0x33404c802f0192 0x1dec02285b68047 0x12143c887310f86) (w 0x2edc2ca842108f2 0x9ac22d84610832 0x2941da81130bf2 0xd8c1e9811f17e2)))))) (q (q (q (q (q (w 0x10bc00e82a3068a 0x11c4066883f052a 0x26401780c90046 0x2ad40604023808e) (w 0x230c41f40458e1a 0xb3c04c802f0192 0x1de066842f0046 0x1e743a587e50325)) (q (w 0xadc3a784770dbe 0x18b401987b70942 0x44c22d83bd08c2 0xf4c00580a5076a) (w 0xf441bb807714fe 0x324022842f003a 0xfb40668099005e 0x1de1588704808b))) (q (q (w 0x1c72060c0eb0b41 0x3061bb80c112c2 0xb4c06082f510f5 0x3063448abb0286) (w 0xc1c08d80d300cd 0x2aec34480c100ee 0x50c21183b50226 0x32400e83d106ee)) (q (w 0xbc51c8099083e 0x8c21782cf008a 0x144a011c3ed019a 0xe3400e816b02de) (w 0x10bc04c80231202 0xdd44744023819a 0x1c8c30384b50a8a 0x7405d866302d6)))) (q (q (q (w 0xf44022c09907da 0x116c21285950ce6 0xed40898a371282 0x8c1078277005e) (w 0x1ada033c0cd085e 0x192404686b30a06 0x4ba046c195084a 0x2ee35a8815029e)) (q (w 0x306358814f019d 0x2ec060808d1471 0x116c2ca80a50eb6 0x2ee485850a811b) (w 0x3c42c68483106d 0x2ec3cb86b30fe6 0x13340b2826104be 0x2dac31a857d0a8a))) (q (q (w 0x10b432a84250ce6 0x9d425a88128177 0xef423080330176 0x2504052800b17e2) (w 0x2e1da811304ee 0x28e4005816b0469 0x16543398045011a 0xed4089845b084a)) (q (w 0xddc229809907da 0xff41c4834506c6 0x9dc0338a371282 0x334107802f0046) (w 0x1141e7400b808e 0x116c21285950ce6 0xed4089800b108a 0x28dc4a083fd085e))))) (q (q (q (q (w 0x83c017802304ee 0x1c12005c047019a 0x142c12f81d506ea 0x22cc33986550a8a) (w 0x1c543898425085a 0x28dc4a0800b0e06 0x9dc033837708ce 0xfb41da8113041e)) (q (w 0x8c066802f0132 0x2ad4015871c8017 0x181400e881a808b 0x334005842f0132) (w 0x259445b40678046 0xb3426b8a370e6e 0x109412f8a6c811b 0x198c3038727096a))) (q (q (w 0xe4c4c380c88177 0x10bc167833f0132 0xbc01180cd0016 0xef4021881a8183) (w 0x2fc4067c3b50226 0x8c005842f014a 0x33a088c0cd00ce 0x8c005842f014a)) (q (w 0x322067c0cd00ce 0xf2c1c9884f0036 0x2c217802f0132 0xa5408888450046) (w 0x33c0a180cd0182 0x200c393401b808e 0x12643ff81df01a6 0x174c33186070aca)))) (q (q (q (w 0x1d6c00d8043003a 0x19c0118099014a 0x3340608295011a 0x6e01780cf1472) (w 0x44400d80651035 0x33421780230016 0x1c8c37280ba8017 0x119c04687b9057a)) (q (w 0xed4089820f07fa 0x30c017809907da 0x258443a401b8016 0xed408980238bde) (w 0x30c1bb809907da 0x20da00dc00b0036 0x1a843b286e708f6 0x6c4a440678ede))) (q (q (w 0x6c1c680228037 0xed408989490186 0xddc005809907da 0xf4400e81ae8037) (w 0x10bc4a84023805e 0x5ba046c02f004a 0x26401183d1003a 0x2c00d808d0b32)) (q (w 0x1c9c0ef8498803b 0x4e428982f30cc6 0x5bc38c83d10086 0x181c017872302d6) (w 0x16643ad8099003a 0x24dc005801b011a 0x2e046801b0016 0x181c33181950961))))))))) (q (q (q (q (q (q (q (q (w 0x11c1a2401b8e46 0x8e02382ba803b 0xba2003c047000d 0x11c340408d808e) (w 0x2ee02389248133 0x2cc2060c047129d 0x11c21840c9808e 0x33e0238432819b)) (q (w 0x2112002c0470009 0x11c1b64111808e 0x4e60238210823f 0x1382023c0470805) (w 0x2dc34840af815e 0x2c3a641818f1e 0xcd44894185935e 0x110436441878666))) (q (q (w 0x2c1c03081938f1e 0xcd419788f88353 0x6bc0c28794835f 0x64c18c84250c92) (w 0x20ec40341938ea2 0x1e6418c8331065e 0x64e3a881930f1a 0x1e6a0c3c825030d)) (q (w 0xcbc21286491336 0x1e643ca81af866a 0x61a089c3b50226 0x5440d7418782a2) (w 0x6be3ba87990f2a 0x10c29588471099 0x137c1d788050316 0x192430b865709b2)))) (q (q (q (w 0xcc4197842508ba 0x1e643ca8193066a 0x44e0d781130f1a 0x44c0d4c1a90325) (w 0x6a43ba4113835e 0x6be22d81a982a2 0x8460f888390bf9 0x117432b89690f39)) (q (w 0xcc4108822b8f2e 0x44c0d48799066a 0x61c3ba42118326 0xc543c841878422) (w 0x29444e80d30202 0xcc40c086910e0e 0x18b431281930666 0x44c0c0c185035e))) (q (q (w 0x44c0c081868423 0x61e403878c8303 0x1e64198832f0302 0x17f20c0c1af0c32) (w 0x9bc0c98211133e 0xcbc0c381130302 0x6bc30c87990662 0x1e6419a83310456)) (q (w 0x152409241138352 0xbc3af418184de 0x3a409641138226 0x29c06b418780a2) (w 0x73c06640a78226 0xe341d68b8e81af 0x16c0a041939382 0x2f443a405b8186))))) (q (q (q (q (w 0x118c21a41a98186 0x181450680c6835f 0xa82063c0430e5a 0xc7c32041cf871a) (w 0x3ca108c8c902b6 0x5f40f640f382b2 0x76490801c82fb 0x2361ae83550119)) (q (w 0x9bc14f83c50045 0x7414a84348047 0x234011816a803b 0x76137801d074e) (w 0xeec05a80ed0555 0x1c0428281ff03ca 0x195425a853b08b2 0x10943248879085a))) (q (q (w 0x3b608980e501d2 0x7b6279836509b1 0x2a74451806104e5 0x25220a8c94902a2) (w 0x4944a4422b80c2 0x9ce0618948847b 0xf0a13cc15108b5 0xd9416e428d82a2)) (q (w 0x44c0a884ab0a5a 0x160c1ec83508543 0x186405a833b075e 0x544089845b077a) (w 0xaae1b789d68547 0x7215bc4b50fe5 0x654057401d817a 0x54411140af82a2)))) (q (q (q (w 0x8860a882208447 0x89210fc151043d 0x544095422582a2 0x4be0a8812e8257) (w 0xab2096c1510259 0x54415442ad82a2 0xabe0a882ae8553 0x237215dc1510779)) (q (w 0x5441e042cd8226 0xb6e0a88622859f 0x1092173c15116d5 0x54421642e982a2) (w 0xc660a8845c85ff 0x161218dc1510949 0x44c000432f8226 0xcc6089858a8003))) (q (q (w 0x269a199c1130b19 0x44c31743358226 0xd060898602867f 0x18221a1c1130b6d) (w 0x44c19c43458226 0xd46089857e8673 0x117a1aac1130b05 0x54423043638226)) (q (w 0xdbe089841a86db 0x295a1b8c1131371 0x44c52a43798226 0x79608981e486f7) (w 0x1a5a1c4c1510961 0x54413543918226 0xe4e0898b6c84d7 0x2c821d6c1510b45)))))) (q (q (q (q (q (w 0x44c24043af82a2 0xef60a8862a8777 0x16921dfc113172d 0x44c2de43c18226) (w 0xf16089849e8787 0x19321e7c1130a49 0x44c24143ef82a2 0x3c608980f087fb)) (q (w 0xe72102c1130409 0x44c18e439d82a2 0x22e089808a863b 0x1a4a015c1510055) (w 0x54403d440182a2 0x100e0a886f080f7 0x352202c113088d 0x5442f140d58226))) (q (q (w 0x107e0a886948837 0x1c021c1c1130705 0x5442c9442382a2 0x36608980d8884b) (w 0x1a0a1cac1510729 0x544280442d8226 0x10c60a887ac885f 0x342163c113058d)) (q (w 0x54441140d182a2 0x44c0a883aa8867 0x98e08982628757 0x1282220c15108d1) (w 0x5442d3444782a2 0x44c0a8818888b7 0x68e0a881a28313 0x80e08981510405)))) (q (q (q (w 0x14b20a2c1510289 0x44c1fa445d8226 0x9760a8825c87eb 0x139a16ec15105b9) (w 0x544098445f82a2 0x44c0a880808263 0xfc60a883f08103 0x6a1e3c113078d)) (q (w 0x54408b401b82a2 0xa5e0a88296822f 0x153a022c1510089 0x54413e446182a2) (w 0x118e0a8883c84fb 0xe6217dc15105f5 0x544470439982a2 0x11a60a8847e88cf))) (q (q (w 0x49a143c151050d 0x1532093c11302a2 0x544091447b82a2 0x54427541138226) (w 0x61e0a881868247 0x1442076c15101d9 0x52406c406180c2 0x5461e983bc81b3)) (q (w 0xef637083950e39 0x299c0b78b890029 0x11fe253875a802b 0x492240c20f08d5) (w 0x7fc0f244838976 0x52e0a5800883ff 0x161a249c90f0f5d 0x1742f0449786a2))))) (q (q (q (q (w 0x252202eca8317e2 0x24c409f8bf10142 0x8c4486816b0d8e 0xf7a02ec14300ba) (w 0xafc147808104de 0x2aec0d9830d065a 0xbc35f88510466 0x1b7c36c828102fe)) (q (w 0x1b7402e80030286 0x1b40328bf080bb 0xaf202ec6cb00ba 0x53c38b417f956e) (w 0xf6c220414f8d6a 0x80e10182fa8367 0xb6c21e843b12c5 0x16541a583f30262))) (q (q (w 0x4c613c862d0c4a 0xa3216dc0d30259 0xf0422e434b8bce 0x1f942ca81870896) (w 0xcca1efc4790e96 0x3c1fb83450702 0xdb403d839d042a 0x9e431680db083e)) (q (w 0xfce069807a8703 0xdb402a80e50665 0x1d9c1d580a70576 0x9e42ca81870e42) (w 0xcec1cb826a814f 0xe5e13c861907aa 0x4c1b2835108b9 0x39422b88050676)))) (q (q (q (w 0x11e420d433b830e 0xfde22283428757 0x9e42ca81870782 0x5360a68aca883f) (w 0xc7c43a84790e65 0x1ada21dcaa5176e 0x55c54d844f0422 0x4fa0a6c14d02a6)) (q (w 0x49a0a9c1431162 0x212c2ea82f703ba 0x44c0fc828d0b42 0x1682093c02f1472) (w 0x28e4089812705f2 0x932089c0eb005e 0xbfa093c02f1196 0x1b1c17a86df01de))) (q (q (w 0x1b3c1278959065a 0x55e257840081df 0xddc28a82e30dad 0xf6c251853508a2) (w 0x1b540c286cb00ae 0x9e4332861902ae 0x1d6c11b86cf05ce 0xc3436c832d0496)) (q (w 0x1af436e80ef165a 0x2fc4093814300ea 0x9a2077c14d1576 0x1b1a0fcc29b051e) (w 0x5345f880a18142 0x2bf411c82868423 0x2a2436a819502ae 0x1b440db81d10392))))))) (q (q (q (q (q (q (w 0xfca0abc2bf0d7e 0x7e446b824d87da 0xb4c40c815705a2 0xa3433d85e70422) (w 0x28e436e875b05ce 0x1b7c23c80ef005e 0x55e0a680750d9e 0x174114891b1035)) (q (w 0x724168829b051e 0x55c12580650466 0x53403a802f076a 0x46a02ec0ef17e2) (w 0x46e14c81f9049a 0x24c03d80d3007d 0x9a201fc3ed052a 0xfc32f836113d2))) (q (q (w 0x2cb40e881c908fa 0x18b408e86d70236 0x3413c84af0c32 0x1af40a1805d0d96) (w 0x2fc455d8127005e 0x1b3c36f847901de 0x282006c14d00ea 0x2aec0a6800d060e)) (q (w 0x11e40d6400d97e2 0x1b1c36f80eb04be 0x2e4201fc2f5060e 0x112c2228afd0682) (w 0x19ec339852104ae 0xba41d580810346 0x11e42a9802b05ce 0x1b4415f86d90dbe)))) (q (q (q (w 0x1b3c36e800d0d7e 0x6dc0178a3900ea 0x53455d8127165a 0x2cb4127832d17e2) (w 0xfc5f881270286 0x2aec35e86dd001a 0x28e40a680750d9e 0x14842d9405d805e)) (q (w 0x2041d783ab0586 0x1afc36886df08f2 0x28e455d86d9021a 0x1b643ad8113005e) (w 0x1b440a1832d0496 0xfc0868bf10d7e 0xbc51c8abb0d7a 0x24e133875a807f))) (q (q (w 0xafc35f80810dbd 0x1b740068281007e 0x1b6402e80750d9e 0x1fc0aa400d829a) (w 0x54c51f814a807f 0x3401f8aa50b36 0x161a006c143029a 0x7742a08351099a)) (q (w 0x21640b1825f03ae 0x1761aa860a807f 0x65426e80a50559 0x1fe244841a80eb) (w 0x2061cf89e50a81 0x2860b7816d07c5 0x1c52077c1110799 0x1d6a086c7051106))))) (q (q (q (q (w 0x1943ad4113845a 0x4763dc892a8237 0x3d4061816b1005 0x49e0ac87e714f2) (w 0xb1413e817b0141 0x52e39387230c82 0xddc23989db0875 0x18c39684a3093a)) (q (w 0xc7c039800d0086 0x52a039c159154a 0x1cc09f859b014a 0x17fc13c861710ee) (w 0x2a9439380f30c66 0x49c079c159063e 0x16e41ad8a48824f 0x3600689488297))) (q (q (w 0x1ee1b689c300f5 0x11dc19d841f06d9 0x112c13585950c32 0x1cf43d483db04f2) (w 0x5363f9800d0fae 0xdea0a9c3db04d5 0x1eec157415580aa 0xa3415d85e70086)) (q (w 0x566072836c82af 0x68e00880130711 0x6b601c803b0845 0x6de0df81bb043d) (w 0x6fe059842b06c5 0x1d6a0e4c3050eb5 0x2a3c3ad41d183d6 0x7ae404875a83bb)))) (q (q (q (w 0x3320fcc8a70eb5 0x25a2066c0d70616 0x9140be40d78772 0x2afc3ad417d805e) (w 0x66419885c08423 0x20844b8812c843f 0x9e43168595073a 0x14407387fe8453)) (q (w 0xb0c0cc85bf06aa 0x179c12f8661055e 0x117441b4199851a 0x892116c351085a) (w 0xe0a122c16302c2 0xccc32241bf837e 0x8c43ad424d8972 0x9ac1db821484cf))) (q (q (w 0x1d74225841e84d3 0x21dc3ab877d0f12 0xf7c3b9427d84f2 0xdb4134873b08f2) (w 0x9a613c8595025a 0x10fc22583fb0635 0x11e43be87890f06 0x3ac07284210eae)) (q (w 0xa1e0c2894881cb 0x99613283bf0bb9 0x992147c1691281 0x119a132c285010e) (w 0x121415c42858086 0xcc42e5429587aa 0x186422f429983ce 0xa6e14682790b5e)))))) (q (q (q (q (q (w 0x1541ec83490749 0x12dc32183310726 0x11b41f683770a8a 0xb4627f847308d6) (w 0x18d41bd82950705 0xaec173836d00aa 0x1ddc0a9878485c7 0xa6e1ee829a82a7)) (q (w 0xbde26484cb12f1 0xa5422584450689 0x29340de847a860b 0xc142e18b7d0ade) (w 0x97c2a986e9078e 0xc2e05a812e837b 0xdb2186c4111291 0xcca0aac2bb02aa))) (q (q (w 0xc6e0aa80b50162 0x126a1a4c4811291 0xb7c23a853d03da 0xdc01a89a1062a) (w 0xba432482790c5a 0x16742e28384862b 0xd6e2168059088e 0xcd21b0c0510259)) (q (w 0x54c33284450896 0x1ddc1ed877d05ce 0x3ac13441538f0a 0x812134c2790c5a) (w 0x11e423184450896 0x1272102c2e70d0a 0xc321b1c3db0676 0x1d8c3b5430d814a)))) (q (q (q (w 0x127423982c8874b 0xebe23c807a8593 0xcd21eac9c706d9 0xbda19ac3370736) (w 0x101436343378952 0x1dec231878a87e7 0x100654b877687f7 0xd42185c0550615)) (q (w 0xa841a68447030e 0xb74135837d0b2a 0x1ddc200878304f2 0xa863be87250f02) (w 0x18fc2d786bb025d 0x1d2a16ec6350c2a 0x58c0b3873d0c52 0xb8c14a81be869b))) (q (q (w 0x1d74390877315aa 0xb9c31a87610ece 0x87a0dfc2790c32 0x1bb20ddc1bb02c2) (w 0x1f42070c7a901c2 0xb9c0aa8635060a 0x1e8409b87c30e62 0x39210fc1370f9e)) (q (w 0x396173836d0c6a 0x103c31683b701bd 0x9e415d846308f2 0x2343bd878b0046) (w 0x1dec3bb80e504de 0xd82011c02f043e 0x1f44182831b06f6 0x9a43e787310f86))))) (q (q (q (q (w 0x9e42ca82e70c6a 0x37e05a802f011b 0x1e8443183af0f61 0x396011812101be) (w 0x1c943bd827d0eed 0x2524017802301ca 0x1d8405386c48047 0x8e01780230eca)) (q (w 0x38c39880110331 0x2a41578bdd10c6 0x48415d836d026e 0xba443c82790b2a) (w 0x14e423d40a784be 0xc040b882c11722 0x1ebc3d180d9075e 0xcc42fb85bf01be))) (q (q (w 0x7f401a83c106aa 0x34442585a102c6 0x19cc43c84d701d6 0x2d4058825f05d2) (w 0xbc053894910ba 0xfda011c02309ae 0x61c13e815906a2 0x1ddc22587570616)) (q (w 0x1df439287890ef6 0x9e431a85950046 0x1d92011c02f05ce 0xbc3ae876104d2) (w 0x6f2011c023014f 0x79c07d866f0d5a 0xcbc11885c90496 0x7540fe80350086)))) (q (q (q (w 0x212c2d0812d02c6 0x18d405a80b10242 0x165424386850cf6 0x1d6c174887904f2) (w 0x15542ac88008153 0xf1426683d90686 0xd1c1138543067a 0x186421a843707da)) (q (w 0xe5c174867304f2 0x29426b80a90252 0x2a614d825f016a 0x62424e84190915) (w 0x6341008243066e 0xe1c2f5846705b2 0x184c31885d70546 0xe8c1bd83c501ce))) (q (q (w 0x15c1228145072e 0x18d42ca85d50152 0x121c13c828d0536 0x2dc22984d704be) (w 0x252436380b50162 0x902054c0230156 0x62c0b082330332 0x154071875b055e)) (q (w 0x129c43c80430096 0x97c17482bb06da 0x15dc15640d189ae 0x1a8c12582330316) (w 0x21e4021804b0eb6 0x1e2417482bb094e 0x2124025c0a901a2 0x2a424982ce8153)))))))) (q (q (q (q (q (q (q (w 0x12e025877704be 0x12c01180a50821 0x60434640a99292 0x34c4a4802f041e) (w 0x12c23f802306da 0x123406740d18152 0x25241078481128e 0x4841b680d30f9a)) (q (w 0x8c02580a901a2 0x38c0dd82ae8097 0x1c8a054c25f0cc2 0xbc4f58435080e) (w 0x33e09081b1014a 0x8e025802f0046 0x8c0aa83050ee5 0x1d843b882e70c6a))) (q (q (w 0x12c390875d0ece 0x5bc1474023805e 0x8e14380228097 0x346005871903ed) (w 0x224c454888101c1 0x8e006802281bf 0x1dca070c2bf118d 0x1db43b78b410c52)) (q (w 0xf1c3f840e58f0e 0xfac0b081950fa6 0x77c072825f0a72 0xa342ea82e910f2) (w 0x39613a802f0046 0x8c25f875b047a 0x6243f84155805e 0x8e41e141618fa6)))) (q (q (q (w 0x2d4c15641718476 0x6064468195046e 0x8c25f802f0479 0x203c1328882830f) (w 0x1c840908461026e 0x9d401785730eca 0x3960aa875b01ca 0x108439887c30311)) (q (w 0x136a09bc0eb1082 0x5840b884c9098e 0xfbc0b282e90c92 0xebc3e5416183be) (w 0x13c0b081658ffa 0x4b44a480b5054e 0x165409b836d101e 0x9d401180e504f2))) (q (q (w 0x39600681550eb6 0x151449a83ed08dd 0x25a416b82d506ee 0x34c3b58787052e) (w 0x1a143b78275047a 0x1954174867305ce 0x1dcc01184bf05fe 0x29945314137805e)) (q (w 0xfd4362415587a2 0xddc0aa8761052a 0xa5c4b481d503c6 0x1dac07282750f0e) (w 0xbc3b787210ece 0xbfc32a82e70c6a 0x8f400780430046 0x1dcc09b836d025a))))) (q (q (q (q (w 0xbc25f82790b2a 0x1ec4a441378046 0x15cc03dc77308f2 0x4de01781370eca) (w 0xfe20aac0230da9 0x5862a28541082e 0xdec3108155096a 0x19cc05b80b50156)) (q (w 0x97c07180eb05d2 0x76c17d4155869a 0x12d42a081a50a32 0xabc00883310152) (w 0xd340aa82bb0cc2 0xba43398879042e 0x107412f80e301ce 0x8c174867304be))) (q (q (w 0x9d425f802f047a 0x46011813701ca 0x127416a83690a11 0x184c1dd818f04d6) (w 0x195417386850c6a 0x2a628b87c305fe 0xaec00988ad17b9 0x2a41bd80b5032e)) (q (w 0x1084398851712e6 0x39c008881f1082 0xb9c332827501d6 0x8c09b82e90c92) (w 0x187c44f81608023 0x212c0b181e30002 0xbc229812504be 0x2a64a482e90ce6)))) (q (q (q (w 0x5563e383af0fe1 0xeec24e883700b1 0x16619783330b3e 0x16401b80350a11) (w 0x145c1d789730f86 0x195417386650c6a 0x9e42ca812d05fe 0x9d41a686df0313)) (q (w 0x2ac05a80b1042e 0x2a40aa816506da 0x252405880b50156 0x12fc008864b06da) (w 0x9e42ca80e504ea 0x460068023026e 0xe343d382d10939 0x34c15a825f119a))) (q (q (w 0x1ce43e980e301ce 0x186417386350fd6 0x1fc4174867304f2 0x73c16487a68153) (w 0x8c17386351292 0x1dac3f580d30152 0x44011881f005e 0x128c0c8825c8153)) (q (w 0x18640528129035e 0x3ea072c37704f2 0x86c52389071452 0xaec15780430316) (w 0x21e4243866501ca 0x25240ea825f05d2 0xe340be8acd0152 0x8c15a80d3119a)))))) (q (q (q (q (q (w 0xc143fd40e58022 0x1f6c3fe87ab0636 0x23341c680e50e82 0xad407380d30022) (w 0x1edc01184870c6a 0xd9402c40e581d6 0x1d842518055100e 0x1dcc4668377071a)) (q (w 0x1d9c390876f0ae6 0x9e431a861901ca 0x8c01782b5090e 0x39c0698011042e) (w 0x11cc218405581c6 0x1664a481cf0902 0x12e422584450935 0x1924046837b0c8a))) (q (q (w 0x3ac3e1873105d2 0xb9c33284ed13ea 0xaec00988ac81c7 0xba432480b5032e) (w 0xdec1c180e28027 0x2f7427689f50026 0x210421087310f86 0x3ac06984ff00b2)) (q (w 0x15417386650152 0xbc51c802f0022 0xf8419a826a80ab 0xd40fe829880b3) (w 0x168442580b102c6 0xce405c4035801e 0x27d422282c70896 0x1dc457d84ed15fa)))) (q (q (q (w 0x2a601787210ece 0x2a42148309037d 0xb7c2f4808705f2 0x5f4566877303aa) (w 0x121c33d8665056a 0xd43b7876b001e 0xdb413c8595025a 0x13fc10b80550046)) (q (w 0xdb2054c02f0022 0x15405480b9861a 0x112c11f83ce8153 0x20dc29b853108ea) (w 0xc541ad83e50766 0x1dc405384ed076a 0x3c24386650c6a 0xe7439087670ed6))) (q (q (w 0x165409680350eca 0x85c011836d04f2 0x8a2053c02f09fe 0x1d9405380b30262) (w 0x1dac3b387210ede 0x1654096800f006a 0x8c017827906da 0x15410b801109fe)) (q (w 0xa7c43a40358152 0xebc3d881c5149e 0x2341b680a510ba 0x4b400780a91292) (w 0xd41b682790b2a 0x1ea01ac055005e 0xbc01a8765005e 0x171a01ac0a900aa))))) (q (q (q (q (w 0xe5c1bd8613070e 0x2d40558849048a 0x175413c86190252 0xaba02ac0e7051a) (w 0x15203dc4a71672 0x109c03d845309fe 0x21e412f8011056a 0x8c01a875b05d2)) (q (w 0x5143654055805e 0x109c03d80ab00aa 0x21e43ad8011005e 0x8c15a803505d2) (w 0x2174157405584be 0x1d6c01780eb11a6 0x97c01182e910f2 0x3641c28bc6811b))) (q (q (w 0x1fec3f087cf0e7e 0x29c1cf803e814f 0x29342fb86110512 0x87410c8351065e) (w 0x2d4027816303ae 0x4b42d0884b0162 0x154046814506da 0x1d6c00884ff04be)) (q (w 0x9e4316859505ce 0xd4174867310f2 0xb5c0b8832a807f 0x1e9c3d187ab00ab) (w 0x10c029811f00f6 0x39c18682bb094e 0x1754174887901a6 0x217203dc0b9051a)))) (q (q (q (w 0x152046c0eb005e 0x23415d82af00a6 0x207c42088d30f86 0x21e401780eb01ce) (w 0x8c14685d505d2 0x2360b3824c80ab 0xe9421b81950621 0x2d40278949011a)) (q (w 0xdb409680a50162 0xbc01f807b00aa 0x16543ad801109fe 0xd4174864904f2) (w 0x4600681330046 0x62c2f480e10559 0x21e4118823303aa 0x2b64157403585d2))) (q (q (w 0xfe17488790576 0x3c419e836507f9 0x1ddc1508401093a 0x186417386350efa) (w 0xccc094878504f2 0x6b43ae80b1016a 0x15639287830d4a 0x11a45288367069d)) (q (w 0x108a03dc7830f02 0x3b422c817303ca 0xa9c2a0854502c2 0x182c02a83b500f6) (w 0x2c400083550c3e 0x1c943be80b7016a 0x19cc324875d0f02 0x1e0c35281ad05d2))))))) (w 0x3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,318542514515856049345332537699686332719127),(2,810744151738220686),(3,98967590600851),(4,80274013601808),(5,14161666199),(6,33),(8,12482732063),(9,36574175471404191230189575),(10,8670960626971927199878),(12,1753200),(13,579425458335458251881205776431),(14,8671010164365583343730),(15,932347938948333688),(17,15503671327),(21,563013732679901276),(23,183),(24,111229809129357254522101808),(26,435807790236659643964312469526),(30,36574138456328201063202856),(31,53199192671194951473946646),(32,111611974221965),(34,8043492048657747632158),(35,986405429805555859),(37,1040449725315301510),(38,12323352861934378106927),(44,61147003124512628533347503401092096032),(45,968361341395017863),(46,1472695771055865862),(48,981902928012107911),(51,106393515726244408491163680),(57,871610740895661645422325260401),(58,7261870225915882372859095769604143),(59,102265185058849),(60,13577839586020957044783),(63,563016481593196573),(64,276895188119542529707702894009510433681369394770706466),(65,102816082419832),(69,34456525915544701768908806),(71,8634058098081557733406),(73,127007485648942),(76,98968060395688),(77,124257364500594),(80,98965845491826),(81,968387730009702535),(86,932356183070220359),(87,93696215596118192817561625),(93,98967926202503),(95,1058470171944542355),(96,851283145722814632),(98,120409074057373),(99,927828394455908367),(100,98967590625448),(101,15771779206),(102,68613440133636077340803186),(103,8523382150431389245463),(104,1017927325373743218),(106,1012721392360838498943123038222),(107,896306371543924375888534757391),(110,113810125045905),(111,1032512722525215793708379258939),(119,954876934013198478),(120,222846737750257574251306500102),(121,968376185137635473),(123,986376289995956359),(131,8043627195683057156252),(133,8486344543255389225080),(134,70729023347852956301246490),(136,116562259992721),(137,792727004046802990),(138,1035927977369919527),(139,1053929183887818782),(141,113809185431598),(142,8080642281020415271063),(143,1058466322848104590),(145,50183103385289886206684203268931182630),(146,8338914727845095194738),(147,118208171581585),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(154,842260551895662620),(156,1058472368820052110),(162,355810211233259546),(163,86446239594516636052193327),(165,70730683825116388485349511),(166,70729761051008010191036447),(167,86871083188257),(168,941321049181347888),(169,510087515811526277630972608544),(170,69521278376587312035520538),(171,579412159892778200177200848918),(172,409845160357314579),(180,11208376454),(181,11476811910),(182,12013682822),(183,15234908294),(186,14905419600110310195234),(187,11342594182),(188,11611029638),(189,12147900550),(191,62568368277671967506710670),(192,51513710589879608631645259159558283286),(194,15503909071),(195,1053962721811120159),(196,19915357308902355278895471746588707828749656276998),(200,113257550340174),(201,1058470171944542343),(205,14362820666),(206,842266599142613106),(209,517972787932028935),(211,14429708439),(212,118208171532412),(214,58830448975883),(216,117659959279639),(217,66196436765362096076742670),(218,4612167953620597448730),(219,1360118426701742121),(220,1053929182612791326),(225,1058472916428152946),(226,1720470),(227,127006882013353),(228,12550774830),(229,127008761372879),(230,8375664084311025746090),(232,102815948431406),(233,1908873),(238,842268248410013742),(242,17531121683048928624328710),(244,14905446625006609326090),(245,1058448728111824942),(246,1612355193965133897),(249,102266259734699),(250,128654538801323),(252,127008760717358),(255,32945368614000418885812230),(257,20605366676720917908702815054700265506),(258,309521584107537497797025292320),(262,127008760848519),(263,120410953375858),(264,1058470170803527726),(265,102816485367922),(266,1558296054712582170),(269,3288653839),(272,1360113478899417102),(273,1360113478899384334),(274,1360112928808026126),(277,12550791327),(278,32154296149511649499722228245633590960677097390086),(286,1017933924792713330),(290,166029410197518),(296,113812741693515),(298,544750443698991235197847158899),(300,8043748803869186187399),(301,8634062633025789968531),(305,143617366974359995321851920390),(307,96768432914478),(309,6174670880),(311,129208120270962),(312,102816350781554),(313,10671546503),(314,1917034),(315,15705333875),(316,428),(317,819754100241612915),(319,124808731189362),(322,11142477494095115051046),(323,1892559),(325,6936818041613542752371),(326,432),(328,102816485294234),(329,8080511661237051899962),(330,1585335793613381664),(331,4612203994514123972650),(334,120410819158130),(336,579425459221082087761033560095),(340,1396146674501828646),(341,1040449724912812182),(342,1396146674501730326),(343,1396146124410372118),(344,102258473967647),(345,109412029908202684592807978),(346,15436898419),(347,1053905542240329827),(348,193520221159456),(349,17594266599438),(350,932341340804628614),(355,36573695734462185159802905),(356,106393552768328251789140000),(357,247605237042488134778759692312),(358,264949393471234821048244518918),(365,1288114707726852110),(366,106695636041274122821689358),(371,413),(372,420),(379,202317723639887),(381,517973337956999210),(382,1630431714076123171),(383,416),(386,123323420671536547930693664),(389,10551893424771143294983),(391,990912325082046578),(393,103366643605651),(395,10551929453568162258958),(396,424),(398,34760307072588737579048989),(399,968361891486376071),(400,113810125013137),(403,118208171499634),(404,127008760807558),(408,1823976541990764550),(409,1841990940500246534),(413,454664764135694342648013140844775379034139),(414,1504246261309030414),(415,307039356319764441765379637276),(416,1824012830304206920),(417,1747451636638908488),(418,1837523629186318408),(420,120960977158258),(421,311),(423,12027664488512367419398),(424,1751918947952836614),(425,134154848198770),(428,1017933926738862194),(431,71032915262005098922950770),(433,479173073694554328113884571989946329718811),(438,17594266632214),(439,7707625170669437038700102800736328),(440,309519165997517732022256468002),(441,10552357352165933514843),(442,6899902032168378056819),(444,14942272545964605792262),(447,193527871668256),(448,156547669236544085281509733718415139659805),(452,517972787932479526),(453,1058459725644046478),(456,517290344743221007296195358900781498966050),(457,1824026575273435208),(458,68724845707293),(460,69521277926230652866912298),(462,50032946708506),(467,129207784546474),(468,126452159619177),(469,563016481593196635),(470,68727262249052),(471,7932662951678455308314),(472,8338896710697806643314),(473,12987070839973459787793),(478,711654508400476190),(479,14942074387581001416719),(484,114363102478471),(490,6862450034437058191386),(491,113260301525022),(495,8701453329566956643176049119846423),(497,124256894992498),(499,12550660253),(503,26391433527334),(504,4612231017211802509372),(505,1837570909260054586),(508,12470404365078758055954),(509,981886978717335584),(510,1837523629790265373),(511,120410952753266),(512,113262180573242),(513,10551893412126692392977),(516,66528306159728),(517,990912325216264306),(518,810742502201925747),(519,8338874179505261527154),(520,120410952876146),(525,563016481593196636),(526,13651644583309428523058),(529,58830449360938),(530,486447589735653418),(531,8670987648569691291822),(534,193132550029904561722414415878),(535,63779392602162),(536,13825179680),(537,10551749296938616569873),(540,563012631691485213),(541,65894389989612347219222544),(545,6936818044912748806259),(547,409868250168680467),(548,1058472920119394418),(550,932341340871843987),(557,563012081130143773),(558,1747451637243011144),(561,68725584298016),(562,986406526565638286),(564,70730646787462470421659686),(568,1058448728514551943),(577,8338914727844826472562),(579,3383355),(583,113647513257681019443019806),(584,968370137890807943),(586,8670956116771471474823),(587,247603725516224686323537100806),(588,463901001343385614),(589,59485062437019639940397353020015870024),(590,1585329197416046624),(593,1504264403250921486),(595,355810211233259542),(603,194620672491619),(604,194621209395299),(605,1017931725836279922),(606,102816485163122),(607,15705358563),(608,102816485294194),(609,8670811983991410835570),(626,950359589014364275),(628,1040455773166362759),(634,13208413748962376736809),(637,13282160193960348811304),(638,15638003880),(641,108203325485551235583762470),(643,7261682063565781206096727329161263),(657,1058470171944542317),(660,463901001410535438),(668,4243233054552609906714),(675,64684246675837666111782943),(685,13651153627726985224245),(688,842260551895662704),(689,921139219441970303187357958226),(701,856716772695067061192363753550),(704,104580717454789896468922394),(711,15089887040847405711394),(712,13577348635934461386769),(714,3514655),(715,3547451),(724,1035907085977919535),(727,3547423),(730,3187043),(742,8486322008206566809616),(743,13651113095330943262770),(744,927828394320977935),(746,3547439),(755,3547447),(764,8043600158136333500446),(770,86871217586206),(771,126453636186214),(774,68173412163607),(780,3514703),(782,3187027),(788,4612194984015730008106),(790,3514715),(797,1022419930287661190),(800,9798991992),(804,3449191),(805,10551929453568162258970),(810,3416427),(811,3481963),(812,120407194837134),(820,118207903088787),(825,3449203),(826,69823804979453883109982342),(828,94905289007684416478355482),(831,11585037196439035723823),(837,1585380328196505632),(838,1053962723422486682),(839,1585386929427447840),(844,2914833287466285522969),(847,1044962121572802695),(850,8634112156672665083962),(851,13356496664934795034666),(852,1000289707586574404256400736290),(870,117659958239255),(882,1053945129088696474),(884,14020088509751536082989),(887,120409073991837),(895,1053958323832209555),(908,12013723782),(915,102264380375098),(916,71032435529555147406688412),(918,113259496652878),(919,98967590600828),(921,119856566419546),(925,14630715485),(927,1855545174051389472),(932,34714767716475112885402438281566097306805923577890),(938,129207784415402),(941,1425454),(945,1035883993079472151),(956,119854821253149),(963,8634112154473641828406),(975,85768148754511),(987,1785946),(1007,13208765039629923311714),(1025,102815746990234),(1029,196819561537571),(1030,1058466322848489614),(1032,7637758287067730985106),(1033,1884262),(1034,711647913478316047),(1035,991344),(1036,112),(1037,1053962173465280654),(1038,1720455),(1047,12987070839973460172832),(1049,86871082934302),(1050,3481959),(1051,1585329197415661585),(1052,1040445325121503367),(1060,927784407883046935),(1061,517946396431958042),(1064,87971601735822),(1065,13577857593823336398878),(1070,981884780364947479),(1071,1044962120431952007),(1076,14020088512500382261301),(1079,13825417294),(1080,119860592615502),(1081,927828392173494287),(1082,9798991996),(1083,3514721),(1084,3449143),(1087,13577857593820316500016),(1090,33853022344527157685223464),(1091,8634058125025498742919),(1092,3481903),(1093,1058470169796755610),(1100,842260551895662682),(1104,1058466322848080019),(1106,111061144649821),(1110,13208413754460270542886),(1111,127008761127078),(1113,8633787858466026315806),(1114,8523413693780991590574),(1116,986406526632845459),(1119,8043748792322502017159),(1124,118208171581587),(1129,8486484158686758821927),(1130,247614002861602096447494873094),(1131,102816753819802),(1132,102815948423322),(1135,86869271273502),(1137,13651153631026661179442),(1138,1053944579131490446),(1145,711635265403674654),(1147,127008760782983),(1148,13208332681418425950255),(1150,932333094467453063),(1151,1711436585663037469),(1152,1058466322848465038),(1153,118208171532408),(1155,13825605713),(1162,986406529451647123),(1163,792729753027223687),(1164,990912328639144083),(1167,96218677321870),(1174,788217906391597191),(1175,927808051544481870),(1178,14020088508102268911676),(1188,214),(1195,1058466322915647686),(1198,102816283861146),(1204,13356005721448725102666),(1206,1040449725517127830),(1207,1558314196654440474),(1209,1657386792527913033),(1212,1657386792527921231),(1217,14430126215),(1220,968389382498762887),(1228,129207784677578),(1229,13208413754460270772294),(1233,932325396946477086),(1234,129207784538314),(1243,118211594018951),(1246,13577366650333239771215),(1251,837701420219359255),(1253,114852565094406983399596124),(1262,222108463186019),(1265,1630361895557636173),(1269,127008022642823),(1274,1657393389933232205),(1276,127008022716551),(1290,932333094467485841),(1291,1058470170803519662),(1292,14020088512500852293692),(1293,837769590141607959),(1299,1040449725315375251),(1307,14161338519),(1308,1490998),(1309,66196621656182437750923407),(1311,14429577351),(1312,1058448728716075162),(1317,846776797316358304),(1319,118211392749703),(1320,13208386729564038815782),(1321,118211392823431),(1326,986391685037899933),(1336,118208238706823),(1337,1040428282691272873),(1338,103366643761299),(1340,968376734960574611),(1341,86871888756769),(1352,10469744731),(1357,1277980),(1358,1523770),(1362,968361891486474387),(1363,14631010397),(1372,8670987648019868377263),(1373,10604478497),(1377,1058466322915647630),(1381,1294366),(1382,129207784276138),(1385,115459191160925),(1386,113261912137782),(1401,124806650757288),(1405,819723859510845494),(1406,13872496542763753201720),(1410,990912328102273181),(1419,120410617364555),(1425,127005338452137),(1426,8080516174183870578843),(1443,981870490472726621),(1452,87971601793159),(1459,14429872275),(1460,792729753027199111),(1463,129207784399023),(1464,109415461452999943349174379),(1467,1040455770481934478),(1476,1058466873409659027),(1490,932341891634348167),(1492,96768164479022),(1493,1711436585662898236),(1499,119856431865872),(1508,108203104088588605979025455),(1509,7600896314764337471503),(1512,1179664),(1517,1687630),(1520,124),(1521,10469965917),(1522,113260167405646),(1528,10604380193),(1529,128656685768782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546038 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x108c282826103fd 0x11b41f683770a8a 0x12743bd847308d6 0x18d43ae87770542) (w 0x1954174867305ce 0x68c352878505fe 0x1e043c1802f0576 0xff202ac0230022)) (q (w 0x11a4528883706ce 0x62c216833301e2 0x114c0ab88e504c2 0xb9c31a87250efa) (w 0x6b410b82e90c92 0xaec0d180430d4a 0x1ee1da87810f06 0x11d422e844b0ac5))) (q (q (w 0xd4441b83b308aa 0xde40ac8677085a 0x1541da807b0ef6 0x6b400082bb0346) (w 0x1e04392877d0d4a 0xb9c31a87830eba 0x8c01782e90ce6 0x34c10b80110f0a)) (q (w 0x440178a1a8003 0x11cc1a4877a80ab 0x1df43bb849d06c6 0x165417386350e4a) (w 0x34c3c282790c32 0xf84009836e80f7 0x118c23c8973085a 0x199431a85170766)))) (q (q (q (w 0x5643c582e70d0a 0x1ec1da81870ef6 0x402a82bb0066 0x1d743c087250efa) (w 0x1e143c18023005e 0x1d741ea82170022 0xd3a000c011005e 0x2dc05a80b100ba)) (q (w 0x23614b820280bb 0x14c13082570599 0xba443c82bb055e 0x11a4278808d138e) (w 0x1e0c392877d0a0e 0x1d740ca82e90c92 0x2360118781005e 0x13c045c2830115))) (q (q (w 0xaec15782ad00a6 0x654046805506da 0x1d743c080010eb6 0x8c01782e910f2) (w 0x48403b80110f0a 0x22c15640018022 0xcc0ca8053055e 0x4c225822c8117)) (q (w 0x1dec0ac808b0f12 0x10c01983b5023e 0xdb415d80d300f6 0xba431a887900aa) (w 0x1c943be878505ce 0xbc3ae80230f02 0x4415880010022 0x7ec19881e88027))))) (q (q (q (q (w 0x4a424c85290072 0x54a01cc0b1016a 0x199402c407b860a 0xec251405985ce) (w 0xfca01dc051025a 0x65c10d83330e7e 0x8c3c087250efa 0x146008802f0eba)) (q (w 0xab436382c50f11 0xb9c3c2875d00a2 0x56401982e910f2 0x34c000811f0ef6) (w 0x4415d804306da 0x1ea028c055005e 0xfc13087890666 0xc2c3ad86a30496))) (q (q (w 0x1443bb8bcb0806 0x1541b682bb0066 0x1e04392877d0242 0x4c00084ff0eba) (w 0x9e42ca82e70c6a 0x1dc011802f0022 0x4ba000c0110242 0x16bc2f3812b0116)) (q (w 0x1e8406f87b08023 0x34c50a8aca8027 0x11cc13540238002 0x255c4d183d31712) (w 0xd5c4a440339202 0x109c25988f90e26 0x417486490eb6 0x11c1de403f868e)))) (q (q (q (w 0x3bc013816907a6 0x92c1198ac3101a 0x4019803f00ca 0x940654027871a) (w 0xc8403188a11202 0x45654025804e 0xce1258034804f 0x25408481271291)) (q (w 0x9c50a8321004a 0x60409281b0804b 0x17540178713097e 0x4382828d0bce) (w 0xa74259840e806b 0x212c31483bd008e 0x7541e983e90222 0x194125823116e2))) (q (q (w 0x1c1417f8655005e 0xfe000871d0e2e 0xbe43a484d70069 0x1d6c086853905ea) (w 0x1c5c38e81b9007e 0x437e87050e36 0x195417386850cca 0x9413a802305fe)) (q (w 0xfe40e8292806b 0x1d6c33c81a91291 0x196454d803f0066 0x18c50a80a50016) (w 0xa342cb80350642 0xd601282750046 0x25241e683531345 0x154446f837707a6)))))) (q (q (q (q (q (w 0x1c74022896f08c6 0x9e4316870d0e2e 0x12fc0a5816e807f 0xcc3ad8539081e) (w 0x2940058851153a 0xd401f832100c6 0xbc011802504ea 0x228409d40238002)) (q (w 0x5fc47240258202 0x23f2019c06d089a 0x66a01ac29304e6 0x4f403487271172) (w 0x154c1024035806a 0x4541d987f0807f 0x1e12023c1950b9a 0x1dec351878b0766))) (q (q (w 0x14c4259852280a3 0x1c4c276849b022e 0x11142428949030a 0x1c74135843f0896) (w 0x1c3c38d88330e2e 0x19241738665076a 0x1a424a405585d2 0x9601280cb11fa)) (q (w 0x34c09d81a71291 0x9d401ac0350a72 0x1d6c01784bf047a 0x8c02a80250066) (w 0xd43ad40638002 0x30c02540358066 0xd44a484111172 0x154012827500c6)))) (q (q (q (w 0x1c72012c0230002 0x1c3434e87170766 0x12e22682bc806b 0x4ec21a809d0195) (w 0x1e402382af014a 0xbc12c804b0eb6 0xb9c332828d0bce 0x413c8877006a)) (q (w 0x9e443b805104be 0xc9c065404b830a 0xd412c804b00ab 0x12e000827910ee) (w 0x1e409e80470509 0x9dc29c81cb01a6 0xec4005812280c7 0x12fc03c8047064e))) (q (q (w 0xcc3ad8063030a 0x252412c804b04ea 0x40178051006a 0xa342ea827910ee) (w 0x9401182e70cca 0x25e2005c02f1472 0x13b416082c306e2 0x1c7438d848f0896)) (q (w 0x199433d826b0832 0x1c4c38b848707ae 0x437e87050e12 0x240c49686408047) (w 0x22e424880ca804b 0x241c1ca804c8067 0xddc07b831f1536 0x9e430c8a170196))))) (q (q (q (q (w 0x252401988b90eb6 0x8e0058023056a 0x12e01783d70bf1 0x118c399404d8002) (w 0x10ec55283dd10ea 0x10c4028c871154e 0x292a030c06100c7 0xe9c0f982070412)) (q (w 0xbc0308a17071e 0x2c011804d056a 0x13620083fa8047 0x1502011c0231291) (w 0x1c7446f839313ba 0xba4225826b0ce6 0x1c1438d83d704be 0x19626b80010e1e))) (q (q (w 0x252445c8a710195 0x2c01184ff00ca 0x19651f88be8047 0x1edc1bf81271521) (w 0x19403140698d1e 0x8c000800b0096 0x104c1a040239292 0x238c2a084b70c86)) (q (w 0x1c3c38d844b11be 0x1c7414a82e90ce6 0x163a032c27910ee 0x25e41a285570a32) (w 0x13d44f185410832 0x22cc24e84ed0896 0x1c4c38b871b04be 0x1c3c37e87050e12)))) (q (q (q (w 0xb9c332827910ee 0x195417486730c92 0x24bc2e7406d85fe 0x26f203bc7a70f5e) (w 0x9443a860709da 0x1cc03840258922 0x43c09e8b591536 0x1d6c33f853901a6)) (q (w 0x9e443b8619004a 0xb9c332828d0b2e 0xba4339825f00ee 0x107403b849d004b) (w 0x21dc45c8a9d04be 0x1b4174867304f2 0x1ce4a4800104ea 0x127402880030049))) (q (q (w 0x252412f841d00ee 0x40368073009a 0x19cc13c887704ea 0x96011800b05d2) (w 0x1a44fc88b90651 0x21dc13b80011596 0x2c0118279004a 0xb244a440239292)) (q (w 0x9c0198948804b 0xcc03089488067 0xd0a019c00b004e 0x136225844500b2) (w 0x1344fa84450681 0x136c25c86430b6a 0x13b4019875b032a 0x1e8c3d587af0896))))))) (q (q (q (q (q (q (w 0x13fc011800b0f4e 0xba432482e70cca 0x32c239840a8067 0x2524248843100c6) (w 0xb2440c404d8016 0x2a9a028c27910ee 0x16624e85910876 0x10e448380f30ded)) (q (w 0x1e143e587fd08c6 0x1f1c23187f080c3 0x14403083db00b2 0x2c026875b1292) (w 0x9e443b80270046 0x13601982e70cca 0x21dc24e80250ef1 0x3dc320402584f2))) (q (q (w 0x9437c873b061e 0x1343fd849d08e6 0x21dc01380230066 0x29c40b7402584f2) (w 0x4fa019c1251172 0x1122026c20d11ee 0xd7c09d8719146e 0x134194801d0386)) (q (w 0x8c005802504de 0x1ba40ba401d804e 0x13e42b5839310d2 0x214c225849d0a2e) (w 0x1c2438b871b0e3a 0x21dc38786fd0e0a 0xb9c342866504f2 0x940198948804b)))) (q (q (q (w 0x2c13a8001005e 0x241a011c023003a 0x1e84009846301e6 0x4e17f87770f62) (w 0x127455380f30d1d 0x4c40c827910ee 0x9d400080251292 0x600e800b0046)) (q (w 0x28e2005c4630ec9 0x204a000c02f0002 0xe545f04013830a 0x741f28bd0803b) (w 0x5740ad88191536 0x108a000c001004e 0x19cc2a283ed162e 0x1224345402385d2))) (q (q (w 0x2522012ca9b17c2 0x92c3ad40138026 0xce0b78328804f 0x1d6a026c1f10eb5) (w 0x6ac3ad405180d6 0x1860cf875a80b3 0x1c2031c85f0eb5 0x8bc3ad4069842e)) (q (w 0x1b610b81f480d7 0x1d6a038c2350eb5 0x6843ad4073848e 0x22e124875a80f7) (w 0x1bfa046c91f0eb5 0x85c33a409d842e 0x2a605d875a814f 0x1d6a059ca730eb5))))) (q (q (q (q (w 0x3043ad40b79572 0x2ee5b4875a8173 0x1d6a060c1cd0eb5 0x85c37240d9964a) (w 0x386274875a81bf 0x1d6a071c69f0eb5 0x1ca43ad4005800a 0x39e520875a81cb)) (q (w 0x1d6a075c8390eb5 0x245c3ad40ed9022 0x3ce10b88b481df 0x1d6a07bc4c30eb5) (w 0x4e43ad40fb96de 0x4265d2875a8203 0x1d6a086c4710eb5 0x20c3ad410b8216))) (q (q (w 0x7e00f875a8107 0x1d6a088cb770eb5 0x3343ad41158456 0x45e591875a819b) (w 0x1502000c00d0001 0x5208fc4cd098e 0x561c681931332 0x9aa090c2b70fd5)) (q (w 0x14744424123954e 0x49e10781b2824b 0x2005c00b0ee5 0xb6c302412985a6) (w 0x3ea095c00106ea 0x3da097c001056a 0x1cc03580d900c2 0x1340e484c115e6)))) (q (q (q (w 0x186097800101f6 0x12741dc80d507f9 0x11cc1bb8b0481ef 0x1fc428b841b0a12) (w 0x107401184b50fde 0x195c07e80c504a6 0x417486730632 0x2454028816a8263)) (q (w 0x266c1bb834707a2 0xc6441a84b50846 0x1fa099c00103aa 0x1fe09987f10a2e) (w 0x4ce3f782971001 0x754099807f1291 0x14740f6803c80ff 0xbec27a82570a36))) (q (q (w 0x1fec3fe8121083a 0x2a6c03f876f0fd6 0xc6441a82750262 0xf60ea82e90ce6) (w 0x3da03fc1491595 0x132c3b9871d0e96 0xa5c35384231336 0xb9c31a84b505f6)) (q (w 0x195c41a828d0b5e 0x1e9a07bc44b0632 0x3dc09bc7f108b6 0x108c1db80d481ef) (w 0x1ff40908305072a 0x1d043ed87ab0e2e 0xb9c31a80f70ede 0x1fea06ac28d0b5e)))))) (q (q (q (q (q (w 0x1fc06a40f78266 0x9d40988a9b01ee 0xc201ec03d03aa 0x1c4035811b046e) (w 0x2a6a018c5030316 0xfc447f82f514ba 0xc43f885170aa6 0x7c40b8001003e)) (q (w 0x20d417386850cca 0x2035c0010632 0x6b40f241398dde 0x10c09682bb010a) (w 0x5c11b81fb0226 0x266c429887f0316 0x199425a84ed0a06 0x20d414685af05ce))) (q (q (w 0x35409b81290632 0x23fc2228124802f 0xa5422584f504ae 0x1ff4090841d0812) (w 0x5c3b787ab0fd6 0x20d417386850c6a 0x5e17486730632 0x1ebc3fd8be30939)) (q (w 0x4e454d807f002e 0xb9c31a827500d6 0x1c7201ec061007a 0x9b4000406b852e) (w 0x44e1098000810b 0x2092c3030001 0x134000413783de 0x4e61388000809b)))) (q (q (q (w 0x2082c1050001 0x40c00040fd81fa 0x3d607a80008207 0x207fc0ff0001) (w 0x3e4000413b860e 0x4f6175800081f3 0x209fc2ef0001 0xbb4000414b85e2)) (q (w 0x55e179800082a7 0x20acc1d10001 0xb94000415b85c2 0x58e44c800082c3) (w 0x204ec09d0001 0x67400041659232 0x5a653a800082cf 0x20b8c88b0001))) (q (q (w 0x2dc000417391b2 0x5f60ee8000816f 0x20bfca790001 0xc4c000418191ae) (w 0x41e0838000830f 0x205cc0b90001 0x36400040c18182 0x3c609480f081b3)) (q (w 0x209ac1350001 0x1584000418b8c76 0x64e1f38000831f 0x206fc0df0001) (w 0x110c0004197960a 0x39607280008333 0x2073c0e70001 0x2574000419b9006))))) (q (q (q (q (w 0x67e0f58000833b 0x20d0c1c90001 0x84400041a586ea 0x6a625d8000834f) (w 0x20d5c4bd0001 0x4a413141ad8982 0x3ee07d8000835f 0x2080c1010001)) (q (w 0x43400040c5818a 0x26e04d8000821b 0x2085c10b0001 0x20c00041b38522) (w 0x7e00f80008107 0x20ddc28b0001 0x45400041bd84aa 0x3360668000822b))) (q (q (w 0x20dfc9150001 0x4a401c4001823a 0x4609480108073 0x1512046c08d0009) (w 0x2c404380890f0e 0x2260be808c810f 0x282077c08b01dd 0x83c24183591306)) (q (w 0x12fc08ec9490143 0xf6017803d00c2 0x18602888870211 0x1f9422584450701) (w 0x2a6c50c874b0fa2 0xbd4565813b154e 0x2f82084c2e70d0a 0x75413a8013052e)))) (q (q (q (w 0x19cc0a98253083a 0x42415a80fb05d2 0x75401e827501ee 0x1ae2094c2b501f6) (w 0xeaa0becbb71396 0x70e3e387f10a2e 0x7263b582970ee5 0x1fc2094c00d0251)) (q (w 0xe8428b833f0566 0x12742258399088a 0x18d420e811f00ee 0x19cc18c865705ce) (w 0x54a03bc0f705d2 0x2a6c09d807704a6 0x3dc15a80fb01aa 0xad407d8275001a))) (q (q (w 0x1de01e81d50252 0x52a018c0310385 0x1ff45d5825305ea 0xc43e58409083a) (w 0x42c15a80fb04ea 0x20d417386850cca 0x35617486730632 0x3ec00b819b1535)) (q (w 0x9d4006810b056a 0x1dc06a82b501f6 0x26c0b54017807a 0x6ac064807300c2) (w 0x13425f8159007a 0x1440444061802e 0x59c0d9815702da 0x1a3a030c01700c2)))))))) (q (q (q (q (q (q (q (w 0x5640d580c901de 0x1e8a03bc2e70c6a 0x2b54005408985ee 0x6a403b816a8017) (w 0x13425f80171292 0x5e0068061007a 0x66c03bcaa70861 0x18600b8061007a)) (q (w 0x5c030819b1575 0x12d43ef881a802f 0x16bc09681550086 0x18618c8835051a) (w 0x2522022c8df0089 0x62022c04500c2 0x1c5c3e587fd075e 0x75413a80f7008a))) (q (q (w 0x5c069803d009a 0x6a4527816a8033 0x12fc1b680a51292 0x5c0698acb009a) (w 0x235200cc00d0032 0xa9c26f80b50826 0xe7432581ed0a7e 0x102420e812106da)) (q (w 0x1fac38b87cb0ede 0x34c13a80310fb6 0x7c14685af076a 0xc6441a82e70cca) (w 0x6409782e90ce6 0xd2022c03d002e 0x234021811b025a 0x221a01ac1ad0342)))) (q (q (q (w 0x5a409c80ed00a2 0x18d401a4061827a 0x11414682e70b5e 0x6400b80d3007a) (w 0x9c018814e806b 0xc640dd8665106a 0x2a6c13a813b05ce 0x1fc0a182b501f6)) (q (w 0x62c53d401f803e 0x3ec08080510236 0x18409d8aba8063 0xd400f8031007a) (w 0x6600b803d0032 0x12c09680430201 0x34c01e828d0b5e 0x160200fc019002e))) (q (q (w 0x6243e887b107be 0x9e431684ed1016 0x2d40588319106a 0x624400403186da) (w 0x2d405880310e8e 0x5343e4403186da 0x25240aa80310fea 0x7c40c804b0016)) (q (w 0x6400b80d3007a 0xbf419d4017801a 0xa342d783db093a 0x9e430c82e70c6a) (w 0x199404483190cae 0xbc00b401985ce 0x96c0b54017822a 0x2a405d401f809a))))) (q (q (q (q (w 0x1c52002c1ab000a 0x1f22018c71300d6 0x1f2c3e387d1052e 0x1c340dc8424806b) (w 0xf638a871d0e12 0x1163b681c90edd 0x4fa018c0310e2d 0x3c1b6405183aa)) (q (w 0x3e13c8595025a 0x2522030c1330fe9 0x22613b806b8396 0x23603f819d1535) (w 0x5aa04dc287002d 0x2a613b801703f2 0x42404140bb81ce 0x252403d801f0222))) (q (q (w 0x9dc0ac81250192 0x26c0a98275002e 0x23405d800301ce 0x229424e88188007) (w 0x21dc32b83770d4e 0x1fc13c83190846 0xf8c54d82750966 0xc07381ab033a)) (q (w 0xe0ab81d50136 0x7e13b806b002d 0x134054406b809a 0xaec21a81b08107) (w 0x1ec0398ba90086 0x25c34680c9007a 0x1ac041809f010a 0xc0ac804d03aa)))) (q (q (q (w 0x26dc4a4406b802e 0x4e40fc800504fe 0xc0ac801700d6 0x1cc457832c800b) (w 0x5ac04280c900f6 0x56c0ac801703f2 0x4e40778bf080d7 0x2a6c0358277019a)) (q (w 0x134002814300fe 0x68400340058006 0x5c08b81b3034a 0x140b94007800a) (w 0x1ac08b809880d7 0x1400380030226 0xc8c05c4003802e 0x2543344005822e))) (q (q (w 0x5c070800782d6 0x252402682770006 0x5ac513894880d7 0x1ce00b80030126) (w 0x29409680430051 0xa613c836d0b2a 0x1ee08283ff02d5 0xd740e980290079)) (q (w 0x1340ea805901c6 0xc069807b000e 0x25240358073002e 0x5bc0d34007801a) (w 0x32a014c38d020a 0x14072403d81f2 0x5c0758029007a 0x5a014c0070006)))))) (q (q (q (q (q (w 0x13600181050066 0xaac03181c709f9 0x844a4810d00b2 0x364026805900e2) (w 0x860038003002e 0x2cc045806f033d 0x6840928af2809b 0x13401080b700c7)) (q (w 0x41c00b80070052 0xc0108007007a 0x1c451f89488043 0x1c00b802100b2) (w 0x7e4063812a8043 0x41404482790b2a 0x9dc0038003002e 0x8400f40298042))) (q (q (w 0x21dc013868e803f 0x3e4019403d84f2 0xf4133404d802e 0xc069812d0086) (w 0x9e42ca8029000e 0x134370403d803e 0x1c744a481b501c2 0xf438a870d0e12)) (q (w 0x8413b8029003e 0x7e00180d3002e 0x18c196802717e1 0x45c0d080fb0182) (w 0x7c0038143002e 0x5c0fc804c8043 0x8400f82771576 0x26409e40038006)))) (q (q (q (w 0x45c0d681a1000a 0xbc0038003002e 0x93c03e4003822a 0x25ba002c02d00be) (w 0x140a3807901b6 0xf4c1e483770082 0x2b2c553814904d6 0x9e431685951536)) (q (w 0x1f3a002c2e70cca 0x14064400786e6 0x4dc00a819d0196 0x1613d8003056a) (w 0x894024817d1029 0x11413a804701ee 0x1a1413c88770062 0xd418c888905ce))) (q (q (w 0x9ec00280de802f 0x28645f040058006 0x9e42ca8aa7000e 0x4ec17a82e70d0a) (w 0x2522003c2b5017e 0x1e003815316ce 0x1fc200fc04711a5 0x8c56984b51396)) (q (w 0x18417386850262 0x9d41748673083a 0x8e0af81188043 0x2a9c18e89cb0e95) (w 0x1a1413a8021006a 0x1074030811f05ce 0x8c54d82e90ce6 0x37c12984e50122))))) (q (q (q (q (w 0x1b4104820b03aa 0x4c45f880168047 0x94c010402784ea 0x29ec00b80df013a) (w 0x1c0188023004e 0x160ea8003000a 0x10c400e879f17c9 0x2a6c56581491536)) (q (w 0x9ec0ce8005000f 0x61c27281c4802f 0x5c003813b033a 0xad40b84005800a) (w 0x24d45f04007800a 0x5e173868504ea 0xbd404e816508e6 0xc1748673083a))) (q (q (w 0xbd45538016803b 0x10740cd8199003a 0x1c174867304a6 0x160028157034a) (w 0x1fc43fb83a91791 0xe409640078ee6 0xefc35440178576 0x222424c83ef036e)) (q (w 0x5a00ec1950632 0x222413c8595048a 0xb0415440178632 0x13240ba402184ae) (w 0x12d45e4833109ea 0x21c05a81e103b2 0xaec1228499002e 0x19cc18c88351112)))) (q (q (q (w 0xba443c81950042 0x18741bc83f88047 0xdac27d864f0ca2 0xa9c2b7842f0826) (w 0xb9c33d818d054a 0x15ba013c0b50aa6 0x89416682c30382 0x8601380210446)) (q (w 0x68c28e8037092d 0xb3424c82fb0846 0x1eac395801c804f 0x2940588949149e) (w 0x65402b82a9055e 0x5e1748879002e 0x13dc20a839b0681 0x14d4299841b0c86))) (q (q (w 0x150411c8521096e 0x19942a988e30102 0x19cc08f887905ce 0x1fac3f887ef05d2) (w 0xa0400b801d8e72 0x2b2c1748673023e 0x754129808502da 0x1409281b302a6)) (q (w 0xb2a00bc4ff0006 0xe4428f8521058e 0x238c57e81b70826 0x1c843b88afb09da) (w 0x94c3b980298ece 0x4940d9815303aa 0x1a1433d86650502 0x19cc18c888905ce))))))) (q (q (q (q (q (q (w 0x5c3b5876f05d2 0x9d200bc003000a 0x140c36e402d852e 0x94c15780ab04ea) (w 0x1c01681d50296 0xba443c8319106a 0x9a003c195024a 0x8c27a826100a6)) (q (w 0x1ff409087f3083a 0x1c3a087db0ff6 0x19cc18c88350502 0xeac01a400785d2) (w 0x195c284837708da 0x272c23985170632 0x1a143f587f10fd2 0x7540d9402385ce))) (q (q (w 0x1e00387ef0046 0x1c6a011c36700b9 0x1c5c38a81950a06 0xc6441a80070e26) (w 0x4940288044800f 0x140018017000e 0x5e0ca83ee800f 0x9e18c88890441)) (q (w 0x94c11b80170039 0x4940c08153065a 0x6cc0ea84ff0502 0x1c51c8143000a) (w 0x1b40d940078006 0xc00380050306 0x293c334816a800b 0x5e0c18acd000f)))) (q (q (q (w 0x76456836500b9 0x5c43987af0e56 0x2ac4a486d5032a 0x51418c8835056a) (w 0x4b4027836d014a 0x1406982790b2a 0x6bc01440178006 0x26940ea8377088e)) (q (w 0x541c58acd0eca 0x1dcc3b086a10ede 0x13c00b87210ed6 0x3c219812d0086) (w 0x1406982b5028a 0x9e42ca82810306 0xb9c342867b0cca 0xba433983191112))) (q (q (w 0x23cc247400f8006 0x1c0c00bc7170e36 0x3e173867b001e 0x1d52003c0070331) (w 0x1b2c15a800702c2 0x51400780ab1292 0x14069836d014a 0xddc4b740078006)) (q (w 0x541c58765134a 0x1c3b987610d42 0x18b4219812d0086 0xad413c81450b2a) (w 0x1e001800501a6 0x1c0c173867b002d 0x1d8c1b64007800e 0x8c26d400f81a6))))) (q (q (q (q (w 0x20d43a0812111f2 0x17200ac1950632 0x2f241c484ef0d7e 0x540ca80ab04ea) (w 0xdb40a28319106a 0x9e42ca812d009e 0x14003800f01a6 0xe4c15c400f8006)) (q (w 0x9e443b85290a5e 0x5d40ca838906ce 0x156c387803103b2 0xba4339871d1166) (w 0x2f2438b84f10dfa 0x1c18c88350e2a 0x56001800f0e26 0x10c10c81510795))) (q (q (w 0xc44b48377002a 0x22cc18c86570e2e 0x1c541c483470e3a 0x3c3898195000e) (w 0x35c00a40178006 0x195c00b87090e2e 0xe2438e88b30632 0x1c4c0ca80070e2a)) (q (w 0x137a007c003001e 0x86429a8377015a 0x11428b8969043a 0x192417386650ede) (w 0x1e1c17f865505d2 0x1dcc021876d0ed6 0x1c0c0a2812d0ec2 0x34c14685af001e)))) (q (q (q (w 0x160018005000e 0x27ac21a84070065 0x144a482bb014a 0x18641ed833c800f) (w 0x94c0ce400f84f2 0x1e843d788e30af6 0xd1c1f6800f0f62 0x9e43168437086a)) (q (w 0xaec05282e90ce6 0xa342d7812d01a6 0x1f2c01f87fc801f 0x252400787db0ff6) (w 0x312003c4ff000e 0xf5c03283bd04a6 0x1c007c7090096 0x1e00284ff09ae))) (q (q (w 0x15c3d7805710dd 0x3a003c0070006 0x1c00284ff09ae 0x6401d80f0800f) (w 0x9e430c859508b6 0x2c414685d5048a 0x165409682bb016a 0x82007c00304f2)) (q (w 0x1f6c3f987fb0812 0x19ec2f3860d001e 0x175412284d705ce 0xaec05a80b1051a) (w 0x9e42ca812d062e 0xaec05586cb0006 0x1bb40af81bc801f 0xc2e880d3021e)))))) (q (q (q (q (q (w 0xdb200ac2f508e6 0x6442ba80151092 0x2fcc20d82e70d0a 0x3c02b87b10f5e) (w 0x3e0018007000a 0x65a00ac08f0945 0xf5c25183bd06ee 0x1c5c13c8619002a)) (q (w 0x237c01584730e12 0x1c7400387150e2e 0x3f40de4007801e 0xef4239813b02be) (w 0x1c241eb849d0096 0x174413c88770e2e 0xa1c001800f000e 0x33c0054007800a))) (q (q (w 0x140018761094e 0x1414380070e06 0x692002c00d005e 0x2f40a0400782d6) (w 0x140018069000e 0x21d422d872c8017 0x3e07f8135031e 0x37a00aca3b08c9)) (q (w 0x5fa00bc0030e32 0x1c002800b02ba 0x1a005c949005e 0x241c0914019805e) (w 0x9e443b80248043 0x14005819300b6 0x14007800b9292 0x8e0ae831e801f)))) (q (q (q (w 0x2c08180f50041 0x2524002800f0046 0xc9404f81528017 0xe340df400f92da) (w 0x19c24c85a88043 0x9e40ea8877004e 0x3c15a802102e2 0x5fc0a083210086)) (q (w 0xc0038193017a 0x1400580a3005e 0x37c00a816c800f 0x3e0518003002e) (w 0x1400580a30031 0x9ac2978bc8802b 0x19c00f82230b52 0x175413c88771032))) (q (q (w 0x2a9c1748649051a 0x232405e81410086 0x29c00780dd002a 0x28c003827704ea) (w 0x2c01780050006 0x1cbc28a83ac800f 0x2d1c0b7850f081a 0x5ac0bb817b02f2)) (q (w 0x1408180ff01ea 0x14003800b14a6 0x9ac1a38250801f 0x58c5a3801b042a) (w 0x18b407f80f501a6 0x9dc079810304f2 0xc003800f14a6 0x2524005802f000a))))) (q (q (q (q (w 0x5ac0004005801a 0x619384110186 0xeba003c20f1311 0x1afc36f86d50072) (w 0x2ba005c85d0156 0x49c367400f8696 0x15c00282dd105e 0x1a6436f83db0006)) (q (w 0xc2a380031032 0xbc51c8bdb005e 0x5e14380159596 0xe3401080070195) (w 0x2c0084007800a 0xc003828d0026 0xbc00b8015000a 0x44009400789fe))) (q (q (w 0x540028003051a 0x1e003802f0362 0x1c25f80050239 0x2062003c02f002e) (w 0x1b741d780e9003a 0x2ac42e86bf0dbe 0x4c0ca80110d9a 0xba41468649000e)) (q (w 0x541da80050006 0x1d440c4007805e 0xb1443c86490e16 0x1c4c38d82e9001e) (w 0x5c00180070d7a 0xdfa001c02f1472 0x294c02a4007954e 0x403b80050006)))) (q (q (w 0x252400180050326 0x2406883208003 0x6a413583e514a6 0x64c55384bf000a) (w 0x2b4c1bf40099032 0x64c0038103041e 0x1417386350006 0x22005c185000f)) (q (w 0x2c25f80070142 0x4001802f000a 0xd1292 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h55 h59 h61 h69 h76 h95 h96 h97 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546038 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4167 u124 124) u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2096,Z3632⟩,⟨Z405,Z1288,(R u48 Z2341 48),Z3866⟩,⟨Z657,(R Z1526 u32 32),Z2707,Z3963⟩,⟨(R u82 Z909 82),Z1872,Z3318,Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R Z1153 u55 55),(R u98 Z2151 98),Z3706⟩,⟨Z491,Z1337,(R u63 Z2396 63),Z3901⟩,⟨Z724,(R u96 Z1646 96),Z2768,Z3983⟩,⟨Z950,(R u34 Z1922 34),Z3424,Z4104⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1203 u32 32),(R u48 (R u44 Z2230 44) 48),Z3765⟩,⟨Z555,Z1398,(R Z2538 u97 97),(R Z3921 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),(R Z4009 u120 120)⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),Z3505,(R Z4123 u126 126)⟩⟩,⟨⟨Z334,Z1251,(R Z2302 u61 61),Z3817⟩,⟨Z628,Z1478,Z2636,Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),Z2989,Z4038⟩,⟨Z1039,(R u48 Z2025 48),Z3575,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R u82 Z1107 82),Z2106,Z3641⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R u48 Z2345 48),Z3875⟩,⟨(R Z669 u69 69),Z1532,(R (R Z2724 u55 55) u61 61),Z3969⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,Z3324,(R Z4063 u124 124)⟩⟩,⟨⟨Z139,Z1158,Z2170,Z3735⟩,⟨Z517,(R Z1363 u59 59),(R u48 (R u44 Z2440 44) 48),Z3907⟩,⟨Z735,(R u128 (R u96 Z1651 96) 128),(R (R Z2805 u120 120) u126 126),Z3991⟩,⟨Z961,(R u98 Z1938 98),Z3462,Z4109⟩⟩,⟨⟨Z308,Z1214,(R u44 Z2239 44),Z3787⟩,⟨(R Z559 u76 76),Z1414,(R u34 (R u18 Z2557 18) 34),(R Z3926 u76 76)⟩,⟨(R u48 Z781 48),Z1753,(R (R Z2959 u123 123) u125 125),(R Z4014 u124 124)⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3521,Z4128⟩⟩,⟨⟨Z344,Z1262,(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z633,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),(R u44 (R u34 Z1810 34) 44),(R (R Z3017 u124 124) u126 126),Z4043⟩,⟨Z1048,Z2044,Z3582,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R Z2115 u97 97),Z3665⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R (R Z2376 u112 112) u126 126),Z3883⟩,⟨Z694,(R Z1551 u126 126),(R (R Z2750 u119 119) u125 125),Z3974⟩,⟨Z926,(R (R Z1901 u69 69) u97 97),Z3333,Z4083⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1179 u95 95) u119 119),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3749⟩,⟨Z524,Z1369,(R (R u48 Z2459 48) u64 64),Z3912⟩,⟨Z750,(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),Z3997⟩,⟨Z966,(R u98 Z1949 98),Z3488,(R Z4113 u126 126)⟩⟩,⟨⟨Z315,(R Z1231 u120 120),(R u44 Z2243 44),Z3799⟩,⟨(R Z563 u76 76),(R (R Z1444 u76 76) u124 124),(R u98 (R u82 Z2583 82) 98),(R Z3932 u76 76)⟩,⟨Z788,Z1770,Z2965,Z4020⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3539,(R Z4132 u126 126)⟩⟩,⟨⟨(R Z349 u69 69),Z1273,(R (R Z2328 u111 111) u125 125),Z3835⟩,⟨Z643,(R Z1498 u125 125),Z2654,Z3951⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),Z3195,(R Z4048 u124 124)⟩,⟨Z1064,Z2074,Z3594,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1132,(R u44 (R u34 Z2128 34) 44),Z3686⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R u63 (R u48 Z2385 48) 63),(R Z3895 u76 76)⟩,⟨Z718,(R u63 Z1571 63),Z2757,Z3978⟩,⟨Z940,(R u34 Z1911 34),Z3341,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z1186,(R (R Z2222 u111 111) u123 123),Z3761⟩,⟨Z536,(R (R Z1390 u95 95) u123 123),Z2512,(R Z3917 u126 126)⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2912,Z4005⟩,⟨(R u18 Z971 18),Z1971,Z3495,Z4119⟩⟩,⟨⟨Z323,Z1242,Z2294,Z3809⟩,⟨Z621,(R Z1469 u61 61),(R (R Z2615 u55 55) u59 59),(R (R Z3936 u76 76) u120 120)⟩,⟨Z805,Z1790,Z2971,Z4027⟩,⟨Z1027,(R u48 Z2016 48),Z3546,Z4144⟩⟩,⟨⟨Z400,Z1282,(R u48 Z2332 48),Z3854⟩,⟨Z650,Z1509,Z2665,(R Z3959 u124 124)⟩,⟨(R u82 Z902 82),Z1854,(R (R Z3201 u61 61) u64 64),Z4054⟩,⟨Z1076,Z2086,Z3601,(R Z4162 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),Z2097,Z3633⟩,⟨(R u1 Z408 1),(R u18 Z1290 18),(R u48 Z2342 48),Z3868⟩,⟨Z660,(R u96 Z1527 96),Z2710,Z3964⟩,⟨(R u82 Z910 82),Z1874,Z3319,Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R Z1154 u55 55),(R u98 Z2152 98),Z3719⟩,⟨(R (R Z509 u66 66) u76 76),Z1341,(R u63 Z2398 63),Z3902⟩,⟨Z725,(R u128 (R u96 Z1647 96) 128),Z2776,Z3984⟩,⟨Z951,(R u98 Z1932 98),Z3445,Z4106⟩⟩,⟨⟨Z300,(R Z1208 u32 32),(R u44 Z2233 44),Z3773⟩,⟨Z556,Z1403,(R Z2539 u97 97),(R Z3922 u76 76)⟩,⟨Z777,(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),(R Z4010 u120 120)⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),Z3506,Z4125⟩⟩,⟨⟨Z335,Z1256,Z2307,Z3823⟩,⟨Z630,Z1479,(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2991,Z4039⟩,⟨Z1043,(R u48 Z2028 48),Z3577,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1108 82),Z2109,Z3644⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2354,Z3880⟩,⟨(R Z670 u69 69),Z1534,(R (R Z2726 u55 55) u61 61),Z3970⟩,⟨Z917,Z1881,Z3325,(R Z4064 u126 126)⟩⟩,⟨⟨(R Z163 u2 2),Z1167,(R u44 Z2179 44),Z3738⟩,⟨Z518,(R Z1364 u59 59),(R u48 (R u44 Z2446 44) 48),Z3908⟩,⟨Z747,(R u128 (R u96 Z1652 96) 128),Z2871,Z3993⟩,⟨Z962,(R u98 Z1942 98),Z3464,(R Z4110 u120 120)⟩⟩,⟨⟨Z309,(R u96 Z1216 96),(R u48 (R u44 Z2240 44) 48),Z3789⟩,⟨(R Z560 u76 76),(R Z1415 u32 32),(R u34 (R u18 Z2560 18) 34),(R Z3928 u76 76)⟩,⟨Z782,Z1763,(R (R Z2960 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3524,(R Z4129 u120 120)⟩⟩,⟨⟨Z345,Z1265,(R (R Z2325 u111 111) u125 125),Z3831⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2647,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R u44 (R u34 Z1813 34) 44),(R u44 Z3085 44),Z4044⟩,⟨Z1051,(R (R Z2063 u112 112) u120 120),Z3589,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1120 82),(R u44 (R u34 Z2119 34) 44),Z3670⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R (R Z2378 u112 112) u126 126),Z3884⟩,⟨Z695,(R u63 Z1566 63),(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z934,(R (R Z1903 u69 69) u97 97),Z3335,Z4088⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1180 u95 95) u119 119),(R (R Z2218 u108 108) u111 111),Z3756⟩,⟨Z525,Z1370,Z2488,Z3913⟩,⟨Z751,(R u34 (R u1 Z1668 1) 34),(R (R Z2881 u55 55) u64 64),Z3998⟩,⟨Z967,(R u98 Z1950 98),Z3489,Z4114⟩⟩,⟨⟨Z317,Z1235,Z2276,Z3801⟩,⟨Z618,Z1447,(R u98 (R u82 Z2586 82) 98),(R Z3933 u76 76)⟩,⟨(R u48 Z790 48),Z1777,Z2966,Z4022⟩,⟨(R u82 Z1012 82),Z2011,Z3540,Z4141⟩⟩,⟨⟨Z353,Z1274,Z2329,Z3837⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),Z2655,Z3954⟩,⟨(R u18 Z894 18),(R u98 Z1838 98),(R (R Z3198 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R Z1070 u69 69),Z2076,Z3595,(R Z4158 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1135,(R u44 (R u34 Z2131 34) 44),Z3688⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R u63 (R u48 Z2388 48) 63),Z3896⟩,⟨Z720,(R u63 Z1572 63),Z2761,(R Z3979 u124 124)⟩,⟨Z941,(R u34 Z1916 34),Z3352,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z212 1),Z1189,(R u48 (R u44 Z2224 44) 48),Z3762⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),Z2513,(R Z3918 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),Z2922,Z4006⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z3496,(R Z4120 u120 120)⟩⟩,⟨⟨Z331,Z1245,(R Z2297 u61 61),Z3810⟩,⟨Z622,(R Z1470 u61 61),(R (R Z2616 u55 55) u59 59),(R Z3937 u76 76)⟩,⟨(R u96 Z806 96),Z1791,Z2972,(R Z4032 u124 124)⟩,⟨Z1032,(R u48 Z2019 48),Z3559,(R Z4145 u120 120)⟩⟩,⟨⟨Z401,Z1285,(R u48 Z2333 48),Z3858⟩,⟨Z651,Z1510,Z2670,(R Z3960 u126 126)⟩,⟨(R u82 Z903 82),Z1860,(R u63 Z3246 63),Z4055⟩,⟨(R u18 Z1077 18),Z2088,Z3603,(R (R Z4163 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1094 18),Z2102,Z3635⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R u48 Z2343 48),Z3873⟩,⟨Z663,(R u96 Z1528 96),(R (R Z2721 u55 55) u61 61),Z3965⟩,⟨(R u82 Z912 82),Z1875,Z3321,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1155 u55 55),(R u98 Z2160 98),Z3722⟩,⟨Z512,Z1349,(R u63 Z2401 63),Z3904⟩,⟨Z726,(R u128 (R u96 Z1648 96) 128),Z2778,Z3985⟩,⟨Z952,(R u98 Z1936 98),Z3456,Z4107⟩⟩,⟨⟨Z305,(R u96 Z1210 96),(R u48 (R u44 Z2235 44) 48),Z3774⟩,⟨Z557,Z1404,Z2541,(R Z3923 u76 76)⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨Z995,Z1985,Z3510,Z4126⟩⟩,⟨⟨Z336,Z1259,Z2311,Z3826⟩,⟨Z631,Z1481,(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),(R u44 (R u34 Z1801 34) 44),(R (R Z3012 u124 124) u126 126),Z4040⟩,⟨Z1044,(R u48 Z2031 48),Z3578,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1109 82),(R Z2112 u97 97),Z3651⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2362,Z3881⟩,⟨Z671,(R u96 Z1538 96),(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨Z922,Z1892,Z3327,Z4079⟩⟩,⟨⟨Z173,(R Z1176 u95 95),(R Z2196 u59 59),Z3739⟩,⟨Z519,(R Z1366 u59 59),(R u48 (R u44 Z2448 44) 48),Z3910⟩,⟨Z748,(R u96 (R Z1653 u95 95) 96),Z2872,Z3994⟩,⟨Z963,(R u98 Z1943 98),Z3465,Z4111⟩⟩,⟨⟨Z310,(R u96 Z1222 96),(R u48 (R u44 Z2241 44) 48),Z3792⟩,⟨(R Z561 u76 76),(R u96 Z1421 96),(R u34 (R u18 Z2561 18) 34),(R Z3929 u76 76)⟩,⟨(R u48 Z784 48),Z1765,(R (R Z2961 u123 123) u125 125),(R Z4016 u126 126)⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3525,Z4130⟩⟩,⟨⟨Z346,Z1267,(R (R Z2326 u111 111) u125 125),Z3832⟩,⟨Z637,(R (R Z1496 u95 95) u125 125),Z2652,Z3949⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R u44 Z3091 44),Z4045⟩,⟨Z1053,Z2064,Z3591,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1121 82),(R u34 Z2122 34),Z3680⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R (R Z2379 u112 112) u126 126),Z3885⟩,⟨Z701,(R u63 Z1568 63),Z2753,Z3976⟩,⟨Z935,(R u34 Z1906 34),Z3337,Z4091⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1181 u95 95) u119 119),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3758⟩,⟨Z529,Z1381,Z2499,(R Z3914 u120 120)⟩,⟨Z752,(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),Z4002⟩,⟨Z969,Z1958,Z3491,Z4117⟩⟩,⟨⟨Z318,Z1236,Z2283,Z3803⟩,⟨Z619,Z1455,(R u98 (R u82 Z2587 82) 98),(R Z3934 u76 76)⟩,⟨(R u48 Z792 48),Z1780,Z2968,Z4023⟩,⟨Z1023,(R u48 Z2013 48),Z3543,Z4142⟩⟩,⟨⟨Z395,Z1277,(R u48 Z2330 48),Z3839⟩,⟨Z647,Z1500,Z2656,Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R (R Z3199 u61 61) u64 64),Z4051⟩,⟨(R Z1072 u69 69),Z2077,Z3596,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1141,(R u34 Z2137 34),Z3697⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),(R u63 (R u48 Z2390 48) 63),Z3897⟩,⟨Z721,(R u63 Z1573 63),Z2762,(R Z3980 u126 126)⟩,⟨Z948,(R u34 Z1917 34),Z3384,(R Z4101 u126 126)⟩⟩,⟨⟨Z287,Z1192,(R u48 (R u44 Z2228 44) 48),Z3763⟩,⟨Z551,(R (R Z1393 u95 95) u123 123),Z2525,(R Z3919 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2932,Z4007⟩,⟨(R u18 Z974 18),Z1980,Z3498,Z4121⟩⟩,⟨⟨Z332,Z1247,(R Z2299 u61 61),Z3813⟩,⟨Z625,(R Z1471 u61 61),(R (R Z2619 u55 55) u59 59),(R (R Z3938 u76 76) u124 124)⟩,⟨(R u96 Z811 96),Z1792,Z2977,Z4034⟩,⟨Z1037,(R u48 Z2020 48),Z3560,(R Z4146 u120 120)⟩⟩,⟨⟨Z402,Z1286,Z2337,Z3860⟩,⟨Z654,Z1519,(R (R Z2699 u120 120) u124 124),Z3961⟩,⟨(R u82 Z906 82),Z1866,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4057⟩,⟨(R u18 Z1081 18),Z2091,Z3613,(R (R Z4164 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),Z2103,Z3639⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R u48 Z2344 48),Z3874⟩,⟨(R Z666 u69 69),(R u96 Z1529 96),(R (R Z2722 u55 55) u61 61),Z3967⟩,⟨(R u82 Z914 82),Z1877,Z3323,Z4062⟩⟩,⟨⟨(R u65 Z130 65),Z1156,(R u98 Z2161 98),Z3733⟩,⟨Z513,Z1355,(R u63 Z2402 63),Z3906⟩,⟨Z729,(R u128 (R u96 Z1650 96) 128),Z2779,Z3986⟩,⟨Z960,(R u98 Z1937 98),Z3460,Z4108⟩⟩,⟨⟨Z307,(R u96 Z1213 96),(R u48 (R u44 Z2236 44) 48),Z3784⟩,⟨Z558,Z1410,(R u34 (R u18 Z2551 18) 34),(R Z3924 u76 76)⟩,⟨Z779,Z1746,Z2958,(R Z4013 u124 124)⟩,⟨(R u82 Z997 82),Z1997,Z3517,Z4127⟩⟩,⟨⟨Z343,Z1260,Z2320,Z3829⟩,⟨Z632,Z1490,(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z3013 u124 124) u126 126),Z4042⟩,⟨Z1046,Z2041,Z3579,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),(R Z2114 u97 97),Z3663⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2364,Z3882⟩,⟨Z681,(R u96 Z1540 96),(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨Z924,(R (R Z1900 u69 69) u97 97),Z3328,Z4081⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1177 u95 95) u119 119),Z2211,Z3745⟩,⟨Z522,(R Z1367 u59 59),(R u48 (R u44 Z2453 44) 48),Z3911⟩,⟨Z749,(R u34 (R u1 Z1663 1) 34),Z2878,Z3996⟩,⟨Z964,(R u98 Z1948 98),Z3467,(R Z4112 u124 124)⟩⟩,⟨⟨Z314,(R u96 Z1225 96),(R u48 (R u44 Z2242 44) 48),Z3793⟩,⟨(R Z562 u76 76),(R u96 Z1425 96),(R u98 (R u82 Z2577 82) 98),(R Z3930 u76 76)⟩,⟨(R u48 Z786 48),Z1768,(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3538,(R Z4131 u124 124)⟩⟩,⟨⟨(R Z348 u69 69),Z1268,(R Z2327 u125 125),Z3833⟩,⟨Z639,(R (R Z1497 u95 95) u125 125),Z2653,Z3950⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),(R Z4046 u120 120)⟩,⟨Z1058,Z2070,Z3593,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1129,(R u34 Z2125 34),Z3684⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),(R (R Z2381 u112 112) u126 126),Z3886⟩,⟨Z706,(R u63 Z1569 63),Z2755,(R Z3977 u120 120)⟩,⟨Z937,(R u34 Z1910 34),Z3339,Z4093⟩⟩,⟨⟨(R u1 Z207 1),Z1182,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3759⟩,⟨Z531,(R (R Z1389 u95 95) u123 123),Z2511,(R Z3916 u124 124)⟩,⟨Z755,(R u34 Z1719 34),(R (R Z2884 u55 55) u64 64),Z4004⟩,⟨Z970,Z1962,Z3493,Z4118⟩⟩,⟨⟨Z320,Z1239,Z2285,Z3806⟩,⟨Z620,Z1464,Z2594,(R Z3935 u76 76)⟩,⟨(R u48 Z795 48),Z1789,Z2969,Z4024⟩,⟨Z1025,Z2014,Z3545,Z4143⟩⟩,⟨⟨Z399,Z1280,(R u48 Z2331 48),Z3848⟩,⟨Z648,Z1507,Z2664,(R Z3957 u120 120)⟩,⟨(R u82 Z901 82),Z1852,(R (R Z3200 u61 61) u64 64),Z4053⟩,⟨(R Z1074 u69 69),Z2083,Z3598,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1151 u55 55),(R u98 Z2148 98),Z3703⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),(R u63 (R u48 Z2392 48) 63),Z3899⟩,⟨Z723,(R u128 (R u96 Z1645 96) 128),Z2767,Z3982⟩,⟨Z949,(R u34 Z1918 34),Z3385,Z4103⟩⟩,⟨⟨Z288,Z1198,(R u48 (R u44 Z2229 44) 48),Z3764⟩,⟨Z554,Z1394,(R Z2537 u97 97),(R Z3920 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),Z3500,(R Z4122 u124 124)⟩⟩,⟨⟨Z333,Z1248,(R Z2300 u61 61),Z3816⟩,⟨Z627,(R Z1473 u61 61),(R (R Z2620 u55 55) u59 59),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u96 Z817 96),(R Z1794 u97 97),Z2978,Z4036⟩,⟨Z1038,Z2021,Z3572,Z4148⟩⟩,⟨⟨Z403,Z1287,Z2339,Z3861⟩,⟨Z656,(R Z1521 u32 32),Z2700,Z3962⟩,⟨(R u82 Z907 82),Z1867,Z3317,Z4058⟩,⟨(R u18 Z1083 18),Z2093,Z3620,(R Z4165 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
