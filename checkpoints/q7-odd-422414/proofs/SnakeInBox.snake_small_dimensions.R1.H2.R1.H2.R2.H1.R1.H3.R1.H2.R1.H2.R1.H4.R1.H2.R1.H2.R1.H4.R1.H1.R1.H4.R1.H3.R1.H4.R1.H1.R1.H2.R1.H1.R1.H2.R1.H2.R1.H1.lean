import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354072559706) (lf 141838208024582) (lf 141838208024582)) (lf 11879686315) (lf 133605092909203) (lf 1711436585663037500)) (node (lf 3422740499) (lf 170427993604118) (lf 8389369947) (lf 3522875)) (node (lf 50029859676187) (lf 1679561) (lf 66527500755017) (lf 3342697)) (node (lf 2214830105) (lf 1053962173263995018) (lf 1657386792527724592) (lf 131951596797976))) (node (node (lf 10134610055) (lf 166029074677774) (lf 16443416787) (lf 3260675)) (node (lf 954862087250813074) (lf 1116994424628641944) (lf 1135028616763703500) (lf 3211591)) (node (lf 102814874558603) (lf 127008023060679) (lf 1080992019110232232) (lf 3539313)) (node (lf 6912663591) (lf 15906611405) (lf 1666395090623021106) (lf 100066161770526))) (node (node (lf 9597722763) (lf 63225610002451) (lf 14430027926) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 4094124085) (lf 6241787937) (lf 3293523)) (node (lf 103914386186389) (lf 7047159881) (lf 129758144315562) (lf 3416479)) (node (lf 7046832169) (lf 114363102478478) (lf 66528305913909) (lf 128655075131446))) (node (node (lf 5301723147) (lf 7852171315) (lf 51133398212635) (lf 3440943)) (node (lf 7895918115861830975622) (lf 139100905971869) (lf 57731273252903) (lf 3408225)) (node (lf 10551960966121102983190) (lf 12175256455500821782538) (lf 139104127639725) (lf 1785946)) (node (lf 7181131819) (lf 63227757764691) (lf 1135043461982617780) (lf 128656685744206)))) (node (node (node (node (lf 9799024774) (lf 133056342933606) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 1089988771796639890) (lf 139104664395965)) (node (lf 5570453523) (lf 12416639143) (lf 6241820701) (lf 3408193)) (node (lf 32437673615371) (lf 1630279) (lf 13282160193960348811304) (lf 3506539)) (node (lf 10805821596) (lf 7315497035) (lf 132507057660081) (lf 86871887822876))) (node (node (lf 13355901063) (lf 925745) (lf 1761367) (lf 3350935)) (node (lf 17044108140551) (lf 33539064422427) (lf 1135028616360984732) (lf 3293515)) (node (lf 120407194820747) (lf 118211393151111) (lf 59930565173323) (lf 3277173)) (node (lf 100616656707719) (lf 1695823) (lf 133605898215603) (lf 119857371365406))) (node (node (lf 11476787339) (lf 11289920815357093109778) (lf 5973401673) (lf 3490079)) (node (lf 87421443301511) (lf 68723570860085) (lf 1585318751787155488) (lf 3490135)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 68727060930667) (lf 3408255)) (node (lf 12416589993) (lf 5436465229) (lf 139104933028083) (lf 113262180548666))) (node (node (lf 5301854223) (lf 12685058227) (lf 12765570287405265141786) (lf 3277107)) (node (lf 10330573015638421454856) (lf 1532087) (lf 1612345298024710182) (lf 3539297)) (node (lf 88521357615255) (lf 129206509478091) (lf 132507057627309) (lf 1982578)) (node (lf 102815948431499) (lf 63227757748243) (lf 206716307144808) (lf 138552290541646)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 5973385299) (lf 139104597278908)) (node (lf 12013723795) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 50031738707979) (lf 47834057990151) (lf 132506789404873) (lf 3309933)) (node (lf 1482921) (lf 7315628109) (lf 132506722107568) (lf 117658213859356))) (node (node (lf 109962438189190) (lf 16107577516) (lf 12617996333166656897094) (lf 3547567)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 778271) (lf 3490127)) (node (lf 8043492070650799079562) (lf 1035941177416278150) (lf 1630362445917470762) (lf 3375481)) (node (lf 100066833784966) (lf 12322848423588720623686) (lf 133605831098546) (lf 133051511095326))) (node (node (lf 13624500363) (lf 133603213631667) (lf 8120901717) (lf 3227941)) (node (lf 118209782161559) (lf 8389107757) (lf 194621209362531) (lf 3391835)) (node (lf 8117414155484147122316) (lf 1663051) (lf 68727060930605) (lf 3539327)) (node (lf 15637881001) (lf 7583965257) (lf 139104664576181) (lf 128655343566906))) (node (node (lf 86871016292486) (lf 16443187381) (lf 120960977617098) (lf 3408183)) (node (lf 6789122479188201341064) (lf 4094042145) (lf 127558852821190) (lf 3359079)) (node (lf 10671546511) (lf 129206375243915) (lf 1135039063399170220) (lf 86871619387416)) (node (lf 102266125508746) (lf 120410953392339) (lf 16712106216) (lf 131955757547606)))) (node (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 2886000655) (lf 7852466261) (lf 3162371)) (node (lf 14161436819) (lf 136901614182553) (lf 121510733389981) (lf 3227973)) (node (lf 87421711769739) (lf 12027736550504451858438) (lf 136905372803273) (lf 3408241)) (node (lf 3691323431) (lf 13758980237) (lf 63228563054643) (lf 131951865233436))) (node (node (lf 2885804043) (lf 63225610018867) (lf 118211661586583) (lf 3211543)) (node (lf 47830836371463) (lf 12550824091) (lf 6376054863) (lf 3260753)) (node (lf 1286173) (lf 5973286983) (lf 130307900334251) (lf 3187075)) (node (lf 1384489) (lf 114912858267791) (lf 66528306159669) (lf 113261912113206))) (node (node (lf 112161729912970) (lf 1089971177462849682) (lf 8120901657) (lf 3211559)) (node (lf 118208171532423) (lf 139100906021045) (lf 16242229475) (lf 3244381)) (node (lf 18144022454287) (lf 58829979639883) (lf 139104396091627) (lf 1490998)) (node (lf 3959791659) (lf 114912791199944) (lf 139104664330421) (lf 138550948364346))) (node (node (lf 1204243) (lf 1499191) (lf 120410617757850) (lf 3522871)) (node (lf 828750302635278472) (lf 21475229728) (lf 127008761233574) (lf 3539303)) (node (lf 2214846493) (lf 129207314768011) (lf 62129454063665) (lf 117657945423896)) (node (lf 7315234859) (lf 120410819158163) (lf 136905574121656) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 133605361344659) (lf 1711436585662906428)) (node (lf 5570224147) (lf 1396146124410372118) (lf 6241869853) (lf 3277117)) (node (lf 50031738724379) (lf 1745097) (lf 66527500754985) (lf 3359083)) (node (lf 270365) (lf 1679437) (lf 1657386792259289136) (lf 133051108442136))) (node (node (lf 11208351879) (lf 1450033) (lf 14295916693) (lf 3285391)) (node (lf 954862087519248530) (lf 1531963) (lf 995415378645057692) (lf 3342663)) (node (lf 120407060603019) (lf 118210990497927) (lf 1117020816129196200) (lf 3391859)) (node (lf 6912532487) (lf 14832738445) (lf 134706483716307) (lf 102265185058846))) (node (node (lf 11476770955) (lf 63225878437907) (lf 118211594469526) (lf 3408159)) (node (lf 87421443301523) (lf 4094124077) (lf 1585318752055656528) (lf 3342675)) (node (lf 121508719730843) (lf 14027399367) (lf 1062978719843958954) (lf 3539325)) (node (lf 11879653543) (lf 114363102445710) (lf 13724918087124272185396) (lf 131953610063926))) (node (node (lf 2080497671) (lf 4094074901) (lf 12765570287955625001034) (lf 3457327)) (node (lf 7896026202252887867526) (lf 139100905906333) (lf 1612345848116297798) (lf 3440993)) (node (lf 10551960966121102983182) (lf 12175328513094859710474) (lf 130307900154029) (lf 1884262)) (node (lf 7181000715) (lf 63228026200147) (lf 2039929) (lf 131955220676686)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 1089990970819895442) (lf 139104127525053)) (node (lf 10403094675) (lf 12282388631) (lf 8389369933) (lf 3440961)) (node (lf 50029859659787) (lf 47834058006599) (lf 13282196222757367775272) (lf 3539307)) (node (lf 10805821592) (lf 6241787981) (lf 132506990739664) (lf 100066027552796))) (node (node (lf 13356032135) (lf 7583703085) (lf 48934106587207) (lf 3449251)) (node (lf 30238650343447) (lf 32439015923739) (lf 778331) (lf 3342667)) (node (lf 120409073868947) (lf 127007486173319) (lf 59930564976683) (lf 3309941)) (node (lf 127005875314855) (lf 44535523139599) (lf 134156727894226) (lf 126454441230366))) (node (node (lf 13624270987) (lf 133602945179827) (lf 8120901719) (lf 3522847)) (node (lf 118208171548823) (lf 68723570860061) (lf 1859683) (lf 3539287)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 62129722712141) (lf 3441023)) (node (lf 11879653513) (lf 5436465225) (lf 136905641320661) (lf 117660227125306))) (node (node (lf 9961593097067773902854) (lf 16443154611) (lf 121510733439179) (lf 3309875)) (node (lf 88520954929301) (lf 1532063) (lf 128108608643271) (lf 3162467)) (node (lf 10805829783) (lf 113813212455051) (lf 139104127393965) (lf 2031736)) (node (lf 129205167038635) (lf 63228026183699) (lf 206716307144792) (lf 119861129461846)))) (node (node (node (node (lf 4764852231) (lf 138554169589866) (lf 4764852231) (lf 4764852231)) (lf 3288686631) (lf 6241820755) (lf 139104060407996)) (node (lf 14161207443) (lf 136901614297257) (lf 139103053766869) (lf 3547567)) (node (lf 85231410240267290920763402) (lf 56630151012359) (lf 132506789404841) (lf 3342701)) (node (lf 1482925) (lf 14027432139) (lf 1085497268139327664) (lf 119857237147676))) (node (node (lf 1138699) (lf 16107577512) (lf 12617996333166656897046) (lf 3383707)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 6376087639) (lf 3539279)) (node (lf 8043618172539944263826) (lf 1035945575462789254) (lf 1630362445917274154) (lf 3424633)) (node (lf 126456052383911) (lf 12322848423588720623630) (lf 2007157) (lf 136350046027806))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 5973385241) (lf 3260709)) (node (lf 118208171532435) (lf 8389107741) (lf 194621209395299) (lf 3473755)) (node (lf 8117414157133615890572) (lf 50033081294923) (lf 13429734148749316948012) (lf 1245208)) (node (lf 15637749897) (lf 12396716465226540220488) (lf 134706483601589) (lf 131953878499386))) (node (node (lf 113259295359110) (lf 12685058197) (lf 990912328639266970) (lf 3424567)) (node (lf 720660063086346376) (lf 21475328048) (lf 127558852821158) (lf 3424615)) (node (lf 720663361889681550) (lf 129207314800843) (lf 1974385) (lf 100065759117336)) (node (lf 128654404575370) (lf 133605092925651) (lf 136905574121656) (lf 133055269191766)))) (node (node (node (node (lf 10134560903) (lf 136355683172466) (lf 10134560903) (lf 10134560903)) (lf 166029477363750) (lf 7852499029) (lf 3187075)) (node (lf 86321931657363) (lf 833265998702641304) (lf 139103053766813) (lf 3293509)) (node (lf 120407194837147) (lf 118211393167559) (lf 136905372803241) (lf 3457393)) (node (lf 6912548903) (lf 14832771277) (lf 1666395641519816786) (lf 133051376877596))) (node (node (lf 5033287691) (lf 63225878454323) (lf 14430126278) (lf 3490073)) (node (lf 47832447049751) (lf 12550758555) (lf 6376054815) (lf 3342673)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 129207851638955) (lf 3219847)) (node (lf 3288670247) (lf 113813078204559) (lf 68727329415221) (lf 117659958689846))) (node (node (lf 1171471) (lf 1089973376486105234) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 118209782210711) (lf 103916399599773) (lf 16242262243) (lf 3342685)) (node (lf 18144022421519) (lf 50033081278475) (lf 132507057873101) (lf 1523770)) (node (lf 7181017131) (lf 131955422757064) (lf 1135043461982863540) (lf 117661569302606))) (node (node (lf 1543675923) (lf 30239992635415) (lf 1810525) (lf 3359035)) (node (lf 828750302635262088) (lf 630857) (lf 1908841) (lf 3178857)) (node (lf 2214846489) (lf 1053962173398221003) (lf 1657386792527921232) (lf 119856968712216)) (node (lf 4094042157) (lf 133604958691475) (lf 2072701) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 1089990970954121427) (lf 1711436585126035516)) (node (lf 3422773267) (lf 12416639155) (lf 68725718605853) (lf 3350935)) (node (lf 32437673615379) (lf 1745101) (lf 66528037642313) (lf 3391851)) (node (lf 270361) (lf 5436448843) (lf 132507057856721) (lf 136349643374616))) (node (node (lf 13355835527) (lf 401453) (lf 16443482325) (lf 3293443)) (node (lf 1237015) (lf 33539064487979) (lf 1135028616763703452) (lf 3162443)) (node (lf 120409073885339) (lf 127007083520135) (lf 1117024664621220008) (lf 3424627)) (node (lf 56628540137479) (lf 15906480269) (lf 134706483716275) (lf 113260301500446))) (node (node (lf 13624254603) (lf 11289668611578937106450) (lf 5973401685) (lf 3440927)) (node (lf 100615582834835) (lf 4094124061) (lf 1585318752055656480) (lf 3359063)) (node (lf 121506840682645) (lf 15638012103) (lf 129207784521898) (lf 3359103)) (node (lf 12416524455) (lf 113813011087502) (lf 13724936101522781667380) (lf 136351656640566))) (node (node (lf 43432789794823) (lf 7852236853) (lf 12765570287955625000986) (lf 3506479)) (node (lf 7896026205551422750854) (lf 851282596235411612) (lf 1612345848116297766) (lf 3490145)) (node (lf 10551960966121102950414) (lf 12175328519691929477130) (lf 139104396091597) (lf 1917034)) (node (lf 58827831861259) (lf 63228026216531) (lf 66528306077785) (lf 133054732320846)))) (node (node (node (node (lf 1006706695) (lf 138553901154406) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 1089990970954113170) (lf 139104597410012)) (node (lf 14161191059) (lf 12282290327) (lf 6241755165) (lf 3473729)) (node (lf 50031738740763) (lf 56630687899719) (lf 13282196226605859799080) (lf 3178861)) (node (lf 160532187676712) (lf 7315529805) (lf 132506990739632) (lf 102265050841116))) (node (node (lf 7305658333200028598407) (lf 7583703081) (lf 48934106587159) (lf 3482023)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 778327) (lf 3359055)) (node (lf 120409073868939) (lf 127008023044231) (lf 58830516477995) (lf 3342709)) (node (lf 127004935774343) (lf 44535523106831) (lf 134156727894194) (lf 128653464518686))) (node (node (lf 11476885643) (lf 133603213615283) (lf 5973401625) (lf 3178789)) (node (lf 100615582834823) (lf 4094074909) (lf 63229100089443) (lf 3211609)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 68726792478797) (lf 3473791)) (node (lf 15637815465) (lf 7583965263) (lf 136905641320629) (lf 119859250413626))) (node (node (lf 113810124955787) (lf 12685090997) (lf 121510733439131) (lf 3326259)) (node (lf 101715094462613) (lf 1499295) (lf 128108608413863) (lf 3309923)) (node (lf 10805829775) (lf 129207314784459) (lf 1080994218401956012) (lf 2064508)) (node (lf 129204227498123) (lf 12470512451469814947858) (lf 206716307046488) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 3288686607) (lf 7852433491) (lf 1139544861982818492)) (node (lf 12013756563) (lf 136901614297241) (lf 121510733455517) (lf 3178821)) (node (lf 85232590957988797898440714) (lf 12027664488512367419398) (lf 136904835915977) (lf 3285391)) (node (lf 12081004712) (lf 14832738507) (lf 1990771) (lf 126454307012636))) (node (node (lf 1006739467) (lf 1466419) (lf 12617996333166656798742) (lf 3211535)) (node (lf 47832446984211) (lf 12685107379) (lf 6376087631) (lf 3178833)) (node (lf 8043618172539944263818) (lf 1646665) (lf 1630361895557480490) (lf 3449251)) (node (lf 126455112851590) (lf 12322848423588720590862) (lf 68727597867123) (lf 138549069316126))) (node (node (lf 95118293049483) (lf 133603213598867) (lf 8120901705) (lf 3309861)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 133606435250403) (lf 3490139)) (node (lf 1302559) (lf 58829174317131) (lf 13429788191944845393964) (lf 1277980)) (node (lf 8560118009301034123400) (lf 132505178595533) (lf 139104933028053) (lf 133053390143546))) (node (node (lf 113260302033034) (lf 16443220149) (lf 120960977617050) (lf 3473719)) (node (lf 828750302635278484) (lf 21475328032) (lf 1044962122311188646) (lf 3457383)) (node (lf 1318945) (lf 120410416439435) (lf 62129722695729) (lf 102264782405656)) (node (lf 3288703019) (lf 118211795902611) (lf 16712106168) (lf 136353804124246)))) (node (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 166029477363726) (lf 7852433429) (lf 3195139)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 139103053717661) (lf 3342661)) (node (lf 102814874558611) (lf 127007486189767) (lf 132506789159081) (lf 3482023)) (node (lf 56628540153895) (lf 15906513101) (lf 1666395641519816754) (lf 136349911810076))) (node (node (lf 2885902347) (lf 32439284424723) (lf 14430126230) (lf 3244315)) (node (lf 47832446984199) (lf 846779546229620890) (lf 6375989279) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 5973352521) (lf 129758144512202) (lf 3375485)) (node (lf 7046766631) (lf 114363102478534) (lf 68727597867093) (lf 119858981978166))) (node (node (lf 2080497675) (lf 1482805) (lf 1794139) (lf 3309867)) (node (lf 118209782145159) (lf 139100906021037) (lf 1892455) (lf 3318163)) (node (lf 17044242358287) (lf 58829174300683) (lf 132507057873069) (lf 1687630)) (node (lf 58827831877675) (lf 1728595) (lf 1117027414004367540) (lf 119860592590926))) (node (node (lf 1812111379) (lf 170427993702438) (lf 6241869909) (lf 3391803)) (node (lf 1269787) (lf 696393) (lf 66528037642343) (lf 3211625)) (node (lf 270367) (lf 981897982156300426) (lf 1657386792527921200) (lf 126454038577176)) (node (lf 7315267629) (lf 133605361377491) (lf 68727329235005) (lf 131956025983066))))) (node (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 981902380739747986) (lf 139104664527069)) (node (lf 5570256915) (lf 101717107957911) (lf 8389369941) (lf 3375425)) (node (lf 50029859659795) (lf 14228750536) (lf 66528037642281) (lf 3457387)) (node (lf 88521357631641) (lf 6241755211) (lf 132507057856689) (lf 138548666662936))) (node (node (lf 11208417415) (lf 401449) (lf 16443416725) (lf 3326211)) (node (lf 17044108140563) (lf 33539064487963) (lf 1135028616763637916) (lf 3244363)) (node (lf 120407194820755) (lf 127008023109831) (lf 1925227) (lf 3539315)) (node (lf 10847144912192706764806) (lf 8707854109071898132620) (lf 134706483585203) (lf 117658348077086))) (node (node (lf 10403045515) (lf 11289920813158069854226) (lf 66526426882133) (lf 3473695)) (node (lf 118207768879251) (lf 8389107771) (lf 1585318752055590944) (lf 3424599)) (node (lf 121508719730837) (lf 13490512009) (lf 1941613) (lf 3383707)) (node (lf 15637749927) (lf 1712209) (lf 13724936103172250435636) (lf 138550679928886))) (node (node (lf 5301723143) (lf 12416622771) (lf 12765570287955624935450) (lf 3522863)) (node (lf 10330573015638421454868) (lf 1135011022429913260) (lf 1612345848116068390) (lf 3514795)) (node (lf 10551960965571011592206) (lf 120410416455883) (lf 139104396091565) (lf 1966192)) (node (lf 10994736881380184383498) (lf 50033618214931) (lf 1693419988130267224) (lf 136353267253326)))) (node (node (node (node (lf 1543626759) (lf 131957099724906) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 1744981) (lf 139104597409980)) (node (lf 10403111059) (lf 828762948696850582) (lf 8389369885) (lf 3506497)) (node (lf 50031738707987) (lf 56630687948871) (lf 136905372803303) (lf 3244397)) (node (lf 1417385) (lf 5436448781) (lf 132506990543024) (lf 113260167282716))) (node (node (lf 110511187370119) (lf 11879678120) (lf 48934106488855) (lf 3514795)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 778319) (lf 3457359)) (node (lf 6862900449933387776138) (lf 963883583378350214) (lf 1630362445917470794) (lf 3252619)) (node (lf 127005875298439) (lf 43435743043599) (lf 134156727763122) (lf 131951999451166))) (node (node (lf 13624369291) (lf 133602810945683) (lf 66526426882121) (lf 3195173)) (node (lf 118207768879239) (lf 8389107765) (lf 194620672491619) (lf 3359067)) (node (lf 8117414157133615939724) (lf 1044949476249747592) (lf 68727060930637) (lf 3506559)) (node (lf 12416524425) (lf 7583965261) (lf 139104664576213) (lf 126456320278586))) (node (node (lf 113810124955783) (lf 12416622741) (lf 120410684874907) (lf 3359031)) (node (lf 101715631349911) (lf 12483739806) (lf 127008828350631) (lf 3342691)) (node (lf 10671579287) (lf 120410282221707) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 129205167022219) (lf 12470512453668838203410) (lf 136905641238713) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 3288653839) (lf 6241853525) (lf 3129438)) (node (lf 14161240211) (lf 136901614280857) (lf 139103053766861) (lf 3195205)) (node (lf 87421711769747) (lf 12027736546106405347334) (lf 136904835915945) (lf 3375473)) (node (lf 1368103) (lf 15906480331) (lf 64329148424243) (lf 128653330300956))) (node (node (lf 1812062219) (lf 32439284441139) (lf 12617996332616565440534) (lf 3162391)) (node (lf 30238650327047) (lf 12685107371) (lf 6376087583) (lf 3211601)) (node (lf 8043618172539877081226) (lf 5436416071) (lf 130307900334283) (lf 3506553)) (node (lf 126456052375686) (lf 12322848423038629232654) (lf 66528306159701) (lf 102266795671606))) (node (node (lf 112711552835723) (lf 837769598330101906) (lf 5973286937) (lf 3326245)) (node (lf 100615985488007) (lf 103916399665309) (lf 15705358563) (lf 3539291)) (node (lf 18144022454295) (lf 58829979623499) (lf 13429788193594314162220) (lf 1294366)) (node (lf 1400875) (lf 132505178595529) (lf 139104933028021) (lf 136351925076026))) (node (node (lf 113260302033030) (lf 16443154581) (lf 120960977551514) (lf 3506487)) (node (lf 828746454143238280) (lf 175925887369248) (lf 127558852591782) (lf 3506535)) (node (lf 2214846493) (lf 129206509461643) (lf 62129722499121) (lf 113259898847256)) (node (lf 4094009387) (lf 133605361361107) (lf 16712007864) (lf 138552827412566)))) (node (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 166029477330958) (lf 14832804051) (lf 3227907)) (node (lf 117108525703317) (lf 1116994424628740248) (lf 139103053652125) (lf 3162439)) (node (lf 120407060603027) (lf 113812943986823) (lf 136904835670185) (lf 3506545)) (node (lf 3691307015) (lf 14027432077) (lf 1666395641519685682) (lf 138548935098396))) (node (node (lf 5033385995) (lf 63225878470707) (lf 118211594469526) (lf 3490077)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 6241853521) (lf 3277139)) (node (lf 88521223397525) (lf 7047094345) (lf 129758144512170) (lf 3391869)) (node (lf 3288670217) (lf 936862535504150670) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 43432789794827) (lf 4094074931) (lf 51133398278219) (lf 3359023)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 57731273482279) (lf 3375457)) (node (lf 86441664234464075638292494) (lf 58829979607051) (lf 139104127639757) (lf 1753174)) (node (lf 3959775243) (lf 50033618231379) (lf 1135041812513849524) (lf 126457662455886))) (node (node (lf 1812127763) (lf 170427993702422) (lf 6241869901) (lf 3506491)) (node (lf 32437673631771) (lf 178126521466952) (lf 62129454243913) (lf 3309929)) (node (lf 2214830105) (lf 1053955576194228362) (lf 13577312604388730732592) (lf 128653061865496)) (node (lf 7315365933) (lf 120410953375891) (lf 1711436585663037532) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf34410c4af0761 0xf141a183c09047 0x209e184843a904b 0x1902378c7470de1) (w 0x20a634386418e8e 0x1a1a330c7350cc1 0x11643c0482b8e8e 0x4340b0482d902e)) (q (w 0x1f5c255817d105f 0x1a42418c8010f66 0x18bc34746918c62 0x1cca419c64905f2) (w 0x20de34588358e6a 0x2241cc4d509e1 0x1d1c32f483b8802 0x20f639a86e28cbf))) (q (q (w 0x12c426447338e66 0x84004483f82fa 0x210e32086de9083 0x211631987450c2d) (w 0x1b7a423c7470e61 0x1d1c3a248498e8e 0x213630b86df1097 0x1d1c33d484f8992)) (q (w 0x13a431686f48cf7 0x212e425873090a3 0x11c2423c8470cdd 0xd24292485386e6) (w 0x215e01083c290ab 0x1c5a42cc04b0011 0x21763a2885b8e8e 0x192a42fc36b060d)))) (q (q (q (w 0x1cbc38748618c62 0x155617f85550d32 0x1c5a431c1a10435 0x8a417c48658cbe) (w 0x21a63a7861690cf 0x192c30b86310ea1 0x198c38e86468c97 0x5f405d882e90d7)) (q (w 0xb143cc486d895a 0x21c6067844090df 0x5f4439c10d02c5 0x21de0f0821c90eb) (w 0x2243cc68705f1 0xb1c179487b84aa 0x21fe1a1844090fb 0xd0c19883d5060d))) (q (q (w 0x220e43581629103 0x183a442c26704ad 0x1a1a443c203040a 0x15642c548898cf6) (w 0x1cfc3a086e09117 0x223e28c85f0911b 0x1a3c448c6e70dc9 0x1aba44ac4c71127)) (q (w 0x1b9c35846af8e3a 0x19ca332c6650d63 0x210c263462b8c56 0x57e258815f112f) (w 0x226639f87410d11 0x2244dc4b30f51 0x2244ec11f0246 0x228608e889f8242))))) (q (q (q (q (w 0x1b7c451c7470d9d 0x229e317867e914b 0x190c33ec7410cf9 0x229e45386d49153) (w 0x22ae450889d0f99 0x1a7244ac89505ed 0x22b632b82ff0c52 0x22457c3270779)) (q (w 0x1d2c30b48b187fe 0x125c1b384768e97 0x22d61fe843a9167 0x87c45bc62d0cc5) (w 0x1b400448b98d1a 0x4d400381329177 0x1e9425d87da8267 0x12f425c87a6826b))) (q (q (w 0x4a40044135826a 0x1d1c33748bd824e 0xa0445fc6870cdf 0x230e11a82ae9183) (w 0x1924140862f0ced 0x231639a86c68cef 0x1d1c36248c78c8a 0x232631586448d8b)) (q (w 0x1c862c186310e41 0x185c331871d0e99 0x199a465c21f0cc7 0x125c18348cd8c62) (w 0x1eec22587c4919f 0x234e36286de91a3 0x192246ac7410e7d 0x71c0ca46498c5e)))) (q (q (q (w 0x18bc37284c691af 0x92431186688c5f 0x1a5417f46238ca6 0x634314865691b3) (w 0x195e04984748c53 0x1b7a46dc5c90be9 0xbda46ec21f0cbe 0x12b43e548df9126)) (q (w 0x238e1ff843c91c3 0x16b2472c3750011 0x135429f48e78b92 0x22e645c82f691d3) (w 0x1ab2475c1270011 0x23be36f88ed8e8e 0x17c2478c7410da1 0x1abc32348f38b92))) (q (q (w 0x1fc428787ec91eb 0x1986330867291ef 0xf0c1de804b00e1 0x226e44d87a68ce7) (w 0x226c25d84b70fd5 0x23e61ba84709137 0x23ee16382c50f3d 0x185c17b882b0e89)) (q (w 0x1f3c16287949057 0x20ce419816491fb 0x23fe10f886b02c9 0x10f2480c8810b21) (w 0x71c2c8490387ea 0xd2429149058386 0x1e52483c58f0b1a 0x24263e787ab01fe)))))) (q (q (q (q (q (w 0x5923a7c6e70e9d 0x18b438d464b8c96 0x13c2a084da9217 0x80c1068540921b) (w 0x24461ce8570921f 0x244e181830507b5 0xf0a381c7470e05 0x78415847478656)) (q (w 0x64414f49158596 0x1cd4392429f8542 0x1c961c983808543 0x16442c6839d0add) (w 0x164248cc1d1122f 0xc041ce891b8a46 0xa72483c9070ade 0x8ba14ec18f0326))) (q (q (w 0x7140d9491d8392 0x247e25587608367 0xc1a490c4b10ead 0x1d04338492387e2) (w 0x1bc45d49258e46 0x249e39885ec9177 0x24a606c80d30011 0xaba495c2010329)) (q (w 0x1862496c2f51112 0x4326892f8e72 0x76c0f18931831a 0x24ce2da87b283b7) (w 0x882391c7410e45 0x11c038493583c2 0x24cc3da48eb91d6 0x186c30c80009267)))) (q (q (q (w 0x186e1a183328c33 0xf0a38cc8d50e31 0x211c2f649378052 0x186c1e048478502) (w 0x2224158461b878a 0x1f5a49dc2f51273 0x12bc3f2493d83c2 0x250625787b8927f)) (q (w 0x224a1c3d7060d 0x18c43404945811e 0x1a060d084e88c63 0x19d24a3c4af0eb9) (w 0x13c2a249498c5a 0xdcc1e2494b809a 0x163c1a483d8929b 0x12c2a2494f8b1a))) (q (q (w 0x12b43ed49518092 0x254e2ac853e8fb7 0x1a32356c85b0d59 0x16cc306462d8c5a) (w 0x216e162892c8d1b 0x1842316c62d0e35 0x183238dc5b3057e 0x8fc42d492d8ab2)) (q (w 0x255e02681f092ab 0x233a4acc5e50b35 0x256e23888cf8926 0x11e23edc4af0fb5) (w 0x9fa4aec12b07fe 0x1a324afc2f5117e 0x1c1a346c59b0a8e 0x9d430647078e3a))))) (q (q (q (q (w 0x252437a471d8c26 0x2526274827d0deb 0x184c30682750bb9 0x258e11f82ae92c3) (w 0x1c124b2c1e10a65 0x9a412b47058e82 0x25a6210840892cf 0x15b24b5c3d70785)) (q (w 0x30c00445898b12 0x133429a496d8192 0x25c62a3861292df 0x162a4b9c6310559) (w 0x219410e49758a22 0x25de212861290cb 0x1af24bcc4af0fbd 0x25ee34a86bd8e72))) (q (q (w 0x1fa2352c7390d49 0xdcc23c497d8b6a 0x26062ea861092ff 0x18124c1c2290ecd) (w 0x17842d649858a92 0x262604b8008930f 0x16024c5c3fd08f1 0x1cd4379498d8a92)) (q (w 0x1cd619383c48de7 0xef24c7c31b060d 0x73429149918636 0x110a291c58b0b1e) (w 0x198410d49938652 0x107c18346618502 0x17dc13885de932b 0x63c11849978be2)))) (q (q (q (w 0x265421e42318466 0x8ce18d84770736 0xa6a4ccc68d0a5d 0x744290499b84ce) (w 0x15b24cec5f10bea 0x267e3068611041a 0x199a432c8650b01 0x1cf430246678e42)) (q (w 0x24bc34a46338c66 0x24c2390c2ff0002 0x1782497c237047a 0x132c2d649a184ea) (w 0x22b6456818c9347 0x129a46fc8df0989 0xf12252c4a5060a 0x1b9c38f44a7809e))) (q (q (w 0x26961fe843c8e3f 0x11d44d3c4250b55 0x8c00449a987ee 0x26b61b983bc9357) (w 0x17d228fc51f0be1 0x6320e8c5f103a2 0x37400446238c46 0xe5423a49af81aa)) (q (w 0x2b40b049b188f2 0x9442d849b38976 0x26de3a08642936b 0x212e30b884b0bd5) (w 0x213426249b98b6a 0x26ee4788748909b 0x12044dec61708c6 0xd6c39049bf8956))))))) (q (q (q (q (q (q (w 0xd0c27b435386a6 0x13c1bf49c18692 0x5924e1c47508e2 0x6524e2c27f1192) (w 0xb4c17a49c7841a 0x272e1d0856e9393 0x18ce23186330d9d 0x1b3e27d85b30bcd)) (q (w 0x16424e6c5490a5d 0x234c26449cf8a1e 0x26dc36848d3886a 0xf9c1ef87208da3) (w 0x88c27d859087bf 0x119a4dbc2f90bda 0x272a4e8c3590202 0x272e2c8858b0416))) (q (q (w 0x274e36a86e710d1 0x110a4eac0ff02c1 0x11c1e049d7864e 0x73c01849d9809e) (w 0x189c34286aa839f 0x14f2355c00106c6 0x1c7c37249db8abe 0x1c7e116857c8dcb)) (q (w 0x15ea128c2510b59 0x1c7a27fc4ff07a2 0x232413f471f8a0e 0x1b1c41e84c493bb) (w 0x20f61e6857a8d8f 0x277e0d5851309e5 0x13124f0c3cb0991 0x1d3c36449e388b2)))) (q (q (q (w 0x1d2430b474f8c2e 0x279e10281f093cb 0x21324f4c48f1099 0x1d043a449eb8902) (w 0x17fc39fc6170e7e 0x1a7634e82fe8e83 0xf123a4c8990c09 0x16142f849ed80da)) (q (w 0x15c410285448b0b 0x1d1442484c293df 0x1b2637386c88e8b 0x212612b800703e1) (w 0xacc4f8c6310ea1 0xddc00449f38c2e 0x19e6349867893eb 0x1a4e30b827f0ea2))) (q (q (w 0x27de21d80290879 0xef24fcc1851099 0xf124fdc3c1004a 0x27f64c983290042) (w 0xf3441186ad0af5 0x27dc198843a8d5b 0xef44fd833293ff 0x280e1e685809403)) (q (w 0x185a502c0bb02c1 0x1ce434a485d90ba 0x65234ac2ff0dd6 0x13f42714a078526) (w 0x1b8c46284329413 0x13cc0e285f68dc7 0xa142d64a0b8a2e 0x145c0d584f2941b))))) (q (q (q (q (w 0x173412585ac941f 0x1a6634c82fe9423 0xcba509c2970329 0x285627884f30056) (w 0x17c250bc32b09f1 0x8c1e14a198a1e 0x28762e4860c9437 0x10fa50fc10d0565)) (q (w 0x71c290443f8612 0x288e01d83649443 0x16aa34dc69b05fd 0x9ac2f04a258996) (w 0x15522f0c5ab0b62 0x1ccc2f34a2783fa 0x170e39585c29453 0x138c27481bd0a19))) (q (q (w 0x14363a28616837b 0xbfa3a2c51b0329 0x1b9c36a497b92f6 0x28ae09684788dab) (w 0x138a4f8c9f10c2d 0x2ec13f4a2d89f6 0x28c6249860c945f 0x14fc29e805106f9)) (q (w 0x27c64f882ae9467 0x26ee30b89bb08c9 0x2251ac30f1045 0xc9c21d4a378122) (w 0x28de51b843c9473 0x240a51dc50f0b15 0x12dc4174903818e 0x21d62588874905f)))) (q (q (q (w 0x27aa469c4ad11a5 0x189400049eb8956 0x189e31380008c4b 0x230ec61d0001) (w 0x1884000461f8c3e 0x1886326818c8003 0x632326c64f0319 0x194c0c6464f8ca2)) (q (w 0x63632a818c8ca3 0x185a17fc69705fd 0x1d3430b46538ea2 0x18ee373863a8c2f) (w 0x1baa31fc6e70c7d 0x1ce434f46558e72 0x18de39c86368d2f 0x187232dc7390cb5))) (q (q (w 0x1cec326461d8e76 0xbfe39d82fe8c9b 0x193a30fc72f0c3d 0x1cbc34c464f8e5e) (w 0x1a7e38a86b88d33 0x1942000c7150001 0x1b7435446518e2a 0x1ae636e86c08d53)) (q (w 0x1a6a312c6dd0c49 0x1a14336469b8dba 0x189e34286268cdb 0x28122c4c39d0b11) (w 0x13448646858976 0x113c223869a8d83 0x10dc0ae83b6888f 0x23c446286af08d2)))))) (q (q (q (q (q (w 0x113e4f2874b0c2e 0x15bc105818f1235 0x2212373c5230dbb 0xb1417a4287850e) (w 0x1c561d0858e8dd7 0x1cbe28085031159 0x160239cc8450d0d 0x1894335473b90ba)) (q (w 0x1d461b38a008e9b 0x148a486c67904fd 0x107c4d3491b8aca 0x16b421085b0934f) (w 0x28f62b38194940b 0x28fe1db88f502c5 0xf0c1de804b0701 0x1644105856e9483))) (q (q (w 0x2cc313456f8b16 0x29160b28a438172 0x2862523c2d10c51 0xc2c3904a498b96) (w 0xf745124a4b8622 0x1d263a482f6944b 0x16c2526c099080d 0x189c3774a4f8996)) (q (w 0x294e39c82f894a3 0x295617c88370bd9 0x163c2c5822309f6 0x296631386c294af) (w 0x293a52dc3dd0b5d 0x268a527c23507ba 0x143c4e549a3846a 0x151c11187489397)))) (q (q (q (w 0x1d26287858b0b22 0x8ba39dc5490e75 0x163c3098513040e 0x110a52ec5650b16) (w 0x19240b04a5f865a 0xfac1a94a6190d2 0x299634882f494c7 0x18ce2a483590c65)) (q (w 0x163a39cc73905e9 0x299e11186050a8e 0x118c2cd85290bfd 0x1abc1db4a6991aa) (w 0xc19983c294d7 0x280650083810096 0x180a414c82905e9 0x10843084a6d8b2e))) (q (q (w 0x29c6102857094df 0x10ca4f7c9ef0a79 0x1a6c37f4a73815e 0x29d62ac8a328dff) (w 0x154c388c69b0e21 0x142253cc1ff14ef 0x133a37ec64d0dfa 0x27ec0044a7b94a2)) (q (w 0x1ce253ec46f13b2 0x153c4564a7f858a 0x21742bd4a818aa2 0x2a0e2a4857a90bb) (w 0xc5a542c26d0329 0x267a543c6270d46 0x3f423b4a898baa 0x2a362ea860c9517))))) (q (q (q (q (w 0x1a124f7c37313dd 0x143c50a4a8f81fa 0x2a4e1ee843c9523 0x28213ac2750c25) (w 0x22e0a9814f0116 0x155a050c3950a79 0xfb20a9c52f03f2 0xd6423141f992f6)) (q (w 0x2a5e1ac89bc952b 0x10f2286c3cd0a19 0x127c1834a998196 0x18a43894a9b893a) (w 0x2a7e0c282f4953b 0x10ea550c3c70a45 0x118c1848aa387ba 0x24c2054aa59046))) (q (q (w 0x154a553c4410876 0x144427845538e1e 0x13c2554c3210e1f 0x13545544aab8642) (w 0xd141a1858a955b 0x163c1a4858c955f 0x2ace06584409563 0xeda55ac4d50bc1)) (q (w 0xc461888435001e 0x16aa55bc4d50a79 0x16b255cc5cf07e6 0xe1c1d84abb8ba2) (w 0x3c3134abd8716 0x2afe1da83b10076 0x10c421a808307dd 0xfbc55f86c29583)))) (q (q (q (w 0x1b0e21884350106 0x124255fc0930011 0x14f234cc6990db2 0xec236cc55b06da) (w 0x297a511c3b51446 0x2aa41834a5f81ba 0x160c1c88a269587 0x10ea562c4fd0af6)) (q (w 0x22342624ac78642 0x224c2624ac98c06 0xa3427b4acb85ea 0x2b361908511087a) (w 0x1862567c9a70bc1 0x48c4c54ad18066 0x2b561bc847695a7 0x2b5e27c834509e5))) (q (q (w 0x28ca371c6e30989 0x2b6626a8ab7072a 0x10ea56dc32d0881 0x225c0b04add955e) (w 0x2b8611a827e95bf 0x183a56ec55915b9 0x31c0044ae38b46 0x2b8c5194ae5819e)) (q (w 0x11dc04b840895c7 0x2ba6116887c95cf 0x10c2575c2c71055 0xf742184aed861e) (w 0xc0c1a18aa695df 0x2bce0528a9295e3 0x11da57ac35108ed 0x1024003809706fe)))))))) (q (q (q (q (q (q (q (w 0xb740ca4af79386 0x212c38d82f495f3 0x2bee16c8af88e37 0xc1a57ec021157d) (w 0x29c257fc499092a 0x29c629e85450742 0xf1c2638a650dd1 0x36456d47498e92)) (q (w 0x288c35288d894cb 0x2c0619184409447 0xf34317c62f10d1 0x142e37f850a9607) (w 0xb2c263888d0c09 0xac0d846ff891e 0xf741a88998911b 0x13c24ccc47508ee))) (q (q (w 0x1102446c4f3111a 0xa244464b058642 0xa262798a0b0bee 0x10da583c36d060d) (w 0x14f2584c3e90166 0x158c4ab4b0b8ab6 0x13c22b1c53d0a8a 0x145455549578a2a)) (q (w 0x2c3606e8ada9557 0x2c3e24384450985 0x143c50c8425132d 0xc0c28c89969623) (w 0x2b9e57384709627 0x2c562b0890f0c25 0x11d258bc2c705e9 0xb1c17b4b19823e)))) (q (q (q (w 0x2c7628782889637 0x18424edc36d13b5 0x265a58fc5d705b2 0x1812590c3030692) (w 0xa842cd45778aee 0xb8c3094b238e96 0x17da593c561164b 0x156428d858d0392)) (q (w 0x2cae2eb81949653 0x150a596c201045d 0xf8c531454386a2 0x298e1e3859087c7) (w 0x1d3c576c3e515d9 0x2cbe0e881948e9f 0x1d22598c8cf1439 0x8343084b33858e))) (q (q (w 0x23b44518aa4966b 0xa1415c8256954b 0x11c259bc267012a 0xc1a59cc3a1072e) (w 0xf345414b3b8736 0x173412685ae9507 0x15ae2b58194967b 0x287430782df0945)) (q (w 0x159c3074b3f8b92 0xc1c2b28a1c9683 0x16ac52685ac9687 0x2d1626a8aaa949b) (w 0x225a3c4d50511 0xd9c5734b498132 0x2d361b483069697 0x215e19488570881))))) (q (q (q (q (w 0x2d3e18185d51339 0xc1a5a8c421060d 0x10844294b538baa 0x11345394b55884a) (w 0x2a26544830694e7 0xc1a5a5c3051695 0xf0a546c8cf151a 0x2bfc23b485990b2)) (q (w 0x16ec11c859c96af 0x10c400b831696b3 0xc6c5534b5b8866 0x1241e04b5d8606) (w 0x2d861bb854516bf 0x29f2585c3691615 0xdcc4298477012e 0x2d8e2da860294fb))) (q (q (w 0x128a399c7330989 0x8b43144b658606 0x6742724b678456 0x2ec0b24b698a06) (w 0x2db6096800896d7 0xc242714b6f8256 0x170e34d85c296e3 0x170a5b9ca9308c9)) (q (w 0xf022e1c2650832 0x35421e4b7586ee 0x172c2d54b778802 0x17fa5bdc3f316f3) (w 0x11e22e1c6050b86 0x162a095c4030256 0xf544a14b7d872e 0xf5c28c856e9287)))) (q (q (q (w 0xf5c4c84b7f860e 0x2e06200843c9323 0x16425a3c50f168d 0x2ec4174b838392) (w 0x2e1e18d8a40970b 0xe5c36e4b898602 0x2df65be856e8dbb 0x265236ec6dd0a45)) (q (w 0x2d4c2fa4995872a 0x2e3637284c89717 0x285a5c7c1e50a69 0x100c58c4a17835e) (w 0x6bc19584f69633 0x11040498a389723 0x28a42644b93864e 0x2e5613881949453))) (q (q (w 0x2e5e182856512c1 0x2e6628b82990bed 0x6c24abc31d12ad 0xe741834b9b8386) (w 0x17b42bc82f8973b 0x224441a86870992 0x15e6434874b108a 0x10ca372c6e50b05)) (q (w 0xf942184b9f87ca 0xc6c42b86729743 0x229e45382b09747 0xff45d2c31b0875) (w 0x914336869c974f 0x175c2fa4ba984c2 0x2eb631882b09757 0x2a062df85bd1501)))))) (q (q (q (q (q (w 0x119202cc39900b1 0x9c55f4baf8206 0x2ece19484409763 0x237e169848f11bd) (w 0xffc22183bb08f1 0x116406587728777 0x15125dac7c511a2 0x11bc1e24bb789aa)) (q (w 0x1f12237c9930652 0x11645654bb988b2 0x2eee22888ac9597 0x2ef608281090c4d) (w 0x18825dfc2cf05e9 0x11025e0c225044e 0x42c312498f931e 0xe342ab4bc3820e))) (q (q (w 0x2f1e16082f4978b 0x2f2611282270319 0x13c25cdc0231735 0x9a43084bcb8996) (w 0x2f3e01d86aa979b 0x2f4623b809708e1 0x295611484fd14a9 0x2f4e12685cd0b59)) (q (w 0x27325eac5e50bfd 0x81c2c74a25944a 0x40425b816297af 0x2f6e18e830697b3) (w 0x1c41e04bdd9166 0x2f7e467847480e3 0x1a9a5f0c3d70779 0x24941404be38c9e)))) (q (q (q (w 0x24962f885b30b36 0x11025f2c9450879 0x211a5f3c43b1762 0x13c427c84fb032e) (w 0x1bd637a84e8908f 0xf62333c667043d 0x24e417b4be98726 0x2fae162895e9273)) (q (w 0x11e423b841f1675 0x2fb613582569677 0xf0a5f7c5b10b56 0x8140ca47258e4a) (w 0xb1446082f4840b 0x2fc61fe85b09183 0xff42d5826b0b61 0x2fcc12b85b097e7))) (q (q (w 0x71c0d84bf387fa 0x134a5fac4f109f2 0x6143bd4a5194a2 0x2fe6265853497ef) (w 0x2fd25fdc23f12bd 0x77c3124bfd8642 0xbcc1588bff9792 0x8f411b86910c62)) (q (w 0x68427489490df2 0x15144f3853c8df3 0x248445d89469293 0x22ec069875e9177) (w 0x13e24f3c921095a 0x2cec1de4c01864e 0x1d7a601c30106ce 0x247c45d81270776))))) (q (q (q (q (w 0x279c4908947095a 0xcb437c89788777 0x2fcc22184cb0612 0x2c4aa893f07fa) (w 0x1e3c0c182c51282 0x12bc004846f0f92 0x46c07e82eb05da 0xeec48f81730252)) (q (w 0xc2427444439242 0xf1426587ed0332 0xdcc2a284d5031a 0x7640ef87ef0c4a) (w 0x1bc415881d703c2 0x8dc11e86870cf6 0x255442d82f50fe6 0x1e440058183058a))) (q (q (w 0x1f6c00487bb11c2 0x3f408d81290886 0x24840b982ed05d6 0x110e1dd84ad123e) (w 0x1a1c27c870317f1 0xb140d082f50fda 0xbac47081e11182 0x1fbc1a881811242)) (q (w 0x1f6c48f83c506e6 0x1982378c3bb095a 0xf5c3f689830342 0xafc5fd46619382) (w 0x108c1fb814d0fe6 0x198457f830708ea 0xdcc0c287ef03c2 0xf0c1e28c0311c2)))) (q (q (q (w 0x1bc43c8811b05d6 0x32401380290ef2 0x2941dd891f1242 0x2cea0a6c4ad0fb6) (w 0x19861e283c10686 0x1eea378c3750252 0x1bc400480d7029a 0x12b448f89210fb6)) (q (w 0x2206bc4430776 0xeec4a380d90de2 0x110c49080d7123e 0x536190830681af) (w 0xf0c14081971381 0xc1c385831d0cf2 0x132c26b84250a6a 0x1fda221c5b10b5e))) (q (q (w 0x257c3c882c70936 0x110c3f9823f17d6 0xd441b987ef03c2 0x11e423a89b1030a) (w 0x23843ed87bb0ef2 0x34c06180910126 0xbb40b982eb014a 0x24841dd80d7024e)) (q (w 0x2fd206bc4ad123e 0x22f448f4127864e 0x66c49843bb9242 0xe84251419b8346) (w 0x166a221c6110c1e 0x11bc48f46f1899a 0x35c49081690776 0xf0411983c482d3))))))) (q (q (q (q (q (q (w 0xffc5d9800906ea 0x1c8c2cf4233887a 0x11e421c83c48777 0x86a237c16906ea) (w 0x11bc48f46f9919a 0x248406980d90012 0x1c2e11f827c88df 0x1ae30e863500d5)) (q (w 0x5a42378233123d 0x8ce193844082d3 0x251a237c3450881 0x9427c416982d2) (w 0x11bc18346358046 0x1f6e45983068f23 0x1fbe180887f170d 0x5a23f9c8fb0eb5))) (q (q (w 0x35e06b892102da 0x5a608d849b08ed 0x35e25680d70ebd 0x28ac204841f08ed) (w 0x216e20f840882db 0x2f7a459c31f12d5 0x2f7a45dc30707ee 0x124e181849314de)) (q (w 0xab2460c50f09e5 0xf02164c2370592 0x1bc3a348e1872a 0x247e1a283328e8f) (w 0x69e30e8659034d 0x94232cc4cd0b39 0x14642c542518b92 0x158416e860e9243)))) (q (q (q (w 0x7444428267032a 0x16b42d580990bea 0xe5c2a2493f8b92 0x1a43ab49418a7e) (w 0x1a432549478eba 0x1e9407f878e92ab 0x3fc3cc495f8f92 0x14fa4b5c7d30f5e)) (q (w 0x1a143d749798aba 0x9f247bc7c311ee 0x23263e188f71192 0x9f433a890b0af5) (w 0x1e2c24289bc8af7 0x12162bd87bd0f8e 0xf1c0cb88c91136 0x18d419583c309f2))) (q (q (w 0x13ec11a83770012 0x2fd22bdc4dd06a2 0x23261be8003065e 0x1e622bfc2290afd) (w 0x12143fe87af0202 0xd4427d82350af6 0x18d41e183c71136 0x2419584f9032e)) (q (w 0x74079817506ee 0x2419584f91762 0xa6c0a888c906ee 0xfdc21182eb0572) (w 0x26741838b7b134e 0x25044bc83dd127e 0x83c10685470a8a 0x65444281eb0a7e))))) (q (q (q (q (w 0x17c40e885f504ce 0x12162d685ab0132 0x1eac3d2830f0d59 0x20ca2bdc7a70f5e) (w 0x1d44c1802d014a 0x2712016c135128e 0x6cc01641358176 0xbac004857b02fa)) (q (w 0x221452689ef06f2 0xd442d685ab0132 0x260c419402d8a8e 0x1ea20d9c0d702fa) (w 0x251c0d987b5137e 0xbac23780a51746 0xd3401683fd0692 0x12141818515068a))) (q (q (w 0x25042a2853f06a2 0x25e427d83dd127e 0x99c0ca888503d6 0x2642f881d10bea) (w 0xeca016c5ad0b56 0xc3c1db41b3879a 0x15f2242c7e3100e 0x25cc329457b8452)) (q (w 0x1972356c2c70c6b 0x107c205489b8c4a 0x1ccc2f548c988da 0x23de26a84f88e67) (w 0x101a4b9c4d509e5 0x25dc2ee49bd883e 0x279e59a860c92ef 0x176a526c5610a7d)))) (q (q (q (w 0x120c3cf45db92ee 0x11643b749778902 0x11643bd476f8f3a 0x15642c64a6f9002) (w 0x18a437784d0966b 0xec61ac83b0970f 0x118c1848a6b0da5 0x1e4c247880294d7)) (q (w 0x25f43f2497792ee 0x16e4397880c92fb 0x17243074ba38b6a 0x1b1e3638b9e97d7) (w 0x15b25fcc4cd0f7d 0x16cc52d456d8742 0x183c2b6861094b7 0x10f44fb80de8adb))) (q (q (w 0xe6c46784a297f7 0x183a601c4251536 0xc141ec4c0585c6 0x30260e4858c980f) (w 0x15f2605c3cd098d 0x3036114857d89fa 0x13cc27883431209 0x1a5c310451d8a3a)) (q (w 0x156413a892c981f 0x183c601861284eb 0x3046287858c9807 0x183a609c04f025d) (w 0x164a60ac5d705b2 0x15643074c178392 0x306e2eb860c9833 0xcc260ec35908cd)))))) (q (q (q (q (q (w 0x307e2058aa7000a 0xb242ec54910b9 0x14c2506c4d5141a 0x12043d44c2183c2) (w 0x63c292888c9847 0x309e1bc8008984b 0x1712332c665043d 0x14541834c298e5a)) (q (w 0xa3614684409857 0x294a616c3730781 0x214430b4c2f830a 0x11343c24851899a) (w 0x11643bc4c318896 0x169c04c825a9867 0x30cc3fa45a784d6 0xd6440947f59862))) (q (q (w 0x10ec1a289fe9867 0xd8e5f18362986b 0x2fb261bc0d10f4d 0x10f42d580910516) (w 0x245a5f6ca0507e6 0xc2c28549178a36 0xba417687a28a17 0x30ee0be87569873)) (q (w 0x1ee261ec55f0c25 0x3e261fc7c3079a 0x1a43dc4c41814a 0x1a7402e86269887) (w 0x17662ec8306988b 0x311e16281831129 0x23222c4c20b0b11 0x11402c48c9812e)))) (q (q (q (w 0x28c62e78a3080b3 0x2e7a624c3d71241 0x12d44e84b9f8966 0x2c3e2568b0e93a3) (w 0x2bb2439c4b710e5 0x12ec5844aed896a 0x2dae25d8b6a9613 0x1d3a625c4b110d1)) (q (w 0x60c46f474f896a 0x245e0c7891691bf 0xc42285c30f0a15 0xc043a843118972) (w 0x2e8e2db8ba28ea3 0x113a522c4bb1489 0xc03b444f897a 0x12b4539407580ea))) (q (q (w 0x12b62598ba080ef 0x302a0d9c4af0365 0x12bc28644b3895e 0x29ce25a8a968a1b) (w 0x20aa54bc1851595 0x28144c34acb858a 0xc002812e930f 0x2e8623d8474825f)) (q (w 0x1982605c4cd09c9 0xc3c2734c4d86e6 0x1fa4187880c89cf 0x31461988440989f) (w 0x1492503c291140d 0x207a629c4f315ae 0x189262ac80d09fa 0xf1c53e4c578076))))) (q (q (q (q (w 0x14f402881f098b3 0xc341ef4c5b8a7e 0x202427e881a98bb 0x201427e88109037) (w 0x3186172861098bf 0x318e00183770c35 0x319626d85a908f1 0x10f2633c3590a69)) (q (w 0x23c0984c698842 0x30de61b87708263 0x176e2b385db1681 0x1a0a2efc4210bbd) (w 0x13f42f446838ca2 0x31b61fe85aa98d7 0x28aa637c3fd13ed 0x1c644c64c7186f2))) (q (q (w 0x2d9c34e4719930a 0x31ce19684f696cf 0x2e8263ac3490bed 0x1cfc5b14ba187ba) (w 0x119452d860296c7 0x211436a873d14b7 0xc3c3d24c7790d2 0x1b0e18786c298f3)) (q (w 0x2263dc23f04fd 0xa6c2fa4b939726 0x1f7c0d087b898fb 0x320628d85f698ff) (w 0x320e2b28c030b1d 0x32163ac81a10ec5 0x21cc643c0ff0f25 0x143c4464c8982c6)))) (q (q (q (w 0x78407f87969917 0x190c33e82ad055e 0x17242f94c8d9912 0x32460f08764991f) (w 0x2d02643c10d190d 0x2ac3bc45ef8bde 0x6043a947798176 0x40c08687888303)) (q (w 0x324e080878c9683 0x1dd43d180ad0f95 0x1dcc05687ba992b 0x2ac3be40ad8ef2) (w 0x1be432947798342 0x1f140d0880a8df3 0x104c1c587208f77 0x22d264bc337010e))) (q (q (w 0xd0c45a4c99868a 0x241ba8c349937 0x22d42d784eb0122 0xc1c21289a718de) (w 0x26c44d2898b1932 0x28fa64ec3fd08ea 0x2ec1404a3f897a 0x13942d989a2993f)) (q (w 0x18ac37985e904fa 0x93455d49a3906a 0x29360f58a4c9943 0xa0a651c22905ed) (w 0xa4406f423d847a 0x32960038003052e 0x21dc3e081a11009 0xc3c1da4ca7843e))))))))) (q (q (q (q (q (q (q (q (w 0x229e45384669953 0x291a655c4870d35 0x15dc3174a47859e 0x122c243869c8aef) (w 0x278622a89e0995b 0x2e1a655c48b1955 0x130a5c3c5b50b7e 0x21c0fc4bd597aa)) (q (w 0xe461c88554995f 0xc622aac7070a61 0x27ea18cc6270d46 0x7f453b4cb186e6) (w 0x32ce20883ec94ef 0x154a65ac1090c31 0x194a2a9c48b0c9e 0x1d445bf464f975a))) (q (q (w 0x12c40be8738975b 0x156c1b48540996f 0x156c1b685409973 0x16c450284069977) (w 0x23544788a5a997b 0x32fe05b861894b7 0x1c82660c34d0061 0x107403d800f067a)) (q (w 0x131c301838f006a 0x4ec0b18161098a 0x1924448873d027a 0xabc33f867b0c7e) (w 0x12c416580ff091e 0x1ee0fc8464806b 0x4ee1a6834b0b21 0x233a09ec3cf16cd)))) (q (q (q (w 0x120c5d742cb9562 0xf3e20a85c6871f 0x258a20ec5c90c21 0x17c22e3c6870cf6) (w 0x132c610463f8c0e 0x330e0cc827c96cf 0x3316110815d0505 0x24c2663c1991261)) (q (w 0x32d2664c0b1016e 0x332e3108cb5820a 0x130a65fc0b1197d 0x9843014ccd88aa) (w 0x18d60f08634999f 0x1682668c5d51285 0x133c1e7c59d079e 0x188431486550e5a))) (q (q (w 0x334e26a893e8cab 0x167266ac9c112e9 0x1bb40c684cf0b72 0x18c02e862499af) (w 0x336e04c825699b3 0x163a66ec5cf0c21 0x2b43d34cdf8ab2 0x338666c818c8f4f)) (q (w 0x338e240810d14b5 0x1982672c0651779 0x339e2a28951009a 0x338a674ccab1791) (w 0x116a671c10d1186 0x150222dc2ff0d9a 0xab2366c2010416 0x2ac46014ceb83c2))))) (q (q (q (q (w 0x11545624ced8b1e 0x316062800899df 0x1354678c24b1575 0x17b420c85c499e7) (w 0x2a742ab44198bd2 0x33d61c48556953b 0x33de1c487130aad 0x13344f287050a69)) (q (w 0x33ee1148aea99f3 0x2f2267ec06910e5 0xd644b24cff99b2 0x9263a6824892cb) (w 0x1d3640f84811001 0x45630f863d0229 0x1d62124c0850491 0x12043b04d018176))) (q (q (w 0x2ec4ee86849a07 0xb5634182d493bb 0x10c0a8468384be 0x341e24086029a0b) (w 0x3042340c30f0d01 0x234a684c20d040e 0x342e18584490796 0x1daa686c6850eb1)) (q (w 0x123c3b64d0f8896 0xf343b34d118eaa 0x1da268ac75d1a27 0x88c4154d17849a) (w 0x310e62187a09a33 0x10a405680af0ee1 0x347622687529a37 0x20aa68fc06902c9)))) (q (q (q (w 0xa5c2fa4d218452 0x10b42324d238bae 0x17245974d258daa 0x349e05d87c2965f) (w 0x1aaa5a6cb4d0a79 0x6844654d29870e 0xe140318c449197 0x119c5ec83eb0822)) (q (w 0x23c419e886108ca 0x27943178653109a 0x18e21f5c1010906 0x2f22060c0c10c3a) (w 0x3494530461d9786 0x298a31cc84d10d2 0x8a45014a6389f6 0xf3437284b29407))) (q (q (w 0x3116681876c8dcb 0x1ed2681c1630ead 0xb4c40c4c239846 0x224c43342d38f32) (w 0x18643864d258966 0x1234244869c9a57 0x123622888d88913 0x298231cc10d0c71)) (q (w 0x19946544d2d821a 0x8d44f846658342 0x34be16287549953 0x34c63ee81030f1d) (w 0x2b02699c1cd045d 0x8544394d35866e 0x21a4575864f0c92 0x2f0269bc10d058e)))))) (q (q (q (q (q (w 0x8541584d39996a 0x34ee347867f05ee 0x1ef269ec50f0bed 0x29e23f5c7eb0176) (w 0x29e62ff8603071a 0x5f417c88bf193d 0x35061c284669a7f 0x11fc4f2862f11e2)) (q (w 0x346615f8d189a87 0x4da6a2ca471959 0x84209bc003000a 0x4343ad4211857e) (w 0x352608687b69a8f 0x352e18385190bed 0x204204ec09d01e1 0x144c2c840f1927a))) (q (q (w 0xb5412f827c927b 0x353e67e875a9a9b 0x2faa6a8ccbf1781 0x6546a9c56105c6) (w 0x355e1148a529aab 0x44a6acc23f13e1 0x1d52089c61f0c7a 0x334062463d8306)) (q (w 0x33361e58ccc818b 0xf8e23383e308c9 0x356e14b85cd0be9 0x14ca273c1a109cd) (w 0x112c2f6497192e2 0x357e02d82209abb 0x35863f085490fc5 0x17ce14c85170be5)))) (q (q (q (w 0x358e22483cb109d 0x359611f83e50b41 0x1fea565c1831595 0x22126b3c8130902) (w 0x2662d585ad0132 0x43e08781110c49 0x6526b4c25d0329 0x157c5a64d6b835a)) (q (w 0xf843904b4d860e 0x189c6a1869c9adb 0x174031815b02ba 0x10cc62e84349adf) (w 0x35c628085ec98bb 0x2134313847d0d3a 0x17462e815b0166 0x2114398844b00c6))) (q (q (w 0x35020adc74b118a 0x11fc42684c302b2 0x279436f88f102b6 0x287a0adc44b108a) (w 0x159451d4a1f83c2 0x350624189d098bb 0x35ce085835f08d1 0x1e326bac1cd1255)) (q (w 0x302a6a0c7d11a82 0x2bb44024d778342 0x2f43124d798fc2 0x1f4c63587d69af7) (w 0x225c5ec4c6b8f9e 0x32443ad48978906 0x35f60bc875497b3 0x340a6bfc1b118a5))))) (q (q (q (q (w 0x3fc48a4d0390c2 0x1f5c40f879d0f66 0x1f2443b87e0922b 0x360e6be87569b03) (w 0x36163ec88730f69 0x361e3e480690f45 0xfb26c4c17913a9 0x151c43243ed8d7a)) (q (w 0x6143c046bd83ae 0x5f40c2877090cb 0x1dd467e87709b17 0x1f9a6c6c7770ef6) (w 0x1f5a6c7c77708b2 0xa445d54d9188b2 0x6060c087549757 0x364e3c38459103d))) (q (q (w 0x1e726c8cd910ee9 0x123c3f44d95891e 0x365440f4d978f1e 0x363c1e6882c9b2b) (w 0x1812416c4c5098e 0x29826ccc7e91ac2 0x316a6cdc95512be 0xf344274d9d8ab2)) (q (w 0x36166c288029b3f 0x36863ec810d1005 0x368e6c88d890edd 0x1d826d2c39b0941) (w 0x369e0b08d479a8e 0x11ca48ac9151021 0xd43ce44738246 0x205201ac7d7103e)))) (q (q (q (w 0x204a40ac8191372 0x58a6d4c7d903c2 0x19244668221007a 0x36ae02e88690ca6) (w 0x25f64aa897d1095 0x151240ac815102d 0x21144934dad83de 0x148c1818960924f)) (q (w 0x361c08687dc92c3 0x36be0b2816100d2 0x17726d8c4fd124d 0x4043e645dd98d2) (w 0x21326d9c78d18d3 0xac0da4d119a22 0x275441787929b6b 0x2666266899893ab))) (q (q (w 0x8726dbc5490e81 0x250c1e048839106 0x36ee4c287fc9b73 0x11363ba844d0f95) (w 0x1e4c3cb89650f1d 0x346e13c8d1a9b7b 0xe3a1d8c4b50761 0x12c46c4438f8956)) (q (w 0x12de25b8d729b13 0x176a4f0c4af13c1 0x12ec09a45db8326 0x12c62588ade826b) (w 0x1b1a25dc4bd12a9 0x12ac44b44bd8956 0x225e2558ce28d8f 0x16aa1f5c4ab07d5))))))) (q (q (q (q (q (q (w 0x12bc66644ab89aa 0x255625a8c1c895f 0xf8a363c1790d8d 0x12e436143e3896a) (w 0x5e60bc83ea896b 0x1ff21f5c303180d 0x12e63b587f90afa 0x18d44f881030f2d)) (q (w 0x23c43918a688afb 0x29a663c87aa8d87 0x11d423882531825 0x26e462a4adf8b62) (w 0x15f43fd4c07924e 0x112c3e5457d8c6a 0x249c603881a8f97 0xc609d80309037))) (q (q (w 0x1e3209dc81b1029 0x1fda40ac7d913d2 0xff423847f78896 0x301e07f82ae9037) (w 0xc1a582cb05060d 0x2b3c56f4ac7958e 0x7844f94adf87fa 0x15e02b83a6983b)) (q (w 0x1fc640b844b0fe1 0x255262ac7cb0fad 0x40c24184b3114a 0x333606a88e298f3) (w 0x1f4c3c082c7153d 0x10942d74ce39032 0x35ce21e84a90516 0x32ac5238bc91055)))) (q (q (q (w 0x2f426dfc84d195a 0x29c45e84dc186e6 0xb1c3ea4bd186e6 0x2d5a6e1c5b505ea) (w 0x5e44044dc58246 0x5e63d587950ff2 0x1b8a3edc31b0fb5 0x11e423b83dd08f6)) (q (w 0x2e365c685828dc7 0x355c6e3c2ed1875 0x1d7c5bb80089b93 0xdcc4a44dcb8896) (w 0x373e66680089b9b 0x3746225843d0ebd 0x1d9a4a2c9451312 0x368c3b849899b92))) (q (q (w 0x29ba6d1c0a501a2 0x3443b88d91105e 0x298461b4dc9814a 0xfcc2d74c37814a) (w 0x37560be87a49ba7 0x1eaa6ebc49b08e9 0xb1465b4dd982fa 0xb1c24085769bb7)) (q (w 0x15de422873d15d6 0x16c26eec49b0f39 0x2dca6efc2530806 0x2945b9c8690daa) (w 0xb041234de194c2 0x102c1818c50848f 0x2cc186872098a3 0x378e5cf84ad0172))))) (q (q (q (q (w 0xbd25afc05116bd 0x20745d182f903f6 0x249c425868708fe 0x2e8e422884d13d6) (w 0x313c1a889ed0f69 0x12b467c8de30612 0x36a440e8d67101a 0x11f443486c90066)) (q (w 0x56c43949ed88fe 0x1e926f2c7b11acf 0x1eaa6f1caed1bc6 0x1f3c6f3c7df19fa) (w 0x12b41848a411bc6 0x20246f287d49bd3 0x27b41768b971bd2 0x11ec23e847f078e))) (q (q (w 0x112c4f5884d109e 0x1b2432480330ebe 0x20264c482e910d2 0x1a1c3a58835136d) (w 0x26de42783c7108a 0x27b630882bf0e71 0x26226f2c40b0842 0x36c6e44de9936e)) (q (w 0xf1c622862e9bd7 0x27b4373c6e71bdb 0x108420f8303060a 0x11646f58dd10816) (w 0x21a432488091bd2 0x20261748989000e 0x1e6c4f6cb271b39 0x27b40bc479b903a)))) (q (q (q (w 0x1e6c2568de3189e 0x11fc1e382ed16c2 0x1b2423d847d0906 0x21a44f5884d109e) (w 0x1d7c22584d90066 0x1e6e628843c82f3 0x107c4968ded16c1 0x37443cd840b0842)) (q (w 0x19244db84591bd6 0x1364003898910d2 0x2624174880902f2 0x20264f5876c82f3) (w 0x1adc1ef831107a5 0x10cc19b845f05fe 0x361217fc75f086a 0xeda0adc7b502b6))) (q (q (w 0x1eb2188c3591b0e 0x35c446c46b79ace 0x30e405c80b30c32 0x204c50f87b493db) (w 0xafc23089709873 0x11ec0f0863513e6 0x19244f68c390d6e 0x1c14329863110d2)) (q (w 0x1d2c41a89eb13ca 0x112c426847f08fa 0x287c3d546b785da 0x8d435b87cf100a) (w 0x11fc17f82ed197a 0x18c4426884f08fa 0x194c22586b10d92 0x1c2b9875f10d2)))))) (q (q (q (q (q (w 0xbe24b8c4d70066 0xd5c4f6c69b1792 0x21143438bbf137e 0x246e48d830686af) (w 0x246c3f783110f91 0x1f4444083570fb2 0xc4618488690d62 0x361469680811add)) (q (w 0x21a43248c390f6a 0x1eb261cc6530c62 0x12041ab8b73021a 0x1e943f7891a98a3) (w 0x2dcc53983c7021a 0x1fbc3ae4d678c5e 0x12fc1d888811236 0xc2443486b11ace))) (q (q (w 0x30e43f7c7650882 0x11041ee831118a2 0x114422a8deb1ba2 0xbb45f68de908b2) (w 0x25c426b88690c92 0x25c64c482e902f2 0x2e264a18b891235 0x26fc317838513d9)) (q (w 0x21143438481177e 0xf744f6c45508a2 0x21a43248deb1ba2 0x27ac225875f08b2) (w 0xbb40ad4c5185d2 0x3146628876c82b7 0xf1c49686cf1115 0x2134427883508f6)))) (q (q (q (w 0x22045af46cf8e96 0x2abc19883770a82 0x37ac6e8844107e6 0x192422584590ebe) (w 0x31442ac88690d9e 0xba40bc89711312 0x2abc440891a82f3 0x2c8c19b8ba892e3)) (q (w 0x1b241f284ad0b42 0x2ea63a582a110d2 0x374422083dd0621 0x31546c88dc91206) (w 0x26dc22c845108aa 0x19244c4800905da 0x12dc3d249b790d2 0xf945768d791bc6))) (q (q (w 0x1ec467e87e495db 0x21cc3d84aed95da 0x186c184805b095a 0x240c48d4c519482) (w 0x2bb46f347718ee2 0x31463af8c5115db 0x16446b3c22305f1 0x24cc3614d6f88de)) (q (w 0x2dcc08687b10f5a 0x1b0e4f28c390902 0xf1c08687710011 0x223b8c62f16e6) (w 0x11ec5cb830707ea 0x247407b43f58ee2 0x36342b38591011a 0x2abc23783470816))))) (q (q (q (q (w 0x11041818af116ba 0xf7417686c307ea 0x11543af8deb1ba2 0x37a4225845908a2) (w 0x26244348649136e 0x2032046c2e902f2 0x16cc2f5415b82b6 0x135c00482530b5a)) (q (w 0x5e404688450e62 0xfd604681791b96 0x176a361c44b1745 0x1dc66ce89530406) (w 0x11a43ec810d0f69 0xbb44a48351137e 0x1b546f58dd107ba 0x1b0c3af88690c92))) (q (q (w 0x202422c84d90ee2 0xba40bc84d90ee2 0x56a3d8c98907ea 0x112c43489eb0c92) (w 0x26243af844b0d9e 0x245bb83f505d2 0x2ea20adc1790f62 0x1f543e88079099a)) (q (w 0x148a0bcc7cf0012 0x29041de8301072e 0xc141ea891a87eb 0xef418787dc8f63) (w 0x162c27d891f09c6 0x14c41a885470ff2 0xf1c0f084cd19f2 0x213c3fd86f30e0a)))) (q (q (q (w 0x200c367874b13ca 0x1ffc3e687f91372 0x56c3b046cf8896 0x2d8c22a8ce882b7) (w 0xb1c4dc8aeb177e 0x2582404c8450d0e 0x2134427847b078e 0x1c140f085310a8e)) (q (w 0x1dc43fd84cd13ca 0x13643e688091006 0x24ce3ff87f91312 0x1e6c35283a906c1) (w 0x114422a8deb11b2 0x24019893308b2 0x14c41c488690c92 0x13344f287050a6a))) (q (q (w 0x200c3b887fb03c2 0x13643fc87ff1012 0x1832352c7cd1312 0x213423d871d0bba) (w 0x240c4b8471d81aa 0x35438e8a6f0882 0x133429885470d4a 0x200c3b887fb03c2)) (q (w 0x26244f287051012 0x1ffc26c87cd0ff2 0x36fc35c8d348d4b 0x121c5df82271792) (w 0x112c427884d15d6 0x21a436488450d0e 0x2114343871a8e3b 0x21143438b168e37)))))))) (q (q (q (q (q (q (q (w 0x254c1018d9c9267 0x25c62da8ac892c3 0x1b72165c60b0595 0x213c1e384090606) (w 0x25f42fe87b48dbb 0x1a1c4268a9f1096 0x20243c1497d908a 0x3444be87750f0e)) (q (w 0x1e442b7497d814a 0x1b741f882ed12fa 0x56c003836f06ea 0xba442783c71312) (w 0x36a467c88128dbb 0x2efc67447919372 0x25f63e7880d1636 0x1e443ea871d1039))) (q (q (w 0x1d7c218833712fa 0x1b24343884f109a 0x1b74458884510d2 0x11d423b83dd06a2) (w 0xba422e884d08f6 0x26e43f246dd82b6 0x313c19b897d061e 0x11dc1ee83730862)) (q (w 0x1a1c364847b08ea 0x2114434884d109e 0xffc61347918ebe 0x21323f2c47508ee) (w 0x1b743c887e508f6 0x1f4236ec15b05d2 0xb1c3e787d50de2 0x2dc2378cdc30c06)))) (q (q (q (w 0x34459184410bca 0x20744098787099a 0xf7423d86f1101a 0x1cf4343847908ee) (w 0x1d2c15086f3108a 0x133440487d08f23 0x24cc3ea47e58b36 0x1f543f2897c8fab)) (q (w 0x1a1c22a8dc30de2 0x1d2c15088450e7a 0x36a44b788128de3 0x36423f2c80d103a) (w 0x11ec0688b63058e 0x1bc41ee84751ba2 0x1e441a887e50faa 0x1d7c22c89e50e0a))) (q (q (w 0x309c23c47918896 0x1f56225875f199a 0x1cf43438dc30bfd 0x11dc2a3847b0eda) (w 0x241bc88450a7a 0x112c3af8ccd0f22 0x56c17484d90dba 0x1e0c4cc877e8dbb)) (q (w 0x9ac5e6477d8efa 0x213423d871a8f07 0x368a3f2c6dd0f23 0x116423a8dd10936) (w 0x2402404c44b0ebe 0x34423784411ace 0x1df65cb877d060e 0x359c2c8846f119d))))) (q (q (q (q (w 0x126c3178da3078e 0x20241f8877d08f6 0x112c22c875f05da 0x192415087050fca) (w 0x21a43a589e50d0e 0x13644c48771108a 0x1b760ad86dd05d2 0x1df63af830f12f9)) (q (w 0x2394627871d0f91 0x1b2421883370efa 0x21a4426884f0d0e 0x1d7c225845d108a) (w 0xf7420183fd05d2 0x1b742ca847508ee 0x12542f0471d82b6 0x1f5406d8da309ae))) (q (q (w 0x19243af83fd087a 0x2134434844b08b2 0x11ec0ad86dd05d2 0x88c58d471d8e3a) (w 0x1d7c225871a8fab 0x1b7438e847507fa 0x36c40447e582b6 0x112c3af83fd087a)) (q (w 0x11ec434884d0c92 0x1b7438e82e90fca 0x250c1de46dd82b6 0x37446f5875e8e3b) (w 0x200a3f2c44b08b2 0x1ffe5d187ff1372 0x102c18183050dcd 0x19243ff87e5012e)))) (q (q (q (w 0x1b744c482e910d2 0x36a44f487968dcf 0x205447d864f03c2 0x202607e81230fff) (w 0x2024004811f0ffd 0x193a3ffcb6f01fa 0x1bc43ec8da911f6 0x3f461b8dd107ba)) (q (w 0x4a4091844b08b2 0x112c3af8ccd0012 0x1b743738b6f0ffe 0x13644a586dc8dcf) (w 0x1b0c36746f18dce 0x1b0e17489890ebe 0xba43618ba30d49 0x1b0e36e86f1128a))) (q (q (w 0x252c004811f1a21 0x373c3af46f189b2 0x1b0c4a586f10896 0x1b0e26c86dd0dce) (w 0x3792373c94b0011 0x3f461b8dd11192 0xbb422584590d86 0x5e2378c6dd1bd2)) (q (w 0x104c1c0869918a2 0xccc2188301066a 0x1b24324875f0612 0xe2c1e388690daa) (w 0x26dc23e8aec82f3 0x1b5436486490ebe 0x5e41fa838b10d2 0x1c0998139109a)))))) (q (q (q (q (q (w 0xf1c36182790bf6 0x23c04b8dd1109e 0xba417686dd0de2 0x1d7c4c486cf1312) (w 0x234352417985d2 0x13643b8817905d2 0x23617489890d86 0x186a0bcc7910d85)) (q (w 0xc1a199c04f008e 0xfc45cb88811ade 0x10f4220868708da 0x1d7c45e8c37108a) (w 0x3f40bc844b08b2 0x1b0c04689890dba 0x1f3c60e8804811b 0xcc11a82ff0d6e))) (q (q (w 0x135c2b98009197a 0x1abc46280fd1a86 0x213423e884f0c2e 0x1d7c225874b0ec2) (w 0x25404b85b082f3 0x262426b817905ff 0x5e6174808d0dba 0xc421facc390fb1)) (q (w 0x120417683f50fde 0xf741f98b730882 0x194c43087e51bd6 0x5e436e80fd1312) (w 0x1164174808d0ec2 0x5e66f4845508a2 0xc460bc8b6d0db9 0xfd622588090011)))) (q (q (q (w 0x1e42352c47b08e1 0xc443af83f50896 0x1dba188c6dd02f2 0x88c4268d911596) (w 0x326464d859301a2 0x11ec4678607087a 0x13c091847115be 0x31b445e89b50012)) (q (w 0xbfc4c4831107fa 0x1b7404684d702f2 0x358c3be8aee82f3 0x1a4423d8d9708e2) (w 0x1d2c329884d118a 0xc46631875f0896 0xc441fe8d7308e1 0x48c2a085590ab6))) (q (q (w 0x240278047009a 0x5e44c486dd05d2 0x212a0adc15b011a 0x25c2d78dd10b66) (w 0x1b740ad8095011e 0x6143a9408d811a 0x1eb44aa87a4812b 0x23204bc7a91846)) (q (w 0x11bc445408d9b8e 0x269c250415b9236 0xc46046876a82f3 0x225a1fac3e91ad9) (w 0x31822c9c67d058e 0xcac26c460793ce 0xc1b9894d1292 0x1b0e06e8bb28d6f))))) (q (q (q (q (w 0x163c2a086cd03e1 0xa2e145843c8d9f 0xf0a36ec5cf1ba5 0xfcc21e46f18096) (w 0x94c20085b08efb 0xbd4697875a84a7 0x1c096816c8f23 0xdbe1b7847082db)) (q (w 0x2b9a3f7c42301e5 0x87a3ffc305072e 0x1b45ba48098452 0xf0c0258b92902b) (w 0xdbe1b789c29163 0xc8447dc28d09ed 0x270c1bc84709267 0x252e1f98a38928b))) (q (q (w 0x11d24b7c1d70a81 0xdd40b6497d97ca 0x1e9e68d87a682db 0xd3c482801d0361) (w 0x29c21a7c51109ee 0x26664d385e1132a 0x9f24dac1a104f9 0xfdc4e149b78472)) (q (w 0x1b40b949e7860a 0x1f0c4da880693d3 0x2b260698b80953f 0x22d256ac12915a9) (w 0x266c2d64adf829a 0x245a4cdc5f503a2 0x322c28784f30386 0x2bb61c083c4922f)))) (q (q (q (w 0x2bbe4ff84d517dd 0x3cc07c826f0145 0x2d761ce853c95e3 0x204c3f489551005) (w 0xdee1ca837a96db 0x11025b7cdbb0ff5 0x1eb25b8c0250042 0x2dce3d487a514e6)) (q (w 0x2dd606b810d08c9 0xcc25c9c82f0da2 0x29cc3b24b7196e2 0x2ea61f58da49747) (w 0x1f0440280691195 0x1ea2402c0d70f5a 0x2d044534bcd82fa 0x1e72453c0d706b2))) (q (q (w 0x26125f2c0d7124e 0x1cf429989550552 0x21a442287070daa 0x307606b85490c2e) (w 0x2dba613c1850efd 0x35c4264b6f858e 0x35c6548c76986f 0x2cb628d8b2c9873)) (q (w 0x296a453c1e1114d 0xc0c2504a5b9186 0x293c2314c4f8602 0xd640f08ceb0a6a) (w 0x35c38188a30cf6 0x299c34382f2949f 0x2ea43b28a4f0e7a 0x1d843ae82c708f6))))))) (q (q (q (q (q (q (w 0x299e2e68a18949f 0x34ca628c3dd14e5 0x15042c7858b0402 0x107c4ca84a10742) (w 0x2b245774c61989e 0x12841cd8c6095df 0xa8c1768aef083e 0x27fa527ca4f189e)) (q (w 0x31863f48aef98a2 0x882527ca4f0ed9 0x198e06b81a10cc6 0x2b6426a83a102f1) (w 0x18c446185ae82f3 0x12843a1841f084a 0x11ec2a383a10c0a 0x1a2433d8a5a8e87))) (q (q (w 0x163c1118b1b0d0e 0x2ea43ab810d0e86 0x293c06b82c708f6 0x1d0e3b08a4f1876) (w 0x2b3a38ac39b0e29 0x29246d248c38996 0xe842914a4f9396 0x2b3e2508a5b8736)) (q (w 0x31de1ca86cd0e29 0x36623a1c7430ed9 0xd6460e4ca9858e 0x235465487670eca) (w 0x35c23d874313ca 0x18ce06b8632983b 0x11ec60e873f16dd 0x2dca39fc0d70e86)))) (q (q (q (w 0x2dc40b94b6f96ea 0x32c0c38b718882 0x32a615187af19c6 0x118c1b184af1501) (w 0x16fc08889ff07ba 0x2ba406b854f0aa2 0x180c07e810d1952 0x194c3488c390c0a)) (q (w 0x22444f288d511e2 0x44616380d710d2 0x1ecc3c280cb16e1 0x164c0ba818501fa) (w 0xb1c4f285771872 0x5e4088881701ae 0x1d0c23d84a5189e 0x20b2088c73f0a4e))) (q (q (w 0x35c3d2877702f6 0x446088876082f7 0x29c20c2c1791839 0x118c1a8899d0b46) (w 0x23c423d89ff07ba 0x6146278c1d13ca 0x44606b87430222 0x14a0c2c091050d)) (q (w 0x19f444b407580ea 0x16aa2a8c64306c7 0x10ec2bbc5f109d6 0x44608887608b27) (w 0x1db239fc0d71549 0x7c42a041118222 0x1e1654a87ac8e87 0x225e3ee83cd0ff9))))) (q (q (q (q (w 0x17824e6c3591399 0x2a0640984d718a2 0xb140bf81e11275 0x34c43c787770fc2) (w 0x29cc5d7879682ff 0x36c5f7493b81ae 0x24ea06dcac9087a 0x24ee06b89e511e2)) (q (w 0xc8427b828d069d 0x2e4c3d2428d8a22 0x29fc3c7434f8fba 0x2944ea4a9581ae) (w 0x25541ee87ad087a 0x27944788b411276 0x2a9606b88690c92 0xe3a574c32310e1))) (q (q (w 0xac41ee867f0daa 0x5fc16281e11532 0x1f74698878f0fc2 0x19fe06b884482ff) (w 0xbcc162876f17c9 0x24ec565879296e3 0x13ec5b88a9907ba 0xe8438a858b0446)) (q (w 0x11ec33f86870736 0xb143c54acb81ae 0x8d4052857d0d26 0x128c20f86dd087a) (w 0x5fc06b82ed1596 0x20444f1877e82ff 0x35c4348a731122 0x35c537884c8afb)))) (q (q (q (w 0x2acc04a857d0eff 0xf743ae8a9b0642 0x127424f847b158e 0x36022bec11102fe) (w 0xc8c480805b0446 0x32c559846f02e6 0x1dda0c3c2a3030e 0x61c191cd8f13f2)) (q (w 0x23c4466846501fa 0x1f7454d89e50ca6 0x61e06b849d08f6 0x24ba480c47b1745) (w 0x19c0308227044a 0x68433186f904fa 0x1fec3fc87bd03c2 0xbb432986791202))) (q (q (w 0x135c06d83dd030e 0xa8c088817f0afa 0x60c53f417f81ae 0x20b20c3c0d70f1e) (w 0x15f606b88691122 0x15f454c83dd1275 0x8a4623457d830e 0x15f43c987fd079a)) (q (w 0x1e622bec0d7030e 0x10ec08183091046 0x23c435883dd12aa 0xd644f288691276) (w 0x2a64613410381ae 0x40e49d810307ba 0x40c49dc1830f25 0x1e3a081c1870afa)))))) (q (q (q (q (q (w 0x40a0c3c7dd071e 0xc8a081c17f08f6 0x11ec54d83211566 0x2acc613432381ae) (w 0x203c54d84b30642 0x11ec4348a731122 0x127456383dd01ae 0x1dfa191c323093e)) (q (w 0x2a6c1908ab317ee 0x40c0bf847b0646 0x24043ae41038222 0x40c26b80db07ba) (w 0x378206dc7610546 0x35c5a087a51baa 0x40c6c18aa48207 0x40e06d876108f6))) (q (q (w 0x16c20bfc28d1535 0xc8e21e8bef0122 0xc8c05287e51061 0x135c5b783dd087a) (w 0x18bc42683c702fe 0x279443488f10c92 0x40c06d82a308f6 0xc8a0bfc0d70222)) (q (w 0x15f61ee843d01a2 0x1d8406d8c3b02fd 0x34426b832282ff 0x2dbc1ee843d158e) (w 0x21a44788891105a 0x1dfe06b82a313ca 0x1e1606b8b750f09 0x127424f847b0efd)))) (q (q (q (w 0x274c3c2477f8222 0x127c23d8ac707ba 0x362a3c2c0d7093a 0x27944788b6f0afa) (w 0x1e1426b80d70546 0x44423d877f1baa 0x40e0bf810301b6 0x1f743fe8bcd1605)) (q (w 0x11ec06d817f0206 0x19dc0b040db81ae 0x34b43ab410381ae 0xbb45fe417f814a) (w 0x29941d08ab9060e 0x10f22becad909aa 0x23c423283dd02fe 0x5fe06b8b4113ca))) (q (q (w 0x2dd23bfc5591561 0x128a3c2c0a51526 0x2b6426a83a11572 0x12cc48d87988fcb) (w 0x23c44488a95175e 0x128c1cd89e510d2 0x11ec4ff83dd083e 0xc045b2490181ae)) (q (w 0x56c25987fc9237 0x1dec34780cb1122 0x1e4c1628a9705ea 0x11ec48087dd1002) (w 0x27fc20f84a30736 0x44406d87e51236 0x376c3d4415b81ae 0x11ec0ad817f0f26))))) (q (q (q (q (w 0x1dfc68c8ae282b7 0x345406b855915ba 0x35c24f847b0c5e 0x4440ad80db1536) (w 0x1e941e687ae82b7 0x240606e8b0082ff 0x27fc52d841f0945 0x274e2ac8ad91236)) (q (w 0x114441e8a270b05 0x12bc1e6850d09fa 0x61c3ce87990f2a 0x1b7c38b86d5175e) (w 0x24ec06b884510d2 0xf7420f84a30706 0x274c3f2891b13fe 0x56c29385fb08f6))) (q (q (w 0x2520c3c11101b6 0x6540e481cb01f6 0x2b8c170814705c6 0x15641838add0efe) (w 0x51e24e849f02ea 0x252257c57d1875 0x8a4179457d9532 0x5cc0658865107b)) (q (w 0xd442a081f10092 0x118c15f814305c6 0x11ec2be83dd15c6 0x35c151849f02ea) (w 0xaac6af81728287 0x1f0c54f80cb0342 0x280c07e880710ca 0xf742a3875d08ca)))) (q (q (q (w 0x1a1c23d857d0286 0x21a436a88450e2e 0xbb43298679119a 0x61c0a384af02ea) (w 0x35c06d811102b6 0x36e3b0815b1876 0x110413680cb0535 0x239c36e84eb0886)) (q (w 0x17c446d82ed110a 0x50e56485c903a2 0x135c17688850b59 0x236c2e48ac90286) (w 0x2c3403a80088287 0x1eba03ac3a30536 0x2e4c3c487ad18f2 0x1ea464384b0828f))) (q (q (w 0x2941a78d15028e 0x221447384eb0882 0xb944438075052a 0x107c251844304da) (w 0x143c2c983dd0802 0x17c446d837b03a2 0x50c099847b0b92 0x1d6151811101b6)) (q (w 0x1ea43d288a70f59 0x8d415f8947191a 0x135c55c85ad0886 0x50c2e4847b00ea) (w 0x35c151811101b6 0x36c15181431b06 0x100414340758222 0x11bc26b8c350b5a)))))))))) (q (q (q (q (q (w 0xa8c03a8a9b0a2a 0x36c2e485f111b6 0x172450640758222 0x9b448782e48267) (w 0xa8c48d8443132a 0x50e20f88db0b92 0x25406b8d150c5d 0x2e4c3ab41479566)) (q (w 0x34943fe415b814a 0x35520adc15b0fba 0x51c0ad8d8b052e 0x2a6c28c834508de) (w 0x4cc61a83dd0286 0x74446d847b00ea 0x44406d85c90be2 0x219c316857a80eb))) (q (q (w 0x11040138bf481b7 0x44626a832115ae 0x15645718add060d 0x1ebc50487aa8267) (w 0x300c29141438f66 0x246c3f28a5a828f 0x61e06b882a82b7 0x1ce2143c2eb0eb5)) (q (w 0x16cc512434f81ae 0x27946db8a730e0a 0x1d43ad44af86b2 0x18b620f89fe8afb) (w 0x294a39cc69105f1 0x20ae4c1878981ae 0x204a257c0d7095d 0x2264651486598c2)))) (q (q (q (w 0xa1e03a8286914f 0x25524cac0d70c5d 0x1b541e481f9020e 0x18bc539845108aa) (w 0x1dac06b89eb1896 0x10a43ae87570eca 0x25c2288cae93a7 0x1db204bc7b316e6)) (q (w 0x272c2ca82eb13a6 0x1d423d875b1752 0x278e20f843c93a7 0xd5c5e0810707d9) (w 0x114422a82cf1bc2 0x1e944268cb714a6 0x165421487e70fc2 0x23c404b435781ae))) (q (q (w 0xf241e5884d13ca 0x10fa04bc0d7132a 0x29cc1db83ed87ba 0x7e221fc0d706b2) (w 0x10fc40889ed08a2 0x19240528163020e 0x12ec19e83c90d5e 0x2134317861710d2)) (q (w 0x35c03485950852 0x11041ee8a6a93db 0x22b2506c0d7087a 0x11541e48687177e) (w 0x2114113822508a2 0x2004529884d0c5e 0x1f744018a4f01ae 0x44a4e9c47b13a6))))) (q (q (q (q (w 0xa0401983b70022 0x29406380090612 0x362c21e89f70876 0xf744aa808701ae) (w 0x29cc478862b0d5e 0xd644f2874b0c2e 0x35c0be87ad0f42 0x28961758c3a8023)) (q (w 0x274c513c0750eb6 0x1f2453987d093a7 0xd5e1ab87e8949f 0x2dcc1ab89ed1501) (w 0xbac26b85e107ba 0xbac0be8b7293db 0x17841ee8a4f13da 0x135c4d3807508f6))) (q (q (w 0x4c12449ed93a6 0x14ac2748663198a 0x27fc1ee89bf0a52 0x22dc19e85c3177e) (w 0x2354343862b0de6 0x185c6f0884d0c5e 0x36ac4f288450e96 0x1f7c3d287b918fe)) (q (w 0x14a606b87e90fc2 0x2014295c03f1aa1 0x26fc23284bb0f82 0x2efc1ee8b7314e6) (w 0x23c4343886513fe 0x14a406b89e5108a 0x1d423d85e30b2a 0x27b42508383189e)))) (q (q (q (w 0xa1c4e984d7134e 0x15f417482871876 0x1c7c5c345298ec2 0x1c1c39e89cd0bfe) (w 0xb4436988a31216 0x15241ac863308c6 0x2f54541463381ae 0x1c0c44887170e7a)) (q (w 0x35c1e685490e12 0x152446189cc8a93 0x1f4c3eb863307ba 0x11ec3e487d10fb2) (w 0x37541ab454989ba 0x10a425d809686af 0x10fc40746338b2a 0x29403486af079a))) (q (q (w 0x18cc04b86170c5e 0x10a417583570022 0x152409c859508f6 0x35c03a84a50a52) (w 0x1d4294854905d2 0x25e1e6880e8023 0x1c5c25982f11319 0xf3438487031122)) (w 0x6af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,41875712506516145387268508157503717467),(22,9187577560622870315190),(24,1085464278494945414),(26,623996740063539188493866762271),(43,71334740861516989502693515),(44,13624508557),(53,2877827193384122531846),(56,7674777890847317901446),(58,8966113035201688485947),(59,1540278906819895321),(61,470969739224293079701220480315445999779858),(69,544757697290793403921059741836),(70,9150620989088540336222),(74,1245217),(75,1080992560543572047),(76,9003105606937009922230),(78,55617266144289887205113992),(80,1062978719844114637),(86,963870386016215063),(96,25993897478173524536410118),(98,100615582834826),(107,95),(109,62129655578656),(120,1117021362931564587),(129,2029313002488157388822),(135,1824007880823758854),(136,8966176092743297212598),(137,17530531315172179787726854),(138,27202970889757340920266758),(147,8523413693780991590534),(149,1094495119531794579),(151,837756402579759239),(152,8043492070650799120522),(153,42041764588989783207700376048128065724),(154,3209981194294905790478),(155,981886983952621703),(157,623996742129952887595940429912),(158,4169342507562110976049),(161,886440030384621453999480553502),(163,76473708761183123242811580),(166,1040449725651321031),(169,7383693401798483610300883088785451),(173,344406966321081349235832932194475289714844),(175,27808245474320496797597710),(180,1139531115805270173),(182,8929210537655454359691),(188,76171292811814381706494158),(189,871584749913088804313258229838),(191,1080977170870444062),(192,10470228001),(194,102266997989527),(195,4026925088),(198,222104838832168),(205,3800263490556664102922),(211,30829600828698431366184966),(217,1504264403250921486),(222,891425031574052344718489616454),(231,109963579039878),(232,16712106153),(237,3947837442596651810822),(252,34457559077345613054541842),(258,130304208887976),(264,8707655931444491026493),(280,1966257),(281,127008023109782),(286,11437247068317056942099),(291,92487031332919954129707026),(292,34456525915544701768908806),(296,9335174031210079281335),(297,1094498968694874259),(314,1139543212648267957),(323,8966113035201688486047),(324,136904768807138),(325,118211594346675),(326,1085494518219407561),(334,136351858475181),(335,136351858475160),(336,3449203),(356,11585118260682304167978),(357,9335137990317962666160),(361,1135039057962598461),(362,37478951172067865624117276),(383,133605830647955),(392,1117019163707097182),(396,30830781564451929039388678),(401,8966135551550222188726),(409,8486466158036507517062),(423,491552),(425,27506161805062804009533446),(427,109714630325011612932104253),(433,126039482375444899532595231),(439,8634067138824709456011),(445,1053963823470985419),(455,1558295504352665629),(456,37480722275694266527842348),(472,12322906976431257542726),(477,1878064824006098994),(487,921139219441970303187357696050),(495,27506272503542194532073478),(497,856689267197407851383156326406),(501,14295900366),(502,118207566995527),(506,34759827421229969580310534),(524,113652751979878864227467316),(526,1139547611231649980),(543,827008931539943467807391997966),(545,9335151499467107565724),(547,1824024375511933004),(550,963872585039945786),(551,27506272499040244306853919),(557,36271058496239748084465688),(567,128107534688406),(569,8117553796212875042955),(578,6774919088359350094984720541106190),(580,224306613780509),(582,1747463181846544456),(585,1139531116543705242),(594,138553297944732),(595,932353984919879819),(597,1099011915513651410),(598,12618090910408166268998),(599,73446855736572737691017295),(600,3394561215127013769238),(601,1585329197416046624),(602,56831271426894235342291427456484769871),(603,12765628834200420605963),(604,911198831170329092483483123760),(605,43432857034774),(606,34760011924706101771370518),(627,13208337187767973437495),(639,1657386792527913033),(645,297137346941367964621597106216),(646,62128581705807),(654,1085494518957547689),(655,136905573867689),(657,9150670557827942711496),(660,623995230935757854622996947150),(661,22669388493836525815160855),(673,1062978719843696715),(680,86749393237969451354644511),(681,309518863766161919101637066792),(682,1914089222441812010),(689,8670987640872774353051),(693,1139541011611418792),(694,9335151511563211866284),(695,9298244509318241714380),(699,9187577560622601748679),(700,544997683627753504),(701,202317723697256),(702,8966113035201688486074),(703,1657386792527921232),(706,1121530463809020113),(708,130307833077937),(713,9187577560622601789650),(723,134704335896755),(737,7707625170669437038695704552898632),(739,11843327642267988451354),(748,1139545409590984885),(749,9335169527061702738093),(750,9150688575523980214422),(751,1135041812513841332),(752,9298276039463033012434),(759,76473745654669618575777965),(761,1121530463137374361),(771,9335151500564874297500),(779,3473502),(780,213856219643910),(781,8486466158039661658246),(782,3357541635535877136390),(783,218254266155014),(784,213308745809960),(785,34456525915544702910005266),(786,222652312666118),(787,224851335921670),(788,224853617901608),(789,3449143),(790,8486497687635838484680),(791,51683221176352),(792,3547451),(794,481936841202163762),(795,3186967),(796,28413151371728746969301023),(797,3514649),(798,1277985),(799,1139547610829095133),(800,3383583),(804,3514655),(805,423355959239426062),(806,216057524879400),(807,423371354281426970),(808,220455571390504),(809,3539038),(810,61479310120983581885907971940762877992),(811,990912324880752787),(812,13651113095330943262770),(813,3186987),(815,3383599),(816,986402131404865678),(817,56628540162062),(818,255044061059643080644877484046),(819,4169432579003291844622),(822,3350835),(823,3383607),(825,936862535235387526),(827,157783609884694),(828,3547447),(829,3383611),(830,3416379),(831,413),(832,13208332681419566997559),(833,37478951172067315868303388),(834,10551929453568162258970),(838,111834973357709642949214290),(840,3547457),(841,51680737902614),(842,195168951697480),(843,3187015),(844,37480131907821365445066780),(845,222656742391880),(846,224306009833544),(847,3285329),(850,120410617757789),(852,3318091),(853,32039412254177976394006534),(854,563001634427650090),(855,3481935),(856,3514703),(859,73148683042801838890008711),(860,3318099),(862,8744526868602383892494),(864,1090000867430719627),(865,118211393020039),(866,3383639),(867,409871548636438542),(868,3514711),(870,129206173704365),(871,72846488553444473883279498),(872,2842911),(874,3514715),(876,1085496717980950733),(878,1139544310817661106),(881,542278793642907660631004151830),(882,4169432585602442068000),(883,1058470167649075334),(885,175925820129309),(888,936862535571259531),(889,3449191),(890,1400676115538296870),(892,51680268075046),(894,33853797224871843798024232),(895,37782916783059432370339869),(898,3416427),(899,3481963),(901,1396179110363324454),(903,1085494518957547718),(904,200666509836360),(906,132505983885488),(908,37783101309053563100954672),(909,9335043359741817061408),(910,1085484072322023622),(912,3099395317538511470598),(913,3416435),(914,70730204160228680669446282),(919,36573880323514957748928556),(921,4464634535077707710496),(922,1040449725315760270),(924,29058531360),(925,4612194984015461744688),(927,124829523484119498930905162),(928,563013732344250460),(929,8707921659766498492554),(930,1121528814004240556),(931,1040445877024710791),(932,616566985867709921997995081760),(933,3440734),(934,1135043460169924701),(935,4243215057748501389391),(936,8486488679886492393677),(951,1116978479696125980),(952,76473708765689471985008826),(956,8486186851288941322263),(958,133605092925590),(959,1139543212648112304),(961,139102986346675),(962,104580015910998316176105495),(964,393248),(968,175934343970848),(973,599232500292500697545736077446),(979,7896026205551489114135),(984,76473708761179823164465352),(989,1117019163639873575),(997,963872582959571002),(1002,1441249195926708256),(1005,76472638732920062094139546),(1010,5132051339615880605609152222970012),(1013,8043744286519219970071),(1015,7859263322892843270280),(1016,1117024663345430617),(1017,138550948626493),(1018,136353804386393),(1019,1135024762164027481),(1023,8929291605748087439565),(1026,70730646769471713828266032),(1028,166033839407118),(1034,1058460275534192779),(1037,1094495670428688586),(1040,1504246261309063238),(1041,1504264403250921542),(1042,113813011112078),(1043,14430126151),(1044,19260735520),(1045,1966112),(1046,871584749913088801010831032352),(1047,10551947470165694996502),(1048,86447346669393529881427990),(1049,3468204076233776087054),(1050,3449209),(1051,3088705),(1052,1094503917638443206),(1053,1094492921112117382),(1054,21475762236),(1055,193519952723999),(1056,83022926962826),(1057,2892063),(1058,3383390),(1059,69823804902845404135481366),(1060,6863008549520195027115),(1061,66528238878808),(1062,51683221241888),(1063,51682952740896),(1064,4243233078744483151910),(1065,1058466873409683663),(1066,1117024664621293736),(1067,118211460325511),(1068,7674777891399758135430),(1069,1089992620221554834),(1070,4612194984016132948048),(1071,954876934080757899),(1072,3547423),(1073,1360143716006101034),(1075,21475762208),(1076,3506270),(1077,2482463),(1078,10551947485560669921311),(1079,1080949679992578107),(1080,118210788794503),(1081,10551947470165694996494),(1082,1288079525166702606),(1083,1360145915297792014),(1084,27649245216),(1085,1094477525801844870),(1086,175930249535536),(1087,118211527385238),(1088,8892366588004559020166),(1089,28411527837543640338743310),(1090,837771247731761298),(1091,139104596893867),(1092,2629947),(1093,1139543212648366288),(1094,1044962122311057576),(1095,136905574195401),(1096,3514721),(1097,2892097),(1098,3468402261007605825568),(1099,1080983771161509969),(1100,3121473),(1101,164378196393990),(1102,120407060603014),(1103,842259452384133254),(1104,102814874558598),(1106,2892123),(1107,209464548884512),(1108,2580767),(1109,707150362641645626),(1110,3099395317540793450536),(1111,1040449725382910154),(1112,69823399119559065517736070),(1113,1085481323139809415),(1114,133605361377478),(1115,3481903),(1116,270242368471695374),(1117,9335146996416699236506),(1118,120407194820742),(1119,2629943),(1120,1121528813870399654),(1122,3449175),(1123,2810143),(1124,133055739748507),(1125,463922442357047310),(1126,3547439),(1127,139103053766856),(1128,1117010367546597430),(1129,3247018814125625311254),(1130,3416445),(1131,128105185640615),(1132,213310893555784),(1133,139104933011640),(1134,194067023839246),(1135,563001636373790749),(1136,995409880751382670),(1137,120410952876179),(1138,986402131471908998),(1139,1139547611231699122),(1140,1094504467595583658),(1141,986373540142989446),(1142,3383631),(1143,2892111),(1144,3416411),(1145,139104933011688),(1146,2744607),(1147,1094503917571063974),(1148,990912328639307915),(1149,1044962121572991159),(1150,1035930179346415677),(1151,28411527819529241829228558),(1152,118210990366855),(1153,118211795427475),(1154,132505111175335),(1155,623996742093032377854448730280),(1156,8486340030308973068315),(1157,3481969),(1158,238047958810646),(1159,129206173802669),(1160,1135039063399211180),(1161,16107872465),(1162,777502516148493539412584661112),(1163,76171514199766513923932342),(1164,76171219020309195453202601),(1165,121510666248348),(1166,12416589996),(1167,1049465171377447046),(1168,1121528814205796553),(1169,986406530055766216),(1170,616564261504849560192244039702),(1171,66527433572440),(1172,118208171532426),(1173,98967926169768),(1174,1139544862318485724),(1175,17833685210871661313736710),(1176,1918659564040838266886),(1177,1044962121573015735),(1178,1360145915297710094),(1179,936862532081139847),(1180,2213875027614258954266),(1181,119857237147681),(1182,1085494517749383337),(1183,9335174031210683580598),(1184,129207784546474),(1185,132505379938511),(1186,8117553796213143863435),(1187,13825720335),(1188,1058470170803519626),(1189,1094501717474189519),(1190,1058466322848465038),(1191,1085497266394464432),(1192,129207784038539),(1193,1139543212648317098),(1194,12765628834750780792858),(1195,1121523315976560841),(1196,111830102944390724457275474),(1197,1139531116342493384),(1198,986406529451647123),(1199,7600896314770914394139),(1200,9335137998015013822650),(1201,11585073225236054728730),(1202,13355929156955451023419),(1203,851282596369686674),(1204,1103514963975757970),(1205,8855274911783164182555),(1206,87421443301514),(1207,129758144315435),(1208,309521584070562937158926565408),(1209,1094503917638443174),(1210,1085497268072218825),(1211,138553096110173),(1212,1085496717980573866),(1213,186372858675272),(1214,8117553798962190827654),(1215,1058466323049865370),(1216,1139547609688088764),(1217,1966129),(1218,14020088508102268911676),(1219,9298276039463032750258),(1220,16107626590),(1221,1094495120404332698),(1222,13577366650333239574576),(1223,968390482010407062),(1224,1085485721589465289),(1225,968389382498336903),(1226,6174670880),(1227,1135044011537268948),(1228,623996742166846378499186073800),(1229,9187577560622265974936),(1230,1121530463741853896),(1231,9335151511563212128460),(1232,1135043461982617789),(1233,127248408177052279909048358),(1234,133605361377430),(1235,133605831188693),(1236,1094498968963555482),(1237,91819019985034),(1238,1058466322915647686),(1239,118209782145162),(1240,120410617782426),(1241,10551929440923711389721),(1242,170431214968882),(1243,1396179110094872614),(1244,563016481593081944),(1245,423388948615282714),(1246,995415378779332754),(1247,68725584314442),(1248,127007620407462),(1249,8634067138824709456076),(1250,28411786127989469291397134),(1251,130304812941480),(1252,175930249314333),(1253,76171514199766513923891408),(1254,109412398870107956041179215),(1255,1121528813870252208),(1256,104576031414278396255133725),(1258,708167594684214036332414230550),(1259,1040449725517127830),(1260,114363102093451),(1261,1139539913509396685),(1262,3209981194294905790490),(1263,1085494518957400233),(1264,1585333594590093344),(1265,121510465020054),(1266,3407966),(1267,8966171583096624423118),(1268,7637672709877644050571),(1269,68725584363552),(1271,76171182131347190535807180),(1272,423371354281492506),(1273,423370803921633306),(1274,1058459725509836934),(1275,14430126215),(1276,51683221241881),(1277,114363102478471),(1278,968389382498762887),(1279,1035946125889749192),(1280,579425459663930110651060027592),(1281,202317723697231),(1282,133605831123122),(1283,136901614297260),(1284,13208413754460270772294),(1285,136904701657257),(1286,64985297241889629805297678),(1287,1121523315976364201),(1288,1121529913046130869),(1289,1121498023584923801),(1290,8560329705974331457736),(1291,1040455772629557383),(1292,136905574195431),(1293,936862535235461255),(1294,1139547611231781084),(1295,11585037213481465954335),(1296,1080992019110232231),(1297,55497418992198156086805039802011418694),(1298,1531937),(1299,8966113035201688485921),(1300,36574286156393677350109216),(1301,986403780672577675),(1302,1612416766616289350),(1303,1396163716932059167),(1304,1139544312226996437),(1305,8707921672962785788108),(1306,12322934004626561294410),(1307,968389380619190406),(1308,127008023134415),(1309,1121528814205984976),(1310,1139543212782157992),(1311,23879015370781403396653070),(1312,8634058125577939419334),(1313,1842020078430904330),(1314,123623216985036756824997898),(1315,224858516987944),(1316,1121529914053157077),(1317,26297235985448724523532298),(1318,1139539913509134509),(1319,70729761343734289388945466),(1320,4206335084793312657414),(1321,6308626464),(1322,544997684231733280),(1323,8892393607397393498144),(1324,186368428949510),(1326,9335137995815588069581),(1327,1040449725516931207),(1328,423355959239458838),(1329,132502963167313),(1330,127008022716551),(1331,1121529914053157045),(1332,8486430102296889712670),(1334,114852565067372739238002739),(1335,1117012564556595289),(1336,9298240006267967611082),(1337,481935743771099215),(1338,76473450479738995181469900),(1339,33853944816845430664527921),(1340,7707625169460437423097580949741640),(1341,3911169165215450349574),(1342,1058466873409667279),(1346,103916265373864),(1347,30830486416546749686562822),(1348,76473745650166570851860680),(1349,120960977551387),(1350,9335174027361318961352),(1351,10552235715936553009183),(1352,75264524642109967228846280),(1356,118211594150041),(1357,139103053611165),(1358,37480832969660159670714408),(1359,11438062316066542846002),(1360,9150670557827942645841),(1361,14430027859),(1363,1089990971021230278),(1364,1085494518957662409),(1365,1121523315976626377),(1366,8966203116541158547657),(1367,132506990485703),(1368,132506990485680),(1369,118210788843673),(1370,76171477315286115515269330),(1371,1094504467595583690),(1372,1139544311555875029),(1373,1139544311555596466),(1374,12322848430735546228806),(1375,116008611299462),(1376,6937420966373282454330931436748870),(1377,8892371099301170544844),(1378,61147003124512628533347499552801423432),(1382,8892371093253520957623),(1383,623996742093014358510955823304),(1384,213864339881990),(1385,8966104026352293486731),(1386,1058466873409265803),(1387,127008761258150),(1389,127008022642823),(1390,9335137998014275797193),(1391,8966158071747718054092),(1392,170436315242518),(1394,118207768879242),(1395,8929215044004330766538),(1396,118210990121095),(1397,563001634427633696),(1398,70730204160229230425260170),(1399,569517405435038549895593812047),(1400,64078972100324597892792456),(1401,14429085719),(1402,120960977158219),(1403,599233709292125307270466224332),(1404,1139514622124392616),(1405,139100906021032),(1406,116008611340426),(1407,121510733349021),(1409,508958441114034208),(1410,1040449725651320982),(1411,1058466323184050376),(1412,12618090908207934595091),(1413,1085496717980852429),(1414,127008022913159),(1415,1585335794150318160),(1416,9298280542513911357661),(1417,1135044011537342665),(1418,1139539913106604205),(1419,175930249535520),(1420,1094495670428213395),(1421,1441220604195110944),(1422,136905372786914),(1423,1139547609687875765),(1424,1135044011537080521),(1425,522480785271013458),(1426,1139540462862180509),(1427,1139539913106366621),(1428,1139547611097555113),(1429,1139547611365474472),(1430,1121528814004215979),(1431,1139547611231322284),(1432,9335174031210750632136),(1433,616566985867709921997995073568),(1434,1139543212648366256),(1435,12416606363),(1436,130306826453197),(1437,986403230916870298),(1438,1121529911972421813),(1439,626472924476854018960980017339),(1441,76473745663681218024734920),(1442,9187573052624927908041),(1443,1121529914053189863),(1444,116010490347654),(1445,8929215044004330725581),(1446,9335110971468507898056),(1447,1139547611030405333),(1448,134704336044232),(1449,1139547611365736648),(1450,1103511116020621519),(1451,986399382491603098),(1452,13651153627726985224245),(1453,6937391252185562137352696987500616),(1454,1058470171273437386),(1455,114363102224523),(1456,1058470171206344843),(1457,4612231017210527318076),(1459,1630427866926506043),(1460,13208413748962376736809),(1461,10551929453568162258958),(1462,856730678146176996341057290266),(1467,133605092679827),(1468,1121529913046376658),(1469,1121529913046393045),(1470,9298244509318241714379),(1471,76171514199766512648708300),(1472,133605092409491),(1473,1085495067505270953),(1474,86441553801713007995387935),(1476,5132063720829772909830683879964879),(1477,1139547608614240440),(1478,34155991750267354625736736),(1479,13355924648406880313355),(1480,1044962121035997319),(1482,134702590951592),(1483,9335169527061703000269),(1484,136904701190297),(1485,100067437764751),(1486,130306356682952),(1487,12618090910408166268950),(1488,120406858768467),(1490,118211594543305),(1491,1094495120404373705),(1493,139104932520117),(1494,41875732783973988844894913459260096719),(1496,116009685147786),(1497,118211392749703),(1498,9150404803113427607606),(1499,1094503917571096746),(1500,1116992769119141913),(1501,36573289906100810423828520),(1502,1842004685268148230),(1503,175930249486368),(1504,26038665265),(1505,1824007878944710662),(1506,13429788193594314203180),(1507,175925820301344),(1508,27112407089),(1509,127558852591715),(1510,119857371365409),(1511,32039412254177976394047494),(1512,76171182131347190535807123),(1513,1121529913046163637),(1515,1085497266528559277),(1516,15704997931),(1517,1040448076048335047),(1518,76473081472792229632860314),(1519,1139531116342476954),(1520,1085481323207401670),(1521,181972664418344),(1523,118210788909194),(1524,114912791191752),(1525,1139547611231781052),(1526,1094498968695120058),(1527,8966135548799832473746),(1528,1094498968963571890),(1529,73450582456316567458594962),(1530,1040455772025569414),(1532,8486321992267675230262),(1533,7933045807683017572498),(1535,2176950014819271065606),(1536,1040455773166624934),(1537,1139540462124204220),(1538,1139544861982433437),(1539,11584825526706189361181),(1540,1085497268139139241),(1541,13208386729564038815782),(1542,1657391190910009447),(1543,179773641162792),(1544,1121528814205984944),(1545,7490215850328657715346),(1546,1139547610761617589),(1547,8892393620597372297385),(1548,1139544862318485692),(1549,1139547610761887925),(1551,599232500292500700848365093064),(1552,1630362445917470779),(1553,1135026963468754974),(1554,74962256293718161576345773),(1556,15053101674829869383732),(1557,1121524415823773900),(1558,1058466322915647630),(1559,6308626457),(1560,136349643120727),(1561,9298212923638247186507),(1562,1049465171444646094),(1563,6174736416),(1565,1294369),(1566,1139539913106628796),(1567,1080977172481056822),(1568,828750302635163671),(1569,927841589400092687),(1570,16913219677),(1572,1121528814205788361),(1573,3506207),(1574,1058466322848104590),(1575,138553297944777),(1577,9150666051479267508390),(1578,1117010367815032890),(1579,1823999081979174918),(1580,1058466873409658961),(1581,1062978719843827884),(1582,9335174030110903369933),(1583,9150639029324163661929),(1585,8671005660219421343883),(1586,8634098664021563957402),(1587,13355924648408021327914),(1588,8043618117555973234715),(1589,113648177709826069249294394),(1590,1099011914909573335),(1591,133605361377415),(1592,1058466323049701515),(1593,1044962121572728967),(1594,136903225057464),(1595,1085496717645291693),(1597,1396179110363324438),(1598,9187577527084074205336),(1599,1035941176207327271),(1600,136905372401833),(1601,9335137981520594567344),(1602,15436529703),(1603,981870484633411611),(1604,708167594684214036332414230542),(1605,9187564043226314096808),(1607,1139547611231748280),(1608,15703957547),(1609,6862891406993494630427),(1610,7896044219949998620695),(1611,28110587830386968389304326),(1612,1094502817254269129),(1613,1094495120404390089),(1614,1094502817254269082),(1615,1396163716931960863),(1616,1139544311555645621),(1617,175929444237344),(1618,9187311814154826997899),(1619,91282533493058972573630478),(1621,222659493994568),(1622,224308761436232),(1624,1058466322915647623),(1625,12470512453119216607250),(1626,1751932692720738310),(1627,491551),(1628,1085496716705767594),(1629,1085496717511073962),(1630,8966135553199758000274),(1631,1751930493697449994),(1632,128104380047494),(1633,170427993702441),(1635,16624648679264642234662918),(1636,16624648679265192862998538),(1637,17833574498879822037737478),(1638,120410953146515),(1639,14020088496554242383923),(1640,9335174032310597722319),(1641,9335174031210683621558),(1642,1085497268072161446),(1643,8195009592078595304595239553302568),(1644,222653185146895),(1645,950361788171845811),(1646,1139544311153205436),(1647,1139543212648169648),(1648,1918659564041710747663),(1650,15089792469102649106447),(1651,8670987648569691422859),(1653,1414189110893436978),(1654,1139543212715114672),(1655,61147003124512628533347499553137000528),(1656,1139544311555612853),(1657,9335147005214604058805),(1658,13429788193594314154028),(1659,15053101672080754696236),(1661,563012082136997920),(1662,10551947481162623221791),(1663,234214120738668559),(1664,100061396852759),(1665,15975591988252790439950),(1666,66497856824778177679360139),(1667,1711436585662898236),(1668,1121528813870096557),(1669,391856603189739542),(1670,10552357313124948500506),(1671,16643727447),(1673,16106790991),(1674,16107814993),(1675,102816485367922),(1678,10201276503),(1679,10551960991959693385750),(1680,62128715694112),(1681,139104932503705),(1682,62128581632032),(1683,8855256872091256086551),(1684,32039965665507386935296006),(1685,200662080110598),(1686,3468397745861227175958),(1691,4612109406824099479583),(1692,2176950014818465832966),(1693,15790683175510759129103),(1694,136905372786872),(1695,391843407372533791),(1696,856725236208822013031818412063),(1697,423388397919535130),(1698,563001085544341544),(1699,119859249930267),(1700,6863008500583537827867),(1701,1121528812595151032),(1702,6287854004700019424889639549583388),(1703,10552375329725635362847),(1704,2029376062228789387274),(1705,9335174031210683146397),(1707,7584071712),(1708,4243174508307478405146),(1709,136905506594969),(1710,206716307046487),(1712,8855491110951476633678),(1714,111829881506892948957519927),(1716,11544100917),(1717,1040430481513177223),(1722,128105185681579),(1723,13208386729564038815799),(1725,14942254543110431457290),(1726,10469253151),(1727,74962256293718160368271494),(1729,10604478497),(1730,708177872841491411418101317646),(1731,927843788423381007),(1732,1288061931101593622),(1733,10604445729),(1736,1116994972370542650),(1737,1135043455740772441),(1738,1135043456009175133),(1739,1135020366264770638),(1740,940910601039015841510602686524),(1741,510087517066062494028345368598),(1742,9335137998015013798060),(1743,508958440845598752),(1744,9298140900131283918875),(1747,86446239720583333241151510),(1748,1135035761441079339),(1750,1058470170803527819),(1751,5801308950768048777618012655312918),(1752,544997684231782488),(1753,8043618171433854951451),(1754,126457193234599),(1755,4612208498113751269468),(1756,1085484072322023566),(1758,896339318646771018263444283420),(1760,1058466873409659027),(1762,986399382491603083),(1763,1499169),(1766,8670987648569691291786),(1770,113260301500449),(1771,1139531116342124698),(1772,126454441230369),(1773,3959676957),(1774,9335169515515353694236),(1775,1094498968963309715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15262d889f710f5 0x8a41e683570e31 0x1f443ec87d3139a 0x7cc15e43578f92) (w 0x2fec003811d0c67 0x52208ec1951732 0x3b40638149913e 0x4740c7829b01de)) (q (w 0x10942d284a10746 0x13ac17585930bee 0x10f44fb843b05d2 0x12942658357167a) (w 0x4423d80750a52 0xed41ac8096823b 0x110204bc0d7076e 0x17d42758195194a))) (q (q (w 0xbac0f485f103a2 0x1b4e4508009057a 0x1b5c61d89471a05 0x35c23d80fd08ca) (w 0x17d40c9829a8daf 0x1b5c15e81f303a2 0xc5328adb019e 0x16a42d186d305d2)) (q (w 0xd5c08e83dd0802 0x14a425280110996 0x1d5a08ec47b00ea 0x2944c189471066) (w 0x362c0e885a3087a 0xd5c1758b9901ae 0x65423d84cb00ea 0xd5c08e82db05ae)))) (q (q (q (w 0x1d429484a50996 0x1c5a08ec01108f6 0x8a41e6898d0e7e 0x1f443ec87d306b2) (w 0x13ec06d41f38f92 0xb5e3f18d610512 0xb5a16dc8a71309 0xb5e3f482eb1baa)) (q (w 0x15221abc2290dc9 0x1abc30b45499076 0x7a4029805b012e 0xc244508549032a) (w 0x2f4c1d18bf51416 0x35c23d81f305ae 0xcb45f384f883d3 0x7cc17481e90006))) (q (q (w 0x35c44a41e988f6 0xb5e507819483e7 0x4744d381e90941 0xdec25280750022) (w 0x1d4a008c7610a52 0x11ec527411d8156 0x1f8c60687de83d3 0xdee3f487e71ac2)) (q (w 0xe8e4028229101d 0x211438b837b14e6 0x7a4175847b05d2 0x135c4d385e107ba) (w 0x35c03a85290022 0x8a446587bc83d3 0xbac3d482e900d2 0x1f3406b87f90ffa))))) (q (q (q (q (w 0x14a403a81e90fba 0x11ec25741e98022 0x1f643e987c90fa2 0x21341758dd486f7) (w 0x235438b84ff0b86 0x1f8c3ef89e5108a 0x129606b87e91ac2 0x20643da817d1605)) (q (w 0x2bbc1d144af81ae 0x165423d84a505d6 0x1d40f4837b0bc6 0x269c2508383189e) (w 0xba4294801109ae 0x7a603a852906f6 0xbac46580690f51 0x8a406b82e90f7a))) (q (q (w 0x1fe403a87cd0fba 0x14a400881e90ffa 0x7a60be84b28023 0x2b3a1bdc0d71aad) (w 0x440bc8c4f0c5a 0x6843bc87aa8747 0x1d2c315869304fa 0x2ee44fc44a581ae)) (q (w 0x129606b84a50ee6 0x1ee43e181e90f41 0x9241678cce83d3 0x23540bd84a5095e) (w 0x35c434889113ca 0x98430184ae82f7 0xfc12486ab04be 0x1a4c0ab8866894b)))) (q (q (q (w 0x2a7c06b88450d0e 0xc240a18107094a 0x2c0bd8ae50882 0x118c2328009007e) (w 0x16544ff83dd0802 0x279446a88f10a4e 0x7a43a586f30c56 0x7bc06b88691122)) (q (w 0x11ec4cc85410996 0xe0c1d0839505d6 0x15f403a862d0942 0xe8c0088179189e) (w 0x15020a1c57d05d2 0xe6c38a858b165a 0x55e25083950742 0x5ee40381a10f85))) (q (q (w 0x14f44ff85a31339 0xe541d0814302ae 0x313c0bc862d0942 0x74463e40118022) (w 0x50e20f8425167a 0x1d2a008c0110ec1 0x19dc68f415781ae 0x294570417981ae)) (q (w 0x194c21e85b10cf2 0x35c23d8a7307ba 0x23c4058807a83d3 0x29846a1833d08a2) (w 0x35c317884d13ca 0x1f9c3c787a50202 0x1654214807b8fba 0x15f41758d8308f6)))))) (q (q (q (q (q (w 0x119605886268747 0x35c38a822314a5 0x9f410b843e894b 0x1a4c33c86af014a) (w 0x35c329861714a6 0x128c36e82350eca 0xbac6c1847b094a 0x1d841d1857d0022)) (q (w 0x5fc4e887988747 0x279431788f1079a 0xb34310443f81ae 0xbe417a822b045a) (w 0x1ba402f8691197e 0xf3425984b10d8e 0x1e5c3d6880f0202 0x1ec3b08d83087e))) (q (q (w 0x10a41d182871b06 0x1ee3ac859508f6 0x18404084510e41 0xa0428084c500ce) (w 0x268c448821f04fa 0x1a2c347865f0cde 0x35c0d082f90d0e 0xe8e3f28010850f)) (q (w 0x31fc43389a30d15 0x1f8c3ef84fd0f72 0x260c143443f8fce 0xe0c23d8817100e) (w 0x10fc23d8d25087e 0x1f0c27e8356850f 0xa1c3e283578f7e 0x18b4251815b087e)))) (q (q (q (w 0x1ec1d1801108f6 0x1f8a03dc63d1236 0x18bc6ab83c7051a 0x2940bc415b81ae) (w 0x13dc0cb87570882 0x56c17583210a22 0x2a8c539428788f6 0xa1c69287fd101e)) (q (w 0x2a6c190847b02b6 0x1d642be801100f6 0x19e46a682f482b7 0x194c11382250d0e) (w 0x35c63f8a53108a 0x1d940f48760850f 0x17ec03a828709ae 0x440ad807b0272))) (q (q (w 0x7e408387a080eb 0xf242288bb512aa 0x18bc426843d11e2 0x1f0453983dd13ca) (w 0x1d43de87b90f8a 0xcd42ca847b0852 0x35c008807b1536 0x134c37a8a9e80eb)) (q (w 0x189415e86ed046a 0xc2401981ef0242 0x100457484410012 0x2dc058843d0f02) (w 0x6840bc80a50156 0x11ec69288070f5e 0x23720adc5270b2a 0x1ecc11484b300d2))))) (q (q (q (q (w 0xd5a0f4c8170f76 0x10fc17581e902b6 0x11ec03a81330222 0xb7c54d849d093e) (w 0x1d6008807b0afa 0x1d203dc17d0f65 0x35c4dd4075944e 0x4ce2ac81468223)) (q (w 0x260c0c08d1503e5 0x146c60b8c8e828f 0xb741cd8147032a 0x128c15f860b05b2) (w 0x15f423d81430886 0x50e00880750b92 0x18b40a3caf90885 0x4403a85c90afa))) (q (q (w 0x107c0a3415b9236 0x74414b815b0b26 0x17242be814311b6 0x5220a1c01100ea) (w 0x11bc57480ed01de 0x83c473899b04aa 0x146446d856d09ae 0x172416f85f10a2a)) (q (w 0x36c0af87ae81db 0x29461d89471a2a 0xaf417580fd08de 0x158429c8195049a) (w 0x151c23d80ed127e 0x17c428c84fb0a3e 0x2cfc16f8a9b0b92 0x1d40a1849f093a)))) (q (q (q (w 0x15f417480110afa 0x27fc3168c1e8023 0x35c39940758022 0xd601a87b281b7) (w 0x592076c0d702c1 0x35c21840ef81ae 0x51e06b84c88287 0x58a0a4c0d70989)) (q (w 0x35c0b3415b81ae 0x58606b846682bf 0x131a0b1c0d708c5 0x35c261416581ae) (w 0x60606b843482cf 0x10ca0f4c0d7086d 0x35c23441f381ae 0x83e06b83b283f3))) (q (q (w 0xeda126c0d70769 0x35c325428781ae 0xb6606b88fe851b 0x27121abc0d71065) (w 0x35c4dc43a381ae 0xed606b86928767 0x194a1dbc0d71095 0x35c4f2443181ae)) (q (w 0x10d606b88688867 0x27ca21bc0d70c2d 0x35c560443f81ae 0x119e06b8a6088c7) (w 0x2cca234c0d71579 0x35c37f449f81ae 0x12be06b8748894b 0x2d6a261c0d71445))))))) (q (q (q (q (q (q (w 0x35c24244c581ae 0x131e06b8aea890b 0x1ab2264c0d7109d 0x35c46f44ff81ae) (w 0x14a606b885c8a3f 0x2c8a29cc0d710a1 0x35c514454981ae 0x164e06b8c2e8afb)) (q (w 0x322230bc0d70e81 0x35c5b1462d81ae 0x192e06b89f08c5f 0x1cea31ac0d70c69) (w 0x35c67d465381ae 0x19de06b86f88cdf 0x232a31cc0d70c71 0x35c332469381ae))) (q (q (w 0x1aae06b8d428ccb 0x20b2327c0d70c9d 0x35c69b46ad81ae 0x1b4e06b8d208d8f) (w 0x36c236bc0d71ab1 0x35c44146e581ae 0x4ee06b813a8deb 0x275237cc0d71b6d)) (q (w 0x35c6d346ff81ae 0x1c2606b89268e07 0x36ba38cc0d71b35 0x35c5c6471f81ae) (w 0x1cce06b89708e43 0x2622046c0d70119 0x35c6cf473b81ae 0x15e606b85788e7f)))) (q (q (q (w 0x347a3a0c0d71a59 0x35c371474981ae 0x1c6e06b871a8dc7 0x60206bc0d70621) (w 0x1e9c3d043118d92 0xa1444240ad815a 0x1d2e5338194850b 0x1b362ae86cd0b1d)) (q (w 0x1efa3a9c8c703d1 0x4d63f687ab026a 0x1dce076882f1925 0x177a3bcc367115d) (w 0x177e50c8d3d04e2 0x114e22984570d39 0x93222bc2710535 0x14645a847a78612))) (q (q (w 0x9323d4c5f70bea 0x15a402b47ad80d2 0xa3c17485a680af 0x11fc0b245698bea) (w 0x3fc0ad45a78792 0x1fb605386268fcb 0x1904402c6df028d 0x20ce1ff89d6905b)) (q (w 0x286241dc56717ad 0x23bc0b248458baa 0x28ec10589ce9097 0x21362ae8c108417) (w 0x29c073807d01d9 0xd14510856880fb 0xa54220843d0bee 0x63416082f2868b))))) (q (q (q (q (w 0x67c0ec81df0c4a 0x233410f821d0332 0x22440b3484f8d22 0x10c2428c44b086a) (w 0x2354219485d90c2 0x21a643080ee90cb 0x10fa292c1910a49 0x23bc126488383c2)) (q (w 0x7ca442c3cd028e 0x1c941e248958d8a 0x227e1f281108e4b 0x7e2450c6c90959) (w 0x9b430848a387ca 0x230e2eb85f5114f 0x155a368c6d103f1 0x21840ad48c79a56))) (q (q (w 0x2a142fa48cb8d66 0x237e28d8b8291bb 0x16442b285191401 0x23be66f858f139e) (w 0x18fe62485190c7d 0x1a1247fc23f0fa5 0x18fc467491b9152 0x249e46f85f68c7f)) (q (w 0x231a4aac2970bf1 0x5ca0eec1e503ba 0x30d42f8407380e6 0x10124b8ca19118f) (w 0x232c1074405983e 0x26162c2860c9197 0x28fa4c4c5190b21 0x11c45ef835101fa)))) (q (q (q (w 0x26662b38b24931b 0x23cc5058b2909b5 0x82c0ca499b8a36 0x266c2eb875d1286) (w 0x2caa4ceca19108a 0x17dc2f8856711be 0x146c51e48df8b16 0x1d1446f49a391be)) (q (w 0x26e643b87648e8b 0x10dc15e88b70eb6 0x14e1b5805300b6 0x17d42ea830713b2) (w 0x82411182590bde 0x8045f584d912a6 0x268c3a2883b0b1e 0x14a4ddc8df0a32))) (q (q (w 0xc1c4ec82e904b6 0x17d2029cbeb0baa 0x88c4dd80530bde 0x2fac26c89530412) (w 0x20ec004858f0402 0x237c28c89a30e8a 0x1c61ca807080a7 0x184c2ea830705da)) (q (w 0x17be00385190c1e 0x329c3e786930f6d 0x175447083069377 0x26ec02d860f0c26) (w 0x88c28c8437116e 0x254c46f80530bde 0x80441d8beb09b2 0x17be4d1858f0e8a)))))) (q (q (q (q (q (w 0x17541758071060d 0x1c2f7860f0c26 0x20ec46f851900a6 0x27ea029c9a30e8a) (w 0x17541838071872a 0x237c28c860f0c26 0x268c3a2883b00a6 0x3294098863280a7)) (q (w 0x107c477843d05d6 0x2a6c2ac85870886 0x146458f8c150c7e 0x9b4133819311be) (w 0x4c602985d70bea 0x19fc34380950f21 0x17d413686111536 0x348c09885190bae))) (q (q (w 0x1d6a029c8df00a6 0x233c3084131990e 0x161e1f281e88887 0x592029c99d00a5) (w 0xbd42f7c68f1122 0x14c1e382bf1876 0xf5c2b38c028c67 0x2a6c4c0463f832a)) (q (w 0x18fa3a2c3d71286 0x742319c0530c66 0x14c31989430baa 0x18fe3b987cc8c67) (w 0x1dce2eb826d0be9 0x305231fc6ff0c7d 0x21842eb863f0b0a 0x18fe1e381650dd2)))) (q (q (q (w 0x18fc052843d0159 0x17d420f82970522 0x1dcc3a284430c22 0x18cc2eb87571286) (w 0xa460298c3b07ae 0x11ec0ca85670c19 0x18442fa826d03a2 0xa44319c47b19a2)) (q (w 0x30242fc429180a6 0x182c30488dd0a36 0xb8c31e89948bf3 0x300a2fcc3c70bf2) (w 0x17e41eb8cd10b0a 0x17e62ac8c028b0b 0x18cc2c28cd11309 0x18260018aec8b0b))) (q (q (w 0x28ca029c58500a5 0x184a2c2c53d0726 0x159c4a98c770406 0x14e029875c8c17) (w 0x13c2319c47b02c9 0x10da31fca150686 0x1b240f446ff9216 0xeee1dd84328e8b)) (q (w 0x7e40af83af03d1 0xebe240814882bf 0x17c23b9c09b0295 0x115c2fb479189d6) (w 0x1c1c21b44578be2 0x237604086229077 0x51a46fc25f0c45 0x175c2b648e1879a))))) (q (q (q (q (w 0x70437e456d8326 0x23be35884348dfb 0x13d627a8b9b0785 0x1f041f2835903f1) (w 0x18124c0c7bd0f72 0x100c4d5460590ca 0x219659d84791382 0x23ae1de83c511d6)) (q (w 0x4bc21282b90b5d 0x8c4e08aff060e 0x219423688eb00de 0x1be1de839b078a) (w 0xafc61d89831171 0x22dc21b412f857a 0x21965ec822088db 0x27040cb812f08da))) (q (q (w 0x2edc59d8c6507ae 0x124036804717ea 0x16c1de806f0006 0x112434e406f878a) (w 0xff412c412f888a 0x7ec37e425987fe 0x22e6247899488db 0x10d2475c35112dd)) (q (w 0x25be18783118622 0x340fd82631261 0xbe403e80e7037e 0x1812006c0ef01d2) (w 0x16d430b407d858e 0x3a61ef814281cf 0x6fe2388c1308e9 0xbd2131c1770dd5)))) (q (q (q (w 0x20ec29a400d801a 0x1ff408687d287bf 0x185e11f843e8c0b 0x1d5a10dc2290435) (w 0x2c5a41dc86101de 0x14fa45fcc7b117e 0x1882101c6130406 0x57465f82af0582)) (q (w 0x10c4318892f076a 0x26761f88b04930b 0x268e02f80651309 0x6ec13e82a505e9) (w 0x233c5aa892c9357 0x339a4e2c3d71286 0x23c32b49cd86e6 0x195e3d38440811f))) (q (q (w 0x222a3d3c02f01ed 0x20920e6ccdf039a 0x1a414349d186e6 0x2ec3a98b6a93a7) (w 0xbdc44c8d068ea7 0x30dc5d081f29133 0x161a4eac157118a 0x19643fd4587861e)) (q (w 0x14a425f86f88cb3 0x1be6210840a8a53 0x274a169c2d305ed 0x226247ac74911ea) (w 0x1f8c3f487dd0452 0x1cd41bb84da9133 0x1f943da49e59802 0x21ca3f2c7d90f3e)))))))) (q (q (q (q (q (q (q (w 0x120431c485d90ba 0x21a602d886893db 0xcca4f8c2950bed 0xe4c1e143338006) (w 0x36d450d49f3878a 0x35f43d741b5836a 0x1e9e14a87a693f3 0x110a500c4971695)) (q (w 0x522221c3030baa 0xfc45ef45d58896 0x14544674a158606 0x173c1fb85ae9437) (w 0x16ae2e485aa9443 0x2e5a4bcc1eb12f1 0xe843ff4a23892e 0xdbe47c836e8fff))) (q (q (w 0x1c7a47cc8f91289 0xc339471f82aa 0x289e2b28612928b 0x3bc320868705ed) (w 0x2362f1808c9453 0xd123d3c0cd0f4d 0x178c09d434581a2 0x28f668781f28277)) (q (w 0x36a51fcad10c41 0x4fc05140db8896 0x18441d08bea827f 0x294e11286fc949f) (w 0x2218bc4e1062d 0xd5434c436f86de 0xc9c0018be686ab 0xf02270c1271802)))) (q (q (q (w 0x10ea52dc825173a 0x321c6344a618b46 0x11c0258b3a94cb 0x10d4324870294cf) (w 0x6160c285ae94d7 0x69a2bbc5cb0aed 0x154443a41a7802a 0x15c45194551858e)) (q (w 0x163c6ba858a90eb 0x16164a0855b0b0a 0x2db2539c3d91279 0x1f2253fc7b51b42) (w 0x2a063d287dd021a 0x18b63168db302b5 0x95620082550b61 0x2872541cc331005))) (q (q (w 0x360a4e3c41d138e 0x29d2549c175029e 0xd0c1ec4a958b0a 0x16362c685910aca) (w 0x1bd254bc64902b5 0x287237ac9471306 0x56a54fc41d041a 0x12043f4482d905a)) (q (w 0x1ebc03487e29547 0x2a8e55187dc954b 0x11e255ec30f0285 0x151242dc47710b6) (w 0x3712102c53d040a 0x8fc40e4ac186ea 0xac615882b3058e 0x20763df80bb0f55))))) (q (q (q (q (w 0x1f4a563c37915a5 0x282c1024ac9879a 0x28440164acb89aa 0xde44be4a118b9a) (w 0x25f640d83fd13ee 0xa54017813f01f1 0x130a017c7a7019a 0x2844102413f870e)) (q (w 0x2b3e4c181868987 0x5240a383cb1959 0x250c37889908293 0x289c18346f18636) (w 0x31bc3af4a279536 0x13b42b44ad18896 0x34414a8441087a 0x2b4e5f5876889db))) (q (q (w 0x9be07c826f01e5 0x1e3a56cc5c903a1 0x34042334ae1858a 0x2bae0f0864e95c7) (w 0x1b1a576cd490f79 0x22c44574aef82fa 0x9c445348b190ae 0x20a6162882884e3)) (q (w 0x59441f84490911 0x2be64c58010914f 0x198a580c5951625 0x8f2581c1df00c2) (w 0xe34297423d816a 0x15841014385870a 0x30441ce89ce8407 0xc1c4a18988871b)))) (q (q (q (w 0x16bc59b85f49313 0x250c59d85cb07ee 0x2a12589c37307ae 0x2a1620e88db15b2) (w 0x281217fc4d505fd 0x337251bc3f3146e 0x1b642c2449d893a 0x19fc343887c8b0b)) (q (w 0x26604c85f4963f 0x2a7c20e825105c9 0x13343e7425199e2 0x2fe43e042e58fa2) (w 0x2c9622584c89647 0xa1a594c1e110c5 0x19740f342878d62 0x2a1654f8a848cbb))) (q (q (w 0x2862ac80a114e9 0x1af629e86bd0a89 0x11c20e9c1d31981 0xff41ec8be90736) (w 0x12044284a759936 0xf9408681f89657 0x160e37f8582965b 0xe240ff8be306c1)) (q (w 0x1bfe111878883ff 0x96a527c5c9149d 0x2cce0028d2311b6 0x200c3da810d087d) (w 0x1f6221fc4c71b52 0x10fc3e68b3793d6 0x2cf61b489489677 0xb9c54989831675)))))) (q (q (q (q (q (w 0x2cfe11a8521031e 0x163c1118c3b1675 0x1d6a59dc235167e 0x163c1118c3b087e) (w 0x14a43e84b3f846a 0x260c21f87d30fb2 0x14840c782e71526 0xe6409b8b3b167e)) (q (w 0x8d41b383970726 0x4de2d984fb0602 0x260c21f85830fa5 0x11c41e389431876) (w 0x285c59e813713f6 0x17d42b484fb0b4a 0xc176824b0bee 0x3341478b33046a))) (q (q (w 0x4de18282e9052a 0x4dc12d826b0be9 0xa54066828f000a 0x2bbc3ab413785d2) (w 0x19246c287610eb6 0x11d402d8175086a 0xd3401783c301f2 0x172c183831f0692)) (q (w 0x17d42b4826b04b6 0xbb400281370bee 0xa54066828f1666 0xe6c038402f85d2) (w 0x1e9c0a280f880e3 0x33418384a9069a 0x17dc2fa8425052a 0xa3c599802f00e2)))) (q (q (q (w 0xbe14a80cd05d2 0x31d42fa8427060d 0x3340da89f301ee 0x6a40d78023052a) (w 0x76017801d0056 0x26ca011ccb51365 0x1f4c3d78bc71996 0x8c5e0402f8f02)) (q (w 0x2c5c16087b50f0e 0xa3402e800c8047 0x1dd42268c950f46 0x8a006c4310d22) (w 0x894017800d0522 0xd3c3c48867044e 0x18ec00e875f0016 0x10c434884350c92))) (q (q (w 0x362a006c2e90752 0xea4148402385da 0x1c60108936805f 0xbb400e80230019) (w 0x88c108400d8d86 0x1d0a00ec2f905ea 0x8a43904023921e 0x37606e8992819b)) (q (w 0x3de1bb8b5f0a81 0x4de184805b0ea5 0x5165fa843917dd 0xc1c1a18a611551) (w 0x23cc1838b450ade 0x143c1c68a491432 0x6d64f983068353 0x84600883271161))))) (q (q (q (q (w 0x44108894b1285 0x10f40c285f48423 0x61618383f30b96 0x32e41b486cd03e1) (w 0x146c493425b87aa 0x16b4200896684d7 0x1db2148c5c90b56 0xa4420e431f962e)) (q (w 0x6d619381b48523 0x6d20b1c8a502c5 0x10ea0daca3907e6 0x15dc21d43278f22) (w 0x13ac191434d860e 0x13ac12a43238876 0x1d7a191c43b0646 0xe4e05280bb0466))) (q (q (w 0x32c220ecbc71995 0x27346e64427878e 0x11f41e5869c887f 0x169c2298c370992) (w 0x1e2228dc4351122 0x20c0fc4521844e 0x10d436a810708ce 0x11ec425820e8a53)) (q (w 0x15a623c847506a2 0xd4436f863308e1 0x3f40ad88cb0c82 0xa9c12445698ad2) (w 0x15de1e688b88493 0x17e22d2c0811135 0x2cc0af46338efe 0x10bc126415f87ce)))) (q (q (q (w 0x18fa1f3c73f079a 0x114a217c20b0a1e 0x291c1a744538fda 0x1b3619f86fc8c77) (w 0xcf422882651159 0xbd438485e903f6 0x19fc3438157106a 0x18ce3198cde8e43)) (q (w 0xc745f0477f857e 0xd3c15383b48f23 0xc0c37847a788ce 0x109420f85ae8de3) (w 0x212e47783b08fdb 0x2d9a44dc54712c9 0x23dc3b448a58a8e 0x193c1788676915b))) (q (q (w 0x11f423f88d89173 0x23be52787689197 0xab247bc93f0ed1 0x243e11f870b0426) (w 0x249e24c849515bd 0x1da249bcbf10ed1 0x2bc3e1436386c6 0xc04641493f8f02)) (q (w 0x16c62d887689297 0x16c24b3c92f0559 0x16661ee84cb0b32 0x10d24d9c0111439) (w 0x2e043b44a49952e 0x44439e8a6c949f 0x1d2a530c67f0c96 0x1a4524474b8416))))))) (q (q (q (q (q (q (w 0x1f7436387c89493 0x203a536ca490fd2 0x41c0af4a9798be 0x1f4c50487ce82bf) (w 0x2ad42e984aa9413 0xdd457f84728ba7 0x23a6474876888e7 0x1da2577c4d51421)) (q (w 0x92c3b443fd87fa 0x93e12787688497 0x1da22e6c5cd0ed1 0x16b43b445d18ba2) (w 0x16be2d787688b5b 0x1da226ac4d50ed1 0x165426d487b90f6 0x16a62d4876889b7))) (q (q (w 0x102a2d1c5a30ed1 0x17243b4440b8b2a 0x173e2e787688b93 0x1da21f9c3f30ed1) (w 0xfec3b443f787ee 0x10262ca840887f7 0x1da2206c5950819 0x10043b444038806)) (q (w 0x172e2e587688803 0x1da2360c5950d81 0x16544b4498b9316 0x13662ca84d892d3) (w 0x1da24cbc595132d 0x17843b449a99352 0x287650e87688bc3 0x2a9a55acab50ed1)))) (q (q (q (w 0x2ae43b44aa78b2a 0x2ab655687689573 0x1da241cc8390ed1 0x28143b449a7934e) (w 0x28c65188768940b 0x2c42599cb7b0ed1 0x2d1c3b44b118b2a 0x2ade55b87689677)) (q (w 0x2bda45ac8b50ed1 0x16545734af78b2a 0x2c862ca8b2095cf 0x1da259fcb770ed1) (w 0x2e9c3b4412b8256 0x2c6658c87689683 0x1da25a2cbf30ed1 0x2f4c3b4402d805a))) (q (q (w 0x22ee45d8768968f 0x1da2464c5951191 0x261c3b448e791ce 0x2d2e6378768930f) (w 0x176a5a8cc6d0ed1 0x2fb43b445db8b2a 0x2aee55d876896ab 0x1da25adcc8f0ed1)) (q (w 0x2cc43b44b6397de 0x2d9664e87689663 0x1da25b3cc9b0ed1 0x32843b449a5934a) (w 0x2dbe64c876896db 0x1da246dc8db0ed1 0x32f43b44b7199e6 0x2dd6669876896e7))))) (q (q (q (q (w 0x4ea5bbcbb70ed1 0x16542ee413b8b2a 0x12ae25587688bbb 0x1da2129c2530ed1) (w 0x1b743b44b7b9bbe 0x1dc62ca87708dbb 0x288a3ffc5950ffd 0x16543cd4a238b2a)) (q (w 0x1ade2ca86b68f37 0x1da20b6c59502d9 0x279c3b440118022 0x206e40d876893cf) (w 0x1da25c0cd530ed1 0x16542ef4adf95be 0x10162ca84048bbf 0x1da22d5c5ab0ed1))) (q (q (w 0x2d0c3b448f391e6 0x25ce4b987689687 0x2802037c06f0ed1 0x28843b44a018b2a) (w 0x27962ca89e49443 0x1da237cc5950df1 0x165442d4b7996f2 0x2a7e54f876890b7)) (q (w 0x1da2597cb2f0ed1 0x2be43b4497d92fa 0x2b2e565876895f3 0x1da2508ca110ed1) (w 0x165415849c7938e 0x165656c87688563 0x1da2568cad10ed1 0x2c4c3b44ac7958e)))) (q (q (q (w 0x95612a876895b3 0x1da22a8c5510ed1 0x8443b444c38986 0xa4614887688423) (w 0x1da224ec49d0ed1 0xd343b442ff85fe 0x5160a28768869b 0x1da20dac1b50ed1)) (q (w 0x28dc3b44a85950a 0x1df63be8768946f 0x1da253aca750ed1 0x2643b441a98352) (w 0x94612887688133 0x1da2191c3230ed1 0x6143b447ed8fda 0x249e4938768830b))) (q (q (w 0x1da24d9c9b30ed1 0x356c3b4474b8e96 0x174e2e987689627 0x1f4a3b4caef0ed1) (w 0x13b42fb486f90de 0x319a14ac295068a 0x63c48c44ed899a 0x2bbe0268d049233)) (q (w 0x184c30885650bb1 0x10dc26685548bb3 0x2e0e22588008aab 0x2e1e3e885390f9d) (w 0x8ec67582650775 0x1e725c6c4310c62 0x13f4605438f871e 0x1f3c6bb87b69727)))))) (q (q (q (q (q (w 0xf4409e4b978fa2 0x1f4c39f87c8827b 0x2e6e11f83b487a3 0xeda5cec23f1105) (w 0x2b9a5d0c5af0b66 0x2e8e182836d092e 0x2e7e5cf88c502ad 0x42c0ad803b1145)) (q (w 0x30dc19b88cb0c32 0x2e7c05980b90992 0x2e9e21a86d50c92 0x26525d4c00f18ad) (w 0x81c1654baf8902 0x162a165ca9f15a6 0x36a54fcb6f16ce 0x2a7c3af876b0c7a))) (q (q (w 0x2ac4103860f0b66 0x233c24d847b0ace 0x2a7e15f834e81b7 0x2ac630989990c7a) (w 0x159c165856701b6 0x26541e3892081b7 0x18f42b3847b119e 0x159c55842cb8936)) (q (w 0xd3a165c2cb1243 0xbca558c78d0306 0x18c433c8691121e 0xb2c2ed82bf0862) (w 0xb7415f8ab101b6 0x36c16585db05c6 0xb2e171863c81b7 0x55c41a844b0bd5)))) (q (q (q (w 0xb8e02d869285bb 0x183c2d982dd0ebd 0xb76165876b0ace 0x11bc55781710785) (w 0x250c2918c3b0b16 0x183c00882110b9e 0xb2c2b385db0c26 0x1e32108c0db05ba)) (q (w 0x2a643af42dd8306 0x16cc1dd83dd07ca 0x2543ad823f0c1e 0x30ec175856715a6) (w 0x84406d82cb0ec2 0xb2e0c78c8a8423 0x202a2c5caaf0e1d 0x20022edc7d71652))) (q (q (w 0x1c2c3d1438f871e 0xb141a7470f993e 0x33b2558c78f0f92 0x159c37f834f057e) (w 0xea402942118422 0x17a441b82f48acf 0x2dbe1e38994906f 0x2ed638a8223030d)) (q (w 0x163c17a83c70bdd 0x2ede36f81648bdf 0x29225dcc6ff0b1d 0x1e82080c1770202) (w 0x5de3db87bd10ba 0x2fd2372c44b0dc9 0x243a0a6c003029a 0x60c3ca47a185e2))))) (q (q (q (q (w 0x24dc04889a497a7 0x162c1834091968a 0x135436c85591462 0x2cc42e4888e8b17) (w 0x11ec2f7488f8ab2 0x28c61f284c48bdf 0x15aa598c33f0d31 0xd4a2b5c6130ada)) (q (w 0x2e5450c4b458892 0xf9403b4b959a7a 0x1d163a2843480ef 0x2f56218869105e5) (w 0xeea548cb011521 0xf9436b889f0bfa 0x224c2ea43bb847e 0x140c2f44bd785ea))) (q (q (w 0x185623d861497b3 0x26525f0c44b0af1 0x1b4420413d827a 0x58e0b181649083) (w 0x217e378885f0e39 0x362c5f1c05b0519 0xf143ab80d1014a 0x1c0c08686d097cb)) (q (w 0xdd417487610eb6 0x1b461ee83510012 0x1c0e4f289c10369 0x3445f28d8b0da1) (w 0x29404987570d86 0x27961bd87d28da3 0x55c46287f503e5 0x294070800d0ebe)))) (q (q (q (w 0x314368809307ba 0x3161748a6a801b 0x136c4e083f7060d 0x13e44a6807113e6) (w 0x13c0a540e18042 0x30ec06246d1808a 0xf12062c0a50eae 0xf1c0b24be5808e)) (q (w 0x21a41e24945928a 0x11ec4a288698dd2 0x2941ba8be508ee 0x3406287571876) (w 0x3165458466801b 0x1d7c4a2c3dd0e89 0x2a2e21c8309014a 0x35dc3b2400d801a))) (q (q (w 0x17c25f2c7590ec6 0x55c3798be509f6 0xa4010894d12d2 0x25a6006809301ca) (w 0x1db43b386530ec9 0xfdc54289431306 0x1c41e3894d12d2 0x8401483c508d6)) (q (w 0x194e006809301ca 0x28f23fbc7f7103d 0x2943af84350d92 0x9c070865307ba) (w 0x3404980e50052 0x3941ed807081c3 0x101c1828303001a 0x5921edc09301c2))))))))) (q (q (q (q (q (q (q (q (w 0x19fc36f8653988a 0x1c41e38c3b12d3 0x101c21083db125a 0x24c07280e1137a) (w 0xa430443db801a 0xd440b146098042 0xa403883c5078e 0xf6c30440298042)) (q (w 0x101c182800d01ca 0x1d8a070c09301c2 0x260c02d87590d26 0x58e1f9800910be) (w 0x58a1edc4d517e9 0x10e406783db0126 0xf120b1c00d01c2 0x24c067816313ea))) (q (q (w 0x29aa0b1c0e10872 0x6521edc7571b16 0x8c414f81d5149a 0x182647b83db16da) (w 0x1d843b684810051 0x183a4facd8b0053 0x8c414f81d515f6 0x18241ed85a30a6e)) (q (w 0xf7405289f511e6 0x250c1e280270036 0x844f983070692 0x37c42b83f30872) (w 0x384049800d02c6 0x58e23d89948037 0x215c489892d0051 0x341ee80df1b16)))) (q (q (q (w 0x2a9c20f80930df2 0xa607084390036 0x31141bb886902c9 0x1d5c33983c70012) (w 0x24b4489867283ab 0xa40678c3b03aa 0x107c04986f9014a 0x38421c801b154e)) (q (w 0x59441d86e88037 0x63c488849b1b06 0x15044e0847b0362 0x12453384d908ee) (w 0x16c1b989cd008e 0x244d683c7129a 0x25341b980210e3a 0x29400d83fd07e2))) (q (q (w 0x38421c800d0126 0x1d5c0b180c48037 0xf1c00480cf1b16 0x24c0528afd077e) (w 0xa02014c0e10872 0x10c4062c6790342 0x7563b1875902c7 0x2940148003024e)) (q (w 0x3841fe84db001a 0x2940ea40298036 0xa41ba8bb11802 0xff4006801b09b6) (w 0xafc15e402981c2 0x6dc26d81268463 0x38400d800d004e 0xa7e02083c4836f))))) (q (q (q (q (w 0xa021a4c047094d 0x7521dfc759190a 0x29426d81b71802 0x6de00d80e1001a) (w 0x1140a882df0ca5 0xefc4588735078e 0xa3436f867900b6 0x294090867f0862)) (q (w 0x38421c87570052 0x7140d843bf801a 0x6d4381834b01f6 0x8c207dc8b10006) (w 0x49c4c18a290b52 0x62407d805b0092 0xd241f9885f0006 0x1d5c05283bf03aa))) (q (q (w 0x37c0708439036e 0x3ee049800d0006 0x2c4c0d8885509ed 0x28c0c881d51162) (w 0x28e1f9885f0006 0xa7a093c2bf159d 0x49c0a7805500b2 0x28c09083f310be)) (q (w 0x10e405280fb01d6 0xc06f80e1036e 0xaf202ac093001a 0x1cd40a680510b52) (w 0xe6c25082df03aa 0x2f8c09083f30786 0xdac1cd83bc80b3 0x29402a80590946)))) (q (q (q (w 0x6dc1f987570052 0x29ac00680e10872 0x30ec3ab8029014a 0x240108724801b) (w 0x34014801b0872 0x1982006c09301c2 0x1b14402401b86ea 0xa6176800c8043)) (q (w 0x34740a388950dbd 0x1561ee83c7012a 0x8202cc46b1379 0x1fd403881f3078e) (w 0xf74052875f01c6 0x1dba010c0290126 0xafc537848302a2 0x1b7c17a814702ca))) (q (q (w 0x13c022867f0d0e 0x108c20f83f10702 0x21641e3894307aa 0x8421c80d90126) (w 0x25dc4ca4021801a 0x13c022826d02a2 0x1ea40e883810536 0x108c210841f07e2)) (q (w 0x21641e3894307aa 0xea406c843900a6 0x84014800d0126 0x38c02a80708043) (w 0x29401080458ebe 0x112010c0290126 0x24a40148093014a 0x86006802106ee)))))) (q (q (q (q (q (w 0x20aa022c37b0f85 0xd9c20340218042 0x24c472404f860a 0x1c61c787d680ab) (w 0x34010837712d9 0x37e11a85ac8147 0x1b540f9844b00e1 0x2902038c4350d92)) (q (w 0x25dc26b84eb16de 0x1c454285f10132 0x1084175816b0da2 0x103420383810846) (w 0xa43af83dd014a 0x84065804f00b2 0x1540518093001a 0x8600680210192))) (q (q (w 0x340b781710cc1 0x24c42083c48053 0x8600680211516 0x252027c1e10cc5) (w 0x2afc00680210192 0x16604a802080ab 0x5d41e286d10c79 0xc243a2407180da)) (q (w 0x101c4de842300e2 0x15404983dd014a 0x3402c80cb0ebe 0xdd4014400d8042) (w 0x10ec006c055001a 0xa620580108043 0x17a42f685b50fed 0xc1424c802880ab)))) (q (q (q (w 0x16658585848053 0xfba038c919120d 0x1d14208808714b2 0xdc032830f12de) (w 0x2a12043c28d08ce 0x34119409388f6 0x88c3bf40999472 0x25f2051c2f905ea)) (q (w 0x1b645a88307084a 0x12c2064c4d5155a 0x55a070c43d014a 0x6b445640e38de6) (w 0x3ee26a843e81d7 0x38623d83c701c1 0x2dc44a9892b19bd 0x301a090c4d513be))) (q (q (w 0xfec5bc414d858a 0x644125888c82d7 0x6ac12b416f89aa 0x13544b9816f040a) (w 0x5c63a9875882df 0x6ae02f810b02b5 0x16820d6c0111509 0x184a0dac4e307da)) (q (w 0x65c15f8cd5119e 0x1bf20dbc21f05ee 0x7162f685eb0b72 0x27bc1b98b5d1961) (w 0x8c61e4816483ab 0xa6e11282270c51 0xa7e18383f112b5 0x30da16fc9e30941))))) (q (q (q (q (w 0x248c21e434988b2 0xe3e33c8c9e8697 0xb5424182f10279 0x20ca09ec22b045a) (w 0x89c54e40d581aa 0x261a0fec1fd0452 0x182c61243bf89aa 0x9541298c5b0602)) (q (w 0xda41b889b30012 0x2694582855f156e 0xda656d84d51572 0x1c2008a371569) (w 0x2c5c3e943db89aa 0x14940b743ed9032 0x6446bf416f84ae 0xc041cb816f130e))) (q (q (w 0x13545b183f3160a 0x2c120b7cadb07b6 0x36b40b743ef8efa 0x13542ad8009072e) (w 0x5be56d83db07de 0x1bd44a386bd0c09 0xb9c5498d151306 0x18b21cbc75709aa)) (q (w 0x1a411083fb90d6 0x2a4c57787f31132 0x65c2d989a104ee 0x6441258c530b5a) (w 0x5bc1768757072e 0x2d840218af90ab6 0x7b40f78ab7073a 0xf6c004804d00a2)))) (q (q (q (w 0x25040eb830515b6 0x2b2a021c4d507de 0x13541f783711422 0x2122021c3690086) (w 0x25cc12781b1031e 0x95412983230b62 0x2b6c02180090802 0x269426a83ef1282)) (q (w 0x1461bd87e28087 0x5be03380610c31 0x6c6524803d197d 0x1f4c0d882eb0f5d) (w 0x2f040b78221054a 0x9f43c4808104be 0xdec3e1817b0502 0x22dc0ab862b00a2))) (q (q (w 0x8ca0d8c34f086e 0x18a20f6c75f014a 0xe3a125c51b0a42 0xa342188789042e) (w 0x4c543424f8176 0x1d142248037020e 0xf945cf828d08ce 0x138c19c85e684a7)) (q (w 0x2c841ec42778a02 0x28605082748647 0xda62e985d10955 0x51a1b8c0e309c9) (w 0x32fc465438f8896 0x30dc32483cb0356 0x212a1cbc4350992 0xe7625f88cb0672))))))) (q (q (q (q (q (q (w 0xf66224844506a5 0x22b2050c0a11529 0x9e56d8027065a 0xf6e4fc886f069d) (w 0x26b21f7c7010a11 0x19da09bcc4d026e 0x10dc45b893519fe 0x1036063843c8803)) (q (w 0x10466c488a90299 0x5cc02d87a1109d 0x4bc256443b82ea 0x34c021446b8c4e) (w 0x12865e3824a8933 0x319a251c2c71031 0xa020a9c35902a6 0x1f0c0bd84310cf2))) (q (q (w 0x12c609c8a64894f 0x20aa25fc1550e31 0x36e417681231b06 0x13ae1fb8375008e) (w 0x19f40a1844b1229 0x1d7c0ab8433118a 0x2f744e5831d1582 0x11dc17682e916ee)) (q (w 0x250c5af83dd1316 0x11e41fb871d0612 0xaa410e44f786ea 0x35a28dc2f70553) (w 0x149600182231312 0x1a44466851b02b5 0x161621a84310c92 0xba43ab85250eb6)))) (q (q (q (w 0x16c27b87511876 0x262c17689430cc2 0x20ac1ba847907ee 0x209227bc2ed1876) (w 0x149627b804706ea 0x1f4c3ec82db0fa1 0x6fc1cd89d885b7 0xba427582ed000e)) (q (w 0x318a2d4c4f70246 0x269c3f684d70516 0x149402385a9060e 0x13ac0038123037e) (w 0x16a617682e909ee 0xabc33d86871945 0x360c07e876705b6 0x2ddc4ad87f308f6))) (q (q (w 0x10942d78235009a 0x16a41e0839b060e 0x6fc2928375008e 0xbb417480070246) (w 0xd2026c4f709d6 0x8d40268a19164a 0xe6c18384250b5e 0x1cd41e0875f078e)) (q (w 0x360c292895b0b52 0x48c02384eb037e 0x1c17482ed09ee 0x2514239403586ea) (w 0x1d5400c80150ebe 0x3fc3128c0115ae 0x24d43ab8bc9032e 0xcc02d806d10ee))))) (q (q (q (q (w 0x3f43308431119a 0x18d4575823b0486 0x136c3b68765058e 0x5b43ad8375006a) (w 0x216a026c0350132 0xdd400384290666 0x2ed41a541bf806a 0x29456084770fe6)) (q (w 0x19243ab8c3b01de 0x16c023806d086a 0x1340df875f1322 0x1a944ca42db86ea) (w 0xfc4239863d07e2 0x26441e083c71286 0xdd402681bf0ebe 0x1d52026c2e905b6))) (q (q (w 0x151c3b6875b094a 0x27643608d83078e 0x2640b6885b0246 0x1344e682ed09b2) (w 0x2b3c01a8375000e 0x1341768d82809b 0x3fc327404d8fe6 0xb6e5d28472837f)) (q (w 0xc6c1a5c87f0779 0xdd416d800d1582 0xd41ba800710b6 0x16c43242db8246) (w 0xba416d804c88e7 0x343ed8440809b 0x5b40968a2b142a 0x5b6026803506ea)))) (q (q (q (w 0x3446787db0695 0x216c23c8477142a 0x13401a8375000e 0x23245d288ce85b7) (w 0x250c0938c028697 0x360c4ec882514b6 0xdd41a5847107e2 0x48c02682ed006a)) (q (w 0x1322093c2db008e 0xc40c480f91862 0x10fc4cf85891b06 0x2eac136828f09de) (w 0x1844303819104d2 0x48c17680030c1a 0x2b9c210875f1402 0x11c40068333078a))) (q (q (w 0xd40b68127009a 0xf1c16d804706ea 0x233a018c2db13b2 0xb6c0238031104a) (w 0x3d2018c04d06ea 0xd621187ef039e 0x1364098b170fa1 0x3d600d806d1875)) (q (w 0x11dc23d8b6f0779 0x2022093c0f506ea 0x1a444c182d3190a 0x6c02d8431119a) (w 0x1c520b6c03101ea 0x10c446689bb0446 0x81c12c82bc839f 0x1c54135822f0326)))))) (q (q (q (q (q (w 0xe840b681cf0a46 0x1f6c18d8ac1060e 0x13644e681270772 0x16c01884770132) (w 0xdd44c5801b0092 0x3214239404987e2 0x25fc04c8431119a 0xc41ba80491456)) (q (w 0x30c437140498036 0xd1c4798af1015a 0x1d7c07a8bdd123e 0x1b4018800301ca) (w 0x124003885b0036 0x126c4678479083e 0xb62056c37508ee 0x260c02d80bb190a))) (q (q (w 0x1bc3ab80e58eb2 0x126c0c480ad0e3a 0x1d7c07a801b00da 0x124003885b0062) (w 0xdd423c8477083e 0x1d4c4688c36815b 0x1c743a8830916fe 0x6c02d80e51286)) (q (w 0xf74024875f01ea 0x2b423b841f08f6 0x2b6018837508f2 0x5c2072c0bb0519) (w 0x16c056806f0612 0xc43af80f50036 0xf74024800710b6 0x1d5c1ba847908ee)))) (q (q (q (w 0x2eda037c01b00da 0x4dc5b583c70c82 0x1d5c3af8759015b 0xf7423b847b00de) (w 0x1b407a804908f2 0xdd4018801b00b6 0x360c07087568037 0x318c26c881b07fa)) (q (w 0x3f41ba89cd185a 0x6c09480470246 0x321429c87628093 0x186c18480910eca) (w 0xc41ba8003078a 0x135c00d812d008e 0x48c6c140498092 0x1d5a036c01b0252))) (q (q (w 0x2b8a037c01b0252 0x12439a875f01fa 0xc400d804706ea 0x2200dc06f00da) (w 0x1a62018c01b1b82 0x20fc2348449088a 0x1b7c21b86af132a 0xeb40c040478cfe)) (q (w 0x1b62a385808093 0x1e241e5826508d9 0x2c941db8709196e 0xff423a406f82fa) (w 0x38e0718c0a81c3 0xf542ad80f704b5 0x17ac2cb827e81eb 0x48e1ae8b8e81ef))))) (q (q (q (q (w 0x155429884df0831 0xb0431481fd0e5a 0x49e21b8707058e 0x105c61086030aad) (w 0x17042f483b709be 0x18640cd870d11b2 0x1cf431a8aeb010a 0x21621b87070cfe)) (q (w 0x4de156803d055d 0x26120b6c5c705ed 0x1a1c33c81e51356 0x19fc218861710ba) (w 0x2d8a0b8c80f0f12 0x5f43d1418989aa 0x81e0be87b4839f 0x26e061809b01e5))) (q (q (w 0x189a061c4810979 0x4bc05c80b30216 0x1324146815b08fe 0x96621a8649132a) (w 0xf940af83d9089d 0x1b24324830f0e9e 0x10d20afc4350daa 0x238a12dc30f050e)) (q (w 0x23fc3e140d381a6 0x258c44482f484db 0xa1e37e85e884ff 0xab61708a9b0bb1) (w 0x265215ec47b0e35 0x1ac41e4820f070e 0x1941f142d3886a 0x225c12642db82b6)))) (q (q (q (w 0x18644654097812e 0x83c009833905ef 0x6ac08384611042 0x32fc24683968667) (w 0xce621a86490356 0x193c0ec81df125d 0x7662188631055e 0x2eca0efc4d51119)) (q (w 0x1fbc205434b819e 0x96012887086eb 0x110400f837513ed 0x5cc31e811b000a) (w 0xdd60ba80d9004a 0x276142809d04ad 0x345454b83b10971 0x289c61e85471306))) (q (q (w 0x1dac4c385e90c26 0xa16183863d0eba 0xe863b08c450221 0x16cc2d1828511de) (w 0x1c5c21a86b1060e 0xa161ee867f0e62 0x50414286110741 0x27dc1ee826f01e6)) (q (w 0xc24196801f013a 0x18f407e800502ea 0x1104574877d0022 0xbb431e811b06ea) (w 0x945d9817305d6 0x30ec04a817501b2 0x30ec0698009003f 0xa7448e8070804b)))))))) (q (q (q (q (q (q (q (w 0x136407c8d1512a2 0xc241908347049a 0x10d455989970d62 0x1d740b48b5708de) (w 0x10f402d804b07e2 0x32c17689a502e6 0x9404a81750036 0x30ec45e863d1876)) (q (w 0x45c3b94025803e 0x19e4318843a80e3 0x4644f4409d8862 0x1a4c04c876281a7) (w 0x16440e9809a81b3 0x36411189831286 0x45c0b9890300b6 0x34c17687590012))) (q (q (w 0x254065801f02ea 0x5d408b80728137 0x32c00f8009003e 0xa454c4073812a) (w 0x11041908a9b05be 0x4403980070f36 0x254065801f0136 0x10d435880968053)) (q (w 0x157c2b284410612 0x16c3ae820d05ce 0x1040a5814f04e6 0xa404a80cb02e6) (w 0x5d40398119004a 0x1ac432b40978c7a 0xf1c02d875d086a 0x1040258097074e)))) (q (q (q (w 0x32c0ba811902e6 0x18f40148073012a 0x16444c1404b804a 0xc843b186930446) (w 0xc1c559887f08de 0x1040a5809f0096 0xbb40b9875900b6 0x32c0ba80730232)) (q (w 0x9431e8029012a 0xc6c01a83068083 0x7c0ba8ab3087a 0x163c4c140358196) (w 0xb8c1e0404b8446 0xe7c45787630096 0x240388399074a 0x34c1768759006a))) (q (q (w 0x25406580290082 0x9400f81750c7a 0x172c2d7401f9876 0x31c527402587e6) (w 0xd656380088053 0x128200fca25003d 0xd3a020c67f0d0e 0x2bcc088404b858e)) (q (w 0x33c4c9407188ce 0x1d042d3833880e7 0x1c2204bc67f0dbe 0x2b7a04dc4c914c6) (w 0x9841da40c78606 0x33e34d872b0b8a 0xd82069c10708cd 0xfc1ef40d985f6))))) (q (q (q (q (w 0x286c47940f3807a 0x132c51640f9950a 0x21e04387f88223 0x1a0414182350b31) (w 0xaf461b41178342 0x5061e38a568233 0x1220a5c4d50141 0x132421a828d0d92)) (q (w 0x231407b81f28093 0x228207bc8350c56 0x18620a7cc4b174e 0x325c26441d383ca) (w 0xa3401b8013186e 0x10d436481f308ce 0x7ce1fb8b788027 0x10d436480130301))) (q (q (w 0x1f3406187d88027 0x28c434b88ca8187 0x132436484ad066e 0x118a106c435186e) (w 0x11a424383cb12f6 0x30dc26488c50d5e 0xc42126c157086e 0x1862009c01314d2)) (q (w 0xfc12d426f896e 0x2af41fa805f02b6 0x231435784690796 0x30dc26480b910c2) (w 0x25bc2188157086e 0xf943e64273861e 0x3f44164285847e 0x1114224813e853b)))) (q (q (q (w 0x28d418784b3079a 0xb7e225814e827f 0x1e8c3e48c5504e5 0x290c09742e38ebe) (w 0x83610682530d56 0x94e05d82730f71 0xb9e3ef873f100d 0x232c05980b904dd)) (q (w 0x1ecc40883e50c72 0x112c62a8b831062 0x1ff2137c75f0892 0x94c173414f829e) (w 0x2e143ec42538026 0x260217dc8030f8e 0xc0419743118d0a 0x17441708c188643))) (q (q (w 0x92612f8248865b 0x582197cbbf1781 0xce20b0c9950756 0x169c3eb87b713c2) (w 0xe7219cc4351122 0x20441a3c397197e 0x10d432481ab0f8a 0xa1e168828686c3)) (q (w 0x14242db82c1106d 0x1864380869d1782 0xdd611380150c4e 0x18941b2801713a5) (w 0x8841558cd70d52 0xd64294861886cb 0x19240d587c111b2 0x11f44f08097086a)))))) (q (q (q (q (q (w 0x22442d3816106c2 0x19240ad806508ce 0x19246a74361886a 0x55461d4399886a) (w 0x43452443998732 0x207c16389628743 0xe643b043a58f8a 0x1f244a3885c8733)) (q (w 0x19fc34343a782aa 0x2cc69488a2875b 0x18c119875f113e 0x217436a80a500ba) (w 0x1d6c08684350e82 0xe9e1cc83a70a4e 0xec666c8bc90f11 0x18c450f82430476))) (q (q (w 0x1f243f0843110ba 0x8343af423b8732 0x2174052805d0466 0x1d6c08684dd0e82) (w 0x8361d3823b0732 0xb0c0dd81e51309 0x1e2430b870b016e 0x1ee43a0885d04fe)) (q (w 0x5543e48a810fc2 0x1d7a0f2c4310cf2 0x2c5c3f442338132 0x1f6213fc7c90477) (w 0xee63eb83a78766 0x17721ccc3990eb9 0x2aa454d8611055a 0xf66363876c877b)))) (q (q (q (w 0xa2e1f9828b0db9 0x13541eb89610bf1 0x11ec31c41218242 0x297452043e38ebe) (w 0x120c38d879c87e7 0xf041a881f9085a 0x1d0431c805b11e2 0x1d7c086885d0866)) (q (w 0xe643ad809907c6 0xafc648893883f3 0x29741118307093a 0xab44cc8195127a) (w 0xf8c1f9831d03f2 0x4843ad8099021a 0x1d920fcc20d0732 0xf8c30882bf15d6))) (q (q (w 0x4340fc89430b9e 0xe64090875b0132 0x5541774121841a 0xeba090c12103f3) (w 0xf643ad420d98aa 0x2ec3a041218242 0x24d21ccc75f0eb2 0x13e41e1819700b6)) (q (w 0x4860908760875f 0x35741c7833f0389 0x4820e2c8011706 0xe5a090c1551876) (w 0x315204bc09708aa 0x112c11943978132 0x486090882a8467 0x2e6a1ecc5790fad))))) (q (q (q (q (w 0x5f409043e38176 0x25e04b87408243 0x424082837506c9 0x233414684350d62) (w 0x292411282270862 0x1dac1b2c9e105a6 0x1d6c4a385850eba 0x19fc21986df0e46)) (q (w 0x149c22e84dd02aa 0x122c0b243f38242 0x123c317441f8792 0x108e3ec878d0fe6) (w 0x19fc36f83650fd1 0x18bc2a9860086cb 0xd9416385b5177e 0x1a4428d8227044a))) (q (q (w 0x19fc39e8431119a 0x32d419784c686cb 0xcbe03480630fd2 0xd96218869106ca) (w 0x652216c49b0ea9 0x1c8c1b24449855a 0xa1a1b2ca490866 0xd3c3988455059e)) (q (w 0x1f642da867f0772 0xdec1f942878fae 0x205c337881e87e7 0xd4435981b2889f) (w 0x118611486bd0e72 0x1dac037c44b00dd 0x3243af857309ba 0x4ba064c3f30242)))) (q (q (q (w 0x19436f8bbd083e 0xa34024867f08ce 0x205c1e684608093 0x2ae456f446180d2) (w 0x112c39f806e88d3 0x11a4236c75f00df 0x48426a84dd13b6 0xff45aa8ab488d3)) (q (w 0x1184234846d09aa 0xfcc26a812109ba 0x8b44d140c98192 0x11863c4828d0456) (w 0x1fa4234c2c7196d 0x1443e481210b16 0x1b3a064c3f30192 0x6c1b98559138a))) (q (q (w 0x2e4427d857c87e7 0x11b653e8031078e 0x11ec57f87f30e65 0x1db2236c5b508da) (w 0x1d7c225846d07e6 0xdcc3c8809907e6 0x11b606481210ed6 0xa7602d83c70539)) (q (w 0x1ada239c37b102d 0x11b4415429d853a 0x271448d83a488db 0x2bfc5ab8a7d01fa) (w 0x1d7c05d84110f3a 0x1f5c3e28099047e 0x4841b9879108da 0x191454743a58192))))))) (q (q (q (q (q (w 0x1d7c05d80f70dc6 0xdcc1cb87b70132 0x27144678a7c81ef 0x8fc07e89dc8823) (w 0xb1c3f987c716ae 0xa7423b447f97ae 0x112c23d8a7d0062 0x264208875f08fe)) (q (w 0xdcc3c8846d01ee 0x20ac1d280c90242 0xc609080c901f6 0x622064ca490eb9) (w 0x13544d483f705fe 0xc60be803081ef 0x30dc4678aa918a9 0x11ec26d87d70846))) (q (q (w 0x61c0348ae081f7 0x18fc2c882230b0a 0x136c4678aa90a22 0x1fa403487e4853b) (w 0x192431889150c5e 0xbfe0aa84350862 0x48407d829d0fe6 0x1f4a07dc47b0062)) (q (w 0x25aa14ec7c91a4a 0xe960aa8a490966 0x1b7c1d28ae1196d 0x11ec07d829d0cfe) (w 0xa762ea87d681f7 0x1f9c40880691269 0x1b7c466829d0baa 0x1d7c0cb867f0862)))) (q (q (q (w 0xc426d8aa915ae 0x9fc25983ec853b 0xa7433f86870dbe 0x48407d849b15fe) (w 0x28fa07dc17d08f6 0x6bc0048227044a 0x2cc05c828f030e 0x9c43c182bf014a)) (q (w 0x181c30884bf04ba 0xfc41fc84210ebe 0x2b0c57b425d8242 0x48451189c304ba) (w 0xdd212ec03109b6 0x424082893505a6 0xd94524806913c2 0x19fc36f84dd1b2e))) (q (q (w 0x245425f8431119a 0x10c417f81870c62 0x5543ad825d0fe6 0x3ec018812108ba) (w 0x2aa457b425d8ae6 0x288c4cc84490606 0x6ec0d3427189b6 0x24d4084810510ee)) (q (w 0xd9452480690976 0x10c4466827909ba 0x100400a828c834f 0x2f04121832f196a) (w 0x131c5df84ff0c9e 0x1f843f481e1058e 0x1dac33f8687034e 0x974138857308ba))))) (q (q (q (q (w 0x48407d84db13be 0x4bc0a441a78062 0x69e0d3875a84bb 0x1f143ce823f0299) (w 0x248c4e1414d8fae 0x1fcc1a742719446 0x136c5548270851f 0x1d7c225871a84e3)) (q (w 0x4840a6828f04e2 0x69c218863101f6 0xb1c31a429d8062 0x1f5c3e2881f047e) (w 0xc433f8687009a 0xa1c3c441a7834e 0x4240828374850f 0x12ec49a8a4905a6))) (q (q (w 0x19fc36f89e100d2 0xa1c3c48431119a 0x9c413f804d034e 0x15cc07d812109ba) (w 0x136018867f0d0e 0x61c0ca822314e5 0x10841568611057e 0x26644e18af70606)) (q (w 0x1bc0d342719446 0x1343af827104fe 0x137433f8687053a 0x13607d80310242) (w 0x8a443c865f0439 0x1f9c40b80f100d2 0x203c1ba893481f7 0xb4c08481050452)))) (q (q (q (w 0x292425d89e10b0a 0x10c446684dd00d2 0x2794028867f0dbe 0x136026803101f6) (w 0x1d6207dc48714ed 0x30ec02641a787c6 0x11440a4404d82aa 0x52620f89e10d3a)) (q (w 0x30dc23d871b074d 0x354004421d872e 0x29da06aca170036 0x121c2f38601067e) (w 0x204c16385b5098e 0xe2c33f873d0e62 0x1bac598805484e3 0x50c1f0838b162e))) (q (w 0xaf413883af0612 0x112c59285d5078e 0x2334348857308ba 0x19fc39886df0862) (w 0x1dac10e84350d92 0x136c02680d50ebe 0x2ac1210062 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,14161666199),(8,995415378846400626),(9,69520835398016671355764758),(13,14698537099),(14,11806979151805337927712),(15,1761313),(16,118211393142935),(17,8707921659766699933834),(18,1121514519010885746),(19,1058472920454586482),(20,118207768846450),(22,9187577556224219463794),(23,1139547611097325726),(24,1117021915707818015),(26,71032472544623990144024690),(32,3357663238224246734873),(33,1058472920454709362),(34,131953609588768),(35,2515241646356966912511774696923164),(36,37782141952242795474575382),(37,8389091360),(38,9150625505336041037855),(39,481941788937347086),(40,131955220398112),(41,139104932995150),(42,614091105789413929955277144095),(43,72845898136035275971076235),(44,1085496717980836020),(53,2877827193384122531846),(54,1657454962584191024),(55,4464571480833760952351),(56,7932514332890752081946),(57,968389382498361479),(58,8486497689285240144072),(59,12618090910408098897945),(61,136350046027809),(62,68726725247035),(66,34346637824825010574787089186152118293740663160838),(67,4665493985154719288114523450630166),(69,544757697290793403921059741836),(70,126456119214201),(71,120960977133715),(72,8338914727845095194738),(73,139104931954781),(74,1245217),(75,36573363706580757519794207),(76,15503909071),(77,1085464275340427296),(78,393711481671347259150445060114),(80,9335137998015014060238),(81,1441290985154633760),(86,319901816720906869024092501516591881773070),(96,25993897478173524536410118),(97,5111707018196643132216373019934742),(98,238051180077078),(99,8523382168583398826098),(100,113251845398554),(102,508963938403745824),(103,307044495029234029039093997590),(105,409845160357314579),(107,136354878382214),(108,12175256455500754657290),(109,1139543211574140983),(110,968389382498607239),(111,134155586125875),(112,990912328974418034),(113,517972787999858726),(114,391843406298734606),(115,563016481593196636),(116,6936809416135599331503817682403334),(117,8671010155020405497970),(118,1288047087694594070),(119,1288047087694561294),(120,1117021362931564587),(121,58830448975883),(122,1085496716705767610),(123,71032915284526946693070962),(124,1139547610426335346),(125,309518863766161919103247908913),(128,50033080918045),(129,2029313002488157388822),(135,1824007880823758854),(136,1612416774937829446),(137,17530531315172179787726854),(138,27202970889757340920266758),(139,886458763679773548575596142614),(140,139096341807136),(142,83566574952471),(144,1117019715812147231),(145,13355924648407215857675),(147,4192704811769860604822781497773401088194838567),(149,986399381619105906),(151,224306345467980),(152,981886983817388059),(153,76473708761182573486997692),(154,569517102317950776764293971982),(155,1414163272303001611),(157,9298240003512141242456),(158,307043285254864178772003160113),(159,58492806419150407278839490919334010912),(160,8892393559566423040032),(161,1540279456911474758),(162,4685796232327918672635962653196402),(163,193519952724000),(164,15054128499943426088992),(165,76473450479741743960539250),(166,777501304935043455967577399327),(167,594277109557407117737413836831),(169,7383693401798483610300884095459404),(171,420),(173,1288047087694594062),(175,34760417753075173088813062),(176,104575478007445985117290511),(177,6912663574),(178,193520221159456),(179,193520221225040),(180,1139531115805270173),(181,1121520566324584562),(182,34758831188952051725107226),(183,213860313350159),(184,2676407947229037069992783406548617997326696454),(187,65893320177534707198853134),(188,2914833282518483197974),(189,1080990366620844071),(191,1080977170870444062),(192,1540279456911376406),(194,9187446934790850691186),(195,4026925088),(196,71032915243979706371031154),(198,222104838832168),(205,3800263490556664102922),(211,819718359938981919),(212,9187564043225575850098),(213,10551947481160811274251),(214,9335174017465445892210),(216,1080990368232030240),(217,1504264403250921486),(218,7505377983404543734616880419979314),(219,53175245745567444087558169692410740750),(222,891425031574052344718489616454),(223,270248416054075421),(226,4193019256106871551351322313003430941183803424),(230,1139543212648169641),(231,102265185058849),(232,16712106153),(233,14352048806944638648326),(234,76171182131347190535807111),(236,2213875031462415384582),(237,3947837442596651810822),(238,2515296122368783587787465577086982),(239,8671014676762847412338),(242,38884340952089903297910337349481660447),(244,1540278906820018198),(246,127007485247511),(249,1121520566727778418),(252,12483739679),(254,558506282278354993),(255,269898132273184108093777444874),(257,1139539913509404845),(258,1058470170803470504),(259,138549069316129),(261,1121528813870252205),(262,871584748953768022341778358304),(263,1504246261309063182),(264,139104395567159),(269,166033839439910),(280,1585317651671523360),(281,127007485534297),(285,11807051227535143034912),(286,11437373171306787553299),(291,92487031332919954129707026),(292,4206132396422405898246),(293,3357663234375956037657),(294,309519467528014383525246058528),(295,47832447057951),(296,76473745587108477003858034),(297,39881505337842624211369948195810705439),(298,1017931725836279922),(300,3357699278565332475918),(301,463918595677175822),(302,123323420671517854823710752),(305,175925820121117),(309,136905372598441),(310,8855274924974552252467),(311,470998320750045147714119804112780873375776),(313,34760417739564374206709791),(314,1139543212648267957),(315,113652235457531251960594505),(322,65893319875754501448589363),(324,136904768807138),(325,1139528917520408690),(326,17594266599438),(327,138550948626464),(328,626472923849592661209804882034),(330,1121528263040491673),(333,27447951409),(335,9335038907826619105480),(336,3449203),(340,11142108172536653242382),(344,94909974516707936260407322),(356,11585118260682304167978),(357,9187564043226314096813),(361,43435876941838),(362,37478951172067865624117276),(363,9187519004478375624876),(364,1771058585456223633422),(365,57494911871598273567982749339076517914),(366,102265050841121),(367,4464630029828476895263),(369,5030567482308971018477367550492704),(370,8634112156672665083962),(371,8855473096551423475744),(379,3431504264859693957126),(381,5801393134317497750423480742182943),(392,470998320466051795553780915749505871372314),(395,98531328466168114862940166),(396,30830781564451929039388678),(399,175938772361248),(400,963883583713894534),(401,9298280524369620467827),(403,9187577554025263587538),(406,9335137998011993661554),(409,55501069823451235724832934148880719899),(412,5030498150409710882304481927880727),(418,9187559539076192723097),(419,2170448111944013045605520730415114),(420,66526627758105),(421,118211392774279),(422,75264155635162102235725938),(423,491552),(425,27506161805062804009533446),(426,2515283738132060302267488045432860),(427,216190376380383246),(432,57494141434690264985368466779124523034),(433,126035128894303908177338399),(436,9150643533480057020530),(439,8634067138824708964486),(440,57181517660198),(445,925728),(450,1630361895557537869),(454,1121528813870227632),(455,1585333595127021600),(456,37480722275694266527842348),(457,1040445317067300887),(459,9150625505885796638778),(460,7896026168711608270879),(462,14315155337492139024463),(464,409871000759697439),(465,2029367045683685801998),(470,321),(472,234204774889832463),(473,68727597850712),(474,3691397142),(475,8121122904),(476,9298276008119501520954),(477,37783175023969513712836634),(478,42041866001036592835380773137134305395),(479,76171477279255116050219122),(487,921139219441970303187357696050),(488,8855364999164310536224),(492,9150422792218941538336),(493,1080966175754780784),(495,58830449360938),(499,100949475293838794884833294),(501,14295900366),(503,15053047625036465766440),(505,9335137998014544208058),(506,34759827421229969580310534),(509,91584174453979592094113806),(510,120410953375858),(513,120410684416114),(514,69521278363136448215449715),(516,963886882650996851),(517,981901281160478835),(518,118211594100883),(520,9335137998014544208072),(524,113652751979878864227467316),(526,792299458421976331781568421894),(527,1585335793613381664),(531,1058466322847948881),(534,139103053766684),(535,75264524642109967228846253),(536,432),(537,416),(538,428),(539,424),(541,589421237993840665280265473181736889491474),(543,1058470171944542394),(545,1139547609620979900),(547,1824024375511933004),(550,963872585039945786),(551,9298276037806650777632),(553,26901403531150036876476422),(555,1121523862779265176),(557,36271058496239748084465688),(560,34155069255419537026965526),(561,846853145309220565352855535686),(562,15089684367317892415494),(563,17594266632214),(564,8389091359),(565,6936868838164179394466881720107014),(567,128107534688406),(569,136355548954656),(578,827016490278240978391219650574),(580,224306613780509),(585,1139531116543705242),(588,8671010164365583343730),(590,1139527816330846322),(591,75264524642054433703157792),(593,1135039055009390651),(595,1080990366620844054),(597,1099007517198532722),(598,12618090910408166268998),(599,75264524642054433703165984),(600,981886975428763675),(601,1585329197416046624),(602,56831271426894235342291427456484769871),(604,911198831170329092483483123760),(605,43432857034774),(609,9187537018878160076914),(610,846849518089030855946956030024),(611,68723436552224),(612,5906235424),(618,129208120270962),(620,15436898419),(621,15705333875),(624,1040455773166624950),(627,13208337187767973437495),(630,109412029908202684592807978),(634,574474002033364376239985836209),(639,68723436568618),(645,297137346941367964621597106216),(646,62128581705807),(653,96725207668329622987300878),(654,1085494518957547689),(655,68725382709277),(656,335904),(657,9150670557827942711496),(660,409868250168680467),(661,22669388493836525815160855),(673,1062978719843696715),(676,63779392733266),(680,4612199478816646881294),(682,517973337956999210),(689,8670987640872774353051),(691,139104932995279),(692,66196436616743308373516302),(693,626472924366164548418509701288),(694,9335174029561348718773),(695,9298244509318241714380),(699,563012081130143773),(700,66528037503008),(701,202317723697256),(703,1657386792527921232),(705,62129386946608),(706,265738768441663502),(707,103367400792108542871592982),(710,9335137996364404285616),(713,393241),(714,139104932405362),(721,134705409843314),(722,1346604327673872390),(723,1585317101915709472),(725,1139547610090717298),(726,134155586650226),(728,124258908258418),(737,7707625170669437038695704552898632),(740,139104933027954),(741,136905641074802),(742,136905640812658),(746,1585333595462623264),(749,747790745615525802462866235440),(751,9298280541963484291187),(752,9298276030116244635762),(759,8892393614547909836832),(761,1121530463137374361),(770,8855419042361449373723),(778,1139544861982556253),(779,517946396431958042),(780,213856219643910),(782,3357541635535877136390),(783,218254266155014),(784,213308745809960),(785,34456525915544702910005266),(786,222652312666118),(787,224851335921670),(788,224853617901608),(789,3449143),(792,3547451),(793,1139543212648005808),(794,58827899101234),(795,3186967),(796,3394610784961363705887),(797,224858516815904),(798,1277985),(799,8560329705974331482318),(800,3383583),(804,3514655),(805,32989308665882),(806,216057524879400),(808,220455571390504),(809,1585405621929902112),(810,61479310120983581885907971940762877992),(811,12323393397626606575630),(812,916146359274931756155043266610),(813,3186987),(814,14905446625006609326090),(817,56628540162062),(818,31133049948876931300982798),(819,4169432579003291844622),(822,3350835),(823,68727060520992),(827,3221569574),(828,3547447),(829,3383611),(830,3416379),(831,413),(832,13208332681419566997559),(833,37478951172067315868303388),(834,10551929453568162258970),(838,111834973357709642949214290),(840,3547457),(841,56628540211214),(842,195168951697480),(844,37480131907821365445066780),(845,222656742391880),(846,224306009833544),(847,3285329),(853,50032946708506),(854,106394622792125097779626016),(855,3481935),(856,3514703),(860,3318099),(865,118211393020039),(866,3383639),(868,3514711),(870,33853797224876791600390188),(873,7583793184),(874,3514715),(875,517946946456313882),(876,1085496717980950733),(878,1139528917520367730),(881,66196141802109452939427862),(882,66528037625943),(883,1058470167649075334),(888,1085485721589457035),(889,3449191),(892,1103501769634365555),(894,33853797224871843798065196),(895,1450016),(898,3416427),(900,8121024600),(901,1396179110363324454),(903,93698613920561149874987046),(904,200666509836360),(911,86446239810705903323439126),(912,36573843330943218669125664),(919,36573880323514957748928556),(924,29058531360),(925,1966263),(927,62128313196576),(928,409860003831472150),(929,8707921659766498492554),(930,47834259308566),(931,1040445877024710791),(932,1288072926284996630),(933,9187564043225106022514),(934,1135043460169924701),(948,1121525515335147634),(952,76473708761182573218447475),(956,8523382168583667310797),(958,118211795402866),(962,104580015910998316176105495),(964,393248),(979,265742616732360726),(982,1504246261309030431),(984,76473708761179823164465352),(989,1117019163639873575),(997,963872582959571002),(1002,1441249195926708256),(1013,8043744286519219970071),(1016,1117024663345430617),(1019,1135043459901522009),(1023,1067473522573025395),(1034,1058460275534192779),(1038,8486322015906839584791),(1040,1504246261309063238),(1041,1504264403250921542),(1043,14430126151),(1044,157783878271005),(1045,1966112),(1046,3246987262537337356302),(1047,10551947470165694996502),(1050,3449209),(1052,1058473471284658290),(1054,21475762236),(1057,2892063),(1058,1139547611097522389),(1059,69823804902845404135481366),(1061,481935193277063238),(1062,9187564045425672847533),(1063,15975146110450277695502),(1064,66526628208720),(1065,1058466873409683663),(1067,118211460325511),(1069,8080637785666051260531),(1070,409860003831472142),(1072,3547423),(1073,1360143716006101034),(1075,21475762208),(1078,10551947485560669921311),(1081,10551947470165694996494),(1082,623994324019996184319509495980),(1083,1360145915297792014),(1085,842271545871089778),(1086,175930249535536),(1088,8892366588004559020166),(1089,58827831918618),(1090,4169360520860974448654),(1091,139104596893867),(1093,1139543212648366288),(1094,1044962122311057576),(1095,9335174030111171895410),(1096,3514721),(1097,2892097),(1099,1080983771161509969),(1101,13356510121307381817403),(1102,120407060603014),(1103,517964540790104090),(1105,12765664862997775466522),(1106,1630433372470599739),(1107,123323420500377217538449437),(1109,707150362641645626),(1110,1058472919313989746),(1113,1085481323139809415),(1114,120410953269362),(1115,3481903),(1116,265735470309449754),(1117,9335038901779036323954),(1119,4612203964823819780118),(1120,1121528813870399654),(1121,139104932823221),(1123,9187577553474702426318),(1126,3547439),(1127,139103053766856),(1128,1117010367546597430),(1129,3247018814125625311254),(1130,3416445),(1131,128105185640615),(1132,213310893555784),(1133,139104932528242),(1134,34456525915544702910005271),(1135,34456636623030742931537938),(1136,1585329197147611168),(1139,1139547610090455154),(1140,1062978720179241074),(1141,129758143275051),(1142,3383631),(1145,139104932921458),(1146,2914918868503589281814),(1147,9335174026812032729202),(1148,990912328639283339),(1149,1044962121572991159),(1150,1035930179346415677),(1152,118210990366855),(1154,132505111175335),(1156,8486340030308973068315),(1157,3481969),(1158,238047958810646),(1159,94912114339021036592750641),(1160,1135039063399211180),(1163,76171514199766513923932342),(1166,12416589996),(1168,139104395952301),(1170,616564261504849560192244039702),(1171,8523391177982414659698),(1174,1139544862318485724),(1176,1918659564040838266886),(1177,1044962121573015735),(1178,1360145915297710094),(1179,1017933926738837618),(1180,2213875027614258954266),(1181,119857237147681),(1183,8855256894083166822423),(1185,132505379938511),(1187,13825720335),(1188,1058470170803519626),(1189,1139543210634739888),(1190,1058466322848465038),(1191,1085497266394464432),(1193,1139543212648317098),(1194,1121530463204581529),(1195,1121523315976560841),(1196,111830102944390724457275474),(1197,1139531116342493384),(1198,986406529451647123),(1199,7600896314770914394139),(1200,9335137998015013822650),(1201,11585073225236054728730),(1202,13355929156955451023419),(1203,6368825186185023938097789209231366),(1204,138553095487520),(1205,8855274911783164182555),(1208,9187577559522016379086),(1209,1058473471284396146),(1210,1085497268072218825),(1211,138553096110173),(1212,1085496717980688557),(1215,1058466323049865370),(1217,1966129),(1218,146093548989188213104221175814),(1222,42041298039091981039655947453574930446),(1223,968390482010407062),(1224,1085485721589465289),(1226,6174670880),(1227,1135044010866016371),(1229,1139547611097522345),(1230,8523382168583868612758),(1231,9335151511563212128460),(1234,120410952876146),(1236,1017933926604423282),(1237,792375319070627035314632597536),(1238,1058466322915647686),(1239,118209782145162),(1240,120410617782426),(1242,170431214968882),(1243,1396179110094872614),(1244,1360215734286155790),(1247,68725584314442),(1249,8634067138824709456076),(1250,9335137998014544224463),(1251,9335174018562608398450),(1252,175930249314333),(1255,1121528813870252208),(1256,1058466322848489614),(1257,1504245711217672223),(1258,8080367507011749019670),(1259,1040449725517127830),(1261,1139539913509396685),(1264,1585333594590093344),(1266,131953878056992),(1267,8634067138824910782578),(1269,68725584363552),(1270,4612095893826194112543),(1272,136904768413849),(1275,14430126215),(1277,114363102478471),(1278,968389382498762887),(1279,1035946125889749192),(1281,202317723697231),(1282,124259109585010),(1283,136901614297260),(1284,886437612163849164542370693178),(1285,136904701657257),(1286,64985297241889629805297678),(1287,1121523315976364201),(1289,1121498023584923801),(1292,136905574195431),(1293,9335174025712856965339),(1294,1139547610761887858),(1295,11585037213481465954335),(1296,1139531116543623282),(1297,9335169526510470668403),(1299,9335137985368885264541),(1301,986403780672577675),(1303,1396163716932059167),(1305,8707921672962785788108),(1309,1121528814205984976),(1314,123623216985036756824997898),(1315,224858516987944),(1316,43432857034778),(1317,26297235985448724523532298),(1318,1139539913509134509),(1320,4206335084793312657414),(1321,4132543606551738744881),(1322,544997684231733280),(1327,1040449725516931207),(1328,37783175028475312430604314),(1334,76170370343981555338436634),(1336,9298240006267967611082),(1338,986406529921564786),(1340,7707625169460437423097580949741640),(1341,3911169165215450349574),(1342,1058466873409667279),(1343,7018337715373481954060030612308060),(1344,8043708259925788049435),(1345,9298212975317508284491),(1346,139104932823154),(1348,76473745650166570851860680),(1350,9335174027361318961352),(1352,623997044324473768516387455091),(1359,1548320),(1360,9150670557827942645841),(1361,1135026966689980494),(1362,1080977170870697999),(1365,1121523315976626377),(1367,132506990485703),(1368,927843788289327136),(1370,76171477279255118197964914),(1372,1139534964968824946),(1373,1139534962686836850),(1374,12618036865563303231567),(1378,61147003124512628533347499552801423432),(1380,1080966170586767418),(1382,8892371093253520957623),(1384,986362543550120025),(1385,1139547610761625714),(1386,1058466873409265803),(1387,127008761258150),(1388,75264524660120517112094834),(1390,9335137998014275797193),(1392,927827290380279867),(1393,819702963084976154),(1394,118207768879242),(1395,8117553798412569755763),(1397,58827899101210),(1398,8043618185727237677083),(1402,120960977158219),(1403,579422437386274564424498511987),(1405,139100906021032),(1407,121510733349021),(1408,1135044011469906035),(1409,463914196288331787),(1411,1058466323184050376),(1412,12618090908207934595091),(1413,1085496717980852429),(1414,127008022913159),(1415,1585335794150318160),(1416,9298280541963484373107),(1417,136901345615986),(1418,1139539913106604205),(1419,175930249535520),(1420,990912325082046578),(1421,1441220604195110944),(1422,136905372786914),(1423,8389091376),(1425,8634112154473641828406),(1426,66526292607008),(1427,1139539913106366621),(1428,11142315362309506523184),(1429,563016479982411856),(1430,104576326557677776622018591),(1431,1139547607003398258),(1432,307040867477038960052183597084),(1433,1121520566459342962),(1434,1139543212648366256),(1435,9297996732713990045728),(1436,130306826453197),(1437,1121528814138876018),(1438,8670987641972487307402),(1439,118209782112370),(1440,986406529787306098),(1441,76473745654662473360932978),(1442,225331988959537450160681533446),(1443,1121520564580032626),(1444,116010490347654),(1445,120410952753266),(1446,9335110971468507898056),(1447,1139547611030405333),(1449,1139547611365736648),(1451,986399382491603098),(1452,13651153627726985224245),(1453,1139547610493157490),(1458,1049459124130234482),(1459,986406529921523826),(1460,13208413748962376736809),(1461,10551929453568162258958),(1462,1139534963089514610),(1465,8338910223695174844530),(1466,9335174026812368273522),(1469,1017933924591100018),(1470,9298244509318241714379),(1472,9335174026808475754610),(1473,1117012560395837527),(1475,70730646787462470421659686),(1476,5132063720829772909830683879964879),(1477,1139547608614240440),(1478,517972786523103285),(1481,108203325485551235583762470),(1482,1121528813869957288),(1483,886435798775119776134854410298),(1484,136904701190297),(1485,63225878470678),(1486,517972784979566618),(1488,945853786403782744),(1489,9335110967620351402099),(1492,1823999082314743823),(1493,139104932520117),(1494,41875732783973988844894913459260096719),(1495,68725584298016),(1500,132506990542880),(1501,36573289906100810423828520),(1502,1842004685268148230),(1503,175930249486368),(1504,26038665265),(1505,1824007878944710662),(1506,13429788193594314203180),(1507,175925820301344),(1508,27112407089),(1509,127558852591715),(1510,119857371365409),(1511,32039412254177976394047494),(1512,76171182131347190535807123),(1513,126454307012641),(1514,491568),(1516,1693419988130258985),(1517,1040448076048335047),(1518,76473081472792229632860314),(1519,1139531116342476954),(1520,66528037494816),(1524,114912791191752),(1530,1040455772025569414),(1535,2176950014819271065606),(1538,1139544861982433437),(1543,179773641162792),(1544,1121528814205984944),(1549,1139547610761887925),(1552,1630362445917470779),(1553,1135026963468754974),(1556,15053101674829869383732),(1557,1121524415823773900),(1563,6174736416),(1565,1294369),(1567,1080977172481056822),(1568,828750302635163671),(1569,927841589400092687),(1572,1121528814205788361),(1574,1058466322848104590),(1578,1117010367815032890),(1580,1058466873409658961),(1581,1062978719843827884),(1582,9335174030110903369933),(1589,113648177709826069249294394),(1592,1058466323049701515),(1593,1044962121572728967),(1597,1396179110363324438),(1599,1035941176207327271),(1600,136905372401833),(1602,15436529703),(1605,9187564043226314096808),(1617,175929444237344),(1621,222659493994568),(1624,1058466322915647623),(1625,12470512453119216607250),(1626,1751932692720738310),(1627,491551),(1628,1085496716705767594),(1629,1085496717511073962),(1631,1751930493697449994),(1633,170427993702441),(1635,16624648679264642234662918),(1636,16624648679265192862998538),(1637,17833574498879822037737478),(1638,120410953146515),(1640,9335174032310597722319),(1642,1085497268072161446),(1643,8195009592078595304595239553302568),(1644,222653185146895),(1645,950361788171845811),(1648,1918659564041710747663),(1650,15089792469102649106447),(1653,1414189110893436978),(1654,1139543212715114672),(1655,61147003124512628533347499553137000528),(1658,13429788193594314154028),(1659,15053101672080754696236),(1662,10551947481162623221791),(1664,100061396852759),(1668,1121528813870096557),(1669,391856603189739542),(1670,10552357313124948500506),(1673,16106790991),(1674,16107814993),(1675,102816485367922),(1681,139104932503705),(1682,62128581632032),(1683,8855256872091256086551),(1685,200662080110598),(1692,2176950014818465832966),(1693,15790683175510759129103),(1694,136905372786872),(1695,391843407372533791),(1696,856725236208822013031818412063),(1698,563001085544341544),(1699,119859249930267),(1701,1121528812595151032),(1704,2029376062228789387274),(1710,206716307046487),(1714,111829881506892948957519927),(1716,11544100917),(1717,1040430481513177223),(1725,14942254543110431457290),(1730,708177872841491411418101317646),(1731,927843788423381007),(1733,10604445729),(1736,1116994972370542650),(1737,1135043455740772441),(1738,1135043456009175133),(1739,1135020366264770638),(1740,940910601039015841510602686524),(1742,9335137998015013798060),(1744,9298140900131283918875),(1748,1135035761441079339),(1750,1058470170803527819),(1758,896339318646771018263444283420),(1762,986399382491603083),(1763,1499169),(1771,1139531116342124698),(1772,126454441230369),(1773,3959676957),(1774,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c240fd85b90d99 0x13243c482f5076e 0x1d7a06ac4dd072e 0x15406a8099034e) (w 0x15cc3b584310d22 0x1642026c82b009a 0xc1c5ee851109ea 0x47c6eb83f91286)) (q (w 0x55461d804c80ab 0x1565118054809b 0x233c03488271319 0x275a06ac3fd159a) (w 0x47e00d83fd135e 0x249c0d3cb1906dd 0xa3a10ec3fd14be 0x356026812101aa))) (q (q (w 0x257c138cae115d5 0xc40aa80d50fc2 0x484018821d0eb6 0x137403740d5809a) (w 0x1d743b580d50ebe 0x1a4689856881ab 0x7841148938843b 0x1f844af8ae10fc6)) (q (w 0x69a13fc155043a 0x297c13f83fd0936 0x1bc028428787fa 0x1374143875f00df) (w 0x1fa2143c0310242 0x23543a48d99058e 0x1ab437486e110c2 0x11ec21e80a501a2)))) (q (q (q (w 0xff452f827f034e 0x1374143806f0ebe 0x1dac02681210062 0x55461d80d50eb6) (w 0x34637e870880df 0x1d7a06ac0b701dd 0x1bc0fc40ef934a 0x119c07e89d480df)) (q (w 0x2c5c20d8b30834f 0xe2c1db870904c6 0x19fc5928c370d0e 0x1d7c3ad844b08ba) (w 0x1dac0378121023e 0x69a026cdc7009a 0x2643af844b1a02 0x134037876b0242))) (q (q (w 0x1be22581a6809b 0x1360aa8c3b0099 0x47e1468ce508cd 0x47e08f80b708c9) (w 0x4860ad8d390a35 0x1f220d3c66f0fd1 0x9c213fc7cd1a82 0x2c69542719492)) (q (w 0x6ac04681530a52 0x1edc17285a706b2 0x1f343e487d70fa2 0x10d4324867f0dbe) (w 0x184415f8cb6850f 0x240437c8075051f 0x29421e80d7000a 0x1d621a86490e3e))))) (q (q (q (q (w 0x554009882f1705 0xbda009c4350c92 0x2174256805d066e 0x132461b84350d92) (w 0x1fe413987dc81af 0x19240aa826f01ae 0x2cc05c84350daa 0x284026875f0026)) (q (w 0x13403a804d09b2 0x1ee457683608027 0x1c1414380130f7a 0x28421a84330daa) (w 0x15cc2fd804d09b2 0x13426c87708027 0x35e16281be80eb 0x11dc060847b0691))) (q (q (w 0x292407e80f300fe 0x2c214837f0976 0xb9404682e30006 0x1f5c3e887b70f9e) (w 0x212060c1550f92 0x24d44f081270346 0x1e74112822703c2 0x42416985850f2e)) (q (w 0x2924034890901fe 0x1cc436f804d02aa 0x21621888cd0cfe 0x5543f0895f04e1) (w 0x3042b98085810a 0x1340098a2300ea 0x20445c68bc0824f 0xc00b808d0c32)))) (q (q (q (w 0x11dc1a8837f13a6 0x3f408481050b0a 0x1ac425d8a4900d2 0x1a342aa4105886a) (w 0x1f843ef81e1099a 0xf740ab82a1020a 0x304093849b1386 0x1340098a2300ea)) (q (w 0x166c2d9828e820b 0x21424d89c307ba 0xa8406081051646 0x4c511807502ae) (w 0x253a009c573009a 0x2844ed86ff0ab2 0x1e4a042c04d09b2 0x258c6ed8ae1012e))) (q (q (w 0x9e4098827f029a 0x10c431884350daa 0xed40fa8682812f 0x1e2417a84ed16d2) (w 0x1f443e782e50672 0x9e43e687c90fae 0x55c379867f0d0e 0x4e402684330e0a)) (q (w 0x4341b04097812e 0x1f72060c4350daa 0x1a4027410583ca 0x9e406087f90ff6) (w 0x13413c8097020a 0x1a6c2448230809f 0x25e166818d0c52 0xb542dc825f0b39)))))) (q (q (q (q (q (w 0x2da40fd8451012e 0x1e2417a89e10232 0x1f243eb87cf05ca 0x19fc36f86870bf6) (w 0x3060ab82a10de6 0x69409180b11261 0x1e9c16082c3033a 0x1e5c17a827d099a)) (q (w 0x18ac33f86870f2a 0x4166ed823f02ae 0x167c2d98a9f0c21 0x55c15089c307ba) (w 0x126c082878e8247 0x30411f8ddb0246 0x10cc382804f1446 0x17ec0268013010a))) (q (q (w 0x13e4c8829e8027 0xf7c297852903b9 0x2163a0885d001e 0x114c1a0842908b5) (w 0x132420784e304de 0xf141e389430612 0x2141a8835f0782 0x192436a86f30e0a)) (q (w 0x10cc355805b001e 0x1d0421a84cd02ae 0x202c408810d10ba 0x15cc02681551002) (w 0xca4592875e8183 0xe041e083c5078e 0xe00188b30f62 0xc02d88730ec1)))) (q (q (q (w 0x30404684350c92 0x1d400985fb009a 0x117c4ac41058eb6 0xc244ca84c909c6) (w 0xd441e083c5078e 0x1bcc1508705010a 0x16c0ab84330d56 0x2bb43e08b2302ee)) (q (w 0x30408287bf0f7a 0x15cc2fd804d02aa 0x2163ad80750026 0x10c4318823f143d) (w 0x13342f281b4820b 0x1d9408287f90cb2 0x29405d809b0ebe 0x1e9c37982a10446))) (q (q (w 0x41611f81570f12 0x30204fc09f02a1 0x4c2fd804d020a 0x2163ad808500ea) (w 0x30640880f107bd 0x3f407f8ddd08ed 0xc2406c81bc820b 0x187c1e286fb0d4e)) (q (w 0x2cc02d803b0c32 0x414233815b0172 0x15cc1a8804f0ebe 0x10d4324845d0752) (w 0x133406081570de6 0x288c026880b1022 0x366361808c8183 0x74c29941058eb2))))) (q (q (q (q (w 0x112c08c41238c42 0x414098c75f024f 0x13c1a88122820b 0x1d94058875f0a8e) (w 0x28bc00a81bb19da 0xafc16082c30f4e 0x1e2417a827d0446 0x18ac3828105047e)) (q (w 0x19fc0ab84330d0e 0x2140608a23009a 0x4e00980750eb6 0x31ac22885b90279) (w 0x13e1ec878905ea 0x14203ac37b0c09 0x4c03a80859492 0x30613c81b080eb))) (q (q (w 0x1d7c2258579029d 0x56a082c08d0d86 0x540dd8ccb042e 0x9f43d382c10586) (w 0x11411f878905ea 0x19fc3438473020a 0x55c31584350c92 0xe1c5e74105809a)) (q (w 0x3c44f8b2d0166 0x4c08280748247 0x114467740758eb6 0x2f1c09041058e2e) (w 0x554046800b154a 0x10d4324867f0d0e 0x1340d88431119a 0x27842288ac48243)))) (q (q (q (w 0x4f61e6873f0966 0x4c3b5837b0241 0x136421f41218eb6 0xf1c2168a7c829f) (w 0x1d9c3b184fd0afe 0x15142a381d701ae 0x1c5c09083730a7a 0x1dac26c875b0cfe)) (q (w 0x35e026801300ea 0x1f5c3e9804f0f99 0x13e33f87310d0e 0x2943b284cd0369) (w 0x303c18a41518ebe 0x115400c822b04ca 0x1e2417a8be118d6 0xf645048b9316d2))) (q (q (w 0x1f4c3e782e50f6e 0x1cc434387d70fa2 0x660ab86f30cfe 0xf742388367133d) (w 0x126c2ce85a10b66 0x1f140a684cd047e 0x55c150880b1022 0x201a0a6c4310c62)) (q (w 0x5443d3417786f6 0x13f43ac823f17c2 0x640a681770ece 0x1bcc09083a90e76) (w 0x4c06b81570542 0x207a009c075009a 0x12c3b640198096 0x35e58b880280eb))))))) (q (q (q (q (q (q (w 0x16d40a48bd90c75 0x1f5c3ec87cf0f92 0x4c33f87310dbe 0x3ec3004121809a) (w 0x107c16384c70c06 0x149c4f0876d0b6a 0x19fc39e86df0ae6 0x19fc34380190476)) (q (w 0x53611f89b481f7 0x3ee00980fb0241 0x20043a6810d14c1 0x207c163843f103e) (w 0x115453c41218fae 0x12045d789eb08a2 0x1f320a8c67f0e7a 0x1f642da8151029e))) (q (q (w 0x26ac664419d8a4e 0xac416082c30072 0x3643c487c705ea 0x36143a082df0ebe) (w 0x1a1c0aa88031b42 0x18ac21a86490cfe 0x366218863102ae 0x10fc33f8687162e)) (q (w 0x13426c8121033a 0x3ee07d85730026 0x17a2090c0130ed9 0x13f42da867f0e62) (w 0x1f5c3e987d90f9e 0x1fa421f80d8833b 0x19fc36f8717027a 0x1364406881f1032)))) (q (q (q (w 0x1ff206cc19d0a4e 0x6c004413d8cde 0x3620d1cbd103aa 0x4c026819d08d2) (w 0x15341e940d981f6 0x32ac0a480e7132a 0x19a4335866d0d3e 0x1cbc1c2899481cf)) (q (w 0x17a41688d4508a2 0x91417a8b690772 0x9dc2ce808901ce 0x1bcc1508705177e) (w 0x15cc34888910e62 0x152433f81570866 0x67421885b5086a 0x1f443ec87cf05ca))) (q (q (w 0x11a409040898fae 0x13400980d90112 0x14c467a83de8027 0x1c4c39683cf054a) (w 0xa8416082c30c52 0x6ec071408982ae 0xd3c3c480890382 0x2ea41ef4089899a)) (q (w 0xa9c152846702b6 0x63439683cf0486 0x192416082c30c52 0x3660ab82a1086a) (w 0x18a46108cf707bd 0x1e5c3ca84cd03c2 0x1a1c58b875a81c7 0x114438840e78cfe))))) (q (q (q (q (w 0x30dc1c2833d178a 0xccc25940fb932a 0x2b4408c4121879a 0x57409a419d811a) (w 0x126c3d382a701c2 0x5543df890905ea 0x4d633f868701fa 0x69604880a309ad)) (q (w 0x2af40a1830d07a5 0x32d41ee86b5036b 0x11ec1c580b908ea 0x112c59285d513aa) (w 0x67409a81a50ebe 0x19fc36f868701fa 0x1342b984350d92 0x103401a41358026))) (q (q (w 0x17846c98ad109ae 0x38423d8495186e 0x1aec0da403587fa 0x57423a8a4507ba) (w 0x17544ea847b0716 0xd43af87f7164a 0x192433f86df01fa 0x20342b984350d92)) (q (w 0x42407f81350f3e 0x4c6a3875b0ed6 0x2d043c74035809a 0x2f7c23d87990966) (w 0x1b7c1fe80e11bae 0x106c1db40e18cfe 0xf740a183370d32 0x175423d838b08ea)))) (q (q (q (w 0x3843af844b164a 0x19fc36f80ff08ba 0x1d6c3b584350d92 0xd40098d4701fa) (w 0x57446940358eda 0x38622583cd110a 0x3be05280bb01dd 0x4d626b8ab91711)) (q (w 0x17c116822b1309 0x1bc418341a58f12 0x2cfc361828b0012 0x2a820dac13501ea) (w 0x1564046838f1166 0xc04641bb80b6 0x19240ad805b0376 0x1d7c33f84350dbe))) (q (q (w 0x1632001c0c9036a 0x252c220830708de 0x1e2417a8223057e 0x2ae4046c67f0d0e) (w 0x1a1c05184d7036b 0x6ee23380a50cfe 0xc0dd8ae30ebd 0xc1a0ddc04d0026)) (q (w 0x110407a831b0efa 0x34343af41bd826a 0x2940dd81bd037f 0xc21a84670c92) (w 0x1dac4158013009a 0x222a001c76d006a 0x22088c0a10222 0x2b7429140dd81ba)))))) (q (q (q (q (q (w 0xff406e41bb8ab2 0x91a06ecb7b0036 0x33644418aeb0cd6 0x56c0ce8811037b) (w 0x119c05984350c92 0xfcc26b80dd0ebe 0x2692064c0c904f2 0x21206ec467014a)) (q (w 0xdec3f840858192 0x256c18483dd0286 0x1b241b989d1129a 0x6763af805b086a) (w 0x6741bd81bd101d 0x3743af80b3010a 0x10d4233864902b6 0x1d6c3b682790192))) (q (q (w 0xc01a8013009a 0xc4d281be809b 0x10d432480a50026 0xe01a804d08ce) (w 0x3162009ca750375 0xd62ea838f08f6 0x1c2001c0e70005 0x2efc1d8404d8902)) (q (w 0x4a038c67f0d0e 0x20a40ad401387fa 0x3263be898e810b 0x1b8a06ec3630d11) (w 0x2652076c0ed01fa 0x41633f873f020a 0x34f2001c17d0005 0x6f64e7819d923a)))) (q (q (q (w 0x1bfc59a41bf8416 0x7561f5899683a7 0x1bfc4e741dd8a1e 0xc28781d303ba) (w 0x7ee422830683cb 0x251c04583fb043d 0xb2c68489f10316 0x88c0e18c1b032a)) (q (w 0x31742b2839b073e 0x2aac0fd8305071a 0x23040cb850f02aa 0x10bc0de408b8006) (w 0x8ba0c5c50f0c7e 0x77410589cf120a 0x136c460818b0116 0x23ca045c00303ca))) (q (q (w 0x9ac3a541bd8a1e 0x7762e689548387 0x25a20f2c1c30005 0x22c0f283c7037a) (w 0x1242045c82b0006 0x105c0ae86db05a6 0x13244ca8461023e 0x12c45768109021a)) (q (w 0x47e11682f88213 0x6f63e68baf0fb1 0x3520f2cac90f91 0xc4c4e940d580ca) (w 0x6ac0a9870d0c32 0x192435887050b4e 0xd6421985290dbe 0xb943e8867f086a))))) (q (q (q (q (w 0x2220a9c7cf0f92 0x1f7c3f084330e0a 0x2924044c0030bc6 0x17ec0508153021a) (w 0x26fa0fdc4d90ae6 0x1d7c1d589ff07ba 0x1b245d78587051a 0x2c1a9422b886a)) (q (w 0x28342028331081e 0x57a005c9ff0882 0x574005875f0172 0x2c04083822b014a) (w 0x192436a83cb05b6 0x1f242408435175e 0x2982005c7cf0fb2 0x4343b682c70902))) (q (q (w 0x57e00181fb0016 0xd6437981110fa1 0x96412d8157078e 0x1f3c3e48d87061e) (w 0x24c31c411182aa 0x1db40d6875f0222 0x20bc36a87848223 0x15441b186431a76)) (q (w 0x1d7c24082c7021a 0x57c3ad811113da 0x4463b080030116 0x16442ad85190309) (w 0xe844f2415f8b1e 0x14841618ce0830b 0x1ddc6518bc7014e 0x1d0442e8687052a)))) (q (q (q (w 0x27940c287e30cfe 0x14a40d58618814f 0xd64324839d0626 0x10d4264884b132a) (w 0x1f3c3e481e50fa2 0x36626680d8830b 0x29e08880a70005 0x2cc0918a4b08d5)) (q (w 0x1aac23e803b001e 0x18e4596874110ba 0x1b2429389e5021a 0x12b2091c4350daa) (w 0x1a7409782e7061a 0xec00780b30c4e 0x1d0442e86ab08fa 0x6140868639165a))) (q (q (w 0x10d436486d50246 0x44404580a70ebe 0x48e1bd87fc814f 0x2c6a053c111014e) (w 0x2a143f482c701ba 0x441d087e30452 0xe8454287e881bb 0x1d7c4f6863908f6)) (q (w 0x444001875b01ba 0x1f32053c761014e 0x434536400b8016 0x19fc34380d681bb) (w 0x1364050800b01ba 0x2d3c19a84048223 0x294055843d08b6 0x105c0de84670ebe)))))))) (q (q (q (q (q (q (q (w 0x4842d384b30d0a 0x1f4c3db83d103ca 0x1b7c2f187cd0f92 0x10d435886490cfe) (w 0x1e419a83528157 0xc2420584051042 0xf345a78441087a 0x1ac40b0847d0ece)) (q (w 0x43408884350daa 0x3c052800301ba 0x24c203cc74110ba 0x2c416082c30072) (w 0x1ee408f89630c2e 0x43400780790fc6 0x19fc343874110ba 0xc08884310c62))) (q (q (w 0x694084815a80f3 0x1f743de87fd01aa 0x10d4324813d112e 0x2cc5a287b881bb) (w 0x2ec4518253088a 0x43403c800f0ebe 0x2ac06e874110ba 0x55421a86d50222)) (q (w 0x1e6053808b0006 0x287203ac1ad00e9 0x18e43e3847b0ab2 0x21a059c86d13da) (w 0x192405980878fd6 0x1d603a875f086a 0x6b4059c04d0fd1 0x1d0405d875f0213)))) (q (q (q (w 0x1d43ee8a810f72 0x29c04581550eb6 0x1f6203ac0790006 0x7945d789950126) (w 0x69440c40938f9a 0x2174025800f0f8e 0x4454280b30e82 0x4460498399021a)) (q (w 0x2943f581a50cad 0x10d423080b70d62 0x225c3ee87bd0ffa 0x1e403a80930222) (w 0x2a03ac0a70006 0xc3e681530bf6 0x33f4044400b8ae6 0x434188875f009a))) (q (q (w 0x15cc21a86d50c92 0xf744b840798016 0x224517875e8113 0x133432c85a10b66) (w 0x1fe43de87fb047e 0xa84315800b00f2 0x5c2005c00302ae 0x1d644b182c3034a)) (q (w 0x3c08684310c62 0x258a03cc85d0e82 0x1ee43f0811f01b2 0x13403c87df0fc6) (w 0x178c08683110ebe 0x1b54324867f0d0e 0x3742188631086a 0x22c001800b0156))))) (q (q (q (q (w 0x26fa005c075014e 0x6b43ec89eb1966 0x4bc0c040798852 0x1e43af830f0176) (w 0x35400086270d7e 0x1b2429485a70356 0x10d41ac86df0c92 0x1f243db87d10cfe)) (q (w 0x6ac1a340018f9e 0x204c3e387e914fe 0x1d0402686490daa 0x5540088291086a) (w 0x1e6000810d09ae 0x11ec3248a8505f5 0x1d7c4f68639086a 0x35a000c00100f2))) (q (q (w 0x1e633f8687035a 0x1f7403c80870ebd 0x1d400580010f9a 0x6053808b0006) (w 0x2e58885df08e9 0x2c7203ac1af18e5 0xf1c2b4407989b6 0x21e50c81c30b46)) (q (w 0x1acc3d6830911f5 0x1a4446681b68113 0x222c11183c70112 0x1e40348559166a) (w 0xf1c0df40798a1e 0x1a40ad88610112 0x1e4287800b01fa 0x74c26d818a80f3)))) (q (q (q (w 0x213450340898a1e 0x1a42c282231a7a 0x1e40448a9109b6 0x1e6001875b0002) (w 0x143c00580751139 0x14c3f4849f1b2e 0x224343823a8127 0x403c80930cfe)) (q (w 0x2c5203cc75b0006 0x2eac004819506f2 0x145c4678b0d199a 0x2143cc40898a2a) (w 0x24e0aa849b12d6 0x146a053ca7108ed 0x19fc34380691306 0x1e43ad8431119a))) (q (q (w 0x2ef412e40ab9492 0x2064024841f0172 0x2c5450385f68093 0x1d4666800906f2) (w 0x24cc46740758112 0x1f8c0d3808900ea 0x15ac15f86d280eb 0x283c3f188cf1512)) (q (w 0x69c26d8aab09b6 0xb5a03ac7e300ea 0x1ffc57b8b270a6e 0x18443098ae70bae) (w 0x2b843f4849b0886 0x1a1c65182bf058e 0x2ac3f180750cfe 0x1d6c000800300f2)))))) (q (q (q (q (q (w 0x1e618080c680eb 0x20ac03480871639 0x21e00080750006 0x21c07c804b0fd1) (w 0x4001875b00ea 0x3674100863280eb 0x212043c96112a6 0x2160aa87951212)) (q (w 0x89c11282c101c5 0x16141a782630e0a 0x126c33f86870866 0x136404385fb0ae6) (w 0x274c00b841c8113 0x894055c47706a2 0x1a1c35880fd044e 0x10d452484bb0b0a))) (q (q (w 0x1a43ad80890cfe 0x31e0978c368113 0x2bfc3aa40d588f6 0x3fc11382250156) (w 0x161434386b101fa 0x19fc21a8a490976 0x1d6c0018b0100d2 0x22600080750112)) (q (w 0x9ca055c25d1019 0x2bd412d40d7825e 0x31c055847b01b3 0x21624d80848157) (w 0x8943c080a90839 0x12ec2c28229044e 0x1a1c1a280691492 0x2244f280030cfe)))) (q (q (q (w 0xf9c14640a980ea 0x35a063c4350d62 0xa340ad80b9177a 0x37621a864905a6) (w 0x35c09c83c9008d 0x38e187815507b6 0x38c1e688a7008d 0x11e187867f0dbe)) (q (w 0x189c023841f01ad 0x2c2406e806500be 0x1b2433f86df061e 0x2a43af8177086a) (w 0x422e808913ca 0x11da023c75d00ea 0x3f402483510126 0x1b7c063815b090a))) (q (q (w 0x10d435886490cfe 0xff42e489708093 0x23d418488b480bf 0x11e44d28351014a) (w 0x1f543b6406587fa 0x36a2044c3c702be 0x8d415782b3058e 0x17c04484d70b62)) (q (w 0x19f4343821d07fa 0x3f40ad86430c82 0x1a41fe856900ca 0xa4c5ad405f8eb6) (w 0x2d0c1708519138e 0x184426b89e704a2 0x1962e4888f010a 0xb4c03280d501b1))))) (q (q (q (q (w 0x2e45de80ab0092 0x12ec16986df01fa 0x17c3af867f1492 0x1d400180690eb6) (w 0x231a000c001008e 0x1d72023c3fd0b92 0xc9a000c1f90002 0x16742d085b307ba)) (q (w 0x23c47c80088093 0xc9c21e89f7084a 0x30ac4cb405f87e2 0x19bc3f1405f80be) (w 0x267421e40658fd2 0x21642180ec80eb 0x212044c5cb0be9 0xd61b980350896))) (q (q (w 0xc1c288851d03bd 0x177c42940858db2 0x56415440939622 0x3dc36c83068153) (w 0x13440640ab89aa 0x4243ee40b98ff2 0xf7423d80ac818f 0xdcc4bf805b08ee)) (q (w 0x189432e40ad989a 0x198c349803d03ea 0xf605880b702ba 0xc1c18d8021131d) (w 0x1f342c387c88043 0x3c03540d58f9e 0x2f453d8d6481af 0x1f341cb8b3681b3)))) (q (q (q (w 0x38e1f289be81bb 0x3b63e6820d0fb1 0x10442ac8aaf1359 0xde442d40f9938a) (w 0x103207fc0070252 0x23c21e410987fe 0x45c3a2408f87fe 0x2c0c11e8a51017a)) (q (w 0x149c0d0830f0d02 0x55c37984310cf2 0x256c5b389748223 0x30841ef854706a2) (w 0x2441fe84cb09ae 0x45e219870503c2 0x2208fc9eb0499 0x336c2d541219962))) (q (q (w 0x1dc401412f91ce 0x2f452840778f0e 0x54e2a38542827b 0x4f20acc01f0ebd) (w 0x2e2a09ec6811606 0x359426a415f8a2a 0xc841be41618996 0x1d5a0b8c94917ea)) (q (w 0x56408241818006 0x104c55e41858dca 0x23840b38159096a 0x1cdc47686c51122) (w 0x59e27e85ed0e62 0x10c40bb86791369 0x1f4a027c04f047e 0x12e20d2c7cf0dca))))))) (q (q (q (q (q (q (w 0x15142a383511146 0x258c0eb82f10a7e 0x2d421d80fd0c2e 0x1b5433c8631014a) (w 0x10d421883b50e2e 0x8fc0ac84d90cfe 0x13c0ac81a5034f 0x13e0c0814f0bf6)) (q (w 0xa0c11e803901ad 0x8a40d0869310c6 0x233433c837b02b2 0x205c405823f0862) (w 0xc1d4804f0fae 0x7940c287c8809f 0x27206bc7cf0fa6 0x2d40d08bd30236))) (q (q (w 0xed405280c102b2 0x8fc218867904fa 0x1d9c082875c813b 0x17ec29381771a2a) (w 0x149c06b809d034e 0x1dac02785fb0302 0x1312027c4d90ee2 0x1ca435085c5082a)) (q (w 0xb0c16086510c9a 0x1b942828507107a 0x1a1c3b3809d8896 0x19fc38483b70d92) (w 0x56422583a9086a 0x13c41585fb01af 0x304082c76b0eb6 0x143420d83908183)))) (q (q (q (w 0x20f404e82c31406 0x4f20a7c44b0a0a 0x5ec3f184a7047a 0x19e4379814f100e) (w 0xedc36486870e2e 0x19fc21881570e12 0x112c13c875b086a 0x3040ac85fb027b)) (q (w 0x1dac293804f020a 0x112c0a0838e8183 0x5061d680a2820b 0xafc0c3414f8182) (w 0x4c00882230c26 0x1a0427d875f166a 0x15640ab86f309ca 0xf1c42841858fce))) (q (q (w 0x13ec496888b08f6 0x112c1db87090b66 0x72c6208280834b 0x13ec33c8b350392) (w 0xcb40ca83710862 0x1d8c04a863d0342 0x21c2658211009e 0x13e060814f02ea)) (q (w 0x3061bd84a3069d 0x69e027814f8eb6 0x4ec06b898310f9 0x19fc34381590896) (w 0x35e0d3804f0eb6 0x63411e8b031af5 0x201c0bd87e3094e 0x16fc41e8225044e))))) (q (q (q (q (w 0xedc09e82c710fa 0x149c13c844b0276 0x1d6c02781a702b2 0x10c433c867f0d0e) (w 0x1db206bc76b01ae 0x4ee02780e781ce 0xaac0b9805b0cc5 0xa940ec413d81fa)) (q (w 0x29405e813d1172 0x19e4281827d0502 0x20340d084310e12 0x69e0ac81750fb2) (w 0x188c168822517a9 0x16fc13e82810102 0xecc1db86790a06 0x1f3c0d084310e12))) (q (q (w 0x2f409e81d8835b 0x68413e8281014a 0x2f5411384310cf2 0x1ae45958462827b) (w 0x1bf45e4833b067e 0x16f42df8225027a 0xecc1db8bd50d92 0xb1c22584350e12)) (q (w 0x15cc02781a7035a 0x4ec0ac844b02ea 0x13e3b5818101ae 0x35e5c08b13165d) (w 0x11e54280470021 0x1c3a09dc27905dd 0x69e0ac8dd90342 0x3c0fb85a503cd)))) (q (q (q (w 0x1c2c13e82810072 0x3e0d0869310c6 0x1c2c16081990ca9 0x3c3e7823f0586) (w 0x17ec2938229107a 0x19e4466867f0d0e 0x178c0ab82a10862 0xdc2007c767009e)) (q (w 0x35c04a40398342 0x23cc27d803917a6 0x9e400788f70996 0x304007c82b009e) (w 0x75c0a940c193ca 0x308c27f89bf00fa 0x2f341f283bb021a 0x35e11f820702b2))) (q (q (w 0x56405280b50875 0x2062086c6310cf2 0x30ec060415386f6 0x5640ba813c835b) (w 0x6de16381af8ec6 0x1fa20dec54711d5 0x1db2088c80d0222 0x304007875b036e)) (q (w 0x6dc088400f835a 0x3f405640c18eb6 0x53440641ad8d0a 0x1a1c3ad8b17029b) (w 0x6fe21886790cfe 0x72621886790299 0x3c1d480530ed9 0x1a1c3ad8b17009e)))))) (q (q (q (q (q (w 0x2bc06140538cfe 0x30e3af8775089a 0x1e1c36580af1219 0x2246a5407780ee) (w 0x136406b81ce8113 0x1f6407187cc8397 0x26fc0de807c81c7 0x5641f2823f09fe)) (q (w 0x1d6c0e487610902 0x14c26c8567087e 0x1d8a0dec04f001e 0x17c426584fb0072) (w 0x312418385cb005a 0xa6414b81950aba 0x3d404a82790112 0x13c0078053037a))) (q (q (w 0x14e05788be8073 0x22626385930f0d 0x3c26c8087037d 0x10c433c81a6815f) (w 0x8641078c7e81eb 0x43403e82830982 0x1b5c29f80fd0a8e 0x53427f82c703ae)) (q (w 0x3d407f894906a2 0x19e413c875b047e 0x7c21a86b10862 0x3c01c84d9010e) (w 0x44c44f407d815e 0x12041ad80bd016a 0x1f343ec80e301aa 0x43463d40d58f92)))) (q (q (q (w 0x72416386d701fa 0x5f403e81cb01aa 0x1b2421886790306 0x21c0578159086a) (w 0x1f6007803909b2 0x1d6c02580470ed9 0x11e027803900fa 0x134c1a084450d29)) (q (w 0x1a04273841f023e 0x1f3c3e487d9061e 0x55c379867f0dbe 0x2bc58b8110815f) (w 0xe433f86870a4e 0x11e023875f00fa 0xafc0c382230bdd 0x11c2ac8a1d15a6))) (q (q (w 0x11e03e804f001e 0x6bc3e786810f91 0x21c56984cb057e 0xbbc0ab86f30ab2) (w 0x56413c804f001e 0x30401c807d008e 0x1f4177804702b2 0x412007c03904f2)) (q (w 0x1ed201cc0a31126 0x11e22581a50766 0x86431280370c2d 0x1c2c661884f031a) (w 0x2f405a82c30582 0xed40ac8bd50cf2 0xdec114823f0862 0x5ca027c7af0f46))))) (q (q (q (q (w 0x213a03ec0a500b6 0x192c30b82f10432 0x2d4385843b01fa 0xed433c8631014a) (w 0x2be11f81590862 0xc402780c18eb6 0x21f2027c82b001e 0x1a4433c8631121e)) (q (w 0x28c18f40d5858e 0x13c3ad867f0d0e 0x38e08d8b568147 0x1c9c33d813701b1) (w 0x22fc06a8687016a 0x366163823f162e 0x1f5c62a81a50771 0xa0a07ac159003e))) (q (q (w 0x11a082c0bd033e 0x1eca023c159015e 0xc407a8047015e 0x11e051804f001e) (w 0x10c405780d50f69 0x364421c8846809f 0x126405280cb0312 0xc43ab82790086)) (q (w 0x1f5c007804709aa 0x1d1c40a8b488147 0x16cc1e384ab0b5a 0x1cfc2f581470f92) (w 0x1a3c62a88351122 0x1f4c43380a30d16 0x135404380310eae 0x512051c00f008e)))) (q (q (q (w 0x135401380430932 0x89416080d081ab 0xdec3c4834f0fe2 0x2c9419f870881a3) (w 0x1d7c1bd80d10fe2 0x135404384dd01a3 0x11c018875701aa 0x28e0518279001e)) (q (w 0x11c26a808708e5 0xf42043c0a3001e 0x28e3af844b01a2 0x28c21f80d101b9) (w 0x9e406a84d509ba 0x3c01880470eae 0x113c3eb40a3810e 0xefa051c0870146))) (q (q (w 0x100c446819104ae 0x3dc0558ab50a22 0x1b346ae40ab89aa 0x89407682c1164a) (w 0x1e2436f8731069e 0x3543af84dd0cfe 0x2ac2b980310eae 0x9e400780470146)) (q (w 0x643eb4031810e 0x9f200cc0870062 0xedc33c85b301be 0x13ec4b940318862) (w 0x13540188709032e 0x11c00c81590896 0x115a00cc76b001e 0x17da018c8c31436))))))))) (q (q (q (q (q (q (q (q (w 0x348c018404782be 0x2b540114031832a 0x157c24b836d0c26 0xc1c54f84428047) (w 0x282c13c888d0a2a 0xc2043c00f0032 0xc600c800f04f2 0x8fc2ce85b303a1)) (q (w 0x640ab82a113ca 0x14542d985f08147 0x158411f8a8d0b3a 0x28c150803113ca) (w 0x8c04384cb02ae 0xc600c800f0276 0xa2427d857b0ecd 0x21e33f87170a8e))) (q (q (w 0x14f451983950405 0x21e04c808718b6 0x654691893f0769 0x9e444684fb0af6) (w 0x2792051c67f0e2e 0x282c2a380a3047e 0x1d7c007801918b6 0x14545a988868157)) (q (w 0x814446853f072a 0x64c0c785610406 0x9e404380ab01a3 0x21e0188019001e) (w 0xa844f2823f0091 0x132c00c800f02ae 0x27940b081228093 0x21c00780490ebe)))) (q (q (q (w 0xc60ab82a10062 0x143c108819d1669 0xc600780190062 0x13ec2bd826d0145) (w 0x316c2a38a0b111a 0x9e433f871702b2 0x9e40688019001e 0x126018800f0032)) (q (w 0x252043cd230129 0xc400780191732 0xb7408d8dd68147 0x16742a4823f07ba) (w 0x2a3428a85f10b66 0x21c05181950ac2 0xa84265801f1746 0x9e402482ef02ae))) (q (q (w 0x28e00c800f0062 0x3c16e81611275 0xa142a440ab82b2 0x3460ab82a10b3a) (w 0x17cc0ca85611809 0x21c04a80d10b66 0x55c15080a30156 0x3c00c80490996)) (q (w 0x342024c03102b2 0x247426580470046 0x30ec2d98cd10316 0x84459a888b0be2) (w 0x7c0ac80490a1e 0x8e00780190062 0x8c018c57118b5 0x2c04786e6808f))))) (q (q (q (q (w 0x13c4548802b1622 0x11c28788c10126 0x2e00780230032 0x1b641b68563014d) (w 0x11e2005c0230016 0x185c2d080fd07ba 0xae0ab82a1047e 0xaa023c0010f45)) (q (w 0x12626581d70a76 0x21e00d83730e85 0x23e411842b11c1 0x16ec58d8bff09fd) (w 0x1a1c032808f1032 0x10d4358867f0dbe 0x16742188679020a 0xa8411f85a107d2))) (q (q (w 0x2d4492406582ae 0x142c52583f50332 0x184033830b09f6 0x208c58785830a9e) (w 0x7941148a030366 0x178c3e987d90f92 0x19e3af80230032 0xd4403380af00c9)) (q (w 0x21c07f81f10a82 0x1b7c38b86b105de 0x15c4265867f086a 0x8c005805f0ebe) (w 0x17e13c800f0032 0x2e52032c3231475 0x2c4423840679732 0x19429b808f8bbe)))) (q (q (q (w 0x8c005805f0126 0x1e3202fc00f0032 0x1f24023857701c6 0x8c02487d30fb2) (w 0x7c40158dc505ba 0x132c2a0808703ae 0x17c1b683010016 0x8fc50187c88057)) (q (w 0x1c5c15085a104da 0x1de41ee867f02ae 0x151c3ff89111672 0x8c00782790056) (w 0x23c02f800b0996 0x3c00c805f06da 0x5845e6400b8046 0x55c150815901ae))) (q (q (w 0x11e011814e8057 0x8c007802b039d 0x554027875a8057 0x2c01180470056) (w 0x8c03380c28057 0x6401580990016 0x120424f4049801e 0x14c06c877a80bf)) (q (w 0x1d7c11f806700ee 0x137429380990092 0x64015800b0046 0x177c21e4049801e) (w 0x10203bc0cb00cb 0x1063c38089044a 0x1dc3af81611521 0x22c15087b50082)))))) (q (q (q (q (q (w 0x1f643f4880302ae 0x2c0118019001e 0x1dd2020c0490056 0x92c1358d3d1426) (w 0x265416782d1078e 0x1f343e48481095e 0x3c02480410096 0x2e015800b0032)) (q (w 0xac00580670129 0x72005c019001e 0x12040b286e90d22 0x8c04987d90f9a) (w 0x82410583c70aba 0x64023884d0402 0x1c9a00ec00b001e 0xae40181610e72))) (q (q (w 0x17c3bd809f12ed 0x14c0b680fd093e 0x2c4400e802b058e 0xb2c11182090ebe) (w 0x213468480991286 0x9e402380930416 0x2c011800f0032 0x143c0ea820a803b)) (q (w 0x3c00c801d008e 0x13a005c00b0046 0x2c011875b02fa 0x645ba814e8017) (w 0x760058279001e 0x1c0b58b3d060d 0x64c18280308047 0x6245b98257080e)))) (q (q (q (w 0x2dd40d189570046 0x4a4053402389aa 0x63c018402b86f2 0xdb4183851503be) (w 0x2dd407b802b1292 0x64c43a402b89aa 0x2dcc2038257060a 0x5c2018c4d50312)) (q (w 0x13540188005000e 0x1c01582ee800f 0x2dd400e801f0046 0x2c13c800f0032) (w 0xc1c1a181c2800f 0xb441c80590b96 0x1354003850f0ed2 0x9e400780190016))) (q (q (w 0x2e2048dd6800f 0xb0416180b5198d 0x18d401b8b9b0436 0x1d944dc81e1173a) (w 0x19e411f8105119a 0x8a40ac80070862 0x2a408687ae801f 0x18d45cd80fd05e2)) (q (w 0x8fc007880f173a 0x1c21888cd0eb6 0x9a42b6400f9056 0x1c13c88e7025e) (w 0x1b9403d4019801e 0x763d781590f56 0x280c28685470c29 0x20f42d9809d057e))))) (q (q (q (q (w 0x176c6ae844b076e 0x1a1c2fd800f0452 0x233433f87310e2e 0x56421a86c90862) (w 0x1c41587650eb6 0x4f41788b288047 0x7401188070057 0x20ac0ba81590eca)) (q (w 0xc3ad8431119a 0xd54299401d800e 0x5ba011c1e112ca 0x33c46c8877016a) (w 0x106c011854b0aea 0x233438483b70a0a 0x8e21987050862 0xec22380e903fd))) (q (q (w 0x14d428283170a96 0x1cb426884191842 0x18a40c686ef0d46 0x1c1421a86c90e62) (w 0x66411488770866 0x23340f0821b033e 0x20f416182c10862 0x1432016c67f0d0e)) (q (w 0xb14016844b0046 0x56426e85fb107a 0x1dac3b2867f0d0e 0x20ac007801d0eb6) (w 0xbca00ec767000e 0xafc675823703fa 0x30842a3838915a6 0xf7c34386310e0a)))) (q (q (q (w 0x78433f84310866 0x7400c84cb0eca 0x1d6c00780070bf6 0x260c58f400f8eda) (w 0x760cf82808033 0x3e3ad8019001d 0x1db200cc0bd0039 0x2294279401d963e)) (q (w 0x18dc22580be8047 0xb0c11186210136 0x54001834f0f12 0xed4218867904fa) (w 0x26da00ac00f047e 0xb63e782d50342 0xb4018cc850e15 0x19e41a785fb04f2))) (q (q (w 0x1e2411382250862 0x124c005402d8272 0x2643af81c500aa 0x2e26e857304f2) (w 0x714511837f02d1 0xcc00583bd0ebe 0x3f403f810f0c32 0x84c5e0818d0c2e)) (q (w 0x31ec38580a5033e 0xb426e875b0582 0x10d444881810ae6 0x10c433c867f0e62) (w 0xafc3c48227044a 0x1c26d800f069e 0x76c07d85548017 0x18a428080170912))))))) (q (q (q (q (q (q (w 0x2e5c5c380810472 0x9f43e882e50f1a 0x23f40d0870b0502 0x3c2b9800704f2) (w 0x1bcc2188679069e 0x894219870502ae 0x1e3200bc789044e 0x1fc00a402d812e)) (q (w 0xb41608c7b173a 0x114422a82331562 0x5c04d876508b2 0xd3c2fd80070016) (w 0x10c433c84351122 0x89c1128223001e 0x24409a400b8f12 0x9e408c844b0ebe))) (q (q (w 0x2c00384d7001e 0x1d8444d8612802b 0x24400887650eba 0x54098800704f2) (w 0x10cc382800709ae 0xd3c005875b057e 0xd0c5e58c20802b 0x151c28885910eca)) (q (w 0x1d6c00a8ced144e 0x10cc3828007093a 0xd3c15f87890446 0x36f200bc00b001e) (w 0xb41628797022e 0x8cc6768ab10a8e 0x114422a875f002a 0x2c00b8119024e)))) (q (q (q (w 0x88c1128227057e 0x1e241a788910e0a 0x1c13c84350866 0x19da005c76b001e) (w 0x2f431181db044a 0x9f414082610102 0x35740d083b70a06 0x19fc39887cf18aa)) (q (w 0x1d8a00ac4310cf2 0x23340d782f11652 0x60406080150862 0x2c3b2801f02b2) (w 0xcec0a14015800e 0x35745d086fd07ba 0x8dc33f87310896 0x2f5431a8225046a))) (q (q (w 0x335200bc76502b2 0x289c0cb85110046 0xafc178849d0cee 0x10cc3828573002e) (w 0x18f43b281e109ba 0x60400a875b015e 0x2c00784350d92 0xc2005c76b000e)) (q (w 0x56218867904f2 0x239c097826711b5 0x8e4cd8c8a802f 0x135c00b80150eb5) (w 0x56005800704f2 0x143c01184db11e5 0x3c0038279002a 0x89c46e400b8016))))) (q (q (q (q (w 0x1e2413e8281059e 0x19e433f868705ea 0x2c3b640158862 0x1d6c33f8687162e) (w 0x8e4a18bac802f 0x5640ba802b1019 0x1d943ad8c3b036e 0x1c0058431119a)) (q (w 0x70433b402b802e 0x118a016c1990e12 0x2f2437e86b90676 0x291c1f74031844a) (w 0xa0403e821e8067 0x214419f80330332 0x46c0188bd50bfa 0x10c433c88cd08ba))) (q (q (w 0x16fc6ae84350d92 0x19fc39885eb0b7a 0x3a4525806a8063 0x132c05e80b5070a) (w 0x2234140821f03c6 0xcc0dc8199005a 0x2cac19f8a5317aa 0x16fc2de80310f9a)) (q (w 0x35741dc85eb09f6 0x1f640e782dd0f96 0xac26e857304f2 0x233433f87310006) (w 0x10d436484310cf2 0x2c00784330e0a 0x1d940ac801f02ea 0x30a2018c017000e)))) (q (q (q (w 0x894529862905fa 0xde31a8bd5046e 0x1cb428482fd0b89 0xb0c16086290e02) (w 0x35742f5802d006e 0x78433f87310fee 0x3cc00c8966805b 0x2bac31486ef09a2)) (q (w 0xb2400cc225044e 0x13c0168b1f058e 0x13742b9803103c2 0x18c433c80030056) (w 0x7c005800f0862 0x5c003876502b2 0xb240578018803f 0x1ecc0788b1f058e))) (q (q (w 0x1d9400f87d7103e 0x19e4001802b09ba 0x1c00584310c62 0x72001c01702b2) (w 0x30842a38c110446 0x1d9421987050eb6 0x3c13c89170996 0xc01580070016)) (q (w 0xbb40c040038eb2 0xbb400140078006 0x2e61d882a8007 0x1c005802f01cd) (w 0x2e5be83c0800f 0x40018c3b000d 0x60018c3b0eae 0x1f1a001c55b0b1d)))))) (q (q (q (q (q (w 0x2003c8d113d6 0x345c000400f8546 0x660f58000802f 0x200ec1ef0001) (w 0x4b4000401f90f6 0xb609280008057 0x2017c00f03cd 0xbac000403185d2)) (q (w 0xee15c8000806f 0x2020c2bb0001 0xadc0004047856a 0x12e00788aa8093) (w 0x2027c12b0001 0x2d1c00040539456 0x166638800080ab 0xb5202fcb6d0001))) (q (q (w 0x3c08a4067801e 0x1de57d800080d7 0x203dcdad0001 0x25e4000407d949a) (w 0x21e12a800080ff 0xf2000c95d0001 0x3c46f403d801e 0x3e00780148113)) (q (w 0x2040418b230b41 0x112c0b340158162 0x1e943d587b302fe 0x4fc47040818f5e) (w 0xae01580088107 0x22e146803d02b5 0x2f2413e824119b1 0x10dc45b866310c6)))) (q (q (q (w 0x23e0ab862b136e 0x5405b822703b5 0x192414686930116 0x18ac4db82a1086a) (w 0x8543c4401582ae 0x320200ac08f002a 0x1746a8408f8532 0x1e2404589b70502)) (q (w 0x55c31584350c92 0x192404540918342 0x32fc140408b886a 0x18ac4db87891782) (w 0x242049c05d02ae 0xd0401940918a4e 0x1cc417a85e90bd6 0xf1c32940338d0e))) (q (q (w 0x16c62683c3012b 0x68400a8756812f 0x16d401940158ec6 0x1d5c04887628067) (w 0x224404140918eb2 0x24400a40838d62 0x1a140f640158eb2 0x246218886108ce)) (q (w 0x24e04982170f11 0x24c204dc2170501 0x151c299803f1ad2 0xbd428982bf19da) (w 0x8440cb821309e6 0xfe11382250446 0xfc11089b703b5 0x136c4158789044e))))) (q (q (q (q (w 0x1c1433c867f0d0e 0x233405b80b10866 0xa34218886102b6 0x1d5c00a80930eca) (w 0xfe41581410eb2 0x2d62049c0e50ebd 0x2f0c3768bc9099e 0x2ec032875e813b)) (q (w 0x1682032c28d014a 0x75c1ee822104f6 0x1b6465d89b10996 0x55c1508431119a) (w 0x335a03ac0a500ea 0x2f0c17a80670472 0x19e401881f0202 0x89c019809d1001))) (q (q (w 0x27403387e8813b 0x3f4112822700ea 0x1a44150815b0f12 0x19fc0ab80b70c92) (w 0x137414684350862 0x19404985730a4e 0x1d5c415803f002a 0x27240354065928e)) (q (w 0x274c1ae835900cf 0x8a440784410612 0x2dc05880a50f12 0x54c0ad86910d62) (w 0x10d43248b6b0ebe 0xfc0328431051a 0xc62035c94700a2 0x274c10781ab066e)))) (q (q (q (w 0x1daa03aca831006 0x13743c482270066 0xd6450640338cfe 0x1db2049c8010e9a) (w 0x136c48b85730066 0x19401f801500d6 0xe4c14640338eae 0x5404c803280cb)) (q (w 0x54032803280d7 0xf94033880280cb 0xc243af8b0903d2 0x57404b8c4d00d6) (w 0x1b24448869101fa 0xcc21a84310122 0x17402d8015007e 0x592032c06500c6))) (q (q (w 0xd46ca8009084e 0x1bc3b540678036 0x136c270875f0176 0x1c2035c4db122e) (w 0x1ac3b6876101a6 0x2ec01f882b051a 0x19426d84e10ebe 0x563ab80150066)) (q (w 0x1a443c48bbf0535 0x543ac40338862 0xfe5df861c802b 0x88200ac0310029) (w 0x2f040cd865b005e 0xbe4668739044a 0x1ea005c0950015 0x30ec00a406586ee)))))))) (q (q (q (q (q (w 0xdcc0004015806e 0x2b745f485408003 0x6542d18049039a 0x9d4490892d0c26) (w 0x156400980a10022 0x14545834011802a 0x4e50581df0986 0x1263ab84bb00a1)) (q (w 0x3e3c48225001d 0x2fd2028c06114a1 0x2d3418e8ad71ad6 0x135455d8a0500fa) (w 0x3aa030c0150062 0x1f400f81950656 0x1354030805f00ca 0x342374061802a))) (q (q (w 0x1564291888b0376 0x4cc02386dc801b 0x159c00683d71286 0x1eca006c061002a) (w 0x2882023c5590072 0x5418388bb0076 0x24626a81a280d7 0x48204ac3fd13f9)) (q (w 0x6c1b98ad9009e 0xf40264097802a 0x18c02e8248807b 0xd3c1468467076a) (w 0x18e08e805d802a 0x27621880c50ec5 0x1d5c01880630eb1 0x2fd45028bda80c7)))) (q (q (q (w 0x27e00a8031003e 0x20e4456801711ad 0x27c002832b16e6 0x404a8008800b) (w 0x600a801b06e6 0x5e01b8d8b00c5 0x10c425d80c50fbd 0xd601a87ba80c7)) (q (w 0xb432086df00cd 0xff44d8834c80cf 0x4a03cc01500f2 0x5426a803103e6) (w 0x9c02c801e8027 0x5426a83fd126e 0x26a401d8a04812b 0x30fc070882c8077))) (q (q (w 0x23443e18c430f72 0xc2402480bb0f8a 0x2b5c0ca81c71072 0x1f44ed805f00d6) (w 0x5426a875700c2 0x147a02fc0950ebe 0x1f1c46887c30452 0x24402480bb0f16)) (q (w 0x1d7c00a875700be 0xec0424049812a 0x349a035c01509aa 0x260c68a82d90cce) (w 0x20e40cb84fb128e 0x24183832515ae 0x100c053837906da 0x1240488ab5005a))))) (q (q (q (w 0x1d7c01d806b00be 0x1d5c26a8013012a 0x2b4a009c0150062 0x165459780770ac2) (w 0xb600b80151626 0xff44d2805915c9 0x31fa01dc015002e 0x12669f835700d2)) (q (w 0x1bda02cc01300c5 0x32ac692405f8106 0x17c34084d30dda 0x1ed43d587a51a16) (w 0x5422e852700b2 0x4c016803b0ebe 0x1994028868080b3 0x1e940bf822900be))) (w 0x2ec40e80b5017a 0x1174293801500b2 0x14601d875f0026 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129207314866383),(1,1085496716772876464),(2,39050758172415139412716966587491500146),(3,76171477184652579866853408),(5,7140032175111602573850859667570720),(6,1139543212648227023),(7,563012629275394080),(8,76473708761182573487120590),(9,1058472920723210272),(10,115),(11,152),(12,15772000427),(13,14698537099),(14,15771984011),(15,98415552807026),(16,118211728761036),(17,5111783787106199810167836115632335),(18,1121514519010885746),(19,1058472920454586482),(20,118207768846450),(21,120406926311558),(22,16980582635),(23,1072088114355622589693956309002),(24,183),(25,27448549408),(26,337599158723443626805151525707483686625302),(27,159),(28,76473450484247536100630560),(29,15772377303),(30,4361027581835265145142045913112599),(31,792319407432034448488295260166),(32,1400987),(33,1058472920454709362),(34,131953609588768),(35,626472622171607602415481913374),(36,4665464295145404547839949078257686),(37,86322065752154),(38,7932662951678455308314),(39,120410080436338),(40,41377089729008397698663672610956959776),(41,120410617757835),(42,136904365744242),(43,72845898136035275971076235),(46,30238717501462),(48,139103993389263),(49,8486430045668349566998),(50,129207784562827),(51,3200499981825835504651101693606831263276326934),(54,1657454962584191024),(55,8080218887670598983702),(56,562967547687878671),(57,968389382498361479),(58,249954599148662771660113297470406329000846083202596870),(60,1121523315506864282),(61,129207784521867),(63,132506923581613),(64,5030631862445306645701835107262494),(67,124259243548786),(68,4206132396423546994706),(69,3911173644626761605134),(70,76473450389659305246900256),(71,136905372278937),(73,5111781304274096440005964402909198),(75,1121528814138777807),(76,15503909071),(77,1396146124343132175),(78,15435489302),(80,9335137998015014060238),(86,581898014790398278840720031775),(89,623986767163104373684826267674),(92,623991301078208245861194129434),(99,5050859798153757737660648685559834),(100,968387733029568626),(102,508963938403745824),(109,1139543211574140983),(119,986350994248163351),(124,1139543212648259791),(129,2029313002488157388822),(132,120410952900755),(154,5132063720829772909830683879923826),(164,15054128499943426088992),(165,76473450479741743960539250),(168,37783396497502135961477152),(171,420),(173,1288047087694594062),(177,6912663574),(178,193520221159456),(187,131956831207456),(188,2914833282518483197974),(189,1080990366620844071),(194,23112760260770772640990453936902388735205100011552),(212,9187564043225575850098),(214,708172734943746073946409402399),(216,1080990368232030240),(218,626470505997930909003099815968),(238,1121523862712033394),(249,1121520566727778418),(264,139104395567159),(295,47832447057951),(326,17594266599438),(361,43435876941838),(421,118211392774279),(423,491552),(436,9150643533480057020530),(439,8634067138824708964486),(465,2029367045683685801998),(510,120410953375858),(536,432),(537,416),(538,428),(539,424),(597,1099007517198532722),(605,43432857034774),(618,129208120270962),(624,1040455773166624950),(661,22669388493836525815160855),(695,9298244509318241714380),(728,124258908258418),(737,7707625170669437038695704552898632),(740,139104933027954),(761,1121530463137374361),(789,3449143),(804,3514655),(831,413),(855,3481935),(889,3449191),(895,1450016),(900,8121024600),(912,36573843330943218669125664),(958,118211795402866),(964,393248),(989,1117019163639873575),(1045,1966112),(1067,118211460325511),(1088,8892366588004559020166),(1096,3514721),(1114,120410953269362),(1115,3481903),(1128,1117010367546597430),(1130,3416445),(1140,1062978720179241074),(1157,3481969),(1179,1017933926738837618),(1185,132505379938511),(1187,13825720335),(1209,1058473471284396146),(1217,1966129),(1240,120410617782426),(1247,68725584314442),(1257,1504245711217672223),(1264,1585333594590093344),(1269,68725584363552),(1277,114363102478471),(1316,43432857034778),(1321,4132543606551738744881),(1322,544997684231733280),(1345,9298212975317508284491),(1361,1135026966689980494),(1413,1085496717980852429),(1417,136901345615986),(1431,1139547607003398258),(1433,1121520566459342962),(1437,1121528814138876018),(1445,120410952753266),(1458,1049459124130234482),(1495,68725584298016),(1500,132506990542880),(1501,36573289906100810423828520),(1503,175930249486368),(1530,1040455772025569414),(1563,6174736416),(1565,1294369),(1569,927841589400092687),(1599,1035941176207327271),(1602,15436529703),(1628,1085496716705767594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f8c0bd80bb02f1 0x1d7c02880598f5e 0x11602280130076 0x191c2a0890b00d9) (w 0xdcc05681ad0082 0xec3af89830eae 0x6c00489fb078e 0x1141b98015009e)) (q (w 0x1d72020c7590ece 0x2ec04b8c8502f2 0x1043ab803b0ebe 0xc43ac80130062) (w 0x2ec11480488083 0x1d7c02c80810ebe 0x4c22e80150076 0x40a022c7590082))) (q (q (w 0xd405d80ad01fa 0xd6000875f0176 0x1ebc3d9844b14a9 0xf1c4fd40498f56) (w 0x1efc00484fd019a 0xd43e288d10f86 0x13c000875f0092 0x5402283730036)) (q (w 0x18a01ac0410026 0x1263af80458176 0x1ed2028c0130076 0x1eac02381a1001e) (w 0xec3af801500a2 0x1d640098041006a 0x2b403381ac801f 0x2ec00a8373009e)))) (q (q (q (w 0x1d5c000875f01f2 0x1d640208035001e 0x93c3af40018062 0x1e00387bc801f) (w 0x200440f803d02c5 0x1840a540139016 0x1eec0c24035802a 0x132c00a87c51016)) (q (w 0xee01a802d0142 0xec01cc5590071 0xb401a80110ebe 0x1d7c01c876a8023) (w 0xb40008011001a 0x5459d400d9056 0x149c04587628023 0x1d644158011128e))) (q (q (w 0xddc00f8024805b 0x32e42a0834b0042 0x2c4c0ca80190aba 0x20ac00a8017011e) (w 0x1d7c05d809c8033 0x440168019004b 0x463ab87591056 0x274c3f48aa30bfd)) (q (w 0x19d433886af11aa 0x144c4b981970506 0x16cc0ca82350a8e 0xda42d888e906a2) (w 0x10e400e807b0956 0x2945fa80090612 0x1fc0218027010e 0x27aa00cc01509aa))))) (q (q (q (q (w 0x1fa43f3801d8896 0x1d7c05d84bb0fba 0x3441580010032 0x89c39040198022) (w 0x27ac3c482d30bca 0x310c3e38baf02a2 0x643de87c50f72 0x20ac2b980010a4e)) (q (w 0x1200cc011001a 0x642708b0b00ca 0x400a84d500fe 0xcc0a440059056) (w 0x9f200cc80d0fbe 0x64013c1a10112 0x18ac0588225044e 0x18c3c4834f1122))) (q (q (w 0x149c009843502ae 0x22440a44013802a 0x1ee43e384350066 0x4c02440198f8a) (w 0x1400680010032 0xf5400140138022 0x17411180a50192 0xba001c0150f12)) (q (w 0x16fc085810700e2 0x1f1c0a8804d0862 0xc3de87bf0f8a 0x20ac2b980010a4e) (w 0x4c0088005001a 0x1fe400e880c8007 0x4e05d81631016 0x14001875f000e)))) (q (q (q (w 0x1d5c008800d0002 0xa400b40018062 0x30ec0004003802a 0x42401580788003) (w 0x1600a80171696 0x5402a80db165d 0x16002800e800f 0xdbc02983950951)) (q (w 0xff40848937003e 0x540f980171696 0x3bc0b18176801b 0x15ba008c005002a) (w 0x12c4d8888116ca 0x2d2c1fe88b5001a 0x5426b81f308ba 0x1d7c0118044801b))) (q (q (w 0x7cc0088007001a 0x400a800509ae 0x17cc0ca40058eb2 0x143c0ee85c90422) (w 0x6a2003c017002a 0x251a006c0150dfe 0xa3436f805b0016 0x343af80bb0cfe)) (q (w 0x4415850f000e 0x8445974007800a 0x2ee2005c01500aa 0x274a006c5c30a8e) (w 0x274a008c7e91506 0x1abc52487890a56 0x14b41104019886e 0x31fc27489bf02ba)))))) (q (q (q (q (w 0x1f7c3ee87e1018e 0xf740088bbf0032 0x294220843d0612 0x19fc343801500c6) (w 0x1abc45b81570de6 0xdac02b4011886e 0x2623d81950012 0x59461b833d0019)) (q (w 0x215c1c1876d0012 0x178c00880211286 0x23c001800b00aa 0x1b7c00a8b33002e) (w 0x10cc46a84d70cfe 0x1400380011056 0x1d5c3ac8007004a 0x2943be808c8007))) (q (q (w 0x264415805d002a 0x172002c759001e 0x1e3ac801501de 0x20443f380690125) (w 0x294c5dd87088013 0xb4c4f08075177e 0x1abc33f86df0d0e 0x89c11280b70162)) (q (w 0x1fa2005c4370f12 0x56c00587dd007e 0x1e2405b867f0d0e 0x57405987dc8017) (w 0x24214800b00d2 0x10d4324805d014a 0x20ac2b984dd0006 0x2640008005000e)))) (q (q (q (w 0xe8a002c759001e 0x5449b8235128e 0x54077800109ae 0x1cc00f4007800a) (w 0xff449b80070036 0x1426b8017002a 0x58c40540078002 0x1c3af80bb00de)) (q (w 0x1e3ac8003000a 0x6c405280150369 0x20aa004c4d700c6 0x3c00a8009026a) (w 0x1c00180050002 0x26c14640018eb2 0x2e401f880c8013 0x2e33f86870ff2))) (q (q (w 0x2c3158015004d 0x89c00480b1016e 0x1d7c3c482f5044a 0x18ac33f86870026) (w 0x14003800102ae 0xc43ab87590006 0x371876 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h23 h28 h32 h55 h59 h61 h72 h95 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1103 82),Z2106,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2332 48),Z3596⟩,⟨Z622,(R u98 Z1735 98),Z2655,Z3800⟩,⟨(R u48 Z790 48),(R Z1903 u97 97),(R (R Z2883 u55 55) u64 64),Z3936⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2151 98),Z3323⟩,⟨(R Z509 u66 66),(R Z1445 u96 96),(R Z2376 u112 112),Z3644⟩,⟨Z652,Z1780,(R Z2696 u114 114),Z3832⟩,⟨(R u23 Z935 23),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3964⟩⟩,⟨⟨(R u65 Z221 65),Z1251,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3460⟩,⟨Z536,(R u32 Z1501 32),(R u48 Z2450 48),Z3704⟩,⟨Z703,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨(R u18 Z983 18),(R (R Z2008 u111 111) u119 119),Z2981,Z4045⟩⟩,⟨⟨(R u23 Z316 23),(R u18 Z1297 18),Z2285,Z3539⟩,⟨Z560,Z1545,Z2604,Z3759⟩,⟨(R Z747 u31 31),(R Z1874 u33 33),Z2788,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u23 Z1038 23),Z2067,(R Z3017 u114 114),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4155,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),(R Z2114 u97 97),Z3222⟩,⟨(R u1 Z426 1),(R u95 Z1372 95),(R u48 Z2342 48),Z3615⟩,⟨Z632,Z1746,(R Z2670 u50 50),Z3808⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),(R u34 Z1911 34),Z2901,Z3940⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u23 Z1191 23) 32),Z2170,Z3328⟩,⟨Z517,Z1455,(R Z2381 u112 112),Z3668⟩,⟨Z659,Z1790,Z2706,Z3847⟩,⟨Z951,Z1958,Z2958,Z3971⟩⟩,⟨⟨(R u65 Z232 65),(R Z1260 u17 17),(R u48 Z2228 48),Z3465⟩,⟨Z543,Z1507,(R (R u48 Z2460 48) u64 64),Z3722⟩,⟨Z718,(R u98 Z1837 98),Z2755,Z3882⟩,⟨(R u82 Z1007 82),(R u48 Z2013 48),Z2992,Z4053⟩⟩,⟨⟨(R u23 Z320 23),(R u82 Z1319 82),(R Z2302 u61 61),Z3559⟩,⟨(R Z590 u28 28),(R u127 (R u95 Z1592 95) 127),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z751,Z1881,Z2795,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1057,Z2080,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1424,Z2354,Z3619⟩,⟨Z638,Z1764,Z2679,Z3816⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z2191 u59 59),Z3339⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3686⟩,⟨Z666,(R Z1795 u97 97),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R (R Z964 u81 81) u87 87),(R Z1979 u55 55),(R (R Z2964 u123 123) u125 125),Z3978⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R u48 Z2235 48),Z3491⟩,⟨Z548,(R u32 Z1515 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨Z722,Z1852,Z2768,Z3886⟩,⟨(R u82 Z1011 82),(R u48 Z2028 48),Z2998,Z4060⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨Z612,(R u32 Z1620 32),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u95 Z767 95),Z1888,(R Z2805 u114 114),Z3919⟩,⟨(R (R Z1070 u81 81) u87 87),Z2091,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1141 23),(R u34 Z2131 34),Z3317⟩,⟨(R u65 Z452 65),Z1440,Z2364,Z3635⟩,⟨Z646,(R Z1770 u33 33),Z2690,Z3827⟩,⟨(R u23 Z922 23),(R u98 Z1938 98),Z2932,Z3957⟩⟩,⟨⟨(R u1 Z206 1),Z1239,Z2211,Z3424⟩,⟨Z530,(R u95 Z1485 95),(R u63 Z2399 63),Z3692⟩,⟨Z671,(R u34 Z1801 34),Z2733,Z3866⟩,⟨Z970,Z1991,Z2969,Z4038⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1285 u81 81),(R u48 Z2242 48),Z3500⟩,⟨Z556,Z1533,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3745⟩,⟨Z726,Z1866,Z2781,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u23 Z1025 23),(R (R Z2059 u72 72) u112 112),Z3010,Z4064⟩⟩,⟨⟨Z406,Z1341,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R Z616 u108 108),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R u48 Z781 48),Z1898,Z2878,Z3929⟩,⟨(R u18 Z1083 18),Z2097,(R (R Z3123 u108 108) u128 128),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2109,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u48 Z2333 48),Z3602⟩,⟨Z628,(R u98 Z1736 98),Z2656,Z3801⟩,⟨(R u48 (R u32 Z793 32) 48),Z1905,(R (R Z2884 u55 55) u64 64),Z3937⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u98 Z2152 98),Z3324⟩,⟨(R Z510 u66 66),Z1447,(R Z2377 u112 112),Z3651⟩,⟨Z653,Z1781,(R Z2697 u114 114),Z3835⟩,⟨(R u23 Z936 23),(R u98 Z1949 98),Z2946,Z3965⟩⟩,⟨⟨(R u65 Z226 65),Z1254,(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨Z539,(R u32 Z1502 32),(R (R u48 Z2456 48) u64 64),Z3706⟩,⟨Z707,(R u98 Z1826 98),(R Z2751 u125 125),Z3879⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),(R Z2989 u50 50),Z4046⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1305 18),(R Z2297 u61 61),Z3540⟩,⟨Z562,Z1546,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R Z748 u31 31),(R Z1875 u33 33),Z2789,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u23 Z1039 23),Z2070,Z3071,Z4110⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u82 Z1115 82),(R Z2115 u97 97),Z3223⟩,⟨(R u65 Z437 65),(R u95 Z1379 95),(R u48 Z2343 48),Z3616⟩,⟨Z633,Z1751,(R Z2671 u50 50),Z3809⟩,⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z3944⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),Z2172,Z3333⟩,⟨Z518,Z1464,(R u63 (R u48 Z2385 48) 63),Z3670⟩,⟨Z663,Z1791,Z2710,Z3848⟩,⟨Z952,Z1962,(R (R Z2959 u123 123) u125 125),Z3975⟩⟩,⟨⟨(R u65 Z233 65),Z1265,(R u48 Z2229 48),Z3467⟩,⟨Z545,Z1510,Z2488,Z3724⟩,⟨Z719,(R u98 Z1838 98),Z2756,Z3883⟩,⟨(R u82 Z1008 82),(R u48 Z2016 48),Z2994,Z4054⟩⟩,⟨⟨(R Z322 u8 8),(R u82 Z1323 82),Z2307,Z3560⟩,⟨Z592,(R u127 (R u95 Z1595 95) 127),Z2623,Z3765⟩,⟨(R u95 Z756 95),Z1882,Z2799,(R (R Z3916 u8 8) u72 72)⟩,⟨Z1058,Z2083,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4161,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1130 23),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z447 65),Z1429,Z2361,Z3620⟩,⟨Z639,Z1765,Z2680,Z3817⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z2911 u128 128),Z3951⟩⟩,⟨⟨Z194,(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z2193 u59 59),Z3341⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3688⟩,⟨Z667,(R Z1796 u97 97),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R (R Z965 u81 81) u87 87),(R Z1982 u55 55),Z2965,Z3979⟩⟩,⟨⟨Z244,Z1277,(R u48 Z2236 48),Z3493⟩,⟨Z551,(R u32 Z1516 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3738⟩,⟨Z723,Z1854,(R Z2776 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u82 Z1012 82),(R Z2034 u8 8),Z3001,Z4061⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u82 Z1331 82),(R Z2324 u111 111),Z3575⟩,⟨(R Z613 u108 108),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R Z772 u111 111),Z1892,Z2859,Z3923⟩,⟨(R (R Z1072 u81 81) u87 87),Z2093,(R (R Z3119 u123 123) u128 128),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2134 34),Z3318⟩,⟨Z486,(R Z1441 u96 96),Z2365,Z3639⟩,⟨Z648,Z1777,Z2691,Z3829⟩,⟨(R u23 Z924 23),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨(R u1 Z207 1),Z1242,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3437⟩,⟨Z531,(R u95 Z1487 95),(R u63 Z2401 63),Z3696⟩,⟨Z694,(R u34 Z1802 34),Z2745,Z3868⟩,⟨(R u18 Z971 18),Z1997,Z2972,Z4039⟩⟩,⟨⟨Z300,(R Z1286 u81 81),Z2247,Z3517⟩,⟨Z557,Z1534,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3749⟩,⟨Z729,Z1867,Z2782,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u23 Z1027 23),(R (R Z2063 u72 72) u112 112),(R Z3013 u114 114),Z4103⟩⟩,⟨⟨(R u1 Z408 1),Z1355,Z2329,Z3589⟩,⟨(R Z617 u108 108),(R u34 Z1719 34),Z2647,Z3793⟩,⟨(R u48 Z784 48),(R Z1899 u97 97),(R (R Z2880 u55 55) u64 64),Z3930⟩,⟨(R u18 Z1087 18),Z2100,Z3177,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),(R Z2111 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z423 1),(R u95 Z1368 95),Z2339,Z3613⟩,⟨Z630,(R u98 Z1739 98),Z2664,Z3803⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1906 34),Z2897,Z3938⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R u23 Z1184 23) 32),(R u98 Z2160 98),Z3325⟩,⟨Z512,Z1452,(R Z2378 u112 112),Z3661⟩,⟨Z654,Z1782,(R Z2699 u114 114),Z3837⟩,⟨Z937,(R u98 Z1950 98),Z2947,Z3969⟩⟩,⟨⟨(R u65 Z227 65),(R Z1256 u17 17),(R u48 Z2224 48),Z3463⟩,⟨Z541,(R u32 Z1503 32),(R (R u48 Z2458 48) u64 64),Z3716⟩,⟨Z710,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3880⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),(R Z2990 u50 50),Z4048⟩⟩,⟨⟨Z318,(R u18 Z1306 18),(R Z2299 u61 61),Z3542⟩,⟨Z564,(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R Z749 u31 31),(R Z1877 u33 33),Z2793,(R (R Z3913 u8 8) u72 72)⟩,⟨Z1043,Z2076,Z3085,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4157,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1120 82),(R Z2116 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u95 Z1384 95),(R u48 Z2344 48),Z3617⟩,⟨Z634,Z1754,(R Z2673 u50 50),Z3810⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z3945⟩⟩,⟨⟨Z139,(R u32 Z1200 32),Z2174,Z3335⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3680⟩,⟨Z664,Z1792,Z2719,Z3849⟩,⟨Z953,Z1965,(R (R Z2960 u123 123) u125 125),Z3976⟩⟩,⟨⟨(R u65 Z237 65),Z1268,(R u48 Z2230 48),Z3488⟩,⟨Z546,(R u32 Z1512 32),Z2499,Z3726⟩,⟨Z720,(R u98 Z1841 98),Z2761,Z3884⟩,⟨(R u82 Z1009 82),(R u48 Z2019 48),Z2995,Z4055⟩⟩,⟨⟨Z341,(R u82 Z1325 82),Z2309,Z3561⟩,⟨Z594,(R u127 (R u95 Z1598 95) 127),Z2630,Z3773⟩,⟨(R u95 Z758 95),Z1886,(R Z2802 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨Z1059,(R Z2088 u33 33),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1132 23),(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨(R u65 Z449 65),Z1430,Z2362,Z3632⟩,⟨Z643,(R Z1768 u33 33),Z2681,Z3823⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z2912,Z3955⟩⟩,⟨⟨(R u1 Z195 1),Z1235,(R Z2195 u59 59),Z3384⟩,⟨Z528,(R u95 Z1474 95),(R u63 Z2396 63),Z3689⟩,⟨Z668,Z1799,(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R (R Z966 u81 81) u87 87),(R Z1983 u55 55),Z2966,Z3980⟩⟩,⟨⟨Z281,Z1280,(R u48 Z2240 48),Z3495⟩,⟨Z554,Z1525,Z2525,Z3739⟩,⟨Z724,Z1855,(R Z2778 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1021,Z2040,Z3003,Z4062⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨(R Z614 u108 108),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2643 u119 119),Z3789⟩,⟨Z777,Z1893,Z2872,Z3924⟩,⟨(R u18 Z1077 18),Z2094,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2137 34),Z3319⟩,⟨Z497,(R Z1442 u96 96),Z2374,Z3641⟩,⟨Z650,Z1778,Z2692,Z3830⟩,⟨Z926,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3445⟩,⟨Z532,(R Z1498 u125 125),(R u63 Z2402 63),Z3697⟩,⟨Z695,(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨(R u18 Z974 18),(R (R Z2005 u111 111) u119 119),Z2977,Z4040⟩⟩,⟨⟨(R u23 Z314 23),Z1288,Z2276,Z3524⟩,⟨Z558,Z1535,Z2594,Z3756⟩,⟨Z735,Z1868,Z2783,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1032,Z2064,(R Z3015 u114 114),Z4104⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2330 48),Z3591⟩,⟨Z618,(R u34 Z1720 34),Z2652,Z3794⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1900 u97 97),(R (R Z2881 u55 55) u64 64),Z3934⟩,⟨(R u18 Z1089 18),Z2102,Z3196,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R Z2112 u97 97),Z3220⟩,⟨(R u1 Z424 1),Z1370,(R u48 Z2341 48),Z3614⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2665,Z3806⟩,⟨Z804,(R u34 Z1910 34),Z2898,Z3939⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u23 Z1187 23) 32),(R u98 Z2163 98),Z3327⟩,⟨Z513,Z1453,(R Z2379 u112 112),Z3665⟩,⟨Z657,Z1789,Z2700,Z3841⟩,⟨(R Z941 u17 17),Z1955,Z2948,Z3970⟩⟩,⟨⟨(R u65 Z231 65),(R Z1259 u17 17),Z2226,Z3464⟩,⟨Z542,(R u32 Z1504 32),(R (R u48 Z2459 48) u64 64),Z3719⟩,⟨Z716,(R u98 Z1829 98),Z2753,Z3881⟩,⟨(R u82 Z1000 82),Z2011,(R Z2991 u50 50),Z4049⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1316 82),(R Z2300 u61 61),Z3543⟩,⟨(R Z588 u28 28),(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R Z750 u31 31),Z1880,Z2794,(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z1048 u17 17),Z2077,(R (R Z3092 u59 59) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4158,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),(R u48 Z2345 48),Z3618⟩,⟨Z637,Z1763,Z2678,Z3813⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨Z176,(R (R (R Z1229 u72 72) u87 87) u96 96),Z2179,Z3337⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3684⟩,⟨Z665,(R Z1794 u97 97),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z963,Z1971,(R (R Z2961 u123 123) u125 125),Z3977⟩⟩,⟨⟨(R u65 Z238 65),Z1271,Z2231,Z3489⟩,⟨Z547,(R u32 Z1513 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z721,(R Z1850 u108 108),Z2767,Z3885⟩,⟨(R u82 Z1010 82),(R u48 Z2025 48),Z2997,Z4059⟩⟩,⟨⟨Z344,(R u82 Z1328 82),Z2320,Z3572⟩,⟨Z597,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2636,Z3774⟩,⟨(R u95 Z762 95),Z1887,(R Z2804 u114 114),Z3918⟩,⟨Z1069,(R Z2089 u33 33),Z3112,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1135 23),(R u34 Z2128 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z450 65),Z1436,Z2363,Z3633⟩,⟨Z645,(R Z1769 u33 33),Z2682,Z3826⟩,⟨Z917,(R u98 Z1937 98),Z2922,Z3956⟩⟩,⟨⟨(R u1 Z205 1),Z1236,(R Z2196 u59 59),Z3422⟩,⟨Z529,(R u95 Z1475 95),(R u63 Z2398 63),Z3690⟩,⟨Z670,(R u34 Z1800 34),Z2732,Z3863⟩,⟨(R (R Z969 u81 81) u87 87),(R Z1984 u55 55),Z2968,Z4034⟩⟩,⟨⟨Z283,(R Z1282 u81 81),(R u48 Z2241 48),Z3496⟩,⟨Z555,Z1532,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3741⟩,⟨Z725,Z1860,(R Z2779 u50 50),(R (R Z3897 u8 8) u72 72)⟩,⟨Z1023,Z2043,Z3004,Z4063⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R Z615 u108 108),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨(R u32 Z780 32),Z1894,Z2875,Z3928⟩,⟨(R u18 Z1081 18),Z2096,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u98 Z2148 98),Z3321⟩,⟨Z498,(R Z1443 u96 96),Z2375,Z3642⟩,⟨Z651,Z1779,Z2693,Z3831⟩,⟨(R u23 Z934 23),(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R (R Z2220 u108 108) u123 123),Z3456⟩,⟨Z534,Z1500,(R u48 Z2446 48),Z3703⟩,⟨Z698,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨(R u18 Z982 18),(R Z2006 u111 111),Z2978,Z4044⟩⟩,⟨⟨Z315,(R u18 Z1293 18),Z2281,Z3536⟩,⟨Z559,Z1536,Z2598,Z3758⟩,⟨Z746,Z1872,Z2787,(R (R Z3907 u8 8) u72 72)⟩,⟨(R u23 Z1037 23),Z2065,(R Z3016 u114 114),Z4108⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u48 Z2331 48),Z3595⟩,⟨Z621,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2653,Z3799⟩,⟨(R u32 Z789 32),(R Z1901 u97 97),(R Z2882 u55 55),Z3935⟩,⟨(R u18 Z1094 18),Z2103,(R (R Z3198 u61 61) u64 64),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
