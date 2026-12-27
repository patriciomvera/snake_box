import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (lf 18144022470681) (lf 12953542829) (lf 1013431976714764496)) (node (node (lf 9887797121271134789642) (lf 86871887822876) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 56628540137479) (lf 5973286921) (lf 1941613)) (node (node (lf 3422773267) (lf 11677679662) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417126) (lf 53331750412361) (lf 136905574121688)) (node (node (lf 6789122479188201341064) (lf 131955220676686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515701) (lf 122059885166742) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3342709) (lf 4764852231) (lf 4764852231)) (lf 35736342700049) (lf 35737953509409) (lf 1612345848116297798)) (node (node (lf 43433863536651) (lf 133051376877596) (lf 43433863536651) (lf 43433863536651)) (lf 8486322024707295297670) (lf 99740291233316286277107722) (lf 16040943823)) (node (node (lf 10182981059645553156114) (lf 126456051843126) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 132506252353741) (lf 16376496348)) (node (node (lf 32437673615379) (lf 15704342629) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 16711884953) (lf 3473719))) (node (node (node (lf 9740205152083657170950) (lf 10939924496) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863938201) (lf 1859779) (lf 1908841)) (node (node (lf 113811198697611) (lf 133051511095326) (lf 113811198697611) (lf 113811198697611)) (lf 1400875) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 1089987672217763986) (lf 3547567)) (node (lf 837755303000948874) (lf 66524816023577) (lf 53332555817037) (lf 3293509))) (node (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (lf 1368227) (lf 127007486189767) (lf 1117024664621220008)) (node (node (lf 88520417992841) (lf 15033720928) (lf 88520417992841) (lf 88520417992841)) (lf 3288703019) (lf 1504245711217672206) (lf 16712114419)) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 102816619585683) (lf 16443416725) (lf 3522841)) (node (lf 1288047087694594070) (lf 136901614182553) (lf 15101321423) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (lf 18144022437905) (lf 12550774941) (lf 1013430876934635680)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 127005338443943) (lf 13490512009) (lf 132507057873069)) (node (node (lf 14161191059) (lf 128654538260526) (lf 14161191059) (lf 14161191059)) (lf 97318524510351) (lf 62128917192781) (lf 1121530463204868280)) (node (node (lf 7969822190145161576584) (lf 827482) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2007221) (lf 66526963769417) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 88521357631641) (lf 1441187618644951072) (lf 131407277777123)) (node (node (lf 43433863667727) (lf 95668115193886) (lf 43433863667727) (lf 43433863667727)) (lf 7046832169) (lf 1053955576194228418) (lf 16040714415)) (node (node (lf 117110136316053) (lf 105565599039546) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446929) (lf 123709085524113) (lf 3187075)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 101167352037526) (lf 136904298930377) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 105562780467216) (lf 92919001325703) (lf 92919001325703)) (lf 123705863905425) (lf 1679555) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 12214255651) (lf 113811198828687) (lf 113811198828687)) (lf 90068884532266470469812234) (lf 14027432077) (lf 134706483716307)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320616) (lf 5973385237) (lf 3326217)) (node (lf 121506840682651) (lf 136901614297269) (lf 53332555767837) (lf 3342663))) (node (node (node (lf 13624254603) (lf 102264782405656) (lf 13624254603) (lf 13624254603)) (lf 434221) (lf 13893165191) (lf 59930564976683)) (node (node (lf 97317584773257) (lf 16107044899) (lf 97317584773257) (lf 97317584773257)) (lf 7315234829) (lf 131405666967751) (lf 16443662517)) (node (node (lf 48929945346057) (lf 15705071722) (lf 48929945346057) (lf 48929945346057)) (lf 6863008549520194945170) (lf 14564352151) (lf 3522845)) (node (lf 88521357615255) (lf 9150449853405433495704) (lf 14966972575) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (lf 53328528793617) (lf 1581237) (lf 1053968771877191842)) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (lf 100617059360903) (lf 15638143177) (lf 16175177901)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 1071953480082866318) (lf 132505178595533) (lf 876635)) (node (node (lf 17044376608779) (lf 16241279066) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828646) (lf 15101272277) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 106115221553312) (lf 131407143526567)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 15637749927) (lf 6241755211) (lf 1657386792527921200)) (node (node (lf 1237015) (lf 12482986042) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 8265082710607389065360) (lf 3260675)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 9150593986187708924056) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 9664413712) (lf 110512261177481) (lf 110512261177481)) (lf 8264866511433774596240) (lf 1745101) (lf 136904835915945)) (node (node (lf 7600842271574581174410) (lf 12885426211) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129204227498123) (lf 8707854109071898132620) (lf 134156727894226)) (node (node (lf 12282175639) (lf 131954281152576) (lf 12282175639) (lf 12282175639)) (lf 1466419) (lf 14832804051) (lf 3490065)) (node (lf 10805813397) (lf 101717107875993) (lf 123709890928797) (lf 3359055))) (node (node (node (lf 11476885643) (lf 113259898847256) (lf 11476885643) (lf 11476885643)) (lf 1482915) (lf 1646665) (lf 130307900334251)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450157) (lf 8191291231262545068174) (lf 1117027414004367540)) (node (node (lf 84122774184073) (lf 16241942642) (lf 84122774184073) (lf 84122774184073)) (lf 3825639475) (lf 14967005335) (lf 3473695)) (node (lf 122606218076311) (lf 3959840795) (lf 1585320401323098144) (lf 3514795)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 53328528777241) (lf 1482909) (lf 860261)) (node (node (lf 43432789811215) (lf 10469810204) (lf 43432789811215) (lf 43432789811215)) (lf 6715398561535624495238) (lf 1663051) (lf 16175194343)) (node (node (lf 1220629) (lf 113261912113206) (lf 1220629) (lf 1220629)) (lf 35737416622125) (lf 114912858284177) (lf 16443613405)) (node (node (lf 50029725442067) (lf 131956428636256) (lf 50029725442067) (lf 50029725442067)) (lf 101717107957927) (lf 16711950553) (lf 3277107))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 123705863954577) (lf 811075) (lf 1071984270166999206)) (node (node (lf 113810124972175) (lf 123155906297886) (lf 113810124972175) (lf 113810124972175)) (lf 12416524425) (lf 7315628109) (lf 1085498367919587536)) (node (node (lf 30238650327059) (lf 128655343566906) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849681) (lf 1728595) (lf 3350935)) (node (node (lf 102815008776331) (lf 136355548954736) (lf 102815008776331) (lf 102815008776331)) (lf 66524279136281) (lf 6107521051) (lf 3178821))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 319523) (lf 56630151012359) (lf 132506789159081)) (node (node (lf 82209907429036952849072140) (lf 13825064995) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167022219) (lf 43435743043599) (lf 133605831098546)) (node (node (lf 100615985488007) (lf 13826023502) (lf 100615985488007) (lf 100615985488007)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3211543)) (node (lf 8117288054694580748428) (lf 136902151184565) (lf 14832803997) (lf 3539279))) (node (node (node (lf 1155085) (lf 128653061865496) (lf 1155085) (lf 1155085)) (lf 98967590600866) (lf 5973352521) (lf 1071986469458690218)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 1941677) (lf 8781650092016033906830) (lf 1693419988130267192)) (node (node (lf 101715631349909) (lf 123159127523406) (lf 101715631349909) (lf 101715631349909)) (lf 12416622771) (lf 999917878626533526) (lf 3227941)) (node (lf 999887088878043278) (lf 12550824091) (lf 123710025212065) (lf 3309923))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506535) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 18144022470673) (lf 12953542813) (lf 1013431976714764448)) (node (node (lf 86321394720907) (lf 10469269532) (lf 86321394720907) (lf 86321394720907)) (lf 88859811120682653817520134) (lf 14027399367) (lf 13429720636300764741676)) (node (node (lf 10134659219) (lf 123156980039726) (lf 10134659219) (lf 10134659219)) (lf 1360113478899417102) (lf 62128917192783) (lf 136905574121656)) (node (node (lf 7969714099905612644488) (lf 133054732320846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622741) (lf 1777753) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 53328528744465) (lf 175926222979120) (lf 1612345848116297766)) (node (node (lf 25840603750407) (lf 136349911810076) (lf 25840603750407) (lf 25840603750407)) (lf 1384489) (lf 129206509478091) (lf 16040943791)) (node (node (lf 86321931657363) (lf 128655075131446) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 123709085556881) (lf 1958111)) (node (node (lf 50029859659795) (lf 16107044965) (lf 50029859659795) (lf 50029859659795)) (lf 101167352135846) (lf 136904298930389) (lf 3506487))) (node (node (node (lf 84122371432583) (lf 95667175669776) (lf 84122371432583) (lf 84122371432583)) (lf 123705863938193) (lf 696397) (lf 66528037642343)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 32438747504683) (lf 13758980237) (lf 1990771)) (node (node (lf 100615582834835) (lf 13087801408) (lf 100615582834835) (lf 100615582834835)) (lf 132503030800529) (lf 1744981) (lf 3383707)) (node (lf 1286173) (lf 66524279021593) (lf 53332555816989) (lf 3342661))) (node (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (lf 1400995) (lf 15503794375) (lf 1925227)) (node (node (lf 97316511015049) (lf 15436374118) (lf 97316511015049) (lf 97316511015049)) (lf 3020251149) (lf 114912858300615) (lf 136905641320661)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 133603213631667) (lf 9003002018649834406036) (lf 3244315)) (node (lf 1288047087694594062) (lf 7084382990303170461848) (lf 15101321375) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (lf 35736342749209) (lf 1532077) (lf 1859683)) (node (node (lf 774704907479523466) (lf 102265050841116) (lf 774704907479523466) (lf 774704907479523466)) (lf 100616656707719) (lf 14564335817) (lf 15906726093)) (node (node (lf 10403111059) (lf 131953073193006) (lf 10403111059) (lf 10403111059)) (lf 131403519221931) (lf 62128917192777) (lf 942187)) (node (node (lf 7969822190145161560200) (lf 15435874394) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 66526963769369) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 12953526449) (lf 131407277777063)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 11879653543) (lf 927853687049044106) (lf 8855513644349823500462)) (node (node (lf 954862087250813074) (lf 12482797626) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783085) (lf 132505178546321) (lf 3195139)) (node (node (lf 85232590957988797898440714) (lf 131956831289446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 100617260679318) (lf 123709622395033) (lf 3375425))) (node (node (node (lf 110511187370119) (lf 9664225296) (lf 110511187370119) (lf 110511187370119)) (lf 123708011454617) (lf 1745091) (lf 132506789404873)) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816082665643) (lf 15906611405) (lf 134706483716275)) (node (node (lf 10671562903) (lf 12885729344) (lf 10671562903) (lf 10671562903)) (lf 8855234388183685070992) (lf 6241820693) (lf 3244301)) (node (lf 10537361557) (lf 106115288719529) (lf 53332555702301) (lf 3162443))) (node (node (node (lf 10403045515) (lf 105563317338136) (lf 10403045515) (lf 10403045515)) (lf 10773348927599370633250) (lf 127007486173319) (lf 7181262891)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686315) (lf 122609439694991) (lf 134706483601589)) (node (node (lf 84626873552489231146975240) (lf 16107044931) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8929043885775664726162) (lf 14967054535) (lf 3359007)) (node (lf 88521357615247) (lf 9150449853405299277976) (lf 1843297) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 53330676293663) (lf 12953428125) (lf 1089997568896155810)) (node (node (lf 25839664226315) (lf 113260167282716) (lf 25839664226315) (lf 25839664226315)) (lf 127005875364007) (lf 14564270217) (lf 15906480301)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 1071953480082833550) (lf 114912858316945) (lf 876603)) (node (node (lf 32437673631771) (lf 16643981402) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 16711885013) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 106113677910169) (lf 1597507) (lf 127008828350631)) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (lf 12416589993) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 17044108140563) (lf 123157785346106) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 8855378520966094717072) (lf 3285391)) (node (node (lf 102814874558611) (lf 133056611369066) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 6241869899) (lf 3506497))) (node (node (node (lf 900812294115631238) (lf 123154966773776) (lf 900812294115631238) (lf 900812294115631238)) (lf 8265006124671624773784) (lf 116561924391106) (lf 128108608430249)) (node (node (lf 7600842271574581174406) (lf 12886237248) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 102816082649227) (lf 1695823) (lf 134156727894194)) (node (node (lf 100615985488019) (lf 133053792796736) (lf 100615985488019) (lf 100615985488019)) (lf 32439284441139) (lf 16443416787) (lf 3522833)) (node (lf 10805813389) (lf 136901614297257) (lf 15101305037) (lf 3440975))) (node (node (node (lf 13624369291) (lf 10201284632) (lf 13624369291) (lf 13624369291)) (lf 1417385) (lf 5973286983) (lf 131407411962027)) (node (node (lf 7674638256168252850312) (lf 16644333688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 8781587041621250719886) (lf 2039929)) (node (node (lf 101715094462613) (lf 16643981379) (lf 101715094462613) (lf 101715094462613)) (lf 7852171315) (lf 14161600663) (lf 3490079)) (node (lf 720663361889681550) (lf 3959775259) (lf 1585320401323032608) (lf 3539297)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (lf 35736342732817) (lf 1417373) (lf 893029)) (node (node (lf 43433863553039) (lf 126454307012636) (lf 43433863553039) (lf 43433863553039)) (lf 8486322024707362447522) (lf 50033081294923) (lf 16175194319)) (node (node (lf 15944596496403) (lf 12214550582) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688749) (lf 132506252353743) (lf 2007277)) (node (node (lf 32437539397643) (lf 133055940280416) (lf 32437539397643) (lf 32437539397643)) (lf 101717107957911) (lf 15101272217) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454623) (lf 1630403) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 15637881001) (lf 6241755149) (lf 1085498367919587504)) (node (node (lf 30238650327047) (lf 131953878499386) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 16309199059) (lf 3449251)) (node (node (lf 711654513434574986) (lf 136355683172466) (lf 711654513434574986) (lf 711654513434574986)) (lf 66524816023605) (lf 12765561280206010400794) (lf 3195205))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 352291) (lf 12027628456416746422278) (lf 136904835670185)) (node (node (lf 82209907429036952849072136) (lf 13825761358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6862972516324592599178) (lf 1504246261309063238) (lf 2007157)) (node (node (lf 10671546503) (lf 737347) (lf 10671546503) (lf 10671546503)) (lf 102816619602099) (lf 14564368533) (lf 3375385)) (node (lf 1302559) (lf 136901614280857) (lf 14832738461) (lf 3211609))) (node (node (node (lf 15944059559947) (lf 131951596797976) (lf 15944059559947) (lf 15944059559947)) (lf 1368103) (lf 7047094345) (lf 1071986469458493610)) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (lf 15906218125) (lf 1712209) (lf 1693419988130136120)) (node (node (lf 119307817394325) (lf 13825253454) (lf 119307817394325) (lf 119307817394325)) (lf 1482931) (lf 122060287918230) (lf 3260709)) (node (lf 999887088878010510) (lf 12550758555) (lf 123709890961569) (lf 3342691))))) (node (node (node (node (node (lf 1138823) (lf 3539303) (lf 1138823) (lf 1138823)) (lf 35736342749213) (lf 1581243) (lf 1013431976714698912)) (node (node (lf 112709673787531) (lf 10940022812) (lf 112709673787531) (lf 112709673787531)) (lf 100617059377319) (lf 14564270279) (lf 16175177963)) (node (node (lf 10403094675) (lf 11677769774) (lf 10403094675) (lf 10403094675)) (lf 1360113478899384334) (lf 53331750412305) (lf 136905573990584)) (node (node (lf 7969822190145161576596) (lf 136353267253326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443187381) (lf 66526963769429) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (lf 53330676293657) (lf 175926222979104) (lf 1612345848116068390)) (node (node (lf 43432789794823) (lf 10603487262) (lf 43432789794823) (lf 43432789794823)) (lf 2751782921) (lf 129206375243915) (lf 16040911055)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 132505178579089) (lf 1949918)) (node (node (lf 32437673615371) (lf 16241279077) (lf 32437673615371) (lf 32437673615371)) (lf 101167352135830) (lf 123709622493337) (lf 3522871))) (node (node (node (lf 92918464454791) (lf 100065222246416) (lf 92918464454791) (lf 92918464454791)) (lf 123708011454621) (lf 11953940565911115726914) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 11677319203) (lf 113810124955783) (lf 113810124955783)) (lf 32438747488267) (lf 14832771277) (lf 7852679219)) (node (node (lf 10268893331) (lf 113262583201856) (lf 10268893331) (lf 10268893331)) (lf 132504104607889) (lf 6241853525) (lf 3178761)) (node (lf 10478164982626875818004) (lf 106115288719541) (lf 51133398294557) (lf 3162439))) (node (node (node (lf 10403029131) (lf 95667712540696) (lf 10403029131) (lf 10403029131)) (lf 1466531) (lf 13490512007) (lf 7315742819)) (node (node (lf 114908697059465) (lf 15704342563) (lf 114908697059465) (lf 114908697059465)) (lf 7315234859) (lf 122609573945547) (lf 136905641320629)) (node (node (lf 48929945346069) (lf 15436636262) (lf 48929945346069) (lf 48929945346069)) (lf 133602945163411) (lf 14967054547) (lf 3375389)) (node (lf 1288047087694561294) (lf 9150449853405433594024) (lf 1827023) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (lf 53328528793625) (lf 1532061) (lf 106994141370980030466244642)) (node (node (lf 918828892453707914) (lf 105563585773596) (lf 918828892453707914) (lf 918828892453707914)) (lf 127005875314855) (lf 15638077641) (lf 15906726061)) (node (node (lf 12013723795) (lf 133052584837166) (lf 12013723795) (lf 12013723795)) (lf 792729753094504590) (lf 62128917192721) (lf 942171)) (node (node (lf 1269787) (lf 15704342618) (lf 1269787) (lf 1269787)) (lf 31339772698647) (lf 66526426767385) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 106113677910173) (lf 12953526433) (lf 128108608413863)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 12416524455) (lf 1053954476615417994) (lf 1974385)) (node (node (lf 954862087519248530) (lf 13087752250) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524526737) (lf 132506252353681) (lf 3219847)) (node (node (lf 87421711769747) (lf 133056342933606) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 136904298930329) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 13087408144) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454609) (lf 1679561) (lf 132506789404841)) (node (node (lf 7600770206283894702214) (lf 12482723875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204361732267) (lf 14832738445) (lf 134706483585203)) (node (node (lf 100615582834823) (lf 126456722931776) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320592) (lf 7852433429) (lf 3293453)) (node (lf 121506572230805) (lf 106115288719513) (lf 12839352759550854397980) (lf 3244363))) (node (node (node (lf 11476787339) (lf 10201096216) (lf 11476787339) (lf 11476787339)) (lf 1384611) (lf 15503777927) (lf 131407546245347)) (node (node (lf 7674566190327676371080) (lf 16241279011) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417387) (lf 131405532684431) (lf 16712114389)) (node (node (lf 84628054252200188107210772) (lf 16107724912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929061900174174208146) (lf 14967054487) (lf 3408159)) (node (lf 88521357582479) (lf 1531963) (lf 53332555800609) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 18143888220177) (lf 1581229) (lf 1089999767919411362)) (node (node (lf 25839664226311) (lf 10469720092) (lf 25839664226311) (lf 25839664226311)) (lf 127005338427527) (lf 15638012041) (lf 1080994218401956012)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 1071952929991475342) (lf 123709085573321) (lf 745531)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 14564368537) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3342715) (lf 11208417415) (lf 11208417415)) (lf 123705863954585) (lf 581699) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 113260301500446) (lf 113809185431687) (lf 113809185431687)) (lf 11879653513) (lf 6241787981) (lf 1657386792259289136)) (node (node (lf 17044108140551) (lf 12483076154) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 8855446076609906966672) (lf 3293443)) (node (node (lf 102814874558603) (lf 136355146301546) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023607) (lf 51133398212635) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 126453501706256) (lf 900812294652502150) (lf 900812294652502150)) (lf 8265006124671624773776) (lf 1630279) (lf 136905372803273)) (node (node (lf 7600842271574514024582) (lf 1335363) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129205167055019) (lf 44535523139655) (lf 134156727763122)) (node (node (lf 10671546515) (lf 136352327729216) (lf 10671546515) (lf 10671546515)) (lf 32439284424723) (lf 14295916693) (lf 3293461)) (node (lf 121506572181645) (lf 136901614297241) (lf 123709890863261) (lf 3457359))) (node (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (lf 1482921) (lf 7047028807) (lf 129207851638955)) (node (node (lf 7674638256168252833928) (lf 100067235512366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 8781650092566125297806) (lf 66527500640313)) (node (node (lf 101715631349911) (lf 16644595832) (lf 101715631349911) (lf 101715631349911)) (lf 3825639445) (lf 14966907031) (lf 3522847)) (node (lf 8191075032088930599054) (lf 1414162721943142426) (lf 1585320401054597152) (lf 3162467)))) (node (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (lf 53328528777233) (lf 864793395117523100) (lf 958565)) (node (node (lf 25840603750411) (lf 128653330300956) (lf 25840603750411) (lf 25840603750411)) (lf 8486285992611741450374) (lf 58829979639883) (lf 16175194287)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 123709085573265) (lf 2007261)) (node (node (lf 50029725442059) (lf 136354475212896) (lf 50029725442059) (lf 50029725442059)) (lf 101717107859607) (lf 16711885001) (lf 3359031))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 88521223381137) (lf 1663171) (lf 1071984270166769830)) (node (node (lf 96217938911371) (lf 128653464518686) (lf 96217938911371) (lf 96217938911371)) (lf 15637749897) (lf 14027432139) (lf 1085498367919390896)) (node (node (lf 10256524826167014998022) (lf 133053390143546) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030833297) (lf 14295916691) (lf 3482023)) (node (lf 837756402579759250) (lf 66524279119897) (lf 1810525) (lf 3227973))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 417827) (lf 12027736542807803314182) (lf 1080992019110232232)) (node (node (lf 82209907429036952849055752) (lf 737315) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8633859947400709554314) (lf 1504246261309063182) (lf 66528306159701)) (node (node (lf 12282224791) (lf 1597530) (lf 12282224791) (lf 12282224791)) (lf 133602945179827) (lf 16443482325) (lf 3424537)) (node (lf 17044242358287) (lf 106115288604825) (lf 1008927826794610844) (lf 3277145))) (node (node (node (lf 24740957921293) (lf 133051108442136) (lf 24740957921293) (lf 24740957921293)) (lf 30239724199943) (lf 5436416009) (lf 1062978719843958954)) (node (node (lf 1812127763) (lf 13087653934) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 53331750412365) (lf 1693419987324829752)) (node (node (lf 101715094446217) (lf 126457662455886) (lf 101715094446217) (lf 101715094446217)) (lf 12148170901) (lf 118761350283414) (lf 3309861)) (node (lf 999886538786652302) (lf 102816283967642) (lf 123709890896033) (lf 3359079))))) (node (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (lf 53328528793629) (lf 1532085) (lf 1013431976446263456)) (node (node (lf 95118293082253) (lf 95667980976156) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196615) (lf 15638012103) (lf 132507057873101)) (node (node (lf 12013707411) (lf 126455514972206) (lf 12013707411) (lf 12013707411)) (lf 1360112928808026126) (lf 62127843434513) (lf 136904768684216)) (node (node (lf 7969822186296669536392) (lf 15033172058) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482901) (lf 66526426865689) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 53330676293649) (lf 175926222913568) (lf 1612345298024710182)) (node (node (lf 43433863536647) (lf 10940039198) (lf 43433863536647) (lf 43433863536647)) (lf 3825606697) (lf 129206509461643) (lf 16040911023)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 132506252353737) (lf 3162371)) (node (node (lf 50029859659787) (lf 16643981413) (lf 50029859659787) (lf 50029859659787)) (lf 828762948696850582) (lf 136903762026649) (lf 3391803))) (node (node (node (lf 110510650499207) (lf 102264245534736) (lf 110510650499207) (lf 110510650499207)) (lf 106113677861009) (lf 1646787) (lf 108807751488355205353373736)) (node (node (lf 113811198697607) (lf 11678277678) (lf 113811198697607) (lf 113811198697607)) (lf 58827831894059) (lf 15906513101) (lf 7718330419)) (node (node (lf 87421443301511) (lf 12885639232) (lf 87421443301511) (lf 87421443301511)) (lf 7084346957107568115856) (lf 7852466261) (lf 3227913)) (node (lf 10478164982626875817996) (lf 101717107974297) (lf 51133398229021) (lf 3211591))) (node (node (node (lf 11476770955) (lf 100065759117336) (lf 11476770955) (lf 11476770955)) (lf 1859747) (lf 15503843527) (lf 7315742795)) (node (node (lf 97317584773263) (lf 15704809578) (lf 97317584773263) (lf 97317584773263)) (lf 7315267629) (lf 114912858300559) (lf 16443662549)) (node (node (lf 31337759301641) (lf 15704342595) (lf 31337759301641) (lf 31337759301641)) (lf 133603213598867) (lf 14564352199) (lf 3391773)) (node (lf 1288046537603203086) (lf 9150449853405433594008) (lf 1826975) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (lf 35736342749201) (lf 12953493661) (lf 133606435250403)) (node (node (lf 918828892453732493) (lf 10469531676) (lf 918828892453732493) (lf 918828892453732493)) (lf 127004935774343) (lf 14027399305) (lf 16175177933)) (node (node (lf 14161207443) (lf 136351119769646) (lf 14161207443) (lf 14161207443)) (lf 1071953480082866342) (lf 123709085573325) (lf 942139)) (node (node (lf 17044376608787) (lf 16107044954) (lf 17044376608787) (lf 17044376608787)) (lf 11437233557518980268054) (lf 12691900403601361141784) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (lf 123705863954589) (lf 12953460897) (lf 131407143526599)) (node (node (lf 113809185431691) (lf 105563719991326) (lf 113809185431691) (lf 113809185431691)) (lf 11342766217) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 954862087519273109) (lf 113262180548666) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849709) (lf 8855446076609906966728) (lf 3227907)) (node (node (lf 87421711769739) (lf 136354877866086) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 136903761928345) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 113259361976336) (lf 110511187435657) (lf 110511187435657)) (lf 7084274890716363292816) (lf 1745097) (lf 136904835915977)) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167038635) (lf 15906480269) (lf 133605898215603)) (node (node (lf 10268893319) (lf 128655746220096) (lf 10268893319) (lf 10268893319)) (lf 8855301943827497287824) (lf 14564368595) (lf 3457297)) (node (lf 10537361549) (lf 136902151184567) (lf 15101305045) (lf 3342667))) (node (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (lf 1417379) (lf 8486430125394151096454) (lf 130307900334283)) (node (node (lf 7674638247921714299016) (lf 16241680498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218155) (lf 8781650092566125297862) (lf 16712114357)) (node (node (lf 84628054252200188107210760) (lf 16241279043) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482805) (lf 14967005383) (lf 3440927)) (node (lf 87421577519247) (lf 3959840811) (lf 1585320401323098192) (lf 3490145)))) (node (node (node (node (lf 873787397950750854) (lf 3457393) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342732825) (lf 1581213) (lf 827491)) (node (node (lf 25840603766799) (lf 123155772080156) (lf 25840603766799) (lf 25840603766799)) (lf 127005875298439) (lf 8560262142083443769480) (lf 16175194347)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 132505178595529) (lf 1702423338423107642)) (node (node (lf 32437539397651) (lf 128657893703776) (lf 32437539397651) (lf 32437539397651)) (lf 1396146124410372118) (lf 15101272265) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 106113677910161) (lf 614467) (lf 1071984270166999238)) (node (node (lf 96217938927759) (lf 10603937822) (lf 96217938927759) (lf 96217938927759)) (lf 15637815465) (lf 7315529805) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 8855446076609906933904) (lf 3326211)) (node (node (lf 102815008776339) (lf 133057014022256) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 6241869851) (lf 3547567))) (node (node (node (lf 1138699) (lf 128652524994576) (lf 1138699) (lf 1138699)) (lf 8265006124671490523280) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 1187857) (lf 1597603) (lf 1187857) (lf 1187857)) (lf 129204361715851) (lf 44535523106831) (lf 1099011914909499570)) (node (node (lf 12282159251) (lf 13825065027) (lf 12282159251) (lf 12282159251)) (lf 63225610002451) (lf 14832836821) (lf 3162391)) (node (lf 14832345237) (lf 106115288703129) (lf 15101304989) (lf 3490127))) (node (node (node (lf 7453250302387237781643) (lf 126454038577176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482925) (lf 4899528713) (lf 1071986469458690250)) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (lf 1417357) (lf 8781650092566125265038) (lf 1693419988130267224)) (node (node (lf 119307817394327) (lf 13825163342) (lf 119307817394327) (lf 119307817394327)) (lf 7852204085) (lf 122060287918278) (lf 3178789)) (node (lf 999887088878043286) (lf 12550824107) (lf 123710025212121) (lf 3228003)))) (node (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (lf 53330676293661) (lf 1581121) (lf 1892455)) (node (node (lf 43432789794827) (lf 131951865233436) (lf 43432789794827) (lf 43432789794827)) (lf 8486322021408760414342) (lf 50033081278475) (lf 16040943847)) (node (node (lf 46731190542357) (lf 12214640694) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622097) (lf 132505178595473) (lf 1941725)) (node (node (lf 50031738724379) (lf 15435874405) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 14564270233) (lf 3424567))) (node (node (node (lf 9740205152083120300038) (lf 86871082516496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677893785) (lf 1728707) (lf 1071983720075411622)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (lf 8560118009301034123400) (lf 14832738507) (lf 1085498367650955440)) (node (node (lf 10256632912558071889926) (lf 136351925076026) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106114751733905) (lf 16309182611) (lf 3514795)) (node (lf 837756402579759242) (lf 66524816023593) (lf 53332555817045) (lf 3260741))) (node (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (lf 811043) (lf 13893181639) (lf 1117020816129196200)) (node (node (lf 114908697059469) (lf 1335386) (lf 114908697059469) (lf 114908697059469)) (lf 8633913990596238000266) (lf 1504246261309030414) (lf 13724904574675183108148)) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (lf 133603213615283) (lf 14832803989) (lf 3490073)) (node (lf 10551681742394114621454) (lf 136902151184553) (lf 1843423) (lf 3359067))) (node (node (node (lf 9887797121270329483274) (lf 136349643374616) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 56628540203047) (lf 7047159881) (lf 1071985919098699946)) (node (node (lf 3422740499) (lf 113261375242286) (lf 3422740499) (lf 3422740499)) (lf 26941189316623) (lf 62127843434573) (lf 136905641238745)) (node (node (lf 119309428072601) (lf 128656685744206) (lf 119309428072601) (lf 119309428072601)) (lf 16443154611) (lf 122060287819926) (lf 3326245)) (node (lf 1318945) (lf 12953542837) (lf 123709622460577) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26f642983231205 0x23e24dfc61b0d05 0x21224e0c3230652 0x27064e088430642) (w 0x114a4e1c50309b5 0x270435a49c58916 0x272641c87fc938f 0x20e43b549cb8f56)) (q (w 0x7844e7c7ab139b 0x274e414879093a3 0x190c4ce49d58ffe 0x162c43b49d7932a) (w 0x1eaa4edc64313b3 0x162c43d49dd9072 0x13d24efc9b91332 0x278e05d89e18a26))) (q (q (w 0x200437c873d1055 0x1ed63a087b493cb 0x20a43b749e78852 0x27644ca49e98ffe) (w 0x1cfc3d949d9935e 0x209a4f5c7730852 0x27be3d789ed9052 0x27ce21489f18df2)) (q (w 0x27d641388291029 0x18da4fbc48b0b61 0x167c22949f98c1e 0x27f641c878e93f7) (w 0x1faa4ffc9cd1049 0x17d4500c8271052 0x17d2502c6fb1407 0x190c37b4a078426)))) (q (q (q (w 0x282e4e687e89413 0x20e44124a0d83ca 0x284641c87e8941f 0x1884509c9c91049) (w 0x215250ac6431412 0x1df250bc9ab0a1a 0x111413587c10fce 0x286e39e88009433)) (q (w 0x1e3a50ec2ad0749 0x283c3ce49dd93ba 0x27964f28622941f 0x287e21e84410ced) (w 0x13da510c2b10cc1 0x12f44e24a23805e 0x204a513c4f7144b 0x14642294a299072))) (q (q (w 0x44436c4a2b8a26 0x28be3a08774945b 0x208c4054a3183c6 0x28d634187791467) (w 0x11143418a330f79 0x1d463f887509467 0xc0251bc2d50629 0xd8c1d24a3984fe)) (q (w 0x28f636486769477 0x10a251fc9fd1025 0x170c44f4a418642 0x20643b84a43931e) (w 0x53c2bf4a458f26 0x1c443898930948f 0x292e0d481e29493 0x289c27c4a4d8426))))) (q (q (q (q (w 0x271e32189c6944f 0x22b4527c2c70605 0x83c4294a519152 0x1bd435a4a538426) (w 0x1fa440984290bea 0xd9c00b4a558f56 0x119c4c54a5784ca 0x296e28e84f694b3)) (q (w 0xe4252ec15d03f9 0x122c2bf4a5f876a 0x28a43fe4a618906 0x11bc288845294c7) (w 0x1bc33d4a658906 0x18d42bf4a678622 0x29140f146358e4a 0x29ae3d5842494d3))) (q (q (w 0x1e3e3c787438e86 0x29b6106813703c9 0x7ea537c37906d1 0x1ae2538c5e30476) (w 0x16843834a738d0a 0x29de37086d494eb 0x79253cc6850ced 0x9e253dc427139e)) (q (w 0x16ac3034a7d87ae 0x105c206892894ff 0x2a0e28d86069503 0x163a542c6550e01) (w 0x7da396c72d0fb6 0x52c0fd47db8296 0x166c0a58182950f 0x52c2cf81829513)))) (q (q (q (w 0x2a362cb86069517 0x1ecc547c7f10fdd 0x1f52549c5f31523 0x149c3034a959032) (w 0x1f5e3f887d6952f 0x17ca39dc73b0f3d 0x77e0ef8a999416 0x1e9a3efc8390fbd)) (q (w 0x103449947a7906e 0x257446f80169537 0x24c40d981b511bf 0x2a4e5498426953b) (w 0x234e4a188d3002d 0x23864708961002d 0x233e49688cf002d 0x174c2e7851508a5))) (q (q (w 0x13ba54fc6030c0e 0x166c3014aa188ce 0x174c28786049547 0x2a7c2d585a508a6) (w 0x173c2294aa58bc2 0xf7453e4aa78ba6 0x27ee2ca89fa94fb 0x2aa64ae8aa512ed)) (q (w 0x2aae48080c912ed 0x2ab646f80bf12ed 0xc143c9c73d0f25 0x8d45444aaf8f62) (w 0x1f6e11987da9513 0x6f60df800d0379 0x1e720dfc50f08a5 0x283c1ca4ab19072)))))) (q (q (q (q (q (w 0x2ad64f786fa9567 0xe5455bcab10f55 0x2aee39f87a29573 0x1daa55ec773072a) (w 0x1cec3b74abf9452 0x1ad43a0881c9583 0x1dcc55d83969587 0x245c46580169577)) (q (w 0x1d063a087969197 0x1c92562c2930755 0x1cfc3b94ac78d4e 0x25241da899c9593) (w 0x1fbc2f94acb923a 0x2fc0fc4acd8e7e 0x1cfc3ca4acf8372 0x1e6239fc773060a))) (q (q (w 0x1cce3bd83590e66 0x1dfa3b9c7b90889 0x7e239cc26b0e72 0x5040fb477b817a) (w 0x1b84382477f836e 0x2b4e2ef872495a3 0x1fa256ac06d07f9 0x109a56bc30513fa)) (q (w 0x2fc4694ad99522 0x98413283aa95b7 0x6e40db88de95bb 0x2b8616a830e95bf) (w 0x160256dcadb1289 0x19ea571c43b087e 0x28d41354ae585aa 0x2b9e37086d2946b)))) (q (q (q (w 0x109a574c60f0cf1 0x20e43e84aeb955e 0x1f82577c7e915db 0x117c27b47e1906e) (w 0x2bce370870095e3 0x137c57aca950ee1 0x2be634786bc95ef 0x2bee144864d0c79)) (q (w 0x1eea3cfc9d30f3d 0x4b2396c4450e5a 0x274e1c3855f03ae 0x292449c87151319) (w 0x2bfe08189d295fb 0x4b2580c8290fa5 0xc52581c1050396 0x110431f4b0585a6))) (q (q (w 0x190c3124b078876 0x2c2e4f581e49613 0x2c3646388fd002d 0x2b765718add002d) (w 0x4142af81cd0259 0x256446d8016839b 0x2c3e1be812c91b7 0x2c4644b8195130d)) (q (w 0x2c4e1828a4503c9 0x14f62ca853d0af5 0x197a14ec2610539 0x2c5635e86bb091a) (w 0x2c5e0a183610749 0x2c6624584910d7d 0x19ea58dc73d102d 0x13da58ec2ed05f2))))) (q (q (q (q (w 0x9d41f3446b88d6 0xc7c21443e787d2 0x19c03680ea87d3 0x2c7e23484f680cf) (w 0x2c860a5822903ed 0x2c8e139827707c9 0x2c9621d843f0af1 0x2c9e48d827f1315)) (q (w 0xc1a594c2bb092d 0x20c4393479f8f3e 0x9ac00187771657 0x1b7636e86fa965b) (w 0x2cbe56f80b110a1 0x4b2598c58b0df5 0x1eac2134b338ab6 0xc0c4ee8426966b))) (q (q (w 0x1ca43938002966f 0xecc1da887e8e4f 0xa6e130829a8e53 0x2ce647a83b511f1) (w 0x2cc259dc51708a5 0x9fc3134b318772 0x184e1338612967b 0x1e8259fc0c503f5)) (q (w 0x1a0433c4b418e7a 0x1bc33f4b438582 0x28fc1824b4580da 0x2d261da8428968f) (w 0x2d2e28683230d69 0x19e25a6c6430df9 0x28a43e84b4f8d0a 0x1cf639e87b09453)))) (q (q (q (w 0xc425a8c6db0e41 0x1cf440b4b5385aa 0x1c825aac4290e7b 0xed44574b578d0a) (w 0x2d6e55b839296b3 0x25c4294b5d884a 0xbc41884b5f9172 0xaac1884b6185da)) (q (w 0x20065a0880096c7 0xe425a0c493057d 0x20c43e54b6584fe 0x2d9e11d81f68f97) (w 0xafa5b4c51b0c01 0x25425b5c489090e 0xc7c42c4b6d8d7e 0xbf41908b6f9216))) (q (q (w 0x2dbe4e08b6e96e3 0x15fa5b9c3b912a9 0x2dde2cb8b7588be 0xa725bcc8290ffd) (w 0x119c27c4b7b943a 0x1a945504b7d8d4a 0x2ace55986f89543 0x2dfe01a80390b01)) (q (w 0x15ec5c0c55708a5 0x13c25c1c4c514c2 0x13ba5c2c0310072 0x31456d4b8788be) (w 0xe42bf4adb928a 0x2e2e2c8857e9713 0x1ae435e82b70cbd 0x16442cb8452971b))))))) (q (q (q (q (q (q (w 0x2e462348580971f 0xfaa5c9c5a908a5 0x15442294b9584e6 0xd3c139834c972f) (w 0xeb43208706869b 0x2e661bc83e2869f 0x1c0438282bb0cb9 0x6fe28a81be9737)) (q (w 0xa723cbcac30f2d 0x2dec1d54ac3855a 0x21bc4318016973b 0x181c274857690c7) (w 0x2e8640a86b4973f 0x3c419f805501d9 0x2cac3dc4ba38156 0xda2595c4450006))) (q (q (w 0x1a8c3084ba586f6 0x15443014ba78d4e 0x9b400b4ba98af6 0x2eae293845284db) (w 0x1b4a5d6c0ab03f1 0xd8c1d54baf8c16 0x7e40858a709763 0x2ed61b183fc9767)) (q (w 0x180a5dbc2f10861 0x1c825dcc6050916 0xecc4324bbb8ab2 0x8e40fc4bbd91ea) (w 0x1442294bbf8156 0x2f0656c85f080a3 0x7da5e1c50d0be9 0x1fc440d4bc58bc6)))) (q (q (q (w 0xb3c1568278978f 0xff41d283ab0702 0x16642bf4bc986c6 0x137c4e38455121e) (w 0x20e440c87d1102e 0x141c21487ab0f62 0x23fc483890b16de 0x1c94350869f0d2e)) (q (w 0x7f45e48091177a 0x1c4447b890d1212 0x23e448087150e1a 0x8e411a823b1086) (w 0x231c2f18bc503fe 0x27ec52347d18262 0x291e2ae86d0902f 0xed448785ad15a1))) (q (q (w 0x86c5ae83ad177a 0x103447a88f9110e 0x210c1a88363080a 0x243416c8bbf07fa) (w 0x178c38889090e1a 0x167438047d18fa2 0xaec3824bc58cb6 0x2adc2144bcb8e02)) (q (w 0x1cce399826a956f 0x263a5e6c3730d8a 0x13340774bcf8e2a 0x1a7c5744bd1898a) (w 0x55c0af801695d3 0x78450585f097a7 0x2f5e1b186d897ab 0x2f6612685230c09))))) (q (q (q (q (w 0x2f6e24d849f1655 0x7925eec60f0da1 0x10925efc3931582 0x90c2994be1956a) (w 0x114422786010c06 0x2f9632486be97c7 0x114a5f3c1a903c1 0x2e4a5f4c5ab0b4a)) (q (w 0x14845d54b938b46 0x282e50585f49757 0x2642828beb83c6 0x2fbe0c981e097db) (w 0x190c2c58a030df9 0x20ec101885e9407 0x3c4013805497e3 0x119c2c0405581ea))) (q (q (w 0x2d8c18a4bf38bca 0x128c345867696c7 0x2fde11881fa97eb 0x1b4a5e3cbc70fdd) (w 0x1c5447b4bf986c6 0x15c45e4cbc917f7 0x9e25fec901118e 0x1b4436c837f0d1a)) (q (w 0x18fc158829917fa 0x183c39188c70c6e 0x1b44373845297fb 0x1cc5fe856f08c6) (w 0x23f433f8679094a 0xda25fec60f0e46 0x1b4436c82d90dd6 0x34463860f17fa)))) (q (q (q (w 0x15f42ca886497fb 0xe4a5ffc131026e 0x1b543f883510f46 0x15f40b785590ebe) (w 0x21940b0858b0772 0x300647a88a917fe 0x1c8c58e841104f1 0x1b9c38f85629807)) (q (w 0x30042ca857d02e2 0x2ff4237803d001a 0x134601417191fa 0x210c47c88651803) (w 0x5c41088213041a 0x5c648188c71152 0x3016055823103e5 0x5c62ef85e702e1))) (q (q (w 0x301e3918b1d14f9 0x20c2f885c3110d 0x20e403b88430fd2 0x2f7c3ce80910132) (w 0x1b5433883510726 0x160c2ac820d0da2 0x4dc2ef857d1206 0xee400688a902c2)) (q (w 0x30262f388f510ca 0x1dac41c87650389 0x221c0ca85c303c2 0x221a08cc119024e) (w 0x7fc103818b024e 0x1d0e3a1876a8ecb 0x221c0ca8c0b83c2 0x8f447c8b39181b)))))) (q (q (q (q (q (w 0x1d9408c818b048e 0x3b435b852e8233 0xd445ef46b781d6 0x1adc2ae80910daa) (w 0x3034228808303b2 0x5d460388f90426 0x231c08c83ad02e6 0x79208cc90311ea)) (q (w 0x141410884dd15ea 0x15f408c88430132 0x177c5ff85951206 0x5c445488f511fe) (w 0x2ff423789011812 0x5ce2f388ff11fa 0x8442dc85b303bd 0x46442180990a0a))) (q (q (w 0x240c2be8bff02e2 0x179c2ef85951152 0x2404604817311ea 0x23fc47e8bfd08de) (w 0xde434482788233 0x164c3828bcb1736 0x231c0b8c6e30daa 0x77e342890a82e7)) (q (w 0x2ff40b98119121d 0x282c0f041198bca 0x302628186ae82e7 0x204c342890b0c86) (w 0x3036340876b1072 0x23e44328c010d6d 0x844109820d1086 0x243c60681e103fe)))) (q (q (q (w 0x22a44818bff02e2 0x114446385e70bbe 0x221a35bc8ff120e 0x83410c88a9035e) (w 0x188432181de9803 0x1adc47a41df9006 0x4640358065031a 0x2ff42f288fd08de)) (q (w 0x1b8c5ee81708233 0x24044638bc882e3 0x2f2616c8bb48d6f 0x6a40f081310d6d) (w 0x2f2460688a911ee 0x24042ef89030bce 0x15f235bc5e511fe 0x2ff643281510b2a))) (q (q (w 0x241c23786b7041a 0x22a42f2811911fa 0x243c2ef89030bce 0x18e235bc8c702e2) (w 0x1b42607c28d0c9a 0x304e3078c118dce 0x2fea60ac5010be9 0x306636a8c1786c6)) (q (w 0x2404098857d0ab2 0x307660681e09837 0x307260fc58b0be1 0x240c2f388a91836) (w 0x6342f288ff0bbe 0x306c6008bfc9837 0x5c4487846f0d6e 0x231c2f285df1206))))) (q (q (q (q (w 0x464609890711fa 0x1ade19f84308233 0x30425fec2ab0539 0x46608c866f8cde) (w 0xff20b8c8c702e1 0x300652b86d90ce2 0x30462ca81450af9 0x78447b818d1801)) (q (w 0x3044432820d17ce 0x24044818bff181a 0x177c45488ff08de 0x46400b85e70bca) (w 0x243c48388c711fa 0xbbc16d4bff82e2 0x1c8c36c867f14ae 0x2f4c237857c9803))) (q (q (w 0xd9436a85590bca 0x30043078bff11ea 0x231c47e8119002e 0x103444341198cde) (w 0x2f825ffc5c30cdf 0x23e41d18213075a 0x6ec13c84030516 0xff436d86eb163a)) (q (w 0x2f5c1b186710daa 0x22a40038005118e 0xa2c1e883a88dd7 0x219447c8c031803) (w 0x179c454820d0426 0x145e985df1206 0x2fea601c8fd118e 0x210a375c9010dd6)))) (q (q (q (w 0xbec04c852f01de 0x9e40f1868905ea 0x23dc1ae81a9181a 0xcc6008bb10756) (w 0x15f4432802d0072 0x300c37585830b16 0x114447e88c717a6 0x23fc08c80050e46)) (q (w 0x240c48085e71152 0x2f1c35742fb8bbe 0x2ffc32185030be2 0x1bae34086851216) (w 0x16540218c070ec9 0x84c432884311f2 0x22a4463820d0422 0x1d962ef89030bce))) (q (q (w 0x1bae38a86eb11ed 0x3bc079823d0119 0x210c34482790686 0x13ec28185051216) (w 0x231c5ff835f0be6 0x29bc094818697a7 0x1fc43f78bd306d2 0x1b4436a860b03be)) (q (w 0x115401680330dce 0x162c432814f0afa 0xbec3b286eb0b06 0x231c2ef89011206) (w 0x464003800508a2 0x1f0c222412991fe 0xbee0c2886483bf 0x4a2375c0430301)))))))) (q (q (q (q (q (q (q (w 0x241c0b8890f0bca 0x23f42f284aa8253 0x464002812908a2 0x1a8439241199826) (w 0x5c60a888648253 0x18023b2c1190251 0x28443ce47c389f6 0x2ce410983930be2)) (q (w 0x2a923cec8f511f2 0x19b43924a118496 0x15dc5e9c5590da2 0x1abc53186209807) (w 0x295a531c6430a06 0x29f42184c0785b2 0x1d942378c0294fb 0x1aba3b2c11911fa))) (q (q (w 0x242c3218a0913ea 0x1ed421249f5920e 0x1e92606c7f31807 0xdc2bd47a58f6e) (w 0x4645e98c118aee 0x140c4fa47658eca 0x2f1c2f749f59216 0x4643924bd38d5e)) (q (w 0x15da08cc7650d3e 0x15da3b2cc1108de 0xf4c3834c138b06 0x307628186b29837) (w 0x114a610c5830be1 0x23f408c8c238d16 0x30962c1857a8233 0xe8c1d280350539)))) (q (q (q (w 0x1a2c29d8452984f 0x180208cc11911fa 0x1ee2614c4cb098e 0x1ee622287f51062) (w 0xea2615c6430c41 0x177c4814c2d8566 0x21941a28a7c985f 0x84410688f91086)) (q (w 0x29f646381ff0426 0x194431c82ad0e0d 0x30ce34f87249863 0x18fa3dec7bd0889) (w 0x1c02510c6371442 0x1b843684c358c92 0x23e45de8424986f 0xdec4638369080a))) (q (q (w 0x8643f887b3182e 0x176c2f788870fde 0x1b8439086d50b7a 0x23fc28184530232) (w 0x168443285831216 0x305e47e86a10eca 0x8340b981a911ed 0x55408588a907fa)) (q (w 0x11bc2c08131021a 0x16844328c17000e 0x23fc3b285030b06 0x30dc48586a10ce6) (w 0x1b843904c1791fa 0x240460b87249873 0x30ee0948764982f 0x23f460b89030b32))))) (q (q (q (q (w 0x30f61ea83a8982f 0x654432813702e5 0x221c2c185a1040e 0x1b8461c85db1736) (w 0x23d43708c18987f 0x23fc4808503187e 0x179c2f289031152 0x114c08c8c170bbe)) (q (w 0x3b260bc90b11fa 0xac432e4c198086 0x1b941ae86d4987f 0x16040a885b09883) (w 0x1f042224c438aee 0x2e861738ba0988b 0x202441386831052 0x1b6c41886f713ea))) (q (q (w 0x182c30686d10fea 0x1b0c48288c511f6 0x140c48386430cc6 0x16f439046839216) (w 0x1b6c41c87e90bde 0x190c3108a150ffa 0x27d64858503120e 0x17bc50485bd16a1)) (q (w 0x17ba50ac7e9104a 0x209c5ff88290fd6 0x1e725a8c6db0dee 0x1b545ff8351080a) (w 0x22a438a88f716a2 0x160462181310296 0x16c434189f508aa 0x23fc3b285030b06)))) (q (q (q (w 0x12bc08c89030252 0x243c32188fd08a6 0x1e76483890b182e 0x23e41e082170849) (w 0x23dc2068405110e 0x209c41487af0e2a 0x160c2cd86f710ca 0x1c8436d81290eca)) (q (w 0x23f408c879d154e 0x242c60b890f0c86 0x1cf4213479d920e 0x2402413c9c1138e) (w 0xb9c519479d8f3a 0x1ad42c4858513eb 0x23ec4098a150d5e 0x1bda50ac643120a))) (q (q (w 0x2ce42124b519402 0x4c43d98bb1188f 0x81c3f781e10fe2 0x221c47c85ef032a) (w 0x9ec206840517fe 0x1dac32186830c46 0x20e438a88f70ffa 0x241c3318503142a)) (q (w 0xb6433d46839216 0x53c0a28017094a 0x183431084550afa 0x11143e087e70ff2) (w 0x162c2c4858510ca 0x1c5447b86830b06 0x241446388c511f6 0x1ff432186c311fa)))))) (q (q (q (q (q (w 0x242c2818a151072 0x24043318907095e 0x179448188a911fe 0x1c8c48785df0bce) (w 0x114c08c8c170f3a 0x1a5c392468391fa 0x9e23e0c6830f3b 0xdec58e86b90cae)) (q (w 0x30e436a84bf098a 0x114c34186970dc2 0x1ff6463811911fa 0x26426e8aef0be5) (w 0x23da60bc5050422 0x31260d481950cde 0x17cc625c5b309b9 0x20643f487d5189b))) (q (q (w 0x1dae3b587711072 0x84404c8c4903c6 0x240c42185e71152 0x14445d5852511fe) (w 0x1f043fe8b8d09f6 0x1a5c47e84530232 0x210a341c9010d06 0x84c10888f9068a)) (q (w 0x9e42058bfa8f83 0x2f2c36a870506f2 0x231c34186e30b26 0x1a5c5c647d59202) (w 0x156447e8c3a8ffb 0x311c47c48398d06 0x1a0c2ab87209877 0x1d9241cc1191072)))) (q (q (q (w 0x20e641c88fd0d42 0x1c92623c1270ac5 0x30342f848399072 0x19dc03a84aa989f) (w 0x30ac4854c518cf2 0xf040b84c53920e 0x1ffa0b8c8f91672 0x314c4e187ff9602)) (q (w 0x173c3904b019216 0x15f262bc6e718ab 0x314c0f084550262 0x1fc43db88030eea) (w 0x81c2f987ef0fe6 0x31242de8557110e 0x242c28187210bb2 0x1f041398b148eeb))) (q (q (w 0xd8c61d47c194fa 0x1ecc38a88f7080a 0x16f42f987ef0fe2 0x2e3427d87c10e42) (w 0x22a448786d50eea 0x2404628860b0dce 0x179c2f2890311fe 0x1f5441c87230bbe)) (q (w 0x46447e868308a2 0x1dd627d86b48d07 0x1c823e0c6410d75 0xbb416d47d5954e) (w 0x17845b447ef87ee 0x2da623385769073 0x1d43f74c3b8bca 0x19dc4638ae90db2))))) (q (q (q (q (w 0x1a0c34f81190c1e 0x1fbe32486b88d07 0x231e0fb806b03f5 0x1b243ea4c598e46) (w 0x316e47e81190d06 0x114a62ec3c117c1 0x23f4341853b0ba6 0x318604c81e298bf)) (q (w 0x318e47e86cd0fa9 0x10a2632c45509bd 0x209c47c4c678766 0x23dc61c8405121e) (w 0x13ec29181ff0e2a 0x1c8c48386010c06 0x209e48086971216 0x23e4443821718b9))) (q (q (w 0x1c5447b8405081a 0x16642cd890f10ca 0x1b4c36d88270b06 0x14ec2298c5f18c6) (w 0x1a0c08c88fd1202 0x2bdc0f1482798b6 0x2644214c5b8132 0x318e1e7870498bf)) (q (w 0x2c3a309c4410c25 0x99c3084b0f820e 0xdb6132836c8c23 0xa8214cc2610531) (w 0x99c30a42a184c2 0xdae132836a8c2b 0xb6a2a0c43f0a81 0x98c16f42db84c6)))) (q (q (q (w 0xb7613182dc85bf 0xa7a255c43d0955 0x10ec237429f84c2 0xda6132836888df) (w 0x12a2256c43d0959 0x10f451244a9887a 0x29be1328a6e944b 0x2dba550c5e51541)) (q (w 0x99c5d34b6f883e 0x1b7e30e86de974f 0x128222ec43508b9 0x96c16444a1886e) (w 0x191e30c86468593 0xa0a1acc25d06b1 0x10d422d428384b2 0x183612f860c88b7))) (q (q (w 0x2e4229ec1450a79 0x177c5bb4b918bca 0x278e35489e296ef 0x30025dfc5e3177d) (w 0x10ec5324c01829a 0x2a7e2f08a9e94cb 0x2e0a5d2c2651749 0x6e43e84b8395c6)) (q (w 0x2f8e2e88be28fa3 0x2f6a5e6c61d1799 0x1cd40014bdb886e 0x1cde39b80028e6b) (w 0xa395c72b0005 0x1cc4001472f8e5e 0x1cc63bb826a8007 0x9aa3bbc77904d5))))))) (q (q (q (q (q (q (w 0x1eec222426b8efa 0x11163df84448ef3 0x1d9a38bc8350e2d 0x20a43ae4767906e) (w 0x1d3e40c874e8ebb 0x1d4a3afc7f10ebd 0x1edc3b047538f6e 0x1da63db87688ec3)) (q (w 0x1f123bec8310fe9 0x20c43ab47b79062 0x1e0641887808eaf 0x1caa3c3c8330f0d) (w 0x20cc3bc472b9066 0x1eee41187f68ef3 0x201a3a3c8230e8d 0x208c39747bf9046))) (q (q (w 0x1dde41187768e5f 0xa3dec8230f79 0x204422240039022 0x1d363f3874c888b) (w 0x1cd23aac7e70ea9 0x1f9c62247358fce 0x1d263d487488f8b 0x1cda3c6c7a90f19)) (q (w 0x98400b47378f52 0x9c6138801684c3 0x5a133c267002d 0x99400b426384c6) (w 0x9be137801684cb 0x5a3d4c8d5002d 0x238c00b47e7914e 0x1fd647780168fe3)))) (q (q (q (w 0x5a3fbc8eb002d 0x23cc00b4807910a 0x206647380169023 0x9e200bc841002d) (w 0x3c13c40098012 0x4e0098278801f 0x183213cc8d704f1 0x1842306c6170872)) (q (w 0x110413346178882 0x1ea621987a884cf 0x1fc23f3c8b30fcd 0x25c43fa47f192ca) (w 0x1fde4b687f68feb 0x2042403c891100d 0x25a440c481192ea 0x5e42680169033))) (q (q (w 0x2fb2411c25d1799 0x209c39248298422 0x13ec29189c6904f 0x30cc2ef88269063) (w 0xe6c53748278bbe 0x20d6086857a9067 0x20de48487111201 0xac14e4827904e)) (q (w 0x2216019846e9083 0x229e007800904c9 0x1af246ac7111211 0x43c5ce48d78996) (w 0xbb416e48e3800e 0x3408988e787fa 0x23be3da842691d7 0xe92479c73d0d65))))) (q (q (q (q (w 0x1cd43cd4bcd8ad2 0x2fb63d283928f37 0x291a622c68f1719 0x154c36c4a478aa2) (w 0x2bd40f14c698da6 0x1c92636c4e118d7 0x1bc2564c6f8d32 0x31ce27b84ef18e3)) (q (w 0x1a5263ac62f0e49 0x315662a869585f2 0x99a63bc6e31869 0x1aca63cc15902a6) (w 0x4aa63dc5071636 0x7dc0ec8103070e 0x148c121860498fb 0x1b416e4c7f8baa))) (q (q (w 0x23ce47984269903 0x2b4a641c6a50e49 0x27bc37e4c858d32 0x1904643c42913df) (w 0x322635e86b9062e 0x3c00980091619 0x323651781e49917 0x2ec41d2828d07d5)) (q (w 0x31ae63584dc991f 0x31aa648c0070381 0x2eba649c0990a0e 0x54c1d24baf86a2) (w 0x11b45864c9586ca 0x326615583a2992f 0x31da64dc53f0b01 0x1c3448045a38b46)))) (q (q (q (w 0x327634d872498ef 0x2404413870d1219 0x1abc51484da993f 0x328634486bc9453) (w 0xbea651c1e11151 0x23e41d681710782 0x32962ef860285f7 0x982653c1310afd)) (q (w 0x2c40fd4ca98062 0x32b611a8a869957 0xd2e21882f10695 0x4a2657c5910c05) (w 0x1a543904cb18bc2 0x10a439e86b48d2b 0x32d61e787069967 0x1bc2471c11511c5))) (q (q (w 0x177c30046f18712 0x32e622a8580996f 0x1c8265dc0330b01 0x177c30246f18de2) (w 0x32fe25f8676997b 0x2d5a660c21f1781 0x183c3648b8d098a 0x325c5104cc38d2e)) (q (w 0x2ba4307869f05b2 0x325e341853f0232 0x1c8420289d305f5 0x282432186db0dfa) (w 0x27b429f8c97120e 0x242c28185ef0fd6 0xbee3418119121e 0x2d5c32686e91915)))))) (q (q (q (q (q (w 0x12fc1678b8d0d72 0x314433b8679097a 0x331634b811911fa 0x1b246618b9716ad) (w 0x2ffc17d8cc7998a 0x23dc48481190d06 0x23fc47e87150e22 0x117217dc90d1202)) (q (w 0x179c39240218042 0x240c38682fa9993 0x52c2bd42fb9202 0x176c2294ccb8bce) (w 0x105c47c4ccd8bb2 0x333e1038213110e 0x52c2bf888503f5 0x1f7c2dd4cd18bce))) (q (q (w 0x27240f18c5309b2 0x28546678c49139a 0x140c4838cd11152 0x23fc487890b192e) (w 0x114c25785390232 0x23f448486830a76 0x33446618cc499a3 0x12bc3e287f90c1a)) (q (w 0x464341853b08a6 0x1c5438888f71212 0x240447d890511fa 0x162c43285850b12) (w 0x334663b890d121e 0x2fea669c11911a9 0x14ec6234bfb97fe 0x2fec6684c478dce)))) (q (q (q (w 0xbee480890305f6 0xb9c1bb82a71469 0x190c5e986fd0d6a 0x325c4838a359412) (w 0x1a0c2a78453095e 0x1c5438888f71212 0x2c6c4f6870d121a 0x23f42f787ed0fd6)) (q (w 0x160c48788c5120a 0x2fec481890b0a06 0x2eea5fdc8ff1206 0x330c3414bbb8aae) (w 0x1c4447b8909198a 0x334c5dd84530e2a 0x2fec47e870d121a 0x109217dc90105f6))) (q (q (w 0x43c2a04bfb844a 0x18da661c57f0aee 0x334623186990c96 0x29f62f38a7d1151) (w 0x3342669c44d18a1 0x29f43924cd58c1e 0xf741eb8c8a94fb 0x121c24186b899af)) (q (w 0x1af424686ba99b3 0x33760a5857e99b7 0x8626e802109b5 0x7d24fcc69f13f1) (w 0x183c33b4cdf8296 0x1b7a671c69f19c3 0x1b42672c6fd06ee 0x114c2ac8ce78a76))))) (q (q (q (q (w 0x339e3738ce699d3 0x15fa672cce50ded 0x1ba43694ceb82a2 0x104419f8c8a99db) (w 0x23e442184150862 0x33be0ff821f043a 0x17363de87e50b99 0x12823f2c3450861)) (q (w 0x16e26f84db00b6 0x2192678c4c301d9 0x86467788f919ae 0x1a5c5394cd7843e) (w 0x4c40a58ca294e7 0x1ad425c89f49947 0x15fa4fac6430d5e 0x118c2bb4cef88aa))) (q (q (w 0x33d654885f099e7 0x118c4fc84910aed 0xf441d24cf78d06 0x33ee24c84dc99f3) (w 0x33f631f84870c71 0x1a5c3428a3d16ad 0x33fe04f8b2a947b 0x3312680c5b30bdd)) (q (w 0x1a145ab86c919a6 0x12fc6284cc591fa 0x15fa669c60f19c2 0xdec1b54ce188da) (w 0x15fa682c3fd1a07 0x33642bb4d0788ca 0x26fc2218ce49a13 0xddc39c880f1042)))) (q (q (q (w 0x282437e82e7054e 0x1fac58d89ed0d6a 0x190c2f78bd30fda 0xdde54c81e0854f) (w 0x110e245849114e5 0x3422410ca5707f9 0x282634b86850886 0x2f4c33386651601)) (q (w 0x140c4628905054e 0x2c0648589070c86 0x205440f89ed19c9 0x17042df89f50f8a) (w 0x1ee22dfc643054e 0x298c514860d0936 0x10923dcc5030c86 0x2ce41038a2993e2))) (q (q (w 0x1034202888711f2 0x1a04531c7210db6 0x332c0a888a90f72 0x15dc2bd886508aa) (w 0x16fc2c185850b16 0x241c48586430a06 0x1a0c67b84711412 0x240446288fb120a)) (q (w 0x331259cc90d1212 0x2ffc1534bd38d2e 0x1c4438688c5120a 0x3316281871511ee) (w 0x52c0a88a631151 0x26fc5bc8ba099cb 0x11543dc8ba198a6 0x20343068ce50afe))))))))) (q (q (q (q (q (q (q (q (w 0x162c3e288650ff2 0x33142c185890b0a 0x114c48384af0c86 0x241447e8c970232) (w 0x242c281853b11f6 0x24244878b3917a6 0x23dc386890d0e22 0x331626989010e2a)) (q (w 0x3396374835f0da5 0x3144329868d1916 0x183c34f846313f2 0x328a329c44d11fa) (w 0x19ba2f6c5b70bda 0x2a3c2f685f319ae 0x1abc40e881b145e 0x1c5447b86810d1a))) (q (q (w 0x17b653187111212 0x15fc0a581511152 0x160c480871511ee 0xff2337c58b10ca) (w 0x1b24366867d00e6 0x2c34340872105b2 0x19bc22a84650f72 0x241c32185bf0b0a)) (q (w 0x140c66284710ca6 0x2ce429f8bd31216 0x134c46288fb120a 0x243438a88f7121e) (w 0x240438889090e1a 0x5c462f8b0a8cdf 0x15f418b83430262 0x336c6458a7d11f2)))) (q (q (q (w 0x102c202844319b2 0x2f4c5ab86830dd2 0x29f648784d30d0a 0x298c6458cf904a5) (w 0x1ba4205840d080a 0x241c39086430d9a 0x325c08c82fb0ae2 0x22a42f5890f0d06)) (q (w 0x17b217dc90b0bce 0x219438a88f702a2 0x2a0444345ed8b16 0x2ffc2f98cd70426) (w 0x1a34357881b151e 0x242438a88f70d02 0x314259cc5030e22 0x15f459c87210d92))) (q (q (w 0x179c454872311fa 0x24343888909089a 0x2ce626989010e1a 0x2ec41d282ad1915) (w 0x298c374840b0d96 0x1ee4340872118a2 0x16142f68b3908aa 0x241c32185bf0b06)) (q (w 0xbec22684710ca6 0x22a453e890b0a06 0x23f433787230bce 0x134c46288fb120a) (w 0x242438a88f7121e 0x2404386890d0e22 0x23f4663868285f7 0x10342ee45bf8d0a))))) (q (q (q (q (w 0x19be226844f0bdb 0x27346514a638b7e 0x22a450a8195040e 0x221c2bf88650296) (w 0x12bc2ed85830b16 0x14ec4838453054e 0x23f43418c970232 0x242448788c5120a)) (q (w 0x19bc48585bd121a 0x24344848a631202 0x18345d042a78bd6 0x1ee43e287f9101a) (w 0x190c2c48585095e 0x14ec4838b0108a6 0x241447e8683192e 0x1c5447b890f11f6))) (q (q (w 0x1c3448687111212 0x19bc3dcc90b0a06 0x242c28182a708aa 0x23dc2f584d314c6) (w 0x243438889090e2a 0xbec2de89010e1a 0x78c26c85ba854f 0x12bc50a89cd0fbe)) (q (w 0x242c22989070a06 0x312429c853b19a6 0x4642df87b9199e 0x243c26988fd0d06) (w 0x1c34486871511ee 0x16f448087111212 0x179c454872305f6 0x23dc17d866f054e)))) (q (q (q (w 0x4662f589010e2a 0x1812153c1110749 0x45447542fb9756 0x62457f818a89b3) (w 0x177c65782fa8b7f 0x18042938c9e8cdf 0x1ee62418cc28a4f 0x165c54b48c5889e)) (q (w 0x2c32475c5df193e 0x15ec2bf853f08ca 0x298e2218a96942b 0x314453ec64b0c25) (w 0x2bfe342869714e6 0x240a580cc771219 0xe8a475c11911d6 0x5c45304b3986c6))) (q (q (w 0x86c40e87b50852 0x101447c89c71382 0x120c4fc8843120e 0x221c27d848d0a52) (w 0x242c4138bb90bae 0x1c4447b8909151a 0x209c480890f0e2a 0x23ac08c89031602)) (q (w 0x62c081812c82e3 0x177c0b841038312 0x30ba0b8c1191206 0x102c64548eb8232) (w 0x23ac2cb8526951b 0x4644818b01104e 0x1f440ad8b0c8a4f 0x271a475c71511ee)))))) (q (q (q (q (q (w 0x7943b88b1b080a 0x241c47588a90132 0x242447b853f13f2 0x1c5442185770262) (w 0x14a42418a610e22 0x180448084fb091a 0x240c413890f0bbe 0x5c40ff8b010232)) (q (w 0x209c2cb85271216 0x149e08c89031602 0x1f4450a815511d5 0x17ec2fc8b01104e) (w 0x240438a88f702e2 0x17e608c89030a4e 0x196435e840b068d 0x17ee3428a730d2e))) (q (q (w 0x17ec4858507138d 0x210c63087711636 0x241c0ff824b0492 0x17ee26988270ca6) (w 0x29cc32c84071519 0xf0409b8c0a8fa3 0x203417389be9087 0x13543e286b50d5e)) (q (w 0x182c2dd8c530936 0x151c36a86d30a72 0x20bc37c86fd0db6 0x300c3f18805103a) (w 0xf0442188f506c6 0x7fc23888fb120a 0x6542fd88650b7a 0x17e445485d7110e)))) (q (q (q (w 0x17f43e8890b0c86 0x2424329890702e2 0x1c5447b88270e22 0x46448185271202) (w 0x46648784d31602 0x23dc08c840511f1 0x338208cc9010e2a 0x1f2c3b9417182b6)) (q (w 0x1a3c390452780b6 0xea41bc836c8bf3 0x56414b85fb8756 0x15fc0488c648ca7) (w 0x153c51247d183fa 0x203627e8cfe8fc7 0x210e2ce859308a5 0x114a454c64f0c6d))) (q (q (w 0x27122d3c5af0b4e 0x1d922d7c557098a 0x1a1c35c48eb972e 0x36c0b481e4920b) (w 0x241e34f861282d3 0x15f2484c3610755 0x1c141d485530c5a 0x154e1ea81510e0e)) (q (w 0x1c024e2c3c90e09 0x194460d4a158dda 0x1aec1598706944b 0x2c3634286970cae) (w 0x29ca5d0c2eb068d 0x13ec5664bd39756 0x300e2b5863697ff 0x2712482cbab1209))))) (q (q (q (q (w 0x1aac39249c58dca 0x312609b81e0985f 0x3146372835f0da9 0x10941d68a3b1779) (w 0x1c5447b840511f2 0x8642f887f30f6a 0x15a42de85db110e 0x1a0c4328c391202)) (q (w 0x210c2ce85a10d16 0x4642c1890311fa 0x1a0e48088d51602 0x30e2443c08701d5) (w 0xe0454645ed8bda 0x2f2c480871511ee 0x1a0c46ac6e10e0a 0x2352341c1191602))) (q (q (w 0x46458088270b52 0x8ac0fc41198d06 0x4a447f46838172 0xadc32e48d58232) (w 0x23f617782da91ef 0x240e2348a230afd 0x114c511c6ed1735 0x288e2278a229477)) (q (w 0x2a36344833d0d79 0x2c06229868b0de1 0x19fc5dec06d09e9 0x10c2629c6a1094e) (w 0x28042f84c5f84a2 0x319622785dc9403 0x2e0241bc8d5106d 0x55c2bd48d5897e)))) (q (q (q (w 0x2dec5d84b818a7e 0x128c4f04b7b86c6 0x188c012845a93c3 0x116e25184ee804b) (w 0x2e1a59dc5111675 0x14fc2bd45178a2e 0x110c5dd8452970f 0x279c3f94bbb8d0a)) (q (w 0x322e15986be98ef 0x119c5508c7109ed 0x325e03981f898e3 0xff264fc45f18e5) (w 0x12fc5cb4ca386ce 0x23fc2f28836972f 0x2f1c2fa41198232 0x38c02948378d5e))) (q (q (w 0x23fe2a7854081c7 0x2da2662c5e50e49 0x119c2f2857f021e 0x44c0858bf296d3) (w 0x18dc2488a20998f 0x2d465a885f4999f 0x1bc6228868f0de1 0x194466bc3e10e0d)) (q (w 0x1a9423088a899ef 0x9601286209153 0x2f0c5e3cbc70d69 0x27ec66e4bc38a1a) (w 0x33e632186b499bb 0x33fe22f853f0aed 0x7da684c1450305 0x2e3c3034d0b82a6))))))) (q (q (q (q (q (q (w 0x343e2cb86009a1b 0x165c580caa71601 0x12142218c729a23 0x1bbc3824d13889a) (w 0x345e34788429a2b 0x2a9a68cc5510ec9 0x16a630386050b52 0x2a9a5efc13717bd)) (q (w 0x1a6c6894d1b8b2e 0x1c8437f86b89a27 0xe243814d1d8d1e 0x34865e385f49a3f) (w 0x3312691c14903f5 0x2b2c37c4d258d42 0xd408782609a4f 0xc4c14a86109a53))) (q (q (w 0x56c0fe461185aa 0x34b638889229a57 0x15fa697c1ad1195 0xf044934d318b36) (w 0x34d62c588669a67 0xff269bc7f30be5 0x183c33f4d3985aa 0x15fc2a78a269a77)) (q (w 0x23d25c8cb9108d2 0x6bc6974d3d96a6 0x34fe16c83fc9a5f 0x313e2c583c1189d) (w 0x1cda6a0c9dd0605 0x1cc26a1c1a1034a 0x1cd26a2c319063a 0x114a6a3c1a3034e)))) (q (q (q (w 0x18046a4c5d50ba2 0x2be62928af89a97 0x9ae18c831d04d5 0x232a4f1c4a313c5) (w 0x35360048013001e 0x18f26a7c0b30625 0x9540c04d518512 0x355614486389aa7)) (q (w 0x178c0d8822f03f1 0x356625e84ac9aaf 0x19fc33c84c10955 0x272e4e586229ab7) (w 0x10c2577caef09b9 0x357e19f8d5d87ba 0x321e1908643190d 0x284e37e8a130c49))) (q (q (w 0x3d415e849500a9 0x3586158829e80ab 0x1b961af86e50da5 0xc3a6b1c2370861) (w 0xbc435e4d658512 0xf5c1ee8d4c9acf 0x35ae0ca81e29ad3 0x35b61b9881f0dbd)) (q (w 0xecc56585a110e9 0x35c610e88809adf 0x35ce23480b509e1 0x35d623480b509ed) (w 0x15fa6bbc27b0609 0x2c526bcc5771a52 0xc126bdc273065e 0x12f429847978f2e))))) (q (q (q (q (w 0x2ae655c84289afb 0x99247fc8ff0afd 0xdfc1b44d7f821a 0xe926c0c6d90da2) (w 0x14fc5164d8387aa 0x35666ac84f6945b 0x1f8e27b87e30afd 0x16042bd848508dd)) (q (w 0x361e4f686f89b0b 0xc526c4c2930751 0x2ae26c5c26304c2 0x55446f4ab98766) (w 0xac414c4d8d82b6 0x21ca6c7c6370c7e 0x4445ce4d91844a 0x365609489969b27))) (q (q (w 0x11aa6b7cd6f1239 0x118c6c7446b8d4a 0x3666236863e9b2f 0x19da6cdc27f0609) (w 0x7da47ec67f11fa 0x5544314d9d82aa 0x3686233863e9b3f 0xe926d1c46308a5)) (q (w 0xa7413a82ad06da 0xfe43694da58bf6 0x36a619188469b4f 0x2fca633c32118cd) (w 0x1f8e2338b7d0fc6 0x289e2a78567144d 0x15fa4eec9dd0601 0xe426d5c491090e)))) (q (q (q (w 0xc126d6c7ab1562 0x1a5c47e4daf8136 0xe0421683e291fb 0x17ea216c7051796) (w 0x33ba6d8cda50062 0x298464f4cef8b06 0xd945ce4c9f889a 0x36d613f89949b67)) (q (w 0x36de30385d1037d 0x36e60a0814711bd 0x11aa6ddcab10729 0x19ec4c6446b818a) (w 0x36fe316829c9b7b 0x1ee03d807d1659 0x1f60cc811b0389 0xda20ccc6e117f1))) (q (q (w 0x12fc1bd867d07ee 0x210a6e0c68b0e42 0x4546e08dc3887e 0x370637086d30da2) (w 0x29bc1bc840b114d 0x4546e087051796 0x1b8436986d1087e 0x19e4260867e94df)) (q (w 0x26c054883e9b83 0x22d404b884e9b8b 0x141c35a4dc79b8a 0x20de28188369b93) (w 0x17d26e5cdb51239 0x2c2a577c50315de 0x8444244dcd8642 0x4626e7c949115e)))))) (q (q (q (q (q (w 0x6c40fb4b6596ca 0x22d40c988929ba3 0x4dc5854dd3925e 0x375e17c86789bab) (w 0x140c26e4dd9859e 0x140c19089449bb7 0x22026eec6af0d62 0x2a44574ddf843e)) (q (w 0x243fa4de1928a 0xcac4534de3801e 0x24467432b8662 0x9841874de5801e) (w 0x9e4007800904c6 0xc3c0358ca89bcf 0x179c0fb4ca98622 0x37960098de49bd3))) (q (q (w 0x379a59fc5e9167d 0x3c3f34de78026 0x234a6f5c0130012 0x37b6004800f0026) (w 0x234a6bdc69d1af5 0x1a741874def8186 0x37be05e8dee9be3 0x1bea6f9c17f03f5)) (q (w 0x6e44694df59402 0xe641f24df7836e 0x15fa6fcc2ad06f2 0x183c31f4dfb8bce) (w 0xacc156830e9bfb 0x38061188caa9bff 0x60a701c9c90c45 0xbe4390404b8096)))) (q (q (q (w 0x381e08883aa9c0b 0x375a704c6911af5 0x33ea6ebc6a3059a 0x1a8c3924e0b95da) (w 0xacc156830c9c1b 0x141428689809c1f 0x6e40db88e09c23 0x8d40fd4e139266)) (q (w 0x2e9c3694e158bc6 0x228c2c5885e9c2f 0x264c2c588729c33 0x38762868a029c37) (w 0x387270fc6991631 0x170c4454e1d8446 0x2bb426e4e219266 0x389634286ba9c47))) (q (q (w 0x3672713c49d09b9 0x14fc6c24e29835a 0x179c0db8d9c9c57 0x2dc05e80169b3b) (w 0x2f6c26e4e2d8186 0x38c614883aa9c5f 0x38ce1ec83df0011 0x356a185c30b0e49)) (q (w 0x2c456e4e358d46 0x38de0ae85e70156 0x7f271cc69f0c79 0x185a71dcd7f019e) (w 0x60271ec6970d32 0x124599c1891666 0xad40c04e3f828e 0x390e2f381f89c83))))) (q (q (q (q (w 0x38d2722cd9d10c5 0x1a8c51b4e3585aa 0x2d062488b40946f 0x391e2bd8c1102c1) (w 0x114a724c2871a9d 0xc4a725c5230a52 0x1c8c726c02f006a 0xea41d18d7f1c9f)) (q (w 0x1c142488c3e9ca3 0x740204c3f8e06 0x113429b401d8902 0x114429844818a6a) (w 0x14de28185f28a6b 0xb7a729c8b3154d 0x1ac272ac31300da 0x39661908e578c86))) (q (q (w 0x396e19e83431bd5 0x3976460870d116d 0x2d5a698c5df1a61 0x1a6435d4e5f8712) (w 0x1c4445e4e618c92 0x399638788c09cc7 0x22b4733c715116d 0x197a735c40b1cd3)) (q (w 0x197e35e86c10d32 0x1a14731ce63116d 0x39be15986c09cdb 0x39c6370870b1181) (w 0x39ce5868bcb117a 0x195c1598d170d81 0x1c0a73ac8b30b5e 0x29cc45e8e751ce2)))) (q (q (q (w 0x195c4598e730b5e 0x39d65d586009ce3 0x22cc73bcd170e41 0x345e4598d169cf3) (w 0x29cc73dc70b1179 0x1ecc54785f509f6 0x1aec34b8e7a9cfb 0x220410f8427062e)) (q (w 0x377c73e4e7b881a 0x160c68b8e7b081a 0x39c473c86e11182 0x10144574d178cae) (w 0x93c2d44d179a2e 0x101472d8723081a 0x148434786c11a3a 0x345c45c8b930b5a))) (q (q (w 0x39cc73886571166 0x345e73484071bd6 0x11ba68ec52b08a5 0x330e2a08cc3000e) (w 0x377e248848513f1 0x22cc734846d14ad 0x14fc3f34e7180ea 0x1d473886d908da)) (q (w 0x339c2294e718c1e 0x22cc7388dc108c6 0x339a738c60f0d3e 0x338c4598c230c1e) (w 0x33b2738c4631ce2 0x363c6f58e7386ba 0xac400282d705a2 0x27e4307869f0c7e)))))))) (q (q (q (q (q (q (q (w 0xa5416d4e799ce2 0x1b4c08a835f0fce 0x39e413b86e90da2 0x183c34f8e710c7e) (w 0x39ee29f86d89cf3 0xac473c8e6b1bd5 0x27e4307869f0c7e 0xd7c7344e799ce2)) (q (w 0x1a346f586e90da6 0x39c44fc863f0562 0x1a7c3078e790cf2 0x13c439184f29ce3) (w 0x13ce34d86be89e3 0x218273cc3cf0745 0xf2c2184e7d8b16 0x54c7038d0a9cff))) (q (q (w 0x1b3408a836c9c0f 0x11442994e8186fe 0x3a042bd4e83889e 0x3a161e78c63074a) (w 0x1d92743c37f0745 0x188a744c577090e 0x1b41874a1b9436 0xe8c086836c9d17)) (q (w 0x179c66e4e8d8752 0x3a3e2aa8cca99bb 0x622748c48f00a5 0x299a749c049029e) (w 0x3a2c1894a6785ae 0x11345f48a969d17 0x3a5e73888c09d2b 0x3a6615b82b10625)))) (q (q (q (w 0x29740dc81b715b9 0x8046244e9b82ba 0x3c00988189893 0x38ce1ef83d91c66) (w 0x3a762bb84870e0d 0x3a7e30b82891bcd 0x1284164878d0f9d 0x20fc11388b88f1b)) (q (w 0x140c48c4a5394a6 0xcfc6a64ea1924a 0x2a448c433b8676 0x2a4e10f8a929d47) (w 0x3a960a081471195 0x2e9a30ac4410c29 0x10fc6944ba78882 0x2b963518ae49a53))) (q (q (w 0x29723f7c6990fdd 0x17945be4a5d8bce 0x35a61e68d6896fb 0x11aa529ca531b9d) (w 0x10f446a446b8bd2 0x76152801c91ab 0x3a92152c43f172d 0x179c6564b978292)) (q (w 0x2bee34c8afa995b 0x1a0a22dc6a108b5 0x179428b46838bd2 0x35d62f28d748a2f) (w 0x229a6b9c5e51ae5 0x1b146b648a78026 0x35963538d648d8b 0x38926b6c1471c01))))) (q (q (q (q (w 0x1a946d04dcf8d2e 0x38060af8e309b43 0x311a5cfc5e5173d 0x122c4624c478b2a) (w 0x240e2f28902918b 0x35ba689c48b1a25 0x1a8c5334d6f883e 0x38962ce8e9c94cf)) (q (w 0x31c240bc00b102d 0x1c3294c718bca 0x327e2f28c9e8ca7 0x289a3f1c5e50fc5) (w 0x9d471f4a27887e 0x2e8e0028ba29c63 0x24122a9c5930aa5 0x111c57f49058d2e))) (q (q (w 0x18465d3861095ff 0x1f425c8c00b1721 0x1406947d18bce 0x1d425540d181a2) (w 0x145a069c6770cf2 0x9e445345178d36 0x311e2ec8c46914f 0x31c267fc5e519fd)) (q (w 0x1a943f14c718d4a 0x289e2b28a268fc7 0x3a6a718c0071c61 0x8dc5d14e3f8bce) (w 0x334e34f8cd29747 0x313a57fc44d15fd 0x2c3084c4f844a 0x2e462f28b908c23)))) (q (q (q (w 0x2eca65dc02f1975 0x1a144924bb38bc6 0x32460028c909d37 0xc3c74582ef05bd) (w 0xf2c1e28de685df 0x3a965c98c629d3b 0x1832753c27b0625 0x12f42554ea98ff6)) (q (w 0x3ab6237857e9d57 0x1a7414982851629 0x3ac601783a89d5f 0x30fa759c1ad1a15) (w 0x15a43684eb58526 0x3ae675a83a89d6f 0x198275dc2191119 0x98a330c63919fa))) (q (q (w 0x178c5b34ebd82ae 0x54c1538d0a96cf 0x3afe0d781f8854f 0xb6a760c14903ed) (w 0x3b0e33c867700ea 0x1b4a762c69f1991 0x141c4bc4ec78c62 0x190c4dd4ec990a6)) (q (w 0x4c6c54ecb935a 0x3c00988109d9b 0x179c5714ecf8012 0x280437e4ed182ba) (w 0x3b4e08581ba9403 0x23276ac69d0e49 0x5441d244cf899e 0x32762f28c9c9daf)))))) (q (q (q (q (q (w 0x372276cc5d5171d 0x2e9c74e4edb8c86 0x3c00982669d3b 0xd6c4534edd8012) (w 0x3b8600982609dbf 0x260a771c279001e 0x1be2772c85b0a0e 0x1a8c5694ee78c86)) (q (w 0x46c08e807a9dd3 0x1cda03dc1c7038a 0x37aa08dc191031e 0xa2c1d04eeb867e) (w 0x19ec483867c9ddb 0xe92777c499120f 0xd41d24ef182ae 0xe92779c3631672))) (q (q (w 0x3bd601a828b1dbe 0x1b4a77bc06b0fcd 0x11b431e4ef9870a 0x3ac277dc617174e) (w 0x1ac5b04eb18062 0xd847784efd87fa 0x3bde0178ef69dff 0x2d12780c6a30cfd)) (q (w 0xe8a781ca370d46 0xa3476f4f058526 0x16fa783c3a50752 0x92c2188603056a) (w 0xe046ff8edc9e13 0x3c361ec8edc9e17 0x3c3e1e483d31db9 0x367a788c3e30e09)))) (q (q (q (w 0x2abc2114f1382b6 0x3c00988629e2b 0x136436a4f178012 0x3c004881889b3) (w 0xa141d44f198026 0x241314f1b87a2 0x17944bb4f1d8026 0x3c00488da9e3f)) (q (w 0x9fc48c4f218026 0x27541824f2392fa 0x27564ea86229e4b 0x292c793c1931129) (w 0x1c3c6f24f2983c6 0x2b9c6f184051e57 0x10540098edd114e 0x1b843814f2d8822))) (q (q (w 0x25e424e89869e5f 0x1c4c385893c9e63 0x26cc38789389e67 0x373c2028f339e66) (w 0x3cb432b8f2f0682 0x3c9e0d48f269e5b 0x3cd621f843b0aed 0x38cc79bc697169d)) (q (w 0x98c5738de30e16 0xf7c13c8edd04ca 0xf640048f2d07b2 0xf7c0078f2d07be) (w 0xf7c0098f2d07b2 0x3042719cf2d07b2 0x304600584530aa2 0x38ca796c09b1305))))) (q (q (q (q (w 0x170c46f4e33882a 0x2479cc80711c2 0x238279dc00f0026 0x3cf600780130012) (w 0x3cfe10e82191075 0x67e0cf81a91101 0x21da7a0c1951115 0x24627a1c27f026e)) (q (w 0x214a713c9231c4e 0x292a7a2c209041a 0x5a7a3c303148a 0x5740fd4f49801e) (w 0x3d360098de29e97 0x35aa7a7c27f1625 0x25c7a3473f8e7e 0x249c13f89ae9ea3))) (q (q (w 0x14dc0548a0c935f 0x32ec5bf8314941b 0xc845aa8e5896ff 0x188c36d8bae96ab) (w 0x1cec5bc86f914be 0x20043114baf93da 0x3d4e178830e9003 0x10927aac321084d)) (q (w 0x98a7abc3b30416 0x25e27acc145029e 0x2a44bc4f5b8bca 0x3d7e0548b129ebb) (w 0x22e27b0c70f1335 0x8146e64f638bce 0xc7c04b8b0a9b9b 0x123c07280529ecb)))) (q (q (q (w 0x2dc44e0895080a7 0x2dc6159834881cb 0x3c407682b50691 0xf6c1f08f2081e3) (w 0x3da61b186d49ecf 0x2d6e1d98b5b18cd 0x3dae5d3867305b9 0x1c4449f82d51369)) (q (w 0x8d453f4f6d8e2a 0x2e5613b8b9494ff 0x7e27b7c9cd03c1 0x3d427b8c5e30476) (w 0x1ed45fd42c7858e 0x3dce1e08bfa9ea3 0x3a2c18980b314ad 0x30562c48c149eeb))) (q (q (w 0x3dde14b814d0751 0xc04181801f0505 0xedc1d887389ef3 0x6c434143b18636) (w 0x1a0e1698efc876f 0x7e277eccfd08a5 0x12e45194f7b816e 0x28ce16b83108973)) (q (w 0x1c9a7bec1af1759 0x16b43824f7f834a 0x3e0e251867a9f03 0x14743034f858d0e) (w 0x17447254f878bc2 0x2fa47c4c6070c06 0xca46e44f8b98fe 0x3e3e04883129f1b))))))) (q (q (q (q (q (q (w 0x1c9a7c8ce551ac9 0x143c5f44f938276 0x3e5e3268dce9f2b 0x35827ccc58503bd) (w 0xfc40f04d618062 0x273c5fd4f9b939a 0x3e7e0df86009f3b 0x1a3c32b85a70e0d)) (q (w 0x392c3044fa187c2 0x2d5a7d1c5ad0dda 0x16947254fa58db6 0x35727d3c6030c0a) (w 0x140c5014d5d8466 0x3eae29280d29f53 0x188c31384750c8d 0x2c64265845288eb))) (q (q (w 0x15436046478d7a 0x3ebe1c681e49f5b 0x1cc430682a90c45 0x28c39b87270ff6) (w 0x9fc1808307013a 0x3dfe0d08f7e8553 0xc1a7c9c1391f25 0x18343114fb18f26)) (q (w 0x79a7dac7f91f67 0x17845414fb79f26 0x3ee62c485ee9507 0x181a7ddc0910609) (w 0x17442ea81bf1726 0x36be13f8dae8ba3 0x181430385d51725 0xaa418c83008bab)))) (q (q (q (w 0x297c1a9835507de 0x1eac4fe8ab11392 0x84c21287130e1e 0x1a3c22942a984fe) (w 0x3ef63078a6e86a7 0x1cd27dfc3170609 0xda27e0c0a3013a 0x1a5c35e4fc3822a)) (q (w 0x18127e3c6851f8b 0x3bf27e4c2390a5a 0x3bf634f860f0dce 0x180a323c5570c8d) (w 0x29141814fcb954e 0xbac17a867a9f9b 0x34762928d1c9f9f 0x4c44fe8d770751))) (q (q (w 0x35fa6bbca7b0f56 0x36241d18e8b1c9a 0x3a2c7284e4d8526 0x3f4613a841c9ca3) (w 0x2b44797849111ed 0x3f4e3078e7291ef 0x1b7a77ec68b1df9 0x151e37c86fd0a8e)) (q (w 0x192e325852b0d7d 0x1b7e1bd83810745 0x19ea7eac2bb0d75 0x2a45254fd799f6) (w 0x3f6e32c84529fb3 0x180a7eec2851d19 0x9247d34fdf9726 0xc7c04d83029f4f))))) (q (q (q (q (w 0x3f8e1da84249fc3 0x2d223cdc79b06b1 0x9841d54b49863e 0x9e40098009001e) (w 0x1d8c0d54fe59dbe 0x291418341ab8e5e 0xb04522c1e50ec7 0x3fa604b8b129fcf)) (q (w 0x78a020c04101b9 0xc4c08c40dd939e 0xc5c048827b05fe 0x974080879a85ff) (w 0x9762c18bc08203 0x29ba3cdc09714f5 0x169c3824feb8d9e 0xbe41788e609fdb))) (q (q (w 0x3fbe06383149cc3 0x21627f8c31f0f35 0x3846708884f0a06 0x18f25eac19517a9) (w 0x28c6a34ff38ca2 0xb2c19683109feb 0x3a8e75188aa9fef 0x219a7fcc0b304c9)) (q (w 0x21aa699c7291a66 0x792394c72916e6 0xa141894b738152 0x30b41894ffb8666) (w 0x3c78e4ffd850a 0xf6c3824f1d84f2 0x4340c34fff8dde 0x2b44376836b161e)))) (q (q (q (w 0x3ffc02683e11796 0x3e0a800cfff114e 0x2f2c76e4f838d16 0x6ea801c6e115ce) (w 0x26ca802c013001e 0x2302803c70d0e22 0x102c00750098e1a 0x102c2038f3ca017)) (q (w 0x2747c98772a01b 0x4fc3958758a01f 0xcf41a188a6a023 0x26e434289b4a027) (w 0xf441e38fe4a02b 0x170c5ea5017874a 0x4066388899697ab 0x266280dc3431f8d))) (q (q (w 0x1424595501d8642 0x27409c85850b12 0x35ac0f085f10be6 0x1eac3d989cd151e) (w 0x407e0ca85c31482 0x407c3d5813b1edd 0x260a7b7c1951482 0x1aea80fc97f0e16)) (q (w 0x408639186570686 0x1c8c76e8f1d0cf1 0x25dc388897ea047 0x241c70587aaa04b) (w 0xc7c04d83f7084e 0x382e4bb88510a0a 0x409e18f809b166d 0x4082814c4fb1f8d)))))) (q (q (q (q (q (w 0xed44224fa19f42 0x109418f902b90ba 0xc8460e502d884e 0x40be13083a2983b) (w 0x109a818c009001e 0x2f1c29b4d779aee 0x40644c34bc78a06 0x40d61908bc6a067)) (q (w 0x263a2b0c561161d 0x290281bc89f032a 0x40ee29b90399522 0x37605480dd0849) (w 0x40f64538f1d07f9 0x28bc1f48faf0609 0x3ebe18f87b50e82 0x312a81fc46f0af9))) (q (q (w 0x41067d78c4b8fb2 0x34de2828faf1a6d 0x11144d2870d1311 0x1514239858f0fba) (w 0x137c2fa84370962 0x3ebc3ec87f309ba 0x103412a44458a0a 0x16dc0f1458f8bce)) (q (w 0x410e4c485cc8fbb 0x20747138c1d1d35 0x1f7274dc6810fb2 0x260a3eecc4b145e) (w 0x3d9a822cf1f0e1a 0x16848228ad10816 0x263c38889b09ecf 0x411e388894ea08b)))) (q (q (q (w 0x335c79d5049928e 0x2a3c35a85f30c82 0x109c3d887b31636 0x26da66bc5030642) (w 0xff279dc98f0e1a 0x254a825cf1d200a 0x335c826c9470e1a 0xf8453a86571e76)) (q (w 0x102c80090032096 0x7fc2d08fff1ece 0x4072827c231047a 0x258480684271f42) (w 0x2c440f189cd0f56 0x25e445c80a91172 0x8f40ff904f1292 0x13f47cc4fa18462))) (q (q (w 0x30542f985f10236 0x1ecc4e68a8f03c6 0x17240ef4f998f56 0x40a42f9501d8b96) (w 0x1ecc1a18a8f204a 0x102c20384251e42 0x170c1da8f6f1302 0x255c46c897b1126)) (q (w 0x22d448c8945130a 0x8f40ff8f1f12f2 0x1c4444e497b8462 0x35aa827c8951edf) (w 0x18644c486f913fe 0x1c444b3461d8c3a 0x19a46de49ff92b6 0x14dc24c85b50d02))))) (q (q (q (q (w 0x2a3c0f18ddb183a 0xb044e68aed1636 0x2cdc3d587b10f66 0x2a43918321084e) (w 0x19a627e8a188b6b 0xdd42a483190a02 0x109421385f30be2 0x1d9c3d587e9038a)) (q (w 0x35ac151876d139a 0x264c76785c3032a 0x25cc4d388f11146 0x16143b948f18152) (w 0x3e4c2f985f109fa 0x220c44a81a70b6e 0x220e60a888f1132 0x256c39b901d1f31))) (q (q (w 0x18746b5819111ba 0x305407e813b1106 0x273454781e303ca 0xed421287ab0f66) (w 0x152418c86688c3b 0x30542f985f106ea 0x1fa40e28425084e 0x1db44e687670f56)) (q (w 0x170c6b581950546 0x245448d88891a9a 0x23c430e891f1192 0x40a445e43758152) (w 0x2a3c72d87110be6 0x109481d87b3117e 0x22dc44083b50b86 0xdd61ba88ab1186)))) (q (q (q (w 0x17cc4a884fb2035 0x27344a787e90a6e 0x37b46b585c30e22 0x22344578de1128e) (w 0x464205840706ea 0x261c0ca80dc86eb 0x252444b88b91596 0x8c47d0897b06ea)) (q (w 0x7fc08c858f047a 0x15042be40dd8bca 0x10c14e85530c5a 0xea41588561030e) (w 0x54453a83630e0a 0x163c11e8ed70b42 0x152606e83d5162e 0x3e644fe80230609))) (q (q (w 0x2a42138a7b0f56 0x18b639b901c8aa7 0x305407e81910046 0x27f454781e3060a) (w 0x29ec3d587b3139a 0x2142334c0a9084e 0xc7c47748838e22 0x1fcc62585f29133)) (q (w 0x405a48fc89911e3 0x28bc6b5497b8816 0x25ee1b1897a934f 0x36f678f870d1306) (w 0xd0c7674e5b82a2 0x405435e8407067a 0x17cc29b84fb1372 0x35ac4e687e90e22)))))))))) (q (q (q (q (q (w 0x26744c988a30b86 0x3e6608c80a90e46 0x26327d0c15112f5 0xea41588dcf0e16) (w 0x102c80b8edf07a2 0x154c18b8321131e 0x23744ad88951322 0x1c3445045539312)) (q (w 0x26dc6e789b2a037 0xac4155870d0e22 0x405c76f83d10752 0x154e2a9840b0b6a) (w 0x114c23785550af9 0x1afc4fd852b030e 0x3c1c79c82b10022 0x1341e88c010752))) (q (q (w 0x1bc480b8edf06c2 0xc5c190898f0816 0x23744ad88950cd2 0x154c2de87231312) (w 0x406a295c1511f42 0x5442a9852b0b86 0x1c344c3452b9f42 0x3e647d0852b1336)) (q (w 0x3b7c80b45538232 0x22dc7d090088cd3 0x17940ff8e5b0aa6 0x8f406e85e70a92) (w 0xc5c65045498b1e 0xc144a784fb12a2 0x9ec38885f30a6e 0x2ec43c987e9202e)))) (q (q (q (w 0x254c3b889cd06c6 0x251c3868d6b0b86 0x251444688af1bc2 0x163c11e85491292) (w 0x37408c85e702a2 0x3760ff87230bca 0xc8445f8e6b1a2d 0x154e3d984268a93)) (q (w 0x25fa2c7c28d1d19 0x1aea650c9811f8e 0x336c6be4e5b8556 0x1c8c342867b1f8e) (w 0x2f2c20d8de49cd7 0x34da7ccc6e11ffe 0x247a80dc5052082 0x24bc49888470a0a))) (q (q (w 0x179c2f28dc703fe 0x410638a8f1e923f 0x2f2c828c8a72005 0x34dc22286e10836) (w 0x3a6c7eb44458de6 0x28bc49182c1152a 0x3f641638f470ee2 0x14147ff84451236)) (q (w 0xb1e0b18723063e 0xb1c222c71510a1 0x179c2f28dc72082 0xe46df42c78b42) (w 0xea474082b10afa 0xf5476b8a750e0a 0x4642d082c702a2 0x2d244e78a4c858f))))) (q (q (q (w 0x24644c28f1f109e 0x248e2f385e51b8e 0x12c474dc5852085 0x1fcc26e8c15140e) (w 0x256c69b8faf0fb2 0x34de28289931236 0x20400e87470e95 0x36418285f30976)) (q (w 0x1d3c3c987e901b6 0x1dc44e682c50586 0x6a47ec8f471052 0x111418f85051a6e) (w 0x179c2f28dc71246 0x1d1e1d683a88103 0xc141f4874b84f6 0x1dc44e687930f56))) (q (q (w 0x213c526831f1247 0x179c2f28dc71e3e 0x281c25d8e9a949b 0x2a3c06c8c150be6) (w 0x154c4ad85050ea2 0x3f6225dc31f1326 0x12ee18f84bb1246 0x154e182874b0851)) (q (w 0x54452684bb0889 0x58c48f82c70102 0x4642f28dc703fe 0x179c12a81c301ba) (w 0x103 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(14,1188999232510689289),(16,100957333674368742474727496),(18,108210888601076362436526152),(32,370271081356612996638333846223948859146246),(37,65289410570967669760229511),(40,7822338328240803946633),(41,941344690694856838),(42,70427603630808318149271692),(45,827043686533867342118183862342),(51,6494024117452704669832),(61,3166841946425577551089311086220187494791651334),(62,85837127803393394184757267),(64,37222907334740828063091121504060448799),(104,927837191354318991),(105,8781713157805590560972),(110,67708074011070052714160281),(113,7379494858986439647366),(114,8855301942176215605295),(120,4868293345967603203088656224075916),(128,282270278373146871828672757766),(129,534854176828936409132123234440),(140,1425454),(141,123615100178952994481725446),(148,15772401871),(180,47525417885100442990887960881211252750),(184,1040453574210084999),(185,29319698112917294823981078),(204,1121529913046163639),(207,711654509138894875),(213,1825580289944514897476308764278790),(222,102265185861787),(223,1013426478418354370),(230,121508115734677),(239,15052993570294320398402),(302,8006323827735697686560),(304,873790146729820294),(305,873792345753075846),(306,873796743799586950),(307,124804368777350),(309,122105197422654854925770786),(310,873791246241448070),(311,873793445264703622),(312,873797843311214726),(316,107214464712872),(321,10847144912192706764806),(332,819750800968704134),(333,1035927981531660455),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981531652230),(338,121510196502728),(339,8191183131674529751187),(340,1349335297463591631180592896369165423851356191),(356,10994736881380184383498),(365,837765199746654346),(366,1053937981860438154),(367,1053944578930204810),(375,71939831077705953421156518),(381,72846082666534654858248352),(383,130845172359183),(389,122057670385835),(405,58640023505268317957251218),(413,7121262966551994310710),(421,72542670448848202592682128),(422,1080969475564880016),(423,136903694032953),(425,1085497816552898754),(428,11289920815357093109778),(436,837769598330101906),(437,1089971177462849682),(438,1089973376486105234),(442,2765572829193405282940955101450993174038831136),(443,29319845686869884500394006),(472,8295805143538884275084386078416930),(475,932347937874485393),(499,1116998273120780440),(500,11806208971939372072977),(534,9187577545775906037912),(545,132506923507913),(546,9664159760),(557,8670969628123868012742),(558,1468229558448218118),(565,1040445877024710791),(567,1035941177416278150),(570,891425031574052344718489354278),(576,1080987069898670224),(592,12175328519691929477130),(596,128656686547147),(597,113263389532298),(598,128656552321162),(604,269902968788200383292715319340),(615,1067447680156934282),(620,73753441168057331587858579),(632,936862535504150670),(633,1085495067505451184),(651,132505044336841),(659,454634856505781752285016908601761049657410),(661,12455143125899020334709890936725004952259201520340065971339295),(666,8265100726655300206736),(667,12987016787981905813536),(670,122060086124691),(672,133055135768722),(675,113652751966364216383176756),(676,9187190153185897865246),(681,6491118844266153468700924303376398),(688,134702188167317),(711,73148535320217816925634729),(721,9187573055923462873301),(723,1121515617918664857),(724,9187491980683265982624),(727,121510599205058),(730,552155413254707886286692417567),(735,8154433759264942268552),(742,247616118703174372530829410332),(744,616562149832822477848004788381),(746,75263934305757314929655965),(758,75264598451603160558043323),(764,134156593627341),(765,8929061901822569136274),(774,194621209395299),(776,68613440138143526198296711),(777,16242229475),(778,16242262243),(779,15705358563),(782,3164355508978533652144914881044494),(790,16617317571321613030285861654378921990),(794,1040453574210150550),(803,72846562277375322143342768),(805,8892402627246401388689),(809,8929264565456209174663),(815,74962293209714411527602344),(816,74962256325246109491724454),(820,6899906536868456636566),(823,1085491220019953824),(833,8781492450084345192587),(842,1099010266179010764),(859,869295894494970001),(866,222109201236019),(878,13872496542212319518776),(879,12282405030),(882,1121529913046163637),(885,55616491349509745386070151),(888,1117025764669882573),(907,1837531327244222522),(915,14351864145614343323654),(916,1116998270905163831),(917,14499438098204019736582),(918,297135835857880420980431011864),(919,14647012050793696149510),(920,14315123789751604543522),(921,2312442300355490579888528234397714),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,3449143),(926,3023169),(927,225319595993939682890541670414),(928,3547439),(929,157784281120800),(931,100616455241785),(932,3350793),(934,3318029),(935,3481873),(937,3547409),(938,3318037),(939,3186967),(942,3449113),(943,3514649),(944,3547417),(945,1292558934397468686),(946,69521425955102886645530818),(947,3416349),(948,3547421),(949,86744006635571494795870222),(953,14315123807345938333762),(954,1657439569421598768),(955,14647165183078376472610),(956,14499591248083033849922),(957,8191142586633432547467),(958,3187043),(959,8191196629828960985235),(960,3186983),(963,3219755),(966,262470491963684848499740205066),(967,166580374143008),(969,3481903),(971,34155991687194967395319822),(973,19646815667855576958943249),(974,16175161566),(975,1400645325454360590),(978,3547447),(979,3416379),(980,80273610948675),(986,3547457),(987,3187015),(988,8929224049554183823561),(989,3252579),(990,14647165200672710262850),(991,3252585),(992,1085498367919128681),(993,1013431976714764369),(994,14942313105852063088706),(997,3187019),(1000,100953275647418391828496463),(1002,1099008066551611586),(1003,3514703),(1005,999905230819901593),(1006,28110882973792946496987150),(1007,3383643),(1008,3416411),(1009,127007485771918),(1010,1085473625417711761),(1011,711649014735487006),(1015,1121528814205984976),(1016,1035908187906162790),(1018,1089951383434608754),(1019,1080944184179867760),(1022,74962293209729256948105416),(1023,2941263),(1024,1400676665629884454),(1027,702641815480746012),(1030,1115169303443433507736411460740919381498912774),(1032,1116972981198831736),(1035,999911280751091847),(1036,1053922586415644778),(1040,73449401720555920811966598),(1041,4316799350066922192914),(1043,1094498417932353582),(1044,3579064710499651502097),(1048,7464483870335431241857682461565031),(1049,837771247530205330),(1050,999917878626377875),(1051,34156139369260888915304480),(1052,1085491220020134095),(1056,1035923583082487945),(1057,136903761952962),(1073,684627416971264024),(1089,9664552976),(1090,1035941177416278159),(1091,53199119357155448965939336),(1100,1950094375933706257),(1107,98968060395688),(1108,1121523315976560841),(1122,133055806841033),(1123,999887088878010507),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1130,121510599155912),(1131,8892402621749313249456),(1133,927821796849270862),(1135,80273610948698),(1136,1008886590141939808),(1137,1035943925054292115),(1139,8633918497494601515146),(1141,569519521608697309735316684994),(1143,238048629882912),(1144,130567567596601802378969102),(1145,4169450593402942259232),(1147,9187573055373639614641),(1150,72846451619420630209118346),(1151,8929224046804464746642),(1153,1071975472530317447),(1154,72846451646454874102145218),(1155,1090000867967975594),(1156,842273746773524627),(1213,1094477526070403222),(1235,15975290212992829071374),(1239,9150620988537844391975),(1246,8264925050529462878257),(1247,1639370194860736556),(1248,864786795631353905),(1249,12322934001327489499206),(1250,1121529912375042229),(1251,911181903773496907051444265040),(1252,3383655),(1253,1445712661903589414),(1254,3383583),(1255,2629919),(1256,1445673074652561430),(1257,14832279698),(1258,1364647868610920486),(1259,9150621011627119288416),(1260,9150621011629736509529),(1261,69518842983037269615321177),(1262,1445681871819456550),(1263,9150666047626010296409),(1264,71939757236698009872507022),(1265,8670969627573977735313),(1266,36574286156398625823326246),(1267,1950094376537817120),(1268,2941215),(1269,1292568830941724704),(1270,3449209),(1271,1445722007819452472),(1272,1445722008624889912),(1273,36574286156377732283760672),(1274,500915750973232424705161973518060919259202),(1275,9150593986187708997784),(1276,1094503917638443206),(1277,119310703411353),(1278,3383599),(1279,1916995),(1280,36573843403009611417452576),(1281,299615645461932312132019552281),(1282,36574286124865180886564896),(1284,1085496717712441545),(1285,1292586425275514912),(1286,279803768724178316658479456278),(1287,3088695),(1288,1013423728632537241),(1289,36573843430029008950460454),(1290,136904768684245),(1291,8855473062466563088465),(1292,2028448957264014187371642338213922),(1293,1914087023150120998),(1294,824256599686439062),(1295,130857723322563),(1296,74962256325246109491986630),(1297,1121528264047395029),(1298,1121523315305275561),(1299,1071976022487457934),(1300,4464634540573453647904),(1301,954878033860771985),(1302,133605830647955),(1303,3547423),(1304,1950076232918056974),(1305,8781708621766947094667),(1306,34349391979108191297809778255867320902750264983586),(1307,1058448728514674830),(1308,11142297321521979711530),(1309,75264487744112721953095874),(1310,8966203116540420317386),(1311,3023151),(1312,11806425149669892284448),(1313,1080949679992873053),(1314,14206428078128464511811598),(1315,133605831188693),(1316,1523819),(1317,10551947470165694996494),(1319,11142315338119512449038),(1320,747772005199160331514836926478),(1321,1008911880251637793),(1322,1020099166546597742856454406176),(1323,8965991420966902775942),(1324,113812808974426),(1325,71939388301816535211712654),(1326,100615985512590),(1327,11437526296992653131814),(1328,122059818082454),(1329,8892389113150393884832),(1330,8892366588004559020166),(1331,1062978716488294539),(1332,1364608281359892494),(1333,226503757856800),(1334,10551974489564368805902),(1335,1121529913650462902),(1336,1013416029701980302),(1337,132506923630800),(1338,136904768422041),(1339,136905506832562),(1340,1085498367852429514),(1341,2398292919958622093326),(1342,1090003616613032137),(1343,8302034746649273950361),(1344,10536615994),(1345,1085491219751624864),(1346,1121530463808848073),(1347,999887088878035086),(1348,1013397337601638536),(1349,7416311780993062305928),(1350,8892402629445894381713),(1351,3514721),(1352,2892097),(1353,3579082725450198679581),(1354,3481935),(1355,8892344075504450085024),(1356,1292586425543950368),(1357,123155839189050),(1358,707150362641645626),(1359,1013428677307285664),(1360,127007553347786),(1361,1013431976714305689),(1362,1013423728632266905),(1363,123709890822338),(1364,1013397887356977230),(1365,716150961873731630),(1366,5866722219609308217422),(1367,1445681871819423758),(1368,3383607),(1369,36574286156372784414244886),(1370,1445722008624758840),(1371,1400655221998616608),(1372,19647073926779507122053142),(1373,1292563332980850710),(1374,1292563883072208918),(1375,3023135),(1376,2547999),(1377,1035929630799093894),(1378,1040432131183337622),(1379,15503966383),(1380,3514655),(1381,9150593972441799458873),(1382,1932097572630560800),(1383,8191286716664982528139),(1384,136905506881720),(1385,1949921),(1386,842270997189091467),(1387,1589797059895279630),(1388,194068164771872),(1389,7084265876919165763648),(1390,8191178609932020826246),(1391,842260551895662682),(1392,8781708627814328426662),(1393,14899765398),(1394,1062978718233223343),(1395,136905506963634),(1396,1094504467595583658),(1397,2398292928205429145614),(1398,3383631),(1399,34155733468823776722681870),(1400,8781650092566125289614),(1401,136905507012824),(1402,2744607),(1403,1292577078822617102),(1404,1085498365838753937),(1405,1085494517078286505),(1406,1917114),(1407,8929309628392195866825),(1408,74962330098708305973674178),(1409,116560313409685),(1410,8781492448434473517195),(1411,130857387450534),(1412,13208413754460270542886),(1413,19647110820264355939139598),(1414,1121528814138753193),(1415,116560246309013),(1416,1008892084880662555),(1417,14508844000472858901004302),(1418,74962293218737005958398120),(1419,842274297670213779),(1420,1085498366644265136),(1421,3481969),(1422,130857655943341),(1423,8781650092566124806279),(1424,999886538988011673),(1425,1116998273120780461),(1426,122060287795350),(1427,1035927975893524519),(1428,65289669010057027776749704),(1429,2028448957264014187361744988487686),(1430,2028404384168011861222355525255174),(1431,6899798441129872670736),(1432,13872496542762679066649),(1433,455616342022563348727372857480),(1434,226503757791264),(1435,2398292928205697581070),(1436,1094477526137757862),(1437,1085484072456282306),(1438,13208332681418425950255),(1439,932333094467453063),(1440,8006792252681929171110),(1441,1071985919097937963),(1442,1071985919098216587),(1443,1661854653933207566),(1444,96718529974000387191210001),(1445,13577312602189237444625),(1446,13872496541113814548536),(1447,1085498367852429482),(1448,36574286156395326617550880),(1449,8781708627814328426638),(1450,299615645646426766220542205984),(1451,134156593750236),(1452,7084261359569871495198),(1453,279794095952431733781381193750),(1454,2398328961401299927062),(1455,8264852992934283698191),(1456,130853629173902),(1457,1071952929991499918),(1458,11437765008663691845682),(1459,1013416029702013078),(1460,127008090218643),(1461,7416487435123968778406),(1462,71939646493174924548374592),(1463,1080959577744744497),(1464,8855301948225745174700),(1465,10551893420373096783894),(1466,999917878425231510),(1467,123708951306390),(1468,3449191),(1469,73450729886136376067539078),(1470,127007486197902),(1471,8781650093663489179783),(1472,1094496769738727571),(1473,999920627405693078),(1474,8191291231262544814215),(1475,1094496769738457235),(1476,999917875740459143),(1477,1013431976244854934),(1478,74962293218737005958660296),(1479,123709622419650),(1480,1071970520835145863),(1481,1121520016837673154),(1482,1116998273120706712),(1483,716156463526002742),(1484,7084382990303103352984),(1485,9187577558973267247304),(1486,8486326530506415587462),(1487,8818557095910674391200),(1488,7084346957107501006992),(1489,515043509754858294182025461899),(1490,102266796662930),(1491,16040878255),(1492,8302034751048125776022),(1493,1085491219483205826),(1494,8191075032088930558091),(1495,8539496118570289373311757392994342),(1496,1094477526070509718),(1497,8301904115868982468750),(1498,1094477526070542490),(1499,106115221528736),(1500,1013431976714641568),(1501,1085496717376848066),(1502,71939277558301698439864459),(1503,1013397337668722827),(1504,3579082729848245190688),(1505,34155991763778151360233489),(1506,136905573867689),(1507,34155991763780352463994912),(1508,8966176068551893532811),(1509,136905573990569),(1510,977397129965658290),(1511,16107044923),(1512,8154384215269987958920),(1513,8892389116998885998786),(1514,29319808829410534100279318),(1515,1094498968359362743),(1516,8302034753246612430993),(1517,2028466290842674116885172300431366),(1518,1099011915513651410),(1519,16926990841650492131713038),(1520,4464634531777360625696),(1521,72543851211628798608523421),(1522,9187564047074940551344),(1523,10551947470165694996502),(1524,1013429226861772953),(1525,29319698112917294823981070),(1526,1950089428668399638),(1527,10551803340134145040406),(1528,5756068777307792465944),(1529,127007687565462),(1530,1071985919098740941),(1531,8191070525190499868814),(1532,1099011914909311159),(1533,1441205211435040793),(1534,1035925232752582790),(1535,1932159145617358880),(1536,100616656593031),(1537,8781695141208057962713),(1538,5866758253904959512715),(1539,73450914385104509913620614),(1540,13577312604388730871887),(1541,2398328948755641090070),(1542,194068164837408),(1543,8892402627248079167657),(1544,8191349783005637443719),(1545,122059885166681),(1546,12987052816778052313120),(1547,3579082724901046706193),(1548,62870046267194771252543623),(1549,1121523865061089449),(1550,111225344855148633803726895),(1551,12987052816778924392473),(1552,1585386372356341792),(1553,1067482318531788994),(1554,122059884773465),(1555,8486331036855090659496),(1556,1067476821644869837),(1557,13208413754460270772294),(1558,824256049930616982),(1559,8855491124152126521518),(1560,9187550532427432263849),(1561,15772475614),(1562,1121530463808970968),(1563,136905506963666),(1564,136905507045596),(1565,127008090243279),(1566,1121496923670519958),(1567,9187577558973266985127),(1568,1121529911972389045),(1569,614085967522756282893936935095),(1570,74962293218733705947357384),(1571,133604958249113),(1572,10551785325185745502233),(1573,15938405764483546472462),(1574,871610736541923756916582121486),(1575,544988887400325145),(1576,1121529911972421813),(1577,8670987650219026014347),(1578,9003092100538791796940),(1579,133606502310101),(1580,1076448282543308939),(1581,24181431293125797785845777),(1582,4464634531777360429081),(1583,554655475059841308543908249744),(1584,10551893412126692425745),(1585,1121530462130938039),(1586,1008927826257715356),(1587,96718234826095207838384153),(1588,133605831123122),(1589,24181431311140196295327758),(1590,23879015370781403396653070),(1591,16175128798),(1592,1053969320358043852),(1593,71939720343210412343918790),(1594,127008828539079),(1595,1589806406348177440),(1596,1022417731398590602),(1597,15680241428789941633041),(1598,4503239689706928515274841466798220),(1599,1013431975707648145),(1600,1053937981860438159),(1601,15503966415),(1602,16175128801),(1603,299615645461891771489036132384),(1604,4888650045273050160963861810184224),(1605,8892402627796627038377),(1606,1950076232918024206),(1607,41210997066852412905024768521708699798),(1608,102265051635847),(1609,34155069322960886986653713),(1610,1094475876803010707),(1611,8191268687422998823051),(1612,828762948696940713),(1613,1094496768530497683),(1614,1974479),(1615,1071985368067809430),(1616,7674773372950952099918),(1617,1094477525197996179),(1618,123709823844512),(1619,122060287819799),(1620,71938244396500788295458962),(1621,8191075032088662122631),(1622,123705729687694),(1623,1013431976714739872),(1624,15772426447),(1625,34155991687204313848217632),(1626,1121523865061171383),(1627,123709823844560),(1628,122059884773447),(1629,122059884716167),(1630,123709823778976),(1631,8781713157805590683853),(1632,3579082729848245190685),(1633,599232500440079157037668876488),(1634,1949903),(1635,127007485812883),(1636,1949855),(1637,118761349963929),(1638,121509458231453),(1639,74962256325246109492125894),(1640,132506655146185),(1641,73450951463264434129584322),(1642,1094507216374653129),(1643,22747117208458288232893425615016040467307128283168),(1644,1085498367919333575),(1645,1085498367919333552),(1646,918843188655153305),(1647,8191075032088930623630),(1648,1040453574210011271),(1649,1094504467595583690),(1650,133605830910133),(1651,16309305557),(1652,8966135552649331278018),(1653,999917877821104281),(1654,133605830860978),(1655,122055857741895),(1656,62871706699349633019265160),(1657,1040453574210502857),(1658,1445708812874612768),(1659,1121523315305160857),(1660,13577348635934461657136),(1661,1504313881341321230),(1662,1071983720075436198),(1663,1094493470600011923),(1664,12986944727089064575051),(1665,133053122240658),(1666,8929066404872709161106),(1667,999917878022160519),(1668,7969714099905478418568),(1669,8191178615430451511443),(1670,8302034746649475563680),(1671,1013431976714698953),(1672,74962330098708306309316802),(1673,1085489570551292105),(1674,136903694680245),(1675,1121528809910419486),(1676,569519521608697313583741599938),(1677,123709890961602),(1678,1085484072456175761),(1679,136904768422069),(1680,34155991763778153507848224),(1681,8191178615430451503246),(1682,1925327),(1683,7626800096939443895885715120914528),(1684,116009685147786),(1685,999886538786586759),(1686,128655075008566),(1687,6715331001493094449206),(1688,123708346933398),(1689,1116992773347090489),(1690,6715299456500600873014),(1692,1058448728716075162),(1693,8966189605742276329642),(1694,589330489991645405782103998510),(1695,1058448728715903115),(1696,1445681871819456526),(1697,123615100291544634567647238),(1698,117269494144196338226946082),(1699,122407096840658888262115334),(1700,1013431425616593053),(1701,68010268680583500262817949),(1702,819754099772031030),(1703,8781442908838572466311),(1704,8781695141206178521257),(1705,37222278560231238344995998789048336520),(1706,8781695141208057569449),(1707,1013412731167154318),(1708,589330189051575192122328989834),(1709,8781708649256818393226),(1710,869291496448450713),(1711,869287647553724561),(1712,1049465169229701263),(1713,869295894964723857),(1714,1040428282691272873),(1715,1085498367919390893),(1716,869296444452053046),(1717,10551947455322220896270),(1718,999886538719502471),(1719,8265118726203019632697),(1720,5829873742162616893457),(1721,936862535503716487),(1722,1071971074416189575),(1723,455617245211560238652647006222),(1724,8191327255111224582282),(1725,9150670557827942441133),(1726,8265082710607321956496),(1727,873796744135131270),(1728,8966135548799832473746),(1729,1121496924475826326),(1730,8486502188486216564870),(1731,1896081971361939512),(1732,1040432681274695830),(1733,71938244391981243870298246),(1734,87421308977242),(1735,71939609680754869359984774),(1736,684600475714592801),(1737,69519986919883712622649478),(1738,1008928376214077536),(1739,71939609680756518627426438),(1740,1071983720075149447),(1741,11142297321521979711502),(1742,102815075917971),(1743,5866749245605387747352),(1744,127008761307302),(1745,1040448075846967490),(1746,599232499111764944048062873734),(1747,1099011914909311131),(1748,6862837375892594237487),(1749,128108004450454),(1750,1445686270402904102),(1751,91277699765998297211592721),(1752,599232499111764944048062873743),(1753,73450729868117028145094790),(1754,8486511133003174240295),(1755,557140121215843507535409840285),(1756,716156463526002778),(1757,1860017436120891414),(1758,67405215344347690726244430),(1759,8597079050343285055622),(1760,1071985919098724522),(1761,136903762010316),(1762,711647911263723535),(1763,927828394320977935),(1764,13577312602188029493265),(1765,8486511180284925698087),(1766,279794095989311702333623812110),(1767,132506923630768),(1768,8191196629828961018006),(1769,7600896314770914394139),(1770,160949132097932079029763121166),(1771,129207784300717),(1772,1071985919098577069),(1773,12322934001327489499150),(1774,911186135677808726171221499951),(1775,1094503917571219657),(1776,7600923336362504347663),(1777,8929034874177625145458),(1778,837768498281513018),(1779,8781460923787441963176),(1780,87971601793174),(1781,810742502202261534),(1782,864790096045736000),(1783,7084337941660231131200),(1784,1085464278964977830),(1785,67103389708793261648429198),(1786,36574286124867380446691360),(1787,7084391984856363483200),(1788,1116998273120755879),(1789,118760544657558),(1790,8966189605742276296870),(1791,1071958427885191337),(1792,100617260753031),(1793,1860043827621675046),(1794,16376365229),(1795,8191178618729053544595),(1796,1117025214175502509),(1797,2698711434626829781639266783535702203347361824),(1798,15772401839),(1799,833262149740863630),(1800,1080977169931051089),(1801,8264857502583775559738),(1802,1013397337601654926),(1803,9003105614084372316335),(1804,9150287705671201398812),(1805,1116976276981891161),(1806,36574175471427282584936465),(1807,1085494518353567920),(1808,8264979100320718872634),(1809,1860030631871332366),(1810,1121518367100444856),(1811,827014676003959742973000204302),(1812,999887088878067859),(1813,73450730043775005798588550),(1814,788217355763310608),(1815,454633859402228370675813027716574434410502),(1816,55616823422433217888854151),(1817,16712081601),(1818,8670987641421523443850),(1819,824246152782291087),(1820,1058473471284658342),(1821,36890255539784608810526375036708798598),(1822,16175194339),(1823,842273746303697030),(1824,55617118610871343442477204),(1825,87971601793166),(1826,56523185741243413871771672),(1827,67103352927907749632868498),(1828,8781442908838773792903),(1829,1013426478418247825),(1830,71939609536631984769859759),(1831,1004399485672153223),(1832,589326863472449989976341733542),(1833,1013431425616298014),(1834,589330187723269991831885406374),(1835,13577348635934797389872),(1836,111225640025577860217970735),(1837,8892402629997260775591),(1838,16241639454),(1839,132506923532469),(1840,136905372786861),(1841,15704768542),(1842,133051510644766),(1843,10603683870),(1844,12483543070),(1845,596758131592601412965684822160),(1846,132507057242142),(1847,8892393620597372297385),(1848,1094503917570736158),(1849,133605830877365),(1850,72846082666534655126831298),(1851,9187577559522351980738),(1852,1121502422369714342),(1853,133605830836371),(1854,5829855740962542395422),(1855,869295345208991904),(1856,134704335896755),(1857,1080981022584717456),(1858,75263823598263028034232470),(1859,1103483076057931942),(1860,70428415494743934446977218),(1861,1071953480082833547),(1862,8929061902373466046630),(1863,972894628171948181),(1864,941344690761965702),(1865,7969822195093433688199),(1866,72846082666524208289546393),(1867,1058472916629209118),(1868,1071984816164249742),(1870,68613661539609205741576364),(1871,589330189235921020824535269543),(1872,8855364996965891448886),(1873,7600878300365559554063),(1874,75264635295540715751743671),(1875,1071953480082636839),(1876,224308023345251),(1877,114912791191690),(1878,69521425955100687219212422),(1879,74962293209700666021634215),(1880,101167351849095),(1881,8191178615430451536019),(1882,75264635363083714307678375),(1883,1099011914909556887),(1884,75264635363083714307678358),(1885,7084252339176946802713),(1886,7158160953349493571718),(1887,8191075032089131860107),(1888,8191178615430451511449),(1889,71939794188743396533059756),(1890,15772475551),(1891,9003105614086855344295),(1892,8265069165717538734161),(1893,9150675058121249792105),(1894,4827693860812459306241722286162054),(1895,1116991675178483832),(1896,13087727775),(1897,711654513434615946),(1898,16175055023),(1899,101167352135833),(1900,1013431426757443741),(1901,111225640025575109828149265),(1902,124806650757288),(1903,842273747646120104),(1904,58639543853887556504600710),(1905,810742502202335366),(1906,8929151952371149840465),(1907,13872496542763753201720),(1908,15772426415),(1909,58337312421504095767109662),(1910,6789226075724801294471),(1911,1090000867967713355),(1912,101167352135827),(1913,1094477526137757831),(1914,6899911046515666509959),(1915,5829869268257387700254),(1916,1094498966681591986),(1917,8634121186415935275143),(1918,74055672636498179599646886),(1919,102816686727315),(1920,1058470170803429546),(1921,8670987630975357599883),(1922,1040432681274720431),(1923,8523238036351483216022),(1924,68010268680575252851663001),(1925,8781672597917730701482),(1926,9187500971938058436776),(1927,1121521114201645228),(1928,616567892008974100318041473176),(1929,716155913770188824),(1930,2398328957552807952398),(1931,810742502202212376),(1932,1053941280395296874),(1933,824254950418882710),(1934,98967590625448),(1935,14966014030),(1936,927840490828922958),(1937,8486430115490425069607),(1938,1616818657659502606),(1939,85765866643483),(1940,10552240204141474078734),(1941,837768498281513075),(1942,8929151935873978343439),(1943,136905507012792),(1944,1008919573410086987),(1945,16242262202),(1946,14899937475),(1947,132506923581610),(1948,8264843986837359870045),(1949,16242311280),(1950,1008905284121591904),(1951,684626314707345437),(1952,6862891406993494630427),(1953,69518842685763405895426071),(1954,1008885483583037465),(1956,54408008319304680359378960),(1957,999899733328912526),(1958,1089970077414260850),(1959,255032272593907155633241767950),(1960,1950111969327906841),(1961,1071952930192834726),(1962,1441214007527989280),(1963,1441187618577702937),(1964,873792346222944394),(1965,123160268374094),(1966,8265069139324829949967),(1967,23878056036510077672480790),(1968,133055940132923),(1969,123160268374046),(1970,19647110815760756311769105),(1971,9187482964686508597326),(1972,1099011913835569335),(1973,1076485117055426698),(1974,1116988926331912283),(1975,128653330178076),(1976,1013416029702013070),(1977,1441218407722131481),(1978,4929214851785857893864218459160721),(1979,1040432681274515591),(1980,747804643539490373091471999016),(1981,8191142586633432547473),(1982,8191075032089131884683),(1983,117570471193471488694116358),(1984,1121530462734844057),(1985,1071985917823656106),(1986,8892402629445827535018),(1987,1013428677307007121),(1988,68010268680575800996765841),(1989,68010268581477917295583377),(1990,13577312602188029632529),(1991,1071953480082833423),(1992,4827792911429812183138106617438374),(1993,117570471175457090184601610),(1994,8302012229201295851673),(1995,1085496718316142761),(1996,75264598361510273598300218),(1997,15237276345301798739990),(1998,1292586423731814425),(1999,68010268698602297624223938),(2000,133603213631641),(2001,616568194572596504687400919185),(2002,132506923532405),(2003,8302034753245873905809),(2004,299615645461932311582263738393),(2005,596759038729742035899454701713),(2006,596758433233548811791408177292),(2008,1914055682974597134),(2009,108211921663782136115421222),(2010,122114716163302961300955174),(2011,7890565457472276351061643988418570),(2012,12987052816778924785737),(2013,1360165705768886310),(2014,1121529913650503862),(2015,1360184397399375886),(2016,122406174417886809864421391),(2017,950361788171845811),(2018,1085497268340654256),(2019,132506923434160),(2020,8892344075504718176401),(2021,8302034751047253639328),(2022,1292559484488859662),(2023,1071985917487882413),(2024,864793394580627612),(2025,1094503917570941109),(2026,8892402629994106716329),(2028,86441553765684210439553055),(2029,8892380098803105546409),(2030,73146875104243433854066857),(2031,75263934305763912670789792),(2032,11142189240628413808657),(2033,1441218405574565920),(2034,6899906541266771706006),(2035,51683312953622706023219214),(2036,14508844000472858901004305),(2037,9187573052623585460403),(2038,9187577539179641766041),(2039,8781582520427289559175),(2040,2398288416358994722833),(2041,9187550532425552830630),(2042,1002758937318736161087940681743),(2043,8781492448434943303822),(2044,58639506973898111863349386),(2045,8781474434036165386382),(2046,8781474434036165427342),(2047,136903694655641),(2048,616559428273799648607244329105),(2049,9187573042176144588972),(2050,6641602578040927518875),(2051,16242262107),(2052,133051510906910),(2053,102816418168971),(2054,123157853044832),(2055,136126905203972540194504757103782497804303),(2056,163424406938721689829441093638),(2057,1085466478256726161),(2058,1117023007769755754),(2059,6899906540167259955350),(2060,128657893621851),(2061,16118735343780210541979595848720457742),(2062,123314123386407213708361757),(2063,133056612122702),(2064,9187564045974891733137),(2065,8707921671310967931048),(2066,15705161806),(2067,2914878323463230324753),(2068,132506923171921),(2069,9150404794861318774800),(2070,96723215973965195295186976),(2071,58639691477385238230941830),(2072,480376352582748896381598236818),(2073,15705309280),(2074,279805884528888647386187292704),(2075,1080949679992332315),(2076,13023910258534722691104),(2077,279803768724178326555694850080),(2078,842272097908883610),(2079,69521204567150204940370054),(2080,14965915707),(2082,16108044400),(2083,128655746097216),(2084,15705047104),(2085,56523923696585752303616156),(2086,16241918016),(2087,15704752156),(2088,9187573042176144539816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261a163c1511879 0x1d2e49984bb8e2a 0x3f1a040c0dd0102 0x13ec49d8427062e) (w 0x1c442f985371272 0x35ac4e687ab0fd2 0x24c444580a91c42 0x2a48204751925e)) (q (w 0x1c3c5688990923f 0x16843d58425075a 0x1c5448f8f29139a 0x13f403f49238232) (w 0xfd42f981c7058a 0x1ce41a8874d203a 0xeb41dd8ed704d6 0x109448d8319063a))) (q (q (w 0x30540c9861d084e 0x262446e895b112a 0x1e9c3b389931e3e 0x27343f487ab0eda) (w 0x1c5403fc91f1e52 0x4640ff87511246 0x8f406b85e501ba 0x20606e874b0102)) (q (w 0x27343c987ab0aa5 0x20473440d78ee2 0x251a040c5e701ba 0x204135c9290e2a) (w 0x84c6bb408181ba 0x2ce206ec097063e 0x10ec31b43f5851a 0x147c7e347398882)))) (q (q (q (w 0x1e9e2e188a08e9b 0x401c4c6870b1321 0x248e27d80ec923f 0x412a503c407001d) (w 0x4c7a44a4d914e 0x102c81e4c3d8012 0x35f435e4d37880e 0x6a44884d7d99b6)) (q (w 0x3d1e04481d89d37 0x3a327a4c1250301 0x3ebe3838ad10562 0x40ba7ebc8a72061) (w 0x20c075500784ca 0x3d9e2f28f66a05f 0x263c1f0865714e9 0x103420585b5149a))) (q (q (w 0x168410981db1ffe 0x28c65188c4aa063 0x184c81182ed169d 0x247c32b86490d0a) (w 0x1c8c7ff8ad1136e 0x9fc09f4b4f8e1a 0x1cac3e4875908ba 0x138423984350e6e)) (q (w 0x16dc2dc80231782 0x78c18281a70346 0x96c4e689fd15da 0x109c59b8a7b0f56) (w 0x2a410981632062 0x1df47d9413f8232 0xebc53a8d450c82 0x2de43d58425075a))))) (q (q (q (q (w 0xebe13f876f139a 0x15f43acc00508dd 0x1a147d547c98956 0x192448f86131f8e) (w 0x17943918a7515a2 0x102c5264d458b42 0x35141f0840d1f57 0x76c4c788511ffe)) (q (w 0xc7c19083170b42 0x351608c8f67027e 0x3b74226868d0bd9 0x29bc5e58b9b1446) (w 0x26c47ff86e11f7a 0x2d3c53a45ed936e 0x63469b4a238b42 0x10943d589cd03c6))) (q (q (w 0x351451183ad07c2 0x2a4109813f0642 0x114a09fc1191ece 0x26bc1824a23988e) (w 0x1eac16089fd15d2 0x16d42138b37202a 0x17944c280a90426 0x26ec38889b50232)) (q (w 0x2d3e09f89930e1a 0x217469bc40d06e9 0x4640ed8b4f063e 0x4fc2f289850426) (w 0x19a41e88f06969f 0x3d9e01190109a8b 0x2d3c3868fa11375 0x248a09fc13f1326)))) (q (q (q (w 0x71c02685f300f2 0x224c52681950b86 0x371c206840b080e 0x1eb43b381db0122) (w 0xed421487b3151e 0x103444940798426 0x1eac4e680791ad6 0x1e61da82130852)) (q (w 0x25f4212827f1395 0x34c320860b0c1e 0x213c29286851b9e 0xc8418f8ca11302) (w 0x1c344c18079062e 0x1c8c1da90250e22 0x17946de40798426 0x3c7c03c891902a2))) (q (q (w 0x161437e40798bca 0x18f43e386410ef2 0x115422e84fd1316 0x138426e827b04fe) (w 0x6ac02e805f060e 0x79460a80fd0276 0x2bb44f68a8f03c6 0x1ebc3d989cd13fa)) (q (w 0x187421281c30f56 0x23744ad891b076a 0xfb410987231312 0x20409f80790152) (w 0x1104069405f8232 0x84c206861c838f 0x68c7b347798152 0x27f40f18305034e)))))) (q (q (q (q (q (w 0x109c53d87ab139a 0xc7c69b88448347 0x1de446489150346 0x84c0ed816300be) (w 0x1e405486f30bca 0x17e08c8081027e 0x14ac80b86851c15 0x3e84206840b123e)) (q (w 0x54437985e5131e 0x4fc03c805f0b6a 0x1de610981190102 0x3e8442d83d101b9) (w 0x1034205852b0cd2 0x17c0a887790e1a 0x20409f86f300f2 0x17e2f282130232))) (q (q (w 0x3c541d7841b1e51 0xeb41f08edd04fe 0x2b447ff8a6f1316 0x2bf438789911f7a) (w 0x24c4109891b1492 0x3c7c05488dd1312 0x15f203cc5a10232 0x3a04158802b1b7e)) (q (w 0x3b5c38283a90312 0x1e40a883d514ea 0x3e62015c9930b42 0x1d4449f893d0b42) (w 0x179410987150e1a 0xf1c1ae8ed680f3 0x20403c802a81bb 0x3b0a015c05f0232)))) (q (q (q (w 0x262c342860f0836 0x16d4154861d131e 0x1c3c05483b51322 0x262446e895b1236) (w 0x84c39189311e3e 0x23c203cc11915fa 0x24ec3da83432052 0x10642da84251bca)) (q (w 0x406c1da88470836 0x24bc3a889110152 0x46457e80790e2a 0x31b203cc5e50426) (w 0x2be209fc435086e 0x71c22942a98e46 0x3f1c4238cdb0a4a 0x24ec18b831f0d0a))) (q (q (w 0x24f462385b50346 0x24c43a880a90e1a 0x1c8c466892b125e 0xe2c2f2821302c6) (w 0xfcc0f141a395fa 0x288a06bc0d7166e 0x336c428807f0a4a 0x35c18b831f1f8e)) (q (w 0x2a42da898f0d0a 0x1c3c78f895d1322 0x54457e81a30e2a 0x17c01586f300f2) (w 0xae08c87230426 0xe5a02fc7231519 0x2f2c80640798f3e 0x225a03fc5a10dc2))))) (q (q (q (q (w 0x1eac20689cd1ad6 0x261c03f8acb0852 0x1fe2f289790152 0x1c8c15d82ad0c71) (w 0x183c1478d9881af 0x2a6c44b41a38e46 0x24cc08c807f040a 0xac4c3870d1336)) (q (w 0xd9c4e9818a80ff 0x1b545ab804d0576 0x114c29d86e7201a 0x373c1548cdb13f6) (w 0xc7c4cc88530d0a 0x258439183170642 0x71c7d0807e838f 0x1c34388899b132e))) (q (q (w 0x261c08c80811266 0xac4c387150056 0x1fe2f488b68057 0x1c8c6ad408192ee) (w 0x87c113883c838f 0x14ae0a187e6875f 0x16d630b829704cd 0x60a30ec5011f71)) (q (w 0x71a334c5570abe 0x1ed447847519dba 0x1de6113809b084e 0x1e7e2138a910a6d) (w 0x1d4678e800f0ea1 0xed44c248c98bd2 0x400480149239232 0x1de410f883d1142)))) (q (q (q (w 0x1c442f6850319ae 0x4c40345ed8e1a 0x133a4b0c00f0012 0x1af407a80f300c6) (w 0x133e282877880c7 0x16842a48d170bd9 0x179c2f288b5116e 0x20fc18f84ce8a93)) (q (w 0x220410f854906ea 0x22dc203840d0816 0x4642f385e5116a 0xac2f388ad0056) (w 0x405c1b1900886eb 0x54445688b70816 0xdd61ba802b0bce 0x1fda267c1af1809))) (q (q (w 0x152600780090026 0x28622f6c21f1125 0x1de64c488dd12b6 0x3fb2420c2af1081) (w 0x3b0a4e5c71b0d16 0x274e391867905da 0x28663688fc30da5 0x272c67b861313a5)) (q (w 0x399a4e5c5a115a2 0xdd61ba802b0bce 0x1104008843d11f9 0x2a363208dce91fb) (w 0x19dc22684bd1719 0x2a6e342872301a6 0xae01583751ec5 0x1ad21baca811119))))))) (q (q (q (q (q (q (w 0x37621d8c6fd0762 0x34046ed4af98e46 0x2d3e28187d7151e 0x206c31183b11d51) (w 0x9fc5a7882d1006 0xec632185030e1a 0x127c2dc8fb70ee5 0x2b243eb8ddb0936)) (q (w 0xc1c5a186ae8937 0x162424d87951036 0x140c32183b10b0a 0x29bc4aa8a9b12a2) (w 0x2504468894b0e46 0x198c489894d04fe 0x251c3868953128a 0x2f2c2058dec9037))) (q (q (w 0x2a6e2d084070dc2 0x81c5a1c40d1119 0x340426e4b4f83ca 0x188a602ca8f0fae) (w 0x3f1c32083171e4a 0xc5c5464ca194e6 0x1e5440183050c46 0x254465084fb180a)) (q (w 0x9fc468894b0762 0x4ec71743b18cc6 0x32845a784fb0272 0x2b243eb849b12a2) (w 0x9fc4a088d11296 0x126e30587151252 0x19043218dcf12a1 0x200c1828623062e)))) (q (q (q (w 0x16142c4849b0f2a 0x182c54d89550762 0x1c3449489531036 0x25146f089470e2a) (w 0x9fc45789490bca 0x179c8248913129a 0x21221d8c02b11f2 0x13ec28286bd067a)) (q (w 0x102c453449b8e46 0x251c01590469037 0xd441cb4a8d8056 0x2d3e38689469537) (w 0x1b64602cc071b81 0x363c231856f08a6 0x2be46728ded0346 0x1c8c38a892919ce))) (q (q (w 0x254c4a3860f1286 0x2a341d8802b169e 0xec6015904c8347 0x24a2546c6cb0e05) (w 0x5444a3871512f6 0xae01581a30762 0x22320d1c2071119 0x1d5c3b943b18b86)) (q (w 0x2544348849a8eaf 0x6d4469449b8a06 0x301e1758f1c92f7 0x64c0f14ca1856e) (w 0x6546494cd7840e 0x2a466b4d01893a 0x24e44bf88bd113a 0x2a41038f2899af))))) (q (q (q (q (w 0x24c44bb88b7112a 0x24ec773893e9a6f 0x104476e4d5b926e 0x10c41a08d99882a) (w 0x36f41ee8d989b7b 0x170c54c8d6a9b7b 0x24fc38989b49b7f 0x22f438988ac9c17)) (q (w 0x81c108883c9c5f 0x10542088ece9d53 0x26d438889929d9f 0x26a4388898a9e4b) (w 0x3d9e2028afc9ec7 0x220c42b4f998056 0x22d46df88929107 0x15940c24fa19e3e))) (q (q (w 0x35ac69b4fb38ae2 0x24bc527897e9f6f 0x265c3898932949f 0x9e40098fd69f73) (w 0x1f9612387e49f87 0x35c67548d71107d 0x3f5e49780a91159 0x10c41a582ab0751)) (q (w 0x3fb61e682330292 0x274a6d4cda91275 0xac7cc86851b7a 0x286438787f49b7b) (w 0x1c6c0048013001e 0x40066cc8de513a6 0x104421882f11abe 0x1dac44a50118056)))) (q (q (q (w 0x371c6b888811e52 0x405e17184b88ed7 0x1acc06c83030be6 0x1e4c3f485890b0a) (w 0x27344148b1b0e9e 0x262442889930ee2 0x36fc794813f131e 0x1dac53a8e670326)) (q (w 0x35c470883170cc6 0xadc2f38dc7082e 0x36fc498413f8862 0x4fc44588ad0ed7) (w 0x371c20b8d711c22 0x35c46e38fa10bce 0x179c808834b1c22 0x105c08c8dbd1f32))) (q (q (w 0x36d4182413f8056 0x1dc422a87931c72 0x64c10181e318b6 0x214c04d85e71172) (w 0x357c15b82ab1d92 0x24cc79e8999112e 0x104409f8979123a 0xc5c1788f99082e)) (q (w 0xac08c8dbd0862 0xd2e2818dbe827f 0x262c3b8827f1f61 0x22b26dac91b1a6e) (w 0x371c38a888b1b7e 0x13ec6cc864d1b6a 0x39ac6e78fc70582 0x1a144e9842f1b8e)))))) (q (q (q (q (q (w 0x2c726dac11903fe 0x35f639186891afa 0x8fc12382331b69 0x36d60158f99027e) (w 0x1c6c0098a191bc5 0x104420a8d9913a6 0x378e7db888a9b7b 0x161480b4e679e52)) (q (w 0x1acc41485f3182a 0x1fa44c980d90606 0x64c58d874f0f26 0x1dc44e689cb0646) (w 0x257442888951b7a 0x263c4c4895b12ee 0x198c38a870f1e52 0x222a4e5ce110232))) (q (q (w 0x3e6473489cb0ed6 0x8cc6e3823f03fe 0x91c6da8e110232 0x324a09fc02b027e) (w 0x1d2a0c9c1930932 0x1054800413f827e 0x1fdc0c980168ed7 0x4c00789610cfe)) (q (w 0x37ac76e8f1d0012 0x64e3918de51e42 0x3e624e5c7151a6d 0x4fc1eb83dd0ed6) (w 0xffc464413f8056 0x3b7478e81c68ed7 0x1dae200876a9927 0x1dac1ff84011499)))) (q (q (q (w 0x91c6af476b8806 0x4fc202802a9abf 0xbc41bd88c8827f 0x8cc0a48431074a) (w 0x35f47e148c9879a 0x35f417888a69afb 0x80c44b4d7d86f6 0x1f946be8ed69b6b)) (q (w 0xac7cc813f079a 0x3b5c1bd88a68fcb 0xac09f83cd05e2 0xdec20a81929afb) (w 0x7fc11f82471dae 0xf343f28d7d0862 0xac7cc813f1192 0x64e0158f990ed6))) (q (q (w 0x357c6ae83411fd9 0x20f46df88508ed7 0x227c6df898e8fcb 0x3ca471085f29193) (w 0x1e545648a8f1a6e 0x1f944648323060a 0x23266e38e111cd2 0x7fc11f8dcf0e96)) (q (w 0x9ec15582b10862 0xf347cc81510752 0x4640c9876b1abe 0xac202802b027e) (w 0x17a4804807e8057 0x10542088fc280ff 0xae2f2802a827f 0x64e43d822512a1))))) (q (q (q (q (w 0x1dae38687151279 0x24f6109820d10d5 0x1dac498870f1321 0x84c11288608ed7) (w 0x21a47ec88609afb 0x21a26dec87110e6 0x21f27ccc8730e2a 0x24427d0c8730e1a)) (q (w 0x30c27d8c91b0e2a 0x237a601c7231806 0x3ede009800f0012 0x3fb6106820710bd) (w 0x3fb443082191101 0x21c42c589849fdb 0x4026820892ea003 0x28bc69b849d19ad))) (q (q (w 0x140c57785f50fe6 0x1c4446f4cd7a08a 0x2464990119032 0xf2c20a8013001e) (w 0x2a41a54c93878a 0x402620290088697 0x3a3430b85710da1 0x1c6c158864d0752)) (q (w 0xd0435e86bf1f8e 0x17d427d85031486 0x399c4e687e90be2 0x101439190090152) (w 0x399e649813f0822 0x3f1c80a858b10f1 0x140c4ef83410d7a 0x2a43888dbf09f6)))) (q (q (q (w 0x399c70c90011c36 0xac3918c93027e 0x335a649c5eb05fa 0x3cbc3b54cd78152) (w 0x3ebc2b683a90562 0xf3c2028411027e 0x1014734413f9926 0xbf40158fed027e)) (q (w 0x1c547db413f8bd6 0x24fa70ccde51927 0x36f47ec8e678b16 0x2f0a6dece1b2002) (w 0x105c09f50098c86 0x28bc3a98168827f 0x4056205892882d3 0x24a280bc41b1bd9))) (q (q (w 0x292c4a981311762 0x1fcc517870d03ca 0x13ec2818b6ca037 0x406c4a34b6d8e46) (w 0x25542c58b6d0bea 0xf4c15982ad0576 0xbf4015893d10d6 0xe0480b501b8bd6)) (q (w 0x22bc6f089452036 0x2a0280bc5e5027e 0x292e51789471496 0x114c2a187110b99) (w 0x3f1c1548659129e 0x2544424834316da 0x13f428185050a02 0x25142fa85f109f6)))))))) (q (q (q (q (q (q (q (w 0x24f44a1894b1282 0x14062f5802b115e 0x162c4aa8ad12099 0x292c3f985010b06) (w 0x405c20d84191bda 0x24f46f0886b0386 0xac2f2813f115e 0x251a280c5eb05fa)) (q (w 0x24f424d85cd9b7e 0x126e2f582fd0056 0x253a525cd6b128d 0x254472f89290e26) (w 0x17c428185bd080e 0x292c4e687e90bea 0x378449e8501111a 0x25142f582fd0056))) (q (q (w 0x292e2f2813f115e 0x2554540c3c91a29 0x21ac52585830b16 0xbf401585e5027e) (w 0xaf40314a4b8bd6 0x2544424834316da 0x1c8c27d85030a0a 0x126c5258ded0b9a)) (q (w 0x24f4280888d04a6 0x4fc45789451bc2 0x17ac17e802b0bca 0x217c111883c80c7) (w 0x190c4a6413f9e7e 0x18e2f380628937 0x14064568fd71bc5 0x35aa2e6ce6710d1)))) (q (q (q (w 0x140c4ef4a4b8152 0x17ac2f885f32002 0x844111886096db 0x20fc106883a9a2b) (w 0x26c4284d159a2a 0xc8c1824de392ee 0x399e4c788511bc6 0x3d3279fc6df1d19)) (q (w 0x229c5735017881e 0x26c4389893aa037 0x1a5c3428ec2a063 0x31bc20a8613207b) (w 0x410e0178bb0a083 0xea42c080391b09 0x7840548dd2a097 0x1c544bb4dd383ca))) (q (q (w 0x144c674857ea0a7 0x13a657184e90a32 0x99a289c4510b61 0x2bba28cc15702be) (w 0xa5c56e4ce98152 0x9d42c745fb8bf6 0x1fa42828e228b1f 0x415e3ce8afca0ab)) (q (w 0x2e7282cc41f00c6 0x416e20a88a70012 0x3b8282ec40520b1 0x3b8600782790012) (w 0x18ac3148eb70751 0x18ae3708f2f15a2 0x140c4bb8bd51125 0x1fa42f885f51486))))) (q (q (q (q (w 0x4c420b8dd3139a 0x107c0318c831ba7 0x418624e8ce8a0bf 0xa34831c415114d) (w 0x417c1d283a906ba 0x3f5c0d48976a0bf 0x41960f281e10152 0x12143178ce70b61)) (q (w 0x335a833c57b0b02 0xf2c20a8f21082e 0x30cc641905f078a 0x107c031905d041a) (w 0x1b8475b8ad099af 0x226c5ea898a9d6f 0x374c0948afca0bf 0x4174106841f00c6))) (q (q (w 0x414e829892ea0d3 0xd2c451506b8a06 0xd2e4c289b91326 0x1402836cbcf1275) (w 0x17d43f98a2f1396 0x83420b906d20d6 0x12142d84501a0ba 0x30fa4e5c57b0b02)) (q (w 0x12b45c24c3f8dc2 0x35e42d889f7089a 0x13c25c2c00508d2 0x214034845308be) (w 0x2b8c27480af01de 0x21420b8250810b 0xa7415782ab0862 0x339c61f8b8515ba)))) (q (q (q (w 0x1404094861715c6 0xbf41d283a906ca 0x1c9482e81630bd6 0x41a466b841f00c6) (w 0x41a417e905a810b 0x335c04283cb078a 0x13a61e78e0a810b 0x79451788f11c35)) (q (w 0x277c80080a90a06 0x4c42c185eb15a2 0xf3c1e58ece8a03 0x382a280c50111e3) (w 0x2e16094858315a2 0x18c280812909d2 0x2bdc6de44e9883e 0x15fc054850308aa))) (q (q (w 0x2b44280c9df2002 0x140257bc5830bd6 0x160c2f58af7079e 0x23c420f8063170a) (w 0x58c042858b09d2 0x3cca042d05d041a 0x107c03187250d3e 0x25da280c08509d3)) (q (w 0x3c62478c9830e1a 0x3c847db854920c2 0x238c208836c95ef 0x18c6e983a52096) (w 0x3d325c2c2fd083e 0xf141e584151e56 0x1c1b643c5970a 0x3a34158829d184e)))))) (q (q (q (q (q (w 0x335e65a87050dde 0x36f62e6870f1375 0x162c6de83cf19ad 0x58c17e83c50b06) (w 0x1404042905d041a 0x18c0948f32878b 0x38844984501883e 0x21428083c499af)) (q (w 0x4a448f4085880a 0x309c1ae8dea878b 0x36f66198e2e8a03 0x36f2042c0851cd1) (w 0x38ba6dec41f00c6 0x10140424dd38f3a 0x382e0ca8930810b 0x190c5a54ecf9116))) (q (q (w 0xe408a8da49697 0x3b5c2bf857b0752 0xe414e4da582a2 0x309c1ae88a69e57) (w 0x2160428f98a0b7 0x18d42c1841515ed 0x54406e83a9051a 0x2146198c83079a)) (q (w 0x18d682c841f00c6 0x60419f80430539 0x2c3c46482470862 0xea4825827b0a76) (w 0x17ac17e81511dae 0x18c464c129079a 0x41640428417083e 0xc8c5e146358c6a)))) (q (q (q (w 0x2f0e524893895ef 0x258231ac63515f9 0x10c45db8411067e 0x3aa60ff82071d52) (w 0x2141e684170c6a 0x2fbc5f388948c6b 0x36942c18b84a097 0x13a631a84e8970b)) (q (w 0x13a404283cd1709 0x4a417e86352082 0x18d4799841f00c6 0x2141e684171d52) (w 0x38ba31acdbd09d3 0x107c0318dd31192 0x13a431a8085082e 0x10542088eea8c6b))) (q (q (w 0x3992464c2470862 0x22b44648d710c6a 0x105c04283cd09d2 0xe8c0af8d7e810b) (w 0x18d6534830289d3 0x2972042c4050109 0xa740028eb10382 0x232664a815d0752)) (q (w 0x3d2a534c0ab192d 0x3ac456e4b859c6e 0x325e38a8894992b 0x1ac0678cc715b9) (w 0x1c14e8e06998f 0x36946d881fa9b4b 0x26c4c24dbd82ba 0x3cb442d4dd390ba))))) (q (q (q (q (w 0x14e01380529c6f 0x3bda072c2fd01c9 0x52c78941ef83de 0x303e34c8c0e9ccb) (w 0x29fa69dc69f1a75 0x1a643254a7f8bc6 0x3aa62f18fc88c97 0x3e124f0c6a113c1)) (q (w 0x1aa47f74eeb8d42 0x3c4e3918ffc9def 0x3df2601c6511805 0x111c74a4f2d8456) (w 0x3c261ee8f089d2b 0x3932785cba71e15 0x1c8c7284e4d8d4e 0x2e162f38b849ca3))) (q (q (w 0x136274fcba71d3d 0x186c25c44d986ce 0x186e11e8f8a8973 0x3fc2799c3d31f5d) (w 0x83c7b24f4b841e 0x34061018d009ecb 0x5a22e8c5e10ba1 0x179c6de41698412)) (q (w 0x1ee10a807a9b7b 0x8cc543c5e7150d 0x7be08581ee9efb 0x24125d9c23b1765) (w 0x1b9c62a49058892 0x3cce13a8f3298ab 0x36fa5eac20717a9 0x113c29a4dbf840e)))) (q (q (q (w 0x32ec01988fe8a6b 0x3e1672b898e91ff 0x24fc42383232011 0x39fa7c5c93b126e) (w 0x1c5470d4e7f867e 0x264c5a5898e9f5f 0x1c545a5c98b10a2 0x3e2c2fa87ed1636)) (q (w 0x3ebc2e64f8b9c22 0x30cc2028f8b1f93 0x107c0318f670252 0x214119823703fe) (w 0x3e2c20290569f17 0x1c927c5c41f00c6 0x297471d858109da 0x1c0068111022a))) (q (q (w 0xe94768840506da 0x8dc208815d079e 0x1c943158c3e86db 0xf3c71983a906da) (w 0x107c03182fd1f16 0xa9a1b6c08502ba 0x7ec6de8db10796 0x39fc00944ed82ba)) (q (w 0x194c2fd8cc7082a 0x1ac208840509da 0x13b60ae81f703f6 0x7ec03582a71929) (w 0x7022fdc15d03ee 0x7dc0fd806b082e 0x419c6d2462b82ba 0x1c94202862b0a7e))))))) (q (q (q (q (q (q (w 0xf341e5815d09da 0xdb42fd83cf0bf6 0xbf42f58063010a 0x1904360436d883e) (w 0x1116222884689db 0x2382315c43f0da1 0x1a8425546539e5a 0x20f264ac9070cf2)) (q (w 0x80c6b54cc78412 0x216c4c888a1012e 0x2fc44304da59182 0x22fc100889e97e3) (w 0x2fc41008cc69b63 0x180c2d282fa998f 0xa143518ae09b7b 0xa4c353866095c3))) (q (q (w 0x1a9c5838e4c9c77 0x36d445c4e7f8526 0x19e26b8cd7110a6 0x28044994db58d46) (w 0x36c443d4a01927e 0x36c0b386fc9b63 0x1d4c0b489ed03ca 0x372440e8815145e)) (q (w 0x80444b41678a0e 0x10ec2258c4282d3 0x329e22a8ca68ea7 0x1a8c33d830909e9) (w 0x3b4613a8fdc8613 0x37241048c8d1039 0xcfc1d488470262 0x22b47eb86430556)))) (q (q (q (w 0x24dc4348de5125e 0xe46984c8d862e 0xea4155829d1e7a 0x31640e04f8b82a2) (w 0xf2c2c74fdd83ee 0x392c5c78ba88b1f 0x114a5d4c52315c6 0xcc47264cf399e6)) (q (w 0xf2c7684e4d8796 0x3e167c289929fdf 0x22f27f8c643106d 0x3d844994a5194a2) (w 0x3ff6202876a9ec3 0x262a64ccc99184d 0x410649b90098e2a 0x41661b6823b0e95))) (q (q (w 0x211c497864302cd 0x24dc43488ad1b52 0x59e6e3893f1276 0x263c4bb83231db5) (w 0x2c6c38a84451326 0x39a476dcf290ee2 0x59c80481671b8e 0x92c12681678252)) (q (w 0x105c57e90590e96 0x101408c836d03fe 0x41665538604a013 0x323449d505d8b2e) (w 0xcfc6494c8d927e 0x3e2c646841702ce 0x17ec2188bb706da 0x40242088f670252))))) (q (q (q (q (w 0x20fa0b3c4050232 0x331c5f88881042a 0x3c5c100896097e3 0x59c5f8833f0a02) (w 0x10c45db84171f16 0x4024208836d0bf6 0x38620b3cffd0232 0x10440b383cb082a)) (q (w 0x39541874167880a 0x2ede19884308a03 0x59e0b38e0d1ecd 0x59a646ce0d15f9) (w 0x3d9a0b3c40520ae 0x30aa0b3c1671866 0xb2c78e4c9388aa 0x111c21f8752998f))) (q (q (w 0x39563408a668ea7 0x28ca778c3651de1 0x15644e54a33815a 0x2e041b281570daa) (w 0xf046434f8b8a7e 0x234c3fb88632013 0x35f445747f18fe2 0xabc14e5061927a)) (q (w 0x41a61118848a0cf 0x74e07981d301dd 0x1bf2835c1b71a15 0x1ed44f68a410936) (w 0x126e2fa87f30fd6 0x38b66f782271c59 0x37dc837c22510c5 0x7fc71681f90372)))) (q (q (q (w 0x7fc830906b20c2 0x24a41128868a0d7 0xa9c5618e06a0e3 0xd840ab8b9c854f) (w 0x52471681fa9587 0x8c43bf4e0783fe 0x1dfe3bf8e069c5b 0x1dfa839c15115b9)) (q (w 0x2dc5fb477f83fe 0x41de70689b0a0eb 0x281a83cc15711a5 0x2dc12b4a078816) (w 0x41f63bf906aa0f7 0x40141428e0f1671 0xff4203840b00d6 0x4122802c36305a6))) (q (q (w 0x2d3e5a789531792 0x6d44468bd5128d 0x21ac2c588d3169e 0x5740ab88af0262) (w 0x41fe5bd904c969f 0x54483f4b4f969e 0x22340d9897aa0ff 0x25ee6fb88af040e)) (q (w 0x2d3e0b3907f169d 0x321c57b83c11075 0xf0424d507f8c86 0x2ac83f8877142e) (w 0x4640b3815d03fa 0x103442f4a17969e 0x21844398bd52103 0x420e0988c870782)))))) (q (q (q (q (q (w 0x420c45d840d20bd 0xf047d050838262 0x314c4d45085990e 0x13ec281897d0e16) (w 0x21dc4d683c10936 0x420c5bd8613210a 0x2d3c08c8167142e 0x1fc656187f08937)) (q (w 0x126e08c81670936 0x218442f8bd510e5 0x321c82f88ba942f 0x26b250bca170782) (w 0x321c82fc98b0e1a 0x4c45bd8fa10782 0x4640dc81b5142e 0x4640b3849b0fe2))) (q (q (w 0x1c4443c449b969e 0x386c7d08bc90fe3 0x273459a4a178b16 0x634841c1e1166b) (w 0x4c40ae8861142e 0x95a50bc58b0642 0x7f40fb80ab081a 0x137c5768a54a10b)) (q (w 0x422628180a9210f 0x285c5bd858b1f41 0x126c2c58ac310c6 0x420224dcb4f0232) (w 0x2d3c24d821f044a 0xff41608b368937 0x140c62988f0942f 0x190c58d86b509f6)))) (q (q (q (w 0x109c82f891f0f62 0xc840a88b7b0c26 0x314e24d8119169e 0x2b723a3c7471481) (w 0x126c62981511586 0x3b04206888098a7 0x84c10f81ff0936 0x220224dcb4f18a6)) (q (w 0x14aa82fc1b9036a 0x6c4403452b8292 0x6cc3f35081836e 0x126c82f90811102) (w 0x2d3c629821f0426 0x2f54206889e8937 0x4c40ae88bf131e 0x1c2e38589b0969f))) (q (q (w 0x2d3c629cb7b1e75 0x2d3e24d85eb13be 0x126c5a7815118a5 0x27764ee84268937) (w 0x2d3e64383c11f31 0x59c13590411f92 0x314e0a8849b0232 0x3cee83f858b1f31)) (q (w 0x17d47e4c3c12071 0x17ac79d89d910ee 0x20743da87469e77 0x2a4a3a3c119138e) (w 0x262c44d89c78b86 0x9ec79d82290e8e 0x9ac52a89fd060a 0x38444e080910232))))) (q (q (q (q (w 0x7dc0fe80ab017e 0x1a8427a422982ce 0x414c057c0af094e 0x2bf469084fb0a06) (w 0x190c1908af7088a 0x143405784448e8f 0x19da4e0cafd09f6 0x2724615860b1846)) (q (w 0x1a8422f89c114aa 0x2bf422a8011094e 0x3cec84490529e77 0x11543b58e690a76) (w 0x1d1c2c1857b0afe 0x9ac82090398642 0x314c114811902ce 0x2eb441d42298936))) (q (q (w 0x84c1128e691d82 0x314e0ff826b044e 0x2eb4834d06910d5 0x8a2760c1ff1d82) (w 0x8a624d816718a6 0x314e24d816704d5 0x41fe467871511bd 0x42262f58cd71781)) (q (w 0x422e091823d0301 0x27742e482c30ef1 0x422438a88951982 0xe9c13d90672116) (w 0x3e6483f83650286 0x142c08c876b088a 0xf041df83bb0a12 0x321c57b8d21075a)))) (q (q (q (w 0x46432183210587 0x1dac5c0907e874f 0x126c82083a70b06 0x41fa1d3cc530452) (w 0x7da1dfce691a16 0x142e43187e70a56 0xe9c0ff8213077d 0x8a624d822918a6)) (q (w 0x22340a4821910d5 0x1ac0ff81af03f6 0x68e0d188ae874f 0x1114708809b210d) (w 0x115479d823120a6 0x15ec2bf81fb0a76 0x162c7cc81512072 0x1dac82087470b06))) (q (q (w 0x9ac08c806b0642 0xefe0b3849b0452 0x44c3218c250585 0xc8483f90410216) (w 0x8a413583bf0232 0x217a161c1670936 0x7ec1dfc1af0292 0x41fa295ce6900d6)) (q (w 0x8942958e69054e 0xb0c0ff821f0426 0x126c0b3822904d6 0x8a424d906c8453) (w 0x3c0c1428a068453 0xd8c309891f0587 0x109224dc2d307fa 0x2c2413d83a9075a))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c706894e8a57 0x270482945c99252 0xc5c72a47478a06 0x2c6c3bcc6b50d5e) (w 0x190c3a385f50fda 0x38ba4e0cafd2082 0x27242954c259c1a 0x14ae40e88130f6a)) (q (w 0x5442bf84550ef2 0x41043a38f990c86 0x27042c1858b15fa 0x59c24d85c90e8f) (w 0x1aa427c449b8452 0x270629d86d48ef3 0x401448f86131e01 0x1c403981b9036a))) (q (q (w 0x1c43a385c900e3 0x126e24d81670452 0xff23a3d07310c5 0x2062629c2d506c2) (w 0x38be46787131c1a 0x9b4138816307d5 0x1d1e3a98747200e 0x101c20582851e39)) (q (w 0x55c1b0890907fa 0x1d1c484cc8d0ea7 0x8a4646c5eb02ce 0xec44a34e558936) (w 0x3c0e2f587468763 0x4c1428dff0741 0x1a8c16a84070816 0x2e9c39243a1923e)))) (q (q (q (w 0x42c08883a117ae 0x182c4f243a18226 0x1b6436d827b075a 0x1dac36a83ab074a) (w 0xe844f2d0410c86 0x3c0c088810b0226 0x8a40b3849b1caa 0x87c10988808937)) (q (w 0x10340d1c1a31cab 0x1dfe835877f1e07 0x3cee4a682131175 0x217a285c2250a15) (w 0xe9c0d7821f044a 0x1f9a81cc00d1c0e 0x68c4bd81b30426 0x342c3bd8e2ea0cf))) (q (q (w 0x234c703906e8ef7 0x42c08989e49c0f 0x1dec81c8e070222 0x3092089c1ff20fa) (w 0x17263bf85c90426 0x17223bdc21304d5 0x8a40b3849b0226 0x172648487f68227)) (q (w 0x184c4db82c30e15 0xb0e16983fd06c6 0x1dfe49d871320ed 0x44c11485c90586) (w 0x1c41d087f68587 0x44c11482c30efe 0x8a60ab8db28227 0x26ea161c6a31465))))) (q (q (q (q (w 0x1c54386893f1792 0x2b0a2e4c9931e4a 0x1c544c947538ea6 0x1d4c484c93f0eff) (w 0x1d4e08985c91022 0x27960db81b91021 0x6d448781290695 0x2b0a038cf2500e2)) (q (w 0x230c03888110742 0x2424089875313ca 0x3cb440840718226 0x228c42e88c31d66) (w 0x7fc10f82270426 0x59c089895500e2 0x113c2a78eac80e3 0x1d45de41138a82))) (q (q (w 0x1d4e56187468743 0x114a089c1131b09 0x2ef664f890f988a 0x13bc22684c11719) (w 0xa1418744c198e6 0x35ea612c69d066a 0x1e7448f4c9f8d12 0x36ce3ce894e9af7)) (q (w 0x170c0a88c4f10f1 0x36cc3ce840d113a 0x1c40b38ed516f6 0x288c20e4e078e22) (w 0x111413a82730a4a 0xc7c35e8b1519b6 0x313c5e08f99062e 0x2bf4342869704d6)))) (q (q (q (w 0x38be82b80709447 0x35ee0388d7b1c0e 0x3cdc16a82d90ea5 0x17ac309876b123e) (w 0x21cc70d8c5c8ea7 0x38f45fc86db02a2 0x317676a8b7b0e4a 0x381e79b82ed2079)) (q (w 0x251c3a98c5d1c5d 0x1d4e03881671af6 0x61a62ec26511cd 0x12aa242c4850912) (w 0x89441d448989ce 0x5245d684e7844e 0x234a6bdc1ff1d82 0x342c0fb8d7b0a16))) (q (q (w 0x4202285c1ff03b6 0x342e4bd81b9043e 0x7ec10f8225077d 0xe9e0ff806b074e) (w 0xe9c0ae8d9315b9 0x6d483343a782ce 0x1dec73443bf8346 0x243c6d58a728ef7)) (q (w 0x142c3bd4d7b8d2e 0x142c78181670ea6 0x1dea285c75302ce 0xe9c0b38753077e) (w 0x1c476a87530a16 0x223410e8848874f 0x1c344dd450b875e 0x20423a9c3a71326)))))) (q (q (q (q (q (w 0x1d4a2e4c3a70b92 0x3232114c5c90452 0x8a611485c9001a 0xc4c18a82b3198d) (w 0x1d4e00388fe8b93 0x2046226868b0fa9 0xff2260c69b0981 0x196c60d48ff85a6)) (q (w 0x270637389c0991b 0x39ea663c06f09ed 0x15540c14d9386ca 0xeac0a483ea8aab) (w 0x9b41308265200e 0xb541a34e2f84e2 0x29041908aae9d5b 0x111c21d8a209d67))) (q (q (w 0x35e41338da09d83 0x326a5b4c46716d2 0x326e30a82670a32 0x38fc1b181b915a9) (w 0x3c0e29d8c3a95ab 0x6fa81cc3291965 0x2da281ec50f18aa 0x1a844818aa1094e)) (q (w 0x2a8425f8c70a0af 0x419e22f8aa698e3 0x297a0bac17515a1 0x86c41d506b84fe) (w 0x32ae0ad8caaa0df 0x65e0cb819b0e4d 0x20f20cdc14b20e9 0x26aa839c2170442)))) (q (q (q (w 0x2e1a835c92520d6 0x41bc42f4b8782aa 0xbce179808ca0df 0x5a485d06b1215) (w 0x26c50b50758442 0x2f2c5cc86d2a0ef 0x3e3449d4b998e0a 0x249283ec847125e)) (q (w 0x420648c88451f1a 0x1ae415b82eb1d59 0x180a175c6bd0cf2 0x8ec3014ead846a) (w 0x6dc0dc87f6a10f 0x42365c78a9ea113 0x3602847c4830aed 0x4246220843f002a))) (q (q (w 0x2efa849c5990c05 0x15a40fb50958372 0x6241c1812ca12f 0x1a1406950998306) (w 0x41be839906ea137 0x427643482171115 0x244a84fc7291225 0x22bc6f0894d1e9e)) (q (w 0xcc017857e9e9f 0x83c102883ca143 0x15fc850846ea147 0x251a852c15d14ba) (w 0x22e2853c8b71616 0x345668a88751e8a 0x251a7a2c213128d 0x22da854c851044e))))) (q (q (q (q (w 0x81444a4f459e8a 0x80445750ab916e 0x217a856c88d10d6 0x36444a350af8416) (w 0x35fe0ad8d7e9b23 0x2742858c20b1285 0x17ca4e8cf57026e 0x4156282809b20aa)) (q (w 0x139c43a822110a5 0x2cc1b2826289cf 0x141454c8c60a167 0xd0c19e8fb6a16b) (w 0x235e26288d6a16f 0x42e626284cb0ff9 0x40fe003810d207d 0x181a85dc6571835))) (q (q (w 0x14fc1b450bd8a52 0x21c41068b6ca17f 0x2f6a860c979116a 0x34647254bdb88b2) (w 0x46413f8e670a52 0x8ec39286070d46 0x46268cc5df1316 0x43441950c39c1a)) (q (w 0x43161ea8ed69067 0x42fa0b8c5e702e1 0x1c1436886d307b2 0x428460c43d998c6) (w 0x42be10290ae9833 0x2fea85fc2db0cf5 0x7240fd50c7875a 0x263a0e4c15d14ba)))) (q (q (q (w 0x2eda864c9770a06 0x104c76e8bb787ba 0x3e3211fc23f081e 0x120c66e440f8c86) (w 0x92430350cb94fe 0x119440b50cd8a52 0x7043ac857e902f 0x261a3acd0a502ba)) (q (w 0x42964a38895043e 0x252444b82051171 0x43436c41a38346 0xfb457e50cf9b02) (w 0x3b741768f52a1a3 0x54478d82931c76 0x177c391802b01ba 0x3d4e55e81e09c77))) (q (q (w 0x434e391833919b5 0x336a684c1231a11 0x177266dc6850d2e 0x334c30784cb19ce) (w 0x181c11c8444a1ab 0xf0465984fb0a0e 0x46443986430642 0x3834865898b131e)) (q (w 0x25dc1f68c330f3a 0x435e2e985df154e 0x43344e68c610889 0x27442128f990f56) (w 0x29ea86cc3ed076a 0x437609890db8152 0x336c6d58119062e 0x437e2ef8bd31daa))))))) (q (q (q (q (q (q (w 0x11140b290cd1f31 0x318482581c50dfa 0x1ebc4e6876713da 0xfb421287ab0f5a) (w 0x115462d41659e4e 0x544222857f0a0e 0x5941e08f99219a 0x246c86f898f0c86)) (q (w 0x3c9c619898b21b2 0x175c44a90d7116e 0x261c55385df0b9e 0x1c544bb8993128e) (w 0x59686883ed0b7a 0x319262dc697121d 0x14dc4c74c65889a 0x1ecc0a58a8f1af6))) (q (q (w 0xed4627842510e6 0x25dc4c989471236 0x16f45c387590e2a 0x15442ee84c507da) (w 0x434486a8c650eca 0x2f423acc1650bd6 0x3ca423780910086 0xc5c0988a2f0afe)) (q (w 0x190c5e383770fe6 0x316c4c785030a6e 0x42d4627844510e6 0x251c4c588b71e4e) (w 0x1d6438a89771326 0x1d942a885dd098a 0xfb42de90d518ca 0x1d660b285eb21a2)))) (q (q (q (w 0x7545918b7101e9 0x42840384b238312 0x5740e48a611af6 0x386c51141c98bb2) (w 0x3b5466c811919ba 0x288e4c986850d2e 0x35ee4c7903b2185 0x3ec44c983b51446)) (q (w 0x724135871520a6 0xfb42de8c33199a 0x1d642ed816521a2 0x22d428188be9447) (w 0x29ec04c8444a1af 0x15fc20c8131216e 0x1a5c66d8cd9062e 0x1cc286cc9770d0a))) (q (q (w 0xddc7bf84250776 0x115422c857f0262 0x1a8c069860b1856 0xc9435781190d02) (w 0x272458d8321064e 0x1fa43f68bc70f6a 0x140c29b86430fe6 0x262c45b90d9131e)) (q (w 0x23744bb8993128e 0x333438a895b1312 0x30cc2ed83ed0b7a 0x43440b287591446) (w 0x288e0af8d068eb3 0x327c19c8fd11629 0x2cb264fc7230d0a 0xeec052809f01ee))))) (q (q (q (q (w 0x1da42128f29038a 0xc9c19287b5145e 0x14dc54983770fe6 0xac64f898f0a06) (w 0x313c85a8873088a 0x251c44a88b71e4e 0x262446e89771326 0xfb42de871512b6)) (q (w 0x3de2f590d50bce 0x1c544bb8c09131d 0x61c5b687ed1636 0x12542b888a706fa) (w 0x1b4c1588df90c82 0x1c6467e89f917ba 0x335423186810d1a 0x114c2de8cd30c1e))) (q (q (w 0x3dc2ed87230bb2 0xeee86881650eb2 0x3edc70d83350055 0xc5c20c841b1782) (w 0x26fa24ac5eb19b6 0x78c2598d43101e 0x188c22c82ff1bb6 0x1a04069860b0c42)) (q (w 0x272458d83251812 0x1fb45e38a2f15da 0x14dc32187f30fd2 0x262c45b8495131e) (w 0x23744bb8993128e 0x114c1dd871512b6 0x179c07b85db0bb2 0x16f40b287590e46)))) (q (q (q (w 0x21420b2d0d10cc6 0x181c44a8e4b0436 0x251c4c385cf0bae 0xeee0b281ff0e2a) (w 0x12564a3821f1129 0x12ce1dd81650e2a 0xd0c0c584e720d1 0x106c76e82b3056a)) (q (w 0x114c66d841903ae 0x7fc342869701a6 0x62e2ec85db0bd6 0x7245308b230305) (w 0x3d140a5804f1c1a 0x30cc38a8d912152 0xeec259818b199a 0x7260b281ff21a2))) (q (q (w 0x12ea0ebc68521a5 0x179c3bd81c90bbe 0x5961f681650392 0x5d4369839b1731) (w 0x12346d586170b52 0x1c045688aa70c9e 0xe041f141c98dc2 0x1d0c5f743bb82ba)) (q (w 0x1c544a38895116e 0x4c40ba81ff0776 0x2a9c2468dab0b52 0xeb43708bcb0e02) (w 0x2c7420e44b395a2 0x2e6c15283810d2e 0x1b841f684b318ca 0x32ca259cad11866)))))) (q (q (q (q (q (w 0x18864a489991d92 0x1d6627390691291 0x251a1ddccdd0775 0x12ec38a89771af6) (w 0x106c76e480f875a 0x41841ed83d514de 0x36ac1dd880f0976 0x176c6668655090e)) (q (w 0x30cc74484b30bae 0x2f2c56885bd21a2 0xeee0b286e10e02 0x12ce2b8883314ed) (w 0x203e520873d1bb9 0x2c7425f82a50f91 0x2e6c34283812046 0x2f2c5688c6521aa))) (q (q (w 0xa962ef87230dc2 0x263c3e4cc0d0a6d 0x12ec38a8977128e 0x12ea419cad1075a) (w 0x41447ff883320c2 0xa9466686550836 0x177c2f384b321a2 0x2b443808bcb0776)) (q (w 0xfb42de81650dc2 0xeee101801682cb 0x3464321827f13a9 0x264c4c7891b1316) (w 0x1b4c305871502ca 0x383408c8ba50e3a 0x43443ce8b871866 0xd46c744b387da)))) (q (q (q (w 0x183c2318cfd0afe 0x80c76d48338d3e 0x2a444a83ed10a2 0x93485e4a9392ee) (w 0x22dc549898a9647 0x12cc4198b230e2a 0x1e747068119154e 0x399a259c16521a2)) (q (w 0x363251fcb4b147e 0x8dc7ee814b1746 0x81c54c4a938e4a 0x28fc54988b71a6e) (w 0x246c4c5850304fe 0x25dc4c38895131e 0x177426284cd0e2a 0x43543b2853f0aa2))) (q (q (w 0x16f43ce84b318ca 0x5948688e0d0232 0x30ac45d44b387da 0x12ca51fc8c3117e) (w 0x5940b38165082e 0x104481f83688967 0x2a4e2ee85511382 0xfb486890d52172)) (q (w 0x12cc2ef8c6502ca 0x104420a90229533 0x21cc6048d5f0d02 0x21443f681371636) (w 0x3c9c85a853706ee 0x262c32182070a06 0x22544c788b71236 0x1c544bb8993130e))))) (q (q (q (q (w 0x16f42f390d121aa 0x12cc0b28a990bbe 0x2d2e09b8f529533 0x2a625d1cf9b17d9) (w 0x366254cc165082e 0x177452386171c9a 0x177c391833711ae 0x4641b6903297bb)) (q (w 0x261a5eec5df17ba 0x394408c871506da 0x36646e783cb0562 0x17740698535068a) (w 0x435485c86850ffa 0x177c632872317ba 0x3c6c83183a4868b 0xf360a883cd01ba))) (q (q (w 0xb9c1de83c31659 0x4cc09a8a03013e 0x2c6c7cc8f290d5e 0x1fb45e383cd145e) (w 0x190c08c83770fe6 0x81c28185371e4e 0x263c45b898b06da 0x25dc4c98987112a)) (q (w 0x1c544ad898911ba 0x16f41a290d121aa 0x179c2ef816507da 0x59420b8a990966) (w 0x2f2c6cc83d8868b 0xfb40b283450dc2 0xd162f6894482cb 0xef663290d52171)))) (q (q (q (w 0xfb468d85dd15fa 0x2bf21e1c1650aae 0xfb41e185db1776 0xa4424d43c382ca) (w 0x246c0a88d890752 0x1ed421283ad076a 0x17c419087f30232 0x22544c7821f1982)) (q (w 0x1c544c98947130e 0x16f468d8c650b62 0xf0c0b285570b06 0x262c6ef8afc87b3) (w 0x21cc1e0849b9406 0x33344fd85031b22 0x264c4a38987131e 0x175c2ed871512ee))) (q (q (w 0x5941f683c307b2 0x261c07b90d08787 0x17dc2f381a30e2a 0x10a207bc1650786) (w 0x140c24d43d99a66 0x10a418b8647131e 0x17c41e087f30f6a 0x251c4c38f4510e6)) (q (w 0x27ec38a89771326 0x16bc07b85db199a 0xf0c39185f70bce 0x5942c183ed0b7a) (w 0x2eec2ed83bc81ef 0x262c2578a348787 0x23744c490d50bba 0x27b43f68b1b0cc6)))))))) (q (q (q (q (q (q (w 0x25dc28185ef0fd6 0x263c20b89870b7a 0x264c68d90d10786 0x155c2c180f70e2a) (w 0x140c0c940f782ca 0x64e2f885ef068a 0x1a7408c88c91a6d 0xfb43f786470cae)) (q (w 0xc5c2ee84cb098a 0xeb47978a2f1782 0x1ed45fd83b31236 0x225410c85f10fe6) (w 0x155c4c385bd0b06 0x3dc2d088730b32 0x107224dc94702ca 0x2c7461f891b0dbe))) (q (q (w 0x2fec35183ad0766 0x1fcc19087b50232 0x126c0c98bc1131e 0x8642c183ed128e) (w 0x261c2d08873112a 0x155c2ee84bf0e2a 0x16642de90d121aa 0x71224dc16501ee)) (q (w 0x16c08e8459032e 0x202440587cb0eee 0x30245e382e7137e 0x1da45768b1b0c82) (w 0x1fcc3f487ed1e5e 0x140c29b82a307be 0x1054208898f1f6e 0x262c10c849b1c66)))) (q (q (q (w 0x25dc4c38873112a 0x1c544ad898911ba 0x16f486a85dd095e 0x3dc2d085990aae) (w 0x3334868866302ca 0x16e0b280f70b3a 0x2c008801520fd 0x16e1f6805b01ef)) (q (w 0x86c43190951075 0x2efc8394165842e 0x59442f880720be 0x85c440419783b6) (w 0x2c4837445990c2 0x177c0cb815b03f6 0x42bc22c41979b3a 0x2e3c4754459a15a))) (q (q (w 0x2dea24dc5df2172 0x32ca259cbb11712 0x65462445ed8a0e 0x228c46189270c8f) (w 0x35ac45a48c990fe 0x388c3d548eb9126 0x2b5456e4a358136 0x9fc5754a9982ba)) (q (w 0x215413f8844965b 0x2f7624e90549713 0x3b5241ac8351c8d 0xa546a74bed8bbe) (w 0x2fee2f38c6e97df 0x25144a78bdd1091 0x312652b88e697bb 0x330614b815f1761))))) (q (q (q (q (w 0x6c4590c5e71641 0x34666998f149a0f 0x3da414685711761 0x25246b786209a6f) (w 0x1a9c1448ff28c43 0x11b414a863e9a9f 0x33d463342958d4e 0x260448c8871044a)) (q (w 0x2f7267ac979128a 0x3a5eec5f315b2 0x4dc5b94d6f8812 0x249445f887b1af7) (w 0x388e54785369bbb 0x2b92695c1b11a55 0x2eba723c4cb097e 0x155c3b24baf876a))) (q (q (w 0x15747b44e898aa2 0x9fc4924edb8aa2 0xecc81d4f7f9356 0x2f2c7884f9b844a) (w 0x15762a8855d18a2 0x1e72788c20513a1 0x433484e4fdd8bbe 0x1ebc40a842920fa)) (q (w 0x24ec3218321175e 0x20cc49b827f1fba 0x24fc1da8ee90232 0x3ba649485df1222) (w 0x12342d481750859 0x1b840bac7011b56 0x346c55385df1dd2 0x16a602d8afd0bae)))) (q (q (q (w 0x36a43218b471b91 0x26c49f879d1276 0x46402d892f108e 0x10547864b479c1a) (w 0x1b845378ad1178a 0x20cc49b827f168e 0x16a47068b230232 0x177c5538d1b15fa)) (q (w 0x3d422d4c05b1222 0x17c443487f30766 0x87c2de85830b42 0x24ea5a3c9331116) (w 0x16f41de8ee98f92 0x24cc445821f125e 0x40fc5d24f0d80b6 0x17742a889c10aae))) (q (q (w 0x16a463290d51e1a 0x244449483b515fa 0x2f02786c05b127e 0x62c18b8cdd0b9a) (w 0x1a1434b8cdb19b2 0x33342ed89290b7a 0x2ebc40a418b80b6 0x140c32183210d6a)) (q (w 0x46413f818b1276 0x24a449f892f1c1a 0x62e02d8c33126e 0x22b4109879d1dd1) (w 0x244449483b5125e 0x41c45a74cdd927e 0x160c1e189fb1276 0x3374706818b0232)))))) (q (q (q (q (q (w 0x24a449f89110b7a 0x3c3461989370bb6 0x16c2d4893315fa 0x211c0eb802a8317) (w 0x17cc2f885050b9a 0xc5c21487b3151e 0x3ba40ebc93319b6 0x62c2f388ad0426)) (q (w 0x24a41da8f0d199a 0x244457e892f0b7a 0x16c2d48933127e 0x10c415c80f48317) (w 0x105411b84111bca 0x3df25a7c3171b52 0x207443487411f76 0x2d3c5e386b50432))) (q (q (w 0x36fa5a7c93b0a06 0x2d3c4568cdd9fae 0x9fc49d85030c86 0x46426284cd077a) (w 0x16f47448e0d0bba 0x24cc49f892f1262 0x435449b888b18ca 0xf0c5494b4f80b6)) (q (w 0x62c86a8c65077a 0x3ed2549c5a915fa 0xbfc09c89c90e6a 0x2f1c3f4809f014a) (w 0x190c29b8dbf06ee 0x81c549893b0a06 0x1c8c2f388ad032a 0x222c86a8937169e)))) (q (q (q (w 0x24c446686c30b7a 0x2bf4331892b125e 0x16a4499893f1222 0x20ca549c18b00b6) (w 0x16e485a48339bbe 0x2a4a5a7cc170422 0x3f1a0c5c18b082e 0x109417887b317fe)) (q (w 0x2e6c1d68381083a 0x222c5a3821f15a2 0x1b8449985bd18ca 0xe045684a939252) (w 0x106c4218bc51dba 0x244454985db199a 0x2a4e7de8a6f0dc2 0x1ddc0ce811d0389))) (q (q (w 0xa04404880b0e4e 0x20dc31182e7137e 0xf7c7978641178e 0x1da44e4807d0546) (w 0x1fcc3f48d990432 0x210c2f78869095e 0x222c5cd85830b42 0x24c446685bd18ca)) (q (w 0x182c370892b126a 0x38cc49d8503126e 0x3ef454984171266 0x2bf4331818b14de) (w 0x16c49789110b52 0x67638889a88317 0x2d24140c71110ad 0x1c7436942e78f5e))))) (q (q (q (w 0xb9c39d8a5f06a2 0x411c30b819d04fe 0xc7c5578b4887bf 0x262c428827f0b53) (w 0x3c941ef89471bc6 0x2d2a1efc1ff0472 0x227445e8879032a 0x17be0ce827f0e22)) (q (w 0x1b0418b878f0609 0x19041a886d30e32 0x9fc39d8baf14be 0x43346e3819d05ce) (w 0x185c5f681190bde 0xed42ef8a9703fe 0x17be55e8b7285cf 0x21cc86685a910a1))) (q (q (w 0x2a413f85ef026e 0xed417388b71316 0x2a5c0ff8bed0232 0xf7c8248f250bbe) (w 0x173c5d58119204a 0x346c2ef8aa7152e 0x246a173cbed190a 0xb9e17383df9a5a)) (w 0x2d6c42b835120ed 0x5940dc8bbf0642 0x253c43c88191362 0x5a9913a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(14,1188999232510689289),(16,100957333674368742474727496),(18,108210888601076362436526152),(21,123160269013145),(32,370271081356612996638333846223948859146246),(37,65289410570967669760229511),(40,7822338328240803946633),(41,114910240563337),(42,70427603630808318149271692),(45,133605495521339),(47,8892389112049942503569),(49,1004403328727646255),(51,6494024117452704669832),(56,74962256289212361784475745),(60,16624574905800796888285198),(61,386577386038278509654456906192164514570246),(62,85837127803393394184757267),(63,133055873933342),(64,122601586933790),(66,869295344000442415),(87,8670969628123867521163),(104,927837191354318991),(105,8781713157805590560972),(107,1040455773703315625),(110,133602945179801),(113,7379494858986439647366),(114,1080969473349263407),(120,4868293345967603203088656224075916),(123,1597626),(128,282270278373146871828672757766),(129,534854176828936409132123234440),(137,73148498588871348504903814),(140,1425454),(141,123615100178952994481725446),(148,15772401871),(159,702645114417979425),(178,4564005198456728375090078447575069),(179,136354341593271),(180,8264843959342521901081),(184,127008089825415),(185,29319698112917294823981078),(186,5050924179498982777476786026987702),(197,8966113028603209269430),(201,7140002453971008934284202261315672),(203,557129540864162369318439886881),(204,1121529913046163639),(205,999895335215243409),(206,128658296324187),(207,711654509138894875),(209,1008911880251736097),(213,1825580289944514897476308764278790),(222,102265185861787),(223,1013426478418354370),(227,8670987650768647307402),(228,5050921700898821112586070371352768),(230,121508115734677),(233,7674638254518985408648),(235,22655962938328065985284852989728074736452642471968),(239,15052993570294320398402),(247,85222285762590),(276,74961887318280648151580769),(287,1022423230030520473),(302,8006323827735697686560),(304,873790146729820294),(305,873792345753075846),(306,873796743799586950),(307,124804368777350),(309,12886425664),(310,873791246241448070),(311,873793445264703622),(312,873797843311214726),(316,107214464712872),(320,128652524871696),(321,10847144912192706764806),(330,127008761045127),(332,819750800968704134),(333,1035927981531660455),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981531652230),(338,41377150576238418133050030074218381462),(339,569519520206555583657253429382),(340,1085490119501545617),(353,1058442681200550027),(355,136901479940249),(356,10994736881380184383498),(365,837765199746654346),(366,1053937981860438154),(367,1053944578930204810),(371,337600488174583061003976935903369882943644),(373,4888650045274046758087782221439120),(375,71939831077705953421156518),(377,918831641232777354),(381,72846082666534654858248352),(383,130845172359183),(388,584378731125893080478945517743),(389,122057670385835),(405,58640023505268317957251218),(413,7121262966551994310710),(418,7600923335265207566369),(421,5030631855189906882460554528817183),(422,1080969475564880016),(423,136903694032953),(425,1085497816552898754),(428,11289920815357093109778),(436,837769598330101906),(437,1089971177462849682),(438,106115153797167),(442,105557411708956),(443,29319845686869884500394006),(464,8781650092566125043851),(467,74961887318280646809296993),(471,702640713217089569),(472,864776896872423488),(475,932347937874485393),(477,44131105699797611298676765),(478,41210997091624211008523443819129618588),(479,58035339135439730027274273),(481,5030639293411158570376397688783042),(482,16242163919),(486,1094480824605466777),(492,96723215973969593341706272),(495,15704965174),(499,1116998273120780440),(500,11806208971939372072977),(506,8966158054153451397289),(519,111225640025575109828288529),(534,9187577545775906037912),(545,132506923507913),(546,12483428368),(556,864778000343957537),(557,8670969628123868012742),(558,1468229558448218118),(565,1040445877024710791),(567,1035941177416278150),(570,891425031574052344718489354278),(576,1080987069898670224),(578,7416487435122425118868),(580,941364485930737802),(586,864776896872398881),(589,5030634339837428236496216123834562),(592,12175328519691929477130),(596,128656686547147),(597,113263389532298),(598,128656552321162),(601,601708380518649903841692467350),(604,32947139713123221101887532),(605,15033172027),(608,614091105900292574227858055366),(615,5866771764703841624203),(620,9003105611335123452051),(627,1008889889078911009),(628,7158165463547197448330),(630,1085497266528452713),(632,936862535504150670),(633,1085495067505451184),(640,71939720181063231424790694),(645,864776900026572833),(649,9150593986187239162008),(651,132505044336841),(652,124806851911818),(659,454634856505781752285016908601761049657410),(661,7484662275141027692194968006828064),(666,1008923428546789520),(667,12987016787981905813536),(670,122060086124691),(672,133055135768722),(675,113652751966364216383176756),(676,1080962878159519856),(681,6491118844266153468700924303376398),(682,65289853522512868277403784),(686,5050921696969480116896857270435992),(688,134702188167317),(711,8929264569304701395113),(721,9187573055923462873301),(723,1121515617918664857),(724,1471370839373926545903350547908112223655044736218659414038),(727,121510599205058),(730,8634098644228005576842),(735,8154433759264942268552),(740,71937986182618902122774670),(742,9150422813660022513722),(744,75263934301253165546471581),(746,75263934305757314929655965),(758,279805883864684250897179738129),(759,195611453197918226425913270294),(764,134156593627341),(765,999900284628238495),(774,194621209395299),(776,68613440138143526198296711),(777,16242229475),(778,16242262243),(779,15705358563),(781,8302034738949739716753),(782,12987052816778924777545),(784,326708295029775875893033593322555352416288),(789,134156727894211),(790,16617317571321613030285861654378921990),(794,14508844018487257410519054),(803,10551947467966604615705),(805,1085494517279621265),(809,554664238849610735929219137632),(815,74962293209714411527602344),(816,74962256325246109491724454),(820,8154420235271450837128),(823,1085491220019953824),(833,8781492450084345192587),(842,1099010266179010764),(859,869295894494970001),(866,222109201236019),(878,13872496542212319518776),(879,12282405030),(882,1121529913046163637),(885,55616491349509745386070151),(888,1117025764669882573),(901,131957099749488),(907,1837531327244222522),(915,14351864145614343323654),(916,1116998270905163831),(917,14499438098204019736582),(918,297135835857880420980431011864),(919,14647012050793696149510),(920,14315123789751604543522),(921,2312442300355490579888528234397714),(922,14942159955973048975366),(923,15089733908562725388294),(924,130857454854339),(925,3449143),(926,3023169),(927,225319595993939682890541670414),(928,3547439),(929,157784281120800),(931,614085967522666196054358179974),(932,3350793),(933,15033909344),(934,1085496716705530001),(935,3481873),(936,8670974130622171545768),(937,1089993165681844359),(938,3318037),(939,10293733599277256081474),(940,1008911879848984609),(942,3449113),(943,3514649),(944,3547417),(945,1292558934397468686),(946,69521425955102886645530818),(947,3416349),(948,3547421),(949,1982650),(953,14315123807345938333762),(954,1657439569421598768),(956,8191286724913870004366),(957,864793393640513569),(958,3187043),(959,16643981371),(960,3186983),(963,3219755),(966,262470491963684848499740205066),(967,166580374143008),(969,3481903),(971,34155991687194967395319822),(973,19646815667855576958943249),(974,16175161566),(975,34155733486838174628315168),(978,3547447),(979,8928926755895965884507),(980,80273610948675),(986,3547457),(987,3187015),(988,8929224049554183823561),(989,3252579),(990,14647165200672710262850),(991,3252585),(992,1085498367919128681),(993,1013431976714764369),(994,14942313105852063088706),(996,34155733486838174628380704),(997,3187019),(1000,100953275647418391828496463),(1002,1099008066551611586),(1003,3514703),(1005,999905230819901593),(1006,28110882973792946496987150),(1007,3383643),(1008,3416411),(1009,127007485771918),(1010,386280817165573428282925383694),(1011,711649014735487006),(1015,1121528814205984976),(1016,128653061742616),(1018,1089951383434608754),(1019,1080944184179867760),(1022,74962293209729256948105416),(1023,2941263),(1024,1400676665629884454),(1027,702641815480746012),(1030,1115169303443433507736411460740919381498912774),(1031,34231515393912578560979619022712987680),(1032,1099007516795838658),(1035,999911280952418439),(1036,1053922586415644778),(1037,102816418259112),(1040,73449401720555920811966598),(1041,4316799350066922192914),(1043,1094498417932353582),(1044,3579064710499651502097),(1048,7464483870335431241857682461565031),(1049,73450914551756939056300206),(1050,67103352927907751042203800),(1051,34156139369260888915304480),(1052,1085491220020134095),(1056,126455515504777),(1057,136903761952962),(1073,684627416971264024),(1089,15704653840),(1090,1035941177416278159),(1091,53199119357155448965939336),(1100,1950094375933706257),(1107,98968060395688),(1108,1121523315976560841),(1122,133055806841033),(1123,999887088878010507),(1124,708176662587380121594640662619),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1130,121510599155912),(1131,1085498366912733360),(1133,927821796849270862),(1135,80273610948698),(1136,1008886590141939808),(1137,1035943925054292115),(1139,8633918497494601515146),(1141,708163967980821409511898349582),(1143,238048629882912),(1144,16242032718),(1145,4169450593402942259232),(1147,9187573055373639614641),(1150,1085496715900305582),(1151,842270998598467723),(1153,1071975472530317447),(1154,8892389116998885998797),(1155,1090000867967975594),(1156,16644522104),(1157,6288141257870824840332470433357874),(1159,614091106047866521319976272066),(1167,1982698),(1169,9150512902143969075257),(1182,864774697848676383),(1200,810742502202245148),(1213,58035339121917383789772833),(1235,15975290212992829071374),(1239,9150620988537844391975),(1246,8264925050529462878257),(1247,1639370194860736556),(1248,16309199026),(1249,12322934001327489499206),(1250,1121529912375042229),(1251,3579078221850571309085),(1252,3383655),(1253,74961665957367710313808022),(1254,3383583),(1255,2629919),(1256,2398324445156013719577),(1257,8707921672963121168558),(1258,1364647868610920486),(1259,9150621011627119288416),(1260,9150621011629736509529),(1261,69518842983037269615321177),(1262,2398292928205697630240),(1263,9150666047626010296409),(1264,8670969627573977489550),(1265,8670969627573977735313),(1266,9150427321111833264248),(1267,1950094376537817120),(1268,2941215),(1269,1292568830941724704),(1270,3449209),(1271,1445722007819452472),(1272,1445722008624889912),(1273,36574286156377732283760672),(1274,500915750973232424705161973518060919259202),(1275,9150593986187708997784),(1276,1094503917638443206),(1277,119310703411353),(1278,3383599),(1279,1916995),(1280,5030592235062102064729209459638304),(1281,299615645461932312132019552281),(1282,36574286124865180886564896),(1283,12550733963),(1284,1085496717712441545),(1285,1292586425275514912),(1286,279803768724178316658479456278),(1287,3088695),(1288,1013423728632537241),(1289,36573843430029008950460454),(1290,136904768684245),(1291,463043377573595008880301309966),(1292,9003105606937009897652),(1293,1914087023150120998),(1294,824256599686439062),(1295,130857723322563),(1296,74962256325246109491986630),(1297,999917878022430855),(1298,1121523315305275561),(1299,1071976022487457934),(1300,4464634540573453647904),(1301,954878033860771985),(1302,133605830647955),(1303,3547423),(1304,230284353321311817703318831118),(1305,8781708621766947119243),(1306,11843170026727397515281),(1307,1058448728514674830),(1308,11142297321521979711530),(1309,75264487744112721953095874),(1310,8966203116540420317386),(1311,886440030384621453999480553502),(1312,11806425149669892284448),(1313,1080949679992873053),(1314,14206428078128464511811598),(1315,133605831188693),(1316,1523819),(1317,86441553765677612363145245),(1318,6899893026069574566044),(1319,747786513489713412628992614414),(1320,747786512751789650465547075598),(1321,1008911880251637793),(1322,1020099166546597742856454406176),(1323,8965991420966902775942),(1324,113812808974426),(1325,71939388301816535211712654),(1326,100615985512590),(1327,11437526296992653131814),(1328,122059818082454),(1329,8892389113150393884832),(1330,8892366588004559020166),(1331,1062978716488294539),(1332,8191268687422998847627),(1333,226503757856800),(1334,10551974489564368805902),(1335,1121529913650462902),(1336,1013416029701980302),(1337,132506923630800),(1338,136904768422041),(1339,136905506832562),(1340,1085498367852429514),(1341,2398292919958622093326),(1342,1090003616613032137),(1343,1013424278857834649),(1344,136903694672053),(1345,1085491219751624864),(1346,1121530463808848073),(1347,87971601784974),(1348,1013397337601638536),(1349,7416311780993062305928),(1350,9187573050975391776947),(1351,3514721),(1352,2892097),(1354,3481935),(1355,8892344075504450085024),(1356,73450434738231195708047494),(1357,1396214294466838550),(1358,707150362641645626),(1359,1013428677307285664),(1360,127007553347786),(1361,1013431976714305689),(1362,1013423728632266905),(1363,123709890822338),(1364,1013397887356977230),(1365,716150961873731630),(1366,5866722219609308217422),(1367,1445681871819423758),(1368,3383607),(1369,36574286156372784414244886),(1370,1445722008624758840),(1371,1400655221998616608),(1372,19647073926779507122053142),(1373,1292563332980850710),(1375,3023135),(1376,2547999),(1377,8486344547653704114310),(1378,1040432131183337622),(1379,15503966383),(1380,3514655),(1381,9150593972441799458873),(1382,1932097572630560800),(1383,8191286716664982528139),(1384,136905506881720),(1385,1949921),(1386,8965959893569145757830),(1387,1589797059895279630),(1388,194068164771872),(1389,7084265876919165763648),(1390,8191178609932020826246),(1391,842260551895662682),(1392,8670811988390934077609),(1393,14899765398),(1394,1062978718233223343),(1395,136905506963634),(1396,1094504467595583658),(1397,2398292928205429145614),(1398,3383631),(1399,34155733468823776722681870),(1400,8781650092566125289614),(1401,136905507012824),(1402,2744607),(1403,34155991763778151293124625),(1404,1058470172212813997),(1405,1085494517078286505),(1406,1917114),(1407,8929309628392195866825),(1408,74962330098708305973674178),(1409,116560313409685),(1410,8781492448434473517195),(1411,130857387450534),(1412,13208413754460270542886),(1413,19647110820264355939139598),(1414,1121528814138753193),(1415,116560246309013),(1416,1008892084880662555),(1417,14508844000472858901004302),(1418,74962293218737005958398120),(1419,842274297670213779),(1420,1085498366644265136),(1421,3481969),(1422,130857655943341),(1423,8781650092566124806279),(1424,87421711761561),(1425,8302034751047320739985),(1426,122060287795350),(1427,1035927975893524519),(1428,65289669010057027776749704),(1429,2028448957264014187361744988487686),(1430,31132238179530654429216782),(1431,6899798441129872670736),(1432,13872496542762679066649),(1433,455616342022563348727372857480),(1434,157784281055264),(1435,2398292928205697581070),(1436,1094477526137757862),(1437,1085484072456282306),(1438,13208332681418425950255),(1439,932333094467453063),(1440,8006792252681929171110),(1441,105565666148380),(1442,1071985919098216587),(1446,13872496541113814548536),(1447,3579082731498452017169),(1448,36574286156395326617550880),(1449,8781708627814328426638),(1450,299615645646426766220542205984),(1451,134156593750236),(1452,7084261359569871495198),(1453,279794095952431733781381193750),(1454,2398328961401299927062),(1455,8264852992934283698191),(1456,130853629173902),(1457,1071952929991499918),(1458,11437765008663691845682),(1459,1013416029702013078),(1460,69823657410004893865951366),(1461,7416487435123968778406),(1462,871584749913088801011032358944),(1463,1080959577744744497),(1464,8855301948225745174700),(1465,10551893420373096783894),(1466,999917878425231510),(1467,123708951306390),(1468,3449191),(1469,73450729886136376067539078),(1470,127007486197902),(1471,8781650093663489179783),(1472,1094496769738727571),(1473,999920627405693078),(1474,824246703410528401),(1475,1094496769738530963),(1476,8486322008206566809616),(1477,1013431976244854934),(1478,74962293218737005958660296),(1479,123709622419650),(1480,1071970520835145863),(1481,1121520016837673154),(1482,1116998273120706712),(1483,716156463526002742),(1484,616567893005251421378190950552),(1485,9187577558973267247304),(1486,8486326530506415587462),(1487,8818557095910674391200),(1488,7084346957107501006992),(1489,1072180897788982561040507330582),(1490,102266796662930),(1491,16040878255),(1492,8302034747196278227089),(1493,1085491219483205826),(1494,8191075032088930558091),(1495,1042418959786412277015595376678),(1496,1094477526070509718),(1497,1013416029701955726),(1498,1094477526070542490),(1499,869290946692645017),(1500,1013431976714641568),(1501,1085496717376848066),(1502,41210956519377061459335808205452755094),(1503,1013397337668722827),(1504,3579082729848245190688),(1505,15704997946),(1506,136905573867689),(1507,34155991763780352463994912),(1508,8966176068551893532811),(1509,136905573990569),(1510,977397129965658290),(1511,16107044923),(1512,8154384215269987958920),(1513,8892389116998885998786),(1514,3579078226246335963158),(1515,1094498968359362743),(1516,8302034753246612430993),(1517,17115838912021634537753401075893026834),(1518,318538526953469063337726552940850281046048),(1519,16926990841650492131713038),(1520,4464634531777360625696),(1521,72543851211628798608523421),(1522,9187564047074940551344),(1523,10551947470165694996502),(1524,1013429226861772953),(1525,29319698112917294823981070),(1527,8781690607368437637255),(1528,711654513233231905),(1529,127007687565462),(1530,1071985919098740941),(1531,8191070525190499868814),(1532,1099011914909311159),(1533,16175128735),(1534,1035925232752582790),(1535,1932159145617358880),(1536,100616656593031),(1537,1121523315976691881),(1538,4929214864178786508055403566620806),(1539,98967926169768),(1540,13577312604388730871887),(1541,2398328948755641090070),(1542,194068164837408),(1543,1085494518957400233),(1544,8191349783005637443719),(1545,122059885166681),(1546,12987052816778052313120),(1547,3579082724901046706193),(1548,549710667111534226756569497735),(1549,1121523865061089449),(1550,111225344855148633803726895),(1551,12987052816778924392473),(1552,1585386372356341792),(1553,1067482318531788994),(1554,1085468127255675049),(1555,8486331036855090659496),(1556,1067476821644869837),(1557,13208413754460270772294),(1558,824256049930616982),(1559,8855491124152126521518),(1560,9187550532427432263849),(1561,15772475614),(1562,1121530463808970968),(1563,136905506963666),(1564,136905507045596),(1565,127008090243279),(1566,810742502202146832),(1567,9187573055373639614631),(1568,1121529911972389045),(1569,614085967522756282893936935095),(1570,74962293218733705947357384),(1571,133604958249113),(1572,601709588411321238805166506118),(1573,15938405764483546472462),(1574,871610736541923756916582121486),(1575,544988887400325145),(1576,1121529911972421813),(1577,8670811988390866796691),(1578,8966198612391372693708),(1579,133606502310101),(1580,1076448282543308939),(1581,614091105937186056877718962370),(1582,579414578187675272742492520582),(1583,554655475059841308543908249744),(1584,10551893412126692425745),(1585,1121530462130938039),(1586,123160135016604),(1587,96718234826095207838384153),(1588,133605831123122),(1589,24181431311140196295327758),(1590,23879015370781403396653070),(1591,16175128798),(1592,1053969321230467279),(1593,71939720343210412343918790),(1594,127008828539079),(1595,1589806406348177440),(1596,1022417731398590602),(1597,15680241428789941633041),(1598,4503239689706928515274841466798220),(1599,1013431975707648145),(1600,1053937981860438159),(1601,15503966415),(1602,16175128801),(1603,299615645461891771489036132384),(1604,4888650045273050160963861810184224),(1605,8892402627796627038377),(1606,1121515067961434281),(1607,41210997066852412905024768521708699798),(1608,102265051635847),(1609,13208765039629923311714),(1610,73148720008358026915692682),(1611,10469466140),(1612,8486331036855090684078),(1613,70730536269173252066197638),(1614,1974479),(1615,41210956511948212039459410805626470545),(1616,128105185681579),(1617,1094477525197996179),(1618,123709823844512),(1619,122060286779415),(1620,71938244396500788295458962),(1621,999887088877969543),(1622,123705729687694),(1623,1013431976714739872),(1624,15772426447),(1625,34155991687204313848217632),(1626,1121523865061171383),(1627,123709823844560),(1628,122059884773447),(1629,122059884716167),(1630,123709823778976),(1631,8781713157805590683853),(1632,1094501715594895495),(1633,599232500440079157037668876488),(1634,1949903),(1635,71939277558301698507194507),(1636,1949855),(1637,118761349963929),(1638,121509458231453),(1639,74962256325246109492125894),(1640,132506655146185),(1641,73450951463264434129584322),(1642,1094507216374653129),(1643,1008908581582118970),(1644,1085498367919333575),(1645,132506923376816),(1646,34231393810866235160945448890887561245),(1647,8191075032088930623630),(1648,1040453574210011271),(1649,1094504467595583690),(1650,133605830910133),(1651,16309305557),(1652,279803768576604378913216659487),(1653,999917877821104281),(1654,133605830860978),(1655,122055857741895),(1656,62871706699349633019265160),(1657,69823657410007643719303362),(1658,39881383643388025501506792008601681967),(1659,1121523315305160857),(1660,13577348635934461657136),(1661,1504313881341321230),(1662,1071983720075436198),(1663,1094493470600011923),(1664,34156102417216046910119953),(1665,133053122240658),(1666,8929066404872709161106),(1667,102815008792729),(1668,7969714102104837218440),(1669,58035339139943329654644769),(1670,8302034746649475563680),(1671,1013431976714698953),(1672,74962330098708306309316802),(1673,1085489570551292105),(1674,1008893188151312417),(1675,1121528809910419486),(1676,614073271218444040752331014158),(1677,123709890961602),(1678,1085484072456175761),(1679,136904768422069),(1680,34155991763778153507848224),(1681,8191178615430451503246),(1682,1925327),(1683,7626800096939443895885715120914528),(1684,116009685147786),(1685,8191196629279070863495),(1686,128655075008566),(1687,6715331001493094449206),(1688,123708346933398),(1689,1116992773347090489),(1690,6715299456500600873014),(1691,73753441154566324519100585),(1692,1058448728716075162),(1693,1094503917571096746),(1694,589330489991645405782103998510),(1695,1058448728715903115),(1696,1445681871819456526),(1697,123615100291544634567647238),(1698,8523238035800989048982),(1699,122407096840658888262115334),(1700,1013431425616593053),(1701,68010268680583500262817949),(1702,819754099772031030),(1703,1121523314097250473),(1704,8781695141206178521257),(1705,37222278560231238344995998789048336520),(1706,8781695141208057569449),(1707,1013412731167154318),(1708,589330189051575192122328989834),(1709,931005871798895159290219675704),(1710,869291496448450713),(1711,106114214731921),(1712,1049465169229701263),(1713,869295894964723857),(1714,1040428282691272873),(1715,1085498367919390893),(1716,869296444452053046),(1717,10551947455322220896270),(1718,999886538719502471),(1719,842272097640358027),(1720,1008893188419747873),(1721,936862535503716487),(1722,1071971074416189575),(1723,455617245211560238652647006222),(1724,8191327255111224582282),(1725,86441110935733452277014553),(1726,711652310518341665),(1727,873796744672108682),(1728,8966135548799832473746),(1729,1121496924475826326),(1730,8486502188486216564870),(1731,1896081971361939512),(1732,1040432681274695830),(1733,71938244391981243870298246),(1734,87421308977242),(1735,71939609680754869359984774),(1736,864774697849143329),(1737,133605830877331),(1738,1008928376214077536),(1739,71939609680756518627426438),(1740,15235293352),(1741,11142297321521979711502),(1742,102815075917971),(1743,5866749245605387747352),(1744,127008761307302),(1745,1040448075846967490),(1746,86447125038232174110588975),(1747,1099011914909311131),(1748,8855274904080005603375),(1749,128108004450454),(1750,1445686270402904102),(1751,91277699765998297211592721),(1752,8855148809893817745441),(1753,1085489568872742976),(1754,1062978719843737770),(1755,557140121215843507535409840285),(1756,716156463526002778),(1757,1860017436120891414),(1758,72846082666534653650010265),(1759,3579078221848289452046),(1760,1071985919098724522),(1761,136903762010316),(1762,711647911263723535),(1763,927828394320977935),(1764,13577312602188029493265),(1765,8486511180284925698087),(1766,279794095989311702333623812110),(1767,132506923630768),(1768,8191196629828961018006),(1769,9150512881256066572303),(1770,160949132097932079029763121166),(1771,129207784300717),(1772,1071985919098577069),(1773,12322934001327489499150),(1774,5801363412875189371982506428325920),(1775,1094503917571219657),(1776,7600923336362504347663),(1777,927820694115704847),(1778,837768498281513018),(1779,8781460923787441963176),(1780,87971601793174),(1781,810742502202261534),(1782,864790096045736000),(1783,7084337941660231131200),(1784,1085464278964977830),(1785,67103389708793261648429198),(1786,36574286124867380446691360),(1787,7084391984856363483200),(1788,1116998273120755879),(1789,118760544657558),(1790,8966189605742276296870),(1791,1071958427885191337),(1792,100617260753031),(1793,1860043827621675046),(1794,16376365229),(1795,1085496717980680366),(1796,1117025214175502509),(1797,837701418608730139),(1798,15772401839),(1799,833262149740863630),(1800,1080977169931051089),(1801,8264857502583775559738),(1802,1013397337601654926),(1803,9003105614084372316335),(1804,102266662387880),(1805,1116976276981891161),(1806,36574175471427282584936465),(1807,1085494518353567920),(1808,8264979100320718872634),(1809,15827815375333176762400),(1810,1121518367100444856),(1811,827014676003959742973000204302),(1812,999887088878067859),(1813,73450730043775005798588550),(1814,8191196629278802469009),(1815,614076899472173896322188918918),(1816,55616823422433217888854151),(1817,16712081601),(1818,8670987641421523443850),(1819,8929151952371149299727),(1820,1058473471284658342),(1821,74962367014717750802571417),(1822,16175194339),(1823,842273746303697030),(1824,55617118610871343442477204),(1825,87971601793166),(1826,56523185741243413871771672),(1827,1058467422225785007),(1828,8781442908838773792903),(1829,1013426478418247825),(1830,8523269566496677159081),(1831,1004399485672153223),(1832,67404772608979124358602918),(1833,1013431425616298014),(1834,711654509541597217),(1835,13577348635934797389872),(1836,111225640025577860217970735),(1837,8892402629997260775591),(1838,16241639454),(1839,132506923532469),(1840,136905372786861),(1841,15704768542),(1842,87421308977176),(1843,91282754745880577390796838),(1844,12483543070),(1845,596758131592601412965684822160),(1846,132507057242142),(1847,8892393620597372297385),(1848,1094503917570736158),(1849,133605830877365),(1850,72846082666534655126831298),(1851,9187577559522351980738),(1852,1121502422369714342),(1853,133605830836371),(1854,5829855740962542395422),(1855,1040432681274704047),(1856,134704335896755),(1857,1080981022584717456),(1858,75263823598263028034232470),(1859,1103483076057931942),(1860,69521425977622534049824962),(1861,1071953480082833547),(1862,8929061902373466046630),(1863,972894628171948181),(1864,941344690761965702),(1865,7969822195093433688199),(1866,8892344075503443116185),(1867,1058472916629209118),(1868,1071984816164249742),(1869,6863008500583537827867),(1870,68613661539609205741576364),(1871,70730536080009972552138919),(1872,8855364996965891448886),(1873,7600878300365559554063),(1874,75264635295540715751743671),(1875,1071953480082636839),(1876,1085491220019667089),(1877,114912791191690),(1878,8302034753247350349977),(1879,74962293209700666021634215),(1880,101167351849095),(1881,34154552733070276633559054),(1882,75264635363083714307678375),(1883,1121529913046139031),(1884,75264635363083714307678358),(1885,7084252339176946802713),(1886,7158160953349493571718),(1887,8191075032089131860107),(1888,9150666055327894225091),(1889,71939794188743396533059756),(1890,15772475551),(1891,9003105614086855344295),(1892,8265069165717538734161),(1893,9150675058121249792105),(1894,4827693860812459306241722286162054),(1895,837755296490446875),(1896,8929061902373466005673),(1897,711654513434615946),(1898,16175055023),(1899,101167352135833),(1900,1013431426757443741),(1901,1094496219781619895),(1902,124806650757288),(1903,842273747646120104),(1904,98967590600871),(1905,810742502202335366),(1906,8929151952371149840465),(1907,13872496542763753201720),(1909,1085496716705767594),(1910,6789226075724801294471),(1911,1090000867967713355),(1912,133603012305043),(1913,1094477526137757831),(1914,6899911046515666509959),(1915,932341341542989959),(1916,1094498966681591986),(1917,8634121186415935275143),(1918,74055672636498179599646886),(1919,102816686727315),(1920,1058470170803429546),(1921,1094501717541298383),(1922,1040432681274720431),(1923,8523238036351483216022),(1924,8302034751046783672473),(1925,1022418831984132266),(1927,1121521114201645228),(1928,2398324444606123687961),(1929,8228072111824878878862),(1930,2398328957552807952398),(1931,810742502202212376),(1932,1053941280395296874),(1933,824254950418882710),(1934,98967590625448),(1935,14966014030),(1936,927840490828922958),(1937,8486430115490425069607),(1938,16644915320),(1939,85765866643483),(1940,10552240204141474078734),(1941,1035937327380496551),(1942,999886538987937931),(1943,136905507012792),(1944,1008919573410086987),(1945,1121515066954801321),(1946,14899937475),(1947,132506923581610),(1948,8264843986837359870045),(1949,8486367051903113371681),(1950,1008905284121591904),(1951,1089973376754573478),(1952,6862891406993494630427),(1953,69518842685763405895426071),(1954,864777996384026657),(1955,66498483964537087903039633),(1956,55617266144289887205113992),(1957,292759816382890001),(1958,1089970077414260850),(1959,38219483530618670629929661365341126678),(1961,16926990787607296603275286),(1962,1441214007527989280),(1963,1441187618577702937),(1964,873792346222944394),(1965,123160268374094),(1966,8265069139324829949967),(1967,23878056036510077672480790),(1968,133055940870240),(1969,15705358438),(1970,2398328957001978265617),(1971,1917121),(1972,1099011913835569335),(1973,1076485117055426698),(1974,1116988926331912283),(1975,128653330178076),(1976,1013416029702013070),(1977,1441218407722131481),(1978,4929214851785857893864218459160721),(1979,1040432681274515591),(1980,747804643539490373091471999016),(1981,8191142586633432547473),(1982,106113543643278),(1983,8855473083357954695207),(1984,1121530462734844057),(1985,1071985917823656106),(1986,111230326070529735120338992),(1987,1013428677307007121),(1988,68010268680575800996765841),(1989,74962366942655206277709971),(1990,13577312602188029632529),(1991,1071953480082833423),(1992,4827792911429812183138106617438374),(1993,117570471175457090184601610),(1994,8302012229201295851673),(1995,1085496718316142761),(1996,12483493912),(1997,279803768724178326555627741209),(1998,1292586423731814425),(1999,68010268698602297624223938),(2000,16241590296),(2001,616568194572596504687400919185),(2002,132506923532405),(2003,8302034753245873905809),(2004,299615645461932311582263738393),(2005,842272097640366236),(2006,596758433233548811791408177292),(2007,1116976276981882939),(2008,12483739702),(2009,8228198217561643622548),(2011,98967590600794),(2012,128657894359136),(2014,1121529913650503862),(2015,1360184397399375886),(2016,122406174417886809864421391),(2017,828762948831117480),(2018,1085497268340654256),(2019,132506923434160),(2020,106692168201999357554458649),(2021,8302034751047253639328),(2022,1292559484488859662),(2023,1071985917487882413),(2024,864793394580627612),(2025,1094503917570941109),(2026,8892402629994106716329),(2027,7600896314764337471503),(2028,86441553765684210439553055),(2029,8892380098803105546409),(2030,16175161569),(2031,75263934305763912670789792),(2032,11142189240628413808657),(2033,1441218405574565920),(2034,6899906541266771706006),(2035,51683312953622706023219214),(2036,14508844000472858901004305),(2037,9187573052623585460403),(2038,711654513232846881),(2039,8929093428670369226921),(2040,299615645646426783814875996192),(2042,1002758937318736161087940681743),(2043,8781492448434943303822),(2044,58639506973898111863349386),(2045,8781474434036165386382),(2046,1982657),(2047,136903694655641),(2048,9150512885652569923662),(2049,9187573042176144588972),(2050,73449143448127239416414347),(2051,7158165463545855164550),(2052,299615645461891771488432029721),(2053,102816418168971),(2054,123157853044832),(2055,136126905203972540194504757103782497804303),(2056,128652659474566),(2057,1085466478256726161),(2058,105564726624314),(2059,8929093420972781052018),(2060,128657893621851),(2061,9187573047673702678696),(2062,123314123386407213708361757),(2063,133056612122702),(2064,9187564045974891733137),(2065,8707921671310967931048),(2066,15705161806),(2067,2914878323463230324753),(2068,132506923171921),(2069,9150404794861318774800),(2070,96723215973965195295186976),(2071,53198639728292136364368008),(2072,131957100331120),(2073,15705309280),(2074,279805884528888647386187292704),(2075,1080949679992332315),(2076,34155991687204313848086545),(2077,279803768724178326555694850080),(2078,73451099032710124838445250),(2080,15436562534),(2081,8965959893569615552647),(2082,16108044400),(2083,128655746097216),(2084,15705047104),(2085,10552240204141474078742),(2086,16241918016),(2087,15704752156),(2089,13825949774),(2091,71032915298039396319224002),(2092,8302034746649207128224),(2093,73450729872625577185607848),(2094,8302034751597546324128),(2096,864778000075071521),(2097,106114953142440),(2098,708163969013848060646545154070),(2099,1013431426086396098),(2101,6288141257870824601636739226157103),(2102,16107651184),(2103,702645114417717281),(2104,7084387477404552478753),(2105,702640711069343769),(2106,44131105699797613446176793),(2108,7084373966058666639424),(2109,554655172496277458115187900559),(2110,911196412064113067147081031738),(2111,102264380407942),(2112,911196412064095052748571549750),(2113,2398292919958622126102),(2114,4543809454630756023749020606447755),(2115,8302034753247350628511),(2116,8855279415932480438384),(2117,55616380669045303061651592),(2118,1013423729303634080),(2119,999917878626623689),(2120,133603750527158),(2121,1121520017173348512),(2123,8191331765855395766426),(2124,534854175943384603354314457224),(2125,8892402629447102611660),(2126,6862891440529069260833),(2127,9150449851754151936057),(2128,122060287369351),(2129,702640711069343775),(2130,1008911880116977697),(2131,475416730976126964650943365134),(2133,711654509071835169),(2136,878307482668359705),(2137,4929105909737559610537468450955402),(2138,29319845682366284873023505),(2139,1085466478122246234),(2140,74962293205222907937661128),(2141,1121528812863414441),(2143,589330793994077818007768629386),(2144,7140022271288687783896949638004814),(2145,15772401710),(2146,136901480038553),(2147,1441253592094220313),(2148,1080977166776877137),(2149,8301953678007220822169),(2150,8302034751047320412305),(2151,8966135548799832473751),(2154,601709892008001862945193083036),(2155,8855364983771751915550),(2157,23878683230317131226931222),(2158,45639864568776264666841119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2efc1a88de3142d 0x2b7c0b2832116b6 0x251c4c78d8d10e6 0x5c42d48711112a) (w 0x4c456381192196 0x5962ef84630afe 0x16a644e8dcd1361 0x1c4444a8dcd131d)) (q (w 0x398c1da80a90b52 0x2b1c08c81652092 0x177c231857f0262 0x346c679853f1e4a) (w 0x40942e785d3154e 0xf7c0c585df05ce 0x181c11c885682cb 0x181a38cc4fb0a0e))) (q (q (w 0x40e23bbc5290472 0x215c3218719042e 0x22744d489b110f2 0x202619485ec8e33) (w 0x263c42886430436 0x1c6438888951316 0x1ca43bb8f252092 0x2a9c2e985df2196)) (q (w 0x202442b47199a36 0x190c7888879219a 0x26a44d88205032a 0xed4388889d117a) (w 0x2a4e79290470bbe 0x2af604c83291615 0x2c6c61586651cad 0x1eac3d884d71392)))) (q (q (q (w 0xed41ec8cb31616 0x361c3b744d78c86 0x4dc5ef81e51046 0x5ac3ae87ae8ccb) (w 0x1cc401f811d084a 0x199405287270e8a 0x2af426b8325064e 0x4dc788818f0322)) (q (w 0xed446e898910e6 0xfe4c98643040a 0xfc866880910a1 0x263c1da82050c86) (w 0x264c4a388b71316 0x1c645498895131a 0xb9c4ff85df00b6 0x2a9c2388d1b204a))) (q (q (w 0x2f5201fc3df02ca 0x21c4800811d826e 0x29409c873682cb 0x35ac0f081df013e) (w 0x27340ca85850b12 0x23944d088bd132e 0xc5c21487110f56 0x131426588d71912)) (q (w 0x2032052c3b5095e 0x18742f9813b0272 0x273454781e11ad6 0x10940ca87ab0f66) (w 0x23944d088bd132e 0x2942ee85430e22 0x16f44ff8bfb0d32 0x411c7928f6f076a))))) (q (q (q (q (w 0x409401f8bfb0346 0x141485b8850814b 0x2a3c2a385f306de 0x1ebc3d9881f13da) (w 0x16242c284290f8a 0x1ae464483170c82 0x12bc26284cb11ae 0x5ae4c4895b0b7a)) (q (w 0x42dc0c7ce8b14ad 0x15f4428802b08da 0x4c42828e1b0af6 0xe4c2f985f104f6) (w 0x1ecc5588a8f14be 0xed44c386990f56 0x10941af83511326 0x17742a889c10aae))) (q (q (w 0x251c4c383b502d6 0x68c81280a51326 0x1b0c2de869917f6 0x265a052c03f0316) (w 0xed438889b12076 0x5ac563811882d7 0x265a0c8c5e70b7a 0x644388889d043e)) (q (w 0x40ec56389008323 0x22544c78987043e 0x16f479283b50322 0xfc81290490bce) (w 0x1f244d84191814a 0x3c941da90190e22 0x1f220efc1a3208e 0x263c4c382e7876a)))) (q (q (q (w 0x68c192c993128e 0x2940c8902503be 0x2961ef803f0b7a 0x2caa0c8c4ed175d) (w 0x29c05080ff0b0a 0x297c1ca86450be2 0x2ac45d78a8f060a 0x1eac3d787b313fa)) (q (w 0x29e1da827f0852 0x2c40558ca31031 0x2f4407a8c8103d6 0x197c42b82bd04e6) (w 0x29c18b831f0d82 0x132c26284af0b7a 0x26844728119099a 0x1c444d4894f136a))) (q (q (w 0x227410f894e864f 0xc9c26bc71106df 0x328c62e4327a032 0x2cbc64080b10156) (w 0x214415e827317a2 0xc5c18f86c10cbe 0x262c4c3821f014e 0x237444a8993128e)) (q (w 0x12bc0c583271312 0x1a7408c902513fe 0x13142658c65121e 0x16f430b8ce70bba) (w 0x1dba193c0a5007e 0x29c6b583170322 0x22f44d480a904fe 0x1c4447289a1113a)))))) (q (q (q (q (q (w 0x6464ff8f252032 0x2ebc276c7af0849 0xc5c36086410a87 0x261c1da827f014e) (w 0x262446e89931316 0xc9c0d190490322 0x46481289ff07be 0x16f4632890f0d3a)) (q (w 0x177426584c5095e 0xfc052861719ce 0x21e40cd88568323 0x2f1c08c8a030652) (w 0x190c1da816b0a06 0x26d44a789a91362 0x77c2f390190e22 0xdbc80c416b864a))) (q (q (w 0x40940b590a50e22 0x16f401f80a50322 0x20cc229403f87be 0x339c2ef85d3158e) (w 0x3b72052c60f21aa 0x101c2058bd30cb2 0x1a1434b849b01a6 0x1eba0b5c5cf0ba6)) (q (w 0x24647918a41175e 0x181a0c8c97d0c86 0x2ebc0ff88150eea 0x190c1908f230322) (w 0x24644c0897d1a36 0x177c4a289851246 0x26ac6d788588337 0xb243c387c683bf)))) (q (q (q (w 0xb9413e849f08ba 0xc1426e84df0606 0x2154283809b0d66 0xc9e3218bae864b) (w 0x9fc1938dd30609 0x2bb458d81df064a 0x1eac3d787b113fa 0x1ddc3948b6f0852)) (q (w 0x11c408c85df2196 0x2dbc0ef43258b2e 0x1dc443d8793219a 0x2a42f78d6b026e) (w 0x26ac45f83b504fe 0x77e08c89b9113e 0xdbe44d8a4b1175 0x27341b7827f064d))) (q (q (w 0xed452087ab0f5e 0x26bc054873e86df 0xc841b788a31186 0x4642ef832503be) (w 0xc9c3d741df8b2e 0x263c1da827f1482 0x2a9c0ef89931316 0x66c2e9866300b6)) (q (w 0x5ac2ef8e0d0232 0x77e01f80a50316 0x141c192c09b0f2d 0x254442480e5064f) (w 0x126e09b85ee86df 0x1ddc394886b115e 0x9fc321836f219a 0x25544a88aa71a36))))) (q (q (q (q (w 0x4640cd81df129a 0x62c0b585df1c1a 0x21120efc03f014a 0x432c3bb8d330bda) (w 0x43341ec45478bbe 0x273458d87ab2102 0x22ac0548d6b0ee2 0x346c32183210a8e)) (q (w 0x24844898925154e 0x77c48d89271112 0x383408c819b0ba6 0x2940c5816b0bbe) (w 0x432c0cb41df807e 0x86c41f454783fe 0x428c2a385ed9102 0x2a9c68d86071c96))) (q (q (w 0x7fc2e785d30bbe 0x244c13f836e8a8f 0x346c32186071c96 0x151c4a6895512a2) (w 0x4640cd81df03fe 0x3834052816b0b9e 0x5ae0c5803f0bbe 0x261449181911301)) (q (w 0xb48508bd08323 0x1bea0cdc57f08de 0x3fc0cd85831046 0x1cec83583950262) (w 0xc7418c84ed13da 0x9fc053831701ca 0x25ac4d58999076a 0x16f44dc89a311d2)))) (q (q (q (w 0x2eba053c191095e 0x275c3d7819b84fe 0xed481d8a41132a 0x13b60a58bf683bf) (w 0x374c276834b1185 0x1fcc3a083050122 0x26bc81d85370e52 0x29c19081df133a)) (q (w 0x644632805b0b7a 0xd2e3219034814f 0x249c48e8921124a 0x4641de8191014e) (w 0x16f47448e0d0bba 0x5ac632803f014a 0x12ac19c8a32814f 0x1a143fe8ae50a6a))) (q (q (w 0xc5c4f588ea8323 0xb5451b830f0122 0x9ec4008a5e8a8f 0x6444c086430a8e) (w 0x291c4e0860b06a2 0x5940158e470bba 0x248c48c897d116a 0x25e44bb89851126)) (q (w 0x5962f3872318ca 0x12ac034806f01d5 0x373c33d8253057a 0x404c52683f70056) (w 0x101c20589c10322 0xef43fe85dd0a6a 0x179c3918c650d0a 0x28dc442857c80d3))))))) (q (q (q (q (q (q (w 0x297c1c9827b0262 0xed421287ab1562 0xc441998a4c8323 0x42d4048885d1fee) (w 0x267428181951b7e 0x264c45189b91186 0x155c1a8835f0322 0x391c2ee85511382)) (q (w 0x1c8c63285bd05aa 0x47443d41918bce 0x227c4cc88bf13be 0x40ec4ce411d931e) (w 0xac394811d03be 0x179c2de81910232 0x2a418b8d3c823b 0x190c6df8bc70122))) (q (q (w 0x248449288ab0a06 0x246c4938889123a 0x179c0b28069023a 0x62c2de80a70e46) (w 0x29e0b5803f014a 0x266208ec34512f1 0x7da0b2c89f043e 0x214c0a58d6d1c26)) (q (w 0x225c10b821b10ea 0x22220c8c5e703fe 0x190c048879704fe 0x228c44d885f09da) (w 0x87c11283af0a06 0x4740b283210322 0x179c706879d0232 0x29402d80a70346)))) (q (q (q (w 0x202a053c16b007e 0x302430689bf0f76 0xc6c4e48b1b0c46 0x14dc5e387e90fda) (w 0xef413f89510c86 0x38342ee8119095e 0x198c36185bd1d12 0x25544a6894518ca)) (q (w 0x2d4c47c411d9292 0x36fc18b80910152 0x25443218503178e 0x1c8c2f38069115e) (w 0x25144a385bd023a 0x25244aa894d111a 0x35b44bd81f680d3 0x179c43588490296))) (q (q (w 0x7fc0d18219043a 0x2234489894900d2 0xfc052818b014e 0x190c5e3403f82d6) (w 0x267410988c280d3 0x247410988aa814f 0x5ae13f849a823b 0xfe0c5840d007d)) (q (w 0x64643c871110e5 0x77e09b83b90bdd 0xfe0c58405007d 0x177425f84cb0ced) (w 0x16640e4431b99ce 0x7dc83d81fc8393 0xebe15988f6868b 0x26644298d011171))))) (q (q (q (q (w 0x151e4c38897132e 0x42d481b8f8d2091 0x190418680910fca 0x412230ecf2f187e) (w 0x2c6c30e83ad084a 0x398c3f987ed0f6a 0x68c2a38e110326 0x3cba30ed025075e)) (q (w 0x187407a80550572 0x229c1a28253075e 0x13342c185a10ad2 0x2e6c20583f7098a) (w 0x1b943688da70bba 0x1c9430b8e1719ce 0x62c2de8ed5158e 0xfc0e48c650dc2))) (q (q (w 0x9b40588256868b 0x7f484281f7114e 0x369c5cc85690816 0x38f457386e50da2) (w 0xfc0c587250dc2 0x15762ab855c8c3b 0x2ac32cc0b104d9 0x3cbc5b882b901de)) (q (w 0x1962332c6291dba 0x229c2b481fd210a 0x199457386d11b4e 0x102c2038257085a) (w 0x2f744a3442d8dc2 0x39409f8e111782 0x139c51a83e88cb3 0x26644298ec91e62)))) (q (q (q (w 0x33d432c89971292 0x3cbc38083ad0b06 0x46437086290cca 0x425c5cc46658d56) (w 0x10b433286d11b4e 0x1c9426c861d0d56 0x102c20383450b7a 0x177426684c50dc2)) (q (w 0xfc0e4818b0aba 0x195c7378f2e885b 0x1fbc30b8ae7114e 0x3d432c854689b3) (w 0x160c5b882b919ea 0x1b843288bcb1e5e 0x3c5a30ec2530232 0x35342a48f211f36))) (q (q (w 0x102c2038ded201a 0x199430e8c2e8ccb 0x1314266842d09b2 0x177438f84070816) (w 0x7240c585bd0aba 0x7261a28119007e 0x102c1a2cedd2035 0x16845688bcb07b6)) (q (w 0xfc370818b0392 0x185c6a7861c8393 0x2f2c2b2856b0da2 0x13142668a4d09b2) (w 0x177438f84070816 0x179c37085bd0aba 0x2f2c7d543db8bbe 0xf6c2d08fff085b)))))) (q (q (q (q (q (w 0x1b840c581c90bce 0x5d455341c9807e 0x5d601f86e10b32 0xf6e4a484e70c41) (w 0x4fc5e08bc712a1 0x160c67a80e507b6 0x7ac058882087b7 0x136607a8bd10156)) (q (w 0x16f432082bd07b6 0x2baa2aec4cd098a 0x25244ca827f09ce 0x1ea30ec0e5123a) (w 0x223443588490ed2 0x2f043f988d11282 0x6430e813f0326 0x6e40fd826d0122))) (q (q (w 0x1b541fe8569031a 0x367407285830546 0x18861ed861904ae 0x244c4a687a516c9) (w 0x4fc0c98bc10fe6 0xfe40fc80910c3a 0x39412b862106a2 0xae426c85830232)) (q (w 0x19cc2ae8f2f075a 0x16f43ce8725075e 0x13342628e0d0232 0x3b745e585a10bba) (w 0x319474484070816 0x29bc0c58175014a 0x136601f86e10392 0x157634b86570d71)))) (q (q (q (w 0x156320805507b5 0x251c44689a7115d 0x18740c98bc10fe6 0xae407a80e51b8e) (w 0x15741d780551e5e 0x168426c81a304a6 0x133476e8bcb0b06 0x1c7c203840b098a)) (q (w 0x5d46328e890bba 0x62c2de8e0d0232 0x72453780a50dc2 0x159453b4055807e) (w 0x29341fb8bcb014b 0x101c20584bf0cf6 0x1c8c37085dd0e3e 0x10b20bac5e70bbe))) (q (q (w 0x5d42a8855718a2 0x62c0e480550bce 0x62c202803f0dc2 0x2fe201fc18b081a) (w 0x16a445e40558e3a 0x1c448534175929e 0x392c6e380e502ea 0x101c76e82b9092e)) (q (w 0x5441d68b9508b2 0x15fc59c81190262 0x18c43148b811532 0x2a9c68d8cc108c6) (w 0x15430b8ba71c7a 0x2bf401f87251db6 0x1c9471e805482eb 0x21c47e490c08317))))) (q (q (q (q (w 0x64e4a289851302 0x39432c8bdd1c35 0x64c07a85471c22 0xae41e881a304a6) (w 0x3b1c0078b390566 0x46438e84070816 0x2b1c6608a990e8e 0x131439283630b7a)) (q (w 0x62c76d85dd099a 0x62e01f8afd02ea 0x62c0e4c61700a9 0x36120c5c03f15fa) (w 0x50c6c98c9b0c5e 0x1c0068f8b0a7e 0xfc39281750316 0x3c141c08a4c8287))) (q (q (w 0x3bc41374175865e 0x101c526900b07d6 0x330432681750056 0xd8c46b890f0d72) (w 0x179c2ef87231db6 0x28820bac4cb098a 0x40145d885750a32 0x62e2f387230526)) (q (w 0xebe805871d1a6d 0x6ea1edc363191d 0xebc62483db02ae 0x330471d818b080e) (w 0x7242ef8c650bce 0x177c63285dd02ea 0xfc57e8edb0286 0x14aa0a1cafd081a)))) (q (q (q (w 0x15fc83e909d08aa 0x190c0ae87772196 0xf0443441759276 0x1eac83e8429219a) (w 0x78c3b889cd1636 0x22b47eb8205032a 0x24ec190864302ea 0x2a9c61989370f3a)) (q (w 0x24a449885d31a36 0x383408c888b127e 0x5d602d803f0286 0x17741de834b1275) (w 0x435410f89371d12 0x4640ba893318ca 0x24bc0a185bd1c1a 0x16c4458929127e))) (q (q (w 0xf043218a0082eb 0xf0c43490711276 0x24dc51188170b06 0x33344998c33074e) (w 0x16f40ba85db0bae 0x24fc4948143007e 0x337408c417580b6 0x1a143fe8c9f09f6)) (q (w 0x380a0c5c88b115a 0x36fc3f48bc705fe 0x24ec28185370c86 0x24dc85a88470316) (w 0x319486a81950c16 0x50c2de888b0636 0x1c8c49f892f1262 0x24cc2f388ad0426)))))))) (q (q (q (q (q (q (q (w 0x16c49481750bbe 0x173432088368317 0x38ec4fc86811276 0xfc2318cd319aa) (w 0x16c2ef8933125e 0x3b5c367857c8393 0xeb41e0886902a2 0x75c1e18cd901a6)) (q (w 0x24bc01f85bd0d0a 0x22b41098723127e 0x16c2ef89330bce 0xc4c1b28ff883af) (w 0x182c311827b0756 0x1a0453380d30a32 0xc5c1908c090232 0x2f1c42389c91636))) (q (q (w 0x190c5a787e90fda 0x24dc0eb893b0a6e 0x62c2ed8ccd0392 0x179c49988ad0426) (w 0x24a40ba87230bbe 0x16f4498892f127e 0x5d60a1803f00b6 0x7840c5c9cf1ea9)) (q (w 0x251445a89810393 0x2dcc1e0874283af 0xbfe4dc88bf10f6 0x190c2dd84d50d69) (w 0x230c45d88b7147e 0x1f7c4e48b1b16e6 0x3d543d587b1139a 0x2f6a17fc2ff0642)))) (q (q (q (w 0x1f42dd8c2b023e 0x1d9c3f08b79038a 0x21ac5b9876d0ede 0x22344a8894d115e) (w 0x252c468894712aa 0x116429c81d705fe 0x4c40a88f690232 0x12cc38e818d1532)) (q (w 0x2ed42388b811446 0x182c3398aa71a36 0x1545698c331c1a 0x5d40a1879d0b7a) (w 0x37cc2d84055807e 0x2dec25983a50062 0x47e1b1815d1762 0x266445c832121b5))) (q (q (w 0x4c40af80711292 0x4642d881930966 0x245bd4193823e 0x54406e8ed707a2) (w 0x391c08f81a30326 0x15463290d50bba 0x102c76d83630b7a 0xfc0ba81430f3a)) (q (w 0x2dea02ac175081a 0x293428c8bb10516 0x391c33d840705b2 0x43542ee84cb097e) (w 0xfc2058edb0636 0x10342f385df0e46 0x1560a1817500aa 0x38247578e9d1ca1))))) (q (q (q (q (w 0x394206ec685066e 0x188c1d6831704f6 0x140c3218a030d6a 0x182c49b80dd1276) (w 0x1c8c497831b21aa 0x1fb458d87e91392 0x21a410685cd0be2 0x24fc0318119079a)) (q (w 0x24cc2f388ad083e 0x1c4449c81670bbe 0x16c01f80551262 0x37602a84170b7a) (w 0x37208fc5b10af9 0x2c2a02ac055080a 0x57419088ad1fae 0x36ac84e893b0262))) (q (q (w 0x1c041d683d50caa 0x1b8468d8aa715a2 0xc8412e40dd9252 0x87c3ce893b1736) (w 0x3744998c6521aa 0x24a437085bd1116 0x2bf4706811900b6 0x379206ec055007e)) (q (w 0x33344218bc5138a 0x50e37085db0836 0x299c2d785190549 0x15401f83391f8e) (w 0x1a142ef87230636 0x17c787905a82eb 0x4647eb8dbf09f6 0x24c4342902102ea)))) (q (q (q (w 0x24cc391831b1116 0x1540a185df21aa 0x16c2f388ad007e 0x2c74620841c80bf) (w 0x17c5cd88d50aca 0x39540ca90b5108e 0x24cc63290d5115a 0x37439185df0bce)) (q (w 0x24a457e81431116 0x16c2de8931125e 0x17e02a86e1007e 0x102c7878bcd15a1) (w 0x1b840cc83631ed2 0x1464533861681bb 0x3ae472683311d6e 0x104420a81191bca))) (q (q (w 0x210c49984cb06da 0xf3c7198c631a36 0x15437080dd00be 0x1b4201fc05b007e) (w 0xfc220843f0e3a 0x15685185ec807f 0xfc3b28e891985 0xeac7008ebc80b7)) (q (w 0x3761c083a480bf 0xe7c132802f0629 0x172408c414386c2 0x64e220862a82eb) (w 0x30e4370868f08a6 0x9762208baa838b 0x71203cc27f00f1 0x1af2152c6e1150a)))))) (q (q (q (q (q (w 0x2f2a17fc6891f9e 0x1664382431b8dc6 0xd2e018829e866f 0xebe6f88d610621) (w 0xef60f08be71e81 0x7921e1c09903c9 0x9ec58943cd812e 0x10b665384de87b7)) (q (w 0xf8a238c08303b1 0x5543fa44b3870a 0x8b475f81fb02b6 0x2a442fa44cb8bce) (w 0xf24743870489ab 0x14ae05484de89b3 0x13f627e85c10be5 0x33122aecaf51bb5))) (q (q (w 0x2a3c2fa45a98d52 0x25c7e681e48bb7 0x2dcc2818a0a8bdb 0x152c07c8b2a8c3b) (w 0x152e34c8be481f3 0x3f4011805d0e6d 0x2dcc0f183050606 0x188605489cd13fa)) (q (w 0x359a314c7ef0c25 0x1bb461a462b8d22 0x1fbc17a854a8cb3 0x1c4718d8485eb) (w 0x1ed43a085528a97 0x7dc0d687f48aa7 0x1fd2267c4cf1ada 0x216a332c0b10156)))) (q (q (q (w 0x87c4508227099e 0x84c460822510fa 0x230443e814b03fe 0x21f2267c213044a) (w 0x216c11186898296 0x5043fa46e39e5a 0x19942654141828e 0x88c42d84cf12a6)) (q (w 0x554371814110fa 0x228410c86888283 0xf5c7a641418282 0x1a26218814787ba) (w 0x104c344833f202d 0x81c43e885b1142 0x504460820d0422 0x506267895303fe))) (q (q (w 0x51c09286b71e99 0x13480b46898826 0x51c34486b78302 0x81c42d88a10826) (w 0x7fc0fb88c10422 0x1a260a084cf12a6 0x104c0e581470d6d 0x844103885b1142)) (q (w 0x504267895303fe 0x6c43b541cb8d12 0x19940db876a899f 0x133c450821d10b6) (w 0x1a240e588c103f6 0x7ea0e5c14103fe 0x22840fb81ad0cca 0x88c10c88c110b6))))) (q (q (q (q (w 0x5040e5887d041a 0x2c8c6a4414183fe 0x25c463f8b8f0c06 0x72e0a0899b03fe) (w 0x7fc4b88ed90c09 0x1fd2332c1411336 0x6b40d781ef0ea6 0x2e3c2c884c918fa)) (q (w 0x5044cd81ff0996 0x16bc43e82091182 0x72c42d89710cca 0x5042eb899a835b) (w 0x7be65a81668397 0x7fc0d681cb0c05 0x181a0d6c1411336 0x7fc4b881cba0ba))) (q (q (w 0x32ba265c1411336 0x25c42658e4b0b9e 0x216c0a0899b03fe 0x21f40d688a1042a) (w 0x180c0e68182835b 0x14c265c59b039b 0x7fc0fb827304ee 0x5044cd8a71035a)) (q (w 0x199453f90588ccb 0x5044cd81ff12e2 0x19960d6814b035a 0x6b2344c1b91a7d) (w 0x14c2df46b78296 0x16fe30186071e12 0xe1c0c0802701c5 0x2c0c0c040e39e9a)))) (q (q (q (w 0x16940718275056a 0x29c40fb85bf0b56 0x19940a384310d6e 0x6b40a0899b03fe) (w 0x6b420a814681c7 0xcfc2088f4c828f 0x2304450820310b6 0x51c21882f101c6)) (q (w 0x216a071c41703fe 0x22842d5821b219a 0x266c4b885d7154e 0x51e07189530282) (w 0x5044cd89711f4d 0x2c844604147828e 0x216c10d88a1041e 0x133c0718953028e))) (q (q (w 0x83c460821b1142 0x38c4a9814710b6 0x6b6206876a828f 0x51c43e82171142) (w 0x2d8a071c0e312a6 0x13520a3c6a305aa 0x2cd40f1433f8a06 0x135619080a9099f)) (q (w 0x10922dfc68b120d 0x16e44c846658766 0x26cc48382c10c6a 0x1a0424c80e30cce) (w 0x16e41f987168ccf 0x188418181e30cd6 0x20744098741145e 0x23b44b786670d66))))))) (q (q (q (q (q (q (w 0x3442333c4dd01c6 0x19ae2c889710b32 0xc8435bcad90be9 0xac43e46e38a06) (w 0x17ac3718141044a 0x6b43d346e385fa 0x264419085831782 0x84c2f488c0835b)) (q (w 0x1b8c4c181ad0282 0x2e3c4cd41418b06 0x50622889710282 0x5044db8b57123d) (w 0x3bba0a0c5590aae 0x12f424441ad8d02 0x155e7cb86128913 0x101c20580d31e9a))) (q (q (w 0x1a147e385250a3e 0xc8442d89b70d2e 0x1dac48f8317063e 0x1b8e20688a08ab3) (w 0x415a372c5f30b86 0x16fa38bc58312e2 0x323455345bf8946 0x8bc6e845f78bee)) (q (w 0x3bdc06082648e33 0xd8408583fc8e63 0x1d166ac87788e7f 0x25223a3c3a712a9) (w 0x4dc7a7406380c6 0x24405481748ea7 0x193462d41758e46 0x11342288521120a)))) (q (q (q (w 0x1da67ed8bd28ebb 0xdd60d4819506e9 0x1db637783810e09 0x1dd617882f701e9) (w 0x1de600780091d99 0x1af466c80e709ed 0x34cc84f40e78d36 0x1bc62e986f08f0f)) (q (w 0x1e9e11c8e4b0c09 0x1f1e11c87771f95 0x1f262eb822f0c05 0x3f2a3f0c6ed0e11) (w 0x1a5c50f47e5952e 0xfc73a47f592d2 0x2a9c2fe8afe8ffb 0x1ff64e087fc9003))) (q (q (w 0x202e26e8af518c1 0x1852406c3e114e9 0x2bcc34c8c31161a 0x398479046158cae) (w 0x207e61a86ef0c2a 0x3b7434788a908a5 0x207c59d82f50fde 0x1a6439c86150dde)) (q (w 0xbd661a86590c92 0x252230ac7151265 0xef44984659884a 0x2c444e843bda096) (w 0x1ce64a4891d10ea 0x196632c84250761 0x1fbe33b84bd01a5 0x24ba40fc03f1871))))) (q (q (q (q (w 0x3c7c02d48218e2a 0x1954390840b1042 0x3c8434889590e02 0x3cda02dd0bb1502) (w 0x1c3c497901f059e 0x16c37086131306 0x327485d8a811e42 0x29bc478405b85ea)) (q (w 0x3b7420590529043 0x184c5868ad10702 0xbd464e805b1042 0x4dc1058ab880b7) (w 0x20862f187c685eb 0x81404e8f9303c1 0x20ce10589d09047 0x22161e982851ca1))) (q (q (w 0x2512454c3211965 0xca435948d79246 0xe241bd86d491c7 0x23b63408ae491d7) (w 0x86c47bc8ef0fb1 0x147c34d86bc9203 0x3a546a48dbc8a3f 0x248e4f581e2920b)) (q (w 0x2dca49cc12303b1 0x347a4a5c7ab139a 0x9dc1a449538702 0x12cc383497b84ea) (w 0x2a46a044b38e02 0xc3a380c3211482 0xbd21a5c3110696 0x8d455249a78642)))) (q (q (q (w 0x26fe2f1802a9353 0x43324e2c50d0be5 0x3e9c55389d18b56 0x27ae28185f493bf) (w 0x1c224fcc2d51e6d 0x9044824a018b4e 0xc5c32089f2920b 0x13da4f9c6bd0d72)) (q (w 0x46a505c0b90bd2 0x288e0f181e50276 0x1b02519c7492039 0x2c641a94a359a3a) (w 0x1b54159854f0d76 0x1b8432b8f2f15e6 0xd7c71e8cec86a7 0x28fe84089128a9f))) (q (q (w 0x2482405c0991015 0x71a525c927169a 0x102c2a441c78c1e 0x1fda538c285080e) (w 0xea253fc1b3036a 0x1a8c3854a8594e2 0x1522549c9b71523 0xe041878dff05e2)) (q (w 0x1c2a542ca8514e2 0x2ec44db8a8505aa 0x2ec44db8a9114e2 0xf442a4470b94e2) (w 0x422447f4a71878e 0x1c2c0a981590fee 0xacc570904482a7 0x152620583810a92)))))) (q (q (q (q (q (w 0x81484148ff8746 0x1de418b83ff12a2 0x22fc4b68b611952 0x1a8c82243ff831a) (w 0x29fc035889f07fe 0x23fc14282910fee 0x1cfc098815307fa 0xd8c54941538e16)) (q (w 0x83c53d43ff82a6 0x2f442c8951117e 0x24405683170656 0xffc18a830f0286) (w 0x25b40a9835b073e 0x50e385873f0262 0x2f5a0a9ceff0fed 0x2ce41498d290c2e))) (q (q (w 0x13a21adc2d305aa 0x1c2c2a4896d05a6 0xa440a943ff8286 0x50c2a482d307fe) (w 0x55c0af87f68287 0xffe855894682a7 0x13a649f83b51251 0x15264c781a91275)) (q (w 0x2c52385c93d1291 0xc0247fc2730d22 0xcd46b243018642 0x16e5dd805a927b) (w 0x1c5c4d68ecb0049 0x1df42f289b30c1a 0x25bc2c287730f6e 0x260c2848479134a)))) (q (q (q (w 0x9627d89bb0a06 0x17cc2f884fb0e2d 0x1cf460e447981c6 0x14424580ee8a13) (w 0x33ec483405188a6 0x409c3d582c115da 0x298a39ecf550e2f 0x1df64b88aa71002)) (q (w 0x2a459b83f3099d 0x3d4c1f88b5c899f 0x133a400c1370766 0x11cc80e44cf8642) (w 0x12f4678447389be 0x14262848f5492df 0x29ca297cbe30a5d 0x20324d2cfc7056e))) (q (q (w 0x9045dc465b8cb6 0x205e2268816935b 0x3eda4d9c5cd13d5 0x1e7a531cf4d0e1a) (w 0x10148264a738642 0x41342ac8426950b 0x1c344e687ab1ffa 0x156459a8d6a9523)) (q (w 0x2a4e38688a1040a 0x1184309871f0cf1 0x23c472586a109ee 0x25c054885b0bbe) (w 0x173c160891f0122 0x175c5498971154e 0x29f479b44618e1a 0x25c455385cf17a6))))) (q (q (q (q (w 0x2a4e658891e94fb 0x7e407681b905e5 0x8e46ab849301e6 0x2a471b88c10eee) (w 0x375254bc44d0122 0x19ac48f4a998766 0x2ae6813885a8cd7 0x38dc57fc90109b9)) (q (w 0x2432581cee510b6 0x1264581890d9c1a 0x2c0e478891f120e 0x22848268b138e3e) (w 0x27464e889b70bae 0x23b6359849911d9 0x181c11d8a911b49 0x38c4c8866b1646))) (q (q (w 0x18d2548c971154e 0x2c4a230c19508c2 0x230411c8ab90582 0x19ac2ac860708c2) (w 0x2a5c4db8a91209a 0x247c3b588f10efa 0x2a9c45080e31322 0x2e847e3446192e2)) (q (w 0x118231aca7d134a 0x19ac30085d71526 0xf0438389ba88c3 0x20743da8a41075a) (w 0xb0458186810d66 0x23c42ac80e31572 0x27441608ab89377 0x123447889bb10fa)))) (q (q (q (w 0x16bc4508e4b037e 0x25c42eb85cf154e 0x26dc826855901c6 0x369243ec46109f6) (w 0x180c4d68a2f046a 0x1acc5f48453103a 0x38dc39e86810d16 0x247c4ef885b1d06)) (q (w 0x26dc2ac80e312e2 0x1b8a4d6c8f109f6 0x122c24685291376 0x1cf2245c4fb0ed6) (w 0x216c71b85330d16 0x23c427d89b7123e 0x23bc3ec86669377 0x2302333c0e30152))) (q (q (w 0x392c33381410f8e 0x26b47d0848b1376 0x1564071897111e2 0x21f454984fb136e) (w 0x109a0a0d04d08c2 0x23c442d8e370e2e 0x156427d851b0a5a 0x18d2230c91f0d0a)) (q (w 0x181c553877d01ce 0x1a14230866b0c02 0x25c448f904d0282 0x1dac20282fd01c6) (w 0x38e2ef891f121a 0x308438d87090049 0x1fa46da89b70be2 0x27343098dcf16f2))))))))) (q (q (q (q (q (q (q (q (w 0x37fc6b282b10ede 0x29342e18dbf1ad6 0xc3c206840b1142 0x38c4cd89910cc6) (w 0x1dac48f82d50d46 0x36fc37140e783b6 0xccc4db885b0a1a 0x266c4c88f4d066a)) (q (w 0x39c205876b01c6 0x38c4cd82130ed6 0x297a073c76b080e 0x1daa0a0c3b5156e) (w 0x102c3bc4461880e 0x39c048814708c2 0x1dac48f86a312e2 0xc5c2e1879e81cf))) (q (q (w 0x24f46b288a1136e 0x38d41138613081a 0x2f4064885b11e2 0x266c4c88147016e) (w 0x1dac48f82d501c6 0x122e2058a62817b 0x2f431ac4070ed6 0x2f63b580e71182)) (q (w 0x2282073c12911e1 0x269427d840d138e 0x247c3b5840b1e9a 0x1564071899b1322) (w 0x1c92333c0bd0232 0x140c47886a100fe 0x4642ac8ad88cd7 0x19ac48f4717817a)))) (q (q (q (w 0x199c4db80e31336 0x87c38b85f308c2 0x1dac20688a10b86 0x1186071899b1322) (w 0xf1647885e50789 0x38c4cd89b70a06 0x247c72f86668cd7 0x1fcc37246678cd6)) (q (w 0x118410989910ed6 0x23bc33380e31336 0x4642ac84610426 0x2a14071899b017a) (w 0x359430940bd8ed6 0x102c38f8f4d1b6a 0x2a12230c2d5080e 0xc5c23081190ab2))) (q (q (w 0x118605e891f0ed6 0x3f1c4db8bcb0049 0x272454785f309f6 0x2f043d587b30b06) (w 0x102c38e8f4d084e 0x266c48f86630ed6 0x118405e85bd01c6 0x2a3c01285f08ab3)) (q (w 0x963d587b31392 0x2a143b584070ab1 0x162c6fa45598ed6 0x19ae542876a8ccf) (w 0x3c743d98bff1349 0x266c3b58407084e 0x118405e85bd01c6 0x11e2372c91f0cd6))))) (q (q (q (q (w 0x269429a84e515b2 0x101c2ee8edd0686 0x241c30984bf081a 0x266c3b586e51e6e) (w 0x118405e85bd01c6 0x247c342866b0ab2 0x1daa23cc76b0816 0x160c38446e58816)) (q (w 0x38c4cd871d1782 0x2dc423080bd0b7a 0x11e43728349056e 0xd262ac866b083e) (w 0x963d980251599 0x11e44db8349084e 0x38c4cd891f0cc6 0x19ac23080bd0b7a))) (q (q (w 0x9419a89b68693 0x102c20384271e9a 0x266c48f86630ed6 0x118405e85bd01c6) (w 0x961a4866b0ab2 0x3fdc199876d14c5 0x2714478885b0176 0xd2435185590a6e)) (q (w 0x160c012876b123e 0x109c3d98a8f1782 0x38c4cd866b08c2 0x18a223cc0bd0b7a) (w 0x11e44db89f90d0a 0x1ecc54785f309f6 0x266c48f876b084e 0x118405e85bd01c6)))) (q (q (q (w 0x9601283490cd6 0xcbc05ec40714c5 0x1b8a197c76b066a 0x94202904d043e) (w 0x963b580e31336 0x87c071c40d1129 0x178c20690aa8693 0x943868349130e)) (q (w 0x86c07143498ed6 0x35b456f8f7a88c3 0x3d144ef898688f3 0xd24230885108f2) (w 0x94386895d083e 0x1dac54281ff0ed6 0x35943098e348693 0xb5419980bb015a))) (q (q (w 0x13ac3924479828e 0x184c7808b451c6a 0x51c16a86a31aca 0x247c203840b14c6) (w 0x28047c244eb8ed6 0x36d42acc6810e36 0x2574309898b1b82 0x30ea314c2d50d46)) (q (w 0x63469c811513f6 0x32446f8e5d03c6 0x25742df80c11dee 0x273415581470122) (w 0x1ec458d86290f56 0xd24202904d084e 0x13ac18b832f056e 0x101c2058a631bfe)))))) (q (q (q (q (q (w 0x9438686a305aa 0x1372314c76b123e 0x23c4335c50711da 0x1ec45768b1b0c52) (w 0xcbc213898f0f56 0x11e442884eb062e 0x102c53181470122 0xd24202904d080e)) (q (w 0x1dac48f80250e1a 0xd2631a876a865f 0x373c4288329131d 0xd24158904d08f2) (w 0x1c3418b830f080a 0x247c16a86a3004a 0x32425544eb8ed6 0x37047808b45116e))) (q (q (w 0x9ec48d861305ea 0x1c341878ae11aca 0x3e8416a86a3004a 0x247c0a384eb065e) (w 0x2bb433540c98ed6 0x18a63d88b1b0f56 0x2a640c68c531235 0x31c72e88df03c6)) (q (w 0xbf44788aab0182 0x8840a3809109d6 0x1dac48f847910a2 0xcbc7d080250e1a) (w 0x13ac3d58629139a 0x11e442881470122 0xcd44c7876b123e 0x109c012870d0192)))) (q (q (q (w 0x1c3423c88510442 0x3e843b5891f004a 0x2a141a484eb065e 0xe6414c40c18ed6) (w 0x2f7a064c031055a 0x2fcc4c5432f8416 0x11e648d8eb304fe 0x7fc7a28aa9130d)) (q (w 0xcbc2698fa108f2 0x30408c8e5d01aa 0x246c7fe904d0122 0x261a23cc0250e1a) (w 0x7dc2f189bf1b22 0x3b1448f44eb83fe 0x13ac759827f1316 0x3ff4826891b0122))) (q (q (w 0x373c4c784790232 0x4441a482b30576 0x94386891f0182 0x1c0068115021a) (w 0xd441d6837906d6 0x18a63218cb286d7 0x38e411085071316 0x314019885111e2)) (q (w 0x94386891f0162 0x4647fe904d0642 0x207435946358182 0x241c2a985070d02) (w 0x2ac03784eb10a2 0x38bc5568adf05b2 0x257448f83210c6a 0x413404880c10232))))) (q (q (q (q (w 0x1c344c9876b1ffa 0x373c4c74635804a 0xf447d086350cd7 0xd241e982b30576) (w 0xeb4012870d123e 0x1dac1b080c10192 0x3962064c36b0736 0x1e2c14182c905ca)) (q (w 0xc0c02e87350f0a 0x4cc4e689fd03c6 0x2c2c3d5881d026a 0xc845208eb30aa6) (w 0xaec4c98dcf131e 0x198c15183d30566 0xe2c1d688dd12b6 0x3e841a481338416))) (q (q (w 0x9438683ed123e 0x413404880c10232 0xdac1cd876b1ffa 0x122a064c0c91cba) (w 0xde41b580c907a2 0xc846bb40c98ed6 0x1bc4838685131e 0x10348558eb111be)) (q (w 0x464012870d123e 0x3ff482680910182 0x3974064876b06c2 0xb647588262826b) (w 0x4d41b5c36112ba 0x247c012870d0192 0x31ec3d841358ed6 0x1a043428427131e)))) (q (q (q (w 0x21444838461063e 0x237c55680ab00de 0x94386891f0ed6 0x3ff482680c10232) (w 0xd841b581351d62 0x94386891f0ed6 0xe3457541358192 0xecc197436b94f6)) (q (w 0xde609a8d02865f 0x3860c380e10309 0x263c4c983b508f1 0x16fc0708bbb0b4e) (w 0x43408380cb01aa 0xde4003800d022a 0x247c72e832f1f42 0x413404880c112ba))) (q (q (w 0x246c06483511ffa 0x32e012870d026a 0xe4413f8ec51315 0xed421287ab1562) (w 0x413408c891f1326 0x13ac09a891b06a2 0x3047fe8111021a 0x35606580250e1a)) (q (w 0x1604712812908dd 0x43406a85e71866 0x32448f8007022a 0xfdc09a8d030196) (w 0x10341ff40c98ed6 0x94386876b0197 0x13fc25040d59ffa 0x78c0c68a168223))))))) (q (q (q (q (q (q (w 0x4567aa87ab139a 0x4643b5832101aa 0x3ff482680910182 0x122209ace5d0192) (w 0xc5c7cb437980de 0x19dc1608613166e 0xd244d28379120e 0x413404880c10232)) (q (w 0x247c34286971ffa 0x1c3409a898f071b 0x78a06ac0d5004a 0xc8408a41358316) (w 0x214418f8a16822b 0x4640db8e2d09d6 0x38c41a4418b937e 0x62c46f83ad0737))) (q (q (w 0x2447fe904d1b72 0x1a24012870d0182 0x6c40f5891f0192 0x72230c76b01aa) (w 0x17cc2fa84771466 0x2a3c18284df01b6 0x1ecc4fe8aed0e9e 0x7628287ab0f62)) (q (w 0x261c00e84610851 0x23c40b1895b1312 0x285c0d88895018a 0x237c0588851063e) (w 0x247c3448db90316 0x32404880c10232 0x1dac06a8ffd209a 0xe6a230c0250e1a)))) (q (q (q (w 0x2c021cdc76b0362 0x7341f085a50b56 0x11841cd83810692 0x26fc4ae8a1703d6) (w 0x2c4428831f004e 0x2446dc818b11be 0x1dac48f80c90d12 0x464012870d01aa)) (q (w 0x7367fe904d0182 0x13ac10d81b11129 0x237c0588851039a 0x943868db90316) (w 0x3ff482680910182 0x247c06a80c90d12 0x85c071418b8ed6 0x13740d686b281c7))) (q (q (w 0x2c6c06288f10a0e 0x2b7c59783fb15da 0x3d5450b87ab0f62 0x38c1c6898f0642) (w 0x32406a818b1f42 0x1dac0488ffd209a 0x464012870d123e 0xb8c3c640c98182)) (q (w 0x137406c80610962 0x3664d2898e81ab 0x198c06a84fb0a0e 0x23c4040812881ab) (w 0x1d3c03d80d50103 0x1eb43d88aed0ece 0xc7c2138b370f56 0x256c4c4891f07da))))) (q (q (q (q (w 0x76c060811911ba 0xd24151840d112a 0x38c56f8019031a 0x1c34202904d1f42) (w 0x247a03dc76b004a 0x9438681db0102 0x1a14359898e8103 0x137424c89070d02)) (q (w 0x356012870d123e 0x3b430284cd05e5 0x261c11c85e301e6 0x13ec4d2898f0a06) (w 0x2bb458d808101aa 0x247c21387ab0f62 0x38c1fd840d0192 0x114202904d1f42))) (q (q (w 0x2b7c1a4807b10a2 0x1ee3b580250e1a 0xc844c785571e6d 0x13946194081862e) (w 0x269448386131d56 0x3ce48f86851e6e 0x62e75584e31c71 0x25bc22a81e90075)) (q (w 0x378c25584db008a 0x12640c5846b11e2 0x1ad43408641120e 0x2bb403d80c90d66) (w 0x263c3d88b1b0f56 0x464040842701e6 0x3e84071891f0182 0xa3c1fd8405209a)))) (q (q (q (w 0x943868adf0692 0x178c61940458ed6 0x11ac4788503130e 0x94386891f09f6) (w 0x3cc4c78adf008a 0x1c343b5834907f6 0x7a465c4045804a 0x378c2a080f109b6)) (q (w 0x114426184bd11e2 0x325424c87230d42 0x1acc34089070cf2 0x1ec0db840b0192) (w 0x1ec458d87ab15da 0x20421380f3131e 0x38c48f80c10232 0xfec202904d1f42))) (q (q (w 0x114309876b0692 0x261a078c0250e1a 0x378c3d3818b8a06 0x1a8422884bf11e2) (w 0x241c33c8c950e46 0x94386895d123e 0x62a0d6c0c10232 0x1a845e588f11726)) (q (w 0x94386895d123e 0x12ac03f8b1e8317 0x1c6c7c2818b0cfe 0x13ec0d686810d16) (w 0x114309898b01e2 0x1ec458d80f3131e 0x3e84071842700f6 0x20456f81db0192)))))) (q (q (q (q (q (w 0x1dac202904d07f6 0x1c3406081190692 0x362022c91f004a 0x10203dc4fb0a1a) (w 0x12e480e82e90e92 0x263c35986b508fe 0x17d42f985450f3a 0x2c6c3a78a8f00f6)) (q (w 0x214421387b10f66 0x7ec4c38d6d03fe 0x58c6dc8e15137e 0xfec00c8081008a) (w 0x262448f866315be 0x324060811912b6 0x94386840d112a 0xa8c3b58405209a))) (q (q (w 0x36340fe40418692 0x1a2402085e70e1a 0x1dac0648025123e 0x43452e8d028083) (w 0x1041fc80c903fa 0x3eda020c5e70ed6 0x2d6a022c3d1078e 0x175c4c3407b826e)) (q (w 0x35203fc3ff1e8a 0x140c47787d9103a 0x397406081190152 0x3667fe904d0082) (w 0x38e426e84e311e1 0x13ec3098499012e 0x269479b890710a2 0x1c3448f8685216e)))) (q (q (q (w 0x39740608119004a 0x38e15582b70082 0x1282078c0a909c1 0x13fc38087cf00c2) (w 0x3c2079c62101e2 0x38c22a898f0222 0x1744c580d51c72 0x78c3e7827f0582)) (q (w 0x2a43108aeb166e 0x23744ad891f0cc6 0x246c72e80c10232 0xd2415582b7080e) (w 0x2c6c3d58aed139a 0x103485584270f62 0x104012870d0ed6 0x3567fe904d062e))) (q (q (w 0x3e843408a751f09 0xbd41608f370cf2 0x187c13f8a390c26 0x246c72e80c10232) (w 0x27f41a482b70566 0x109c3d88b1b0f56 0x1c343b5840d2156 0x413418b8041004a)) (q (w 0x35447886a11ffa 0x943868a59123e 0x19e2071c0d511e2 0x3e842df8f370ab2) (w 0x9fc51c82f50582 0x38c71c86131316 0x2c6c06a88f10d42 0x109c3d587b113fa))))) (q (q (q (q (w 0x42ac15982b70556 0x1dac18b840d0692 0x30408c895d123e 0x3ff482680411cba) (w 0x356012870d1236 0x278451585a70fc1 0xaa071c6a109ee 0x20341a441118bc2)) (q (w 0x373c4c789a71f42 0x41340208e5d123e 0x46413f80d51ffa 0x94386891b0182) (w 0x16c2d38a3a8317 0x13e427b84a3091a 0x1a84269861f12ba 0xecc1ca405b8222))) (q (q (w 0x10840f24111826e 0x20143a08a2f060a 0xe5c1ca86c70c46 0x34c401541ad84fe) (w 0x7a62d081cd8afe 0x23c405481ad0262 0x19040888fa100b6 0x3974064891f0316)) (q (w 0x9fc7fe904d0082 0x1c3448d80c10232 0x7a47d04111804a 0x39740608131026e) (w 0x94386891b0082 0x38c1f08fb68317 0x16c4288dd9080e 0x79447880970d42)))) (q (q (q (w 0x261c0158f4516e6 0x1c344ae891f0ed6 0x3240608119004a 0x184c7fe80411cba) (w 0x4443d18ac90c3e 0x83c1e6405b8316 0x6b62ef89de81c7 0x38c428895d00b6)) (q (w 0x4443d18ac90316 0x10472e8ffd209a 0x9438680c10232 0x263c3a688f080b7) (w 0x82c4d38b7303d3 0x38c428805b1f42 0x4443d18ac90316 0x41340208e5d123e))) (q (q (w 0x46413f80d51ffa 0x94386891b0182 0x2dcc52081e880b7 0x4647b28851123e) (w 0x41340208e5d0182 0x32c012870d1ffa 0x1e8c5588ac90f56 0x354020876b072a)) (q (w 0xed4060811904fe 0x1c3448d8ffd209a 0x6b44c340cb804a 0x83c7a280e390a2) (w 0x2abc1f4411192ba 0x19aa0c5c31f012e 0x34a0f4c6410c86 0x1a147e385250a3e)))))))) (q (q (q (q (w 0x12dc80741eb8d2e 0x3acc65985890b0a 0x263c1908c8716aa 0x2624698898703d6) (w 0x214409888dd12b6 0x7a413f83b50316 0x32c09b8fa10222 0x187c309805b1326)) (q (w 0x39740608119123e 0x246c7fe904d0082 0x16e06a80250e1a 0x28c3b9811b1045) (w 0x225480e8a230b96 0x1eac206847f139a 0x256c4c48a411966 0x32e2a2832111ba))) (q (q (w 0x3e844c98cf70179 0x102c06583b3076a 0x397406081190ed6 0x3ff40208f45209a) (w 0x2f62c180250e1a 0x17cc3f987b51ea9 0x464826898b017a 0x3ff40208f450182)) (q (w 0x13da05ec0250e1a 0x13ec28188f11e3e 0x16c4c5869f0192 0x32e012870d123e) (w 0x3d1406580bd0d6d 0x3ff482683210082 0x246c02d80c10232 0x2f8205ec0250e1a)))) (w 0x1c844c986db06d6 0x17fc0df85fd142a 0x214404b8aa509ee 0x65c95d13be))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(14,3579405733429425312275255603168833065829146638),(16,100957333674368742474727496),(18,1982578),(21,123160269013145),(31,16309264590),(32,1982623),(34,833266547921461338),(37,65289410570967669760229511),(40,4401807832231444413006250855481484),(41,114910240563337),(42,711654512695713825),(45,133054196007015),(47,58639654561377445085495434),(49,8265145753304180457519),(51,6494024117452704669832),(52,299615645461932318730632953888),(56,74962256289212361784475745),(60,31131869222130632009891854),(61,279794095952431733781381242905),(62,85837127803393394184757267),(63,995401081369083937),(64,599234009678680555395849003055),(66,869295344000442415),(82,1121529912845082802),(83,9150593953745940783137),(87,8670969628123867521163),(94,1089979973689548897),(96,1982639),(100,1982607),(101,97919373751012416754311783528701353507827327670876443698503352351),(104,927837191354318991),(105,8781713157805590560972),(106,16241836209),(107,1040455773703315625),(108,73146284488630215826079776),(110,100617462104214),(112,65288783350142316842197135),(113,873782446792589328),(114,1080969473349263407),(115,133056679362638),(120,12322780866295170981919),(121,20741591632326512252636050021638707652823126771419338772840479),(123,1597626),(124,16617236399593237087901235419493253126),(128,282270278373146871828672757766),(129,534854176828936409132123234440),(136,58034269201729717977489439),(137,73148498588871348504903814),(138,463043376060961994285355622414),(140,1425454),(142,8264961087019841667105),(143,614085967153812388722798428310),(148,15772401871),(153,2620589400188388215805592534115291402210582542),(154,34154552692529633180205070),(159,702645114417979425),(160,36572404367797585294180384),(161,1080966727188471920),(163,1058448728514699406),(169,1080964526017429616),(178,8855446047466539458593),(179,136354341593271),(180,8264843959342521901081),(181,255039526444008785631066185753),(184,127008089825415),(185,29319698112917294823981078),(186,552177781629452632989154664463),(197,19647110815764054913835025),(199,4929214851785857893864218459160710),(200,15704719384),(201,16376553667),(203,557129540864162369318439886881),(204,1121529913046163639),(205,1042418959786412277015595376687),(206,128658296324187),(207,711654509138894875),(209,1008911880251736097),(213,1825580289944514897476308764278790),(214,123708078497937),(222,102265185861787),(223,1013426478418354370),(226,9187573055922724569288),(227,73450914551757489147560074),(228,34154552692529633180205078),(229,1013431975909277856),(230,972886382841372822),(233,7674638254518985408648),(235,4868288394206855342356702957879318),(239,299605367821352953635194265625),(244,8670762414705407221850),(247,1044957173837734071),(276,74961887318280648151580769),(287,1022423230030520473),(302,1085492319867273425),(304,873790146729820294),(305,873792345753075846),(306,873796743799586950),(307,124804368777350),(309,12886425664),(310,873791246241448070),(311,873793445264703622),(312,873797843311214726),(316,107214464712872),(320,128652524871696),(321,10847144912192706764806),(330,127008761045127),(332,819750800968704134),(333,1035927981531660455),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981531652230),(338,9187573055922724602068),(339,569519520206555583657253429382),(340,1085490119501545617),(353,1058442681200550027),(355,136901479940249),(356,10994736881380184383498),(365,837765199746654346),(366,1053937981860438154),(367,1053944578930204810),(371,299615645240548864700216434720),(373,4888650045274046758087782221439120),(375,71939831077705953421156518),(381,72846082666534654858248352),(383,8892402629445894619309),(384,11142342363015744405542),(388,584378731125893080478945517743),(389,122057670385835),(397,1121529912375287977),(402,279805883901640785041268457489),(403,34155991682691367767949329),(405,58640023505268317957251218),(407,2398324455051618361358),(411,136905574064312),(413,7121262966551994310710),(415,11843318655411645177888),(418,1121529909959033000),(420,1982632),(421,71939572589096243238879400),(422,1080969475564880016),(423,136903694032953),(425,75264598474128854068117673),(428,11289920815357093109778),(429,73449143452635238231269527),(436,837769598330101906),(438,106115153797167),(439,594269252609454745176567570470),(442,864741160529420315),(443,29319845686869884500394006),(444,14027415695),(464,8781650092566125043851),(467,74961887318280646809296993),(471,596759038619039029267589882026),(472,864776896872423488),(475,932347937874485393),(477,44131105699797611298676765),(478,10552375365456609140758),(479,58035339135439730027274273),(481,10551893412126692392977),(482,1982542),(492,96723215973969593341706272),(493,50474424068028620913950734),(495,15704965174),(499,1116998273120780440),(500,11806208971939372072977),(506,8966158054153451397289),(511,864778000343449633),(519,111225640025575109828288529),(534,100953497265011768407810062),(545,132506923507913),(546,12483428368),(556,864778000343957537),(557,8670969628123868012742),(558,1468229558448218118),(567,1035941177416278150),(568,66496823744058005491163275),(569,555396320112276741453518686258121924648974),(570,891425031574052344718489354278),(576,1080987069898670224),(578,7416487435122425118868),(586,864776896872398881),(589,195611453197918226425913270297),(592,12175328519691929477130),(596,128656686547147),(597,113263389532298),(598,128656552321162),(601,75264192533143952200892568),(604,32947139713123221101887532),(605,15033172027),(608,614091105900292574227858055366),(613,557140119702958263322039992456),(615,34155069282443334821085215),(618,34155069282436736744677402),(619,8633941003392942563361),(620,1121515066753458342),(627,1008889889078911009),(628,9150449853946866901047),(630,999886538719502478),(632,936862535504150670),(633,1085495067505451184),(638,12986944727088460570656),(640,71939720181063231424790694),(644,34156139337725794375295008),(645,864776900026572833),(649,9150593986187239162008),(651,132505044336841),(652,124806851911818),(655,1085497266461343889),(659,454634856505781752285016908601761049657410),(661,12322785372643577421855),(663,4868328015543697124120356732862621),(666,1008923428546789520),(667,12987016787981905813536),(670,122060086124691),(673,4928925146612734607070016156516384),(675,594281949282282987292875030607),(676,1080966172666748955),(677,69521425910052044816957587),(679,1094507216642728117),(681,1072111387911702669827462397966),(682,65289853522512868277403784),(686,10588940058398791647246),(688,134702188167317),(711,8929264569304701395113),(721,9187573055923462873301),(723,1121515617918664857),(724,1695919),(727,121510599205058),(730,8634098644228005576842),(735,1090000316333138090),(740,71937986182618902122774670),(742,9150422813660022513722),(744,75263934301253165546471581),(746,75263934305757314929655965),(749,1932097572362125344),(758,14508844018487257410486289),(759,195611453197918226425913270294),(763,75263934310268061382795433),(764,134156593627341),(765,999900284628238495),(774,194621209395299),(776,68613440138143526198296711),(777,16242229475),(778,123157785346139),(779,15705358563),(781,8302034738949739716753),(782,279803768576604364068803043350),(788,299615645461855742692017176608),(789,132507124760749),(790,16617317571321613030285861654378921990),(803,10551947467966604615705),(805,1085494517279621265),(809,554664238849610735929219137632),(812,96722330575292252459302944),(813,136902687924377),(815,74962293209714411527602344),(816,74962256325246109491724454),(818,1441187618577711129),(819,36574286124867378299011097),(820,8154420235271450837128),(823,1085491220019953824),(833,8781492450084345192587),(836,1058448728715944075),(842,1099010266179010764),(866,222109201236019),(878,13872496542212319518776),(879,12282405030),(885,55616491349509745386070151),(888,1117025764669923533),(896,279798327561762288056119066655),(901,8265006119717513207839),(908,8302034735101583270038),(915,14351864145614343323654),(916,1116998270905163831),(917,14499438098204019736582),(918,297135835857880420980431011864),(919,14647012050793696149510),(920,512565815771121345115649622159),(921,2312442300355490579888528234397714),(922,14942159955973048975366),(923,15089733908562725388294),(924,554655172754509353296666558495),(925,3449143),(926,329432548171990143139249598488007206379534),(927,842273747041968275),(928,3547439),(929,157784281120800),(930,589330189051575189372006416522),(931,614087780911395617997314596928),(933,15033909344),(935,3481873),(936,8670974130622171545768),(937,2564866122406528203164744232391660862410317849),(938,3318037),(939,10293733599277256081474),(940,1008911879848984609),(942,74962293205220158084759721),(943,3514649),(944,3547417),(945,1292558934397468686),(946,69521425955102886645530818),(947,3416349),(948,72846451614922529348010153),(949,1982650),(950,16711876789),(953,14315123807345938333762),(954,936843840987472008),(955,8302034751047320461457),(956,71938244414515186939265166),(957,864793393640513569),(959,16643981371),(960,3186983),(963,1116998272919207993),(967,166580374143008),(969,3481903),(971,34155991687194967395319822),(973,19646815667855576958943249),(974,16175161566),(978,3547447),(979,68010268698600097392615569),(980,80273610948675),(986,3547457),(987,3187015),(988,8929224049554183823561),(989,3252579),(990,14647165200672710262850),(991,3252585),(992,1085498367919128681),(993,1013431976714764369),(994,14942313105852063088706),(996,1013431976445862045),(997,3187019),(1000,100953275647418391828496463),(1002,1099008066551611586),(1003,3514703),(1005,999905230819901593),(1006,28110882973792946496987150),(1007,3383643),(1009,127007485771918),(1010,8892344075504450027680),(1011,711649014735487006),(1015,8781713157805590585550),(1016,128653061742616),(1018,132506990436458),(1019,1080944184179867760),(1022,601711705175361346056406712498),(1023,2941263),(1024,19647221532257294190108697),(1027,702641815480746012),(1028,34155991682700714220716049),(1029,24181431311140196295327761),(1031,34231515393912578560979619022712987680),(1032,1099007516795838658),(1035,122059280818311),(1036,1053922586415644778),(1037,102816418259112),(1039,136905507045582),(1040,1013428676434583697),(1043,1094498417932353582),(1044,3579064710499651502097),(1048,7464483870335431241857682461565031),(1049,292764214429433881),(1050,67103352927907751042203800),(1051,34156139369260888915304480),(1052,1085491220020134095),(1056,126455515504777),(1057,136903761952962),(1073,684627416971264024),(1089,15704653840),(1090,75263860392666485421891753),(1091,53199119357155448965939336),(1100,1950094375933706257),(1107,98968060395688),(1108,34155991687204313848209440),(1122,133055806841033),(1123,999887088878010507),(1124,708176662587380121594640662619),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1130,121510599155912),(1131,9150512907648506642489),(1133,927821796849270862),(1135,80273610948698),(1136,1008886590141939808),(1137,13577312604387119996945),(1139,8633918497494601515146),(1141,16309174453),(1143,238048629882912),(1144,16242032718),(1145,4169450593402942259232),(1147,184172560121888),(1150,1085496715900305582),(1151,9150670558927454077101),(1152,1508741612518481937),(1153,1071975472530317447),(1154,8892344075502973329561),(1156,16644522104),(1157,6288141257870824840332470433357874),(1159,614091106047866521319976272066),(1167,1982698),(1169,19647110820264355939172366),(1180,66496823744058005826723980),(1189,11843165505532765397014),(1193,16712007861),(1200,810742502202245148),(1213,1080969475833340078),(1234,132506923434153),(1235,34154552728566677006180377),(1236,1013423728632258713),(1239,9150620988537844391975),(1241,7140022254965532469084536254709792),(1246,8264925050529462878257),(1248,16309199026),(1249,12322934001327489499206),(1250,12987016787981905428497),(1252,3383655),(1253,74961665957367710313808022),(1254,3383583),(1255,2629919),(1257,8707921672963121168558),(1258,1364647868610920486),(1259,9150621011627119288416),(1260,9150621011629736509529),(1261,69518842983037269615321177),(1262,2398292928205697630240),(1263,1013431974969417873),(1264,8670969627573977489550),(1265,8670969627573977735313),(1266,9150427321111833264248),(1267,1950094376537817120),(1268,2941215),(1269,12987016787981637378080),(1270,3449209),(1271,1445722007819452472),(1272,1445722008624889912),(1273,4888650045273050160979254972973088),(1274,500915750973232424705161973518060919259202),(1275,9150593986187708997784),(1277,119310703411353),(1278,3383599),(1279,1916995),(1281,299615645461932312132019552281),(1282,36574286124865180886564896),(1283,12550733963),(1284,1085496717712441545),(1285,8781587041620981964945),(1286,279803768724178316658479456278),(1287,3088695),(1288,1013423728632537241),(1289,36573843430029008950460454),(1291,463043377573595008880301309966),(1292,9003105606937009897652),(1293,1914087023150120998),(1294,824256599686439062),(1295,130857723322563),(1296,74962256325246109491986630),(1297,8296213649545309759541139105619982),(1298,1121523315305275561),(1299,1071976022487457934),(1300,4464634540573453647904),(1301,954878033860771985),(1302,133605830647955),(1303,3547423),(1304,230284353321311817703318831118),(1306,72846488539935873487470737),(1307,1058448728514674830),(1308,11142297321521979711530),(1310,8966203116540420317386),(1311,911196412064140109638250856502),(1312,11806425149669892284448),(1313,1080949679992873053),(1314,14206428078128464511811598),(1315,133605831188693),(1316,1523819),(1317,931005871429744064899861381174),(1318,6899893026069574566044),(1319,747786513489713412628992614414),(1320,747786512751789650465547075598),(1321,1008911880251637793),(1322,1020099166546597742856454406176),(1323,8965991420966902775942),(1325,71939388301816535211712654),(1326,100615985512590),(1327,11437526296992653131814),(1328,122059818082454),(1329,133052987965608),(1330,8892366588004559020166),(1331,1062978716488294539),(1332,8191268687422998847627),(1333,226503757856800),(1334,10551974489564368805902),(1335,1121529913650462902),(1336,8855270421928506237040),(1337,34155733486838174628306976),(1339,136905506832562),(1340,1085498367852429514),(1341,2398292919958622093326),(1343,8855279414832968810608),(1344,136903694672053),(1345,1085491219751624864),(1347,87971601784974),(1348,1013397337601638536),(1349,7416311780993062305928),(1350,9187573050975391776947),(1351,3514721),(1354,3481935),(1356,19647073926776208520060942),(1357,1396214294466838550),(1358,707150362641645626),(1359,1013428677307285664),(1360,127007553347786),(1361,1013431976714305689),(1362,1013423728632266905),(1363,123709890822338),(1368,3383607),(1369,36574286156372784414244886),(1370,1445722008624758840),(1373,1292563332980850710),(1374,279798327561762279809043578897),(1375,3023135),(1376,2547999),(1377,8486344547653704114310),(1378,1040432131183337622),(1379,15503966383),(1380,3514655),(1381,9150593972441799458873),(1383,8191286716664982528139),(1384,136905506881720),(1385,1949921),(1386,8965959893569145757830),(1387,1589797059895279630),(1389,7084265876919165763648),(1390,8191178609932020826246),(1391,842260551895662682),(1392,8670811988390934077609),(1393,14899765398),(1394,1062978718233223343),(1395,136905506963634),(1396,1094504467595583658),(1397,2398292928205429145614),(1398,3383631),(1399,34155733468823776722681870),(1400,8781650092566125289614),(1401,136905507012824),(1402,2744607),(1403,34155991763778151293124625),(1404,1058470172212813997),(1405,1085494517078286505),(1406,1917114),(1407,198094285301009116185078407182),(1408,74962330098708305973674178),(1410,8781492448434473517195),(1411,130857387450534),(1412,13208413754460270542886),(1413,19647110820264355939139598),(1414,1121528814138753193),(1415,116560246309013),(1416,1008892084880662555),(1418,74962293218737005958398120),(1419,842274297670213779),(1421,3481969),(1422,130857655943341),(1425,8302034751047320739985),(1426,122060287795350),(1427,1035927975893524519),(1428,65289669010057027776749704),(1430,31132238179530654429216782),(1432,13872496542762679066649),(1433,455616342022563348727372857480),(1435,2398292928205697581070),(1436,1094477526137757862),(1437,1085484072456282306),(1438,13208332681418425950255),(1439,932333094467453063),(1440,8006792252681929171110),(1441,105565666148380),(1442,1071985919098216587),(1447,3579082731498452017169),(1448,36574286156395326617550880),(1450,299615645646426766220542205984),(1451,134156593750236),(1452,7084261359569871495198),(1454,2398328961401299927062),(1455,8264852992934283698191),(1456,130853629173902),(1459,1013416029702013078),(1460,69823657410004893865951366),(1461,7416487435123968778406),(1462,871584749913088801011032358944),(1463,1080959577744744497),(1465,10551893420373096783894),(1466,999917878425231510),(1467,123708951306390),(1468,3449191),(1469,73450729886136376067539078),(1470,127007486197902),(1471,8781650093663489179783),(1473,999920627405693078),(1474,824246703410528401),(1475,1094496769738530963),(1476,8486322008206566809616),(1477,1013431976244854934),(1478,74962293218737005958660296),(1479,123709622419650),(1480,1071970520835145863),(1482,1116998273120706712),(1483,716156463526002742),(1486,8486326530506415587462),(1487,8818557095910674391200),(1489,1072180897788982561040507330582),(1490,102266796662930),(1491,16040878255),(1492,8302034747196278227089),(1493,1085491219483205826),(1494,8191075032088930558091),(1495,1042418959786412277015595376678),(1496,1094477526070509718),(1497,1013416029701955726),(1498,1094477526070542490),(1499,869290946692645017),(1500,1013431976714641568),(1501,1085496717376848066),(1502,41210956519377061459335808205452755094),(1503,1013397337668722827),(1505,15704997946),(1506,136905573867689),(1508,8966176068551893532811),(1509,136905573990569),(1511,16107044923),(1515,1094498968359362743),(1516,8302034753246612430993),(1519,16926990841650492131713038),(1520,4464634531777360625696),(1524,1013429226861772953),(1525,29319698112917294823981070),(1527,8781690607368437637255),(1528,711654513233231905),(1530,1071985919098740941),(1532,1099011914909311159),(1534,1035925232752582790),(1536,100616656593031),(1537,1121523315976691881),(1538,4929214864178786508055403566620806),(1539,98967926169768),(1540,13577312604388730871887),(1541,2398328948755641090070),(1542,194068164837408),(1543,1085494518957400233),(1544,8191349783005637443719),(1545,122059885166681),(1546,12987052816778052313120),(1547,3579082724901046706193),(1548,549710667111534226756569497735),(1549,1121523865061089449),(1550,111225344855148633803726895),(1551,12987052816778924392473),(1553,1067482318531788994),(1554,1085468127255675049),(1555,8486331036855090659496),(1556,1067476821644869837),(1557,13208413754460270772294),(1558,824256049930616982),(1561,15772475614),(1563,136905506963666),(1564,136905507045596),(1565,127008090243279),(1566,810742502202146832),(1567,9187573055373639614631),(1569,614085967522756282893936935095),(1570,74962293218733705947357384),(1571,133604958249113),(1573,15938405764483546472462),(1574,871610736541923756916582121486),(1575,544988887400325145),(1578,8966198612391372693708),(1579,133606502310101),(1580,1076448282543308939),(1581,614091105937186056877718962370),(1583,554655475059841308543908249744),(1584,10551893412126692425745),(1586,123160135016604),(1587,96718234826095207838384153),(1588,133605831123122),(1589,24181431311140196295327758),(1590,23879015370781403396653070),(1591,16175128798),(1592,1053969321230467279),(1593,71939720343210412343918790),(1594,127008828539079),(1595,1589806406348177440),(1596,1022417731398590602),(1598,4503239689706928515274841466798220),(1599,1013431975707648145),(1600,1053937981860438159),(1601,15503966415),(1602,16175128801),(1603,299615645461891771489036132384),(1605,8892402627796627038377),(1608,102265051635847),(1609,13208765039629923311714),(1611,10469466140),(1612,8486331036855090684078),(1616,128105185681579),(1617,1094477525197996179),(1618,123709823844512),(1621,999887088877969543),(1622,123705729687694),(1624,15772426447),(1625,34155991687204313848217632),(1627,123709823844560),(1629,122059884716167),(1630,123709823778976),(1631,8781713157805590683853),(1634,1949903),(1635,71939277558301698507194507),(1636,1949855),(1637,118761349963929),(1638,121509458231453),(1639,74962256325246109492125894),(1640,132506655146185),(1643,1008908581582118970),(1645,132506923376816),(1647,8191075032088930623630),(1648,1040453574210011271),(1649,1094504467595583690),(1650,133605830910133),(1651,16309305557),(1652,279803768576604378913216659487),(1653,999917877821104281),(1654,133605830860978),(1655,122055857741895),(1660,13577348635934461657136),(1662,1071983720075436198),(1663,1094493470600011923),(1666,8929066404872709161106),(1667,102815008792729),(1668,7969714102104837218440),(1669,58035339139943329654644769),(1670,8302034746649475563680),(1671,1013431976714698953),(1673,1085489570551292105),(1674,1008893188151312417),(1675,1121528809910419486),(1676,614073271218444040752331014158),(1677,123709890961602),(1678,1085484072456175761),(1680,34155991763778153507848224),(1681,8191178615430451503246),(1682,1925327),(1683,7626800096939443895885715120914528),(1684,116009685147786),(1685,8191196629279070863495),(1686,128655075008566),(1687,6715331001493094449206),(1688,123708346933398),(1689,1116992773347090489),(1690,6715299456500600873014),(1692,1058448728716075162),(1693,1094503917571096746),(1697,123615100291544634567647238),(1698,8523238035800989048982),(1699,122407096840658888262115334),(1700,1013431425616593053),(1701,68010268680583500262817949),(1702,819754099772031030),(1703,1121523314097250473),(1704,8781695141206178521257),(1705,37222278560231238344995998789048336520),(1706,8781695141208057569449),(1707,1013412731167154318),(1709,931005871798895159290219675704),(1710,869291496448450713),(1711,106114214731921),(1713,869295894964723857),(1714,1040428282691272873),(1716,869296444452053046),(1717,10551947455322220896270),(1718,999886538719502471),(1719,842272097640358027),(1720,1008893188419747873),(1721,936862535503716487),(1722,1071971074416189575),(1724,8191327255111224582282),(1725,86441110935733452277014553),(1726,711652310518341665),(1727,873796744672108682),(1728,8966135548799832473746),(1729,1121496924475826326),(1730,8486502188486216564870),(1732,1040432681274695830),(1733,71938244391981243870298246),(1735,71939609680754869359984774),(1737,133605830877331),(1738,1008928376214077536),(1739,71939609680756518627426438),(1740,15235293352),(1741,11142297321521979711502),(1742,102815075917971),(1743,5866749245605387747352),(1744,127008761307302),(1745,1040448075846967490),(1748,8855274904080005603375),(1750,1445686270402904102),(1752,8855148809893817745441),(1753,1085489568872742976),(1755,557140121215843507535409840285),(1757,1860017436120891414),(1760,1071985919098724522),(1761,136903762010316),(1762,711647911263723535),(1763,927828394320977935),(1764,13577312602188029493265),(1765,8486511180284925698087),(1767,132506923630768),(1769,9150512881256066572303),(1771,129207784300717),(1772,1071985919098577069),(1774,5801363412875189371982506428325920),(1775,1094503917571219657),(1776,7600923336362504347663),(1777,927820694115704847),(1779,8781460923787441963176),(1780,87971601793174),(1781,810742502202261534),(1783,7084337941660231131200),(1784,1085464278964977830),(1787,7084391984856363483200),(1788,1116998273120755879),(1789,118760544657558),(1790,8966189605742276296870),(1791,1071958427885191337),(1792,100617260753031),(1794,16376365229),(1795,1085496717980680366),(1796,1117025214175502509),(1797,837701418608730139),(1798,15772401839),(1799,833262149740863630),(1800,1080977169931051089),(1801,8264857502583775559738),(1803,9003105614084372316335),(1804,102266662387880),(1805,1116976276981891161),(1806,36574175471427282584936465),(1807,1085494518353567920),(1808,8264979100320718872634),(1809,15827815375333176762400),(1811,827014676003959742973000204302),(1812,999887088878067859),(1813,73450730043775005798588550),(1814,8191196629278802469009),(1815,614076899472173896322188918918),(1817,16712081601),(1818,8670987641421523443850),(1822,16175194339),(1823,842273746303697030),(1824,55617118610871343442477204),(1825,87971601793166),(1826,56523185741243413871771672),(1828,8781442908838773792903),(1829,1013426478418247825),(1831,1004399485672153223),(1832,67404772608979124358602918),(1833,1013431425616298014),(1835,13577348635934797389872),(1837,8892402629997260775591),(1838,16241639454),(1839,132506923532469),(1841,15704768542),(1842,87421308977176),(1843,91282754745880577390796838),(1844,12483543070),(1845,596758131592601412965684822160),(1846,132507057242142),(1848,1094503917570736158),(1849,133605830877365),(1850,72846082666534655126831298),(1851,9187577559522351980738),(1852,1121502422369714342),(1853,133605830836371),(1854,5829855740962542395422),(1855,1040432681274704047),(1856,134704335896755),(1858,75263823598263028034232470),(1861,1071953480082833547),(1862,8929061902373466046630),(1863,972894628171948181),(1864,941344690761965702),(1865,7969822195093433688199),(1867,1058472916629209118),(1868,1071984816164249742),(1869,6863008500583537827867),(1871,70730536080009972552138919),(1872,8855364996965891448886),(1873,7600878300365559554063),(1874,75264635295540715751743671),(1875,1071953480082636839),(1876,1085491220019667089),(1878,8302034753247350349977),(1880,101167351849095),(1881,34154552733070276633559054),(1882,75264635363083714307678375),(1883,1121529913046139031),(1884,75264635363083714307678358),(1885,7084252339176946802713),(1888,9150666055327894225091),(1889,71939794188743396533059756),(1891,9003105614086855344295),(1892,8265069165717538734161),(1895,837755296490446875),(1896,8929061902373466005673),(1897,711654513434615946),(1898,16175055023),(1899,101167352135833),(1900,1013431426757443741),(1902,124806650757288),(1903,842273747646120104),(1904,98967590600871),(1905,810742502202335366),(1907,13872496542763753201720),(1909,1085496716705767594),(1910,6789226075724801294471),(1913,1094477526137757831),(1914,6899911046515666509959),(1916,1094498966681591986),(1917,8634121186415935275143),(1918,74055672636498179599646886),(1919,102816686727315),(1921,1094501717541298383),(1923,8523238036351483216022),(1925,1022418831984132266),(1927,1121521114201645228),(1929,8228072111824878878862),(1930,2398328957552807952398),(1931,810742502202212376),(1932,1053941280395296874),(1933,824254950418882710),(1934,98967590625448),(1936,927840490828922958),(1937,8486430115490425069607),(1938,16644915320),(1939,85765866643483),(1940,10552240204141474078734),(1941,1035937327380496551),(1942,999886538987937931),(1943,136905507012792),(1945,1121515066954801321),(1946,14899937475),(1947,132506923581610),(1948,8264843986837359870045),(1949,8486367051903113371681),(1950,1008905284121591904),(1951,1089973376754573478),(1953,69518842685763405895426071),(1954,864777996384026657),(1955,66498483964537087903039633),(1956,55617266144289887205113992),(1957,292759816382890001),(1962,1441214007527989280),(1963,1441187618577702937),(1964,873792346222944394),(1965,123160268374094),(1966,8265069139324829949967),(1967,23878056036510077672480790),(1968,133055940870240),(1969,15705358438),(1970,2398328957001978265617),(1971,1917121),(1972,1099011913835569335),(1973,1076485117055426698),(1974,1116988926331912283),(1976,1013416029702013070),(1977,1441218407722131481),(1978,4929214851785857893864218459160721),(1979,1040432681274515591),(1980,747804643539490373091471999016),(1982,106113543643278),(1983,8855473083357954695207),(1984,1121530462734844057),(1985,1071985917823656106),(1987,1013428677307007121),(1988,68010268680575800996765841),(1990,13577312602188029632529),(1991,1071953480082833423),(1992,4827792911429812183138106617438374),(1994,8302012229201295851673),(1995,1085496718316142761),(1996,12483493912),(1998,1292586423731814425),(1999,68010268698602297624223938),(2000,16241590296),(2001,616568194572596504687400919185),(2002,132506923532405),(2003,8302034753245873905809),(2004,299615645461932311582263738393),(2006,596758433233548811791408177292),(2007,1116976276981882939),(2008,12483739702),(2009,8228198217561643622548),(2011,98967590600794),(2012,128657894359136),(2014,1121529913650503862),(2015,1360184397399375886),(2016,122406174417886809864421391),(2017,828762948831117480),(2018,1085497268340654256),(2019,132506923434160),(2024,864793394580627612),(2025,1094503917570941109),(2026,8892402629994106716329),(2027,7600896314764337471503),(2028,86441553765684210439553055),(2030,16175161569),(2031,75263934305763912670789792),(2032,11142189240628413808657),(2033,1441218405574565920),(2034,6899906541266771706006),(2035,51683312953622706023219214),(2036,14508844000472858901004305),(2037,9187573052623585460403),(2038,711654513232846881),(2039,8929093428670369226921),(2040,299615645646426783814875996192),(2042,1002758937318736161087940681743),(2043,8781492448434943303822),(2045,8781474434036165386382),(2046,1982657),(2047,136903694655641),(2048,9150512885652569923662),(2049,9187573042176144588972),(2050,73449143448127239416414347),(2051,7158165463545855164550),(2052,299615645461891771488432029721),(2056,128652659474566),(2058,105564726624314),(2062,123314123386407213708361757),(2065,8707921671310967931048),(2066,15705161806),(2067,2914878323463230324753),(2068,132506923171921),(2069,9150404794861318774800),(2070,96723215973965195295186976),(2071,53198639728292136364368008),(2072,131957100331120),(2073,15705309280),(2075,1080949679992332315),(2076,34155991687204313848086545),(2077,279803768724178326555694850080),(2078,73451099032710124838445250),(2080,15436562534),(2081,8965959893569615552647),(2082,16108044400),(2084,15705047104),(2086,16241918016),(2087,15704752156),(2089,13825949774),(2094,8302034751597546324128),(2096,864778000075071521),(2097,106114953142440),(2098,708163969013848060646545154070),(2099,1013431426086396098),(2102,16107651184),(2103,702645114417717281),(2104,7084387477404552478753),(2105,702640711069343769),(2106,44131105699797613446176793),(2108,7084373966058666639424),(2111,102264380407942),(2115,8302034753247350628511),(2117,55616380669045303061651592),(2118,1013423729303634080),(2119,999917878626623689),(2120,133603750527158),(2121,1121520017173348512),(2124,534854175943384603354314457224),(2125,8892402629447102611660),(2128,122060287369351),(2133,711654509071835169),(2136,878307482668359705),(2137,4929105909737559610537468450955402),(2139,1085466478122246234),(2140,74962293205222907937661128),(2143,589330793994077818007768629386),(2145,15772401710),(2146,136901480038553),(2147,1441253592094220313),(2148,1080977166776877137),(2151,8966135548799832473751),(2155,8855364983771751915550),(2158,45639864568776264666841119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1904065873d11e1 0x207435986b50d02 0x277c428809711de 0x10472e80c912ba) (w 0x4134190891f0d3e 0x262c06081191ffa 0x2f44c3891b00b6 0x23c2065c0250e1a)) (q (w 0x3d94054885114b6 0x3e8409b83b31532 0x397406485df0196 0x262c34f891b0082) (w 0x4134190891f00b6 0x261c06081191ffa 0x32e012870d017a 0x32447885df09ed))) (q (q (w 0x21440d68fa08193 0x32405485071532 0x39744ae80cb09f6 0xc8448f869f0082) (w 0x30408c8ffd209a 0x261c48d805b1316 0x32e012870d017a 0x397410581111f41)) (q (w 0x1c347fe904d0082 0x1474064411b804a 0x25c054885111e2 0x30408c80250e1a) (w 0x3d2a064c0411cba 0x277c2bf88510262 0x177c0648a991f42 0x261c08d80cb0b06)))) (q (q (q (w 0x4644ae8321017a 0x41340208e5d0182 0x262c34f891b1ffa 0x247c012870d00b6) (w 0x263c7cb8348817b 0x247c02d898b017a 0x16e06a80250e1a 0x184c3f784e30ced)) (q (w 0x1a147e383491f2e 0x16c06a891f0d2e 0x1bb41f08708817b 0x19044c985a708a6) (w 0x23c43128b090b7e 0x1eac05482c11392 0x42ac7aa8aeb13ba 0x247c3b5840d0692))) (q (q (w 0xc8402d845512ba 0x46413f89a71f42 0x263c0208e5d0182 0x246c7fe904d017a) (w 0x1c344c580250e1a 0x102c7db40c9804a 0x201408889e68197 0x16c22a83b51612)) (q (w 0x9fc4d38fa10642 0x10472e80c10232 0x3ff482680bd131e 0x356012870d1236) (w 0x3ffc065865b0191 0x269c7d0876b0b42 0x3974060811904fe 0x413405e898f0082))))) (q (q (q (q (w 0x3544c9891b1ffa 0x326012870d1316 0x1eac57680f30a55 0x23c206ac3210852) (w 0x198c06a80f388ce 0x397446e895b123e 0x263c02d84550082 0x4134012870d017a)) (q (w 0x32406081191ffa 0x140c28380e281ab 0x257447787d90a56 0x16c22a80411cba) (w 0x46405e898f0642 0x3541d98fa10182 0x246c7fe904d0236 0x32407980250e1a))) (q (q (w 0x207435a405b80b6 0xc8428180bd91de 0x4a44c788f10193 0x261c0158f450f3a) (w 0x464012870d123e 0x3ff482680410182 0xf542d087070c82 0x2be481140d580b6)) (q (w 0x277c1248fa30bee 0x1ac46e4868110a2 0x257419088ef103a 0x2c346ec902281c7) (w 0x2a0434b86850f3a 0x1fc7d1885081e7 0x1fe4ae81ff041e 0x2894088c40b1dbd)))) (q (q (q (w 0x2a0407181150c26 0x23c405487070c82 0x4643b5891f1962 0x1c1406a807f0182) (w 0x413402d83d50b42 0x1c340208e5d1ffa 0x184c079407f804a 0x1c1c03f898f0c92)) (q (w 0x247c3b583d50b42 0x1fe02d80250e1a 0x2a404090ab14f5 0x298c47882d9081a) (w 0x101c0988cb111be 0x351458b802b1eee 0x30408c861318de 0x3ff482680411cba))) (q (q (w 0x16c3b5840b008a 0x35648f80250e1a 0x35402d8c0f0691 0x146c12482ea81c7) (w 0x1a5c378909b1506 0xfdc77640f38d0a 0x5343b5805b0692 0x3044c3802b074e)) (q (w 0x1fc20580451326 0x3cdc012870d00b6 0x38c48f876b01aa 0x1bc45f480f2808b) (w 0x247c3b580d5008a 0x3ff4012870d12ba 0x1a7c569404580fe 0x372465888f081ab)))))) (q (q (q (q (q (w 0x190c10788ef103a 0x30cc4ef898b10a2 0x10472e895d0bbe 0xc8448f807f1326) (w 0x943868045131e 0x30408c8ffd209a 0x190c06480e681c7 0xac7a28c331316)) (q (w 0x264c02080e3130e 0x1144c7891f00fe 0x3ff482680250e1a 0xea2022c0c10232) (w 0x237c088828b0266 0xd8453d813107da 0x82c19080a9022a 0x30408c8ffd209a))) (q (q (w 0x10472e876b123e 0x9438680451f42 0x1a7c089407f80b6 0x3644c38ad30bbe) (w 0x4c403f800505b2 0x2a408a836114f6 0x94386891f09a6 0x3e84105876b00b6)) (q (w 0xc840208e5d008a 0x30408c8ffd209a 0x2694065407f878a 0x147c20390b68193) (w 0x25c054885111e2 0x397406081190ed6 0x1fc4c786850082 0x36648f80250e1a)))) (q (q (q (w 0x29ec16c8081140d 0x4c40af815711be 0x1dac02d80c10232 0x39740228fa10416) (w 0x1c347fe904d0082 0x20606c891f004a 0x102c7f281331e0d 0x101c06487ef0c26)) (q (w 0x4641f6879d0bca 0x3e843b5805b0182 0x41340208e5d008a 0x263c34286971ffa) (w 0x247c012870d00fe 0x22e2012c08101b2 0xd8c0124041906e 0x16e105870a808b))) (q (q (w 0x1fe83088751172 0x352463f82431fbd 0x3062e984ac8103 0x22fa064c5750c7d) (w 0x2bd407840418082 0x6d423840d996e6 0x38e0ff81a314a6 0x2662073c0a91175)) (q (w 0xfa079ce111d92 0xb7a088c723198a 0x3a2c1878e51143e 0x1c8c19882850796) (w 0x379c2158fc28227 0x1044089811b8e46 0x3942089c405082a 0xa141e58ed10326))))) (q (q (q (q (w 0x1c6c208811b0662 0x44e2028113082a 0x21a208dc68d15f9 0x2143a541339406) (w 0x10142f381130232 0x26f468a8fe8810b 0x2e120a6c1db10a6 0xf4c1fa41eb8472)) (q (w 0x2b143418ed28493 0x141c26f42df8d4e 0x21143538ff685c7 0x24405480990232) (w 0xab41c08f1c85d3 0x1aa4089872485d7 0xa447408d8505e7 0xea41d28eb91b12))) (q (q (w 0x3c8217ac167079e 0xf3c1428eb50dde 0x19721a4c41502ce 0xdfc3818491158e) (w 0xf3c198832b09b2 0x59c73c810d12b2 0xd8630b8eb68657 0xcac73f8f3f1c1a)) (q (w 0xbd40b383cf0692 0x379c142850085eb 0xbce17982f48657 0xbd621d843d09f1) (w 0xd26218824d1f71 0x26640a6815d1171 0xd242cc81310232 0x10c415881ef02ee)))) (q (q (q (w 0x1a843528bfd184e 0x4641b68167079e 0x1c941cf803504f6 0x24cc3898d94829b) (w 0xf3c641836082ef 0xf3c79f812902ce 0x3a120a6c14d02ce 0x5dc0a681670b32)) (q (w 0x3a920a6c11906da 0x1c3c4c186e11022 0x24bc4ac871312fe 0x5341b6897902ce) (w 0x59a0a6c2f30232 0x344c55341779c66 0x7be28d8a9f0c0a 0x3d6a0a6c1770299))) (q (q (w 0x177c089811906da 0x39e2089c405029a 0x1e74812414d808a 0x2ec20bbc7250d36) (w 0x410a179c039006e 0xbb439f43498062 0x7846a3897686c3 0x4c446c8957116a)) (q (w 0x2ed417682ea86d7 0x99c21f8bd686ff 0x3dac5eb438d84c6 0x3439f810f06c2) (w 0xe941bf83aa821f 0x18c45bd437f86c6 0xeac1bf8a2d174e 0x43e1b18007021e))))))) (q (q (q (q (q (q (w 0xab41c0840b1db9 0xe6e1b183ab074a 0x1b4c1c2840b0011 0xd8c1d583a5055a) (w 0xf142058ee2878b 0x1b4c1c283ab055a 0xe161b183a50736 0x64c70b8ec70539)) (q (w 0xa7613a83890dbe 0x75a1cdc15d0709 0x2e9c30b81190252 0x22e43cd894883af) (w 0x28ac0df80e510a6 0x19f408c86ab09e2 0x15cc38d8071200a 0x75c5eb86d30332))) (q (q (w 0x1cc03584591382 0x4c40898011036a 0xd8c392839b02ee 0xe140a883fb031a) (w 0x82c0e4811883af 0x1f9c46d88630d52 0x5440eb88d30fee 0x43c0bb8113031a)) (q (w 0xe6c1c281310e4a 0xf4c0388b5e8393 0x2cdc4ee827b1672 0x22bc2f6884883af) (w 0x6fc0728d1503ae 0x4c42b984f11456 0x2f5c6348f1d02a2 0xb4c30b81190d56)))) (q (q (q (w 0x1b403a80111792 0x7245da82c1071a 0xe14205810f0226 0x1c9414e839b02ee) (w 0x1e147bc41c986c6 0x6345da82c106d6 0x27f453d81e10146 0x21c43d5820b139a)) (q (w 0x2ce41d683d10846 0x22d419082a3051a 0x4644c089451e42 0x72430f86a70d4a) (w 0xd8c089838b053a 0x1c941c2840b0262 0xe140af839b02ee 0xfac7b58ef882ef))) (q (q (w 0x27c452041c9972a 0xa76054811483af 0x3a9a1b5cdad1481 0x1141d143858666) (w 0x26c451a88568737 0xf164b48321063e 0xf2e18f80971659 0xf3614583d30735)) (q (w 0x263445e819503c1 0x10943d589cd1c7e 0x21e4206889d042e 0xa3459c83ad07a2) (w 0xdfc09882ed1e32 0x253c002891f07f6 0x265c73a86aa87c3 0x5dc114872509a6))))) (q (q (q (q (w 0x15a42b881990e3a 0x239c002837f12d2 0x247c30b8c690da6 0xbb4640840707c2) (w 0x1f21f0c3fb11ce 0x1d9c3b9872b0b8e 0x161c2c687830f02 0x2f8400f82830f5a)) (q (w 0x85c4ee8a170852 0x1c6c373889d078a 0xaec4c68879081a 0x2ce41d683d10566) (w 0x187c124828d136a 0x3da45eb86db0c2e 0xe2c48f894f07c2 0x4644b388e51342))) (q (q (w 0xfec47380570582 0x101c1768f190546 0x56440c407d880a 0x27340f088bd0372) (w 0x4c439f84250f56 0xab443c8bb1042e 0x2ed40c683ad07a2 0x3d7c0bb4159923e)) (q (w 0x54445e8459078a 0x31a40dc871b0ae2 0x185c40c8bd70da6 0xa3415881310e7e) (w 0x2ce41d2827b0556 0x3c6444e81591de6 0x1014205840d129e 0x247c08c807d176a)))) (q (q (q (w 0x102c78c407d880e 0x101c48f8b39050a 0x6d4802415980fa 0x3c2a0dac91f0372) (w 0x6cc0db861705be 0x3c620d9c91f145a 0xa44707830d05e2 0x6d40d988190692)) (q (w 0x101c48f83fb02b2 0xbac02f415980fa 0x2ed416582d306b6 0x247c03e815906fe) (w 0xd8416e405f92d2 0x185c13382930e7e 0x1f648f8d2917ae 0x56610280a91489))) (q (q (w 0x2ce41468a0700f9 0x6ce48f8ef3074a 0x22dc0ac857102ed 0x10142068895128e) (w 0x6cc30b8bd714ba 0xfec169806d0232 0x9ec02f87110582 0x2ce41d2807d0262)) (q (w 0x94a0acc91f1de6 0x3ac07781511c96 0x3d2c30b885118d2 0x46415582af051a) (w 0x102c802800f128e 0x19445b8407080a 0x2ed456f8a9d00d6 0x4c403e801102b2)))))) (q (q (q (q (q (w 0x247c7798b39074a 0x1f602f871107da 0x22dc4a383ff1815 0xfb456f8a9d080a) (w 0x247c5da815f031a 0x1f41d6805f0e22 0x55c1c641598262 0x247c0af81b385a6)) (q (w 0x19c42841b582b2 0x251c7b282b30572 0x46447388b71f6e 0x17c3888253036a) (w 0x1f41c08131075a 0x10140ac82ed07f6 0x252c2124067881a 0x177c45b894702ee))) (q (q (w 0xeb402f87110232 0x6cc48f813100fa 0x10140ac845900ce 0x57448f815f081a) (w 0xe041768f1d07a2 0xc1a033c07d02b2 0x32a0acc0a90f1e 0xab402f87110702)) (q (w 0x247c033807d1762 0x80c424405f95fa 0x15602a888d115e 0x1034033c4d70929) (w 0x103457e407d95fa 0x215c2f189de8197 0x85c10d88bd10f2 0x253c065889d040a)))) (q (q (q (w 0x32e03e903312d2 0x86c0c889df10a1 0xffc44a85e3042e 0x10340d9c94712ba) (w 0x1f481980cb0e22 0x32e57e840515fa 0x16a0dac5e7170d 0x114462a405b82c6)) (q (w 0x94e2f385fa8493 0x13b2165c0071585 0x178c3bb42dd8bce 0xbae3538bee85bf) (w 0x35e2186c6a71aa9 0x1456a435b9e6a 0xbfe34b82fe86c3 0x62a1e2c20b1531))) (q (q (w 0x17840f7418b841e 0xf4679a876483df 0xa9a1f0c1db20c9 0x17945b442a7800e) (w 0x65e0ff819687eb 0xeba1ffc44d2171 0x9e43bc43af8d3a 0x1086354874484f3)) (q (w 0x3432211c5e30f4d 0x83c1e5442b8bbe 0x11862ef8ba88797 0x14ba235c41f101d) (w 0x84c5394471889e 0x7604d801c88ef 0x11e616a86a30621 0xe9a244c5e30f91))))) (q (q (q (q (w 0x112440843a78de6 0x12362f38d2a8917 0x426a24ac20f1579 0x11243ae44b78d2e) (w 0x13360ab854a897f 0x72238c45108e1 0xf5c004401d843a 0x3dac39243d787ba)) (q (w 0x1c4440c44d795ce 0x25a226cc1b715be 0x3b72271c95d0e22 0x1944272c40b080e) (w 0x13b62ae81e489d7 0x3b7432683350d75 0x22aa27cc68f0816 0x30344f544ff96b2))) (q (q (w 0x20e481e86008a03 0x14ae06584248a3f 0x30542e1895b0c59 0x385c56990330be2) (w 0x409404f80a90232 0x1b4c0c986170fc6 0x4e409d80910db6 0x7840f186fb0262)) (q (w 0x1ecc4e689ed151e 0x32c29587ab0f5e 0x1c444c4409f923e 0x17c1ef809f1342) (w 0x137c18b8f8e813f 0x1dc44e68a9514aa 0x9540c4452b8a06 0xc546038333056a)))) (q (q (q (w 0x78c04881750626 0x114c27c90450a56 0x115423186332066 0x64439185df0056) (w 0x4c409b857b0afa 0x185c61d90251816 0x1b5436c86e90882 0x107c48f89c10196)) (q (w 0x17c1ef81db0386 0x5d604f858315fa 0x15bc2728e991aa1 0x18cc58244f98d4e) (w 0x13e4670857f1b16 0x13e6353853f087e 0x1a0c5268e990619 0x13e414a8ced1b16))) (q (q (w 0x409405481190d4e 0x78c09880910fc6 0x2bf40ed80cb03c2 0x1d0c48f853f087e) (w 0x27c2c181c30196 0x32c535409f82ea 0xb4c143826089f3 0x382418883131e3a)) (q (w 0x2cec279452b8d3a 0x14ac08c80a9204a 0x1be43208643208a 0xc5c21287af13da) (w 0x2bf437989c10196 0x1b4c36d8ced1ec6 0x13ce048891f0c2e 0x14be34d8b3b1779)))))))) (q (q (q (q (q (q (q (w 0x382429583351499 0x14bc81280a90232 0x27b437c8643208a 0x24427984290f5e) (w 0x4c427c89cd03c6 0x70c37989c10196 0x14fc21f8afd03b6 0x1b6c6768f6302ea)) (q (w 0x247c04f86170da6 0x237204fc0cb1816 0x27e04f88e50e22 0x5d602f83b507bd) (w 0x1c942c1862f0aed 0x13ce36a86db0df6 0x141c81984231105 0x1c8434086b30a12))) (q (q (w 0x304c37d44238642 0x2c6c21186db0d92 0x29043d787b113da 0x18bc08c9025007e) (w 0x11043928ac70d4a 0x179c30b8c6f208a 0x270406584f9923e 0x28a22a0c175123e)) (q (w 0x12bc3ab454b8c86 0x162c2c2813d0872 0x40cc07f862708a6 0x186423f845508ca) (w 0x15fc3fe839514be 0x160c55889c9175e 0x10945f087ab0f5e 0x3b54297811904fe)))) (q (q (q (w 0x640ad854b208a 0x1bcc48f89c10196 0x17c2f383df02ea 0xff209ecf631cc6) (w 0x36ea257c26309b2 0x7f43d5827f0262 0xb4c03684250232 0x4f425781b907fa)) (q (w 0xf7c0ba80cb1ec6 0x2bf4731805f0bce 0x9ec2b9863a827b 0xb04036830103fa) (w 0x5c425781b907fa 0x27f44f686fb0b06 0x290432087ab0f5e 0x2b1c822811903ae))) (q (q (w 0x10fc29f813d18de 0x150436986d90db6 0x27c57e8e630bce 0x27e0ba891f0196) (w 0x60a0b8ca2b1ae9 0x4112257c08913f6 0x3d8c29586f90c86 0x1b4c67682950db6)) (q (w 0x2bf4379891f0c22 0x103482744d9800e 0x412204fc09f15fa 0x27c57e852b880a) (w 0x409401f8422813f 0x38f43528b1b208a 0x20cc31e87b11cc6 0x139482482ad084a))))) (q (q (q (q (w 0x110457e891f080a 0x64408c83ad0c2e 0x15942b385a1158e 0x185c2758af31e5e) (w 0x3c9457386e114ee 0x32c04f8afd07be 0x27e48f805f1382 0x1b6c31d864103ad)) (q (w 0x7f421186d90ae6 0xc04731827b09f2 0x270482286ab053a 0x3204160809f031a) (w 0x4094392803f0816 0x1eac4fe891f0232 0x5d421287b11636 0x32c57e84052092))) (q (q (w 0x1b6c0ac813c8847 0x38f47b186d304fe 0x32c0ba842318de 0x44202904907be) (w 0x409439282c1001a 0x2bf448f805f0232 0x41142849032827b 0x30e471e85990d02)) (q (w 0x3c9457386e11796 0x409401f8725027a 0x46420290490196 0x102c203891f001e) (w 0x1a6c822400f95fa 0x9fc4ee87250642 0x1d40078b7d1ec6 0xf7c06582c11902)))) (q (q (q (w 0x1014824840b00be 0x6341fe811915fa 0x6344738afd013e 0x29b2007cafd013e) (w 0x64405483b31f3a 0xac81990251cc6 0x3c2ef85e50bce 0x412402f83df0232)) (q (w 0x1b52007cafd080a 0x19342b786bb0e36 0x1d63918afb066a 0x140c4f584730a6d) (w 0x1ecc54787ab15da 0x17cc27d89f2827b 0x1b4c80e86db0e36 0x1d47928617182a))) (q (q (w 0x288c09e904506a6 0x101482483df0196 0x63400783fd1e3a 0x1c8c48f840b080e) (w 0x179481285df2066 0x25744c4895b11ba 0x17c2f38e63032a 0x27c57e840d209e)) (q (w 0x1ecc54787ab139a 0xe541c2885080eb 0x1d404881dd0132 0x3c1fe8f1d07be) (w 0x1c8c2058407031a 0x398c0ca85e5204a 0x1034827805f0bce 0x1eac558809f15fa)))))) (q (q (q (q (q (w 0x6442d0900280eb 0x247c1da83b31e4a 0x101c205805f07be 0x4f657e84052092) (w 0x32c09e80750849 0x1d657e84052092 0x1b6c0c98e170e49 0x3c940ba858317c2)) (q (w 0xff4169807509ae 0x102c007809f031a 0x2bf42029049123e 0xc2c26c413d8196) (w 0x10943d789ed2142 0xb4c26b8f2502ea 0x3c04f818d07fa 0x2bf420290490816))) (q (q (w 0x247c09e8f350196 0x13cc30b415980ea 0x564131853f0db2 0x1ebc4f6813d1e6a) (w 0x135c7928175084a 0x3c1fe82d300ea 0x2bf420584052092 0x27c0c6891f0196)) (q (w 0x177c0428166801f 0x17143e2407582ce 0x4c41ed409f8b8e 0x2bf2065c3a50746) (w 0x3eb202fc05f06c6 0x382a09ec2f705f2 0x3cbc2c741599e4e 0x59e03a83cf0ca2)))) (q (q (q (w 0x5d603a83cf1f85 0xf3c74686e1066d 0x306a17bc0750822 0x5d417b82b10b32) (w 0x3adc1d442f7882a 0xcde04d88588617 0x185c7f782850615 0x1054706817502ce)) (q (w 0x207a185c075079e 0x1c943558eb70cda 0x44c26983a91d1a 0x5d40b38075079e) (w 0x44e03a814d082a 0x1d4208840505ed 0xdb461f8f60829b 0x53404281190226))) (q (q (w 0x104420a817502ce 0xc2c03a83cf080a 0x5342088405010a 0x33203ac0751c66) (w 0x41c449940859a3a 0xfe40f18a508227 0x1de2548077031a 0x1e0c27084370e55)) (q (w 0x9640118283149e 0x152407e8eb30642 0x27f457683e103c6 0x5a443a4023939a) (w 0x307c46140fd9fda 0x1a4468b414d9172 0x14dc0a688bf1872 0x431c797414d9172))))) (q (q (q (q (w 0x30242028641115e 0x345c38a88bf115a 0x1ed461c868105f2 0x59e3f68b1b0fe6) (w 0x22ec0b4ce711cc5 0x230c45a80410c86 0x1d44554041917e 0x1b6c7b98b31115e)) (q (w 0x39b402041758e42 0x230c2c581750d02 0x1fac3da89ed02ce 0x170c45a814d0fe6) (w 0x3fb445b88b91102 0x179c2f288611172 0x51a020c1110bbe 0x1d420a6ce35168a))) (q (q (w 0x5d630781679bae 0x1a3c52b89c108a5 0x118c23682ef1d16 0xcd457d82890d76) (w 0x1ae2141c7230c9a 0x1a1c3f786bd1942 0xcc2be42ef9b82 0x21cc09b891a85ef)) (q (w 0xd4e0b0857c8617 0xcc01c85c9030d 0xdb60a7857d005a 0xe1643483c1127d) (w 0xf3e83084031fd9 0xc3415b8b07031d 0x1c8c602418f8512 0x193472d863887b7)))) (q (q (q (w 0x1c8c205868f114e 0x162c280852a87c3 0x411481283df0772 0x365a211c1911e4a) (w 0xf6c3a88453029a 0x339c2f287231bb2 0x333c2be43db86c6 0x1a5422986cd08c6)) (q (w 0x108a239c1110e46 0x114a254c3630bca 0xf6c2548cd107c2 0xf3e2f383cf19ce) (w 0x111c21f843b023d 0x58467385df079e 0x47e2f3836706c6 0xf3e36886ff0af9))) (q (q (w 0xf3c2b286cd0e09 0x1c8c31b840107c6 0xd8c0b08c03114e 0x30da1e7c5e706ce) (w 0x47e08f83cf0ade 0x47c015818f1035 0x359208fc5df0e46 0x206c0c7c30d056e)) (q (w 0x47c470802b05a6 0x2522186c3670bbe 0x27343d584010cca 0x35bc58880fd03c2) (w 0x4dc1b388e1114e 0xd8c48e830d10ea 0x177c2f3811f1172 0x2dcc20280e2879f))))))) (q (q (q (q (q (q (w 0x4442ef85e70232 0x38c169818e81c7 0xee41c987a31592 0x4dc1e78c03133a) (w 0x238418688750256 0x47c45c8979123a 0x339c2ef85e70bca 0x38e1b3836306a2)) (q (w 0x2dcc44b841300b5 0x22e443a81370c8e 0xecc200894880b7 0x16c3b7873b071e) (w 0x25e448e8875026e 0x2dca02dc8b9130e 0x4dc10683511576 0x191c2048892823f))) (q (q (w 0x25dc54d87a31592 0x9ec2f28137023e 0x34b208fc7230c7e 0x1e4c18382c1038e) (w 0x2222095c91b0ee2 0xba40958d6b0812 0x83408f89191236 0x18fc13d83630bca)) (q (w 0x35ac42f411f8e46 0x1fc2095c4091fda 0x1e4c18382c1038e 0x21c4054812b0ee2) (w 0x16c002811f10e6 0x18fc13d828f114e 0xac08c872308da 0xd441b180e3052a)))) (q (q (q (w 0x5a42f285e70bbe 0x102c770405b8bce 0x18dc31f82b101c7 0x1c8c02d86d90ade) (w 0x25dc0d4892e80b7 0x1a344e9411f916a 0xac4770800f02ea 0x1b642b786370c7e)) (q (w 0x4ae02d85e50e46 0x2bf4168868d15d1 0x10fc14b8399200e 0xda431f828d114e) (w 0x16c095856f0a7e 0x3b0423941758e46 0x1a4c3468661073e 0xa5613987230d22))) (q (q (w 0xa541768ae900bd 0x3241d442958dc2 0xa5445380d7051a 0x1b440958ce70e46) (w 0x173457740c982ea 0x264a14ac92f1276 0x1c547d88bdf0772 0xa5449942979f32)) (q (w 0x33407a81ff052e 0x3a6424c84c30122 0xadc76187ef19c6 0x3bf4738864d057a) (w 0x229c15e818715fa 0x18e4370909106a2 0x19841778afc852b 0x114c370829504e6))))) (q (q (q (q (w 0xf9214ad09119fa 0xa5415d88a7082a 0x1c8c31c863f0ad6 0x339c2ef85e70bca) (w 0x434083800d000e 0x4ac02d80c91b02 0xa560ba86d10dc2 0x35e06b90631bf1)) (q (w 0xa64315808516c1 0x193472d4085914e 0x3344229868f010a 0xb6c0e38afc810b) (w 0x3ca20e3c2730512 0x3846998425139e 0x33473190491786 0x10545b081a30122))) (q (q (w 0x106c510856b01ae 0xa646eb8473089a 0xa5404281c7114e 0x177c2f287230dc2) (w 0x179c84886d119ce 0x434083800d000e 0x16c0ba80c91b02 0xb341a5405b8256)) (q (w 0x4b2042c7230ea2 0x41b2064c5611cf6 0x3b3c0f140d78a06 0xd9c36c41079e52) (w 0xaac616410d8a7e 0x1c00680cc8257 0xac0a88f1a82eb 0x159479941c78bbe)))) (q (q (q (w 0x30e417c88a6852b 0x15c4867429795ce 0x26744eb8d268533 0x29c4aa42bd9332) (w 0x264c27e872c814f 0x186437a847f12e6 0xb4627f88c2859b 0x26e2174c4e91221)) (q (w 0xc364928951076a 0xd2e45d8ee71185 0xe3e4be8ee71309 0x22dc4288f271015) (w 0x1c6c33b84990e2a 0x2edc6af81ff1c22 0x1c8c0158dd70ea2 0xc2c70d81728733))) (q (q (w 0x10406b8f270e2a 0x414c1cc80d79fda 0x179c2ef8afd1432 0x91c0c241738bca) (w 0x2d4442385830b9a 0x190c2818b4f040e 0x24dc49d8e211116 0x3240b988ad1262)) (q (w 0x1b6c829829919ce 0x179c2ef805b1432 0x105c0b9893f0bca 0x81c711882c82e7) (w 0x24ec710888b1ab6 0x59a123c8ad1262 0x91a0b3c02b07ba 0x35e2ef85e701ae)))))) (q (q (q (q (q (w 0x5cc1d68167082e 0x2bf450c86db20a6 0x59e2f285df00b6 0x9aa0b9cf6d1325) (w 0x91e41787b5084a 0x1c5414ccee71325 0xa644c54399a082 0x91c1cc8d5a8533)) (q (w 0xed47d84399a0da 0xe64174877f04d6 0x59c3bd8a190db6 0x177c3a5805b0bce) (w 0xbbe17784b682cf 0x25dc4c78e1b1fe1 0x190c12386fc8733 0x24ec49483850b9a))) (q (q (w 0x91e03a83990e2a 0x41021ccc3c11405 0x1d43a59061048e 0x3f6455f8c1c848f) (w 0x71c1238908873f 0x34c340868d0ea2 0x177c39185e505de 0xbdc78940d38bce)) (q (w 0x38040af85b10d9a 0x12943a8826d038e 0x1c8433b89d305da 0x11342248dc10d16) (w 0x177c0b38d9301a6 0xbbc02d8ce70222 0x34e39185e515fa 0x30dc5378295052d)))) (q (q (q (w 0x34e0888afd01a6 0x30dc14b85651795 0x21fa0b3c1110dc2 0x249c4dc895500f6) (w 0x14245aa897c80f7 0x21ac6f08bde848f 0x2ac448542959226 0xa5421282470f56)) (q (w 0x1e1c020873900f6 0xbbc0a6802b0232 0x1b4c1a885e50e46 0x1a0402d816717f2) (w 0x179c20681a30e42 0x177c0698111080a 0xf7c054832e80f7 0x91e14a8191204a))) (q (q (w 0x6441ef813716b9 0x1e1c0209049052b 0xa5e2ef85e70346 0x61c0c2804d04a9) (w 0x1ec14b802b1bfe 0xd4420683f7025a 0x1c8c3698bf9080a 0x43467385df0bce)) (q (w 0x1ee2b8816701a6 0xac14bc14d001d 0x1c8c2f280d30bbe 0xe3a176c07b0d9a) (w 0x2a3c5b68a430e02 0x10943d787b313da 0xdd42818c6a85ef 0x251c4a28de112a2))))) (q (q (q (q (w 0xbbc33b849905ee 0x1b6c38d8739001e 0x3a17bc1a30f0e 0x1c6c17b82c10cf2) (w 0x101402082970232 0x17942ef85e70e46 0xa5e02d816701a6 0x25544358fa912a1)) (q (w 0xbde4a48945129a 0xa5a1e7c3b91c39 0x1b3406982ed081a 0x28745d8429780f6) (w 0x15c403d86cd052e 0x120c298407b81a6 0x1aec35f868f1a3a 0x37fc01542978876))) (q (q (w 0x1c8c20283f707ce 0xf6e3918f7485db 0x1b640b385df05d9 0xf86069807b17ae) (w 0xccc15a82550205 0x1c8c745840d080a 0x43480843e38056 0x2b412a440181a6)) (q (w 0x103420283110206 0xb4c1f182ab055e 0xac0a7814d0802 0x177c2f385e50e46) (w 0x40e1f080d319ce 0x1040d18679048d 0x1c8c20683f70e36 0x179c1a885df0bca)))) (q (q (q (w 0xf8e08c84050f0e 0x1ec5eb86d10db2 0x1026081816701a6 0xbc20483f70629) (w 0x1c8c0818161006a 0x2f5c36c810d0bce 0x199a081c0d300f6 0xa544aa886b0762)) (q (w 0x1040d187870e72 0x1c8c0a6840d080a 0xd442f285df0bce 0x2f5c36886db0db2) (w 0xf8c03d816701a6 0x34c5eb86d10db2 0x11ba0a6c07b02ce 0x1034064848506da))) (q (q (w 0x40c2be814d0056 0x1c8c03d86d107c2 0x179402d8ce70bbe 0x2b46a9407b81a6) (w 0x2b61878311055e 0x40e15a83331aa5 0xc3c05682870801 0x10142b685e70206)) (q (w 0x19e4673840d0192 0x1c6c176872307ee 0x159436c8bd70da2 0x177c069816700f6) (w 0x1ae414a82f6815b 0x27dc02087870922 0x68c2f287230b62 0xaa064c5e70bbe))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c33c80c9015a 0x1c8c206840507ee 0x59c02d8ce70bbe 0xd440698bd70da2) (w 0x16e03d85650db2 0x206c2058751001d 0x16e2f280d300b6 0x183c042407b89ca)) (q (w 0x179c07e8040810b 0x105476e40ad8bbe 0xbe461c40c980b6 0x40e03d8afc81a7) (w 0xac08182f10109 0x16c76e85df0bca 0x40e1e28874810b 0x1b6c47f80d720a5))) (q (q (w 0x106c346872105e2 0x34c2f287230c2e 0x183c57e40d78222 0x1e1c3a580d7029b) (w 0x3b742ef811101a6 0x1ec064808500b6 0x183c5338c26810b 0x146408d82f115fa)) (q (w 0x2e5470286cb074a 0x1dd206bc11101a6 0x33408b817d02f2 0x2d84533837904c2) (w 0xe9470083ab05e2 0x1a3436586c9037a 0x185c7028b1d0836 0x35c0158151029a)))) (q (q (q (w 0x3b7403d80c9010a 0x177c2f385e50e46 0x1ee02d84410222 0x14641d590b3061d) (w 0x110439182851ff6 0x21603d833300b6 0x32619987231c91 0x16c206bcb6b08dd)) (q (w 0xf9c06b857d1682 0x2faa06bc5df0bca 0x134427d874b0ef6 0x27ec0c681cf1cd2) (w 0x48c68481170b06 0x179c06b804d047a 0xc4c04880c90bbe 0x3d5a06bc7230666))) (q (q (w 0x3ec41358f990f56 0x1fc73481e5139a 0x1b9c06b8131028a 0x30e4390841d0d96) (w 0xb5433886750122 0x177c391830f0626 0x183c2f382730222 0x324136853f010a)) (q (w 0xccc161805b0882 0x280c49f40d780f6 0x1e1c8368f991002 0x9ac7d8807f0e96) (w 0x514845411ba082 0x414c281811a829b 0x107208dc74b20da 0x1794734811b029a))))) (q (q (q (q (w 0x9b42f382730bbe 0xabc13d84410192 0xac41568f2f1b9e 0x21402d860f01ae) (w 0x46e03d83330586 0x22d445c8aef117d 0x170c281889282cf 0x17d42f890c91486)) (q (w 0x27344f687e9057a 0x160c0b381e30ede 0x12ac226846f0afa 0x1b6c38d8ae50932) (w 0x1b540d1818d1da6 0x295c048840d1946 0x373c08d847905aa 0x35c15682b11e5e))) (q (q (w 0x183c2f385df0bca 0x324136853f010a 0xccc161805b0882 0x19c41d7408580f6) (w 0x35e3918fc50d7e 0xc6a08dc9fb1a11 0x18a446141678b26 0x308a0bcc8af05a2)) (q (w 0x1b8461c8167178a 0x22fc194817902fb 0x22bc45d883f21ae 0x110408885e51172) (w 0x294c02d860f00f6 0x5f214ac5df0bce 0x1ec02d84410222 0x9ec321854282fb)))) (q (q (q (w 0x211442e88552056 0x23cc18b8329061e 0x2643ee8b4e85db 0x26644c0898f10b2) (w 0x28c45a742ed85da 0x251442483750132 0x19c41768949128e 0xbb630787210d02)) (q (w 0x215442c902b0a95 0x16dc63042f990ba 0xb3214cc299071e 0xa643c388d702c6) (w 0x1ad42fa85f30a8a 0x27b458d8a8f057a 0x1ebc3d887b3139a 0xa6619484270f56))) (q (q (w 0x1c54521840d1275 0x26644c0898f169e 0xec214cc2f90532 0x21241358b4f081a) (w 0xa644a48947128a 0x1c8c0be82ed0db6 0x16c30781110bca 0xa542ef85e714a6)) (q (w 0xacc59c4295810a 0x2a3214cc28515c2 0x3c3c44283a3056e 0xb3614282730882) (w 0x262c43983991325 0x16c307871505db 0x2f3c2ef85e714a6 0xbe62f285df01e6)))))) (q (q (q (q (q (w 0xe1449b81331275 0xb3413582f9127e 0xa540e382990e96 0x183c03d85e501e6) (w 0x179c0428a5300b6 0x19c47ea41338bbe 0x1c8c1428c251ca2 0x5ca142c3350882)) (q (w 0x1b6c2be858316a2 0x294c0888b57147a 0x19043a585df0bce 0x33435d8e4f0066) (w 0xc4c16a86710cea 0x17943918df11d16 0x373a0b9c5df0bce 0x4cc19a81730562))) (q (q (w 0x13ec042805b00f6 0xcd414280d702fa 0x16c307807b0266 0x21d46e5849a810b) (w 0x213a099c979123a 0x24644be89450796 0x21740cd885482e7 0x109481387af108a)) (q (w 0x9fc09b8ab28337 0x244c4a6886b12aa 0x5ce3c381730336 0x5cc45a819b115d) (w 0x1e1c03f8e6b0582 0x5cc68e89a482e7 0x19045ab86db0dce 0x110408885e51b9e)))) (q (q (q (w 0xac02d860f00f6 0x179c04281190bbe 0x66e3658b5682e7 0x373c15882bb0746) (w 0x5cc03d805b0222 0x183c0cd8c9882e7 0x34d4502419b8566 0x346458589af1e86)) (q (w 0x244c3a9886a850b 0x1e1c03f8133050a 0x22ec13f8d18850b 0x1b6c14288ab115e) (w 0xd0c6e3819b16ae 0x4442f28173062e 0xac02d860f00f6 0x179c04281190bbe))) (q (q (w 0x13ec4d2417382fa 0x24720b9c07b02e6 0x25244cc83210206 0x3d7445c41039172) (w 0x261480090088337 0xa164be898110e2 0x435c45f832102f1 0x13520bcc8b91176)) (q (w 0x140c176903b0b6e 0xa543a18ddc852b 0xbdc0bc8133050a 0x183c2f2817d0f0e) (w 0xac03f811900b6 0x5cc2f385df010a 0x4c40c6837e8267 0x24ec3a18b7303c6))))) (q (q (q (q (w 0x21ec4dc87150782 0xe7a0bcc0a9131e 0xd8c39083850d02 0xa541d680cb0d96) (w 0x5e4190850305da 0x4442f282850152 0x177c03185e700fe 0x66c1b181148197)) (q (w 0x179406589990e96 0xac03f805b0c1e 0x177c099806302e6 0x5f42f380850232) (w 0x21841cc88c28197 0x22e445d90d7117e 0x183c2f2817d0196 0x5cc015807f00b6))) (q (q (w 0x4642ef813300c6 0x371a042c5e7010a 0x5a4011809103a6 0x131c20e84250f56) (w 0x8e30f86950e42 0x2a3c26f90010be9 0x1eac3d9809115da 0x20c0e8842501d6)) (q (w 0x13ec29a8563083a 0x15c01186bf052e 0x11542b5846d04da 0xae481980630c7a) (w 0x4641d683d30576 0x1b2c36783650656 0x4ac1d58bb10752 0x110408885e50e46)))) (q (q (q (w 0xa341c582a304e6 0x1fc02d80850c2e 0x179c2ef807b038e 0x21c41e089848047) (w 0x1a04822850908d6 0x1b2c81980630e42 0xaec74583a30232 0x18f4320864d056e)) (q (w 0x15b42ba8519144a 0x71c146807f0046 0x4442ef85e50e46 0x21430b85e700f6) (w 0x21457e402380b6 0x4dc24e84ec80c7 0x98a065c95110d6 0x1347458d65029a))) (q (q (w 0x68c03f833305d6 0x177c2f3872314a6 0xf6c00740eb8512 0xa242208063022b) (w 0x16c042861700f6 0x4ce12a8b328257 0x41140a6c3b50a01 0x41248198f2507be)) (q (w 0x7440c34173a04a 0x4cc0b985831d26 0x4ac06681750092 0x3a2c6b283131eb2) (w 0x179c2ef85e50e46 0x185c07582890046 0x16c220807b010a 0x61c0e882548257))))))) (q (q (q (q (q (q (w 0x18f42ba856b0312 0x4ac15b82b50666 0xa242ef85e70e46 0x16c042861700f6) (w 0x108c2a389788257 0x18c01185e7081a 0x1ec042861701d6 0x177c095805b0882)) (q (w 0xccc08a40eb8bca 0x21430b828900c6 0x3ac02d844100f6 0x3bec52b800e81d7) (w 0x3ac15982bb1d16 0xa2403184410e46 0x16c042861700f6 0x353c2b58af281d7))) (q (q (w 0x185c03d80eb0ca2 0x253a075c05b010a 0x22bc48989470196 0xc841e281908197) (w 0x246c47b8e26822b 0x10208ac321022a 0x140c08a812b881a 0x1fc08180cb0bca)) (q (w 0x21482285e70bbe 0x3ac015811900c6 0xf12065c5df0046 0x25144c088710642) (w 0x179406588b51232 0x4642ef802b0046 0x4aa065c5e701d6 0x179481281038152)))) (q (q (q (w 0x22fc0548980822b 0x46408a80ca8257 0x177c03180eb0056 0xac0814063810a) (w 0x18c14181190bbe 0x21402d86170882 0x5a430b40cb80f6 0x3ae2f3808500b6)) (q (w 0x27f41fb808f00ed 0x295c3d585f9139a 0x3c1ec846d0d96 0xacc1558f2f0c7a) (w 0x1fc3268723062e 0x8c2ef802b081a 0x1794068811104e6 0x110403182830bce))) (q (q (w 0x1ec042805b0c2e 0x1b3c1b3835280ef 0x18f470f828f001e 0x14d4347829708a6) (w 0x1c8c03b86bf0d76 0xac2f3864d0bca 0x18c14180230bbe 0x1ec04286170882)) (q (w 0xd44123407780b6 0x114c0b389c10f0e 0x1dc1a1864b0552 0x179406580eb2092) (w 0xac03f81190046 0x185c22080630506 0x177c03d808500b6 0x40940428afd0bce))))) (q (q (q (q (w 0x3d9c011c5e5010a 0xaec68e8c5e80c7 0x2d5c6e784170dce 0x4442ef85e7134a) (w 0x1ec1a0805b0882 0x267203bc0630046 0x27b43f486f70bea 0x39a4083876f139a)) (q (w 0x244019857d0b06 0x190474c8f59019a 0x39ac53386db0d92 0x10143428b571b9e) (w 0x110471981110bca 0x8fc6af8d710e46 0xac06b84fb0bce 0x18c30780750bbe))) (q (q (w 0x1ec1a0807700b6 0x3a7c7c840778046 0x21613987230c2e 0x26431389e9020d) (w 0x39a482984452082 0x114c22a8b6b04f6 0x1b2437389fb0afa 0x3d64045872109a2)) (q (w 0x44416b86710cea 0x35c4139860b0882 0x17946af8481047e 0x21430780770bce) (w 0xac19883dd080a 0x8c02d807b0bbe 0x125c2b884848117 0x114c09689fb0daa)))) (q (q (q (w 0x299c4e0868b0e36 0xa1c0ba80cd06d2 0xc3c18882b1055e 0x120420280850116) (w 0x357c1ee8331047e 0x179c2f287230056 0x1ec02d84410bbe 0x21603b802300ea)) (q (w 0x1fa44f58c4d1c35 0x41c3b889cd152a 0x3ebc4d9408b8a06 0x23e4e687e913d6) (w 0xef40978131022d 0x1c84365808f0dce 0x22c04883110ce2 0xb0c064826d0a7e))) (q (q (w 0x6f483690530e96 0x105c0ff82510082 0x4442f287230862 0x5f403b85df010a) (w 0x16c22084050662 0x16e2f3807b0046 0x41b4829808b0e95 0x24420b80ad0082)) (q (w 0x101402d82ad0626 0x1ec2f287230662 0x5f403b85df010a 0x2a4045405b8046) (w 0x10483690530e96 0x177c04285e5015a 0x4640be841700ee 0x8c202805b0046)))))) (q (q (q (q (q (w 0xee47d4402380c6 0x1b4c272861480b7 0x8c13a86e906f6 0x1db2031c5df130e) (w 0x1de011837b014a 0x3eca03dc4110045 0xdec36a8381070e 0x22e1c480858046)) (q (w 0x15c40c3408f8046 0x23ac01140a58aca 0x2b41c380a4815b 0x3a401183810046) (w 0x954042408f811e 0x1ec2f385df011e 0x22a042c0230712 0x8c2ef85e704aa))) (q (q (w 0xb5c007408b80f6 0x384021831104e2 0x15942b8853f014a 0xdec36a8381070e) (w 0x177c01580230e46 0xe240c9808b010a 0x3c9c49f40858046 0x3e641358c4f1066)) (q (w 0x1c54185408b9f62 0x3c9c3d589cd03c2 0x101c0458cd70cb2 0x68c03180230f0e) (w 0x1042ef807b0bce 0x8c20c8077010a 0xd742b880dc8083 0x8c47580410046)))) (q (q (q (w 0x39d42fc8b8e8083 0x190c31d8f6280c7 0xe4437e827b0c82 0x29ac3d78ab113da) (w 0x1e1c79281ff084a 0x16642b3859b0c0a 0x412461484c70b06 0xd4420286950e42)) (q (w 0x1de82283df001e 0x1ee2e9843f171d 0x9ec13f8da11ec5 0x86c7c38280810b) (w 0x412482781ff0366 0xeb43828f248117 0xc84045836b0282 0x101400783512092))) (q (q (w 0x1b34367807b010a 0x2bf400785d7007e 0x1ee822805f07be 0x22e79a90670aed) (w 0xf7c1dc8a6b0a55 0x2bf4012800f06c6 0x1b340318076811f 0xd7c011836309c6)) (q (w 0x18e0128afd001e 0x18c36886db17c1 0x398c11d904909f2 0x23c5588393026e) (w 0x16442c1835103fe 0xf7c2cd81910772 0x2bf4012800f06c6 0x138c68d85991e4a))))) (q (q (q (q (w 0x10348398be080ef 0x1c8420286db2092 0x1dc3028e4b098e 0x8c2718d1b171e) (w 0xee42c8858306be 0xd8c1ef859b0322 0x3c9457e8025001e 0x1a6c03d40778b32)) (q (w 0x22c22f811918e6 0x173c55385a9037e 0x8c271803f0ba6 0x9457e800f06be) (w 0x4c45ae407b80ee 0x4124792857b076a 0x1c842028c390d9a 0x7fc1b183df06a2))) (q (q (w 0xd7c011807b0c06 0x1dc0128afd001e 0xf4463782488117 0x18042bb848308a6) (w 0x23e1af80230a3e 0x23c29d86cf00c5 0x1ec300808b098e 0xd7c01184e300ee)) (q (w 0x18e0128afd001e 0x1de13f819d164d 0x10943d58ab10722 0xa9408c8f25076a) (w 0x334482480671daa 0x114c202840d0d2a 0x138c29d86cd0d9e 0xf7c1af802306a2)))) (q (q (q (w 0x2bf4012800f06c6 0x2d7203dc0632066 0x10348248067076a 0xd8c1ef8351080a) (w 0x22e57e8025001e 0x40cc2438af31e4a 0x15dc2bd813100c6 0x3c1af802300f6)) (q (w 0x185a047c02515fa 0x23c2298ce718ea 0x8c271807b0aee 0x9457e800f06be) (w 0x15ec098808a80f7 0x1c8461c86cd1e4a 0x2bf4007835f0046 0x23e0319033004a))) (q (q (w 0x1a9408c85092049 0x3c1af8023158e 0x18c819802515fa 0x1aac0428118814b) (w 0x94007836307be 0x383c0c340ad95fa 0x11bc21180330092 0x297c05280ad0b52)) (q (w 0x15fc3d586cf1562 0xed409884250af6 0x41145e58f250116 0x23c340868f0e36) (w 0x1c940338b0f114e 0xfdc206840b2092 0xd7c0118351080a 0x94007836307be)))))))) (q (q (w 0x1134031903315fa 0x30ea033c07b08a2 0xc5203dc6170d9e 0x11a4210408b8e62) (w 0x22c1698a57018e 0xd7c011836709c6 0x22e0128afd001e 0x23e01285a9007d)) (q (w 0x3c1af80230e49 0x3c92052c02515fa 0xdac1da83ad15a2 0xf7c1a88f672092) (w 0x46457e800f06c6 0x29434d9045011e 0x23e0128067007e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,1917106),(9,98967590600851),(11,657604719695413264),(14,53337301812014360908795231627752177681),(16,100957333674368742474727496),(17,16309280948),(18,242),(21,123160269013145),(31,16309264590),(32,1990879),(34,12550856883),(37,65289410570967669760229511),(40,4401807832231444413006250855481484),(41,114910240563337),(42,864778000343892001),(45,299615645461932311582196629529),(47,16309371063),(49,1917153),(51,15705276632),(52,299615645461932318730632953888),(56,74962256289212361784475745),(58,1581239),(59,8634112154469614870567),(60,31131869222130632009891854),(61,8966171586944713744563),(62,128655746146337),(63,1008911880251703329),(64,75263934305752916883120273),(66,8634094153815000735783),(69,1071985368067596454),(71,128657356275744),(79,122407429003680743806222365),(82,1949930),(83,9150593972440189042721),(86,72544367774513755457962023),(87,8670969628123867521163),(94,4169432579004432777248),(96,1053966022695542922),(100,1004398935513636999),(105,136905506914477),(106,15772475617),(108,23879015370789649801011222),(113,102816418168999),(114,1080969473349263407),(115,8486213898727913283599),(120,12322780866295170981919),(121,1080987069696835665),(123,1597626),(124,16617236399593237087901235419493253126),(126,8264852999535111446559),(128,282270278373146871828672757766),(134,133605830910099),(135,1094506113641406611),(137,8265006138415116664865),(140,1425454),(141,61662374857708949526962312),(142,8264961087019841667105),(143,927843788423544859),(148,15772401871),(149,8855364983772758269967),(154,34154552692529633180205070),(158,72845455270044723861192849),(159,702645114417979425),(160,36572404367797585294180384),(161,1080966727188471920),(163,1058448728514699406),(166,299615645240530850301706952736),(169,1080964526017429616),(172,837755294678491163),(178,8855446047466539458593),(181,255039526444008785631066185753),(184,8781605056019222896775),(187,1094496767792570446),(197,2398328957002448101393),(199,1040455770481967273),(200,15704719384),(201,16376553667),(203,68008977151764571309482017),(204,1121529913046163639),(207,711654509138894875),(209,1008911880251736097),(213,1825580289944514897476308764278790),(214,123708078497937),(218,133605159592083),(223,1013426478418354370),(226,9187573055922724569288),(228,41210997086659453459781353678646214794),(229,1013431975909277856),(230,972886382841372822),(235,299616552525263421529146122272),(239,299605367821352953635194265625),(244,8670762414705407221850),(245,1013410532143808657),(247,1085491219147538592),(276,74961887318280648151580769),(297,101167351988383),(302,1085492319867273425),(304,873790146729820294),(305,873792345753075846),(306,873796743799586950),(307,124804368777350),(309,12886425664),(310,873791246241448070),(311,873793445264703622),(312,873797843311214726),(316,8781460923237484789902),(322,41210936217151951820151936521968410656),(333,1035927981531660455),(334,463043376061025054576750100511),(335,1035927981128999046),(336,1035927981531652230),(339,69521425806464304645660819),(350,7626800101776549316084055187292256),(355,136901479940249),(356,10994736881380184383498),(357,1035930730914758803),(360,9150449851754554531870),(365,837765199746654346),(366,87421443252366),(367,1013428676904345745),(369,12322933991431280402446),(371,299615645240548864700216434720),(372,9150449853955188408377),(375,8892402629447102611636),(377,1094484123408851079),(378,1071978770997993614),(379,41210936217157393979016444960349552672),(381,72846082666534654858248352),(383,1085496716772851885),(384,11142342363015744405542),(388,584378731125893080478945517743),(389,819738701105192983),(390,9150666030035837517881),(402,279805883901640785041268457489),(403,34155991682691367767949329),(407,2398324455051618361358),(411,8855085735304879267855),(413,7121262966551994310710),(415,11843318655411645177888),(418,1121529909959033000),(420,1094477526070321287),(421,931005871429635980159749652510),(422,1080969475564880016),(423,136903694032953),(428,11289920815357093109778),(429,999917877820973194),(432,1094477526070452363),(436,837769598330101906),(437,279794095989347741577211330592),(439,594269252609454745176567570470),(442,864741160529420315),(443,29319845686869884500394006),(444,14027415695),(447,1094477526070411414),(450,9150422813657874776121),(454,73449143448125039587704966),(460,299615645461932312132623532057),(461,102816686727334),(464,8781650092566125043851),(467,8486502173637977514081),(475,932347937874485393),(477,44131105699797611298676765),(479,58035339135439730027274273),(481,10551893412126692392977),(482,2398324453952106733582),(486,1121499123834757255),(487,36574175471427282517827601),(488,8486502191785020342472),(491,869296444452053127),(492,96723215973969593341706272),(495,15704965174),(499,1116998273120780440),(500,11806208971939372072977),(506,8523368653385798598790),(511,9150670557278187004109),(519,111225640025575109828288529),(533,1013424279059447968),(534,100953497265011768407810062),(545,132506923507913),(546,12483428368),(556,864778000343957537),(557,8670969628123868012742),(558,1468229558448218118),(560,1013424825862111377),(568,72543740504141109051113629),(570,891425031574052344718489354278),(571,34155733486838174628306975),(580,123709554942109),(581,134156191015117),(582,842260552029945991),(586,34155069282441684479819793),(592,12175328519691929477130),(597,113263389532298),(598,128656552321162),(599,3935183651376979183115802397221000),(601,75264192533143952200892568),(603,1085496717980844236),(604,32947139713123221101887532),(605,15033172027),(607,9150670557277851328681),(608,614091105900292574227858055366),(613,557140119702958263322039992456),(614,8486502186285650002067),(615,34155069282443334821085215),(625,1917123),(626,15235244200),(627,1008889889078911009),(630,279803768244540444497489870862),(632,936862535504150670),(645,864776900026572833),(649,9150593986187239162008),(651,132505044336841),(659,454634856505781752285016908601761049657410),(661,15705006144),(667,12987016787981905813536),(670,122060086124691),(676,1080966172666748955),(679,1094507216642728117),(681,1072111387911702669827462397966),(682,65289853522512868277403784),(721,9187573055923462873301),(727,121510599205058),(730,8634098644228005576842),(744,75263934301253165546471581),(746,75263934305757314929655965),(749,1932097572362125344),(759,195611453197918226425913270294),(774,194621209395299),(779,15705358563),(781,8302034738949739716753),(782,279803768576604364068803043350),(789,132507124760749),(809,554664238849610735929219137632),(815,74962293209714411527602344),(816,74962256325246109491724454),(818,1441187618577711129),(820,8154420235271450837128),(823,1085491220019953824),(836,1058448728715944075),(866,222109201236019),(878,13872496542212319518776),(885,55616491349509745386070151),(896,279798327561762288056119066655),(908,8302034735101583270038),(915,14351864145614343323654),(916,1116998270905163831),(919,14647012050793696149510),(921,2312442300355490579888528234397714),(922,14942159955973048975366),(923,15089733908562725388294),(925,3449143),(928,3547439),(931,614087780911395617997314596928),(933,15033909344),(935,3481873),(938,3318037),(940,1008911879848984609),(943,3514649),(944,3547417),(945,1292558934397468686),(948,72846451614922529348010153),(953,14315123807345938333762),(954,936843840987472008),(957,864793393640513569),(963,1116998272919207993),(969,3481903),(971,34155991687194967395319822),(974,16175161566),(978,3547447),(980,80273610948675),(986,3547457),(987,3187015),(988,8929224049554183823561),(989,3252579),(990,14647165200672710262850),(991,3252585),(992,1085498367919128681),(993,1013431976714764369),(997,3187019),(1000,100953275647418391828496463),(1002,1099008066551611586),(1003,3514703),(1005,999905230819901593),(1007,3383643),(1010,8892344075504450027680),(1011,711649014735487006),(1018,132506990436458),(1019,1080944184179867760),(1023,2941263),(1027,702641815480746012),(1028,34155991682700714220716049),(1035,122059280818311),(1039,136905507045582),(1040,1013428676434583697),(1043,1094498417932353582),(1044,3579064710499651502097),(1048,7464483870335431241857682461565031),(1050,67103352927907751042203800),(1052,1085491220020134095),(1056,126455515504777),(1057,136903761952962),(1073,684627416971264024),(1091,53199119357155448965939336),(1100,1950094375933706257),(1108,34155991687204313848209440),(1122,133055806841033),(1123,999887088878010507),(1124,708176662587380121594640662619),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1130,121510599155912),(1131,9150512907648506642489),(1133,927821796849270862),(1136,1008886590141939808),(1137,13577312604387119996945),(1139,8633918497494601515146),(1143,238048629882912),(1150,1085496715900305582),(1151,9150670558927454077101),(1152,1508741612518481937),(1153,1071975472530317447),(1154,8892344075502973329561),(1156,16644522104),(1159,614091106047866521319976272066),(1169,19647110820264355939172366),(1180,66496823744058005826723980),(1193,16712007861),(1200,810742502202245148),(1213,1080969475833340078),(1235,34154552728566677006180377),(1236,1013423728632258713),(1239,9150620988537844391975),(1248,16309199026),(1249,12322934001327489499206),(1250,12987016787981905428497),(1252,3383655),(1253,74961665957367710313808022),(1254,3383583),(1258,1364647868610920486),(1259,9150621011627119288416),(1260,9150621011629736509529),(1261,69518842983037269615321177),(1264,8670969627573977489550),(1265,8670969627573977735313),(1266,9150427321111833264248),(1269,12987016787981637378080),(1270,3449209),(1271,1445722007819452472),(1274,500915750973232424705161973518060919259202),(1277,119310703411353),(1278,3383599),(1279,1916995),(1284,1085496717712441545),(1285,8781587041620981964945),(1286,279803768724178316658479456278),(1287,3088695),(1288,1013423728632537241),(1289,36573843430029008950460454),(1293,1914087023150120998),(1299,1071976022487457934),(1300,4464634540573453647904),(1301,954878033860771985),(1303,3547423),(1307,1058448728514674830),(1308,11142297321521979711530),(1310,8966203116540420317386),(1311,911196412064140109638250856502),(1312,11806425149669892284448),(1313,1080949679992873053),(1314,14206428078128464511811598),(1315,133605831188693),(1316,1523819),(1317,931005871429744064899861381174),(1321,1008911880251637793),(1322,1020099166546597742856454406176),(1327,11437526296992653131814),(1328,122059818082454),(1330,8892366588004559020166),(1332,8191268687422998847627),(1333,226503757856800),(1334,10551974489564368805902),(1335,1121529913650462902),(1336,8855270421928506237040),(1339,136905506832562),(1340,1085498367852429514),(1341,2398292919958622093326),(1343,8855279414832968810608),(1347,87971601784974),(1348,1013397337601638536),(1349,7416311780993062305928),(1351,3514721),(1354,3481935),(1357,1396214294466838550),(1360,127007553347786),(1361,1013431976714305689),(1362,1013423728632266905),(1363,123709890822338),(1368,3383607),(1370,1445722008624758840),(1373,1292563332980850710),(1376,2547999),(1379,15503966383),(1380,3514655),(1381,9150593972441799458873),(1383,8191286716664982528139),(1384,136905506881720),(1385,1949921),(1387,1589797059895279630),(1389,7084265876919165763648),(1390,8191178609932020826246),(1393,14899765398),(1395,136905506963634),(1396,1094504467595583658),(1397,2398292928205429145614),(1398,3383631),(1400,8781650092566125289614),(1401,136905507012824),(1403,34155991763778151293124625),(1406,1917114),(1407,198094285301009116185078407182),(1408,74962330098708305973674178),(1412,13208413754460270542886),(1413,19647110820264355939139598),(1418,74962293218737005958398120),(1421,3481969),(1422,130857655943341),(1425,8302034751047320739985),(1426,122060287795350),(1427,1035927975893524519),(1428,65289669010057027776749704),(1430,31132238179530654429216782),(1432,13872496542762679066649),(1437,1085484072456282306),(1438,13208332681418425950255),(1439,932333094467453063),(1441,105565666148380),(1451,134156593750236),(1454,2398328961401299927062),(1459,1013416029702013078),(1462,871584749913088801011032358944),(1463,1080959577744744497),(1465,10551893420373096783894),(1466,999917878425231510),(1467,123708951306390),(1468,3449191),(1469,73450729886136376067539078),(1471,8781650093663489179783),(1473,999920627405693078),(1474,824246703410528401),(1476,8486322008206566809616),(1477,1013431976244854934),(1478,74962293218737005958660296),(1479,123709622419650),(1480,1071970520835145863),(1483,716156463526002742),(1486,8486326530506415587462),(1487,8818557095910674391200),(1489,1072180897788982561040507330582),(1490,102266796662930),(1493,1085491219483205826),(1494,8191075032088930558091),(1495,1042418959786412277015595376678),(1496,1094477526070509718),(1497,1013416029701955726),(1498,1094477526070542490),(1499,869290946692645017),(1500,1013431976714641568),(1501,1085496717376848066),(1503,1013397337668722827),(1508,8966176068551893532811),(1509,136905573990569),(1515,1094498968359362743),(1516,8302034753246612430993),(1519,16926990841650492131713038),(1520,4464634531777360625696),(1525,29319698112917294823981070),(1528,711654513233231905),(1530,1071985919098740941),(1536,100616656593031),(1539,98967926169768),(1541,2398328948755641090070),(1544,8191349783005637443719),(1546,12987052816778052313120),(1547,3579082724901046706193),(1548,549710667111534226756569497735),(1557,13208413754460270772294),(1561,15772475614),(1563,136905506963666),(1564,136905507045596),(1566,810742502202146832),(1567,9187573055373639614631),(1569,614085967522756282893936935095),(1570,74962293218733705947357384),(1571,133604958249113),(1573,15938405764483546472462),(1574,871610736541923756916582121486),(1575,544988887400325145),(1579,133606502310101),(1580,1076448282543308939),(1581,614091105937186056877718962370),(1586,123160135016604),(1587,96718234826095207838384153),(1590,23879015370781403396653070),(1591,16175128798),(1592,1053969321230467279),(1595,1589806406348177440),(1596,1022417731398590602),(1598,4503239689706928515274841466798220),(1599,1013431975707648145),(1602,16175128801),(1603,299615645461891771489036132384),(1605,8892402627796627038377),(1608,102265051635847),(1609,13208765039629923311714),(1611,10469466140),(1612,8486331036855090684078),(1618,123709823844512),(1621,999887088877969543),(1622,123705729687694),(1624,15772426447),(1625,34155991687204313848217632),(1627,123709823844560),(1629,122059884716167),(1630,123709823778976),(1631,8781713157805590683853),(1634,1949903),(1635,71939277558301698507194507),(1636,1949855),(1637,118761349963929),(1638,121509458231453),(1645,132506923376816),(1647,8191075032088930623630),(1650,133605830910133),(1651,16309305557),(1652,279803768576604378913216659487),(1653,999917877821104281),(1654,133605830860978),(1655,122055857741895),(1660,13577348635934461657136),(1662,1071983720075436198),(1663,1094493470600011923),(1666,8929066404872709161106),(1667,102815008792729),(1668,7969714102104837218440),(1669,58035339139943329654644769),(1671,1013431976714698953),(1677,123709890961602),(1678,1085484072456175761),(1680,34155991763778153507848224),(1681,8191178615430451503246),(1682,1925327),(1687,6715331001493094449206),(1688,123708346933398),(1692,1058448728716075162),(1693,1094503917571096746),(1697,123615100291544634567647238),(1699,122407096840658888262115334),(1700,1013431425616593053),(1701,68010268680583500262817949),(1702,819754099772031030),(1707,1013412731167154318),(1710,869291496448450713),(1711,106114214731921),(1713,869295894964723857),(1716,869296444452053046),(1717,10551947455322220896270),(1718,999886538719502471),(1720,1008893188419747873),(1721,936862535503716487),(1722,1071971074416189575),(1725,86441110935733452277014553),(1726,711652310518341665),(1727,873796744672108682),(1728,8966135548799832473746),(1729,1121496924475826326),(1730,8486502188486216564870),(1735,71939609680754869359984774),(1740,15235293352),(1741,11142297321521979711502),(1742,102815075917971),(1743,5866749245605387747352),(1745,1040448075846967490),(1748,8855274904080005603375),(1752,8855148809893817745441),(1753,1085489568872742976),(1755,557140121215843507535409840285),(1761,136903762010316),(1762,711647911263723535),(1764,13577312602188029493265),(1765,8486511180284925698087),(1767,132506923630768),(1769,9150512881256066572303),(1772,1071985919098577069),(1775,1094503917571219657),(1776,7600923336362504347663),(1777,927820694115704847),(1780,87971601793174),(1781,810742502202261534),(1783,7084337941660231131200),(1787,7084391984856363483200),(1789,118760544657558),(1790,8966189605742276296870),(1795,1085496717980680366),(1798,15772401839),(1801,8264857502583775559738),(1804,102266662387880),(1805,1116976276981891161),(1812,999887088878067859),(1813,73450730043775005798588550),(1814,8191196629278802469009),(1815,614076899472173896322188918918),(1818,8670987641421523443850),(1822,16175194339),(1823,842273746303697030),(1824,55617118610871343442477204),(1825,87971601793166),(1826,56523185741243413871771672),(1829,1013426478418247825),(1833,1013431425616298014),(1835,13577348635934797389872),(1839,132506923532469),(1842,87421308977176),(1843,91282754745880577390796838),(1844,12483543070),(1849,133605830877365),(1850,72846082666534655126831298),(1851,9187577559522351980738),(1854,5829855740962542395422),(1863,972894628171948181),(1864,941344690761965702),(1867,1058472916629209118),(1869,6863008500583537827867),(1872,8855364996965891448886),(1873,7600878300365559554063),(1876,1085491220019667089),(1878,8302034753247350349977),(1880,101167351849095),(1881,34154552733070276633559054),(1885,7084252339176946802713),(1898,16175055023),(1899,101167352135833),(1900,1013431426757443741),(1902,124806650757288),(1904,98967590600871),(1907,13872496542763753201720),(1909,1085496716705767594),(1913,1094477526137757831),(1914,6899911046515666509959),(1919,102816686727315),(1921,1094501717541298383),(1927,1121521114201645228),(1930,2398328957552807952398),(1931,810742502202212376),(1934,98967590625448),(1937,8486430115490425069607),(1938,16644915320),(1939,85765866643483),(1941,1035937327380496551),(1942,999886538987937931),(1946,14899937475),(1948,8264843986837359870045),(1949,8486367051903113371681),(1950,1008905284121591904),(1955,66498483964537087903039633),(1956,55617266144289887205113992),(1962,1441214007527989280),(1964,873792346222944394),(1967,23878056036510077672480790),(1971,1917121),(1976,1013416029702013070),(1982,106113543643278),(1983,8855473083357954695207),(1984,1121530462734844057),(1985,1071985917823656106),(1987,1013428677307007121),(1988,68010268680575800996765841),(1990,13577312602188029632529),(1994,8302012229201295851673),(1996,12483493912),(1999,68010268698602297624223938),(2002,132506923532405),(2003,8302034753245873905809),(2008,12483739702),(2014,1121529913650503862),(2015,1360184397399375886),(2016,122406174417886809864421391),(2019,132506923434160),(2024,864793394580627612),(2025,1094503917570941109),(2027,7600896314764337471503),(2030,16175161569),(2032,11142189240628413808657),(2033,1441218405574565920),(2035,51683312953622706023219214),(2037,9187573052623585460403),(2038,711654513232846881),(2042,1002758937318736161087940681743),(2050,73449143448127239416414347),(2058,105564726624314),(2066,15705161806),(2067,2914878323463230324753),(2068,132506923171921),(2070,96723215973965195295186976),(2071,53198639728292136364368008),(2072,131957100331120),(2073,15705309280),(2075,1080949679992332315),(2076,34155991687204313848086545),(2077,279803768724178326555694850080),(2080,15436562534),(2082,16108044400),(2084,15705047104),(2086,16241918016),(2089,13825949774),(2094,8302034751597546324128),(2102,16107651184),(2103,702645114417717281),(2106,44131105699797613446176793),(2108,7084373966058666639424),(2111,102264380407942),(2115,8302034753247350628511),(2118,1013423729303634080),(2119,999917878626623689),(2120,133603750527158),(2121,1121520017173348512),(2124,534854175943384603354314457224),(2128,122060287369351),(2136,878307482668359705),(2143,589330793994077818007768629386),(2145,15772401710),(2146,136901480038553),(2148,1080977166776877137),(2155,8855364983771751915550),(2158,45639864568776264666841119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c065c40500f9 0x23e031903315fa 0x21408c86a90115 0xfc03d808f04f6) (w 0x3c1b183df00ce 0x642033cafd004a 0x53479285a10cca 0x2bf4007836307be)) (q (w 0x27ac3f987b5004a 0x40cc81280670b06 0x216295807b80c6 0x32c34e904515fa) (w 0x22e031903315fa 0xf7a047c0cb15f9 0x94007836300ee 0x214822407795fa))) (q (q (w 0x464047807718de 0x3c1af80230116 0x18c819802515fa 0x185c0564077814a) (w 0x1dc35286a90d36 0x16840c84077814a 0xdac1da83b31e4a 0xf7c1a8904900fa)) (q (w 0x2bf4012800f06c6 0x1dc03380632066 0x1ec3548118810b 0x40cc824807d010a) (w 0x2bf4822840500c6 0xed45588a6a80f7 0x16740e2407d94be 0x3d9c824807d1e4a)))) (q (q (q (w 0x1a6c673803f011e 0xf7c1a8807b1c7a 0x2bf4012800f06c6 0x1dc03380632066) (w 0x3c1af80230e4a 0x2e32011c02515fa 0x1ffc58440679a1e 0x3f4c7de407789be)) (q (w 0x1ee13a89530cba 0x225c4a4821b10a5 0xfc01240858a16 0x2bf4047c1290117) (w 0x2b62488ad0814b 0x32e4a885031289 0x292066c5031275 0x44a052c0250082))) (q (q (w 0x9ac7cc82250976 0x64c4218bca81a3 0x30e457e868b0dc2 0x1ea06bc0a5004a) (w 0xd141c08953015a 0x30e457e868501ae 0x1ee01280a501a6 0x140c4be8e571309)) (q (w 0x1ec48440a58d66 0x21841e088c2815b 0xe9476b815d01af 0x331c28b40dd875a) (w 0x38634d845f1676 0x1162074cef316f5 0x202075c405081a 0x11c2040c5d50a52))))) (q (q (q (q (w 0x2e3c28e8e4b0a5a 0x3e02081cc7f0856 0xeec403410787aa 0x2c00880151166) (w 0x44e5f88aa50223 0x177c01f88c50855 0x4440898aa70ba6 0x33e44aa41118bae)) (q (w 0x20ea089c951129a 0x141c08941159c96 0x44e4a88849128a 0x60a099c5e31d59) (w 0x222a0a6c1890706 0x3c9c4988195033e 0x5a63278aa682cf 0x1da20b9c6e11795))) (q (q (w 0x21120bac68518ae 0x246a0bcc913041e 0x81444f417d9d36 0x141c4714187917e) (w 0x13dc03783f48323 0x38aa0cdc9031542 0xd120cec0070082 0x67e56881730702)) (q (w 0x10429d85950af5 0x377c1ad8cfc8367 0x1a7c307804108c6 0x7160208c6e837b) (w 0x217c43a821f10d5 0x74e10b8896838f 0x413211fc47d01f1 0x37f2123c15d06fe)))) (q (q (q (w 0x1a2c61c42498d3e 0x1e5c32189551b86 0x2544072827f0a0e 0x9ac1a48db31226) (w 0x9244a686630122 0x4640038adb0062 0xfc05888490186 0xcc017857f018a)) (q (w 0x3f1a061c5e71976 0x3832128ca3d06f2 0xdd40f342558082 0x4dc1ca87a31592) (w 0x21ac4a3827f0e52 0x244c5d8826a84eb 0x24412a811904ea 0x34c406188af129a))) (q (q (w 0x104017857f0b32 0x95601880330492 0x24a471a86cf1a71 0x2514414818d0352) (w 0x1405980c71092 0x32ec4a380c3115e 0x104017857f0b06 0x31e01982551292)) (q (w 0x22bc4a381951685 0x3efc12841958186 0x2fac3b880cb0f26 0x30c457809103c6) (w 0xbc2bf85831976 0xfc12a89490082 0x25341a4891304fe 0x46401880330492)))))) (q (q (q (q (q (w 0x68a0cac195018e 0x9540ca81a9881a 0x25420cac26b0186 0x13ec286845b1776) (w 0xb8416442519286 0x1e2c3a08307060a 0x17d40d38d470fe6 0x244c13f825117d6)) (q (w 0x294c38a89290692 0x4640ca80b51092 0x160c12a8949018e 0x2444a380410afe) (w 0x6446889410cc6 0x30c457894d005e 0xbe01880330492 0x67a05ac0410f39))) (q (q (w 0x32fc25b40c381a6 0x92063c6970d0a 0x146c07241958082 0x83c45f419f8a3a) (w 0x22aa128c95110b2 0x25c45f417982f2 0x17c012425590b2 0x9d61e38f4880bf)) (q (w 0x42fa140cb3b0981 0x2d40124283963a 0x3482143c05f016b 0x349402f42898642) (w 0x129c1d0867a851b 0x3cac0e6428f8d42 0x177c2308606839b 0x234c1028806852b)))) (q (q (q (w 0xa5e19f8a40840b 0x180a14cc5df1545 0x1ee2152c6051f2a 0x2ac0fa42a9807e) (w 0x377c46a42af835e 0x104277819b18e2 0x3c0a020c03f08ce 0xfc0208b3b0b5e)) (q (w 0xc2416d40418d32 0x128c34382ff0d7a 0x66e288869b1dd6 0xac632b8c8b0e0d) (w 0xaba15ad08f07a1 0x179c714422b8456 0x40a116c22d055f 0x2b5c4e241038486))) (q (q (w 0x65461942b78646 0x178412582a48577 0xb360ca87248587 0xa461488293074d) (w 0x117401080010941 0x1dcc29387b70f96 0x30542c285cb13ea 0x2c6c54785f50be6)) (q (w 0x1eac3d887b315da 0x1a8c16640018a06 0xa4e2268c448043 0xb4e1e180990859) (w 0x91e03a8df7048d 0xb5e03a815f20f1 0xb6e0118cb110e1 0x7fc40a88310c09))))) (q (q (q (q (w 0x1e1c13f8c87175e 0x21ac43f864310ce 0x181458d883085c3 0x321c37e81ff1056) (w 0x1b6c24542eb8c86 0x20ea176c82f0dee 0x94c7258861041e 0x1ed421381ff0c0a)) (q (w 0xb8417583ad05da 0x177c70681190642 0x16444378b8f0b06 0xfc2cc887f0c86) (w 0x94e43582db09a6 0x20ec13f8323064d 0x38345ec8867104e 0x177c01f825300ea))) (q (q (w 0x134c4378b8f0b2e 0x166443f864305b6 0x21bc580425390ee 0x16642c8859704a6) (w 0xffc343806684a7 0x94c43d86971756 0x21bc5c785990bbe 0x19e01180d50b22)) (q (w 0x180473a853b0569 0x218a06ac5df1072 0x1a6c4818cff01c2 0x2a9c2e785fd007e) (w 0x21bc3f28c8501aa 0x38601280670bbe 0x92129c6a30045 0x383401141b5836a)))) (q (q (q (w 0x240417142e18bbe 0x115423488710136 0x177c2bf886b0642 0x219403380e110f6) (w 0x218c0d8885f05c2 0x6d2171ce65036e 0x428443141b580ce 0x177c17181fd036a)) (q (w 0x39120dace6500ce 0x6d441d82391956 0x1cec54d41b58bbe 0xb8e182879107fa) (w 0xbb6433887704fe 0xbe66828d3b0045 0x1b4098815d05da 0x7e40fb809100de))) (q (q (w 0xb8443283210bbe 0x34070887b10d6 0x21da176c1b50372 0x219c43582f9165a) (w 0x7fc17fc86b0642 0x154c3ec87d08613 0x1b443885070612 0x24403781ed017e)) (q (w 0x6e4006886b0642 0x4a401141ed83fe 0xb6a184c5df0253 0x38443d82ff0136) (w 0x129c011400d801a 0x141c04d8afe85b7 0x3424c82db10e2 0x38443d886b0642))))))) (q (q (q (q (q (q (w 0xb64011400d90be 0x8bc0f68e3f001a 0x2efc41d82ed03fe 0x21940da80050372) (w 0x38443d806705c2 0x5a4579400d9f32 0x175c30141698186 0x35cc65880c0836b)) (q (w 0x5dc0b0824f000a 0x145467f8b77211a 0x2a9c012803f09a6 0x177c43785d30bae) (w 0x3067cc800d00ce 0x5dc4e0853b1069 0x3443784d3037e 0x177c06086011f32))) (q (q (w 0x125408a416180ce 0x15ec41a81311382 0x21ac070887b10de 0x177c300800d10c2) (w 0x30c3c3816110e2 0x93a070c0670182 0x14ec08ace4b081a 0x347cc886f01c2)) (q (w 0x3042ef86010c06 0x270408a40e180ce 0x3443780e106c6 0x19c30186011f32) (w 0x3601285df0182 0x92033cf99080a 0x179c6be40c18492 0xabc43140e190ea)))) (q (q (q (w 0x282a08acf2d1956 0x586515845308be 0x4520f6ca6f0049 0x35f420f81c701c2) (w 0x3860ff84e710ea 0x2ac0fc81b91f31 0x3e6208accab10c6 0x7fc7f681151b3a)) (q (w 0x19c43a411590ea 0x1f9468d866e838f 0x4dc03342498bbe 0xb8636c802485b7) (w 0x3dc2176c5df2125 0x2e3a17fcbb30382 0x29dc012430f97b2 0x6760ce80248623))) (q (q (w 0x3e1c2ef803f1f4d 0xfe2ef8f350b36 0x116402a81ff0b36 0x16b401f431b8346) (w 0x68c22c805503fe 0x386070886a807f 0x1c8c199832d04f1 0x20fc105883a84f3)) (q (w 0x8841078860864f 0xcdc4c04327864e 0xcb657480248657 0x92198ce7d1185) (w 0x183c01243338dae 0xcde3678024866b 0x9219fc6c90049 0x1b9c01243418dc2))))) (q (q (q (q (w 0xd4e29d8024868b 0x921adc53f0049 0xd9c012435d8d9a 0xd8e5eb802486bf) (w 0x921b2cbc90049 0x2ec401243679872 0xdd662b802486db 0x921bcc5a30049)) (q (w 0x311c012437b99ce 0xe2652380248707 0x921c7ccff0049 0x2b9c01241998332) (w 0xe867798024873f 0x921d7cced0049 0x339401243b19b02 0xef673980248777))) (q (q (w 0x921e1cfbd0049 0x30fc01243cb9a76 0xf565bd802487a3 0x921edc9c10049) (w 0xd8401243e1a00a 0xf8e5d7802486c3 0x921fad0910049 0x2ed401243f79fd6)) (q (w 0x100661b802487ff 0x920c9c1930049 0x5dc01244098a9e 0x104e361802482ef) (w 0x920e4c1c90049 0xdfc012438d871a 0x43e087802486ff 0x921a4c3490049)))) (q (q (q (w 0x34c01242f385e6 0x5d60ba802481a7 0x920b9c1730049 0x3a4012410d821a) (w 0x106020802481d3 0x920e2c1c50049 0xbc01241bd837a 0x30e0618024805f)) (q (w 0x920d9c1b30049 0x5a401240d581aa 0x107640f802482d3 0x9218dc31b0049) (w 0xed40564025807e 0xb9451c403f9f62 0x159c249803a883f 0x332201dc9cb0b62))) (q (q (w 0x22c301425384a6 0x7441c3812e8843 0x15ec08b817b0ab6 0x5546ce835f06b6) (w 0x2aec0f341178bce 0x5ee12582da825f 0x144a0e8ccab0ca5 0x6b44224387889a)) (q (w 0x114c2648c7c8847 0x333451582a8884f 0x84444488450bb2 0x245c2d7891d040e) (w 0x6b408842119156 0x44648b81ff0422 0x2a2c2bc81092131 0x2a9c2e78483091e)))))) (q (q (q (q (q (w 0x4260a585af0912 0x245c2d784830afd 0x3df448942118296 0x87c0c282b900a6) (w 0x114c444855f0cd2 0x42448e8211199a 0x16bc0ff81110296 0x2472029c4c5122e)) (q (w 0x333455388890432 0x3cb44654109922e 0x22242f38cab045a 0x8644558913108a) (w 0x7fc10682250446 0x22ac68d82de8223 0x222410a8201108a 0x424088891d0bae))) (q (q (w 0xcea084c91710ce 0x10546b48d630822 0x846211891c8223 0x8b648b821f0436) (w 0x245c10382030421 0x24742e9842a8423 0x179c4228053043a 0x244c10888ab0222)) (q (w 0x4240ff8917045a 0x4262068fb080a7 0x2e5a029c0531112 0x20e0fa80ed0106) (w 0x6b408e84171225 0x24e4465411d922e 0x37c05580b11a5e 0x35b469740df99be)))) (q (q (q (w 0x73c04140df81be 0x762041c0df01da 0x34bc4658123095e 0x20c05580b1172e) (w 0x10646a64083922e 0x2e5a06fc04d0836 0x10640f98279205e 0x221c6a641cf816e)) (q (w 0xe047a441d984f2 0x34bc0f880c903b2 0x20c01580b7039e 0x14c0ff811d01be) (w 0x22aa015c917035a 0x8b410889130222 0x2082015c02b1112 0x22ac48e85df061e))) (q (q (w 0x85c10082191226 0x219c02989171112 0x5e2015c1090056 0x1222041c02b082e) (w 0x88448e88670b36 0x20c20b8913044e 0x4ca041c02b108a 0x219c455891d0b36)) (q (w 0x222410a8203043a 0x14c01588450106 0x2ac05888ca8057 0x20e1c083e480a7) (w 0x245c05bc5df0205 0x37e48b8ed88193 0x22a081c5d10115 0x180c3038d490a2a))))) (q (q (q (q (w 0x3e22088c9170213 0x148462d411d8486 0x244c3c382eb124a 0x11444908927122e) (w 0x160c706841711ea 0x245c06f8597171e 0x37e2ef83df1866 0x44611785e30221)) (q (w 0x446088859b01bd 0x40c30141798b32 0x8bc48b811102f2 0x36dc65241118bc6) (w 0x273457682d282f3 0x39d41bc80d4839f 0x245c2ef85990116 0xac432a84b283b3))) (q (q (w 0x1a6c2cc89051a96 0x245c08141f18a36 0x7ce184808a8207 0x22c65241f58532) (w 0x7d418480df0407 0x7d408182ec83eb 0x7d60e787aa8207 0x180447a84fb07d2)) (q (w 0x245c2ef80d5158e 0x1e1c48c81f30056 0x444455830901be 0x91448980c9108a) (w 0x7640f9c1030482 0x7642f081f083b3 0x40c122891703e6 0x37c0fa83d883b3)))) (q (q (q (w 0x90408888ab0056 0x40c12289130652 0x249418489190a0e 0x177c064884503b2) (w 0x10a41a78a3e81bf 0x16640e787ab1026 0x22ac01585df01be 0x91448983290222)) (q (w 0xc2448c85070206 0x32442281d9124a 0xccc2058ba48193 0x37e00a843f0882) (w 0x9ac3a582270889 0x1b0424886068207 0x13c32f41118cbe 0xbc4139813d0eea))) (q (q (w 0x27ec7478184809f 0x4f60a581ff0896 0x34409e80f71a39 0x2140d1804f0a4a) (w 0x106c20581ff0d22 0x9cc13b841507ca 0x3de10d8016809f 0x544a188910a5a)) (q (w 0x177c088800b0022 0x1054178804f0492 0x1a44139838b0836 0x1c443fa404f83fe) (w 0x87c499411192ba 0x1ea09ec9291116 0x13e02781cf8816 0x250c448821710dd)))))))) (q (q (q (q (q (q (q (w 0x2614514894483b3 0xed451441f191ae 0x9ac6e7864103e7 0x105402780ad15fa) (w 0x8a0fac2f107da 0x1f040f942118d2e 0x1a44205893f05e2 0x40540fa8211009e)) (q (w 0x13e0e781f5082a 0xe2471e804111fd 0x9cc32f84c50bba 0x106c63282f101be) (w 0x13c36d86910e42 0x18aa020c1cf0716 0x2eac2058afd0d2e 0x444348804106ea))) (q (q (w 0xdcc39940418d22 0x13e1c8839501fe 0x3d206fc0150235 0x23a088c33d010e) (w 0x368c6c7408f832a 0x12b208dc0050022 0x58427886a114d2 0x179c22f80b91456)) (q (w 0x32ac469416188a6 0x73e2f382af1e5a 0x25220e9c22503a5 0x74e07081d31d76) (w 0x214444a821510e5 0x8467f688b883eb 0x258208ac5e70229 0x332a10dcc3d043a)))) (q (q (q (w 0xbc824421d8b36 0x1bc1e59048805f 0x8b601788d300da 0x36144aa83f72091) (w 0x179c321813107fa 0x253413f836f05c6 0x3941238913045a 0x234c6fb80ab00da)) (q (w 0x2b6c47c84d3005e 0x8b604886ad1bde 0xc843d88b1b0d61 0x179c655422f9eaa) (w 0x60602481808487 0x1c62122c2530231 0xb9416442498bc6 0x9e627d86ae84e7))) (q (q (w 0x8a14cc60700fd 0x15440df42a99a4a 0x10fc12582c30c0e 0xac62f48ace8497) (w 0xbea161c6a10045 0x1124228844d1a92 0x5b411f816e85a7 0x3bd41cd423f896a)) (q (w 0x256a13bc2770792 0x3e940f942df8e2a 0x1aec66d8641199a 0x4c41bb41f38d0a) (w 0x2d44ff42eb9706 0x10e421a8b3c85db 0x212c040895e85f7 0x22c4012820f0426))))) (q (q (q (q (w 0x960ff89410866 0x21b4447821718cd 0x257c42582dd1aae 0x270c048809b1162) (w 0x1d043eb830501e2 0xbec40288030f6a 0x1a844b1895704fe 0xc8421b84350d3e)) (q (w 0xbb44b588fb1282 0x2082040c9ff059a 0x13ec425824d20ba 0x270c26d809b12be) (w 0x10d407888b109c2 0x8a078c433086e 0x2de417d89630d3e 0x25ac39180f10fa6))) (q (q (w 0xb0c4ab40f185da 0x23ec04082cd01e2 0x20416f892a8103 0x2060ca80231c1a) (w 0x37640c78ee10cc1 0x1a9c16a83c30776 0x13ec17540f1866a 0x39dc061418f8b7a)) (q (w 0x947af424d8682 0x4c40ae827b1162 0x5dc02283a50746 0x1a8c47d83210e46) (w 0x245403a894113fe 0xb0e176896b0102 0xb0c1e483d301c5 0x362161c081122a)))) (q (q (q (w 0x4c40ae88b1004a 0x1a8c47d82c30756 0x10d4391817713fe 0x24540228075086e) (w 0x23ea012c2cd0102 0x103407583e101b2 0x55c0ae87a91162 0x10dc21a815102be)) (q (w 0x3660988081122a 0x55e4ab85e502ed 0x36606c8081122a 0xb0e1b686310599) (w 0xab416183bd01c5 0x3641b68045074a 0x257a071c081122a 0x160c4e184db0f86))) (q (q (w 0x190c4018a130fae 0x22c07189631856 0x10e421b8435032a 0xdb413d802512e6) (w 0x11406c83a5075a 0x25ac2698081122a 0x20448a815705da 0x9438a892a804b)) (q (w 0xf3478e402592b6 0x22c126408184ee 0x38e1e6800881b3 0xeac14581c90e49) (w 0xe84022819502be 0x17c167838d0102 0xf1c78e408180ea 0xb3c1d080811802)))))) (q (q (q (q (q (w 0x17ba040c05f071a 0x98a0abc20b0766 0x72616c82cf1dea 0x7f2126c6730e49) (w 0x51c14f42c38162 0x39c7914147946e 0x7240a983a881cf 0x114a14fceff05b2)) (q (w 0xb7e345867106f6 0x98a040c2cb0101 0x3d6440b857b06b6 0x432165c44d13f6) (w 0x2912126c195049a 0x22fc160812b01d6 0x56c7bf82a901d7 0xb5408c813102be))) (q (q (w 0x98c0ca82cb037a 0xbae4b682d9049a 0x291435080911721 0x22fc09b820d01d6) (w 0x2664165887b0582 0x654175857f171e 0x1134126826308ca 0x4647bf892512da)) (q (w 0x3ae16c81bd05aa 0x31635080c51721 0x3cc3ca82230bb5 0x244058830710b2) (w 0x14412b42239332 0xa6c04682ab080a 0x88c01d81fb091a 0xb047bf80eb018a)))) (q (q (q (w 0x113c16a8119059e 0x160c165887b037a 0x16042bf8dc3171e 0xb64131846505d6) (w 0x1134126819512da 0xb5416c81bd0102 0x24941d6829e8077 0x27343d58fe3084a)) (q (w 0x22fc095831b1ad6 0x25444b682d50232 0x409c42c4051913e 0x7dc0fe81ff0162) (w 0x14408b826302b6 0xb64160840d07f6 0x26044b682d50232 0x101420e89b912a2))) (q (q (w 0xec16f8195131e 0x22ba01dcd2512da 0xc9c43588490412 0x22cc858886e80a3) (w 0x89c63b89c48103 0x3ae15d8022811b 0x78208bc3530af5 0x6f601281e51fea)) (q (w 0x162c02d8af711e9 0x31c72f41fd8c86 0x38e13b80e2818f 0x782063c0c705dd) (w 0x22104c3931582 0xf044dc4223880e 0xd940c68c0b07a2 0x41b403a89510416))))) (q (q (q (q (w 0x22fc0a98131073a 0x89e0a8887b02ba 0xd941d6818d1815 0x54c098906d0736) (w 0x25440ae88bf0416 0x5460a8887b00ea 0x6540a88c33044d 0x3c022903082a3)) (q (w 0xa2c2058222801f 0x1140a1836d173a 0x41b400781510576 0xcd470682a0801f) (w 0x6544b68261021a 0x51c150410d801e 0xff403580730796 0x436007810d05b2))) (q (q (w 0x3c543cc80a10005 0x3fc1b9831906b2 0x2ac452f8395009e 0xc347f18be10f56) (w 0x7fc4c083d11372 0x31415182ad0232 0x6ec770825303f6 0x254420684070816)) (q (w 0xaec01d840507fa 0x3c49289a311d2 0x1c002827b07da 0x15fc2c180310032) (w 0x65408680350072 0x2ba00cc413004a 0x3f8c23a40319456 0x1e243dd87bf0c1a)))) (q (q (q (w 0xc1c18e83190592 0x2de43c987ab060a 0x35ac3b78771139a 0x4ac0188254806b) (w 0x4644d58f7f006a 0x227c18d8a370796 0xff453f806b00e6 0x1a2420288bf12a2)) (q (w 0x1fdc4c7803b00ae 0x6544b6835b06a6 0xfb4331800f124a 0x2164018812a8073) (w 0x4647bf818b006a 0x1ac44f831b146e 0xff4186895114fe 0x263c1ed8311080a))) (q (q (w 0x15c34482d9117e 0x3c492819512da 0x26ac01c83ed0cc6 0x1ce3508f82809f) (w 0x100c1fe8db11fcd 0x3dfc095815712a2 0x22fc69c887b0232 0x4c40aa810b028a)) (q (w 0x1fdc6928981033a 0xe41708335009e 0x6400789250826 0x13e01d83fc8073) (w 0x6ea050c46d0181 0x1c00280c1881a 0x290c62740c58072 0x370c5c789b91332))))))) (q (q (q (q (q (q (w 0x1b6c3ea410b92da 0xd9c4dc83870df6 0x27b4085844d0d16 0xecc10b84250f5e) (w 0x160c44f896d10f6 0x2dbc00e902c8217 0x16844cc816510b2 0x58c0248a891ada)) (q (w 0x102c004812d0216 0x46444f8581080e 0x94c0d8815b1bf6 0x24940ca89a3018a) (w 0x260401c8007001e 0x25441ed808b009e 0x16ea00ec025080a 0x1fe429c8499013e))) (q (q (w 0x182c30682e10cfa 0x27241f186270c8a 0x3f8c3d587af0fbe 0x6c40fd889f03fe) (w 0x198c49281951346 0x4647bf818d1356 0xe4050800f146e 0x26e406080250032)) (q (w 0xcc229868b06ce 0x7422a8465006e 0x22c1ed840512a2 0x1c002896d131e) (w 0x6601d804f0072 0x46a00ecd252089 0xcb419a868b06f6 0xd2019c69f01e2)))) (q (q (q (w 0x2544206889f0636 0x22fc38883ed080a 0x15c492812b006b 0x26ac1af896d04ca) (w 0x2d7201bc00f1efe 0x52c43d83b3042e 0xe600789250262 0xfdc0ff807d1371)) (q (w 0x254401c8d8518b2 0xdc2068405113e 0xb3435181191efe 0x263c4b682650066) (w 0xec0078925032a 0x7400c835f06a2 0x2baa019c413208a 0x25445b7832b03fe))) (q (q (w 0xfe420282c303ee 0x35fc08c8f7f0232 0x3c0ca896d04a6 0x104c822801d0032) (w 0x2dfa01bc033000a 0x143518e35066e 0xe442d0830c8073 0x1dbc22a873b0afe)) (q (w 0x35ac636887b0262 0xc6c24f832f025e 0xd44a8889f206e 0x3dfc0958405081a) (w 0x263c4d58037117e 0xd444c0800f124a 0x6401980390232 0x4114209803b003a))))) (q (q (q (q (w 0x6682282bb032a 0x90468482b90309 0x352200ec1230b36 0xebc1f540338b56) (w 0xcc1524035873e 0x72a019c24102f2 0x6483640378bbe 0xe6012872e8033)) (q (w 0x1cd2001c0250005 0x9439b403b804a 0x13e01289f48093 0x1dca02bc0250f79) (w 0x94393407d804a 0x2860128d42813f 0x12e2060c0251f81 0x940d540c5804a))) (q (q (w 0x406012810081e3 0x207cc02501f1 0x9411f4001804a 0x42e0ad8b66804b) (w 0x56207ec1db01f9 0x76c0b3410d8386 0x3f607e82108237 0xefa095c5e3210d)) (q (w 0x17847cf41439a16 0x54603a8e2e828f 0x1f208ac11501f9 0xe4c36e8357013e) (w 0x1a1c147819a80fb 0x6540bb409f8a22 0x55e010811882a7 0x82c4cc861b10f5)))) (q (q (q (w 0x25b40c382510426 0x3e20acc951117e 0x17d423e801b0b82 0x2a3c0b7816d0be2) (w 0x82402c87a30ebe 0x4dc1068bdf0726 0x6c0d3802481f3 0x78453685f10bea)) (q (w 0x1d7c5648a8f02de 0x1b1200dc137041a 0x3ec2a681210eaa 0x961b9820d02da) (w 0x170423d807d0201 0x17c42fa81a7003e 0x27343f981e114da 0xdcc012875b0ec2))) (q (q (w 0x1e8c59886fd072a 0x4dc07c801b105a 0x1bda00dc58b041a 0x4c42c18397141e) (w 0x53200fcae31e6a 0x222a012c14f0086 0x86444a8715080a 0x90c83f407d882e)) (q (w 0x17ac08a813e81f3 0x74203ec07d082e 0x238207dc2af032a 0xfb46ce8e13175a) (w 0x1d2c08ac243032a 0x225c10a88530243 0x1f40e381ff082e 0x208468d830e827f)))))) (q (q (q (q (q (w 0x70400a8165832a 0x59c157907e82cf 0x59e0ff8243027e 0x59c5b3815501f1) (w 0x3e620281ff027e 0x4fc07c801102c9 0x211c10a888a81f3 0x6bc0fa871502ab)) (q (w 0x59607c807d038e 0x71c07c82150889 0x325c0aa416780fa 0x2ee43028591084e) (w 0x1f40e3808b0256 0x7e405f81670022 0x4fc07c8165032a 0x85444f40bf83fe))) (q (q (w 0x143c846412b90b2 0x55609f81ff006e 0xbfc0678c910215 0x3e417e813f02aa) (w 0x85444840bf817e 0x1f40e380bf109a 0x10fc1d840bf81f2 0x2fa07cc0750882)) (q (w 0x2fe1228405082e 0x165c5c78e5317b1 0x394a085c8b3032a 0x65408586031646) (w 0x6542cb8b228217 0x6541878602827f 0x8044488aa702ab 0x3f409f81ff0216)))) (q (q (q (w 0x2fc03e81c7082e 0x1f420b8bf080fb 0x2e7c662407d817e 0x166c301808b0496) (w 0x7fc03e80bf832a 0x42e0a786ea81fb 0x25846f582071e79 0x42642aa857a827f)) (q (w 0x357c09f4165832a 0x105c07e807d082a 0x604004413f8822 0x35c20b3c14f07ae) (w 0x3f607e813f082e 0x12e2cf814f0095 0x86a09fce0d2065 0x7fc5db813f082e))) (q (q (w 0x59c20b812c827f 0x4a4067412d800e 0x1054208813f025a 0x1ac0a581b3017e) (w 0x3f43ed81ff150e 0x3902094c07d032a 0x4140098d5d07ba 0x90c202841520fe)) (q (w 0x1ac0a584110252 0x3f43ed81ff150e 0x399a009c07d032a 0x654265407d964e) (w 0x214683810281fb 0x3f4058c0130162 0x6540ad81f7004e 0x166c05840fd83fe))))) (q (q (q (q (w 0x56c0ff80fd029a 0x7fc0ca81fb004e 0x8b4095402782b6 0x6c4033866f032e) (w 0x7ec0fb87590116 0x7fc0ca8243167e 0x56c00580070026 0x85444640b1804e)) (q (w 0x90a07ed06f1092 0x884135410583fe 0x19c0588129888a 0x41400980270eb2) (w 0xacc1788008804f 0x119459440b181ea 0x22404384530012 0x428407640878016))) (q (q (w 0x7fc0ca8c18820b 0x182440b8d488257 0x7fc0ca812b14a6 0x4ae013800b0026) (w 0x18246a480470209 0x654095807f00a2 0x9c005801303fe 0x7fc0ca8298808f)) (q (w 0x12a082c0270026 0x2c3048d4903aa 0x60c09380868097 0x294c02180250312) (w 0x11c082814f0096 0x96013801303fe 0x1540a7804302c9 0x4c0ff802508b2)))) (q (q (q (w 0x2652012c027000e 0x20c08540479e76 0xd0c004812504ea 0x3d42d0814f0222) (w 0x27ec04481ff0086 0x166c52981a30016 0x260098027004a 0x3d44bd80b11d61)) (q (w 0x2240ff80ed0166 0x1e42025ca530346 0x9fc017830507c6 0x11a017c0910c86) (w 0x12c015802f01d6 0x29c0ca800902b2 0x46407a83170b42 0x7fc02180ed0166))) (q (q (w 0x68c00589fb0112 0x942cd801314a6 0x2dc0284009804e 0x2403f802588b2) (w 0x26013800b0026 0x1542cd8d490c05 0x7fc0ca805114a6 0x123c013800b0026)) (q (w 0x2e2c725402f8012 0xa4017804300fe 0x2c0098195005a 0x92014c009004e) (w 0xb6013800b0026 0xc4c18a82b3180d 0x49c0df8420805f 0x60c004800b032a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc016859b029e 0x53c2cd81650052 0xa400381ff005a 0xa63bd874a8013) (w 0x103400980270012 0x4c01380090346 0x9e51584f48013 0xb60ca8b8f0211)) (q (w 0x2b8c10e82211b3d 0x10fc0088943109a 0x10e0048013032a 0x11e00980fd00cd) (w 0x52c2cd81ff0529 0x14600880b68097 0x514684801d1d21 0x762cd800903fe))) (q (q (w 0x1f9c00b820f11a5 0x21e2d080c28107 0x33aa044c1950b01 0x20401240a7832a) (w 0x2c6009807f0103 0xfd2076c1450339 0x148c2308b8f02ba 0x3d60ca86050c06)) (q (w 0x22c2eb81d92119 0x19c09480f50ba6 0x344058801303fe 0x27840b040b18026) (w 0x4f205cc1950172 0x3b483f822b192e 0x1d2c10f81030172 0x3ac571802304d6)))) (q (q (q (w 0x4c0ff81950366 0x2e6058814b0012 0x2c94552808b0265 0x6540a580b90b36) (w 0xc6a05cc0b103fe 0x4c0ff8195036a 0xa4058859b0172 0x6a2014c0130172)) (q (w 0x181a058c0290026 0x3cd40ff853d1c96 0x81205cc59b032a 0x3cd405c87e7023a) (w 0x166c0048013032a 0x7430340b98162 0x166c05c80550106 0x2400981ff032a))) (q (q (w 0x2c400980810162 0x2c40b18024803b 0x206009801d0022 0xc6c05880510039) (w 0x166c08440518026 0x340288055032a 0x7400880b10102 0x2e2200ec01303fe)) (q (w 0x4646ce82e305f2 0x4c40fc809104a6 0xa40fb815d0056 0x88400e81ff032a) (w 0xac11689508057 0x1bc036814b00ce 0x2efc0fc81f701ca 0x367400981950372))))) (q (q (q (q (w 0x74129811903fe 0x32b478b402b8052 0x9c4136826f0442 0x94c0218017019e) (w 0xa400e8d9d11a6 0x5e004801303fe 0x65a021c04b0039 0x234c00b8043081a)) (q (w 0x367400480130056 0xae014801d03fe 0x7400b808b1d51 0xb4c01640178056) (w 0x2efc0fb814b008e 0xac00b80110372 0x7fc014801d032a 0xedc83a8e64802f))) (q (q (w 0x5c15888d30492 0x7fc014801d1b3a 0x3da015c0090026 0xac0cb88070086) (w 0x4c00b82b111a6 0xa400e8d9d0012 0x50c0fb401783fe 0x74c042814b022a)) (q (w 0x2400981ff032a 0x2600b8029003a 0x1d6407d8225039d 0x5c0048d0701c2) (w 0x7fc0098029003a 0x4e34583668013 0x160200bca2b0115 0x760ca857f144e)))) (q (q (q (w 0x2092014c04f0a6d 0x7c2015c82f1746 0xb64be89850c86 0x10e30680490ff5) (w 0x23a2023c2bb15f9 0xda2024c2590602 0x31a025c56306fa 0xca4046404f8d2e)) (q (w 0x1804340827880a3 0x1bf436d85830e42 0x1ec44f68b1b1dce 0x65432184250f5e) (w 0x19e25f817480ab 0x1b60ca82910751 0xba037c0b515f9 0xa44351806d0832))) (q (q (w 0x11dc22281190166 0x8a4497815f182e 0x6540568afd051a 0x167c1c7907e805f) (w 0x5c3508d750062 0xe0c57e808b199a 0x3d1c06f4017832a 0x5c401888cf0246)) (q (w 0x134173892f0d42 0x5c20c841b1c32 0x21a42228383047a 0x2444174801b00a2) (w 0x43457e818d005e 0x15244668935125a 0x24c42db85b900de 0x65402380ad0236)))))) (q (q (q (q (q (w 0x3e3444c881c8037 0xa34010892f0232 0xba402a402f95fa 0x24b405b8847005e) (w 0x11c82080ad0c86 0x152400d89330bae 0x430a00dc11b00de 0x76c146811f099e)) (q (w 0x1c54037898f15fa 0x324c2bf402f832a 0x1bf43fd85830c1a 0x4ec4e489ed0142) (w 0x2d743d587af0262 0xbc0be803f1fc6 0x104c037898f0c86 0x11c82080ad1492))) (q (q (w 0x65438a88dd07e2 0xcfc703401b8036 0x27bc212402f96ae 0x12ac19e90be8063) (w 0x141414986bd088a 0xe9c626800509f6 0x2bf43428697051a 0x22c73a404d832a)) (q (w 0xdd412e890f0886 0x2a543f4804d1266 0x3f5c0f18771139a 0x1a140278ed50232) (w 0x24fc49681db0d2e 0xa344978afd1262 0x3f5c09a404d832a 0x13449d8e0d0232)))) (q (q (q (w 0x65457e81db051a 0x2c6c5478028809b 0x1ec43d985850b12 0x140c3218fe30062) (w 0x244452489350053 0x24dc49f893b009a 0x22c02a4031925e 0x24fc018893300a3)) (q (w 0x40e2018c93b126e 0x2bc133406d8a1a 0xd4c29e8c11031e 0x5c2ee8c6506f6) (w 0x6544fd85eb15fa 0x28ac5788452802f 0x14f40254081832a 0x2041a9834507b6))) (q (q (w 0x278c05d89fb002e 0x5e0ca8afd0d42 0x2904025c3e30f5d 0x5c08c827f0107) (w 0x5e321806d088a 0x2bf405a82a90061 0x11c00d804d05d2 0xa0422f890e8063)) (q (w 0x1a6c30b837b1676 0x14532404d832a 0x97425e8c430506 0x28241a28b8d08a6) (w 0x13c47e802f16ae 0x22c76a86970d0a 0x6b442a4005832a 0x114a036c99510ee))))) (q (q (q (q (w 0x27c22f8bbb022e 0x1a6c17a804d003a 0x133c0ab401d832a 0x414c57e8005001e) (w 0x1eac7f14005851a 0x3e05681e3139a 0xce458a81f31fa1 0x13635180410d0a)) (q (w 0xa638a89890051 0x41b401480510e95 0x26408c8445009a 0x292457e90530152) (w 0x3c38a895d015a 0x41040028fb1007e 0xa600d8031008e 0x27340f081310039))) (q (q (w 0x1bf200ecfe30f56 0x5c1858e1b0056 0xfc7d8871512ba 0x51a00bc0ad0c86) (w 0x6cc5bb859b154e 0x257482080170e96 0xfc605830b0262 0x7483680050e2a)) (q (w 0x3ec400780910052 0x11c01880ad000a 0x2dd422940058036 0x14135400f93f6) (w 0x24ba002c07b0012 0x22c0434017819a 0x4c42180c28037 0x137c22b80568027)))) (q (q (q (w 0x1dc42508a950f9a 0x1d8a00ec1e509da 0xa609781e707de 0x10a015c0210045) (w 0x2784040403184be 0x190c4ea8306807f 0x410483680ad164e 0x10e09d81dd0062)) (q (w 0x28c3d080311435 0x2c9c03c8643072e 0x10c820906d015a 0x6940d083f107e6) (w 0x10e38a870f0cc6 0x2a403b8cef17d5 0x1360ca89772192 0x188c18382c50061))) (q (q (w 0x1dbc3b88b790f26 0xfc222405183c6 0x1a840288091012e 0x2c9c32181b3009a) (w 0x41b43a580ad0616 0x4e409d8ae32082 0x1c5438786630262 0x8c01581190086)) (q (w 0xfe0ca807501d6 0x28c04e83550061 0x190c01483970c46 0x410483680ad164e) (w 0x7843b7873b16f2 0x198c03a8043007e 0x3ac01581190046 0x1d47d887150e1e))))))) (q (q (q (q (q (q (w 0x105c08d40318012 0x2c9c0548028807f 0xa638a8fb120a6 0xc4021c0b50045) (w 0xe541b881008063 0x16413f80a3072e 0x3e0ca800e809b 0x28e404880271b51)) (q (w 0x188c4028741060e 0x1cc5fa82c10c16 0x24b4350800f0946 0x1ec49f893b0c86) (w 0x24dc015811904fe 0x4dc43481b301d6 0x4c403a80311222 0x16e4498400f832a))) (q (q (w 0x15fc2c18ce917d6 0x5c7eb807708aa 0x76c098800f125e 0x24ec03d893f1266) (w 0x2444015811904fe 0x3ac018893700ea 0x1340f2400f832a 0x9e51787a503c2)) (q (w 0x12c403085b30039 0x187452284ed0a8a 0x24bc00b8fd7141a 0x76c331800f0552) (w 0x9fc49d8933126a 0x1d4488802b0232 0x8c0758031126e 0x40a4626400f8012)))) (q (q (q (w 0x1fa418283171262 0x1dc44e68793152a 0x46413f8fd703c6 0x24dc0ed803f1daa) (w 0x24cc03a891101d6 0xc4154892f001e 0x3e0118009032a 0x24b40078a1105b5)) (q (w 0x108200bc0751222 0xb6c0bd80170b36 0x65403a8911001e 0x1cec1dc8394802f) (w 0x6f4508876f10d2 0x188c30687f91262 0x46413f8027100a 0x198c00784131c1a))) (q (q (w 0x1d448888cd125a 0x24dc03d893f0c86 0x654075893b002e 0x36a40d68868803b) (w 0x46413f8f5f03be 0x5c00e892f0042 0x24dc488807b127e 0x3c0758075125a)) (q (w 0xc2c0bd80be802f 0x7600780751f62 0x46420b811b0051 0x7407580751c1a) (w 0x5c69281950e2a 0x7bc2178fc6802f 0x7600b800f0a36 0x7402780671b31))))) (q (q (q (q (w 0x3e03d8017001e 0x3c220843d14f1 0x2bf400480170d2e 0x5e6928afc801f) (w 0x39a200ec195118d 0x4b4136400f801e 0x105400e81b31c32 0x3e6420880ed0296)) (q (w 0x414c836904100b6 0x1d2c0568017001e 0x6543ce81951866 0x1d47d8401d95fa) (w 0x3e200ec01d0043 0x366a00ec01d002a 0x20f444d809b0646 0x24da013c893113e))) (q (q (w 0x21a4423893f079e 0x3e640fe84448053 0x383482989932082 0x8cc03a80290e2a) (w 0x349400e800f046e 0xaec03d8019032a 0x6543ce80230e96 0xa60ca857e803b)) (q (w 0x2b72015c19514c1 0x6546b64031832a 0x1360ca83a6807f 0xa9a028c19500e1) (w 0x6547164057832a 0x16e0ca874680b3 0xad2030c1950999 0x6546914071832a)))) (q (q (q (w 0xce0ca803280e7 0x8a00fc195003d 0xc8c192401d803a 0x414c05684450c86) (w 0x13ec820827f0032 0xfd465e81550232 0x2b4c04786a10d46 0x74007823b00ea)) (q (w 0xd1a007c06f15fa 0xbf4355401d85fa 0x1e617e834c80df 0x3262040c2fd07a9) (w 0xbf402b408585fa 0x21e17e8e0680af 0x239a046c2fd1081 0xbf4030409185fa))) (q (q (w 0x26617e80e880c3 0xba04fc2fd0399 0x24007402f85fa 0x3e0108afd0576) (w 0xe2c17480831251 0x9fc49f8643001e 0x3cc81c88528043 0x286007826a8107)) (q (w 0x8451c83ef06d5 0x1eac4fe832104fe 0x41b40ab90411482 0x2b400480a1076a) (w 0x115409880888043 0x9fc59e802f072a 0x21c30590410116 0x272415481570042)))))) (q (q (q (q (q (w 0x3f8c1da87ab1562 0x8600480ad0142 0x24bc42386431011 0x4a017c9371276) (w 0x1ec01040138116 0x148c5c74021808e 0xde11c8821006e 0x867d880210045)) (q (w 0x39a2023c1490aa5 0x914002c00f000a 0xeb404f83a8810f 0xa244548c010b06) (w 0x140c1cc86431f32 0x5c8299041015a 0x840ae80510142 0x3ac03d8087000a))) (q (q (w 0x211a044c74b20da 0x24fc4978937081e 0x26c023409f802e 0xbc423881d070a) (w 0x24ec49f892f013e 0x3940108005002e 0x2e12017c00f010e 0x84002823900ae)) (q (w 0x2072023c089010e 0x7a46f18f8d0aa6 0x410438a80ad088a 0x2240ae806320a6) (w 0x5c007807901ca 0x840178087000a 0x1ec050804720da 0x24010805f0576)))) (q (q (q (w 0xfb4002c021050e 0x5e0dc8004801f 0x12010c1b70009 0x3c164402f881a) (w 0x15e0078358808f 0x12022c0450009 0xd8c002405f880a 0x21e1b6800480f7)) (q (w 0x12044c40b0009 0x37dc002409f8332 0x28e6ce80048143 0x3c2056c39b0009) (w 0x20400240af801e 0x16602c80048103 0x12058c9e50009 0x24400240b39a0e))) (q (q (w 0x2de1ff80048123 0x1205cc6890009 0x102400240bb880e 0x30e0a98004817f) (w 0x12063c4e50009 0xa7400240cd86fe 0x3460878004819f 0x1206fc3490009)) (q (w 0x26400240e185e6 0x3a61b080048133 0x12076c2470009 0x3c13940f18742) (w 0x3d61168004801f 0x12071c0e30009 0x88c00240f78392 0x3e60ab8022800b))))) (q (q (q (q (w 0x264a077ce4b01dd 0x28e407340fb9192 0x39e19083010606 0x1e2c036800f0321) (w 0x2c6c4cf803b0002 0x9f409c805d015e 0x248c3d88f2304fe 0xed45208eb31616)) (q (w 0x3e419083c504b6 0x96c02488d08003 0xee3c58046801f 0x2522024cab50851) (w 0xb3202dc07500b6 0x3d44a8405d80de 0x8bc05289d680db 0x276c02440758642))) (q (q (w 0x1c8436d82bd03ae 0xbc07d80750d02 0x27b43d589cd0642 0x29043d88b1b0f5e) (w 0x3e403f878705ee 0x4c00c82bb0116 0x5ac4a64049816a 0x1d64578913128a)) (q (w 0xd2c6bd8f23134d 0x2e3c525848b0db6 0x1eac4e682bb0b06 0x2452087af13da) (w 0xbc12740af81f2 0x1c41a980f59c96 0x22c0578cb7194a 0xaec004800d00ea)))) (q (q (q (w 0x3e400987870092 0x19c063804e801b 0x124009800d0032 0xbdc1d680f0801b) (w 0xcc414b404980b6 0x63405b404f9172 0x2a438089230582 0x3e419080c3009e)) (q (w 0x35c86e8098809f 0xc84027805b875a 0x12400c80c301f2 0x3d465b404980fe) (w 0x13e37e8583194a 0x78c098818d0199 0x1d606180f916e6 0x2dc032806b01dd))) (q (q (w 0x3dc04682d706de 0x2b404c808504f6 0x1dbc4f6804f075a 0x37844a6864300ea) (w 0x30c07c88af12aa 0xf6c56980d1004a 0x1240478019008a 0x3400980b50576)) (q (w 0x3e4054807480cb 0x190c027406b8186 0x27b403588bb1186 0x29043d587af139a) (w 0xc8402d802501f2 0xf6c00c808f00ca 0x9407c80c3008a 0x3405a82bb0092)))))))) (q (q (q (q (q (q (w 0x2b2006c0230026 0x290418283ad04f6 0x3b82012c0f90642 0x22404380810516) (w 0x1ec04580d50ad2 0xb340e28e3d017e 0x1eac012404981f2 0x2a43b889cd0f26)) (q (w 0x9606180f900d6 0xbda027c0130045 0x16e00480b50576 0x13e02787870046) (w 0x2b4c07c816900dd 0x4c06c80658b32 0x284721406f809e 0x8e4051824300da))) (q (q (w 0x253413f864306de 0x344a880f90576 0x25540278913128a 0x13a037c0b500de) (w 0x34a027c06f00c6 0x3407680e30116 0x31e404c4063809e 0x22404f82bb1e1e)) (q (w 0x1be02280b901f2 0x5741d283ad00b5 0x18c0278045001a 0xa2c2da803480b7) (w 0x3b404383a5000e 0x1e02280e902ba 0x16e027800d00b6 0x126037804900c9)))) (q (q (q (w 0x21c0f5827b06dd 0x251407c815d00c2 0x254415d894d0c86 0x1c02489551fba) (w 0x1e006804f00b6 0x276c062841f124d 0x32cc4ec854508fe 0x2db42818297014a)) (q (w 0x2c6c3d589fd0642 0x29043d98a8f0f62 0x26744eb83e28093 0x3e448e8dcb132a) (w 0x13c0248284809f 0x29043d786630576 0x1c07c80190012 0x172024c0130f0e))) (q (q (w 0x10c02480f901d6 0xafc76e867c8087 0x1a0401e84990176 0x36c26e82c10c82) (w 0x26c7f08dc90322 0xc8413d8b890a0e 0x15442a403d81f2 0xf47598dd30136)) (q (w 0x2c6c3d58aed13fa 0x3e452087b10e9e 0x1544c2403d8112 0xdc03c803d12fa) (w 0x22c15d80f90032 0x10c003800d016a 0x2400983e70f0e 0xa2c00240078046))))) (q (q (q (q (w 0x5740308031010e 0x22402280b901f2 0x16003800d0576 0x842da82ad0069) (w 0x5740488087074a 0x11400680f901d2 0x8c6928005000e 0x16e45f5400580be)) (q (w 0x26c15b400799d2 0x4e0b980c6801b 0xc600281ed0b42 0xd650685b309d9) (w 0x4c40148583000d 0x32c03b8455006a 0x9fc1548de1128a 0x25544a380f9129a))) (q (q (w 0xc415d89131292 0x26bc7af8984800f 0x2ac479183948053 0x290458587ab0152) (w 0xa61908029076a 0x11da01ac0f90552 0x2a428188ef1896 0xc844ce8993130a)) (q (w 0x25dc0548000806f 0x16dc23b400181f2 0xc8475989231e46 0x274060803a807b) (w 0x2941728001007a 0x13c58d800f01ce 0x1eac3d787b113fa 0xc8401b83b51482)))) (q (q (q (w 0xd409c82a901f2 0x1c15d80310cc6 0xc8475080bc8003 0x248449386430552) (w 0x3e40038001123a 0x12a000c0310576 0x230c520827f0c86 0x22bc45582d11176)) (q (w 0x3e415d80310002 0x431400240018032 0x32c6264007808a 0x134c0128949128e) (w 0x2a5406180f90152 0x1ac4e687e90ee2 0x29c4078804c801f 0x9600289b91332))) (q (q (w 0x190c07883ad1965 0x230c86b832100a2 0x3c45788b91176 0x22400382bb004a) (w 0x3e400080c309a6 0x4c0f64001816a 0x4003c0050b5a 0x19c00e8b14801f)) (q (w 0x6b407c86970d0a 0xdba009c2bb000a 0x4a00ec9510c86 0x25140d6801d0082) (w 0x9fc0078955000a 0x244c00082bb129a 0x67c7e3401381f2 0x1e4c182831701ca)))))) (q (q (q (q (w 0x25c4468d6b0ee2 0x3e40d688490066 0x251c13f8013000a 0xaec07c8913129a) (w 0x33c01640138002 0x14cc24586db06ba 0x1c401481310056 0x22c06a8cb70032)) (q (w 0x6b415d80f90b36 0x4c0078001000a 0x1eac0d6902c804b 0x3a8c4448d6b139a) (w 0x3e4012891b0192 0x4c0078001000a 0x9a4023400f9a4a 0xe43cc878900ae))) (q (q (w 0x25404980ff0006 0x2ac41828a39072a 0xfa40a087ab13fa 0xc7c00382d11186) (w 0x198c00281ad107e 0x9fc45788a50002 0x22ac2098e971176 0x44a001c0f9001e)) (q (w 0x21c163813114f6 0x2c6c3c9830504f6 0x134c002806b0ee2 0x3e407280c31b8a) (w 0x141a08106800f 0x190c06e8cb2801f 0x20fc283800f1186 0x1c45788bb117e)))) (q (q (q (w 0x140d682bb01ca 0x30c0008fdd008a 0x600480f90006 0xe00282a90035) (w 0x40ea000c0010045 0x2c41da88db1e72 0x37a403680ab00a6 0x52c00c812105ba)) (q (w 0x16401f823101f2 0xc01780050002 0x251413f801c800f 0x3e489894d12aa) (w 0x4e56589d70105 0x264c42e85c30019 0x364d789851146 0x170c547853712f9))) (w 0x32cc01387b30c86 0x29544fe83b51482 0x37 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,13020692638),(1,2040002),(2,1589400),(3,594278926303813313446739583008),(4,33),(6,337598327469076807766977748536344537587744),(7,5030631862445306798861609456893999),(9,2765619113909890019132234565772547255865712672),(11,10671579275),(12,1966192),(13,1471367844482638625935271484516954386765528380857995616288),(15,58939598340753745049436198),(16,10671579283),(17,234),(34,1499315),(47,193),(52,299615645461932318730632953888),(57,824246703410585742),(61,15168323767),(62,747788327763976679284408008751),(83,118760544854169),(89,10671595673),(90,1974507),(102,12282183830),(111,12282093703),(112,13356163207),(114,1080969473349263407),(117,231),(121,1080987069696835665),(124,46),(168,74960558977053760920043654),(201,1999043),(257,123709555327136),(340,207),(368,15168323762),(512,16711958738),(625,1917123),(1019,1080944184179867760),(1236,1013423728632258713),(1278,3383599),(1322,1020099166546597742856454406176),(1729,1121496924475826326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576215 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x222449085c300d1 0x27f403e801b1232 0x64009800d14aa 0x39400080050166) (w 0x3e4075800f01e6 0x241548003000e 0x80a001c023016a 0x8d44d480050b36)) (q (w 0xe00280010006 0x384039817f014d 0x5c010815101be 0x52406683a51b06) (w 0x140008003008a 0xe220800180be 0x2002c00b0001 0x440004007887e))) (q (q (w 0x2e00a80008013 0xd444ba8643003d 0xb84200827f0db6 0x1fdc03d89170326) (w 0xc00080eb12ca 0x140058009000e 0x2d4271400381f2 0x10006)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h61 h94 h95 h107 h109 h114 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,Z778,(R u94 Z1528 94),(R Z2482 u128 128)⟩,⟨⟨(R Z272 u2 2),Z3940,(R Z272 u2 2),(R Z272 u2 2)⟩,Z937,(R u34 Z1814 34),Z2753⟩,⟨⟨(R u1 Z423 1),(R Z4024 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1151 u31 31) u55 55),Z2016,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z612,Z4110,Z612,Z612⟩,(R u94 (R u82 Z1325 82) 94),(R (R u107 Z2222 107) u123 123),Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R u1 Z101 1),(R u1 Z101 1)⟩,Z794,Z1623,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z316,Z3958,Z316,Z316⟩,Z969,Z1877,(R u127 Z2846 127)⟩,⟨⟨(R Z484 u2 2),Z4044,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1191,Z2051,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z630,Z4143,Z630,Z630⟩,(R Z1388 u95 95),(R u107 Z2259 107),Z3577⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3899,(R Z165 u2 2),(R Z165 u2 2)⟩,Z816,(R u98 (R u65 Z1695 65) 98),Z2647⟩,⟨⟨Z342,Z3978,Z342,Z342⟩,Z1023,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨Z539,Z4065,Z539,Z539⟩,Z1226,(R Z2115 u109 109),Z3339⟩,⟨(R Z669 u109 109),Z1413,Z2331,Z3639⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3919,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R u65 Z859 65) 82),Z1778,(R Z2699 u114 114)⟩,⟨⟨Z384,Z4000,Z384,Z384⟩,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),(R u126 Z2992 126)⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,Z1273,(R u98 Z2163 98),Z3439⟩,⟨(R (R Z747 u31 31) u47 47),Z1440,(R u127 Z2416 127),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,Z782,(R u94 Z1534 94),(R Z2487 u128 128)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,Z950,(R u98 Z1829 98),Z2783⟩,⟨⟨(R u65 Z441 65),Z4029,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1158,Z2025,(R Z3123 u128 128)⟩,⟨⟨Z616,(R Z4125 u109 109),Z616,Z616⟩,(R u94 (R u82 Z1332 82) 94),Z2240,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z804,(R (R Z1631 u31 31) u64 64),Z2621⟩,⟨⟨Z320,Z3963,Z320,Z320⟩,(R u18 Z983 18),(R Z1899 u109 109),(R u127 Z2852 127)⟩,⟨⟨Z501,Z4050,Z501,Z501⟩,Z1202,Z2055,Z3318⟩,⟨⟨Z634,Z4153,Z634,Z634⟩,(R (R Z1392 u95 95) u123 123),Z2266,Z3613⟩⟩,⟨⟨⟨Z175,Z3903,Z175,Z175⟩,Z821,(R u98 Z1731 98),Z2678⟩,⟨⟨Z346,Z3983,Z346,Z346⟩,Z1048,(R u98 Z1944 98),Z2946⟩,⟨⟨Z544,Z4070,Z544,Z544⟩,Z1230,(R u34 Z2132 34),Z3359⟩,⟨Z701,Z1424,Z2342,Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3924,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z894 18),(R u107 Z1790 107),Z2710⟩,⟨⟨Z396,Z4009,Z396,Z396⟩,(R u18 Z1095 18),Z1990,(R u126 Z2998 126)⟩,⟨⟨Z574,Z4094,Z574,Z574⟩,Z1282,(R u107 Z2200 107),Z3458⟩,⟨Z751,Z1445,(R u127 Z2428 127),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,Z786,(R u126 (R u94 Z1539 94) 126),(R Z2537 u114 114)⟩,⟨⟨Z300,Z3948,Z300,Z300⟩,Z960,(R u98 Z1839 98),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1179 u95 95),Z2040,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z620,(R Z4130 u109 109),Z620,Z620⟩,(R (R Z1363 u31 31) u59 59),(R u107 Z2250 107),Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,(R (R Z1657 u95 95) u128 128),Z2633⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z512,(R Z4055 u109 109),Z512,Z512⟩,Z1213,Z2059,Z3323⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,Z1398,Z2275,Z3617⟩⟩,⟨⟨⟨Z186,(R Z3908 u109 109),Z186,Z186⟩,Z825,(R u98 Z1739 98),Z2682⟩,⟨⟨Z350,Z3987,Z350,Z350⟩,Z1059,Z1955,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u107 Z548 107),Z4075,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1235,(R u98 Z2148 98),Z3397⟩,⟨(R u94 Z709 94),Z1428,Z2368,Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3928,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z903 82),Z1799,Z2733⟩,⟨⟨Z403,Z4013,Z403,Z403⟩,(R u94 (R u82 Z1113 82) 94),Z2006,(R Z3015 u114 114)⟩,⟨⟨Z593,Z4098,Z593,Z593⟩,(R u18 Z1290 18),(R u107 Z2209 107),Z3464⟩,⟨Z763,(R u61 Z1466 61),(R (R Z2458 u47 47) u64 64),Z3763⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z790,(R u126 (R u94 Z1545 94) 126),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z309,Z3953,Z309,Z309⟩,Z964,Z1852,(R u127 Z2837 127)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1184,Z2044,(R u126 Z3220 126)⟩,⟨⟨Z625,Z4137,Z625,Z625⟩,Z1369,(R u107 Z2255 107),Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,Z812,(R u34 (R u1 Z1669 1) 34),(R Z2642 u123 123)⟩,⟨⟨Z335,Z3972,Z335,Z335⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R Z2906 u128 128)⟩,⟨⟨Z524,Z4060,Z524,Z524⟩,Z1218,Z2064,Z3328⟩,⟨⟨Z658,Z4163,Z658,Z658⟩,Z1404,(R u61 Z2296 61),Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z833 1) 18),Z1765,Z2692⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,Z1069,Z1971,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,Z1260,(R u98 Z2157 98),Z3424⟩,⟨Z719,Z1433,(R u126 Z2374 126),Z3688⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1810 34),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2010,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z603,Z4105,Z603,Z603⟩,(R u82 Z1316 82),(R u107 Z2218 107),Z3491⟩,⟨(R Z774 u95 95),(R u94 Z1479 94),Z2465,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3791,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z779,(R u94 Z1529 94),(R Z2484 u128 128)⟩,⟨⟨Z275,Z3941,Z275,Z275⟩,Z941,(R u98 Z1826 98),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1153 u31 31) u55 55),Z2019,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z613,Z4111,Z613,Z613⟩,(R u82 Z1328 82),Z2223,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,Z795,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z317,Z3959,Z317,Z317⟩,Z970,Z1881,(R u127 Z2847 127)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1192,Z2052,(R u127 Z3260 127)⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R (R Z1389 u95 95) u123 123),Z2261,Z3578⟩⟩,⟨⟨⟨Z172,Z3900,Z172,Z172⟩,Z818,(R u34 Z1723 34),Z2652⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,Z1025,(R u98 Z1938 98),Z2912⟩,⟨⟨Z541,Z4066,Z541,Z541⟩,Z1227,Z2117,Z3341⟩,⟨Z671,Z1414,Z2333,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3921,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z862 65) 82),(R u107 Z1780 107),Z2700⟩,⟨⟨Z385,Z4006,Z385,Z385⟩,(R u18 Z1082 18),Z1985,Z2994⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,Z1274,Z2166,Z3445⟩,⟨(R (R Z748 u31 31) u47 47),Z1441,(R u127 Z2418 127),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,Z783,(R u126 (R u94 Z1535 94) 126),Z2488⟩,⟨⟨(R Z294 u66 66),Z3945,(R Z294 u66 66),(R Z294 u66 66)⟩,Z951,(R u98 Z1836 98),(R u126 Z2787 126)⟩,⟨⟨(R u65 Z443 65),Z4030,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1159,Z2028,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z617,(R Z4127 u109 109),Z617,Z617⟩,Z1341,Z2242,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,(R u94 Z1643 94),Z2627⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,(R u82 Z997 82),(R Z1900 u109 109),Z2855⟩,⟨⟨(R Z509 u66 66),Z4051,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1210,Z2056,Z3319⟩,⟨⟨Z643,Z4154,Z643,Z643⟩,(R (R Z1393 u95 95) u123 123),Z2267,Z3614⟩⟩,⟨⟨⟨Z176,Z3904,Z176,Z176⟩,Z822,(R u98 Z1732 98),Z2679⟩,⟨⟨Z347,Z3984,Z347,Z347⟩,Z1051,(R u98 Z1948 98),Z2947⟩,⟨⟨(R u107 Z545 107),Z4071,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1231,(R u34 Z2135 34),Z3375⟩,⟨(R u94 Z703 94),Z1425,Z2344,Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3925,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R Z900 u2 2) 18),Z1791,(R u61 Z2720 61)⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,(R u82 Z1103 82),Z1999,Z3001⟩,⟨⟨Z586,Z4095,Z586,Z586⟩,Z1285,(R u107 Z2201 107),Z3460⟩,⟨Z752,Z1446,Z2435,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,(R u94 Z1540 94),(R Z2538 u114 114)⟩,⟨⟨Z303,Z3949,Z303,Z303⟩,Z961,(R u98 Z1840 98),(R u126 Z2799 126)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1180 u95 95),Z2041,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z621,(R Z4131 u109 109),Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),(R u107 Z2252 107),Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z809,Z1659,Z2636⟩,⟨⟨Z332,Z3968,Z332,Z332⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1214,Z2060,Z3324⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,Z1400,(R u61 Z2284 61),Z3618⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3909,(R Z190 u66 66),(R Z190 u66 66)⟩,Z826,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2683⟩,⟨⟨Z351,Z3988,Z351,Z351⟩,Z1063,Z1958,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z550,Z4076,Z550,Z550⟩,Z1236,(R u98 Z2151 98),Z3399⟩,⟨(R u94 Z711 94),Z1429,(R u126 Z2369 126),Z3683⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3930 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z906 82),(R u34 Z1801 34),Z2739⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,(R u82 Z1114 82),Z2007,Z3071⟩,⟨⟨Z594,Z4099,Z594,Z594⟩,(R u18 Z1297 18),(R u107 Z2211 107),Z3465⟩,⟨(R Z771 u95 95),(R u61 Z1467 61),(R (R Z2459 u47 47) u64 64),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,Z791,(R u126 (R u94 Z1546 94) 126),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z310,Z3955,Z310,Z310⟩,Z965,Z1854,(R u127 Z2840 127)⟩,⟨⟨Z460,(R Z4040 u109 109),Z460,Z460⟩,Z1186,Z2045,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z626,Z4138,Z626,Z626⟩,Z1370,(R u107 Z2256 107),Z3560⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,Z813,(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123)⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R u82 Z1011 82),(R u34 Z1923 34),(R Z2907 u128 128)⟩,⟨⟨Z529,Z4061,Z529,Z529⟩,Z1222,(R u107 Z2093 107),Z3333⟩,⟨⟨(R Z666 u109 109),Z4165,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1407,(R Z2298 u47 47),Z3633⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z836 1) 18),(R Z1768 u43 43),Z2693⟩,⟨⟨Z378,Z3994,Z378,Z378⟩,Z1070,(R (R Z1979 u47 47) u55 55),Z2965⟩,⟨⟨(R u107 Z556 107),(R Z4083 u109 109),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1262,(R u98 Z2158 98),Z3432⟩,⟨Z724,Z1436,(R u126 Z2375 126),Z3726⟩⟩,⟨⟨⟨Z249,Z3936,Z249,Z249⟩,Z917,(R u34 Z1811 34),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1121 82),Z2011,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z604,Z4106,Z604,Z604⟩,(R u94 (R u82 Z1319 82) 94),(R (R u107 Z2219 107) u123 123),Z3493⟩,⟨(R Z775 u95 95),(R u94 Z1481 94),Z2474,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R u65 Z24 65),(R u65 Z24 65)⟩,Z780,(R u126 (R u94 Z1530 94) 126),(R Z2485 u128 128)⟩,⟨⟨Z277,Z3942,Z277,Z277⟩,Z948,(R u98 Z1827 98),(R u126 Z2781 126)⟩,⟨⟨(R u65 Z437 65),Z4026,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1154 u31 31) u55 55),Z2020,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z614,Z4112,Z614,Z614⟩,(R u82 Z1329 82),Z2235,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,Z796,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z318,Z3961,Z318,Z318⟩,(R u18 Z973 18),Z1888,(R u127 Z2849 127)⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,Z1197,Z2053,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,(R (R Z1390 u95 95) u123 123),Z2262,Z3579⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,Z819,(R u34 (R Z1729 u2 2) 34),Z2655⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,Z1037,(R u98 Z1942 98),(R u61 Z2919 61)⟩,⟨⟨(R u107 Z542 107),Z4067,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1228,(R u34 Z2128 34),Z3351⟩,⟨(R Z694 u30 30),Z1421,Z2336,Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3922,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z864 65) 82),(R u107 Z1781 107),(R u61 Z2705 61)⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R u18 Z1083 18),Z1986,Z2995⟩,⟨⟨Z569,Z4092,Z569,Z569⟩,Z1277,(R u107 Z2197 107),Z3451⟩,⟨(R (R Z749 u31 31) u47 47),Z1442,(R u127 (R u107 Z2425 107) 127),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,Z784,(R u126 (R u94 Z1536 94) 126),Z2513⟩,⟨⟨(R Z298 u66 66),Z3946,(R Z298 u66 66),(R Z298 u66 66)⟩,Z952,(R u98 Z1837 98),(R u126 Z2788 126)⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1176 u95 95),Z2031,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z618,(R Z4128 u109 109),Z618,Z618⟩,Z1349,Z2243,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,Z806,(R u94 Z1644 94),Z2630⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,(R u82 Z998 82),(R Z1903 u109 109),Z2859⟩,⟨⟨(R Z510 u66 66),Z4052,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1211,Z2057,Z3320⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,Z1394,Z2268,Z3615⟩⟩,⟨⟨⟨Z184,Z3905,Z184,Z184⟩,Z823,(R u98 Z1735 98),Z2680⟩,⟨⟨Z348,Z3985,Z348,Z348⟩,Z1053,(R u98 Z1949 98),Z2948⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,Z1232,(R u34 Z2137 34),Z3378⟩,⟨Z704,Z1426,(R Z2354 u62 62),Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3926,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z901 82),(R u107 Z1792 107),Z2727⟩,⟨⟨Z401,Z4011,Z401,Z401⟩,(R u94 (R u82 Z1107 82) 94),Z2003,(R u126 Z3003 126)⟩,⟨⟨Z588,Z4096,Z588,Z588⟩,Z1286,(R u107 Z2203 107),Z3462⟩,⟨Z755,Z1447,Z2448,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z788,(R u126 (R u94 Z1541 94) 126),(R Z2539 u114 114)⟩,⟨⟨Z306,(R Z3951 u109 109),Z306,Z306⟩,Z962,(R u98 Z1841 98),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1181 u95 95),Z2042,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z622,Z4135,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),(R u107 Z2253 107),Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3872,(R u65 Z128 65),(R u65 Z128 65)⟩,Z810,(R u34 (R u1 Z1663 1) 34),Z2639⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z517,Z4057,Z517,Z517⟩,Z1215,Z2061,Z3325⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,Z1401,Z2285,Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3912,(R Z191 u66 66),(R Z191 u66 66)⟩,Z827,Z1746,Z2690⟩,⟨⟨Z352,Z3991,Z352,Z352⟩,Z1064,Z1959,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u107 Z551 107),Z4077,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1247,(R u98 Z2152 98),Z3418⟩,⟨Z715,Z1430,Z2370,Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3931,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z907 82),(R u34 Z1802 34),Z2745⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,(R u82 Z1115 82),Z2008,Z3091⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,(R u18 Z1302 18),(R u107 Z2214 107),Z3467⟩,⟨Z772,(R (R Z1468 u30 30) u31 31),(R (R Z2460 u47 47) u64 64),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,Z792,(R u94 Z1547 94),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z314,Z3956,Z314,Z314⟩,Z966,Z1866,(R u127 Z2841 127)⟩,⟨⟨Z471,Z4041,Z471,Z471⟩,Z1187,Z2046,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z627,Z4139,Z627,Z627⟩,Z1375,(R u107 Z2257 107),Z3572⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z814,(R u98 (R u65 Z1692 65) 98),(R Z2645 u123 123)⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,(R u82 Z1012 82),(R u98 Z1932 98),(R Z2909 u128 128)⟩,⟨⟨(R Z534 u43 43),Z4062,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1224,(R u107 Z2094 107),Z3335⟩,⟨(R Z667 u109 109),Z1410,Z2329,Z3635⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z838 1) 18),(R Z1770 u43 43),(R Z2696 u114 114)⟩,⟨⟨Z379,(R Z3997 u109 109),Z379,Z379⟩,Z1072,(R (R Z1982 u47 47) u55 55),Z2968⟩,⟨⟨(R u107 Z557 107),(R Z4084 u109 109),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1265,(R u98 Z2160 98),Z3434⟩,⟨Z735,Z1437,(R Z2377 u109 109),Z3729⟩⟩,⟨⟨⟨Z261,Z3937,Z261,Z261⟩,Z934,(R u34 Z1812 34),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z417 1),Z4021,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,Z2013,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,(R u82 Z1322 82),(R (R u107 Z2220 107) u123 123),Z3495⟩,⟨(R Z776 u95 95),(R (R Z1499 u95 95) u125 125),Z2476,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,Z781,(R u126 (R u94 Z1533 94) 126),(R Z2486 u128 128)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,Z949,(R u98 Z1828 98),Z2782⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1155 u31 31) u55 55),Z2021,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z615,(R Z4124 u109 109),Z615,Z615⟩,(R u94 (R u82 Z1331 82) 94),Z2239,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,Z797,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z319,Z3962,Z319,Z319⟩,(R u18 Z981 18),Z1894,(R u127 Z2850 127)⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,Z1200,Z2054,Z3317⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,(R Z1391 u123 123),Z2265,Z3591⟩⟩,⟨⟨⟨Z174,Z3902,Z174,Z174⟩,Z820,(R u98 Z1730 98),Z2673⟩,⟨⟨Z345,Z3982,Z345,Z345⟩,Z1038,(R u98 Z1943 98),(R u61 Z2930 61)⟩,⟨⟨Z543,(R Z4069 u109 109),Z543,Z543⟩,Z1229,(R u34 Z2131 34),Z3353⟩,⟨(R Z695 u30 30),Z1423,Z2338,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3923,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 (R u65 Z866 65) 82),(R u107 Z1789 107),(R u61 Z2708 61)⟩,⟨⟨Z387,Z4008,Z387,Z387⟩,(R u18 Z1089 18),Z1988,(R u126 Z2997 126)⟩,⟨⟨Z573,Z4093,Z573,Z573⟩,Z1280,(R u107 Z2198 107),Z3452⟩,⟨(R (R Z750 u31 31) u47 47),Z1443,(R u127 (R u107 Z2427 107) 127),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,Z785,(R u94 Z1538 94),Z2525⟩,⟨⟨(R Z299 u66 66),Z3947,(R Z299 u66 66),(R Z299 u66 66)⟩,Z953,(R u98 Z1838 98),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1177 u95 95),Z2039,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z619,(R Z4129 u109 109),Z619,Z619⟩,(R Z1362 u31 31),(R Z2247 u43 43),Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,Z807,(R u94 Z1646 94),Z2632⟩,⟨⟨Z330,Z3966,Z330,Z330⟩,(R u82 Z999 82),Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4053,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1212,Z2058,Z3321⟩,⟨⟨Z646,Z4156,Z646,Z646⟩,Z1395,Z2269,Z3616⟩⟩,⟨⟨⟨Z185,Z3906,Z185,Z185⟩,Z824,(R u98 Z1736 98),Z2681⟩,⟨⟨Z349,Z3986,Z349,Z349⟩,Z1058,(R u98 Z1950 98),Z2958⟩,⟨⟨(R u107 Z547 107),Z4074,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1233,(R u98 Z2145 98),Z3395⟩,⟨(R u94 Z705 94),Z1427,(R u126 Z2367 126),Z3670⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3927,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z902 82),Z1795,Z2732⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,(R u82 Z1109 82),Z2005,(R u126 Z3004 126)⟩,⟨⟨Z590,Z4097,Z590,Z590⟩,Z1288,(R u107 Z2207 107),Z3463⟩,⟨Z761,(R u61 Z1465 61),(R (R Z2456 u47 47) u64 64),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3829,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z789,(R u126 (R u94 Z1542 94) 126),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z308,Z3952,Z308,Z308⟩,Z963,Z1850,(R u127 Z2834 127)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,Z1182,Z2043,(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z624,Z4136,Z624,Z624⟩,(R (R Z1367 u31 31) u59 59),(R u107 Z2254 107),Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,Z811,(R u34 (R u1 Z1666 1) 34),(R Z2641 u123 123)⟩,⟨⟨Z334,(R Z3971 u109 109),Z334,Z334⟩,(R u82 Z1009 82),(R u34 Z1917 34),Z2901⟩,⟨⟨Z518,Z4059,Z518,Z518⟩,Z1217,Z2062,Z3327⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,Z1403,(R u61 Z2286 61),Z3620⟩⟩,⟨⟨⟨Z194,Z3913,Z194,Z194⟩,Z829,Z1752,Z2691⟩,⟨⟨Z353,Z3992,Z353,Z353⟩,Z1065,Z1965,(R Z2963 u125 125)⟩,⟨⟨(R u107 Z554 107),Z4079,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1251,(R u98 Z2154 98),Z3422⟩,⟨(R u94 Z716 94),Z1432,(R u126 Z2371 126),Z3686⟩⟩,⟨⟨⟨Z244,Z3934,Z244,Z244⟩,(R u82 Z910 82),(R u34 Z1803 34),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2009,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z598,(R Z4104 u109 109),Z598,Z598⟩,(R u18 Z1303 18),(R (R u107 Z2217 107) u123 123),Z3488⟩,⟨(R Z773 u95 95),(R u94 Z1478 94),Z2462,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,Z793,Z1606,Z2594⟩,⟨⟨Z315,Z3957,Z315,Z315⟩,Z967,Z1867,(R u127 Z2843 127)⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,Z1190,Z2047,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,Z1381,(R u107 Z2258 107),Z3575⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3897,(R Z164 u2 2),(R Z164 u2 2)⟩,Z815,(R u98 (R u65 Z1694 65) 98),(R Z2646 u123 123)⟩,⟨⟨Z341,Z3977,Z341,Z341⟩,Z1021,(R u98 Z1936 98),(R Z2910 u128 128)⟩,⟨⟨(R Z536 u43 43),Z4063,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1225,(R u107 Z2106 107),Z3337⟩,⟨(R Z668 u109 109),Z1412,Z2330,Z3637⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3918,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z840 1) 18),(R u107 Z1777 107),(R Z2697 u114 114)⟩,⟨⟨Z383,(R Z3998 u109 109),Z383,Z383⟩,Z1074,(R (R Z1983 u47 47) u55 55),(R Z2990 u62 62)⟩,⟨⟨(R u107 Z558 107),Z4085,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1268,(R u98 Z2161 98),Z3437⟩,⟨(R Z746 u47 47),Z1438,(R u127 (R u107 Z2414 107) 127),Z3733⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3938,(R Z270 u2 2),(R Z270 u2 2)⟩,Z935,(R u34 Z1813 34),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z420 1),Z4022,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1135,Z2014,Z3111⟩,⟨⟨Z610,Z4109,Z610,Z610⟩,(R u82 Z1323 82),(R (R u107 Z2221 107) u123 123),Z3496⟩,⟨Z777,(R u94 Z1527 94),Z2479,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
