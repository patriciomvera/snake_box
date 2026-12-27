import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335397) (lf 90119) (lf 90119)) (lf 127005875364007) (lf 981897982156300482) (lf 3195139)) (node (node (lf 113810124972175) (lf 1015872) (lf 113810124972175) (lf 113810124972175)) (lf 1360112928808026126) (lf 16309248211) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 3825655847) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 87971601793166) (lf 811075) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 13758980237) (lf 3244303)) (node (node (lf 82209907429036952849055752) (lf 16241279043) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446953) (lf 16443449557) (lf 3178821)) (node (lf 32437673615379) (lf 35737953558553) (lf 8634112179769926238370) (lf 3539313)) (node (lf 53328528777233) (lf 1876169) (lf 130307430383788) (lf 10469507100))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 113813078204559) (lf 3490077)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 14564368537) (lf 3408207)) (node (lf 120409073901723) (lf 103916399648939) (lf 6913024071) (lf 3506557)) (node (lf 811043) (lf 127007486173319) (lf 134156727894194) (lf 100066161770526))) (node (node (node (lf 1171471) (lf 15369453626) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 62128917192721) (lf 3309863)) (node (node (lf 99516071190675) (lf 917605) (lf 99516071190675) (lf 99516071190675)) (lf 4094107701) (lf 990912328639266970) (lf 3244381)) (node (lf 121508719763613) (lf 68723839311917) (lf 62129453998121) (lf 15369109520)) (node (lf 1876141) (lf 13490512009) (lf 2007225) (lf 11678277678)))) (node (node (node (node (lf 155659) (lf 15704342563) (lf 155659) (lf 155659)) (lf 8486285992611741450374) (lf 1679437) (lf 3293443)) (node (node (lf 113811198697607) (lf 14631329882) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688294) (lf 8929206032956583854226) (lf 3506491)) (node (lf 828750302635262088) (lf 3691307031) (lf 121510666338460) (lf 3457387)) (node (lf 18144022470681) (lf 1859779) (lf 1941613) (lf 15369175064))) (node (node (node (lf 9597689991) (lf 11677769774) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 15906611405) (lf 3424531)) (node (node (lf 6493974569610265067656) (lf 119860592590926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14564352199) (lf 3293509)) (node (lf 50031738740763) (lf 12416639157) (lf 827491) (lf 3162487)) (node (lf 53330676293657) (lf 1026937276964864194) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 5033271307) (lf 126456051843126) (lf 5033271307) (lf 5033271307)) (lf 837765199746654370) (lf 114363102445710) (lf 3440927)) (node (node (lf 10403094675) (lf 14630748250) (lf 10403094675) (lf 10403094675)) (lf 133602810945683) (lf 1794139) (lf 3342673)) (node (lf 981886983818403986) (lf 103366643826842) (lf 128108608643271) (lf 85771570872336)) (node (lf 1859747) (lf 5973286983) (lf 68727329415253) (lf 13087522846))) (node (node (node (lf 43432789811215) (lf 133053390143546) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 114912791199944) (lf 3309867)) (node (node (lf 954862087250813074) (lf 1015909) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852171285) (lf 1810525) (lf 3440993)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 1049465172316979368) (lf 133050571571216)) (node (lf 30239724216359) (lf 15638012041) (lf 1908953) (lf 12483584058)))) (node (node (node (node (lf 1597575) (lf 16241279011) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 6241787981) (lf 3514795)) (node (node (lf 927837190414786694) (lf 1597541) (lf 927837190414786694) (lf 927837190414786694)) (lf 96218677297294) (lf 7852466261) (lf 3350935)) (node (lf 972878685320454280) (lf 101167352135846) (lf 1585320401323098192) (lf 3309933)) (node (lf 35736342749209) (lf 630857) (lf 68726792478797) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 11677859886) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 1695823) (lf 3375385)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14497235142) (lf 3260743)) (node (lf 87421711769747) (lf 12416524441) (lf 1876195) (lf 3342711)) (node (lf 88521357598865) (lf 12027628456416746422278) (lf 7852679251) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 12214829110) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 62127843434573) (lf 3178789)) (node (node (lf 14161240211) (lf 15704342624) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 12765561280206010400794) (lf 3178841)) (node (lf 51131384569877) (lf 35738222026805) (lf 127558852821190) (lf 100065222246416)) (node (lf 434217) (lf 7047094345) (lf 16443662517) (lf 10604027934))) (node (node (node (lf 25840603750407) (lf 13825065024) (lf 25840603750407) (lf 25840603750407)) (lf 15906218125) (lf 1728595) (lf 3440943)) (node (node (lf 17044108140551) (lf 133056342933606) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 53332555816989) (lf 3539297)) (node (lf 1302559) (lf 1441187618913452080) (lf 1630362445917470794) (lf 10200834072)) (node (lf 88859811120682653817520134) (lf 50033081278475) (lf 134155989614776) (lf 1335363)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 7315496973) (lf 3211529)) (node (node (lf 26940249612303) (lf 15704342595) (lf 26940249612303) (lf 26940249612303)) (lf 35737416622097) (lf 14832804051) (lf 3473729)) (node (lf 32437673631771) (lf 12282380454) (lf 12986944727638820388896) (lf 3441009)) (node (lf 53330676293663) (lf 1679555) (lf 110016382146554406048989228) (lf 10940022812))) (node (node (node (lf 9740205152083120300038) (lf 12214337590) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827831861259) (lf 1504246261309063182) (lf 3277083)) (node (node (lf 5570207763) (lf 13825441870) (lf 5570207763) (lf 5570207763)) (lf 63225878437907) (lf 53332287332377) (lf 3195211)) (node (lf 120407060603027) (lf 1414163272303001642) (lf 1892455) (lf 3375485)) (node (lf 88521156264080) (lf 15503794375) (lf 7718199347) (lf 10469998620))) (node (node (node (lf 95118293082253) (lf 113262180548666) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 53331750412305) (lf 3309861)) (node (node (lf 46730922074131) (lf 15435874405) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 121510733439131) (lf 3391835)) (node (lf 121506572230805) (lf 68723570860085) (lf 127008761233574) (lf 13087408144)) (node (lf 1417385) (lf 99135754527527676485877768) (lf 843831) (lf 10604118046))) (node (node (node (lf 87420906365063) (lf 15435874368) (lf 87420906365063) (lf 87420906365063)) (lf 26941189316623) (lf 14698586323) (lf 3211569)) (node (node (lf 1253401) (lf 15704490090) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 53332555767837) (lf 3342691)) (node (lf 1288047087694561294) (lf 1597507) (lf 130307900334251) (lf 102264782405656)) (node (lf 100616656707719) (lf 120410416455883) (lf 1711436585662906428) (lf 14630469667))))) (node (node (node (node (node (lf 155655) (lf 1876131) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 1053955576194228418) (lf 3219847)) (node (node (lf 113811198713999) (lf 13825065027) (lf 113811198713999) (lf 113811198713999)) (lf 97318524477583) (lf 14698569875) (lf 3211577)) (node (lf 84628054252200188107194376) (lf 3825655831) (lf 121510733455517) (lf 3342697)) (node (lf 10738720910) (lf 1630403) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 2617434119) (lf 113261375242286) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 14832771277) (lf 3457297)) (node (node (lf 97317584773257) (lf 16241942642) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446929) (lf 14564368533) (lf 3195205)) (node (lf 50029859659795) (lf 35737953542169) (lf 8929260084949279064226) (lf 3277173)) (node (lf 53330676293661) (lf 1745101) (lf 62129722499121) (lf 10469531676))) (node (node (node (lf 900812294115631238) (lf 12214599734) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 114363102478534) (lf 3522845)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 1777865) (lf 3457359)) (node (lf 120409073868947) (lf 103916399648923) (lf 6913024039) (lf 3539325)) (node (lf 1368227) (lf 15503777927) (lf 134156727763122) (lf 102265185058846))) (node (node (node (lf 43431850270731) (lf 126456320278586) (lf 43431850270731) (lf 43431850270731)) (lf 12684992683) (lf 101553310987325458780586000) (lf 3162411)) (node (node (lf 117108257235091) (lf 1876080) (lf 117108257235091) (lf 117108257235091)) (lf 3825639445) (lf 120960977617050) (lf 3318163)) (node (lf 121506572181645) (lf 68723839311901) (lf 13282128667113555558440) (lf 126453501706256)) (node (lf 1876149) (lf 14564335817) (lf 16443580633) (lf 12214255651)))) (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 5436448843) (lf 3326211)) (node (node (lf 113811198828687) (lf 786499) (lf 113811198828687) (lf 113811198828687)) (lf 792729753094504590) (lf 5973385299) (lf 3522875)) (node (lf 972865490711117960) (lf 11437233557518980268054) (lf 121510666272924) (lf 3506539)) (node (lf 18144022470673) (lf 598083) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 15369355310) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 14832738445) (lf 3277077)) (node (node (lf 7674566190327676371080) (lf 13825212494) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318457409680) (lf 14497235142) (lf 3342661)) (node (lf 50031738707987) (lf 12416639145) (lf 860261) (lf 3211639)) (node (lf 53330676293649) (lf 1630279) (lf 1657386792259289136) (lf 10469769244))) (node (node (node (lf 1812062219) (lf 128655075131446) (lf 1812062219) (lf 1812062219)) (lf 1053937981860438178) (lf 113813011087502) (lf 3473695)) (node (node (lf 12013707411) (lf 827488) (lf 12013707411) (lf 12013707411)) (lf 102816619585683) (lf 51133398212635) (lf 3162451)) (node (lf 1286173) (lf 103366643761306) (lf 128108608643239) (lf 86871082516496)) (node (lf 368675) (lf 7047028807) (lf 68727329415221) (lf 113260301500446))) (node (node (node (lf 43433863553039) (lf 12483264570) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 114912791199888) (lf 3326251)) (node (node (lf 954862087519248530) (lf 1876092) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 53332555817045) (lf 3473761)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 1925227) (lf 9664692240)) (node (lf 56628003282983) (lf 1663051) (lf 1908921) (lf 524323)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 7315529805) (lf 3547567)) (node (node (lf 927837191354310790) (lf 1876163) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 5973385237) (lf 3375425)) (node (lf 1269787) (lf 12349530290) (lf 1585320401323098144) (lf 3285391)) (node (lf 53328528793625) (lf 696393) (lf 68726792478765) (lf 10201563160))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 32438747488267) (lf 44535523139599) (lf 3424537)) (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 1769670) (lf 3342663)) (node (lf 102815008792731) (lf 833265998702641304) (lf 1908965) (lf 3449251)) (node (lf 88521223381137) (lf 12027736542807803314182) (lf 7852679219) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 12482773050) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 53331750412361) (lf 3195173)) (node (node (lf 14161436819) (lf 917600) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 1558296054712647706) (lf 3211609)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 127558852821158) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 1103514964915290292) (lf 15369224222))) (node (node (node (lf 43432789794823) (lf 14630469696) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 63228026200147) (lf 3457327)) (node (node (lf 30238650343447) (lf 15436054630) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 68725718605909) (lf 3162467)) (node (lf 17044242358287) (lf 1441187618913452064) (lf 1630362445917470762) (lf 10939990040)) (node (lf 100617059377319) (lf 58829174300683) (lf 68726792364093) (lf 1597603)))) (node (node (node (node (lf 4764803079) (lf 102266258800686) (lf 4764803079) (lf 4764803079)) (lf 12416524455) (lf 14027432139) (lf 3293449)) (node (node (lf 82209907356971112272592904) (lf 15705071722) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62126769446959) (lf 16443416787) (lf 3506497)) (node (lf 50029859676187) (lf 1515577) (lf 1859683) (lf 3457393)) (node (lf 35736342732825) (lf 1745091) (lf 110016824868412175078228012) (lf 95667980976156))) (node (node (node (lf 9740205152083657170950) (lf 12214362166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 3293467)) (node (node (lf 1812127763) (lf 14630518874) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3244363)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 7047274595) (lf 3391869)) (node (lf 319523) (lf 13490512007) (lf 134706483716307) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 62127843434513) (lf 3326245)) (node (node (lf 46732801155093) (lf 15436914790) (lf 46732801155093) (lf 46732801155093)) (lf 3825639475) (lf 121510733373595) (lf 3473755)) (node (lf 103914386186381) (lf 68723570860077) (lf 1908841) (lf 113259361976336)) (node (lf 1482921) (lf 14027399367) (lf 205616325640246) (lf 133051511095326))) (node (node (node (lf 96216999387271) (lf 15704342592) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 16309199059) (lf 3162419)) (node (node (lf 48932092846103) (lf 16241279088) (lf 48932092846103) (lf 48932092846103)) (lf 9002857885867424759956) (lf 68725987057741) (lf 3359079)) (node (lf 88521357615247) (lf 581699) (lf 129207851638955) (lf 10201071640)) (node (lf 127005875314855) (lf 129206509478091) (lf 1711436585126035516) (lf 14631067738))))) (node (node (node (node (node (lf 286727) (lf 15435874339) (lf 286727) (lf 286727)) (lf 127005875298439) (lf 1053962173263995074) (lf 3227907)) (node (node (lf 96217938911367) (lf 13826023502) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 16309182611) (lf 3359035)) (node (lf 119307817394325) (lf 3691405351) (lf 121510733389981) (lf 3359083)) (node (lf 10671571086) (lf 1663171) (lf 1062978719843958954) (lf 10201333784))) (node (node (node (lf 4764917767) (lf 119858445107246) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 15906513101) (lf 3490065)) (node (node (lf 114910844559497) (lf 1015875) (lf 114910844559497) (lf 114910844559497)) (lf 91882494582086001678942224) (lf 16443482325) (lf 3227973)) (node (lf 32437673615371) (lf 35737953443865) (lf 8929278099347788546210) (lf 3309941)) (node (lf 35736342700049) (lf 1876173) (lf 1657386792527921232) (lf 13087506460))) (node (node (node (lf 900812294652502150) (lf 12214640694) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167038635) (lf 936862535504150670) (lf 3359007)) (node (node (lf 5570453523) (lf 14630649946) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 14564270233) (lf 3490127)) (node (lf 837756402579759250) (lf 102816351084699) (lf 6912794663) (lf 3383707)) (node (lf 1400995) (lf 8486430125394151096454) (lf 133605831098546) (lf 10603724830))) (node (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 11611234445) (lf 114912858316945) (lf 3195179)) (node (node (lf 99516339626131) (lf 16241279077) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 120960977551514) (lf 3375457)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 15638257865) (lf 128652524994576)) (node (lf 1026919682631073954) (lf 15638077641) (lf 16443580601) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 917539) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 6241755211) (lf 3350935)) (node (node (lf 783713206245908614) (lf 1597536) (lf 783713206245908614) (lf 783713206245908614)) (lf 96768768688270) (lf 7852433491) (lf 3277117)) (node (lf 972878685320454292) (lf 101717107957927) (lf 121510263619740) (lf 3539307)) (node (lf 35736342749213) (lf 630851) (lf 62129722712141) (lf 128653061865496))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 32438747504683) (lf 15906480269) (lf 3162391)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457376912) (lf 14497235142) (lf 3162439)) (node (lf 85231410240267290920763402) (lf 12416639129) (lf 893029) (lf 3252619)) (node (lf 88521357631641) (lf 56630151028807) (lf 1990771) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 12214730806) (lf 2885804043) (lf 2885804043)) (lf 1053944578930204834) (lf 1712209) (lf 3490079)) (node (node (lf 14161191059) (lf 1876064) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 50033349713947) (lf 3277139)) (node (lf 51129237069837) (lf 102816283967642) (lf 128108608413863) (lf 10939924496)) (node (lf 434211) (lf 4899528713) (lf 13724904574675183108148) (lf 119857371365406))) (node (node (node (lf 25840603750411) (lf 548928) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 114912791167120) (lf 3359023)) (node (node (lf 954862087519273109) (lf 128658296356966) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685058227) (lf 53332555817037) (lf 3490145)) (node (lf 8117414155484147122316) (lf 103915929829532) (lf 59930565173291) (lf 85772107743256)) (node (lf 30239724199943) (lf 50033081294923) (lf 1777849) (lf 1335360)))) (node (node (node (node (lf 1597587) (lf 1015843) (lf 1597587) (lf 1597587)) (lf 7046832169) (lf 5436448781) (lf 3383707)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 7852433429) (lf 3408193)) (node (lf 17044376608787) (lf 101167352135846) (lf 1585320401323032608) (lf 3375473)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 68727060930637) (lf 86871887822876))) (node (node (node (lf 891803995215036551) (lf 11677958190) (lf 891803995215036551) (lf 891803995215036551)) (lf 58827831894059) (lf 43435743043599) (lf 3522841)) (node (node (lf 1543675923) (lf 13825343566) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 1720518) (lf 3424585)) (node (lf 120407194837147) (lf 1531963) (lf 1941733) (lf 3187075)) (node (lf 88521290514584) (lf 13893181639) (lf 64329148424243) (lf 10469900316))) (node (node (node (lf 1155085) (lf 12482797626) (lf 1155085) (lf 1155085)) (lf 7315234859) (lf 62127843434569) (lf 3227941)) (node (node (lf 945853788618653843) (lf 16241279072) (lf 945853788618653843) (lf 945853788618653843)) (lf 8929043885775664726162) (lf 1558296054712582170) (lf 3277145)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1044962122311188646) (lf 9664200720)) (node (lf 1417379) (lf 5973286921) (lf 942183) (lf 126454441230366))) (node (node (node (lf 43433863667727) (lf 786496) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 63228026183699) (lf 3506479)) (node (node (lf 30238650327047) (lf 15704391786) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 68725718605853) (lf 3195235)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 96218610196615) (lf 99739700883462732043010058) (lf 1711436585663037532) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 11677466670) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 14832738507) (lf 3195149)) (node (node (lf 82209907429036952849072140) (lf 917571) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 14295916693) (lf 3522881)) (node (lf 32437539397643) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 53328528777241) (lf 1679561) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 1504245711217672206) (lf 3375389)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 92487031319405306755432466) (lf 1549287205720621080) (lf 3342667)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 7047274567) (lf 3416479)) (node (lf 352291) (lf 15503843527) (lf 133605898215603) (lf 10940039198))) (node (node (node (lf 94568470151309) (lf 12483035194) (lf 94568470151309) (lf 94568470151309)) (lf 7315365933) (lf 62128917192781) (lf 3162407)) (node (node (lf 10182981059645284720658) (lf 15704342629) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074931) (lf 120410684874907) (lf 3490139)) (node (lf 121508719730843) (lf 68723570860061) (lf 62129454243913) (lf 119856431841296)) (node (lf 1876137) (lf 14564270279) (lf 2007273) (lf 10604216350))) (node (node (node (lf 113809185431687) (lf 917568) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417102) (lf 14295916691) (lf 3309875)) (node (node (lf 48932092846101) (lf 1015920) (lf 48932092846101) (lf 48932092846101)) (lf 1499191) (lf 53332555702301) (lf 3178857)) (node (lf 87971601793166) (lf 614467) (lf 129758144512202) (lf 10201096216)) (node (lf 127004935774343) (lf 129207314784459) (lf 3162371) (lf 786467))))) (node (node (node (node (node (lf 548871) (lf 15436374118) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 1053962173398212802) (lf 3260675)) (node (node (lf 113810124955783) (lf 14630469699) (lf 113810124955783) (lf 113810124955783)) (lf 792729753094504590) (lf 133605361344659) (lf 3391803)) (node (lf 119309428072601) (lf 3691405335) (lf 121510666338508) (lf 3391851)) (node (lf 1318945) (lf 1728707) (lf 129207784521898) (lf 10201374744))) (node (node (node (lf 79187223900077411688054791) (lf 11677728814) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637881001) (lf 14027432077) (lf 3522833)) (node (node (lf 114910844690577) (lf 1597564) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 14832803989) (lf 3260741)) (node (lf 50029859659787) (lf 11511025036863824265240) (lf 1876069) (lf 3342709)) (node (lf 53328528744465) (lf 1876181) (lf 1657386792527921200) (lf 113260167282716))) (node (node (node (lf 1006739467) (lf 15369420854) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 114363102478478) (lf 3408159)) (node (node (lf 82814444134824463330082835) (lf 133055537627226) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133603213615283) (lf 1777817) (lf 3539279)) (node (lf 981871590655615122) (lf 103366643826858) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 1466531) (lf 1646665) (lf 2007157) (lf 10603749406))) (node (node (node (lf 25840603766799) (lf 12483166266) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 114912858284177) (lf 3244331)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 120410617757850) (lf 3408225)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 15638257833) (lf 9664593936)) (node (lf 1368103) (lf 15638143177) (lf 16443449529) (lf 12482723875)))) (node (node (node (node (lf 1335431) (lf 1335408) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 7315497035) (lf 3482023)) (node (node (lf 927828394321764486) (lf 1876035) (lf 927828394321764486) (lf 927828394321764486)) (lf 96768768655502) (lf 6241853525) (lf 3326269)) (node (lf 972878684850651272) (lf 101167352135846) (lf 53332287299617) (lf 3244397)) (node (lf 53328528793629) (lf 696387) (lf 62129722712109) (lf 10201464856))) (node (node (node (lf 11208351879) (lf 128654538260526) (lf 11208351879) (lf 11208351879)) (lf 58827026571307) (lf 8707854109071898132620) (lf 3211543)) (node (node (lf 7674638256168252850316) (lf 15369617486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318323159184) (lf 1769682) (lf 3211591)) (node (lf 85232590957988797898440714) (lf 12416622745) (lf 958565) (lf 3277175)) (node (lf 88521357631633) (lf 43435608825863) (lf 7852679267) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 133053121708086) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 53331750412365) (lf 3522847)) (node (node (lf 12013756563) (lf 15435874400) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 1558296054712647754) (lf 3293523)) (node (lf 51131384569883) (lf 1548349) (lf 127008828350631) (lf 95667175669776)) (node (lf 368681) (lf 5973352521) (lf 16443662549) (lf 10603986974))) (node (node (node (lf 43432789794827) (lf 1597504) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 114912656949392) (lf 3408175)) (node (node (lf 17044108140563) (lf 15435956326) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 68725987057755) (lf 3514795)) (node (lf 8117414157133615890572) (lf 35738221944865) (lf 59930564976683) (lf 86871619387416)) (node (lf 56628540203047) (lf 58829979639883) (lf 15638143161) (lf 548899)))) (node (node (node (node (lf 106663500726406) (lf 1335420) (lf 106663500726406) (lf 106663500726406)) (lf 7046897705) (lf 7315628109) (lf 3424519)) (node (node (lf 26939175854093) (lf 15436636262) (lf 26939175854093) (lf 26939175854093)) (lf 35737416622121) (lf 14564368595) (lf 3440961)) (node (lf 17044376608779) (lf 12349530278) (lf 1585320401054597152) (lf 3408241)) (node (lf 53328528793617) (lf 1646787) (lf 68727060930605) (lf 10469269532))) (node (node (node (lf 40133852209159) (lf 102266795671606) (lf 40133852209159) (lf 40133852209159)) (lf 58827026554891) (lf 1504246261309063238) (lf 3244315)) (node (node (lf 1812111379) (lf 133054732320846) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 1777753) (lf 3162443)) (node (lf 102814874558611) (lf 33539064422427) (lf 2007269) (lf 3219847)) (node (lf 88521290481808) (lf 127007486189767) (lf 7718330451) (lf 133051376877596))) (node (node (node (lf 9887797121271134789642) (lf 13087752250) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094042157) (lf 62128917192783) (lf 3260709)) (node (node (lf 29138736029715) (lf 1015904) (lf 29138736029715) (lf 29138736029715)) (lf 8929061900174174208146) (lf 1558295504352788506) (lf 3359067)) (node (lf 121506840682651) (lf 68723839311931) (lf 127558852591782) (lf 9664225296)) (node (lf 1482915) (lf 7047028745) (lf 942135) (lf 128653464518686))) (node (node (node (lf 81605370723237347941498886) (lf 1876032) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189349391) (lf 12470512450370236071954) (lf 3522863)) (node (node (lf 10256632912558071889926) (lf 133056611369066) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12685058197) (lf 68725987057749) (lf 3309923)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 1711436585663037500) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 15906480331) (lf 3293453)) (node (node (lf 82209907429036952849072136) (lf 1597552) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 14832836821) (lf 3547567)) (node (lf 50031738724379) (lf 35737953558569) (lf 133606435250403) (lf 3506545)) (node (lf 35736342732817) (lf 1745097) (lf 130307833233580) (lf 102265050841116))) (node (node (node (lf 92919001391241) (lf 113261912113206) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 114912858267791) (lf 3391773)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 1777877) (lf 3359055)) (node (lf 120407194820755) (lf 1414162721943142426) (lf 7047274535) (lf 3473789)) (node (lf 417827) (lf 13893165191) (lf 134156727894226) (lf 95668115193886))) (node (node (node (lf 112161729937549) (lf 12483076154) (lf 112161729937549) (lf 112161729937549)) (lf 7315234829) (lf 62128917192777) (lf 3211559)) (node (node (lf 86321931657363) (lf 15705350250) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 120960977617098) (lf 3539291)) (node (lf 103914654638229) (lf 68723839311925) (lf 62129454243881) (lf 9664462864)) (node (lf 1482925) (lf 15638012103) (lf 2007257) (lf 11677319203))) (node (node (node (lf 96217938927759) (lf 16241279040) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899384334) (lf 133604958691475) (lf 3359031)) (node (node (lf 84628054144109948558278664) (lf 16241361010) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3825655859) (lf 68725987057693) (lf 3211625)) (node (lf 10738720922) (lf 680003) (lf 129758144512170) (lf 13087473688)) (node (lf 100617059360903) (lf 129207314800843) (lf 3187075) (lf 1335392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209a480c4810955 0x166a481c75f053a 0xa8c40e49058a5a 0xa6c3aa4907853a) (w 0x10da483c9070e9e 0xf8c1d4490988ae 0x112c1ed84469217 0x243e1da84b2921b)) (q (w 0x1bea488c06704f9 0x1d1432246fb8e8a 0x5d448ac6931227 0x24663a28692922f) (w 0x5d248dc91506e9 0x1194223491d8252 0x1a72490c083123f 0x248e1bb869d8c26))) (q (q (w 0x19341bb86110d35 0x249e094885c924b 0xea2494c51f0aa1 0x1d14336492b898a) (w 0x24be0cc8516925b 0x24c6460812910c5 0x5e4499c9130dc9 0x1a163a28684926b)) (q (w 0x24de47784610ec5 0x24e63ec84610e95 0x74c35486e30cb1 0x24f62ec884c9277) (w 0x19b249fc21b0625 0xffc26f49419232 0x251618d83129287 0x242a4a3c48109bd)))) (q (q (q (w 0x252e22489498836 0x12d24a6c7450e29 0x119c1d4494f877a 0xb3c189446788ca) (w 0x254e06785c492a3 0x1c3a327c6130c9d 0xe542cd86a50e5a 0x189637786248b37)) (q (w 0x91c14849558e3e 0x25660f7827a92af 0xc4a4adc22b0695 0x7fc18b495d859a) (w 0x2586496871492bf 0xdda4b1c2cd068d 0x13c43da49658536 0x1c743254967918a))) (q (q (w 0xd543da49698ce6 0x25b60f3831892d7 0x25be23081a70a2d 0x6644b8c12902ed) (w 0x252e4a5844a92e7 0x1d7a4bac23504f9 0x155a4bbc199032a 0xb4400b49798406)) (q (w 0x1cd433d497b838e 0x19ee0e982bb0ca2 0x25f625784a10b7d 0xd5c1b8497f88f6) (w 0xae01580449303 0x260e1ed83e30965 0x5e24c2c96902ed 0xb4a4c3c19301e6))))) (q (q (q (q (w 0x1a14349498985d6 0x1e9c1ff87b29317 0x19cc13f498d8f52 0x5e4325898f8c1e) (w 0x264e10085529323 0x26561ba891502f1 0x265e39d873d0dcd 0x180e30186d30979)) (q (w 0x20fa4ccc17f0f7d 0x5a4cdc8190116 0x5a3f2c83d0fca 0x1ce24cec817114e) (w 0x44c0bf499f8c2a 0x268e37786ec9343 0x269e28a89a58d36 0x1c7436149a986ea))) (q (q (w 0x1b1637786c48d87 0x9fc21d89ab8cea 0x26be4cf8644935b 0x1a524d8c9330a29) (w 0xdd24d9c73b0e7a 0x26d637686110d36 0x1b5a4dbc139002d 0x26ee37289b98e8a)) (q (w 0x1a1a4dec6110d11 0x270632389bf8e7a 0x216a4dec9bd0db9 0x26de42b87e9136e) (w 0x1fee44487fb002d 0x22264db813b026e 0x1ce24dbc1ad02fd 0x1fb400b49c39372)))) (q (q (q (w 0x223400b47ed90de 0x1fa400b47ff8ffe 0x271609887e990ae 0x74c31587130cad) (w 0xef422140dd81ba 0x24ae260892a8c57 0x271e412808b1151 0x1a62339c60f0ce5)) (q (w 0x19b413f498f931e 0x200c00b466d8c2a 0x5a4e4c3a91007 0xe1c26f49cb827e) (w 0x1d1433f49cd870a 0x273e158833a8cff 0x1c82322c94d0c89 0x19da4e8c5ab0c26))) (q (q (w 0x80418c49d38c26 0x275e39e873a93ab 0x612308c6110c99 0x131c257464d8116) (w 0x276e350839493b3 0x205e475881703c9 0x18360e9860d0cb5 0x196e1ca82e31275)) (q (w 0xd2c1a380cf002d 0x4f40bf493b8482 0x277e29b85c093bb 0x24b437249e18a62) (w 0x12ba4f2c27f13c7 0x71c18c49e78906 0x4f43fd49e98386 0xe1c25a49eb8282)))))) (q (q (q (q (q (w 0x1afc21d49ed8706 0x91c2c149ef8c2a 0x27be4f786e493e3 0xb2c00b49f38a2a) (w 0x267c35f49f593d2 0x27de28f857e933f 0x5fa4fcc98f06e9 0x1d1435f49fb827e)) (q (w 0x1b624ffc6e513fb 0xed42244a018e7a 0x2816361864a9407 0x180e1ca86030d45) (w 0xa42503c2010aad 0xd543dc4a098402 0xd543d84a0b86ae 0xd544344a0d90c6))) (q (q (w 0xd8c41a4a0f8f6e 0x24940bc4a118f36 0x1f8441080169427 0x27a64f48016942b) (w 0x1fdc00b4a1793da 0x46c45d47f7910a 0x14dc2df4a198f56 0x16742c04a1b8a62)) (q (w 0x12ba2c0c3fb0486 0x287e2608a1d88fa 0xc4a104c1c30411 0x106c2374a218596) (w 0x288e224844b07c6 0x16ac512c60f0e35 0x235c27a88ba944f 0x9bc2c14a298f56)))) (q (q (q (w 0x1d143824a2b84c6 0x28be1e08448945b 0x1c12518c98f06ed 0x28ce2b985a7129a) (w 0xd2251ac3bf0891 0xefc01a4a378596 0xe0c1c384ac9473 0x28ee5168738895b)) (q (w 0xd2251ec13102fd 0xcea51fc2eb05e6 0x290e1b98a419316 0x1944522c7350bf9) (w 0x8dc523c1d30016 0x1e43ae4a49845e 0xa02525c14113d6 0x25041ba4a4d846a))) (q (q (w 0xac41874a4f84fa 0x17fc2fe800a861f 0x17fe38285748bfb 0x17fa382c9d70e2d) (w 0x4fc3ff45ff8c2a 0x936130824c94a3 0x1a1e343873d0cdd 0x20da4c5c98b0679)) (q (w 0x184c3454a538642 0x72429885228c27 0x1a2e34287388a47 0x1afa52ac0870305) (w 0x295e2d5894d929a 0x28e2307c60f0d31 0x1c6a51cc2190446 0x50c271460f8c1e))))) (q (q (q (q (w 0x296638e87088e37 0x296e13182690519 0xcea52ec2190519 0x8d42ba42b7856e) (w 0x1c1e39e870694bf 0x139a4b0c96104f9 0x1b2a530c385070e 0x1ada365c6a10e6a)) (q (w 0xfd435086b78e6a 0x22c50a4a63872a 0xa643b34a65810e 0x9d414d8a679062) (w 0x299e4838a6694d3 0xc4a535c58b0bf5 0xbc2244a6d8562 0x29c624084e694df))) (q (q (w 0x822539c58b0b51 0xef4225493f927e 0x29de1ae87a094eb 0xea253cc0330969) (w 0x260c2578a7b893e 0x22c2234a7d8846 0x21c404387ec94ff 0x2a0e01984b29503)) (q (w 0x138a542c3dd095d 0x4fc0c24a87883a 0x2a2e0ef82ae9513 0xea2546c3bf0969) (w 0x12a426f4a8f8932 0xab40ec82aa9523 0xab6045844a8557 0x82233bc9d10ced)))) (q (q (q (w 0x24fc18c49d18436 0x1dfc3b980169527 0x185439c85fa8ee7 0x2c52286a08c2b) (w 0xad452346a1872a 0xb3418c42b38566 0x1dfe166834c856b 0x291640c83210ee9)) (q (w 0x144a290c5310a41 0xe8c2854a95936a 0x118428b45098a12 0x2a5e377871e8a17) (w 0x12ca54cc481095d 0x12942df4a9b9256 0x2a1654284b4953b 0x2b254fc0670ea1))) (q (q (w 0x144a550c4230856 0x44c27481751266 0x2a8e2408a7109be 0x1712543ca8709cd) (w 0x153c2914aa5859a 0x2aa639e8646954f 0x2aae1f683f10d41 0x1b5a556c36306e5)) (q (w 0x144230ac4cf0c2a 0x2abe22b843913fe 0x112558c58b0ae1 0x2142559c02d07c2) (w 0x1b6255ac83906ae 0x135448e86d99552 0x46c26a4aa98252 0x1c7436d4ab787de))))))) (q (q (q (q (q (q (w 0xfbc2bb84cf0e12 0x2ae610180168e13 0xbe617882f9068d 0x5dc55dc9330a2d) (w 0x2afe08c8174957b 0xe141d484790801 0x2bc01480449583 0x13bc26a40458162)) (q (w 0x297652e82909587 0x134c562c9bb0a25 0x2b260d88182958f 0x2a5c3764acb8102) (w 0x2b361fc891e952f 0x12f2567c2cd0b81 0x1cf434a83730646 0x74c1af85fb0e76))) (q (q (w 0x1b8c39b86590da6 0x1b4e1ca86a90d46 0x2092568c1350301 0x27fc21b4ad38902) (w 0x2aec0ba4ad58a2e 0x2b6622b85a495af 0xe5256dc6e70a25 0x12fc25746ab8d56)) (q (w 0x2b7e2ec881895bb 0x26cc2fd4ae1905a 0xd5c0d4837315c7 0x2b9e0c3817e95cb) (w 0x2ab2574c68b0bf5 0x1a02575c6f10d3a 0x113422146818d3e 0x1dd419685f095db)))) (q (q (q (w 0x111c018844295df 0x2bce1ae833a95e3 0x2bd62d28a970a21 0x1d3a57bc3471035) (w 0x2640c38293015e 0x2043df409980c2 0x1f84578801695f3 0xcc18b4afb9042)) (q (w 0xcac25a83c515fb 0xb0c0f28afb1042 0x20ac3f08ae1059e 0x2c062f3831295ff) (w 0x2bfc56f85c3095e 0x20b42ce8425083e 0x20ac4108add0752 0x2c0e22b85a895ff))) (q (q (w 0x12ba582c97b0491 0xcc5824b07896e 0x7942b385510aa6 0x16fc2e2858705e2) (w 0x107c2ce8aff0a3e 0x20ac3f08add0752 0x121457d4aff9042 0xd5c57483389613)) (q (w 0x161c40d822b103a 0x162415885bd059a 0x26ec28a4ae995fe 0x4a40cc84d31617) (w 0x2c3e2f08312961b 0x2bde1a7835715ed 0x12dc0d4855b15dd 0x1c5c28885150b4a))))) (q (q (q (q (w 0x17ec39d873d0dce 0x2c3c2e0857915ee 0x208c22b8ae9103a 0x20d42778ae11612) (w 0x20c457f8589084a 0x1cee23d83a88af3 0x2bfc410882b0af2 0x107c39d4579904e)) (q (w 0x2bfc410882b0af2 0xc5a2bccaff15a6 0xf0c00b473b8442 0x2bd42ad8ae18aa2) (w 0x18ac277882308ae 0x209420f8425106a 0x11ec24284810752 0x1624410882b0fc2))) (q (q (w 0x20c42bc851f15fe 0x17762ee8ae095d3 0xa7c10a84910da5 0x16942d485f507a6) (w 0x1bb4377871f0e82 0x1e458246d38a2a 0x6ac3df874f0306 0x170436981870332)) (q (w 0x208c22b881d0bba 0x10942ce85870c56 0x12141d48409083e 0x1f843ef881f08f6) (w 0x1624410882b1052 0x13bc2bc851f15fe 0x17762408afe8af3 0x20c457485791069)))) (q (q (q (w 0x15e641385dd104a 0x17762e882c30b81 0x17d2352c6a50729 0x1562369c5a50e0a) (w 0xd5c40e4ae18782 0x177c2574ae98672 0xb3c57bc5c315df 0x1f8400b8adf15ff)) (q (w 0x2c16546882d1042 0x2c2641083c50969 0xc562e185e70629 0x242411583eb0b05) (w 0x1d1434486bf15d2 0x144437686e50dde 0xac441a845709de 0xeac15a881b062a))) (q (q (w 0x20645848a79096a 0x208c41685790bb2 0x20c458284af096e 0x2a8c0798774862b) (w 0x63c25b84c71032 0x5c3df84af15fe 0x20843f08a8d1396 0xc6c556881c8d7f)) (q (w 0x20645848a79062e 0x1dd40ce882d0bb2 0x1bbc34d84af098e 0x115c25b85110dda) (w 0x20d435f8823095e 0x137c27485050f36 0xc544128a8707fa 0x20c441588210752)))))) (q (q (q (q (q (w 0x4a419f4315904e 0x1bb601e80aa8d7f 0x170a3a2c21f0ad1 0x13524e5c5d10586) (w 0x1aa41ca4aa38252 0x2ba61fe84de8d53 0x170a57fc51b0b7d 0x1e400b4b058ba2)) (q (w 0x1e6c3a781830262 0x68c0d589990f7e 0x20843f081870332 0x10e44ff85148fc3) (w 0xe52587c0691613 0x27bc28b46cb8d96 0x1b7637786dc93df 0x1b5a18acadd0629))) (q (q (w 0x20423746d79232 0x2b7657585129233 0x922575c4010af9 0x16fa588c34104c6) (w 0x1a2c2fc4b1395de 0xc5428f8b12962b 0x2c4e0348176862b 0xdda58bc3ab0875)) (q (w 0xe242914b198642 0xae10e802a8a47 0x148210ec383154d 0x71c16b45218392) (w 0x81e0e1820685af 0x14922e9c5370ba5 0x71c16a45258392 0x12261c3848885ab)))) (q (q (q (w 0x92a124c1c50491 0xe14200424b838a 0x82e0e1820a8803 0xb4a1e2c3830789) (w 0xe1420242d3838e 0x100e1c28402880b 0x2522203c385080d 0x14cc2b44949870a)) (q (w 0x168629a85a08ad3 0x26222cfc5350b3d 0x7141264989838e 0x2a9e0e38b10849b) (w 0xeca11ec1bd0479 0xdf41fb43b386f6 0xfd61be83f487ef 0x158a11fc1bd047d))) (q (q (w 0x14bc2e645638a56 0xaf60df82bc8b9b 0x166215dc1bf0575 0xdfc23b45998a5a) (w 0x8ee0de823a88ef 0xec20f8c1bb03e1 0x70428e43b186f6 0x14760df867a8383)) (q (w 0x2ae233dc9ed14f9 0x6f45244a7d838a 0x2aae1be8aaa9493 0x2a49dc1d51275) (w 0x182c00546098c12 0x1806300800a8c17 0x2a302c6050015 0x185c013400b8c0e))))) (q (q (q (q (w 0x31e31480c6804f 0x74a303c65103a5 0x19540e946178ca6 0x194632b81d28c53) (w 0xe520e9c65903a5 0x1a9c1ca46538d46 0xf6635a83d8872b 0x176a32ac72f0bb5)) (q (w 0x1cc42ed46578e56 0x176e39485da8cb3 0x18ca31fc73d0c7d 0x1ccc01346338e66) (w 0x31e39980c6804f 0x188a1ecc73307b1 0x1bbc32046238e3a 0x189e34f86268c83))) (q (q (w 0x190a31ac69f0c69 0x1cd437946438d3e 0x1a8e39a86ac8d3f 0x1972316c7350c59) (w 0x1cd4331465d8e6a 0x176e39a85da8cc7 0x1872353c7370de9 0x1cdc332461d8e6e)) (q (w 0x1ab639b86b88ccb 0x185a300c7370c01 0x1cdc32946178e6e 0x181639686048ca7) (w 0x1a92314c72d0c51 0x1c4c35846a58e5a 0x2e389800a8d63 0xe52328c7130ca1)))) (q (q (q (w 0x1b8c30d43958e26 0x187e371861e8c37 0x1b3a31dc6e30c75 0x1b8c30446b58dc6) (w 0x1aa637186a88c13 0x1a3a335c6910cd5 0x1a44305468f8d22 0x70e0e180168c17)) (q (w 0x5a0ebc1d7002d 0x71400b41c98392 0x71e0e38016838b 0x5a0eac1d5002d) (w 0x200400b46918fe2 0x1b3e3de80168d73 0x5a371c807002d 0x203c00b46ef9026))) (q (q (w 0x1bd63cc80168de7 0x5a389c80b002d 0x3c0f240178e9a 0x4e00981e4801f) (w 0x7020f2c7f303c9 0x200a0e0c5290702 0xe24290471d9126 0x149629885248e53)) (q (w 0x1a420e4c3890391 0x224435c469186f2 0x79644981e48d73 0x1b8a367c7c90d9d) (w 0x228c37746e3912e 0x1bce44f86f28ddf 0x1c4a37ac7a50de9 0x1d6400b47139136)))))))) (q (q (q (q (q (q (q (w 0x1cae10282d2802f 0x2bca396ca010d81 0x1a2c2fb472f823e 0x3c0e347318676) (w 0x1cd61aa83728e67 0x92a39bc00d1525 0x1cf61a6834904c6 0xcdc2ba474d81a2)) (q (w 0x1e6630785a88eb3 0xaec3dec6090cf9 0x1fc60f383168577 0x17123f9c4991539) (w 0x5da400c5c10936 0x201e21e8803940a 0x1efa405c1130301 0x1014221480f82ee))) (q (q (w 0x22461b0860c9027 0x28164838a1106e9 0x47c2fd89c309a9 0xdd254ec35d09ea) (w 0x2ada55cc3570c1e 0x11c457f4ab789ea 0x2bfe28d85c495e7 0xdd2588c34f0bf5)) (q (w 0x3c50a47998f32 0x11c42e14b1b8026 0x156c0f38556963b 0x200e4018438963f) (w 0x200a590c00d0291 0x2bfa591c06908b6 0x251257fc2b108e2 0x4ec40d49458562)))) (q (q (q (w 0x2ab41b9879b06ae 0x2c9e1e184b4964b 0x134a555c4751555 0x267c21b4b299386) (w 0x267e2c583ef0bea 0x2cae2c583ef0c29 0xd7408f8b290bf1 0x2cb6361843c9653)) (q (w 0x161c597c2670b41 0x70a599c57d1663 0x1e40c14b35805e 0x2ce623c84ae966f) (w 0x2ca257dc4dd15f5 0x4fc50a4b2989ea 0x2cf62c585a49677 0x16e42d88b150e5d))) (q (q (w 0x184c3974b3f89ea 0x2d0e1f584de9683 0x12ba599c3ff1665 0x183c2d54b4588e2) (w 0x13d42694b4786ee 0x34c39b4b498236 0x5ac06480e88e6f 0xeac25a416f82de)) (q (w 0x2d3601884b49697 0x2a5258dc82b1635 0x1b2c23b4b4f8346 0x11c41f784ce8d97) (w 0x2d4e01083b296a3 0x133a5aac9a30a21 0x147c238857d07d6 0x1a743634b57862a))))) (q (q (q (q (w 0x10dc3578b5296b3 0xdca5adc6530872 0x275c2fa4b5d8352 0x2d862c585f496bf) (w 0x133c1d584710955 0x1c3c2cc4b639212 0x2d9e23884d296cb 0x26642578b698226)) (q (w 0x2db61dc855096d7 0x11da5b7c39d15d5 0x8142ac4b718d9a 0x2d4c21b4b738786) (w 0xf0c2594b538872 0x147c5b78b5696eb 0x20725b7c4c91042 0xe4c5a94b778fc2))) (q (q (w 0x180436686af08ee 0x12c01080c30016 0x10dc21c84d5099e 0x144437289fd1372) (w 0x2dee28f857c96f3 0x16fa5bec3b90965 0xc5a5bfc4a108f6 0x103421b4b8183f6)) (q (w 0x1b8428044118822 0x120c50a45018d4a 0xfda5c1c4df0dc3 0x13e21d8437009e) (w 0x1c0a5c2c3ab0965 0x265c2894b878c1a 0x144a5c5c5f91713 0xfac21c4b8d934a)))) (q (q (q (w 0xe742d04b8f80c2 0x2dec2c3857904ce 0xd545a74b918a3e 0x2dec20e8aea9727) (w 0xbb416a4b958a3e 0x12ca5cbc34d0696 0x26c40ba4b998776 0x2e7606783129737)) (q (w 0x273a5cfc3ab0aa1 0x2e8627185c30226 0x20723a6c0d30e99 0x1e6c40e819f140a) (w 0x9142d04a058e9e 0x16925d1c5870afa 0x2e9e2288ba58b2a 0x134a5d4c3eb09c9))) (q (q (w 0x18343934bab968a 0x2ebe18d8372975b 0x2ec628285030751 0x68c3cd813502fd) (w 0x61c3df8bb3903a 0x161c2148b2e976b 0x199c11e4b2f8afa 0x2dd450a4bb78c52)) (q (w 0x1e6c09a84e30906 0x145428b84ff096e 0x13945c781849773 0x2eee2f48556971f) (w 0x2ef61e18b75040a 0x175c40c8b8f1676 0x1efc5dc86e513fa 0x2ee62ea882c971f)))))) (q (q (q (q (q (w 0x20cc4188457171e 0x61c5d94b8f906a 0x28525c7c7bf171e 0x17a42418557040a) (w 0x10ec1d584b3096a 0x2cea5d9c18500c2 0x20645d984d9164e 0x27f42ea85d7105a)) (q (w 0x20c422b85150dca 0x2e3c27487bf1066 0x61c4cc44d9904e 0x209c5da84d89333) (w 0x13c35b89da89b3 0x136626c88248d6f 0x2cee21c894d0b51 0x17ea5c7c1af02fd))) (q (q (w 0xd745d9c515132e 0x115c4184bb589fe 0x15440198206977f 0xbac16b4bc18aa6) (w 0x8145e1c319062e 0x2f1e25b8516978b 0xf1c5da8bb10f35 0x199c1f985630476)) (q (w 0x18a455885730e06 0x95c2e585af0c1a 0x16a42fa85fb042a 0x20ac410858b0b4a) (w 0x1b9451687df1052 0x1b9c4eb86eb144a 0x12ca1f9c4e90a2a 0x2c5a5e4c3b90986)))) (q (q (q (w 0x2f2e0c284b300c2 0x1dd25e6c4971291 0x2f460c98bcf898e 0x2f4e26184bf0751) (w 0x2db25eac5650aa1 0x120c2554b6d8aca 0xff41d48a150772 0x2dd45c1882b1042)) (q (w 0x2e0a59cc8251672 0x2c942ab8a45040a 0x137c272869d0952 0x131c49783fd0de2) (w 0x2ce425b85e917a6 0x20c440e84570332 0x1364413882b1042 0x20cc5dc8835104a))) (q (q (w 0x127c211890a948b 0x2c960cc881c9217 0x1b865ba86e1095d 0x2bc05880290125) (w 0x281450883750526 0x1dd40c9881d036a 0x2f4c263842b0a0a 0x242c28886f10d3a)) (q (w 0x20ac41086e1096e 0x115c27481710862 0x20cc5dc88271062 0xa641284d9148a) (w 0xc5a370c35706e5 0x138a502c4b30a9a 0x28542418a458272 0x284427f8bb29673))))) (q (q (q (q (w 0x20740cc8b390f36 0x20c422b858b16ea 0xd5c1ba4a11906a 0x12a45a18ad49673) (w 0x15445a1c4b70756 0x1bac51285a50ab6 0x2f4422b84b70a2e 0x149450888310b16)) (q (w 0x284641a882f1042 0x2ece27b85c90be9 0x20944198a111771 0x284601484d9104e) (w 0x19825e8c31b061d 0xfcc41846618c12 0x20cc29c8bbf164a 0x20cc5dc8835105e))) (q (q (w 0x209c41280291422 0x33c16a402989b2 0x2ce21f9c3470696 0x154226cc81d120e) (w 0x2da45e54a118ab6 0x28dc50a4b25895e 0x16c41a784d30226 0x206441a85f50bf6)) (q (w 0xeac4844a378bae 0x11c42668b698956 0x2f66165831897af 0x16242be854f142a) (w 0x4a440d84b3146e 0x2eac5eb84cf07d6 0x20645ba8b250f7e 0x275c2ea85d7105a)))) (q (q (q (w 0x1b9437389fd1372 0x207422b87e10a2a 0x20d427788331062 0x2c9251bc8270052) (w 0x16aa592c9fd1372 0x28b45584ab99572 0x1b4c38a85af17af 0x20c422b858b0b4a)) (q (w 0x20bc1f788330ab6 0x15c2369c02909de 0x1b043838bdb8b5e 0x15441d5899f1212) (w 0x175422b858b105a 0x20d427786d31062 0xfbc41085251066 0x209c0148a37105e))) (q (q (w 0x267e2398aaa8da7 0x12d251bc54b062d 0x10dc26783ab08e2 0x144437289fd1372) (w 0xf62555c4b709de 0x18a401b83af0ac2 0x8f433386050d4a 0x17e419f859706b2)) (q (w 0x11d42dc84cd0bea 0x207c41485b108e6 0xde1f883ef0fbe 0x241c1d7c3571529) (w 0x5fc4cc81af103a 0x47c094879b0f7e 0x102401b84d30226 0x1dd4410882b17a6))))))) (q (q (q (q (q (q (w 0x184c3748833098e 0x275c37289b90de2 0xa427785110dce 0x15f201bc6d3096e) (w 0x162418b84b50a9e 0x206423885b10bea 0x2c6a1ecc3eb0bae 0xc5c18981fb057e)) (q (w 0x16245884473848a 0x44c23985830696 0xdc40d83d909a6 0x1b944dc85ed1062) (w 0x12dc28886e713ae 0x2aac1f7882f07d6 0x13bc2eb8819177e 0xa601486d31066))) (q (q (w 0x20d201bc5ef146d 0x20cc5dc88270052 0xf7425483148053 0x2c042e043d99252) (w 0xfac4dc84ce899b 0x16f4288857d0dca 0x17b4418831308ae 0x176440c84b709de)) (q (w 0x130c18a84710af2 0xa42f483d9105a 0xa4261831515a6 0x16ac04c851487b3) (w 0x1b0c51286e70872 0x1b6c50084210836 0x2d5c22b83eb15d6 0x15944188b910af2)))) (q (q (q (w 0x132421888210a3e 0x2662ad883509de 0x2eac094895d1035 0x1b944dc8b250f7e) (w 0x207422b87e10a2a 0xf6401485eb1062 0x176440c883509de 0x2660148099105a)) (q (w 0x206c1668245068d 0xc4a333c34f06ae 0xb341a4834f175e 0x2eac08981291036) (w 0x26e40148b250f7e 0xee42bc8b6e8da7 0x20642ec882d1252 0x1b9434e89b90da6))) (q (q (w 0x10c43f085150de2 0x20c440e84570052 0x20d41ec84ef0132 0x1b4e24385c48133) (w 0xf6404c8a991049 0x2660148827106a 0xf6622b858b15e9 0x1f7c40f8bbf16f1)) (q (w 0x1b92374c0290b5a 0xf64288853b17ae 0x6a41d7499988ae 0x1ba44cc8830946f) (w 0x13bc25b882f07de 0x1ba604c8827106a 0x26664fe89b916c5 0x115c3f085150dca))))) (q (q (q (q (w 0x20bc1f78831103a 0x209c374883509de 0xe4c2b146e98132 0x1bfc29c87e18b9a) (w 0x194430b85210e46 0x171c17382570b7e 0x16a42fa85fb042a 0x1bac3738a2513ae)) (q (w 0x115c2c583d90a22 0x3cc0ba43d98b5a 0x10a420f84de8e47 0x20a41ec88309557) (w 0x208425b882f0fbe 0x209c41a80290902 0x26637488250132 0x64c5df8b430969))) (q (q (w 0x138c3ba81350f7e 0x1c2a1ecc481098e 0xf643cd4ad39346 0x209c014883509fe) (w 0x26427486e9104a 0xf6621183a88133 0xa2575c2cd0691 0x1ba441280991532)) (q (w 0x26622b8b3c8053 0x1ba62e882c70b85 0x2be257ac51f16d9 0xfec3ba84470326) (w 0x20ac4108bd3098e 0x2c060d7818095f3 0x1efc3cd8b118102 0x2c960898129023e)))) (q (q (q (w 0x2f4c1fd862b1771 0x15425a1c8211056 0x2040c14b63877a 0x64c0d387bf0e9e) (w 0x2d8c5dc4b6d830e 0x6025b7c0291046 0x1e6c3a781350102 0x64c0ce81a70f7e)) (q (w 0x29944074b79830e 0x11cc40d480f80c2 0x1dd44838583146e 0x2d0c1fd8465084a) (w 0x20642928bd3098e 0x17542eb8b6f105a 0xa4411882b1042 0x20c440e84b71066))) (q (q (w 0x209c2f485ed106a 0x28de133824888e7 0xa9615286170cf1 0x12ca33cc3bf0965) (w 0x19e450a4b43877a 0x2e465a18bb896df 0x20cc23980291046 0x2ebe18d85f088e7)) (q (w 0x16a2407c113101d 0x2ec42724bbf952e 0x1394241880e97af 0x2bea407c3ff1286) (w 0xffc4a184e501a2 0xea423c894e95f7 0x2d0c31583e707f2 0x3525eec82b1042)))))) (q (q (q (q (q (w 0xa8430640e381c6 0x15e45ab4bdf853e 0xb6c28e457995ea 0x1204261831496af) (w 0x29b419d43159532 0x1364592835714db 0xa4411895d1036 0x136640e86130d3a)) (q (w 0xcac1b986671635 0x206426c831b0652 0x15e441685d9103a 0x11cc41a8315104a) (w 0x1b944dc86f10d3a 0xc56418882716ee 0x44401f8209062d 0x20b42ec8819065a))) (q (q (w 0x15e61f5844689b3 0x1dd45a1867909b1 0xa44118b6d15f2 0x1d3c2268513030e) (w 0x209c18a851108c2 0x2bcc26743159062 0x1c9c3f044d99562 0x85412b860d0e06)) (q (w 0x199e17385a50b52 0x2f4c26c83f91049 0x11343158b4307d6 0x20ac41085390cce) (w 0x26e42d687df1052 0x1bac51286e5145a 0x275c2fa85c70bf6 0x61226cc58b0dce)))) (q (q (q (w 0x44c09487bf14ca 0xb34412881b158e 0x20642388481090a 0x14842ec85bf0b82) (w 0x171c41084d9105a 0x162c37389d70bea 0x20d40148823105e 0x136626c88348ccf)) (q (w 0x134c263812916d5 0x2db4412881b0eea 0x20642388481059a 0x14842ec85bf0b82) (w 0x199c0c384d9105a 0x26e44eb85f50b8e 0x208c41086e50dce 0x20d4417858b0052))) (q (q (w 0x199e5e78b4289b3 0x1c942e6472796da 0xfc10447258d52 0x12cc18b8111077e) (w 0x1dd42638187065a 0x1c9c4168adf16da 0x11843a780291046 0xc5426c85130a22)) (q (w 0xc564188473104e 0x173226cc41d14f5 0x124439245cd975a 0xf7c22142e785ce) (w 0x1d3e24284ae8e4f 0xb9e2fd82e70be9 0x1dd6166893f0569 0x1efe25b874f16dd))))) (q (q (q (q (w 0x1f7e243814309cd 0x11cc01487bf1045 0xfec48f4315862a 0x1efe1fd844288e7) (w 0x204a3f0c9230de1 0x171c2e14813876a 0x20a6168834c9037 0x145a415c41d151d)) (q (w 0x248e2d2891f952e 0x2d8c2ad8bdd089a 0x12d422084e0927f 0xfd61fa857094cb) (w 0x1bc4225864f101d 0x11345c18517077e 0x20942748afb07fe 0x208c413831509de))) (q (q (w 0x24fc416480f8052 0x20bc29285d50b16 0xa44118821101e 0x209c18a84ef104a) (w 0x2e42407c8311066 0x208c41a880f096e 0x2852407c8330052 0x12042718139151a)) (q (w 0x1e6e27f879b09d2 0x209440780291046 0x209c18a883509de 0x20861028ae0901f) (w 0x155a416c4871489 0x1222417c2050782 0x3444a74831892e 0xede1db8bd4927f)))) (q (q (q (w 0x81a50ac239148d 0x10941d44a458432 0x2b7e54b85aa951f 0x2d0a579c4610a16) (w 0x2de43334af9898e 0xc542778825101e 0x20d40148823104e 0x20943cd88331772)) (q (w 0x209c18a883509de 0xd22014c0291046 0x26f419e431592f6 0x11845df850a8ccf) (w 0x13fc0d08b8a8f37 0x208e1158572901f 0x134a02fc42100bd 0x80c2904827823e))) (q (q (w 0x2062290c247051e 0x20d6149829b051e 0x20da57dc4571099 0xeba58dc34f0696) (w 0x13bc54a43af89de 0x37255acab510a2 0x3f424982e30172 0x54c269821304b2)) (q (w 0x26e41b9837502aa 0x1bc4372869d0c86 0x26e45d540b986aa 0x196a07ec4b701bb) (w 0x84c12c84150926 0xdd412cc15502a6 0x3f4349863d06e6 0x21143f1883b023e))))))))) (q (q (q (q (q (q (q (q (w 0x28f43f240fd879e 0x1e743e0818300f2 0x6ac0d181990ea2 0x4c43f242e3830e) (w 0x162c2c1884a8927 0x2ce458d463d8b12 0x8ac13e465b86ea 0x196e34e89d30cb6)) (q (w 0x2b7258dc29d1099 0x13fc54a4add89fe 0xd8c3ce4b2586c6 0x2db6123884a96d7) (w 0x2ce432d813d106d 0x142c378869d1072 0x2dbe42680611636 0x6840bf81310f39))) (q (q (w 0x2dbe5b78b77830e 0x13fc54a829b1099 0x6bc3ce883906c6 0x213c40d85f896f3) (w 0x2b1c3738b3f13ae 0x20dc27f835d0a26 0x4f4068879d1082 0x44c098813f019e)) (q (w 0x20e240dcb7902fe 0x1d4440d8b8385c6 0x212240dc85116de 0x2445a18b6f8baa) (w 0x1214427800d04ea 0x2e4640d84b7095e 0x115c32d86f10a29 0x13c442688510536)))) (q (q (q (w 0x2040d7883f0f3a 0x21040c388391722 0x12bc068848302fe 0x210c030881b096e) (w 0x15141d9465b8fca 0x83c1e686070d46 0x27c21d825305c2 0xdd41bb827d04fe)) (q (w 0x1a744e9862713fa 0xb8c28b86f10dca 0x2c6c22c88450fc6 0x20fc3a884b71072) (w 0x21c03c80310966 0x184421865b0032 0x13c41d589f285c7 0x3443ce8841096a))) (q (q (w 0x11640308131027e 0x1fc3a88b771336 0xb8c40c80850fca 0x12dc1d589ee879b) (w 0xd3232dc4af096a 0xa8c426481b848e 0x206c41b8ab513e7 0x2f2c1f784b71096)) (q (w 0x20e437289fd0872 0x196c06984831082 0x1fc3a8845916ee 0x1f941e680611336) (w 0xf361718819010a 0x145455ac4ef10a1 0x196c2418841079a 0x266c030845916ee))))) (q (q (q (q (w 0x2143f2807f0ea2 0xb8e42182e31032 0x181c35585610b55 0xba424680970b32) (w 0x203c0aa815304be 0x1bc4321835d176a 0x214428b86eb144a 0x18242fe860b0e22)) (q (w 0x18c56383ef07da 0x196c2788ad500ca 0x12d425b83ab1086 0x1e744208837095e) (w 0x4c409f813d01a2 0x21143f1883b0166 0xb8c0c181870226 0x25e58b84b280c7))) (q (q (w 0x2ce441c42e993fa 0x21040a08837079b 0x1586089847109a6 0x158425784c70371) (w 0x1bc4372869d1372 0x61c42184ff0a2a 0x1e7404a82e30306 0x1754427409590a2)) (q (w 0x13fc56388410902 0x12cc42484b71086 0x29e4019820308e2 0x2c6c40c828f0fca) (w 0x1e7442880950526 0xb8c0c181870226 0x269c59c406380c6 0x1586428809589de)))) (q (q (q (w 0x20e4420883713e6 0x18c09a81331086 0x18e1718183030e 0x20fa2ccc51f0b0d) (w 0x190e1f583ef0896 0x17ea388c4f11085 0x8ac146480f86ba 0xa6c4cdc819067a)) (q (w 0xa4c0898613109a 0x6bc3ce883706aa 0x1d4417181831072 0x145427f8850962f) (w 0x168c27f85fa96ef 0xd54421884d10a2 0x20e40d7879d106e 0x1d0c3a882e30306))) (q (q (w 0x210c5c8cb77162e 0x60c0d7879d030e 0x2c5c378875105c6 0x125c4a54bad8282) (w 0x2ee654683bf0966 0x2efe1718847107a 0x20e417188351099 0x212c32184d4906b)) (q (w 0xa3437282471372 0xa6c22b881916ee 0x2efc41f8033109a 0x61c089800d0292) (w 0x1e7438882931072 0x2eb44208835035e 0x1d4417181831086 0x2c5c3788b908c87)))))) (q (q (q (q (q (w 0x61c32187e5027a 0x60c0d7879d1086 0x2e4a321c75105c6 0x210441b8711160e) (w 0x210c09f813d01a2 0x60c0d7879d1072 0x20d6321875105c6 0x115c26989bb16ed)) (q (w 0x12bc426883f08e2 0x211c41e84b71772 0x210c41a87e50226 0x6bc3ce8711030e) (w 0x2c5e3a882e30306 0x20642c58b6d0c79 0xd8c5bc85fb0c7b 0x13541f5884d10a2))) (q (q (w 0x1b9437389b913ae 0x1c440a48b170a26 0x6bc3ce81130992 0x1d444218839106a) (w 0x2c5e1718183030e 0x28d45b6cafb107d 0x1a6c4d18b77089a 0x50441b835506ea)) (q (w 0x6bc3ce8b171082 0x20e441a87e50c86 0x60c0c387511086 0x184c4cd464385c6) (w 0x2e4c37882931636 0x145241ac3550a26 0xd5441a80fd0172 0x1e7442088370e22)))) (q (q (q (w 0x1f8c098813f027a 0x190c08982e3108a 0x11645dc883e8173 0x20fa07ec847107a) (w 0x211c41e8bb900c6 0xb8c07e864305c6 0x20e405c87e50c86 0x2b8c59c40639086)) (q (w 0x3f60c381828173 0xb8c0c282e300c6 0xa8c27f89a880c7 0x190e3078a7285c7) (w 0x1c4609081250c15 0xd7c1b982e50bf1 0xa5414b860685cb 0xd5c4c58b38906b))) (q (q (w 0x26a6041828c9337 0x80c2ac857b0521 0x48c09386088af7 0x14544dd84d0946b) (w 0xd44191837289a3 0xa5414b81d295c7 0x24861fd8920962f 0x2c6e1a582ed0699)) (q (w 0x2dde42380130fc9 0x291601782831489 0x2dda5bcc485129d 0x146c5084b77801e) (w 0x2e4603d828e9423 0x2dfa5c9c2470695 0x82c1484bad8a3e 0x31428e4bbf94ba))))) (q (q (q (q (w 0x8762d6821c979f 0x936147824d0521 0x2f5627280d109bd 0x11225eec1f70aa5) (w 0x106c2024be18116 0x144c4dd84ce97c7 0x15fc20f840097cb 0x27fc21c4be78b0e)) (q (w 0x2dde4238b7693ff 0x5a25f4c2d10691 0x88c5594beb826e 0x2faa111c0ab015e) (w 0xfa402240e581ca 0x2cc2022c0b10452 0x1b4a114cb7b0a3e 0xfa641e87e512f6))) (q (q (w 0x2cc616385d10b81 0x60c5f5c0310965 0x2fbe0fb828897db 0x2fc61a580cf068d) (w 0x12ca5f9c11b02ed 0x2fde18b8bf58bda 0x2fe619084c70f09 0x2fee1df807d0889)) (q (w 0x2ff61df807d0891 0x2ffe1d4849f09c5 0x9fa600c1e704fd 0x8d44b046778cee) (w 0x2a1c5ff496194e6 0x262e4c5837497ff 0xbb41b64c0386aa 0x20c42594c0584d2)))) (q (q (q (w 0x139424c83d8980f 0x30261ed83d989ce 0x17142df82f105a5 0x303619683129817) (w 0x11224a9c48512a5 0x2f342594be397c6 0x2a341568bcd8892 0xf741e24c0f877e)) (q (w 0x304e25a84af1823 0x12042e24c158906 0x16fc17885c4982f 0x94c5234c198902) (w 0x306416985c4948f 0x190c59c4c198902 0xa4c14646438546 0x307610083169837))) (q (q (w 0x307e0e281c30521 0xab61c183850559 0x81a607c08b181d 0x30862a88559043e) (w 0x210a611c1a90f05 0x125c2594bf997f2 0xce2612c3bf151a 0x28dc2be4c278d0e)) (q (w 0xf9c2ab4a378b0e 0x30ae1de85589853 0x30262258c09088d 0x30b61c183850895) (w 0x3082617c3b90751 0xb5c1894c31877a 0x2f0c10481db0436 0x29cc54b85189867))))))) (q (q (q (q (q (q (w 0x30d614e87528a33 0x236a331c6630c0d 0x30de298853316c6 0x253a61cc29b1631) (w 0x2f361de8a75179a 0x155a4a0c94104f5 0xf7c2594c3b877a 0xc46084c3d87ce)) (q (w 0x1682608c4b5095e 0xbc5e14c3f84de 0x12dc5c24c419866 0xbc01885589887) (w 0x12bc1dc8bfe988b 0x12ba5ffc9ed096a 0x260c4094c4781a6 0xa6459c4813873a))) (q (q (w 0x15e622685789307 0x161a021c1db0085 0x1d2a624c57f083e 0x1d6a625c06b00ea) (w 0x312e62587cb00ce 0x248a626c45b0b55 0x27fc28b492388ae 0x1eaa627c45713ff)) (q (w 0x65c3aa4c5186c6 0x16fa629c8750f8a 0x292c0c14c558902 0x25bc0c987cd02fe) (w 0x5fa525c1870f06 0x64c3ee8c578266 0x13bc27887930f72 0x144428b81871496)))) (q (q (q (w 0x4643d34a4b88ae 0x1ed262cc8590f96 0x316e43387d90232 0x284a62ec4ff0a25) (w 0x25fc1d44c5f81e6 0x318e22b843898c3 0xd2a632c29b10e1 0x30fe624857f187e)) (q (w 0x319e43880750f89 0x31a611d86090cd1 0x31ae473800f0ddd 0xa22636c0850305) (w 0x2fc459ac28d166a 0x1b3a638c24118df 0x1f4c00987d3001e 0x3c00987ec98e7))) (q (q (w 0x7fc18c4c7590ee 0x31e604287ec98ef 0x5fa63dc13d0fd9 0x156263ec319019e) (w 0x147c2a94c7f8a3e 0x320e17983469903 0xa22642c0d10b85 0x2cda643c2210436)) (q (w 0xeac2ac4c898362 0x2a1c04584029917 0x90c1264c8d89ce 0x296c1a54c8f8522) (w 0xbac6414c918482 0x116423088b49907 0x13bc27887b89927 0x30441008090992b))))) (q (q (q (q (w 0x12bc2f385be992f 0x326e4fe84389933 0x10e264ec3ef086d 0x12146094c9f87de) (w 0x21403f80169943 0x29e40198c069947 0xc641a28290994b 0xc64142834c994f)) (q (w 0x2a1c2014ca98596 0x2140c2440389ce 0x120c6468a889957 0x5045308cab038a) (w 0x2cb436d4c8d848e 0x2b1a596c4cf0756 0x17bc5b14cad89de 0x1e450b4caf9686))) (q (q (w 0x32ce5d8816c9963 0x232265ac0910309 0x325664a87a909fe 0x2c725f3c24717cd) (w 0x32545144b1d8b8e 0x139c06983489453 0x32145f44cb78286 0x32e62c587d6990b)) (q (w 0x32ee6228203051d 0xa1a65ec1f51721 0xaa40fa828780f6 0x11ac1ce846c997f) (w 0x11b603e86ce88d7 0x42a660c4570a29 0x6c01d4cc38082 0x27c28b843b07aa)))) (q (q (q (w 0xfbc26a401b88b2 0x331609d84e28077 0x1a1413e804b0679 0x15ca663c235125a) (w 0x13bc3e64cc9846a 0xf9c1ee89289997 0x31cc0fb8a3687cf 0x16fc2e285d112f6)) (q (w 0x154a666c51f0f92 0x12143674ccf8ace 0xcc6664cd18786 0x99c63985670aa6) (w 0x9225bdc51f16f6 0x154c01981f712f6 0x147c3e48c730ace 0xcc16786ce999b))) (q (q (w 0x1b1a669c5531782 0x5b448487951682 0x1b3c06780cb0f9e 0x2d0615887cb0756) (w 0x2d04006831705a5 0x1f0c669854d0bca 0x76413182450486 0x10843e687d9199a)) (q (w 0x2dec1f583fd083a 0x1f4c3e483a91892 0x17142e885cf077a 0x1f7466883b90a3e) (w 0x17962f5831683b3 0x147c0ec8cd10b7d 0x34c10186ce83b3 0x2cc42df85c10492)))))) (q (q (q (q (q (w 0x7642ac81df0ba2 0x1cac3674b418a3e 0x12ca5bdc0d30e57 0x9145bd85c10bc6) (w 0x156410f8b4118e6 0x178e0ec89290a3e 0x1cac00682cf1841 0x12142e2472b8ab2)) (q (w 0x1cac2f185c496f7 0x2d046398243048a 0x24a428f8559043e 0x159463045e383b2) (w 0x76449487d30f92 0x76628f85e31892 0xb5a2f1c3ff088d 0xfbc47c472b81a6))) (q (q (w 0x318606884ae9683 0x12bc18980d3142d 0x7643ed4c739956 0xa3a668c7d5199b) (w 0x285a10fc225043e 0x1c8a669c185027a 0x138c51447238312 0x1c0f84cd589d2)) (q (w 0x1bf437f865d0ca6 0x1e29582110ac6 0x25dc3a581ab0f9d 0xbe612382f892ef) (w 0x20fa66bc22b0b05 0xe242924cd980ea 0x1d1629987448a4b 0x13624bbc97718a5)))) (q (q (q (w 0xe1c41544d9870a 0x11b6040846c9057 0x1cca072c36701c9 0x445dc47338026) (w 0x314e0088a9a9773 0x2f12365c37f0d95 0x14bc3924bc5801a 0xf6653083d88e4b)) (q (w 0x2c92634c1bd18d1 0x41c0dc4b258346 0x325e0178c9699b7 0x1cca66ec4010af9) (w 0xb44642473383ca 0x2cfe1ae8b3e990b 0x1da290c0110a41 0x2f0a03bc6050c42))) (q (q (w 0x340a2462183fe 0x30261ff8c0899bf 0x2a72670c9a30a25 0x543f64ce387de) (w 0x339e2388c1299cb 0x29aa674c3c50965 0xc62675c6e713ae 0x33be63c8ced859e)) (q (w 0xb0c16781d518e9 0x4d44394ce599ca 0x33ce0ce87a099e3 0x15fa67acb9d02fd) (w 0x2e1c2b142498492 0xc5c0ff81c2970f 0x1d7c22d88aa99ef 0x15fc62485a099f3))))) (q (q (q (q (w 0x33f60098c1e99f7 0xab467b8b9d0c99 0x34061f784d699ff 0xa22681c3ef0aed) (w 0x20c0564d058486 0x25564aa809e815b 0x14c400780130391 0x342615f87329a0f)) (q (w 0x174a685c0130385 0x116c45b45d38936 0x19443464d0d8ed2 0x15a41f287269a1f) (w 0xe141cc8ba287cb 0x33ac66047278712 0x33ae078860a9747 0x29ca688c13b09c9))) (q (q (w 0x3422382ca6b0e0a 0x344e1a6834b06d2 0xc4a68ac07b0521 0x1aaa68bc1f91a12) (w 0xf7453d4d1997be 0x29ee25784b513da 0x1ca468dc3c30aad 0x347e0d48ac69a3b)) (q (w 0x15fa690c02f062d 0x349667d8d2384d6 0xc4c18b81fb1a11 0x134c58e85f89a4f) (w 0x34a62ec87d4963b 0x7643eb4d2b8f82 0xcac68341d98fb6 0x263c1b84d2d8652)))) (q (q (q (w 0x34c61208bf09a5f 0x34ce009800f0389 0x25c469ac1190f51 0xfbc45d4d3782ee) (w 0x4a469a4d399156 0x34ee11582889a6b 0x23c269ec06b116d 0x3c3ff4d3f8bb2)) (q (w 0x4a43ca4d418026 0x46c3cf4d43823e 0x212c64f883e9a8b 0x9f44b489709a8f) (w 0x352e03081829a93 0x9f26a0c8cd1a81 0x3c37149e393c6 0x31aa6a6c8db0026))) (q (q (w 0x26ac21c4c6b8026 0x19c6a449ab84fa 0x2a1c53d84e29a9f 0x1d449a4d518902) (w 0x13452349359982 0x2b3a6a9c27f04f6 0x17842e14d558bc2 0x2d3453c89569aaf)) (q (w 0xa6c1ba4d598902 0xc840c883729ab7 0x168621685a09abb 0x357e29f82110ac5) (w 0x26426b0c0751155 0x1b645a44d6380ea 0xa640338a129acb 0x29a4483887c9acf)))))))) (q (q (q (q (q (q (q (w 0x23e44c0887a9ad3 0x35b62c58cc89ad7 0x13526b7c2cd0b85 0x7d41474d718cce) (w 0x4a4033817683eb 0x35d667a8cf69ae7 0x22426bbc4f70d51 0x11745d2489186be)) (q (w 0x35e6026823e974b 0x35ee27d84f70d55 0x35e613d8d7904fd 0x9ea6bbc4fb1aed) (w 0x81418b4c27984e 0x2b861018ae09afb 0x9ec13e801f03e1 0x4dc16283489aff))) (q (q (w 0x16941e985169b03 0x4cc5884d8388be 0x13dc22b8a629623 0x29cc6c184ef09f6) (w 0x275c51289a314d6 0xdd434a86990d36 0x19746bf4a638b16 0x1c6a6c3c6071b0b)) (q (w 0x1f45174d89890e 0x166e20b859a9b17 0x2f526c6c4ef0a29 0x182c6bd4d8f87fe) (w 0x182c35983b29b23 0x364e2268af08d67 0xa3a6cac0890499 0x36660448d9783fe)))) (q (q (q (w 0x2bc26cbcd211b2d 0xbc15a4af187fe 0x367609285fc9b37 0x2d92667c1f7199d) (w 0x113453f4b658c52 0x367e1518c4c94ff 0x36862fd856f09a9 0x2c764eb8a011639)) (q (w 0x36326d1c6e51981 0x1cc2fe4d8d88c2 0x741e786a09b4b 0x10540238495016a) (w 0x5d428985150bf2 0x1ce40aa815302ee 0x1a1432086111346 0x46427f833b0d12))) (q (q (w 0x13bc5cd404786ba 0x117468c40b58252 0x1056278882682a7 0xcea24ac2311429) (w 0xce2320c37305fe 0x24b4342827b060a 0xbfc1808c268d43 0xd5c35086931302)) (q (w 0x4860908d9c8d43 0x2856038806d0c11 0x158a5cdc0d305a5 0x9742d485a707a2) (w 0x4a458e4c2784ae 0x346609489cf09de 0x19526cec3ef1545 0x9ac2c14da7872a))))) (q (q (q (q (w 0x298c2ba4da984c2 0x28b411a858b198e 0xd5c14d83750d26 0x331e11a833894c7) (w 0xcf419c80c116ad 0x1a4c3428a6c9b57 0x25c2536c12906ea 0xb6c5e74dad80ea)) (q (w 0x1b4e16786d2979f 0xc5a52fc3ef14bd 0x14ec2d34daf83e6 0x36ce29f827e9b63) (w 0x8d44ba86870679 0x1ef63de82bc8d0f 0x36d61b3836916ed 0xdb26dbc3ab0aad))) (q (q (w 0x36e61a4834d04c6 0xa26ddc089051d 0x1840f38279051e 0x3043de42798526) (w 0x343c1b247bd837e 0x36f627785f89a1f 0x1e9a2cec59d0b05 0x91c68a4dbf86c6)) (q (w 0x3706122859c9a2b 0x1d9a6e1c0890521 0x324e649875b08ae 0x28d26e2c5670aad) (w 0xa9c1464dc780e2 0x1f026e5c2411b93 0x79c6db4cd999b2 0x373e03a81789b9b)))) (q (q (q (w 0x374615481f3051d 0x43a699c1e51a65 0x239a6e9c03f0662 0x239c6354dd59436) (w 0xa640358a4e98d7 0x2c0e14d8b029baf 0x1d526ecc1c30621 0x33026edc87100d6)) (q (w 0x377e5818ddd952e 0x37866608a9715b1 0x33026f1c29b18cd 0x2b0a6f2c45715be) (w 0x13bc3ae4de787de 0x332c3ee4de98ed6 0x1ed41b188fc9997 0x33044d289649bd7))) (q (q (w 0x1ccc699834c9bdb 0x13f427c86aa9bdf 0x37c63278bf289f3 0xddc0f3831b062d) (w 0x9dc19e4df384fe 0x37d634d868906ea 0x1ef200dc6190035 0x28942d34df786be)) (q (w 0x37ee00681469bf3 0x37f61b989651bd5 0x5a670cce10ce9 0x20da6ffc00f0026) (w 0x16c0b34e018252 0x381607381089c07 0x358a6ecc1c71bb1 0x19b26b1c3010606)))))) (q (q (q (q (q (w 0x3da336c6930612 0x1a4c320462f8c5e 0x19063238913137e 0x4b2703c3ef047d) (w 0x4b606186050c6e 0x18160d181ab0e91 0x18de2ad80990fb1 0x33462ec85d719a1)) (q (w 0x135626a899f09a5 0x267e459858b1169 0x1bd2704c9a51981 0x1bca705c00f0026) (w 0x230a706c00f0026 0x59a707c8f909de 0x1e82136c36b04da 0x8d435f4e11831e))) (q (q (w 0x384e4e185f48d7f 0x1bba70ac2611a65 0x2ddc00780130bae 0x385e2eb87c096ef) (w 0x175c5b74e198fb6 0x2dbc69f884e96df 0x386e08c81769a7f 0x2c8a6f8cdf10dbd)) (q (w 0x2fca70ec3ef0236 0x23d25f9c4f11362 0x1d9a70fc867046a 0x1d4c3b2876b12c2) (w 0x21ac4b887dc9c43 0x1f5c31b87dc9c47 0x37c66f88ab68c6f 0x389642c80750f85)))) (q (q (q (w 0x23b261acc3510cd 0x33443e04e278baa 0x92629a82489c53 0x21f2715c73914d5) (w 0x1dea716c78f0352 0x1dba717c1990326 0x1e2a718c1990352 0x1fea3c5c7770bb2)) (q (w 0x1db2719c013001e 0x1e5271ac193031e 0x38d671a876f033a 0x38ca706c8e31c19) (w 0x1d846ff4e33917e 0x1e9c27f88b88ec3 0x23f427f87b49bff 0x38e601c80fe9c6f))) (q (q (w 0x38ee454806b0eb9 0x1e4a71ec99f1171 0x37a40d3878309de 0x1e3c0ce87b49c7f) (w 0x22e44cf85fa9c83 0x5ac25380e89c87 0xcc609416b82ca 0x2322253c317096a)) (q (w 0x153c25a4e239c46 0x391e03e8bb89c8b 0x23e2724c075189d 0x30ca725c86b046a) (w 0x393639b8bc30066 0x23ba727c9ed0385 0x394e47d8e518baa 0x395645885d5116d))))) (q (q (q (q (w 0x326e37284591935 0x342a72bc5d511e5 0x252a685c1e5001e 0xef453a894b870a) (w 0x396e10282b49cb3 0x112a72ecd7d1bb1 0x46c42d494b9296 0x151421d4e5f8f3e)) (q (w 0x1c544e989fd04fe 0xa746268e618e42 0x399601982089cc7 0x29ca733c3ff146d) (w 0xa745794e6988c2 0x2afc48e87a895e7 0x39ae0e28586957f 0x382a4c2c98504f9))) (q (q (w 0x11843da4e0b8f5e 0x29ac4624e6d8e92 0x39c66908dd89cdf 0x209e39789bd104d) (w 0x285a739ccb10305 0x24fc50b4e759a42 0x12045a64e778122 0x5fc73b81829cf3)) (q (w 0x39ee51e8e729cef 0x168269ecd3d0ed1 0x9d46b4427184e2 0x35a62998d508b43) (w 0x2e1a6c0c3671b01 0x14b45b24b878a56 0x166e296859a96cb 0x38726b3c1951acd)))) (q (q (q (w 0x29845eb418b8316 0x11e0c7804697af 0xaca613c1cf184d 0x147c2df42b3837e) (w 0x2b760d18adc9c3b 0x10e25f9c18f17e5 0x32946694e7d88b2 0x301a0bdc17b0282)) (q (w 0x34ca603cb4d0062 0x1cac253426784ce 0x184c19d472b8626 0x60c67a8e74994b) (w 0x39d62c588d099eb 0x1d9273fc3870b7d 0x3a0611a8e1f053a 0x33ea4b0c45b12c1))) (q (q (w 0x1c9c637426f84de 0x6243d54727848e 0x3a162308de89d07 0xcea4b0c29d12c1) (w 0x2d12743c35d0232 0xc0f84e89896e 0x6fc30b851d0cbe 0x14a42968cc88007)) (q (w 0x95c16e820d0006 0x25d435f833d0502 0x26fc3838673046a 0xe09486470c96) (w 0x13c466089bb0075 0xc6d641bf823e 0x904699420d80ea 0x3634499897084af))))))) (q (q (q (q (q (q (w 0x14a60e28cfa85bb 0x197e7178e310f89 0xa0235fc1a70ea9 0x328a664c27b1bc6) (w 0xdb263ccc790356 0x1de267dc1d503ae 0x2a4a6f1c8530352 0x6c44ee4e8b8596)) (q (w 0x2b2603f8ac89d1b 0x3a3e2778b891b79 0x3a4618c80d31785 0x307a749c4571939) (w 0x1fc0dc4e95855a 0x1e8409b87ec9d2f 0x3a6663d87c5031e 0x3a6e115834f149d))) (q (q (w 0x71274ec34d0692 0x3a7e1a583490596 0x3a8609e81330de9 0x30ca4a0c94106e9) (w 0x247c2d54ea38b5a 0x3a963078964923f 0x42235fc6bf0ef5 0x1f12084c0df0366)) (q (w 0x4fc50b4e119c22 0x3aa6165834c9d4f 0x1e52755c1c50699 0x384670881a30332) (w 0x3ab643881990f95 0x3abe43c81990fa9 0x4dc758c1990d9d 0x1fb2759ce111d32)))) (q (q (q (w 0x14fc4d64eb19d62 0x2d9c60949ad8a7a 0x3ad666086e51372 0x33a2396c72d1939) (w 0x33a6244839f092e 0x3ade43c85d510fd 0x304a74fc34f1d3d 0xfac5764ce999d2)) (q (w 0x3ae61f083c495db 0x30ca75dc0d30625 0xf840874ebd8e6e 0x273473543e187ba) (w 0x6ac0d487469cd7 0x1f5c01d87ca9d7f 0x3a640d18ea09d83 0x3b0e0d186f49d33))) (q (q (w 0x1d52762c7f30a0d 0x181630287a10342 0x3b1e3e9819910ed 0x3b264df83571a31) (w 0x1a241b989450675 0x7fc6ca46898d36 0xa441108256928b 0x12245464257851e)) (q (w 0x301a6cac00d184a 0x7841244c07801a 0x22c74a42498a62 0x2dee1678b7a9d2b) (w 0x110e1c183850885 0x263a765cc471525 0x1c6a4c7c9650536 0xa6c2d3471b8906))))) (q (q (q (q (w 0x1e9c74388589d9b 0xa4c69d4e878f96 0x17fe11585fe9a77 0x2d7a2b6c56d04f5) (w 0x1ac4b04b5f8b16 0x1d9c0d2878e92c3 0x14a60ea85289d9f 0x100a768c2a30e09)) (q (w 0x7242944ed38906 0x3b561b18a6a8a53 0x30be48084ad185d 0x21a276bc13d0de5) (w 0x3b663b488f70c86 0x3b4276dc2a30ea5 0x546054edd86c6 0x3a21c3c389070e))) (q (q (w 0x21c0c24edf819a 0x44417a80ea9dc3 0x10942be40eb8216 0x282c520837085eb) (w 0x1cb6396803a884b 0x23e445c803b1191 0x39be73788c29dc7 0x275c5008ee309a6)) (q (w 0x1b3410986509dc7 0x2ce417282510a5e 0xdcc2fc848d08ee 0x22042c58ce28d9b) (w 0x1e84439887b10e2 0x3143664ce390fa 0x3b9e09484d29dcb 0x20e4774c5d910f1)))) (q (q (q (w 0x12cc5f583c49dd7 0x17644764eed830a 0x3ab44554eef9096 0x23440cc887a9d5b) (w 0x3bce0cc88729de3 0x1e02396c1290e59 0x3634190875b1592 0xa434e89a306e6)) (q (w 0x390c53187430e82 0x22a4438883f06ae 0x22b444188b3116a 0x6ac3ad4ef59156) (w 0x3b4277bc8ab10e2 0x23443af835719f2 0x21ca768c87511a6 0x1d9277cc75d0356))) (q (q (w 0x2f428e4efb8356 0xa7c16d83031dfb 0xdcc48e833b0426 0x1a7432786131672) (w 0x4a41ab8e430e86 0x22b445a88a910e2 0x270c5354eff8f96 0x34e43e783571546)) (q (w 0x21d446988bb11a2 0x3c0e36e86889e03 0x1f5a779cef30f99 0x26e401d4ef19de2) (w 0x1dec0c487c49e0b 0x6443b641898f42 0x47c1ae8d709e0f 0xec4394f0987de)))))) (q (q (q (q (q (w 0x1a1c33783571402 0x32243b2468792ea 0x1a1c43d87130356 0x44c0988c790052) (w 0x61c0c1817f00c2 0x3c2e2ec88388d0f 0x3c363c581a91dd5 0x1e32611cc2310e5)) (q (w 0x1fda787c87b0352 0x1e04644817f0262 0x144c0c38ef70352 0xd5c72187411346) (w 0x146277bc8b910e2 0x14661d7887d08ae 0x238424685930b99 0x36f42fd8213101a))) (q (q (w 0xd5c17286e114d6 0x29ac2c58758891b 0x133c28c848d10fa 0x1bc434e803b07de) (w 0x275c3728a2d1372 0x39ba246c5130dce 0x1d0228cc87306ae 0x146422b8b5596aa)) (q (w 0xa8c58c4f11918a 0x22e47568efe9633 0xcf405f86cc9dff 0x4a448e8ee706ae) (w 0x12343eb880910f6 0x193c30989b913ae 0x1bc437286e70d3a 0x2d5453546cd8a26)))) (q (q (q (w 0xd5c0cc87d908ae 0x2a8c4dd851096ab 0x2d5443e87c508ae 0x3c443668ef107de) (w 0x2d5603589aa8d9b 0x36764628d9d0fb1 0x26e41f787590075 0x32244e24759945a)) (q (w 0x378c0d5875302fe 0x245a789c853030e 0x2c7248bcd5d01e6 0xe7c2834f15939e) (w 0x2bfc2674f17873a 0xfbc11a8cc70aee 0x2bfe51689b90d0a 0x1c4a77dcefb11a1))) (q (q (w 0x3bec0d4878d1912 0x326e64d85149df7 0x3c660d7807f0305 0x3afc3c281a50ebd) (w 0x3c6e2ec88f29d7f 0x1a7437086131b55 0x3c7e77988ba9e3b 0x2e5428f84291d89)) (q (w 0x184c4e785c2972b 0x141c3a18499094a 0x13a42c484290bf6 0x1a543428f14939f) (w 0x244c6d64ec58d26 0x1d40144f158d26 0x4a43338ee69e43 0x3c8e2ec88408ccf))))) (q (q (q (q (w 0x3c9643883571c85 0x12ac4fe83ab1939 0x2cac53584710e72 0x55c5f64f2788ae) (w 0x1b9c6604bed878a 0x29ac57f87389e53 0x3cb61e98b869e57 0x3bd2797cae70dc1)) (q (w 0x3cbc18d8c7315ce 0x3c943a1869d10e2 0x298c287870498e7 0x44c63980290536) (w 0x3bdc39c89b91756 0x22d445988711e4a 0x143e45588ad1106 0x134424884530e49))) (q (q (w 0x307a268c3ef091a 0x13440c38c7918da 0x234c44e85c308e2 0xac416f85910b8e) (w 0xcec2fd85f914d6 0x8d430987390052 0xec6b886df1372 0xcea268c5ad07de)) (q (w 0x184c771833d1dca 0x265c66086f10dce 0x234477d8bab9982 0x3b14268880911ea) (w 0x114c36544d18b5a 0x268c26785150d97 0x31ce349869b1372 0x2ce417282130b99)))) (q (q (q (w 0x12342488c730dc2 0x17e42c8859307de 0x113c36545918bf6 0x268c26785150916) (w 0x164439c87411372 0x2b9c245c3ef091a 0x1646469880d11c2 0x16b42c88b451655)) (q (w 0x1d946518b008b23 0x173614d82a30052 0x2540d486870f19 0x23d446884570b9a) (w 0x1344089812b0b22 0x3c9c43a412b8e9e 0x143c095887d10f6 0x26410a8f2c8257))) (q (q (w 0x1b9438a8a730a22 0x21d42c5875908ae 0x1fac438887d10f6 0xd6e1ab835906b6) (w 0xcea095c5390256 0x24742458613017a 0x3b240cc86df0c8e 0x23843ec8d9d0252)) (q (w 0x3c9c43e85ad101a 0x6647628baa8917 0x23d443d87d70252 0x2842268c5ad1012) (w 0x32742b880990756 0x1cfc4fe8a2d144a 0x29ac2c584570e72 0x122c268409987de)))))))))) (q (q (q (q (q (w 0x4ac7808eff0917 0x14e42848b9506b6 0x20fa095c5ad09d2 0xea287c8b10bb2) (w 0x12ca2c8c58b1c26 0x1d8a343ceed17da 0x3c5c34346cb8546 0x2ba39fc12b0a12)) (q (w 0x1e040d9810d02c6 0x18407d875b089a 0x363428a831b0526 0x2ce44b9891d0a26) (w 0x3b1432386e70dc2 0x3ab41ab81291d92 0x22ac45a88710f96 0x122c780416389d2))) (q (q (w 0x1bc41508f1c8917 0xa7c22b8cc1012a 0x115c606865f012a 0x1f643e887cf19a2) (w 0x8ac2de86671c52 0x10a420e85830afa 0x12bc23884990a0e 0x58c2d684e90916)) (q (w 0xea245c5090e7e 0x199a3acca6b1386 0x12bc238882b19ae 0x4a44e7875909a2) (w 0x21dc43e87c510ea 0x58c78b84e90916 0x1c92245c5090e7e 0x124428383ad0812)))) (q (q (q (w 0x1b343f9872d0b22 0x16b4274872910f6 0x21f422b887910da 0xeb63e2812910ea) (w 0x1b946068e2f1981 0x3b9c59789b90b7a 0xeb425784711056 0x21e443a85d91072)) (q (w 0xd6443b887d0f8a 0x1cfc0b1848b06ae 0x13a409585091e2e 0x58e4df8d188257) (w 0x3cc49a43598c8e 0x32e43ec43ad8326 0x124649e88ee8917 0x1fea268c5d90ea1))) (q (q (w 0x1cfe095874f16ea 0xa8414f8cd71b55 0x275c59c86e10a32 0x1b9c2ec869d0c26) (w 0x231445e85150de2 0x1bb2404c87306ae 0x308c25983c517d6 0x10ac40481871df2)) (q (w 0x20ac28384230852 0x16b427484af0932 0x3c5c39f88c1117e 0x231445488bb08ae) (w 0x1d3c4ce412b8256 0x2a8a376c12b16ea 0x1f7239fc1991616 0x115c2388687161a))))) (q (q (q (q (w 0x142478b88d7095e 0x220445c88c909d2 0x4ae376812b11fa 0x3c02376c18d1e0d) (w 0x6a45c446cd8d9a 0x22ac43887811e4a 0x20ae73a88d29013 0x23be4698f2b11a1)) (q (w 0x123457f8e2b1c59 0x6a404a493d8b5a 0x1e3422b887b0536 0x23be477893d11ea) (w 0x3c4445d493d86b6 0x6bc03f880a9387 0x234c76888d10eb2 0x123404c8e2c9017))) (q (q (w 0x21ec1908b5c939f 0x115c28886f10d3a 0x202c4e788f50f1a 0xa42f68c1d00c6) (w 0x1b344e1835b127a 0x14e45ca84c71012 0x142425b85ad09d2 0x3b2456d435b8256)) (q (w 0x331a49ec7cb1d5a 0x11c415884cf137a 0x17e42e385bf0b82 0xd5c1f78aff0e72) (w 0xa24dec87511a2 0x21d44de83571016 0x3c345bd8e729017 0x17324dec1871d7e)))) (q (q (w 0x17b45bd8d7502ae 0x123454a8eef11ea 0xd5c4778029137a 0x131c25b85ad09d2) (w 0x61c6a545cd8e52 0x21f41f7848d155e 0x16b440585cd10f6 0xd6c39488090a12)) (w 0x13a409584b7098e 0x12dc27488091386 0x246c12b098e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,47688366808428672603897123629693132814),(3,31738066279019207557824551),(5,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073939),(11,80274013601808),(13,4371425231985412696714233838344356115507191822),(19,127242025229758921382625287),(20,1425454),(21,109962371203209),(27,1049465722005823671),(29,12765628834750780792858),(33,900819440941211782),(34,70427603630808318149271692),(35,2535548817783202240660741470543901),(39,827043686533867342118183862342),(47,111611974123661),(49,12215115830),(59,1582191371073917348503010435743750),(74,309514329630138468605683433504),(75,1504321028166901774),(76,4685546137609459657245335354990652),(86,62871780364736984255660168),(90,309514329630138465305336471574),(92,309517654212968340240143351840),(99,127242468005662085500534803),(110,1860105399534575642),(113,7859258829188887683219),(114,8117409665079062012051),(117,65289816399338940839116936),(126,10671472673),(132,6789108968389117878408),(144,117570471193471488694116358),(149,73450397984372781833797691),(150,1683603422718953213516427619811334),(169,153824247165813226898073070772647151149090),(177,1032515439619671655611281924127),(181,465519862336850895076083253388),(183,544757697290793403921059741836),(189,599219503048451557601918017682),(196,711654513232576545),(197,34156102417216046910119953),(223,279806791223248854758038175773),(224,194621209362531),(225,106663836270726),(226,106664104706182),(227,106664641577094),(228,15234908294),(233,14905419600110310195234),(234,106664238923910),(235,106664775794822),(236,1040418382992457758),(242,107214464712872),(248,10847144912192706764806),(250,792729753027199111),(259,819750800968704134),(260,1035923583082487942),(261,1035927981128999046),(262,18943669410329915909079727572120764447),(270,124807925784691),(271,128104850071694),(273,62871485144761566481203340),(276,1094503917571113162),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(292,129207985717422),(293,128654538801323),(294,1053944579131490446),(299,68915671633582329186009230),(300,212523165492200682788326650029407069528578917757329434),(307,1067478468093370536),(310,544750745893543643508466991252),(311,1067482319471222954),(312,1941645),(316,3288653839),(323,6494042137350181625991),(338,2271877479334687806636249575604240),(341,11879694480),(342,113812541137055),(345,2028404386284037923462673126735878),(346,133603213631654),(347,11585073225236054728730),(349,2312358119223893354409706884513798),(350,11289920815357093109778),(361,837769598330101906),(362,1089971177462849682),(363,1089973376486105234),(366,2535581004225145997741678519263246),(369,2535581004224740196409047903346705),(370,114859759342597481028821024),(371,63140865383266934065693321275441217602),(372,1860105398729170958),(378,1058470171273437386),(380,1103511113872875695),(391,101167352037427),(394,8965991421517195591814),(428,710651029405472784137509625887),(429,601708682713220336996920041531),(451,133603750527158),(458,14794739153262386675778),(470,279803768724178321057532600345),(471,309514329630174497402702397472),(472,1468216364308684806),(473,1468229558448218118),(475,127008761307337),(482,1035941177416278150),(486,96720780746995556891885600),(492,8412701700842472407194),(496,905332938857717908),(498,1049465170907709608),(499,1094503917571219657),(500,73450582456301174026977334),(505,8929070911221921120426),(506,7343049349592778218679346689310730),(507,12175328519691929477130),(512,119860593524939),(513,1053962723422486682),(514,128657491853515),(515,128657491869899),(520,1504253408134668358),(522,12765583798204147130397),(530,47150505307443287751524378),(545,13960339651),(563,8412670175645416308881),(565,14027440272),(566,932325396946477086),(569,1058459725644046478),(571,1522279351851835410),(580,1089990970819895442),(581,1053929182612791326),(582,4929204956426936712960420657209403),(584,15436529776),(585,6715331001493094449206),(586,17780452848009533727295386665674227718),(595,1035943376842064055),(598,1769667),(614,1094498968829092018),(616,100065222647824),(618,57491443542417847953778846112267059206),(620,1026942225639629000),(636,123314123386407213708361757),(640,2515266406971510306941989988876316),(644,14832844956),(645,12987016787981636993041),(647,126457663111246),(652,114856586921469712085499963),(654,282280554095039643588122443794),(656,68613440138143526198296711),(657,16242229475),(658,16242262243),(660,129205636579462),(688,3691638735738239548982752413351968),(689,1621353597059530792),(692,128108541313192),(694,91277921253052160548397094),(700,113808983597131),(701,71032915212461105579409543),(704,8670987641972487217325),(712,309520072839559989372977274906),(716,1094503917571096746),(717,307042076882487431396084695084),(718,1058458625931321514),(719,15906717868),(720,9664077871),(745,134706416476340),(749,213862662848566),(750,133605830877365),(753,1058466322915647630),(754,15637864614),(766,14351864145614343323654),(767,1860080661596823626),(768,14499438098204019736582),(769,30226429389155004641198104),(770,85771571437601),(771,14315123789751604543522),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3023169),(776,3514655),(777,3547451),(778,37782916774058281973399612),(779,14499591230488700059682),(781,3318025),(782,3219725),(783,3318029),(784,8929061901823173083271),(785,3481873),(786,3514641),(787,3547409),(788,14647165183078376472610),(789,127007553347786),(790,3186967),(791,14462490561363849658374),(793,3449113),(794,3547417),(795,111229809530197961249251358),(797,3318043),(798,500184299868538469886584078382),(799,3416349),(800,86742825904327642453377050),(801,309519165923712737481087778833),(802,3023135),(806,113811198828698),(807,3547423),(808,14794739135668052885538),(809,14499591248083033849922),(810,219909976801334),(811,215511930290230),(812,224308023312438),(813,7748069404107633590286),(814,3186983),(815,86871619936289),(816,10883876259756947619846),(817,11031603344631304355874),(818,3219755),(819,27808651527886044909617183),(821,3350827),(822,11843057419692470886414),(825,3481903),(827,34155991687194967395319822),(828,14497210503),(829,125359158345937),(831,3383607),(832,3547447),(834,3383611),(835,69521389061612539800182941),(836,129361814499863264477052954),(837,3121467),(839,3350845),(840,9798991939),(846,3547457),(847,3187043),(848,37781330205429361757511722),(849,3187015),(850,14647165200672710262850),(851,3219811),(852,14942313105852063088706),(853,15052993570294320398402),(854,3219787),(856,3285319),(857,252561531298705554139634548742),(858,3318099),(859,454634856505781752285016908601761049657410),(860,9798991973),(863,684626314707599393),(865,3481935),(866,3514703),(869,8486150854381987700785),(870,38884340952081438714239707493169750075),(871,86871217586206),(873,1094498968963309715),(875,2842945),(876,2842911),(878,3514715),(880,11806479192865622130720),(881,126453636186214),(884,133604757168309),(886,702645109115854879),(887,133050705952882),(889,9798991984),(890,85771705958428),(893,3383655),(898,37783101309053563100954672),(899,3416427),(900,32342381650910976496230442),(904,123615100291544634567647238),(905,128652659441770),(909,120960977428627),(910,15369126022),(913,10551785325185745502233),(914,35365286459720864111280180),(915,1058449279075877039),(916,15705358563),(917,73148498516802761632702644),(918,264946977058590268120166260767),(919,11585118278274758623261),(920,37783211994004011390222362),(921,1026919683100868776),(922,11806208973589243494429),(923,1035943925054292115),(925,100617193595046),(926,1053945129088696474),(927,240188176272882659873069162527),(930,128108541313191),(934,1053958323832209555),(935,16309223571),(940,309519165923766794971609792538),(944,810742502202146832),(953,83572682702872),(954,8966153550553756844166),(959,1094477526070542490),(965,126456052252696),(972,34156139261156903793066016),(973,34156139337730741036646417),(990,282270278373146871828672757766),(991,1058460275534569670),(1007,1094495119531794579),(1008,1589806406348177440),(1010,100065357119542),(1012,102264380375098),(1014,9798991936),(1016,12349530151),(1017,133605831188693),(1019,113259496652878),(1021,119856566419546),(1023,9798991968),(1024,133605831123122),(1025,24181431311140196295327758),(1027,23879015370781403396653070),(1031,14020088505352482938909),(1033,128657491878089),(1035,98967590600828),(1037,1058448728716075162),(1040,1040455772629557383),(1041,1630397080600928354),(1043,37782326473739374294351901),(1044,1094477525197996179),(1045,128651249950816),(1046,1094495670428213395),(1047,1044962121035997319),(1048,1089990971155439762),(1050,117269494144196338226946082),(1092,707150362641645626),(1096,123617277192009961460531234),(1152,133605361385670),(1153,783705507583754289),(1154,13429788191944845393964),(1155,95667176218673),(1156,12322934001327489499206),(1157,1026942225639678146),(1158,113813011112078),(1159,14497210569),(1160,11142049619144025038865),(1161,3383583),(1162,2629919),(1163,19647258425742143007178777),(1164,7711671380097067376783),(1165,1292568831210160160),(1166,10551947470165694996502),(1167,34155991763778153507848224),(1168,1058459725644292241),(1169,34156139369260888915304480),(1170,1292568830941724704),(1171,837722313356206107),(1172,1094503917638443206),(1173,1026940025743884441),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1177,2892063),(1178,279803768724178316658479456278),(1179,1035907085978312785),(1180,711647912471961630),(1181,7158183480145334345862),(1182,330788691472973879776758399948141286137915),(1183,127007485812883),(1184,19647258394225192691089440),(1185,1058466873409683663),(1186,8634008573885799587975),(1187,133605428519114),(1188,1026940026280878283),(1189,8412692695292820635790),(1190,3023183),(1191,15503868111),(1192,133603012305043),(1193,133605830647955),(1194,111526358554691710335696904),(1195,1058448728514674830),(1196,11142297321521979711530),(1197,103366643630123),(1198,133603213639863),(1199,101167352111239),(1200,37783101309046414865981457),(1201,1094478076094898346),(1202,11806425149669892284448),(1203,981870488190722141),(1204,2482463),(1205,702623118883528763),(1206,12282380327),(1207,12987016787981636935697),(1208,10551947470165694996494),(1209,86441775180659589822799886),(1210,11142315338119512449038),(1211,10604380193),(1212,1044962120431952007),(1213,1094481374629748870),(1214,133605831123154),(1215,16309305557),(1216,11806479192865622130736),(1217,96718677547955175890878481),(1218,14508844018487257410519054),(1219,10551974489564368805902),(1220,837771247731761298),(1221,19647258443765338347929626),(1222,7490080713748104462364),(1223,34154552733070276633559054),(1224,14508844000472858901004302),(1225,1044962122311065775),(1226,19647258394216945615552526),(1227,3121505),(1228,1022603758613384357447966777418),(1229,37781330205425513064038426),(1230,9798991996),(1231,1053955570891857998),(1232,10738720795),(1233,3514721),(1234,2892097),(1235,1445708812874547232),(1236,932341891634380945),(1237,24181431311148993462222862),(1238,31738103154494604124217358),(1239,3121439),(1240,1292586425543950368),(1241,3121473),(1242,1589806406616612896),(1243,87421711761561),(1244,3383643),(1245,2892123),(1247,3416379),(1248,2580767),(1250,6862904954082770862138),(1251,8043496567099238236206),(1252,7822338331541016559750),(1253,133604757135541),(1254,14765744323),(1256,1035929630799093894),(1257,3547439),(1258,127005875388591),(1259,3416445),(1260,1720473),(1261,14315123807345938333762),(1262,102815075917971),(1263,133606032556210),(1264,16309330098),(1265,1589797059895312398),(1266,1589797059895279630),(1267,14698610835),(1268,106664910012550),(1269,842260551895662682),(1270,195),(1271,29319698112943135964528654),(1272,1062978718233223343),(1273,819690869933613073),(1274,873801144329461894),(1275,1094504467595583658),(1276,19647258394225192422604814),(1277,120407261962387),(1278,3383631),(1279,29319698112943136232964110),(1280,3416411),(1281,114363102470286),(1282,1049465721267355831),(1283,1044962120432017583),(1284,1040432130981970062),(1285,85766269542459),(1286,8486340029205837258813),(1287,8929061886975671803965),(1289,19647110820264355939139598),(1290,122406174417886809864421391),(1291,12282118278),(1292,981870487116439579),(1293,16309330130),(1294,14497259667),(1295,14295441555),(1296,102816686727315),(1297,977394931881607310),(1298,3481969),(1299,1914091971019407408),(1300,14631010397),(1301,129206173802669),(1302,3383659),(1303,1040445877024571527),(1304,19647110820272602746191886),(1305,34156139382775536758947882),(1306,122407096840658888262115334),(1307,1058470170803519662),(1308,932342440987312263),(1309,3121515),(1310,87971601817747),(1311,102816753819802),(1312,1445688469694595098),(1313,19647258443769736931311642),(1314,100067437764751),(1315,16616688737389691836617105506075492358),(1316,2170465435547780508135207559380998),(1317,871575681013843603658654810191),(1318,11142315338119445266446),(1319,19647258394225192691040270),(1320,986375739971518560),(1321,6863008486290155315225),(1322,113810192195719),(1323,1508768004556062768),(1324,3481963),(1325,103915594293390),(1326,96218677321870),(1327,109411771653779054783848495),(1328,14698438810),(1329,20771479611373918284407259527203119136),(1330,8117553796213210562703),(1331,95667175825457),(1332,79169199677487),(1333,14020088508102268911676),(1334,3732416480631746550397719739105311),(1335,936862535235461255),(1336,133605361270938),(1337,13577366650333239574576),(1338,127007486197902),(1339,702630265642000443),(1340,14094229639),(1341,125359158345932),(1342,8523269556600267137170),(1343,932356185285451857),(1344,716152614697943104),(1345,14496882823),(1346,1720521),(1347,120410617782426),(1348,120407194755214),(1349,99517681959056),(1350,14094557319),(1351,8744783628215627874498),(1352,990912329109029063),(1353,1035928531555958918),(1354,29319845722916825407553568),(1355,3023201),(1356,16309248216),(1357,1026932878515650713),(1358,4612172457219889520669),(1359,6715263390866586460175),(1360,8154384215269987958920),(1361,12765561280205473407007),(1362,1094498968359362743),(1363,103915862737067),(1364,27808651491856696322809878),(1365,130306826453197),(1366,11806479192865420607517),(1367,34155733486843123370377230),(1368,13356005721448725102666),(1369,109412682498185),(1370,819708464737247286),(1371,104576695564619044209549341),(1372,309519165813032273038830600224),(1373,1292586425275514912),(1374,29319698112917294823981070),(1375,86446239585456102966550550),(1376,8412665670396320243912),(1377,12765709902292852490266),(1378,1562802403186245664),(1379,29319845736440270149648410),(1380,96217938993297),(1381,113810125037713),(1382,986402131606118542),(1383,1099011914909311159),(1384,986376289995956366),(1385,2974049),(1386,29319698112943136233275424),(1387,29319698112917294823981078),(1388,13577312604388730871887),(1390,4612122915974116999197),(1391,1589832797848731696),(1392,1040455772629491847),(1393,11806208973589042167833),(1394,309517654397557380915957006361),(1396,1058466873409683661),(1397,1094478076094898330),(1398,113812741693515),(1399,2007250),(1400,1058466322915647623),(1401,34155991763778151293124625),(1402,133606435250377),(1403,16309174450),(1404,15503843481),(1405,819708463931842614),(1406,109413756493959),(1408,716158662750642318),(1409,111225344855148633803726895),(1410,133604757119154),(1411,1720409),(1412,29319845686895725909377038),(1413,1562802403186180128),(1415,240188175867049786649616834577),(1416,932347937874485393),(1417,10551893412126692425745),(1418,1418702609883824188),(1419,122105197422654854925770786),(1420,96718234826095206831693841),(1421,102816485294234),(1422,1032515441575152628765896966170),(1423,127006881423399),(1424,981886983818403975),(1425,34155069322960886986653713),(1426,4612122915974116933661),(1427,15503868039),(1428,4612208486017445355549),(1429,309519165923766794971811274812),(1430,60147454136610015368790030),(1431,129207784677578),(1432,133605830910133),(1433,1058470171944542412),(1434,873795096478564498),(1435,87971601719431),(1436,11806479192865622065184),(1437,34156139261164601313984526),(1438,13577366650333239771216),(1439,4612203982417885093917),(1440,1053910488633172043),(1441,15503917263),(1443,34155991687204313848217632),(1444,12765709898993713274909),(1445,1720391),(1446,14094033031),(1447,29319845722916825407553565),(1448,12766097217358431739983),(1449,100957333674368742474727496),(1450,24181431311148993462222865),(1451,282280554205729115229634494482),(1452,2744641),(1453,55497337877413208415240027529328263234),(1454,11806353092076122865689),(1455,15385147571206445949020),(1456,14020088509751939129436),(1457,127558852821199),(1458,277331515939561726010775109666),(1459,1558361475721682970),(1460,100953275877079429279244362),(1461,6715317473095985897526),(1462,927841585306673206),(1463,15436529779),(1464,1801502528748806162),(1465,127008761110663),(1466,15503917191),(1467,8929251052458102587560),(1468,133606166618259),(1469,133605830877331),(1470,15503917257),(1471,133605831155925),(1472,127005942538409),(1473,100062068129825),(1474,1769543),(1475,31738066224962816010682402),(1477,37783211944482009621430304),(1478,1445708812874612768),(1479,87421711761553),(1480,792729752825897095),(1481,1058449279075868826),(1482,73450914551756390441533634),(1483,8929066404872709161106),(1484,14497161351),(1485,950361788171845811),(1486,101167351947411),(1487,127558852821063),(1488,777500098112323837167787278395),(1489,309519165923789313519502458912),(1490,13577366650333038387277),(1491,13577366650333038239821),(1492,120960977158219),(1494,1094503917571219669),(1495,134155989614649),(1496,8412710713539151020189),(1497,14020088509201847689301),(1498,37782916796570231252451357),(1499,2150183021712667094620374800023562),(1500,125358218264711),(1501,127008157253798),(1502,15503646855),(1503,8486322025257252274310),(1504,8560329705972183711912),(1505,1089973376687325330),(1506,1089998115900416135),(1507,1585386372356243488),(1508,1892553),(1509,12323397906179002335311),(1510,127008895525006),(1511,282280555164973319511150526504),(1512,100616454479923),(1513,125358889861314),(1514,120960977551507),(1515,8412701696994047139994),(1516,102816619479187),(1517,13355969693751284949066),(1518,1044962122311000233),(1519,123616834470152191827386402),(1520,936862535235526815),(1521,8634058125027915120782),(1522,29319845736440270149992480),(1523,8670987648019868377263),(1524,1094478076094660755),(1525,14496686215),(1527,1040428282691272873),(1528,103366643761299),(1529,3579078221848289452046),(1530,1622201),(1531,13289054374),(1532,977381181140508729),(1533,936862535503716487),(1534,114363102011527),(1535,1040456872946712730),(1536,1360178899908419598),(1537,19647221500734295821754394),(1538,103915862761628),(1539,133055537864839),(1540,71032804604059206437519502),(1541,8966135548799832473746),(1542,12282380441),(1543,1026934526239301767),(1544,126457931743375),(1545,126457931743366),(1546,1035948324644085894),(1547,133605831172274),(1548,8966135553747634798738),(1549,96218677100593),(1550,127005942538415),(1551,873794544776364166),(1552,8523413684433464967302),(1553,981868288160776225),(1554,14295883911),(1555,13578424996245335941165),(1556,1040450824424702118),(1557,127008761307302),(1558,13893132430),(1559,73450766964291902237212876),(1560,8523413689381267292294),(1561,73148498426729119146459270),(1562,837748699420827695),(1563,15369625702),(1564,96718234826095207838384153),(1565,127558852665510),(1566,1908937),(1567,1058470169796755610),(1568,73148498426729119146459279),(1569,729159),(1570,127008760782983),(1571,14496981139),(1572,129207784546474),(1573,927828394320977935),(1574,13577312602188029493265),(1575,34155733468823776722681870),(1576,702630267789516861),(1577,1026932878515314823),(1578,134156727894235),(1579,102815075917981),(1580,7600896314770914394139),(1581,837756402579406875),(1582,12987070831177165439005),(1583,160949132097932079029763121166),(1584,14496784531),(1585,12322934001327489499150),(1586,927803650880184367),(1587,927828388952268815),(1588,163425616307353245215308726278),(1589,1089970077414260850),(1590,96218006151303),(1591,7158183480145401471146),(1592,7158183480145401471149),(1594,98967590600768),(1595,100617260753031),(1596,6457076578413041164321),(1597,842260551895662656),(1598,824250002012627091),(1599,1094503917571063974),(1600,1094503917638443174),(1601,102816753819818),(1602,1099011912359174291),(1603,101716571013289),(1604,87421443252359),(1605,127008760971335),(1606,986391134476787871),(1607,837765749569536142),(1608,842269349196808334),(1609,113259362132049),(1610,119857237205085),(1611,7748560353097772302479),(1612,133605831098553),(1613,240188175867049786649616719886),(1614,12322906976431257542726),(1615,12322906976431257542670),(1616,1094501167113855110),(1617,788217355763310608),(1618,1950091627960090650),(1619,6899906538517589876878),(1620,6899906538516784504975),(1621,96217939001479),(1622,37782510941183411468107802),(1623,127008761307321),(1624,824246152782291087),(1625,4624931667823237017415489095368844),(1626,7600842272125008085126),(1627,986399381686542483),(1629,1040455770549117063),(1630,792729753027223687),(1631,788223404620783751),(1632,12987016787981905813536),(1633,7969898751338826858641),(1634,990912328639144093),(1636,91281500151093737711550502),(1637,981871586695684126),(1638,1058472916629209118),(1639,127008761045161),(1641,842273746303697030),(1642,115459191160925),(1643,129758144315435),(1644,7600878300365559554063),(1645,977382834770772112),(1646,8707921672962785788108),(1647,837756402579759239),(1648,1364644019581943840),(1649,8634058124475004092475),(1650,8965941876972216959040),(1651,126457662718035),(1652,8929260079450311245958),(1653,1012654900665982928595003260938),(1654,133602945056915),(1655,73448995838140904985714752),(1656,716158662817300544),(1657,702614872478982169),(1658,101167351988383),(1659,873799495061987474),(1660,927820695659610193),(1661,873802242028880006),(1662,564559297458000805908477755526),(1663,932346290217803935),(1664,12765628834200420999194),(1665,13355924648408021327914),(1666,1058442681200779430),(1667,124806650757288),(1668,8412557571359201657000),(1669,1026919682631073959),(1670,8929151952371149840465),(1671,2515266397298923014271456770277404),(1672,990912328102273181),(1673,68915671624569631903293594),(1674,8670811983992216232071),(1675,68915671629080378624761991),(1677,127558852329607),(1678,1053969871388590215),(1679,240188176272918693068134367257),(1680,101167351849095),(1681,1058470169125691562),(1682,129207784317098),(1683,8523422685585540047020),(1684,126454440845342),(1685,126456052301854),(1686,124806986391724),(1687,19647258430254539801411598),(1688,846779546028318867),(1689,1026919682631098536),(1690,981870484633411611),(1691,86446239585456102966550542),(1692,981897975645864011),(1693,96218407903275),(1694,8929151952371149299727),(1695,16242229430),(1696,98967590600800),(1697,711654509138894875),(1698,6862891406993494630427),(1699,827014676003959742973000204302),(1700,225322920576877649162462814222),(1702,1035926881885814886),(1703,225322920576877649162462814225),(1704,133605965389978),(1705,3367548648892260790728930442054176270729756678),(1706,1094498966815842487),(1707,133604757151922),(1708,8966176086144348184711),(1709,11806425149670160719904),(1710,11806208974138932191257),(1711,197919140020263),(1712,927794302950825999),(1713,23878388113937700028153887),(1714,10588994098295986184221),(1715,2398328957001978265617),(1716,133606300934298),(1717,11806970107764993884208),(1718,109412398870107956040917039),(1719,1099011913835569335),(1720,27808651491857247890653210),(1721,86441553675605619815735313),(1723,122408351372412926619615298),(1724,747805852612901954708832616486),(1725,123315045737123898500644930),(1726,127005942538375),(1727,747804643539490373091471999016),(1728,102816485187731),(1729,111234162421339913628229664),(1730,963208628226785770182269026344),(1731,411078048925814595148352666896638757109794),(1732,1094495670428459155),(1733,1040445877024596103),(1734,106390084321065885076029457),(1735,1058466873409659027),(1736,20771215915288153484462596383238602758),(1737,113813010571345),(1738,133055538389127),(1739,828762948562706567),(1740,932345739992227975),(1741,1094477526070321287),(1742,856720399472327736800746004539),(1743,13577312602188029632529),(1744,7708172341677700124820318760296474),(1745,15200626076827052007456),(1746,963141229284086599958348816394),(1747,282281160255194034617839009846),(1748,129206173704365),(1749,52174511276858908223245567086349860904),(1750,86441553765684210439553055),(1751,101167352111273),(1752,13577312604388663779376),(1753,11142306355109513519118),(1754,6973711533059362496566),(1755,127558852329543),(1756,842272098311438490),(1757,932341891634348167),(1758,14020088509750865256508),(1759,7600761188634916823101),(1760,1058458625931436205),(1761,932341341542989959),(1762,127006881947814),(1763,1002758937318736161087940681743),(1764,788225053955334286),(1765,842269349196734606),(1766,127558851551271),(1767,10551893420373096783894),(1768,824254950418817166),(1769,972870438513442961),(1770,15369650290),(1771,23878683284360327426474001),(1772,873799495061749894),(1773,927820692370874383),(1774,13614206086488030568480),(1775,279807093454708262015361998880),(1776,34156139369260889183739936),(1777,837753100084658209),(1778,34155991763780352463994912),(1779,104576695564622343550132250),(1780,981863890114289680),(1781,85769423691837),(1782,279803768724178326555694850080),(1783,8412557569709464420506),(1784,309517351944682983435171766286),(1785,792372905793825371783038238734),(1786,1059696320886729280101571313679),(1787,20771499792261859285553263124611678214),(1788,1914091971288039472),(1789,981871590655615111),(1790,11806618804453869215776),(1791,927827291655610446),(1792,6863008500583537827867),(1793,66498483964537087903039633),(1794,6789217058629136621704),(1795,737839769391406242160554893322),(1796,11843318655411913613344),(1797,810742502202245148),(1798,98967590600816),(1799,1053962166686457949),(1800,86871888371745),(1802,1026919682966642856),(1803,100066162270238),(1804,133053122068510),(1805,10551803340134145040398),(1806,1099011915513651410),(1807,1053944574902657067),(1808,579412158749192656499387793422),(1809,86446239720618523787264014),(1810,7600896314764337471503),(1811,128658296430698),(1812,129204831371294),(1814,83570400698401),(1815,83569393541151),(1816,711652310518341665),(1817,981883686357368922),(1818,711654513232846881),(1819,85769423954013),(1820,381160117260342301880228378392609048100870),(1821,8043708236831480209423),(1822,128656685768782),(1823,8043465042452072341537),(1824,702645112270495777),(1825,14020579451587936239676),(1826,127008828440743),(1827,125358218289287),(1828,279803768576604378913216659487),(1829,1053944575707963435),(1830,73148498539327906729353390),(1831,11208376454),(1832,15435980912),(1833,16242229360),(1834,133056343687246),(1835,15436054643),(1836,8523422702080093708430),(1837,1094501715594895495),(1838,1040438178900009106),(1839,8043618171433854951451),(1840,111527207249060129654824974),(1841,279805884750195533073965260814),(1842,1035937327380496551),(1843,8670987648569691291822),(1844,111225787599529899735777297),(1845,71032730821593108833255558),(1846,702640713217220636),(1847,114856586921469712085499964),(1848,873799495061749903),(1851,69822218374790119299350662),(1852,133605360787591),(1853,824246703410618513),(1854,12322861933837510909966),(1855,134156727894211),(1856,70729023284802011896602667),(1857,702614320642777113),(1858,8043428996612623147089),(1859,777488611213829415970521333810),(1860,729171),(1861,8486344547653704114310),(1862,842260551761551505),(1863,37783211944481459865616416),(1864,1089987120784138406),(1865,100949475383920686996774982),(1866,932341340804628614),(1867,6457085592759994351759),(1868,6899798441129268748321),(1869,57128054056024804384047118),(1870,463043377573595008880301309966),(1871,7158178974345274114109),(1872,842260551895662620),(1873,69520097640890996618215539),(1874,13614206068893428342816),(1875,986388934379659398),(1876,842273747041992851),(1877,7158178971596495143046),(1878,113260301500449),(1879,1035914782559707169),(1880,711649014466748449),(1881,6899793937529641377825),(1882,38219483386996769852060544562427592730),(1883,16242229312),(1884,1035941177348661382),(1885,116010826260627),(1886,73148498539320759702372486),(1887,83572547919905),(1888,856725236946700783730016108570),(1889,5756041750216765349921),(1890,794830952076856124832513220634),(1891,125904685375521),(1893,8486475152042897858694),(1894,13577312604388730609711),(1895,684626315714240545),(1897,1053962723153625235),(1898,114852565058373786924490781),(1899,842260551895662704),(1900,40213893416898180202086447055729336352),(1901,6862837375893064073265),(1902,309519165923766788923356061713),(1903,954879131560116373),(1904,113810125045895),(1907,12765561280206010277919),(1908,15435563063),(1909,15436529728),(1911,128658296979562),(1912,128653464518689),(1913,981871586695659553),(1918,282280554095039643588122443799),(1921,104881066652667023689252890),(1922,15237492540627860709402),(1924,309517351981630540618521722909),(1925,12214657088),(1926,1035927980054683681),(1927,1053925882802741281),(1929,6862904954078877925409),(1930,97019654687312215718232095),(1931,14832845001),(1932,96217939026065),(1933,15436054583),(1935,119857371365409),(1936,95662813470735),(1937,119858982084698),(1940,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac454893d10e1 0x16b4274848d0d9a 0x1612246c12b096e 0x129c189822b0b7a) (w 0xc9412d883f1b56 0x2d742fd831b0642 0x1b9c34e861313ae 0x6a42898a950de2)) (q (w 0x22b4438878106ae 0x25b22e6c5ad1156 0x18460889f90b7a 0x210c7628113030a) (w 0x233c14d85d91672 0x254467b46cd86ae 0x17b42ec80631013 0x614658875e9017))) (q (q (w 0x8ac5bd81131bae 0x2ce42c288431d8a 0xa414d86cd0bb2 0x16161ab88cf1016) (w 0x3afc2ec8e7b1085 0x233c4698585030e 0x12dc26385cd10ea 0xbfc6d5458589d2)) (q (w 0x84c12d8cd70672 0x184c4eb86e10bf6 0x1bc4373852f0d3a 0xd5c2898a951716) (w 0x1b3673d8f0c8a5f 0x13a429781871d7e 0x2022405c4c7096e 0x55c0c148098bda)))) (q (q (q (w 0x241c13f4157830a 0x10ec24285451962 0xa40ab80611822 0x27f443e84571012) (w 0x1bc4372883913a6 0x12dc27485130bb2 0x1d52477c8790256 0x23bc0c381a70d9a)) (q (w 0x16b42c2880b0ef6 0x12dc26385cd0a12 0x10741ad848d09d2 0x4ac24f85070852) (w 0xa414d88c48b0b 0x176454a88411012 0x230445d81a906ae 0x13a42c2878310e6))) (q (q (w 0x4ac263835b096e 0x365c4a885288b0b 0xc6c469829b0052 0x210c59c86e10526) (w 0x4a40c889171d8a 0x21d43e7878506ae 0x173626384e91176 0x12dc20e84290a5d)) (q (w 0x17b4253452f89d2 0x3b9c2ec84711072 0x14bc43987c510f2 0x197c28986e51372) (w 0x131c24685850b9a 0x12dc2d684e906b6 0xd6e095849f0a0e 0x1bfa246c58b14bd))))) (q (q (q (q (w 0x115c462452f8c3a 0x8ac6a745859152 0x18766ce88f48b9b 0x1f3a366c3ef1561) (w 0x2302405c8bb1b5a 0x2b1455148ef9e46 0x2d2c484493d8332 0xfbc267847111fa)) (q (w 0x27f446488b911f2 0x6a428986e51372 0x13a425b84c70f26 0xa6c6d985aa92db) (w 0x20240ab802900c2 0x374464788169013 0xa423881ff1396 0x36b477380610ed6))) (q (q (w 0x388c0948eb51626 0x23f422b88090fba 0x193c4e985091192 0x289437289b90de2) (w 0x21440d485130dd6 0x1e4c19a88b90bb2 0x23cc25b84e9098e 0x235c440896d172a)) (q (w 0x314a095c35b0256 0x14cc5e0435b8776 0x23421ddc53103ba 0xd546b848099e1e) (w 0x10543d3496d823e 0x2e1448449bd9152 0x1eac0c687ce9387 0x42a4e7ce1110ea)))) (q (q (q (w 0x115c3ec4a1181be 0x32943784a5f8f96 0x1afc43a4ac58562 0x176442146bf9d7e) (w 0x2b9e4dc8da295b7 0x144c57fc9a30d11 0x25ae4b5887c961b 0x16fa5a2ca070051)) (q (w 0x1ca4777850f16a2 0xe641cd85069697 0x1e52095c12b0737 0x624376876f0336) (w 0x1bb66df88b88313 0xe9c1d1849914f5 0xad454187748933 0x2d4678d88508eeb))) (q (q (w 0x356a5c2c45b1db9 0x9043994b899366 0x11645874bab858e 0x12c032812c961f) (w 0x26e421c84cf0076 0x116428a86e513fa 0x2eac1a4406587de 0x80c5c8412d8696)) (q (w 0x2eae4bd873c9723 0x12bc25984711659 0x7125e0c4b7165b 0x2fb64b18aeb026e) (w 0x21740cc8f130f85 0x2b6c4674c5390a6 0x133616684cc95b7 0x6647854c738d0e)))))) (q (q (q (q (q (w 0x32e656d8eaf1a56 0x1b32663c133136d 0x722668c6db14b2 0x33de18a8cd7826e) (w 0x29ca68cc45711e9 0x268c38a8cc106de 0xdbe22b870b145a 0x29cc0288f050e29)) (q (w 0x1be43358bdf0476 0xdbc55885750382 0x162c22b836106be 0x219c42e83ef0132) (w 0x219442f886b10a6 0x9d429c87e710b2 0x1b3451d8a6a8477 0x1be646b88d111a6))) (q (q (w 0x17ac2b382fb1a0d 0xf0c4bc81590482 0x16f467b8349068e 0x34740e441598b76) (w 0xd346998a7d0ace 0x5640ae836706d2 0x56629884850b7a 0x13a42d6823b095e)) (q (w 0x28ee1e189788b77 0x17a42e182d10392 0x8ec0ac85bb0bbe 0x15ca0acc4e90b5a) (w 0x16ee45c88b3133e 0x156253ec1f71b89 0xd1a67bc3c30406 0x352e4bd8137038a)))) (q (q (q (w 0x333c6f74315862a 0x33dc18a815d06d2 0x1fcc5988507074a 0x16b4274823b02b2) (w 0x1c120acc5090256 0x1b3414d845706de 0x214c433885d0052 0x8ee42c886510d6)) (q (w 0x6a45c6cb8d1871 0x21c445a883f0f02 0x4dc5f44d4f9156 0xfbc68c4d718392) (w 0x35c268cc43d0876 0x56428d823b164e 0x35c6274812b0a12 0x212c47a83ad0f19))) (q (q (w 0x35d666b8348875b 0x202646888090a25 0x144a415c82b11ad 0xfbc2b8882b0cbe) (w 0x26e452c86e51012 0x44c09984d30db6 0x12dc2638d4f0692 0x35d472d802916ea)) (q (w 0x8ec6b884710b7a 0x4ac28481590a36 0xeb4760480989d2 0x1d3c0e443ad8076) (w 0x34b40fd83109ae3 0x27740e44311859a 0x340c5c588f89aeb 0xd342e1822b0b8e))))) (q (q (q (q (w 0x25ec28986e5145a 0x356c47a4d9d869e 0x11c45f283ef10f6 0x144c378869d1b3a) (w 0xd3c28d8d750cbe 0x12dc2638d4f0df2 0x5840ae834f1ae2 0xd9c68383110052)) (q (w 0x146c11d880906d2 0x564274812b0a12 0xf0c0fe85568623 0xda468385670622) (w 0x146c11d880906ce 0x564284812b09d2 0x378c26389988477 0x162c5398ddf0e2a))) (q (q (w 0xa41f7829b08ae 0x21ac429886710ba 0x1fda188c85910ca 0x2e2453546f9826e) (w 0xfbc67c8b549013 0x266646888d30ebe 0x2dd427483150621 0x5745ba8baa9713)) (q (w 0x2e2627483111712 0x317a6a5cd4b1755 0x1f3c3c2829b00ea 0x21d442188d317f2) (w 0x35c60798dce97f3 0x35d642687d90f1e 0x1f3c3c2819117f1 0x26ec1d64bf990ea)))) (q (q (q (w 0x4cc5fc865f0a26 0xeb625b8d4f0226 0x1844cc8ce104f9 0xd2c2d081850456) (w 0x351a4ccc187035e 0x18dc03a89350612 0x18de22b81e70aaa 0x35d431b895b1991)) (q (w 0x274c32789fd144a 0x144c37886e50dd6 0x5ac0c3899917f2 0x396c0148d4f075a) (w 0x13a46a5800d0786 0x131c25b8b310856 0x159c0fe855482d7 0xda45d583c3001e))) (q (q (w 0x2cc45c4816b02ba 0x1fcc28383a50622 0x4ac27481590476 0x3bcc6ee41598a12) (w 0x4b42ad813315b2 0xf0c1018a7d0aae 0x208a0b5c8bf062a 0x333c51682890a36)) (q (w 0x38cc39c829303ee 0xd9c1b48e6f0e0a 0x230c2c5816b069e 0x308a0b5c8c508ae) (w 0x20946ef8ef3198e 0x23142c588bb02d6 0x232442d88731186 0x4ac27481591152))))))) (q (q (q (q (q (q (w 0x65c58741598a12 0x65e099818482d7 0x20da11dc1331955 0x19465143ad8bb2) (w 0x13a40b881571e26 0x19642a87e70296 0x28b448485410d99 0x66466086e513fa)) (q (w 0xeb45bd80650f86 0xfbc27488530622 0x21ac433885910ca 0x196394886310ba) (w 0x5844bd89dd1d55 0x55e099823b062a 0x44c39c85ff0695 0x162c1f785910bea))) (q (q (w 0x2b6c3728a4a8623 0x150625b8b4b1372 0x944660837510e9 0x6465f8c6912ee) (w 0x1442e287331826 0x11c41bf80c30456 0x28b44d18b2b0aea 0x1d041a783690d3a)) (q (w 0x17d418887430e72 0x162c2a085c70b22 0x9d439483ef0922 0x2cc42638eef16a2) (w 0x14f475740198e52 0x1b9464e85a50a2a 0x162c22b8a250d86 0x133c24886db1372)))) (q (q (q (w 0x2b6c77780c387de 0x642578b5108e2 0x141c28783a502ae 0x4ac03287290fe6) (w 0x66274850902b2 0x17642c58ddf10f1 0x2d442488eef1e1a 0x1b9a0abccc700c6)) (q (w 0x12dc289849116be 0x11c42df84af0b8e 0x32e45a88eef0186 0xa43948adb02ae) (w 0x194274850f0032 0x660ac812b0a12 0x31dc5f6815d1d55 0x2dec3ba80c3859a))) (q (q (w 0x19400c84cd0e52 0x564394812b0a12 0x3c8c5bd80c28033 0x6442d88c10a12) (w 0x1960ac87290256 0x377c7918c731de5 0x13a44398f171176 0x2304095885b1152)) (q (w 0x19441288c90b16 0x1ca400c88c3118a 0x31ba00cc50902b2 0x1961b98293069e) (w 0x30e214841d13e1 0x4ac0abc3ad10c5 0x5fa0acc019172a 0x586099834b02c2))))) (q (q (q (q (w 0x5fc0c38cc115b5 0x18413e86751346 0xa6c0b0822b032e 0x3bac099802909d2) (w 0x1d44f141618922 0x6a41908dec8623 0x3a740898984875b 0x2b6c71480750332)) (q (w 0x3bac28784910536 0x16f40e28beb032e 0x8ac01484af090a 0x38a41888cc0832f) (w 0x3bac5fc829b1c62 0x131c6a781610922 0xa42748197096e 0x30c2be85830456))) (q (q (w 0x1074214850902b2 0x645ca84990a0e 0xa6c712827c82b3 0xa463b8a1682c3) (w 0x1a1c3a785bd02c2 0x65e429822b095e 0x247a188c95f142d 0xa6c13d84cd8a7e)) (q (w 0x17b44a883110052 0x1bc44e98197096e 0x314c4338cc108ae 0x2164431885310ba) (w 0x564284812b09d2 0x10a42c1822b0afa 0x2e5424c8507083a 0x2572095cf170032)))) (q (q (q (w 0x15f40958dc11a5a 0x12642838429083a 0x284a00cc1590032 0x566034812b8546) (w 0x234a032c06506ed 0x6120cbc7b50346 0x62188c17f1d2e 0xac452140198736)) (q (w 0x80460e83190636 0x126614680288737 0x218a283c3891cfd 0x35122a0c7b106ba) (w 0x5e22aac175123a 0x9745c345a580d2 0x18aa2fac5ab0b52 0x2f4c5a145ff87f2))) (q (q (w 0x12ca31bc62b08ca 0x228c47383f917a6 0xa2c0144687877a 0x34fc3438d948517) (w 0x3cc095468785fa 0x2f840418e190ed2 0xc8447d85251842 0x1e441fd80610352)) (q (w 0x2f4c46a8e591292 0x228c47384bf098e 0x1a1c17e8d3f077a 0x21fc17e8d3f1686) (w 0x247c58f827e8d0f 0x1f6c0458833053a 0x1bc44e9864f130e 0x23ec3b481a712de)))))) (q (q (q (q (q (w 0x2f4c46a879108ca 0x228c47384b7098e 0x184315844d077a 0xbf469f868714ea) (w 0x1a1e17e8d3f1686 0xa6c4b2866d1425 0x19b603a829b1ac6 0x181c08b81151b49)) (q (w 0xc0c18e817502f2 0xc1c1818a42822f 0x1da403480968e0b 0x145427f87b70366) (w 0x1a4c34d89fd1346 0x115c47f8187098e 0x1a1c45b88fb11aa 0x1edc0d98768812f))) (q (q (w 0x25c1bb8aad0546 0x23fc47d818710fe 0x13fc4d88116812f 0x185c00d4117863e) (w 0xd8431186c30dca 0x16944ca864b1226 0x26d200dc0690546 0x13fc08b8515053e)) (q (w 0x1da40d987b706c6 0xc0c18e831f0036 0x204445088e5012e 0x23fc0c3887f01f2) (w 0x22dc47d88d508ae 0xd8c171401b8d0e 0x6b40d887b70ed2 0x23fc22b801b0fb6)))) (q (q (q (w 0x22dc0c388d511f6 0x1eda00dc87f0d0e 0xdd44348363198e 0xf4c35b40979672) (w 0x36342ca84f7022f 0x29cc2d485150a2e 0x27f451289a31b3e 0x25c34986990d36)) (q (w 0x21fc45088e50546 0x115c26384b30756 0x45a171c687116e 0x145c2ca84f709de) (w 0x29cc2d585a90a2a 0x1a6c4fe8a251346 0x239404b86930d32 0x12cc1d5887f1142))) (q (q (w 0x1a1c45b8457098e 0xa6c5648028812f 0x21fc1718769012e 0x1da204bc8d511f6) (w 0xa8c43480611b96 0x27f41bb86e10876 0x45e37886e50d3a 0x13bc46384830ddd)) (q (w 0xcc45bb81170a2a 0x115c1d588e70636 0x21fc47d866d0052 0x22dc17e80971c32) (w 0x33437740978d0e 0x2dd400d8097021a 0x34fc26384af0966 0x384377409785fa))))) (q (q (q (q (w 0x2dd404b832f021a 0xbf400d84c71a7e 0x38627788c6812f 0x25e47f809711a9) (w 0x45e0bf80d10ddd 0xbf469f8b75095e 0x235200dc01b098e 0x25c00d8e190332)) (q (w 0x1aaa00dc2fd10fe 0x103404bc4b90976 0x357428b8cc11122 0x1b0c34986e50872) (w 0x284c32589130542 0xc8422b80f302f2 0x2244208809685c7 0x1b946ae85171982))) (q (q (w 0x2dda208c4570d26 0x21a43de8dcb05b2 0x19fc0ba830b0566 0xa3c0fb84111226) (w 0xa4c14f82a104f2 0x19b40148d3f11ce 0x3cc19081590ed2 0xb8c039806f00c2)) (q (w 0x23ec47f887f0cbe 0x204400d879111aa 0x1a1c45b88e51142 0x25a159c2fd1c32) (w 0x23dc4f888690e22 0x16a45398589081e 0xfac40888a111ca 0x268c0ba85170e42)))) (q (q (q (w 0x1a4c34d869d1226 0x37dc185441186ee 0x1a046ae86e102ea 0xacc363869d0c9e) (w 0x3cc21a841104f2 0x19b4014832108ae 0x197c171807300de 0x235447d88ff10fe)) (q (w 0x2284408801b0f22 0x386434388b711ca 0x1ef418542b385fa 0xddc0ba835f04f2) (w 0x193c3408d5d0dc2 0x9e619080f30d3a 0x12e425d84fb16b5 0x1b1c37885171982))) (q (q (w 0x1bc03982b304f2 0x21fc32f845705c6 0x386446a88fb11fe 0xbf440888a111ca) (w 0x1e4434388b70bb2 0x2ea45a942798036 0x1edc46386af026a 0x13fc27d84ef0ca6)) (q (w 0x330425c84bb09d2 0x228447286f10a2e 0x9e400d87910bb2 0xace34388b708ae) (w 0xa8c0998b010ed1 0x2ab41bb88690f6e 0x6c3c883210dc2 0x104643f82e384f2)))))))) (q (q (q (q (q (q (q (w 0xace03082b30d3a 0x1edc46381af15a1 0x23fa21ac4ff09de 0x23fa159c8d50566) (w 0x1b1c34e80610822 0x8d44d542b38566 0x6bc507441187de 0x1fc1468183191a)) (q (w 0xddc01487690526 0x9e461c83731632 0x6c3c8887f0642 0x268c62185168b2b) (w 0x1a4c4fe843b0d36 0xacc34388b70b2a 0x115c46a459591aa 0x13ac2cd45a5916e))) (q (q (w 0x33041e583ef04be 0x10e42d4809d1b1a 0x289431189a30876 0x1a6434d8b4713fa) (w 0xc8458c82a30d26 0x1a7403f82e284bf 0x33046f686f10052 0x97c3b488ff09de)) (q (w 0xc842ca88c711aa 0x1e4445b88a110fe 0x1a1c13c85a50036 0x6a446a425f8566) (w 0x6c3c8825f10fe 0x3074014401b91f6 0x356c1b9831b04bf 0x2d1c0d287908567)))) (q (q (q (w 0x6c427831b065a 0x34f433b41a58546 0xc5c60e81e71066 0x6c42782a3034a) (w 0x9fa0d2cd0d0ed2 0x79c10088331a7a 0x10ea171c01b109e 0x22dc69e85959b6e)) (q (w 0x28946cf855b05c6 0x1a4c34c892d13fa 0x1da41518d0d116e 0x31f41008e768b4b) (w 0x18443444623801a 0x1a1e16083128d03 0x1bba3bac29b10fd 0x105c2d447bd945e))) (q (q (w 0x117437287150a2a 0x8c05d80f69047 0x3de0bc827f02ee 0x12742f88dd30ad1) (w 0x22dc1da83a90936 0x3dc03380750ed2 0x10244118913125a 0x18b42ed83950a72)) (q (w 0x12bc25986d10daa 0x239c07c832d097a 0x12dc45088e51146 0x6c427887f0332) (w 0x17c207bc8d50fb6 0x3e618b87450ba6 0x9d41cace8b0ddd 0x2f3400d884f0cf2))))) (q (q (q (q (w 0x1d445b88e700c2 0x12bc5e68ebd0fb6 0x19e4030827511ce 0x213c3ed8075116e) (w 0x224447f449b8036 0x25946ad86ab064a 0x228447286931046 0x127646a887f1022)) (q (w 0x1a646af845d144d 0x17f41bb86fd13b6 0x3bc07880fb00a2 0x5e413f817704fa) (w 0x1274489892d0936 0x228447280f70f22 0x21fc0cc84b71022 0x22da07bc8d50fb6))) (q (q (w 0x1d421d449b9686 0x113c2768514897b 0x3de07b88fa8c5b 0xc4c25782f10ba5) (w 0xd5c47f42f18be2 0x1da42308ed88ba7 0x1cac5e980830b02 0x148c47388ff188e)) (q (w 0x235443f819911f6 0x70c1608c6b1442 0x228c60e831303fe 0x6c427831703e6) (w 0x6c395884e8b03 0x113405687688da3 0x2b646a85170a16 0x4a45078cb3118d)))) (q (q (q (w 0x1bc4309833f0672 0x131c2618ab3015a 0x1b4425784b5096e 0xa3452d822b04ca) (w 0x32c4348c6b0b02 0x288475d80cf0582 0x235447381990386 0x7fc0f988fb10fe)) (q (w 0x307418982b1062e 0x2b600d884f1146 0x33fc6098ebb0ddd 0xc5c0ff80ad0fb6) (w 0x2b600d884f183a 0xa0c0c28b9d0ddd 0x6c427831703fe 0x2dc71c40cb815a))) (q (q (w 0x7fc34386ee8507 0x160600d884f062e 0x145c2ad84b705e1 0x1a6c51289a30b56) (w 0x2ce447f46d18d32 0x1b440e18a2110d2 0x31ac153876908c2 0x7cc0ff88fb0b02)) (q (w 0x32c3ed8199062e 0x235445180ad0526 0x2b600d884f10fe 0x32e00d8319109d) (w 0x182a2b4cc3d0ad1 0xb5c065458181de 0x1bbc0ff80ad0652 0x382065c01b109e)))))) (q (q (q (q (q (w 0x23dc2c58ae513ce 0x90412188690196 0x31ac18d887f11aa 0xcb43c8832b0652) (w 0x2b42f6801b109e 0x26a2070c8ff11f6 0x33043b488b7054e 0x32a368c4ef1b1a)) (q (w 0x268c36888c713ce 0xc6c43486e10d36 0x6a4195832918d6 0x6c427832d0f22) (w 0x2b42f6887f11aa 0x32e07088ff11f6 0x1da236ac13b1a25 0x23dc45b85e30106))) (q (q (w 0x29ac660844d08c2 0x1edc1b184ff0a2a 0x268c36888c70daa 0x19434a869b13ae) (w 0x23ec47f80e10196 0xcb463587910352 0x2b418d83290656 0x21fc46a88a311ce)) (q (w 0x36ba032c01b109e 0x115c55d40ad8442 0x83c13d40cb9b9e 0x12ec25c80f681c3) (w 0x3de032883311aa 0x94c19b81151a1d 0x9ec53982e11aa6 0x274c512837706ea)))) (q (q (q (w 0x1bac29f855f0d3a 0x145c56b891f0de2 0x186c1418a14822b 0x36c42b9428380e2) (w 0x369a19bc22f0b1e 0x83c523458f8972 0x9f405d80510046 0x274c0bc817704fe)) (q (w 0xc9a107c2e10c9e 0x185c2fe868301de 0x204445088e50c0e 0x1fc413d43278036) (w 0x20cc00d884f04a6 0x120c4a7461780ca 0x13e4275812e8d07 0x2c30586390d56))) (q (q (w 0x8c028860a89f3 0x5dc13f827d0176 0x1d4489892d1b9e 0xdd410786c68047) (w 0xeac34984bd06ee 0x228447284b305d2 0x1d425b887f1022 0x18e63ed80651066)) (q (w 0x19400d8395109d 0x3439b8c12872b 0x1cae0998b8e8da3 0xe4411a8b391209) (w 0x2e1c6c388690e1e 0x85c12e8d270c52 0xddc1ba831b05c2 0x1e6c378869d13a6))))) (q (q (q (q (w 0x2394473850b15e6 0x235400d884f1022 0x20cc47d877510fe 0x2d0a314c53900ca) (w 0x1fc6314870f896e 0xf5c13980550141 0xd3c6c385f50456 0xddc1ba82e1042e)) (q (w 0x1a744e98627144a 0x1e6c37886eb0b12 0x93c230850b15e6 0x23943f8870f0143) (w 0x1dd446a801b1022 0x1da429c883311f6 0x9ce032887f0556 0x85c49687150be9))) (q (q (w 0xc5c0d282e307a6 0x14e400d884f1022 0xdd41bb82e10636 0x1da423082730b4a) (w 0x20cc47d877511aa 0x18a20d2c87f00ca 0x1da415581a50142 0x235400d881111ca)) (q (w 0x20cc47d877510fe 0x181a050c53900ca 0xb8410b825d0bb6 0x28941bb83750b52) (w 0x145c37886eb0d3a 0x6c40888e5123e 0x23ec3ba887f11aa 0x2e1a0d2c0651066)))) (q (q (q (w 0x1845e64273842e 0xc5c0f382ab84fe 0x20cc3ba88e70636 0x69422b88b700ca) (w 0x213c47d88d50a72 0x81437742e38036 0x6c42783171442 0x239c10882aa8b4b)) (q (w 0x69422b88b70eea 0x19441988fb0a72 0xd7c47f42ab91aa 0x117c40882ab170e) (w 0x21fc47d8539034a 0x17cc47f45f591aa 0x94c6c286fc8c53 0x169c15585f50ac6))) (q (q (w 0x1a6c4d185130c52 0x21fc00d82e312ca 0x117c03288330eea 0x23ec46a8539034a) (w 0xddc18d85a48557 0x21fc15587210d3a 0x23ec03288330eea 0x85c1278b868557)) (q (w 0xc6c17085a71a4e 0x1c5428983770c52 0x19d449689a30d26 0x213c40888e70556) (w 0x20cc3ba887f0036 0x14e40d2845f00ca 0x361a10bc8fb11aa 0x174c43440e181c2))))))) (q (q (q (q (q (q (w 0x160a10bc87f042e 0x23fc1d788c707fe 0x1dd443f88d50b12 0x8d447b822b11f6) (w 0x23fa155c0651066 0x1842f188c7075e 0x169c5c3821104fe 0x204411a88f70556)) (q (w 0x194419877510fe 0x115c45b845f089a 0xb8e47d88d5034a 0x12c060801f0575) (w 0xcf419c8941149e 0x6c40888a105c6 0x1a4c342892d0eea 0x21fc6ad8699144a))) (q (q (w 0xaee032883311f6 0x12c060801f0cc1 0xce44a08a4f1afe 0x176c37e401f867a) (w 0x7c15585a70ac6 0x204445082bb03a2 0x115c45b845f0036 0x24b43ba88d5034a)) (q (w 0x1a6451286930d0a 0x20cc47d887f1ab6 0x8b400f40c180ca 0x204445080c1039e) (w 0x1a1449687750036 0x23ec43f8d5b0d26 0x1ef200fc0651066 0x293c0f3806117b2)))) (q (q (q (w 0x23ec43f87751282 0x6c42780651066 0xd3406986ee8183 0x231c09d8cc51b16) (w 0x23fc59284ef0f6e 0x7c43480c10456 0x22dc10b8a9509d2 0x23540d2844d08ae)) (q (w 0x20cc47d877510fe 0x7e050853900ca 0x2d4a060c1e71461 0x13f44fe8ddf081e) (w 0x12ec25c858f093a 0x6bc0d887b70f22 0x195425786b1022e 0x21fc45088e516ea))) (q (q (w 0x18e425b80a10a72 0x7c03288330eea 0x6c47d88d508ae 0x7e00f84b70936) (w 0x3e454982bf1c99 0x3932050c4af0966 0x19e425984af072a 0x6c42784b701f3)) (q (w 0x3e208bc01f00ca 0x19400d884f003e 0x19c29f89e481f3 0xdd20d2c96f15e6) (w 0x83e34e8377041e 0x19d4090861102e9 0xd4c13d8607064e 0x204445088e5046a))))) (q (q (q (q (w 0x20cc47d877510fe 0xa0c0ba421780ca 0x74c193845f0507 0x268c38a83370a2e) (w 0x24b438386330c22 0x239433786710cea 0x45c0d288111142 0x23ec3ba801f11e2)) (q (w 0x20cc036807111aa 0x21fc192832300ca 0x53c6bd8d0e8557 0x244c37881750a26) (w 0x36407f86310c6a 0x45422f86ab0072 0x18340e983270c36 0x85c15586171aa6))) (q (q (w 0xc8c192831703ce 0x23941bb83750636 0x6c42788111142 0x1b4038840910fe) (w 0x6943b4847311ee 0x1dd447881170f22 0x2354032883311f6 0x228c47380f917a6)) (q (w 0xa0a06cc01f00c2 0xc8c19281d3064e 0x21fc40888a111ca 0x7c4788117034a) (w 0x1c446a88fb0eea 0x3fe032883300da 0x1aac01c80db0205 0x180430581d30c32)))) (q (q (q (w 0xe60368071142a 0x3bc08080b702e9 0x151c2b685a6816f 0x1abc2af81eb0762) (w 0x3fc05b86010072 0x268c19b851708be 0x1bec5168633144a 0x1a6434d8913125a)) (q (w 0x23dc06c86930d2e 0x1c4036876908e6 0x204445088e5034a 0x20cc47d877511aa) (w 0x45c21888f100ca 0x3e45e984090f22 0x18400f88a311ce 0x3a9c1fc8bfa8073))) (q (q (w 0x6bc3db84f1118e 0x144c285844d0ed2 0x235400d884f0a2e 0x30ca05bc11711f6) (w 0xc5c5ce817b1772 0x1bc434e83770636 0x1f6c0c28183016e 0x6c42780610072)) (q (w 0x20cc47d877510fe 0x239c07c8bd300ca 0x37ca01cc01f1146 0x60a06cc69d13a6) (w 0x2f4c0408185016e 0x1da445188e701f2 0xe406c86f10a16 0x21fc03288330eea)))))) (q (q (q (q (q (w 0x23ec08b801b109e 0x14fc2d340b791aa 0x9fc1ba862901b7 0x192c48986730d26) (w 0x23ec3ba887f02ee 0x7c47880651066 0x3c4092832681ff 0x1a346bd899106ca)) (q (w 0xc5c328860d03ce 0xc6c1918325029e 0x2284472837706ea 0x145c22f87911022) (w 0x3fc478870d066e 0x3e45e9847311ee 0x142c3b488a311ce 0x144c05b87db003e))) (q (q (w 0x1c8446a81170de2 0x20cc47d877501b2 0x6c427887f00ca 0x8dc27c41038072) (w 0x9f44ba80f101de 0x1a4c489892d02f2 0x11cc47b80ff0206 0x1e4440888a111ca)) (q (w 0x239c07c8bd30812 0x117c28987211146 0x1bc428587690a2e 0x20cc3ba803901b2) (w 0x6c427887f00ca 0x1f6c46a88fb022e 0x4a407f40f9816e 0x33c5328869118e)))) (q (q (q (w 0x2a4c37787371d16 0x2dc3ed80f900fa 0x144c28584e90ed2 0xe406c86f10e42) (w 0x21fc46a801b109e 0x19441988fb0eea 0x28201cc117003e 0xcb433c84b3076a)) (q (w 0x6c4278039098e 0xc5a01cc01f00ca 0x12cc17883df0e8a 0x2de263832d0143) (w 0x15bc25c84350b35 0x145c0308d3d0fb6 0x9ec48484bd1606 0x27f451289a31462))) (q (q (w 0x157429f824f125a 0x31ac34986990d36 0xcac4b28ded168e 0xeac050831b0652) (w 0x1dd443f88a10966 0x22dc22b88f11066 0x1e4447d88d50072 0x213c032801f016e)) (q (w 0x1bc428b40a18036 0x1f6c07b8075041e 0x21fc40888a111ca 0x22dc22b88330eea) (w 0x1e4447d88d50072 0x213c032801f016e 0x5ec50740f78036 0x6140c18317035e))))) (q (q (q (q (w 0xdd40308d3d0636 0x1bc434e80d906ee 0x1b4405084b70a2e 0xe445b845701ee) (w 0x213c47d8775003e 0x20cc43f88d50036 0x3224377401b80ca 0x1edc3b489b70262)) (q (w 0x68c0d587db0f22 0x21fc00d81990352 0xd441b8401b91aa 0x8cc30481d3063a) (w 0x9f40f481ed045a 0x7e34e89d304fe 0xe6085890b0161 0x2972032c55b0aad))) (q (q (w 0xc841b940a1848e 0x3e622b89ee81ef 0x244207fc3631ab5 0x5042724103853a) (w 0x45627784ce8217 0x71a08bc95d02f5 0x2f8c225414f9b86 0x6966688ab682f7)) (q (w 0xc4c0ff82cb0385 0x13bc43a41e9862e 0x7b6195831283d7 0x156210bc4591935) (w 0x45c18b422d8402 0x2b4c3664117827a 0x93e36c84d68467 0x33f2141c27f0051)))) (q (q (q (w 0xcbc69942ab801e 0xfac1f242bb8662 0x4a4127897085c7 0xcde0678184864f) (w 0x216a1a8c9c10679 0x245a1b8cabf0aaa 0x21d442187851432 0xec62748514872b)) (q (w 0x2d1a1dac191122d 0xa8c2d443df8536 0x103e1218dc887cb 0x139a21ac11b0e45) (w 0x13bc289449b87fe 0x5ae1f7816a893b 0x59a27cc92502ed 0xc6c6f644fd81be))) (q (q (w 0x1ba406881d68a8f 0xddc180827a8aab 0x28c22acc69d13a6 0x1d46b18a130612) (w 0x163e48981768adb 0xa4411280610b29 0x33020fbc1f717de 0x34c16a459589de)) (q (w 0x174e23085148b4b 0x370a2fac4570a2d 0xa8c73446178406 0xa047408c348c33) (w 0xcc15a461b84fe 0x120c24082d48c53 0x11241ee84d88c63 0x5142714635888e))))))))) (q (q (q (q (q (q (q (q (w 0x19460c687348c73 0x342470682f30625 0x296a32ac1f311c6 0x1a4c489817700c2) (w 0x634189831b155a 0x44c1a18ed70fb2 0x1ed443e88fd03fe 0x394a330c65506d2)) (q (w 0x195413186610efe 0x80472946558402 0x1956120865512c6 0x342470683290625) (w 0x19560f988e30caa 0x9a47064661862e 0x19c61798289190e 0x244c58981130695))) (q (q (w 0x19c414983770d26 0x22445a831b0512 0x1d9c04287d9032a 0xafc32a825700f6) (w 0xb2c37988e30cc2 0xcac706824110fa 0x195418c82bf0cc2 0x1ea4551879e8cab)) (q (w 0x4a443346618f2a 0x38bc43a4671918a 0x9ee14d827a8d1b 0x11ba21acd650869) (w 0x175400d43e387c6 0x1a5e3078b0288df 0x1abe0a1874d0805 0x12ba34bc6971ab5)))) (q (q (q (w 0x6cc66146b189ba 0xd6e1ce835a8db3 0x317a377c22b1355 0x148c5f346fb8642) (w 0x91c154808317de 0x4dc0b2470f8142 0x1d1603a843c8e6f 0x1d3646b8c631171)) (q (w 0x1da6151891b1625 0x1e143e781910d19 0x26cc6de465f8cbe 0xa6c539468d86ea) (w 0x1e4623788ce8eeb 0x1ef643e8deb06e9 0x1f3a3edcc651169 0x314443a47f19996))) (q (q (w 0x209676388cc9023 0x20ce6498cf911a5 0x5da427c2470afd 0x10ea001c1290006) (w 0xf44139486988b6 0x86c51f8d329143 0x112c20d84489147 0x8247328a6e916f)) (q (w 0x3b9c2da8dbc8413 0x28044eb833b0b6b 0x25c40948647137e 0x228c18c48c789de) (w 0x1dfc13182cd12a2 0x23566b780d115d6 0x23964ae862917e9 0x228c473cd0713bd))))) (q (q (q (q (w 0x86c166877f04c6 0x178446a426385e6 0xb3418985310392 0x239416683131aaa) (w 0xc641318aea91ab 0x5fa131c2cd0626 0x2f4c5cc48e58362 0xcac18b48f18752)) (q (w 0x99a47dc1f911ef 0x239c69942678a6a 0x1204722872891cf 0xa6c70f48ff982e) (w 0x9e62eb8278920b 0x2e3a488c00d1d15 0x3460a49178262 0x24d627a8f08924b))) (q (q (w 0xaaa0c8c1910df5 0x6f45db41e583ca 0x1bee22d8e628557 0x5621adc3a106b5) (w 0x45c67a4159832a 0x1bee03586fa822f 0x5da04cc4ef0131 0x246e03382991236)) (q (w 0x17d24a0c4c71531 0x2240fa4949896e 0x25be4d185f483eb 0x7224c2c135136d) (w 0x354425a813f0786 0x119c5fe49998902 0xef472c84b29353 0x7524dacc31188a)))) (q (q (q (w 0x111a4e0c24b17d6 0x1eaa486c90d151e 0x1ac3b349df823e 0x27962c58bb493c7) (w 0x22243cf49ef88ae 0x132427484ff09ca 0x286623d84ae941f 0x1e12513cde310b9)) (q (w 0x1a52521ce351d06 0x291e1ab8b3902c6 0xd661ab835912e5 0x292e3c180f31081) (w 0x2fba136c26d02d1 0xa252dcbdd044a 0x2b9c2694a659b96 0x1dac04a875c94df))) (q (q (w 0x1f12547c7530eaa 0x1f343e187dd012a 0x2ace0948d009547 0x3e2268c4d10ec5) (w 0x397c0bb4ab78a7a 0xb442e24abb9a6e 0x86439d4abf890a 0x2b46006808e8e77)) (q (w 0x312c01482410521 0x2d044644ad380c2 0x2b9e03a8a6495cb 0x1d32569c06115a6) (w 0x1d3645c88fd15ca 0x33e2580c3030dc1 0x2a3a587c43918c6 0xed258fc75f1926)))))) (q (q (q (q (q (w 0xa8c3a54b2b86ae 0x1d2e55187c50fb2 0x1f3a508c92b1421 0x13bc45c4aa39ac2) (w 0x1f6403a88b49683 0x2d2e0308986968f 0x21aa5a9cb2b10e9 0x2d6e505879f06c6)) (q (w 0x2cda5a0cb411151 0x115c71e4b5f835e 0x2e25bdc5ab0b4e 0x99c2c340b986ae) (w 0x4fc3f642678afa 0x2e560308c629713 0x1d7a5ccc29b0051 0x18143d58875033e))) (q (q (w 0x21f422b8870833f 0x2ea622b88668c0b 0x35ea2cec2430b39 0x114e289851708a6) (w 0x17ec172825b0c0d 0x2ed61ba83730426 0x275c3838bdb0bed 0x2f6e1fe8bd2976f)) (q (w 0xac460b87291532 0x251c27181130676 0x2f76240889711b6 0xac419d81131aa1) (w 0x13a42fc85c70b86 0x26fc46d848117ba 0xf4c6bd4bdd93ae 0x8c66085f51572)))) (q (q (q (w 0x268c349829b08ae 0x2f861ab8d5b0d36 0xce402882510555 0x241554be78676) (w 0xf3c12c40098a3a 0xf3e06f873684b3 0x14762fd868b0679 0x12145bc87290b89)) (q (w 0xcb4502468b859e 0x1d440c5884a8e6f 0x23020c5c84d0f3a 0x350c3cf4a0588de) (w 0x46e69a885b0236 0x21ca573c06115cd 0x1da25fcc7830642 0x38044204769832a))) (q (q (w 0x1d9c0ca820e97f7 0x2034470889d0b42 0x6343da419590fa 0x116c1f2418d8fb2) (w 0x305614d85a887cb 0x144a610c32d1af9 0xdd41b9851504b2 0x244c31f86930dca)) (q (w 0x6212cc3550c8e 0x346504c2394e2 0xe241c285869867 0x102c2098570986b) (w 0xf544aa85aa8817 0x53404e441387a6 0x118431289a30ba6 0x15c616789d4829b))))) (q (q (q (q (w 0x12ba312c51f12a5 0xaca4aac47b0982 0x289a61ec513134a 0x1a824c0c3771302) (w 0x68c3bd4a27846a 0x1eaa625c76d0f0a 0x2c5419e4c518336 0x314e2eb8838962b)) (q (w 0x340a451c2451145 0x280438384cf0b6e 0x7ac438866f07de 0x14944408caf0502) (w 0x274401488a310f6 0x28845ec81e7050a 0x21bc43b822b038a 0x16b46298c0700c2))) (q (q (w 0x1fb20f5c1850992 0x27460c2802f1d52 0x6e2629cc070fd9 0x314c19586d5065a) (w 0x27445ec83171962 0x98c0bf818510ee 0x336c5f587ec93a3 0x21dc68482450daa)) (q (w 0xc5c18c817f11ee 0x314c0c28bd91962 0x23de131818517b2 0x288416588a30699) (w 0x21dc47b802f0fda 0x14140b648a3830a 0x336c24b80e911e2 0x27045a68d21020e)))) (q (q (q (w 0xd041328cb10fda 0x1cf412582cb057e 0x27440f58873191a 0x98c0bf887f1146) (w 0x7ae4378877030a 0x2d345c488771aa1 0x69c55b424b8902 0x1bec26388750ef6)) (q (w 0xa443c806110fa 0xc463f84b3096e 0x345408085005e 0x3c2a0d3c0790eaa) (w 0x31fc43c82659b36 0x197a15fc02f0062 0x181455e4341898e 0xafc42981290682))) (q (q (w 0x21cc0d387c500c2 0xc443a84b3096e 0xc9c5768abc857f 0x99442943418252) (w 0xafc03e89770682 0x2d3425b847110ea 0x21e403088730966 0xc463f81a70f8a)) (q (w 0x1fb20d3ce79005e 0x25ec40d42658272 0x1fb43128d50857f 0x1fb21a0c1a710ee) (w 0x12040d3849b124a 0xd745c546258682 0x273c27488751102 0x30442e384b71286))))))) (q (q (q (q (q (q (w 0x33c42985c31532 0x9943f687a10286 0x120412581a70c4a 0x179c4a8424b8682) (w 0x20e424282cf0b86 0x12bc3f688790bb2 0x9960d387ed090a 0x8402584750d65)) (q (w 0x327c21b803b099e 0x861f789fd1372 0xea2025c5e90aa1 0x1fb21a0cbad07ce) (w 0x28f43f643e799da 0xba43724437966e 0x61c52a865e85d3 0x21fe09484d68c4b))) (q (q (w 0x228e43e85a114e5 0x23de14c8067041d 0x1ec24e0c1411dc1 0x23da4e8c8f306c6) (w 0x1d8c44a880511b2 0x19c3ec48f78faa 0x9c42be47678ece 0xfec51b405f80be)) (q (w 0x218c53188f284e3 0x295644a88d9119e 0x20be41782050bc9 0x245637089151239) (w 0x19e2310c00d0c41 0x1a744c14ab7896e 0x2adc28b86f111e6 0x20bc49b876310c6)))) (q (q (q (w 0x270447b86f09307 0x235425b84890a2e 0x260c33c8a8d184a 0x23de417800d126e) (w 0x274c0ca84cd04fd 0x2a3a0cac5170de2 0x65625b819500ce 0x6543a580871445)) (q (w 0x19e41df827514ce 0x11bc46a8a8d0902 0x17b433c419591ee 0xc5c0fc8208899b) (w 0x20bc0ca844d099a 0x20c425a419584ea 0x92457e8b3312ba 0x14dc1d285330be2))) (q (q (w 0x8260068e470a62 0x112c2028c5508dd 0x14dc1d288db15fa 0x1334104872900fa) (w 0x391c4178275032a 0x2942244195832a 0x19e41df8a23006a 0x82604481ff051e)) (q (w 0xa40ca88cd1c8d 0xefc51141958412 0x2fda0cac1950cf2 0xefc0ca8405805e) (w 0xefc2028bb8832b 0x19e20cac19510ee 0x6560ca8625098e 0x21d43aa850b10f9))))) (q (q (q (q (w 0x112614d891e880b 0x112e4a885ed0e9d 0x2d6c014829318e1 0xdcc6fe8377069e) (w 0x189623787b0899b 0xb2c18b82050de9 0x20be18982cd0c4a 0x311c3d884b71879)) (q (w 0x1eac18982cf08de 0x20bc3d08b5b0f6a 0x61c0bf89ce88df 0x3aec66a846f11ef) (w 0x2cdc37a446f973a 0x25460c389cf033e 0x356c01481ff1bb1 0xcec342869312a2))) (q (q (w 0x1e9418983170562 0x1e7c3d08b5b0f6a 0x2546089846f105e 0x6124aec46f0de9) (w 0x25764a8895d1a42 0xa24c1cc1b0051 0x6543d38be112be 0x23dc4ae87950dea)) (q (w 0x20bc3cf846f12a2 0x1eac3d187970f5a 0x11be3d087b90f6a 0xa42bd853d0f61) (w 0x2f8403083ab1572 0xfac4c68c631212 0x14543d484e909ca 0x1e8c3cb87ad012a)))) (q (q (q (w 0x1a4c4fe87b50f56 0x1ee459c869b1346 0x5c419a8cdf0f42 0x28a4330457b8ad6) (w 0x1f422385e307d6 0x113422b8e6d0f4e 0xcd43da87ab0af6 0x2ce434989b902e2)) (q (w 0x9e203ec7a10f72 0x29ac64a8cd50902 0x1eac66f807d0f66 0xcd4237879d0f6a) (w 0x1a544eb817106ae 0x1f63d087b91672 0x9e42e384851741 0x29ac2fb84e9192a))) (q (q (w 0x1a4c34283570b16 0x15ee59c869513ae 0x17d403783c91b21 0x2634631890900e6) (w 0x1eb42748bd507d6 0x1ed43d587a30f2e 0x198626480b30f72 0x2a5425b8a9904f1)) (q (w 0x1a4c4fe83570cc2 0x15ec59c869b1346 0x1e84237879d02e2 0x15ee3d587b50f72) (w 0x46c52382b70f6d 0x1f437a857b0f52 0x1eac59c86930d0a 0xd5c19a846f0f3a)))))) (q (q (q (q (q (w 0x1f60b887a10f72 0x191c370830306e1 0x175c3db81630d2a 0x11bc3ce87ab0f52) (w 0x1e843dc8357066a 0xed44a0876c8237 0x1ee41ab846f0f3a 0x17c21b8c11b0f42)) (q (w 0x143424f84a51ad2 0xdc408984e3150e 0x9e208dc11b090e 0x46c237879d02e2) (w 0x2e442ec87b08237 0xa43a4811b0dea 0x1f4149829b0546 0x1e84237879d0f6a))) (q (q (w 0x46e089818480fb 0xdcc3498685067a 0x60c0d8876d0642 0x1d2403f828d0456) (w 0xa4c14d82a30052 0xd5c237879d0f6a 0x1f43ca87a10f72 0x8ac08d899a86e3)) (q (w 0xa363d087b9051a 0x1edc24282c91609 0x382c24fc79d0bae 0x1fc14682a70552) (w 0x107c5e9428d88de 0x1ec44fb874f0b32 0x17643d9822b0f6e 0x1ebc53186a10bae)))) (q (q (q (w 0x1e743d187ad0f4a 0xfac5ca898c883f 0x1ea42748bd51512 0x1d2430c8d8d0ba6) (w 0x1eac20f8029051a 0x1a4c4fe846f0f6a 0x1a6c4d18699144a 0xa363d087b91672)) (q (w 0x1eac2fa8c431211 0x1ebc607441f8f6a 0x175c54c87b6894b 0x17d466084b7192a) (w 0x1a6c4d184a50f4e 0x1ed43d587b91672 0x147c02544a58f42 0x1edc3d883c316ea))) (q (q (w 0x298c2eb85d90f66 0xa3437a84a50052 0x1eb403e879506e2 0x1ee43da87ab0f46) (w 0x1f6237879d0f42 0x5fc06484c70219 0x67c6258c890dea 0x1f40c389cf0352)) (q (w 0x277203ec7a10f56 0x34c32d40c9830e 0x1e9c14d84571d3a 0xc4403080810052) (w 0x1ed44ee81b9030a 0x1e84064800d1d42 0xf84021428d8f56 0x311c0668db9021e))))) (q (q (q (q (w 0x3426384b3095e 0x1e7c750828d1d1a 0x36e2021c00d00fa 0x1e9413c849f12f6) (w 0x11bc087c00d0f3a 0xa36021807d0f3e 0x33c0688af704f1 0x11bc3ce8043051a)) (q (w 0x240453c8bba8087 0x1cf213cc3c30902 0x12c4bc89290b7a 0x44c68f428d8bd2) (w 0x12dc263828d0eda 0x28a4593847116ea 0x1ec41e182790f52 0x1eac2eb85d90f6e))) (q (q (w 0x9e637a879d0f42 0x115c7368bfd0f4d 0x312a146c7b5089a 0x67c4e781a91912) (w 0x1e7c02182788623 0x3352021c46f00fa 0x126203ecc950902 0x1e9a1b8c2930536)) (q (w 0x268c660851514fe 0x6a41f0c4cd0d36 0xca4195876d1c16 0x1ed43d587a5065a) (w 0x11be021831b0f42 0x1ed43d587a507c1 0xf86021831b0f42 0x67c0648c791b95)))) (q (q (q (w 0x27721f0c7ab07c2 0x21403f86f50372 0x382c198821b04ae 0x9e224cc0430f5e) (w 0x126451f84a5827a 0xf86021846f07c2 0x10c194849f04f1 0x1e9c0ac874888df)) (q (w 0x3cc11081f5197a 0x1e843da879d0666 0x5663b680430636 0x382c3d38e090999) (w 0x1eac3d2832b032a 0x10c18d87a10f6a 0x14546c987a683eb 0x133434d89a31982))) (q (q (w 0x7d40ac83311c16 0x1e843da87ab0f4a 0x273c23780430636 0x1eca0acc3e10f2a) (w 0x28ac4eb833194d6 0x13346988695069e 0x1e843dc87b50f4a 0xf844e780430636)) (q (w 0x1e72199c1590dea 0x321419587b70bae 0x1bd4199836d1c16 0x10c2f0846f02b2) (w 0xdb4515833082b3 0x9f41158bf1069e 0x1454226844700c2 0x1a6c49689d71346)))))))) (q (q (q (q (q (w 0x25943d386930d2a 0xc6c3dc87ab1bda 0xa43d0829b0086 0x273a198c7b502b2) (w 0x9e2198c3310192 0x1bd418881f583ea 0xcc63d087ab0662 0x25640f38c3b0f61)) (q (w 0x1a4c3d3892d04f6 0x1db40d48c39075a 0xca4197822b0f3a 0xa414d83311906) (w 0x1e843da87ab02b2 0xa20acc0430bd6 0x8ac030808304fa 0x39b42d18583088e))) (q (q (w 0x1ecc2c487a7089a 0x29ac2fd8cc10a2a 0x1a6c49689d71346 0x1eac1b986930d2a) (w 0x10c18d87b90f6a 0xcc60ac87a116b6 0xa6c69783050849 0x1fc0bf80290226)) (q (w 0xcb43ce818300c2 0x273c0d4819f1896 0x2d6c3cf8331030e 0x1e843da87ab02b2) (w 0x1bd20acc0430636 0x32545ea87a10622 0xc160ac84e90f56 0x1e7415b89470f6d)))) (q (q (q (w 0xcc454183188663 0x1a4c342833b0562 0x1db45ad879f16ba 0xc6c3d08c890216) (w 0x139408980430bda 0x1eac64a8bd50dea 0x5da198c15909d2 0x1334349891315ce)) (q (w 0xcac0ca800f0f4e 0x1e843d287af0652 0xc1408980430636 0xcc40a287950dea) (w 0x1eac64a84e517aa 0x51413c815909d2 0x32542728bd50662 0xcc60ac84e90f56))) (q (q (w 0x8ac2c185890f31 0x44c5ad879f067a 0x5642748c9509ca 0x1ecc34986851cda) (w 0xddc34c8a250c32 0xc14021831b0546 0xcc43a487b90f42 0x1e9a199c7b50f56)) (q (w 0x1e545898279032a 0x1a4c48983330216 0xcc43a482a306ee 0x2f5408983050dea) (w 0x5642748c9509ca 0xc6c3d087b50f56 0x86c705410b8086 0x37ea0accdcb04ae))))) (q (q (q (q (w 0x42c02185ed0d62 0x28a45858ac28437 0x86c37a81430f52 0x42c1f587b90f56) (w 0x10c2f68c608437 0x95c14686f484af 0x1eaa10dc7ab0436 0x18c42574257851a)) (q (w 0x36e42f687a7032a 0xc1610d8043147e 0x18403a81590051 0xc1459188030e92) (w 0x42c1f587af04ae 0x10c10d8a3f0f2a 0x28a40fa41598f6a 0x86c51f800d02b2))) (q (q (w 0xb2c08741598086 0x28fc6dc81590dea 0x6120acc0430436 0x18643a441f58282) (w 0x318c3d3898d0102 0x1ea40fa83eb00c2 0x27f44dc8a251586 0x1ed43d586930d32)) (q (w 0x42c1f587a10f72 0x133424c80288437 0x1e843d2821b1bfa 0x86e0ac80430636) (w 0x86c51f83290949 0x1bd20acc04302b2 0x1eac4e783110192 0x21464840c98f42)))) (q (w 0x5640898a3f0932 0x1e9a10dc0430192 0x268c13c8195083e 0x2594349869b13fa) (w 0x1ed437a821b0052 0xfac021831b0f42 0x10dc0c90216 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915171187442776304508942),(3,31738066279019207557824551),(4,18943649122957368540276134029824450600),(5,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073939),(11,80274013601808),(12,133605495619790),(13,1982578),(15,589385676195812714046778662438842814054414),(16,562165579976300144974562315531499812175906),(17,8377647825138995449960361045000223),(19,127242025229758921382625287),(20,1425454),(21,109962371203209),(27,1049465722005823671),(28,37887480772766443279360019608707891336),(29,12765628834750780792858),(33,12349308956),(34,70427603630808318149271692),(35,2535548817783202240660741470543901),(37,127008761389254),(39,827043686533867342118183862342),(47,1058470168789909645),(49,12215115830),(50,127006881923177),(59,1582191371073917348503010435743750),(62,1094460481693556829),(74,309514329630138468605683433504),(75,123314123386405014953541657),(76,571966081251154743316013768764),(80,1058448728514699406),(86,100617193644201),(90,309514329630138465305336471574),(91,133056343498905),(92,37782916774043986778521632),(96,50475051297868320851886094),(97,1058467422225785007),(99,127242468005662085500534803),(100,102814806450204),(101,279803768576604364068803043350),(108,130872971774374953070362638),(109,13577312604388663361575),(110,1860105399534575642),(112,411078048925822023393198867443441444667426),(113,7859258829188887683219),(114,8117409665079062012051),(117,65289816399338940839116936),(123,11806208974138932199449),(124,34155733468823776454246414),(126,10671472673),(127,96718677764131256539545629),(129,11142342353119804121105),(132,6789108968389117878408),(133,13557268508),(135,56523997393481257561776156),(138,12765709902292852555850),(139,842274297670262939),(141,10671472667),(144,117570471193471488694116358),(149,279794095989244148338743451662),(150,73450656103665879947215002),(166,8701433523733667265032464413892622),(167,62569069307998211073687698),(169,153824247165813226898073070772647151149090),(171,126456320933946),(172,842258894372962330),(176,6125797787819870336855373083172906),(177,1032515439619671655611281924127),(181,32342344757422828875407377),(183,544757697290793403921059741836),(189,1053962173465280654),(196,86871888822305),(197,579410950266383153657041829919),(198,711654510548230177),(200,2398324453952106733582),(202,13893034119),(203,85769423691809),(207,10470162465),(210,309519165923793816569373777949),(211,1094503911664967744),(223,279806791223248854758038175773),(224,194621209362531),(225,106663836270726),(226,106664104706182),(227,106664641577094),(228,15234908294),(233,14905419600110310195234),(234,106664238923910),(235,106664775794822),(236,1040418382992457758),(242,8412526041763293757582),(244,873801144396603567),(245,842273746303795264),(246,12282380457),(248,10847144912192706764806),(250,120409073901710),(251,100953829121806994521063503),(259,819750800968704134),(260,113811735830663),(261,1035927981128999046),(262,18943669410329915909079727572120764447),(263,71946493676246668789299004826024402958),(267,29319845682389374684241934),(269,842260551962869788),(270,124807925784691),(271,128104850071694),(273,62871485144761566481203340),(276,1094503917571113162),(278,1040455772025577647),(281,106692315775975040398090319),(285,842269348257308807),(286,10994736874783114616842),(287,10994736881380184383498),(292,129207985717422),(293,1094503916765306944),(294,1053944579131490446),(295,1292583126337929242),(300,390660774542806199975480254115423709274138),(303,127005942538286),(305,133603213631642),(306,1094503917503504448),(307,1058470170803470504),(310,66497783078335928956305556),(311,1067482319471222954),(312,8670987641972487307438),(313,31738066224965565326655522),(317,11142342363015744405542),(321,1360182748199043086),(323,6494042137350181625991),(325,792727004046802990),(326,702635765414895644),(338,2271877479334687806636249575604240),(341,262473513392659557448776220682),(342,113812541137055),(345,96722588789153246367678496),(346,133603213631654),(347,11585073225236054728730),(349,1026922431410167961),(350,11289920815357093109778),(351,73450914385104509645045894),(361,837769598330101906),(362,1089971177462849682),(363,1089973376486105234),(366,2535581004225145997741678519263246),(369,1049465170907430987),(370,114859759342597481028821024),(371,63140865383266934065693321275441217602),(372,1589889421086941198),(376,1089998667669504183),(378,1058470171273437386),(380,1103511113872875695),(391,101167352037427),(392,702635765414764577),(394,8965991421517195616390),(403,27506087995559712257204238),(411,98416962199694),(416,73450914551760238665105602),(424,1292566082363932698),(428,601676641603635984366515249166),(429,13490135175),(439,7362824205291480153206371719323709),(440,765690009562390577),(451,133603750527158),(458,539796869009287016404792639519),(461,571983612962746249051568865306),(470,279803768724178326555627741209),(471,309514329630174497402702397472),(472,1585388571379499040),(473,1468229558448218118),(474,2398346975798534291481),(475,127008761307337),(477,127008962429102),(482,1035941177416278150),(486,96720780746995556891885600),(487,56826413324833400894414988),(492,8412701700842472407194),(495,34155991687204313848209440),(497,119311039037584),(498,13577312604387052888081),(499,1094475325906141248),(500,73450582456301174026977334),(505,8929070911221921120426),(506,7343049349592778218679346689310730),(507,12175328519691929477130),(512,119860593524939),(513,1053962723422486682),(514,1585346239577718816),(515,128657491869899),(517,1630361895557537869),(519,1058442131310518414),(520,264946674421302480245042307086),(521,279801350429790208583092281358),(522,12765583798204147130397),(538,37782289539703984942719001),(539,720663362090967104),(545,13960339651),(548,279805884528870633537433624608),(549,16308953235),(553,8276094665860160089353458796740640),(563,8412670175645416308881),(565,14027440272),(566,932325396946477086),(569,1058459725644046478),(571,1522279351851835410),(580,1089990970819895442),(581,1053929182612791326),(582,896306371543924372040243961903),(584,15436529776),(585,6715331001493094449206),(586,17780452848009533727295386665674227718),(589,1058466323049865370),(590,12987070831177367224352),(595,1035943376842064055),(598,1769667),(606,12322785372643577421855),(614,96721223685079435087118368),(616,126456052187152),(618,57491443542417847953778846112267059206),(620,1026942225639629000),(636,19647110820264355939172366),(638,66496823744058005826723980),(640,2515266406971510306941989988876316),(643,16376553667),(644,14832844956),(645,12987016787981636993041),(647,126457663111246),(652,114856586921469712085499963),(654,37782916774041237999403034),(656,68613440138143526198296711),(657,16242229475),(658,16242262243),(660,129205636579462),(663,2957581),(672,8486340029207381065789),(675,458071970269077539887304269856),(682,8965991420967037132934),(684,130868618297737561342558240),(688,3691638735738239548982752413351968),(689,1621353597059530792),(692,15638249640),(694,23878683261842879380979743),(696,1094501715326394515),(700,113808983597131),(704,1012654900665982928595003195398),(706,981897974974726225),(711,1860004240370647054),(712,309520072839559989372977274906),(714,106390084321065885076414496),(717,307042076882487431396084695084),(718,1058458625931337901),(719,15906717868),(720,9664077871),(722,1089987120515678387),(730,517286689366230118061172669833153459150879),(733,13356496664934795034666),(742,423402998674928286149736914961),(745,12987016787981905428497),(749,213862662848566),(750,133605830877365),(753,1058466322915647630),(754,15637864614),(762,12987016787981637378080),(766,14351864145614343323654),(767,1040451924406165709),(768,14499438098204019736582),(769,30226429389155004641198104),(770,113256207884352),(771,14315123789751604543522),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3023169),(776,3514655),(777,3547451),(778,37782916774058281973399612),(779,1040445325121503367),(780,111225787599529899735916561),(781,91282533294879697443012622),(782,856725237389422652494229135419),(783,3318029),(784,1089973376687399047),(785,8523220008757223383184),(786,133056343277596),(787,3547409),(788,1094484123408851079),(789,127007553347786),(790,12986944727088460570656),(791,14462490561363849658374),(793,3449113),(794,8412710712440176369806),(795,8523422696581864374417),(796,66499000698567076326113426),(797,3318043),(798,500184299868538469886584078382),(799,3416349),(800,86742825904327642453377050),(801,309519165923712737481087778833),(802,3023135),(806,113811198828698),(807,3547423),(808,11806208973589243486237),(809,14499591248083033849922),(810,102816619552880),(811,215511930290230),(812,224308023312438),(813,7748069404107633590286),(814,3186983),(815,10604445729),(817,11031603344631304355874),(818,3219755),(819,27808651527886044909617183),(821,3350827),(822,34155069282441135797829663),(824,981886980864598043),(825,3481903),(827,34155991687194967395319822),(828,14497210503),(829,125359158345937),(831,3383607),(832,86747179358447586068660250),(833,127008291545235),(834,3383611),(835,101167352160403),(836,129361814499863264477052954),(837,1094503366204514451),(838,309520072249192106574746091552),(839,3350845),(840,9798991939),(843,279807093454649707523289243680),(846,3547457),(847,3187043),(848,37781330205429361757511722),(849,3187015),(850,14647165200672710262850),(851,3219811),(852,14942313105852063088706),(853,15052993570294320398402),(854,3219787),(855,8634062628076712738963),(856,120411020419227),(857,252561531298705554139634548742),(858,3318099),(859,454634856505781752285016908601761049657410),(860,9798991973),(863,10201727009),(865,3481935),(866,3514703),(869,8486150854381987700785),(870,109412398870107956041179215),(871,86871217586206),(872,1035941176275222675),(873,1094498968963309715),(874,68916852234211894783967389),(875,2842945),(876,7969898749689559416977),(878,3514715),(880,11806479192865622130720),(881,126453636186214),(884,133604757168309),(886,927827290380312637),(887,51684530623402246461054990),(889,9798991984),(890,85771705958428),(892,7600900817820719300686),(893,4169432591649756012561),(898,19647258443769185967489047),(899,3416427),(900,32342381650910976496230442),(903,73148683038287243408384145),(904,123615100291544634567647238),(905,128652659441770),(909,120960977428627),(910,15369126022),(913,10551785325185745502233),(914,35365286459720864111280180),(915,1058449279075877039),(916,15705358563),(917,102815008792721),(918,264946977058590268120166260767),(919,11585118278274758623261),(920,37783211994004011390222362),(921,1026919683100868776),(922,11806208973589243494429),(923,1049465721267347609),(925,12282372265),(927,240188176272882659873069162527),(930,12322780866295170981919),(933,539798078008857579082884579358),(934,12323479003411378044942),(935,16309223571),(940,309519165923766794971609792538),(944,810742502202146832),(947,711647913478316047),(948,34155069282443883503108113),(953,83572682702872),(954,111225787599529898595065903),(959,1094477526070542490),(965,126456052252696),(968,16242229344),(972,34156139261156903793066016),(973,34156139337730741036646417),(990,1441237650182111264),(991,1058460275534569670),(1005,113254932553775),(1007,1094495119531794579),(1008,1589806406348177440),(1010,100065357119542),(1012,102264380375098),(1014,9798991936),(1016,119857371389982),(1017,133605831188693),(1019,113259496652878),(1021,119856566419546),(1023,9798991968),(1024,133605831123122),(1025,24181431311140196295327758),(1027,23879015370781403396653070),(1028,309519165923766780676683456544),(1029,708167594758010030823435526176),(1031,14020088505352482938909),(1032,85770296361021),(1033,128657491878089),(1035,98967590600828),(1037,1058448728716075162),(1040,1040455772629557383),(1041,15200626076826045120544),(1042,15369224225),(1043,37782326473739374294351901),(1044,1094477525197996179),(1045,15704367200),(1046,1094495670428213395),(1048,1089990971155439762),(1049,13825605713),(1050,117269494144196338226946082),(1063,1062978719843836079),(1076,12322933991431280402446),(1087,12765556771658043711519),(1092,707150362641645626),(1096,123617277192009961460531234),(1104,31738066265497961972989986),(1105,111226488629847895086465071),(1115,113813212414094),(1123,2535585955985303143781221217329166),(1130,16308986039),(1138,87421510426769),(1139,8965928365623847772328),(1143,126458468417626),(1144,1026937276964814983),(1149,12282306695),(1151,1094503367009779879),(1152,133605361385670),(1153,783705507583754289),(1154,8633913931764177690667),(1155,95667176218673),(1156,12322934001327489499206),(1157,1026942225639678146),(1158,71637267482341324170477710),(1159,14497210569),(1160,1035930730914758803),(1161,3383583),(1162,309512515282083774287235506198),(1163,87421711704209),(1164,7711671380097067376783),(1165,19647258389713345988214801),(1166,10551947470165694996502),(1167,34155991763778153507848224),(1168,1058459725644292241),(1169,34156139369260888915304480),(1170,126458535723155),(1171,837722313356206107),(1173,1026940025743884441),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1177,2892063),(1178,37782879876059936313393181),(1179,1035907085978312785),(1180,711647912471961630),(1181,7158183480145334345862),(1182,240188176272918688670088126495),(1183,127007485812883),(1184,16309248153),(1185,1058466873409683663),(1186,8634008573885799587975),(1187,133605428519114),(1188,12987485171139580911648),(1189,8412692695292820635790),(1190,3023183),(1191,15503868111),(1193,133605830647955),(1194,16309199001),(1195,1058448728514674830),(1197,103366643630123),(1200,37783101309046414865981457),(1201,1094478076094898346),(1202,11806425149669892284448),(1203,981870488190722141),(1204,2482463),(1205,85769423659067),(1206,27808651491859996669722653),(1207,15827815375332908326944),(1208,10551947470165694996494),(1209,86441775180659589822799886),(1210,11142315338119512449038),(1211,10604380193),(1212,1044962120431952007),(1213,1094481374629748870),(1214,133605831123154),(1215,16309305557),(1216,96720928442581621129281584),(1217,93468018221102),(1218,120407194837145),(1219,10551974489564368805902),(1220,837771247731761298),(1221,19647258443765338347929626),(1223,34154552733070276633559054),(1224,14508844000472858901004302),(1225,1044962122311065775),(1226,19647258394216945615552526),(1227,3121505),(1228,8966158076696325742751),(1229,37781330205425513064038426),(1230,9798991996),(1231,1053955570891857998),(1232,10738720795),(1233,3514721),(1234,2892097),(1235,1445708812874547232),(1236,8412670174545031864455),(1237,24181431311148993462222862),(1238,31738103154494604124217358),(1239,3121439),(1240,1292586425543950368),(1241,3121473),(1242,69823878815972524306120878),(1243,87421711761561),(1244,3383643),(1245,2892123),(1246,856720401243413320762238025787),(1247,3416379),(1249,12323397880886409683018),(1250,6862904954082770862138),(1251,8043496567099238236206),(1252,7822338331541016559750),(1253,133604757135541),(1254,14765744323),(1255,10604478497),(1256,1035913683047817277),(1257,3547439),(1258,127005875388591),(1259,3416445),(1260,1720473),(1261,14315123807345938333762),(1262,102815075917971),(1263,702614324535320603),(1264,16309330098),(1265,648579924294492175),(1266,309519165923789306921090285597),(1267,14698610835),(1268,106664910012550),(1269,842260551895662682),(1270,195),(1271,309519165923789306371334471709),(1272,1062978718233223343),(1273,819690869933613073),(1274,873801144329461894),(1275,1094504467595583658),(1276,19647258394225192422604814),(1277,120407261962387),(1278,3383631),(1279,29319698112943136232964110),(1280,3416411),(1281,114363102470286),(1282,133056343785562),(1283,1044962120432017583),(1284,1040432130981970062),(1285,85766269542459),(1286,8486340029205837258813),(1287,542278794823679445675146977338),(1288,564562320288991114303527608456),(1289,19647110820264355939139598),(1290,122406174417886809864421391),(1291,12282118278),(1292,16309223637),(1293,16309330130),(1294,14497259667),(1295,14295441555),(1296,102816686727315),(1298,3481969),(1299,37782879758955350617096239),(1300,14631010397),(1302,3383659),(1303,1040445877024571527),(1304,19647110820272602746191886),(1305,34156139382775536758947882),(1306,122407096840658888262115334),(1307,1058470170803519662),(1308,932342440987312263),(1309,127558852403335),(1310,87971601817747),(1311,102816753819802),(1312,1445688469694595098),(1313,711654513232322591),(1314,100067437764751),(1316,2170465435547780508135207559380998),(1317,8043600154838469697559),(1318,11142315338119445266446),(1319,19647258394225192691040270),(1320,986375739971518560),(1321,6863008486290155315225),(1322,569508637291333108608163766304),(1323,1508768004556062768),(1324,3481963),(1325,1040455770481967273),(1326,96218677321870),(1327,927828391167139870),(1328,14698438810),(1329,20771479611373918284407259527203119136),(1330,842268247806033966),(1331,95667175825457),(1332,79169199677487),(1333,14020088508102268911676),(1334,3732416480631746550397719739105311),(1335,279803768724232379098615513114),(1336,133605361270938),(1337,13577366650333239574576),(1338,127007486197902),(1339,702630265642000443),(1340,14094229639),(1341,125359158345932),(1342,127006881996969),(1344,716152614697943104),(1346,1720521),(1347,120410617782426),(1348,120407194755214),(1349,99517681959056),(1350,14094557319),(1352,990912329109029063),(1353,1035928531555958918),(1354,29319845722916825407553568),(1355,3023201),(1356,16309248216),(1357,1026932878515650713),(1358,4612172457219889520669),(1359,6715263390866586460175),(1360,8154384215269987958920),(1361,927828391099752463),(1362,1094498968359362743),(1363,103915862737067),(1364,27808651491856696322809878),(1365,130306826453197),(1366,11806479192865420607517),(1367,34155733486843123370377230),(1368,13356005721448725102666),(1369,104576031409769848825667615),(1370,819708464737247286),(1372,309519165813032273038830600224),(1373,86446239720617418101612558),(1374,29319698112917294823981070),(1375,133605830910099),(1376,8412665670396320243912),(1377,12765709902292852490266),(1378,1589869078779486234),(1379,29319845736440270149648410),(1380,96217938993297),(1381,113810125037713),(1382,986402131606118542),(1383,1099011914909311159),(1384,927828394523099279),(1385,510087819850964791080725504015),(1386,29319698112943136233275424),(1387,29319698112917294823981078),(1388,13577312604388730871887),(1389,15436529760),(1390,4612122915974116999197),(1391,1589832797848731696),(1392,1040455772629491847),(1393,11806208973589042167833),(1394,1053962167894270027),(1396,1058466873409683661),(1397,1094478076094898330),(1399,2007250),(1400,1058466322915647623),(1401,34155991763778151293124625),(1402,133606435250377),(1404,15503843481),(1405,819708463931842614),(1407,106694455382088967451312154),(1408,96718677547955176427749399),(1409,111225344855148633803726895),(1411,1720409),(1412,29319845686895725909377038),(1413,1562802403186180128),(1414,3711921145644417822216086402367514),(1415,100952906644960378473758734),(1416,932347937874485393),(1417,10551893412126692425745),(1418,37783211921946417352228890),(1419,122105197422654854925770786),(1420,96718234826095206831693841),(1421,102816485294234),(1422,1032515441575152628765896966170),(1423,65894058065304357106352144),(1424,981886983818403975),(1426,4612122915974116933661),(1427,15503868039),(1428,4612208486017445355549),(1429,37781330205429360616488985),(1430,7969407821041325654030),(1431,129207784677578),(1432,133605830910133),(1433,1058470171944542412),(1434,873795096478564498),(1435,87971601719431),(1436,11806479192865622065184),(1437,34156139261164601313984526),(1438,13577366650333239771216),(1439,4612203982417885093917),(1440,981897974974750798),(1441,15503917263),(1442,1044962120432017454),(1443,927828392173494287),(1444,12765709898993713274909),(1445,10552181678238582693913),(1447,29319845722916825407553565),(1448,15436529788),(1449,37782473903561930608689177),(1450,24181431311148993462222865),(1451,282280554205729115229634494482),(1452,2744641),(1453,102265050898493),(1454,11806353092076122865689),(1455,87421711687815),(1456,14020088509751939129436),(1457,127558852821199),(1458,277331515939561726010775109666),(1459,1558361475721682970),(1460,100953275877079429279244362),(1461,6715317473095985897526),(1462,927841585306673206),(1463,15436529779),(1464,1801502528748806162),(1465,127008761110663),(1466,15503917191),(1467,8929251052458102587560),(1468,133606166618259),(1469,111229809408576032768532528),(1470,15503917257),(1471,133605831155925),(1472,127005942538409),(1473,100062068129825),(1474,309519165923766788373600247825),(1475,31738066224962816010682402),(1477,37783211944482009621430304),(1478,2292152473388800892537029227970585),(1479,87421711761553),(1480,1040428282691068039),(1481,1058449279075868826),(1483,8929066404872709161106),(1484,95665095450673),(1485,950361788171845811),(1486,101167351947411),(1487,127558852821063),(1488,777500098112323837167787278395),(1489,309519165923789313519502458912),(1490,13577366650333038387277),(1491,13577366650333038239821),(1492,837722862441324602),(1493,73450877491616362158833798),(1495,134155989614649),(1496,8412710713539151020189),(1497,14020088509201847689301),(1498,64475265903537215234865257122017591328),(1499,126035128898816856807784508),(1500,125358218264711),(1502,15503646855),(1503,8486322025257252274310),(1504,3394610786062217854990),(1505,1089973376687325330),(1506,1089998115900416135),(1507,1585386372356243488),(1508,1892553),(1509,12323397906179002335311),(1510,127008895525006),(1511,282280555164973319511150526504),(1512,100616454479923),(1513,125358889861314),(1514,120960977551507),(1515,8412701696994047139994),(1516,102816619479187),(1517,8670996655769617260738),(1518,1032515443494037368939343216699),(1519,123616834470152191827386402),(1521,8634058125027915120782),(1522,29319845736440270149992480),(1523,52174349017582079009859655311515041832),(1524,1094478076094660755),(1525,14496686215),(1526,73449401725068868234485894),(1527,1040428282691272873),(1528,103366643761299),(1529,3579078221848289452046),(1530,1622201),(1531,13289054374),(1532,981868287690743863),(1533,8043618185727237677083),(1535,1040456872946712730),(1536,1360178899908419598),(1537,19647221500734295821754394),(1538,103915862761628),(1539,133055537864839),(1540,71032804604059206437519502),(1541,8966135548799832473746),(1542,12282380441),(1544,126457931743375),(1545,126457931743366),(1546,13577312604387119996975),(1547,133605831172274),(1548,8966135553747634798738),(1550,127005942538415),(1551,873794544776364166),(1552,127005875183751),(1553,1094496219311980698),(1555,13578424996245335941165),(1556,1040450824424702118),(1557,127008761307302),(1558,13893132430),(1559,73450766964291902237212876),(1560,8523413689381267292294),(1561,133606099501203),(1562,15772180650),(1563,15369625702),(1564,96718234826095207838384153),(1565,127558852665510),(1567,1058470169796755610),(1568,73148498426729119146459279),(1569,729159),(1570,127008760782983),(1571,14496981139),(1572,129207784546474),(1573,85772107784216),(1574,13577312602188029493265),(1575,34155733468823776722681870),(1576,702614322790277145),(1578,134156727894235),(1579,102815075917981),(1580,7600896314770914394139),(1581,837756402579406875),(1582,12987070831177165439005),(1585,12322934001327489499150),(1587,927828388952268815),(1588,163425616307353245215308726278),(1590,96218006151303),(1594,98967590600768),(1595,100617260753031),(1597,842260551895662656),(1599,1094503917571063974),(1600,1094503917638443174),(1601,102816753819818),(1604,87421443252359),(1605,127008760971335),(1607,837765749569536142),(1608,842269349196808334),(1609,113259362132049),(1610,119857237205085),(1611,7748560353097772302479),(1612,133605831098553),(1614,12322906976431257542726),(1615,12322906976431257542670),(1618,1950091627960090650),(1619,6899906538517589876878),(1620,6899906538516784504975),(1621,96217939001479),(1622,37782510941183411468107802),(1623,127008761307321),(1624,824246152782291087),(1626,7600842272125008085126),(1627,986399381686542483),(1629,1040455770549117063),(1630,792729753027223687),(1632,12987016787981905813536),(1634,990912328639144093),(1635,102815008792729),(1637,981871586695684126),(1638,1058472916629209118),(1639,127008761045161),(1641,842273746303697030),(1643,1022419930287661190),(1644,7600878300365559554063),(1646,8707921672962785788108),(1649,8634058124475004092475),(1650,8965941876972216959040),(1651,126457662718035),(1652,8929260079450311245958),(1653,1012654900665982928595003260938),(1655,73448995838140904985714752),(1656,716158662817300544),(1657,702614872478982169),(1659,127008761045127),(1661,873802242028880006),(1663,932346290217803935),(1665,13355924648408021327914),(1666,1058442681200779430),(1667,124806650757288),(1668,8412557571359201657000),(1669,1026919682631073959),(1672,990912328102273181),(1673,68915671624569631903293594),(1674,8670811983992216232071),(1675,68915671629080378624761991),(1676,100953939450947229094297614),(1677,127558852329607),(1678,1053969871388590215),(1681,1058470169125691562),(1682,129207784317098),(1684,126454440845342),(1685,126456052301854),(1688,846779546028318867),(1689,1026919682631098536),(1692,981897975645864011),(1693,96218407903275),(1696,98967590600800),(1700,225322920576877649162462814222),(1702,1035926881885814886),(1704,133605965389978),(1707,133604757151922),(1708,8966176086144348184711),(1709,11806425149670160719904),(1710,11806208974138932191257),(1711,197919140020263),(1713,23878388113937700028153887),(1715,2398328957001978265617),(1716,133606300934298),(1717,11806970107764993884208),(1718,109412398870107956040917039),(1720,86441110935733452277014553),(1721,86441553675605619815735313),(1723,122408351372412926619615298),(1724,747805852612901954708832616486),(1725,123315045737123898500644930),(1728,102816485187731),(1729,111234162421339913628229664),(1732,1094495670428459155),(1734,106390084321065885076029457),(1735,1058466873409659027),(1739,828762948562706567),(1740,932345739992227975),(1741,1094477526070321287),(1744,7708172341677700124820318760296474),(1748,129206173704365),(1750,86441553765684210439553055),(1751,101167352111273),(1753,11142306355109513519118),(1754,6973711533059362496566),(1756,842272098311438490),(1757,932341891634348167),(1758,14020088509750865256508),(1763,1002758937318736161087940681743),(1766,127558851551271),(1768,824254950418817166),(1770,15369650290),(1772,873799495061749894),(1773,927820692370874383),(1775,279807093454708262015361998880),(1776,34156139369260889183739936),(1778,34155991763780352463994912),(1779,104576695564622343550132250),(1780,981863890114289680),(1781,85769423691837),(1782,279803768724178326555694850080),(1784,309517351944682983435171766286),(1786,1059696320886729280101571313679),(1788,1914091971288039472),(1790,11806618804453869215776),(1791,927827291655610446),(1793,66498483964537087903039633),(1794,6789217058629136621704),(1795,737839769391406242160554893322),(1797,810742502202245148),(1798,98967590600816),(1799,1053962166686457949),(1802,1026919682966642856),(1803,100066162270238),(1805,10551803340134145040398),(1806,1099011915513651410),(1807,1053944574902657067),(1808,579412158749192656499387793422),(1810,7600896314764337471503),(1811,128658296430698),(1812,129204831371294),(1814,83570400698401),(1816,711652310518341665),(1819,85769423954013),(1821,8043708236831480209423),(1822,128656685768782),(1823,8043465042452072341537),(1824,702645112270495777),(1825,14020579451587936239676),(1828,279803768576604378913216659487),(1829,1053944575707963435),(1831,11208376454),(1832,15435980912),(1834,133056343687246),(1835,15436054643),(1836,8523422702080093708430),(1837,1094501715594895495),(1838,1040438178900009106),(1840,111527207249060129654824974),(1843,8670987648569691291822),(1845,71032730821593108833255558),(1848,873799495061749903),(1852,133605360787591),(1853,824246703410618513),(1854,12322861933837510909966),(1858,8043428996612623147089),(1859,777488611213829415970521333810),(1860,729171),(1862,842260551761551505),(1863,37783211944481459865616416),(1864,1089987120784138406),(1865,100949475383920686996774982),(1866,932341340804628614),(1868,6899798441129268748321),(1869,57128054056024804384047118),(1871,7158178974345274114109),(1872,842260551895662620),(1873,69520097640890996618215539),(1874,13614206068893428342816),(1875,986388934379659398),(1878,113260301500449),(1879,1035914782559707169),(1880,711649014466748449),(1881,6899793937529641377825),(1883,16242229312),(1884,1035941177348661382),(1885,116010826260627),(1887,83572547919905),(1889,5756041750216765349921),(1893,8486475152042897858694),(1894,13577312604388730609711),(1895,684626315714240545),(1897,1053962723153625235),(1898,114852565058373786924490781),(1899,842260551895662704),(1901,6862837375893064073265),(1903,954879131560116373),(1904,113810125045895),(1907,12765561280206010277919),(1908,15435563063),(1909,15436529728),(1911,128658296979562),(1912,128653464518689),(1918,282280554095039643588122443799),(1921,104881066652667023689252890),(1926,1035927980054683681),(1930,97019654687312215718232095),(1932,96217939026065),(1935,119857371365409),(1936,95662813470735),(1940,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e412bc5ed188d 0x3240ac8113147e 0x318a10dc21b0086 0x1a4c3d389fd15a6) (w 0x382c37a84cd032a 0x1e9419582cb061a 0xc6c3d087b50f56 0x28fc6dc810b07d6)) (q (w 0x10c06481590226 0x145213cc21b0f2a 0xb5403ec28d00fa 0x1a6c4d18c470dea) (w 0x28fc6dc85ed0f56 0x10c06481590226 0x43c37a428d84f2 0xa47058749197a))) (q (q (w 0x37f426682930546 0x86c13c828d06ee 0x3240ac8113147e 0xc6c3d087b50f4a) (w 0x318c3d340c98086 0x1eda087c0610102 0xadc26d84dd1742 0x10c2f081130292)) (q (w 0x1e7c3d08b5b0216 0x1f43d541598192 0x2d6c1b9869b1346 0x10c18d87a10192) (w 0x1edc3a786f502b2 0x1a4c34285ed0bae 0x1e840648b5b06e6 0x1f63ce80430636)))) (q (q (q (w 0xa4363829b003d 0x60c5648061021e 0x312c18886f50166 0x61c4e781a9033e) (w 0x1e5c3d6879d00fa 0x1e843da87ab0f46 0x3243cf810b07d6 0x17b44e187b4803f)) (q (w 0x1a4c4fe810b07d6 0x7c196876d16ba 0x2d6c021831b0f56 0x1ec203ec7a10192) (w 0x2d0c31240c98baa 0x1e9c0ca86f50896 0x10c2f6801f00fa 0x10e0ed8a8a803f))) (q (q (w 0x61203eca410dc1 0x42e04281ff194e 0x2efa087c26f0afd 0x8ac4238bb9179a) (w 0x5dc19e883f00c2 0x1a4c48986851626 0x5661ab891b0052 0x5660ac89f31671)) (q (w 0x564320870502e9 0x50460c415986ae 0x86e6a88999027e 0x26a137c0811799) (w 0x1d7c02b817f030e 0x13bc27a811300a2 0xf5c23b84cf09ae 0x1bf42b183910726))))) (q (q (q (q (w 0x1bdc34f861f0d6a 0x15d40e0821504a2 0x162c5588b3d14e6 0x387204dc5d70bb2) (w 0x383c55742158bbe 0x1c5404d821511a2 0x27f43138a010e0e 0x20cc58786c70d82)) (q (w 0x1d3c2428c33096e 0x13242eb801b0166 0x2f04557409b8862 0xf9443a427989de) (w 0x27f438a875f1056 0x9e421888330872 0x233c5ba8528851b 0x6c4f685d90e9e))) (q (q (w 0x26c29442b78bae 0x20cc4d5802919ee 0xea4624822b0862 0x27b446684bf0986) (w 0x233c2eb801b0a3e 0x26e14685d904f2 0x1d7c04d82a310e9 0x9e414682b704f2)) (q (w 0x313c71f8aae8137 0x267213cc4b7098e 0x1d3c25988f30786 0x176404d88d704f2) (w 0x26e2eb801b0992 0xa742d58d5f04fd 0xa361ab864084f3 0x2474183830300f9)))) (q (q (q (w 0xea203ec357051a 0x27643c542b7916e 0x1b9a16ac2fd033a 0xc1e2a0830597ba) (w 0x2862186cc331815 0xd5c07b4311897e 0x1414183851081ef 0xff4479894709d2)) (q (w 0x225c46d84b717a6 0x12442ec88b108ae 0xcd4240830d0e52 0x2a6417e85d70036) (w 0x176446785d70036 0xb541828c5c860f 0x251c5d887b10a82 0x130c5e983f911e6))) (q (q (w 0xcd41838a99096e 0x6c240889711b6 0xb562ec88cf0bae 0x1a7407bc0f710f1) (w 0x1d3c37143058de2 0x1d8c64486e2860f 0x3abc78681ab0e9e 0x175c00d88cf10f2)) (q (w 0x2f9a186c5d905fa 0x356c53582a105fe 0xd5c04a837305ca 0x13bc2ec88d90922) (w 0x21e417e82d511de 0x1b9c34e861313ae 0x13bc1868cc10de2 0x124447988cf08ae)))))) (q (q (q (q (q (w 0xb542ec88b111de 0x3dc3c5430d85fa 0x1444378869d098e 0x12dc16a88ef09de) (w 0x233c458849108ae 0x3de2ec82fd061a 0x131c2ec8f0d119d 0x3dc5a8433185fa)) (q (w 0x3de17e830d0662 0xc3625983bf0a51 0x18540ed82e30be1 0x170423882d31312) (w 0x3bbc394858b1816 0x3dc46784ef0922 0x1d3c16a88ef066a 0x21e41ab85d70036))) (q (q (w 0xb4e2ec88f305fa 0xb4c2ec88970619 0x175c00d80f70e9e 0xb8e079891c85a7) (w 0xcc428983050f15 0x13bc16984b7098e 0xbf416a88ef119e 0xc1a169c5d911e6)) (q (w 0x6c07b85d90cf2 0x11c477340f78bae 0x177c07b42d59372 0x340c2dd40f785a6) (w 0x1ac3b242d3846a 0xb4e71d82d31166 0xc8419d811f0ed9 0x184c1b982ff17f2)))) (q (q (q (w 0x144c50586f10d3a 0x12dc17fca2919c6 0x175c00d851f098e 0x2de40e4430581ee) (w 0xc1e2988e59010e 0x35aa186c5310435 0xb4c30d89750602 0x1b9434e89d3145a)) (q (w 0x20cc2d085170de2 0x17a451d42d3866a 0xa45af82d28663 0x146c25b81c90662) (w 0x147c25f8307060a 0x175c00d80f7061a 0x2e3c169433385fa 0x4c428f851b096e))) (q (q (w 0x12fc183830d060a 0x6c17e833301ee 0x2c643ad42d38bae 0x10ec45a878110e2) (w 0x1bc4372869d13fa 0x18403f88330a2e 0x153c1698029049a 0xccc24284b50756)) (q (w 0x175c00d851f060e 0x131c25b80f7066a 0xa8c3b542d3897e 0xc16370837711fa) (w 0x1e4c3c686430e8d 0xc1618283210f1e 0x21c410d8c9d10e5 0xbfa199c87710f6))))) (q (q (q (q (w 0x12dc0c28a890262 0x3dc4a78215098e 0xe462eb801b090a 0x1a744fe83050665) (w 0x20cc28b86f10dca 0x253c1d5839100fe 0x6c24284b5042a 0x131c25b80f70bae)) (q (w 0x22c72c433385fa 0x12a40254391986e 0xd5c04c4393842a 0x1c4c3fd87ed133a) (w 0xe441c987f70de6 0x176467b83331832 0x3dc19a85d70036 0xcce16982fd097e))) (q (q (w 0x1a443898a630fd9 0xf864ce86f30d72 0xbfc0d78b37147a 0xccc01484c7096e) (w 0x4fc50d8bfe85ff 0x26d220fc4811832 0xe4c17f4425986e 0x176425f8333084a)) (q (w 0xcd416980f7083e 0xbfe17e85d70036 0xc1444088a310f5 0x1bac34e8a250726) (w 0xbfc41985170de2 0xb4c1998029084a 0x3dc2eb801b0bb2 0xbf425f84c7096e)))) (q (q (q (w 0x1a7461c887485a7 0x235c24682ff8e1a 0x176401484251156 0x131c3c288d3097e) (w 0x3dc20f88bb11a2 0xb4c2eb801b066a 0x190c43a430585fa 0x3c64199c8330ebe)) (q (w 0x235c4158a9d0f56 0x22ec18283911a72 0x175c00d85d9083e 0x234c25f80f7066a) (w 0xc1616982fd11a2 0x12fc183833311a5 0x3dc46b830511a2 0x3c6416985d70036))) (q (q (w 0x235c2c58a9d0f56 0x12fc1838d3911a6 0xc1418688bb11a2 0xb4c2eb801b01ee) (w 0xbfc2bb433385fa 0x34e41998029046a 0xc1428d8307061a 0x3dc2eb801b11a2)) (q (w 0x131c3c288d3097e 0xe4a169c2fd05a6 0x175c00d82d30a3e 0x30dc15b42d381ee) (w 0x3c643ae42b7877a 0x26432189e50f52 0x1fdc1ab80f708ae 0x1fb43798713133a))))))) (q (q (q (q (q (q (w 0x1d3c2948b430ffe 0x107c16984ad16ea 0x175c00d833501ee 0xfbc04d42ff85fa) (w 0x2dd40e482fe8137 0x6c169874f01ee 0x21412642ff8bae 0x253462643058392)) (q (w 0xe4656f85148667 0x91c0878d250e4d 0xe4e34e80fe821f 0x138c1f584e91611) (w 0xec426f441f89ce 0x200c48983eb0dca 0xec620f811302ee 0xbee073832f05f5))) (q (q (w 0x25a197c2eb13a9 0x8045ec441f8b02 0x89410c855688df 0x11de1018d148433) (w 0x295a246cc7b03d5 0x116c2ab84390ab6 0x24ec1f587550062 0x34241348da9054e)) (q (w 0x255c03088770442 0x53c43882890526 0x21f410082cb10de 0x27541008317048e) (w 0x32ec1138ce48933 0x9ac4fb4227983a 0x89c1128e1518ea 0x21dc640851f0586)))) (q (q (q (w 0x75a112c9d50402 0x33dc69187330582 0x2b44ea887710de 0x9ae1608bc2844f) (w 0x275410088770e66 0x12c2160c499044a 0x21d224fc5490bde 0x12bc0c384b701f2)) (q (w 0x21c450386230756 0x34c4a7849f011e 0xc5c16b887d001a 0x89c16081df054e) (w 0x27541008a0900c2 0x89e24c8225015a 0x2b4113826b1c29 0x275424c820110ee))) (q (q (w 0xcac39940ad844a 0x307414482eb0486 0x80443b89d5015a 0x17ac60e40ad903a) (w 0x2b42928993044b 0xccc4344227903a 0x22434587ec84d7 0xb0611380ad103a)) (q (w 0x275450385bd093d 0x20743f68cbb0062 0x240443942d7844e 0x1c541d589fd193e) (w 0x156c2f78c4d04d6 0x9ae3aa887d08b6 0x27f438a8a731101 0x9ac50383ab10d2))))) (q (q (q (q (w 0x89c056887b0526 0x21c443e845b103a 0x2b4416b87550582 0x2074100822719de) (w 0x33bc5688e710582 0x2074100886f0582 0x1cec157426b844e 0x9ac1478a0904c2)) (q (w 0xc62135c81d0402 0xa3a160cc750586 0xb0410080610e76 0x184504828f04c2) (w 0x89c40e820104d6 0x89c16189d484c3 0x207415382a918ea 0x2e441f3426b84c2))) (q (q (w 0x804113826104d6 0x47c3d04227903a 0x9ae63f801a84c3 0xb0627584ed13b5) (w 0x312c59b8a3d0ee5 0x61c75f87851c62 0x140c5e98c2e85af 0x305c00d43338a0a)) (q (w 0x58e0b1801a87cf 0x12663a88069107d 0x2d5224fc6c70875 0x234c45589031a72) (w 0xa441988d10ebe 0x12b66088184894b 0x1bba258c5c50035 0x13362be857f07d6)))) (q (q (q (w 0x6a26ec5c10035 0x30cc00d44df9052 0x140e3768e4289cf 0xcea288c2d70ef5) (w 0x341a2a0c12906ae 0x278c45a457b86ce 0x1206240801a8afb 0x6a161c2c30035)) (q (w 0xb2400d42c7858e 0x15fe2e8801a8593 0x6a2c0c5bf0035 0x147c00d45998b86) (w 0x168e4bd801a8a3f 0x6a292c5ad0a49 0x16b424445bb8b7a 0x11ee23d801a8913))) (q (q (w 0x6a23fc47f0035 0x121400d4487890e 0xb36166801a890b 0x6a2dec5cf0035) (w 0xb3c00d42d185a2 0x16fe4bf801a859f 0x148a2e0ca710035 0x2a9400d45238b5a)) (q (w 0xad615a801a8b87 0x6a2e2c9cb0035 0x200400d45cf8fe6 0x178657a801a8ba3) (w 0x2f122f5c9010035 0x1d3c00d46158b5a 0x187e3ef801a8c37 0x6a311cb7f0035)))))) (q (q (q (q (q (w 0x306400d4625905a 0x19062d68bc28c63 0x6a114c2290035 0x16b462046619662) (w 0xfa61f4801a8cf3 0x6a34fcc990035 0x2a6400d46b597d2 0x1bb662a801a8d73)) (q (w 0x6a377cacf0035 0x1ba400d46fd92c6 0x1c166ac801a8dd3 0x6a393cd690035) (w 0x177400d473b9aa2 0x1cf658e801a8bbb 0x2dda3a3cd890035 0x16b472a47498b5a))) (q (q (w 0x1d6e2d68eb68e9f 0x301a369c6d30035 0x16b474847658b5a 0x1dce2d68ce88edb) (w 0x6a3cbc9530035 0x396c00d40198032 0xc5618a801a8f4b 0x6a3d3c9470035)) (q (w 0x4b400d47a997da 0x1eb6617801a825b 0x6a1c3c3870035 0x1dfc00d47b39756) (w 0xbc62d682f08eff 0xfca05bc5ad016d 0x355c00d43f38b5a 0x141e283801a8f6f)))) (q (q (q (w 0x1c3a2aac5550035 0x320400d470f8b5a 0x1f7e575801a8f73 0x6a3f9c8d50035) (w 0x98c00d480191ce 0x20762d68b9684c7 0x1e42414c5ad1061 0x23fc00d47918b5a)) (q (w 0x20be4a0801a905b 0x6a418cd9b0035 0x2de400d486993c2 0x18a6314801a90ef) (w 0x6a451c97d0035 0x16b450248b19846 0x1a2e345801a91ab 0x6a473cabf0035))) (q (q (w 0x86c00d435986b2 0xd061a0801a8437 0x6a183c3070035 0x16b4310424b8496) (w 0xafe15f801a8c43 0x6a47bc9550035 0x16b42d245718ae2 0x112e225801a8b4b)) (q (w 0x6a188c3110035 0x85400d430d861a 0x996132801a842b 0x6a0d3c1a70035) (w 0xccc00d45ad9cf2 0xa0e48382828037 0x325a199c96b10cd 0x1ffc04583171d76))))) (q (q (q (q (w 0xcdc18c48ff810a 0x103c34584e6866f 0x61409881b90baa 0xca400988cf0306) (w 0x7cc0c28b9d065a 0xcde46683370402 0x240646785d509cd 0x22c480825713a9)) (q (w 0x95e19b807f11fe 0x23ba19bc08b1799 0x198440048ff958e 0xd41e1872916de) (w 0xea2051c2af0146 0xd6c2178b6f0b7e 0x17451d8d1d080e 0x87c51c846b0372))) (q (q (w 0x167c05181dd0552 0xa3c4ab8241068a 0x14240c180110522 0x50408580850476) (w 0x23fc467405d9956 0x11c403181870bb2 0xcc2598a79096e 0x8ec514805d0406)) (q (w 0x60c65581410226 0xd2a02ec0850216 0x3272051c6b5038a 0x37844fe80210796) (w 0x214428a858b0dca 0x20fc420884d1096 0x175c41d87e31086 0x4cc1b640218baa)))) (q (q (q (w 0x4f402e81d503ae 0x4f40e281c7068e 0x100a085c9ed00ba 0xbdc076421f8902) (w 0x35408284a302be 0x12dc2f840ed895e 0x1ad424280ec820b 0x1fea076c9dd05a2)) (q (w 0xd3c389821f0132 0x4b43ff86f3021e 0x1b8c3fb8ccf133a 0x3b40e4871d1d2a) (w 0x42c02e85d90bae 0x8ee50b87e482bf 0x8ec0c28ca900c5 0x176085805d02be))) (q (q (w 0x42e09f848317fd 0x1e820afccab1c9d 0xb4643d8871126a 0x169a17bc5d510c5) (w 0x54a1a2c5a91142 0x6a416b415388be 0x100e63a8d4106b7 0x2b52203cb370ffd)) (q (w 0x3a4c41f44a388ae 0x20e2284c84b109a 0x30c35ac02901fe 0x212c76a88388187) (w 0x2f4c428884d0186 0x1bc434e8847107a 0x67428986e713ae 0x13a43ce84c70eee)))))))) (q (q (q (q (q (q (q (w 0x17da061c843096e 0x1c6c42048018b12 0x26e45c88b490fca 0x2e2c37287510b62) (w 0x13fc62e82930546 0x2dbc4288363164a 0x290c061879d096e 0x210c02e87c1098e)) (q (w 0x2132061c839109a 0x3174378869d0d6a 0x1ddc421819d10a2 0x30c3ce84b7098e) (w 0x29ac08e82aa8187 0xce419d829b053e 0x16cc426861313ae 0x84c37886e70b96))) (q (q (w 0x2b745928c5d1716 0x12dc42281a309fe 0x30c41b879d06aa 0x30e41c884310a2) (w 0x33407482ef0691 0x125c061813b02d2 0x59c2108bd2823b 0x125c08e83671dbe)) (q (w 0x20f44238d11198a 0x2ec208ec0c30276 0x20f4423811d0986 0x1f9208ec4c70186) (w 0x30c0728829164e 0x20e2072c11d16de 0x126404e89f114ce 0x18ac3a888330042)))) (q (q (q (w 0x1084216842700b6 0x30c072816f00aa 0x1bc43138b6f09de 0x211c41e8bd3093a) (w 0x64c25b8851097e 0x210c08e88410eee 0xfac6ad863c80ab 0x20e42d88be5109a)) (q (w 0x13bc1a78e8f0bf6 0x1b9c4eb86f10d3a 0x1142ab40e5893a 0xeac149875103ce) (w 0x12f413e81030502 0x160c014822b00ea 0x20fc22b802113e2 0x1074215862b109a))) (q (q (w 0x39402a890b0852 0x2dbc4e989fd17a6 0x13bc24e86f10dca 0x131c3bb819310a2) (w 0x20f4423811d1082 0x863e08843096e 0x11606880cf0b31 0x210a02ac26906d5)) (q (w 0x124c0be40e59706 0x162c1f78b3a823b 0x5f6158859882df 0x2e4a0c9c4710b01) (w 0x275c2fb419d9b6a 0x147c08742ab8d2a 0x986130887285df 0x22321b5c9df1175))))) (q (q (q (q (w 0x2842210c0111d62 0x131436c4429802a 0x124e1ee8c28885b 0x21d224bc1a918a1) (w 0x125e288849719e6 0xad40f581410ec9 0x26c439402f805e 0x1840d3887b0b5a)) (q (w 0x175c41c8a8100f2 0xbe3f6802f1072 0x356c14d8df90d31 0x18c43cb873a8137) (w 0x7ae24084b4834f 0x20f45438bd30d71 0x2aa262c8470902 0x2a340168499036a))) (q (q (w 0x3940bb8061096a 0x1b940a089130f82 0x1ae441784b70a26 0x14341f484230856) (w 0x39426281130276 0x13a442381a70902 0x2b520dac8430b9e 0x12dc41f884315f6)) (q (w 0xeac1f486b9077e 0x6d43d381eb07d6 0x6d642380e5034e 0x12d41e18bdb0e51) (w 0x6d42408847107a 0x20620f5c6b90f4e 0x201c0308cd9049a 0xfe41fe883f105a)))) (q (q (q (w 0xeac1ee84a10752 0x1f0425a86b90b32 0x1f943a3813f019e 0x138c1f5811303d6) (w 0x211c41e80e50f4e 0x171c0be41eb8902 0x20dc1ae8b8b0676 0x1ca20bec85101ca)) (q (w 0xf0c24c88191a2a 0x3941d580f919b2 0x29e425a87c1107e 0x5f430f81410392) (w 0x13643ce88b10226 0x13a40da84811762 0x210c2fa86f10c26 0x20fc41e884703d6))) (q (q (w 0x29ea0bec0e5096e 0x1204426817d073a 0x1cea0bec84703d6 0xf760f5884709b6) (w 0x5dc0e4813f0f81 0x16b41ee85c10226 0x242c0da863500c2 0x210c28986f10c9e)) (q (w 0x12dc072883d108e 0x1ae40be81eb09d2 0x211c41e8bd282fb 0x17542128b6e836b) (w 0xef43df852483d7 0x2dbc1d1846703d6 0x9fc59b8cd883d7 0x156c2ab81e7040e)))))) (q (q (q (q (q (w 0xa4c0538219123e 0x274c22b84311032 0x29e07285f50de2 0x20e401580650891) (w 0x18466c81af0152 0x19622b843101ca 0x79c13f829b1071 0xe7405380650aae)) (q (w 0x17d437889d31032 0x472032c42701ca 0x10ec0308cd9035e 0x17a403283ab0786) (w 0x20640da80c308d6 0x115c21884c716de 0x210c2fa86e513fa 0x19625b80e5109a))) (q (q (w 0x88c055802b0aad 0x291401580b0814f 0x18407c83ab0aae 0xa6c107402b814e) (w 0x6bc41c87c119b2 0x211402d85e90056 0x10c41ce883b0fc6 0x12dc07285f50de2)) (q (w 0x15c29782788057 0x39f41eb85970092 0x1e6c035809d013e 0xac3a88af3053a) (w 0x189c4fe8a2500ca 0x1bc437286eb13a6 0x39425b84570bea 0x102442180c30296)))) (q (q (q (w 0x131c4288819036a 0x30ea015cb6f109a 0x1bc42ad89d31802 0x1d442858af3053a) (w 0x12dc72c81eb00c2 0x210c423883d01ca 0x2dbc40c81b50746 0xac41f4049909a)) (q (w 0x36d465b402b8092 0x2b543f2884107d6 0x156c2a883ab0a12 0x33dc667858b1246) (w 0x27f422b884b0a4a 0x20fc42685f50dca 0x335c0ce404981ca 0x91c087847703ee))) (q (q (w 0x17d437289fd0092 0x20fc5b7884d08ae 0x2dba024c85101ca 0x6dc02480831cb2) (w 0x210c0618847096e 0x131c01581b50746 0x4e43f240218042 0xcfc129823c8093)) (q (w 0x3b9c01d85b90676 0x26e43048669156a 0x1bc437280ef0c26 0x213422b85f515ae) (w 0x396441f807300de 0x39441d87e300c2 0x2dbc09483a3108e 0x8441b84c70eee))))) (q (q (q (q (w 0x210c0da82750f82 0x396202bc02b096e 0x118441f87510106 0x15c55e884d08ae) (w 0x39425b812916de 0x6d41d18843108e 0x8441b87c10056 0x11342ff8b6c80af)) (q (w 0x27607283cc80cb 0xff42d98801085d 0x27e422884b17ce 0x2edc02583eb1521) (w 0x27c2b5858b0a4a 0xa84151875100b6 0x27441c8ae306ae 0x131c3bb827510a2))) (q (q (w 0x275c30980c30a0a 0x1bc434e884d0dce 0x6d401580650a2e 0x2dbc42184b701ca) (w 0x8441b80571082 0xf6419880488043 0x211c5b780210836 0x6d4061802b073a)) (q (w 0x18c010c0571082 0x12676187ec8057 0x5c3ff81ab0fd9 0x2d6c53b888080af) (w 0x2761ab8cf100cb 0x1f4a04fc255047d 0x814030807519a6 0xa42998553099a)))) (q (q (q (w 0x29e29a8531109e 0x7740f085d51a99 0x175c423899303c6 0x3752054c5330a62) (w 0x2c60f188691736 0x20942018ac90ec1 0x78c0ee8c750356 0x3372061c8cd03c2)) (q (w 0xb3c38e82090dda 0x92405480b110d2 0x14d41d285370a62 0x144c18d81048163) (w 0x1d0434e89a30dc2 0x13bc0618a6b0e86 0x14dc29886ed117e 0xd5c47188cd0a66))) (q (q (w 0x78c0ee8c75102e 0x2c446f886103c2 0x2cdc4e440c38152 0x20943d78761147a) (w 0x298c0c381a30356 0x2c446f80c30052 0xe941d08861102e 0x224c4478527074e)) (q (w 0x7840f181dd18ea 0x1eba058c8e3119a 0x68c4128789198e 0x78c0ee8c750352) (w 0x30e05888cd03c2 0x41619684c705e1 0x205c4b2860f0ee9 0x14cc29b85f10636))))))) (q (q (q (q (q (q (w 0x7840f181dd18ea 0x1dd4475411d91c6 0x12dc2fa86eb144a 0x29c46f80c3023a) (w 0x236c5b188af08ae 0x14dc29886ef0baa 0xa6c05888cd0a66 0x7840f181dd18ea)) (q (w 0x162c6ef40a791c6 0xeec46d40c389de 0xa405388470bb2 0xd8c18a87ae814f) (w 0x22bc40b8099069e 0x1bb45b18cf7117e 0x1bbc42385d911b6 0x29c42780a911be))) (q (q (w 0x14d429985370a62 0x78c0ee8c751126 0x2c447188cd03c2 0x2a675887fe814f) (w 0x2c648e8129049d 0x214a08eca6706e9 0x1452032c06516b6 0x1b8a0cec75f1bd2)) (q (w 0x21020dac7e50bb2 0x175c42841b78bae 0x7862eb884283bb 0x21aa0f1c5d701c9) (w 0x55a0f5c8c90162 0x175c03141f781ee 0x214c4f28880840f 0x1e8443a887b10fa)))) (q (q (q (w 0x6d65a181b48413 0x11845398a971b19 0x23bc2688b510433 0x88e56d84911dde) (w 0x24aa11ec0a70751 0x29c33d4249814e 0x9560538ac0849f 0x4a13cc0a71295)) (q (w 0x29c0074013814e 0xc560538bd2801f 0x2ec2198c0a71215 0x29c5dc433f814e) (w 0xe960538a9a8743 0x1cca1d3c0a71799 0x29c5ff43a9814e 0xf3605384d88777))) (q (q (w 0x344a1ebc0a71a11 0x29c68b43d9814e 0xfa60538a7a87bb 0x34ca201c0a70e75) (w 0x29c3a44409814e 0x10960538e588837 0x4b2215c0a717ad 0x29c3d6412d814e)) (q (w 0xaee05382ba88d7 0xe223bc0a70c6d 0x29c0f24039814e 0x126605386d483cb) (w 0x119a250c0a71c29 0x29c4d44467814e 0x13360538d0a898b 0x2432268c0a71369))))) (q (q (q (q (w 0x29c47844d9814e 0x14260538c0889b7 0xd0210dc0a70435 0x29c1374341814e) (w 0x6e053801a84df 0x42a19bc0a7066d 0x29c214410b814e 0x29e05381a68853)) (q (w 0x77c19483dd062d 0x1c1c55888a4834f 0xf761c0837d0cde 0x169c184853f000d) (w 0x28b4327871502f2 0x22942c58ab10e1a 0xe041be83dd04fe 0xe2e1c7838b071a))) (q (q (w 0x21fa1c6c3151685 0x4521c7c37f06fa 0x225208ac37f06fa 0x66444543dd8bb2) (w 0x67a293c86d0f8e 0x315c4ee8691166e 0xd12293c1870a4e 0xdd41bb822f06be)) (q (w 0x28b434e85590e2a 0xdf4558858b0e1a 0x227414d87ef0702 0x21b429388a50bb2) (w 0xf0c0fe826a8a4f 0x312412281c50812 0x17842df88e7047a 0x22641bc851f0cc2)))) (q (q (q (w 0x207c29385d707ba 0x215451388a483fb 0x227440f829b03fa 0x8f41158c4884d7) (w 0x147c45285bf0d42 0xa6c13588990bc2 0xde40fb85d710da 0x215440f889d05fa)) (q (w 0x188c26841fd83fa 0xe82135c51f1686 0x147c02543dd8112 0x22645a183bd0a4f) (w 0x29644848ab11106 0x229408a86db0d86 0x22741c0837d06f6 0x14be2ec88950bae))) (q (q (w 0x14c628f82ef014d 0x2d0c0418acd0629 0x242430c88830eae 0x1c2c51686c50e2a) (w 0x21b429888991562 0xdec2978887114a 0xbf41c0837906fa 0x176444a85d7113a)) (q (w 0x128a0fec88b03fa 0x20bc25b877d0352 0x21b41be837b0d72 0x144a297c89d1116) (w 0x186c48984b70dca 0x178c030869102ee 0x3a9c3e38199049e 0x126c54684e90226)))))) (q (q (q (q (q (w 0x7f441d886d1286 0x14bc44184811116 0x1a2c5468690849f 0x12042978883049e) (w 0x1f7a127c1fd1076 0x20ea297c34f0226 0x1a42298c1fd0fe6 0x7f441d81950896)) (q (w 0x242444545339106 0xdec1c786db0d86 0x2154127888706fa 0xe3e44e85330a62) (w 0x1b04500811b09ad 0xdf41bd888b1212 0x14cc127888706fe 0x46e1c787c7113a))) (q (q (w 0x280444581151149 0x46c030843d0d82 0xdec12788870a66 0x120c348411586fa) (w 0x2fac45284ef110e 0x85c56a84b7095e 0x61c0d7875708b2 0xdec0c2817f00c2)) (q (w 0x20a4259411b86fa 0x19043488a790066 0x45409a81330262 0x46c10bc1fd1076) (w 0x12dc285889c8237 0x1bc42ea88951686 0x22c40f829901b2 0x454436811b1106)))) (q (q (q (w 0x1d5c0c3818500c2 0x20ec10b817f035e 0x334a08dc88b03fa 0x12dc06c8b7500c2) (w 0x2424251829b0d8e 0x20ec436837d06f6 0x227402e881f03fa 0x24245ac82b2842f)) (q (w 0x85c42a8355113a 0x22541be837b1106 0x46c3d181a30baa 0x222c0fe883b10da) (w 0x34c348424f822a 0x22541278195129e 0x7f441d81150baa 0x1d5c14c8a30849f))) (q (q (w 0xe9c137881f00c2 0xc4c18d886d13aa 0x7f441d831903ce 0xe3e2ea889486ab) (w 0x4521aac11506aa 0x68c10b443d8baa 0x242444e421790da 0x1cd434989fd08b3)) (q (w 0x10f444a821710aa 0xc4c18d83551106 0x68c1be837b049e 0x20ec436811b0f46) (w 0x45208dc88b03fa 0x1841d34217871e 0x6641bf837d064e 0x222c436811b0f8e))))) (q (q (q (q (w 0x1a0c348424f842e 0x85c0fe883b032a 0x93e42a824f110e 0x9561fe825509c5) (w 0xd565e4842b067e 0x44c08c88870f46 0x220c03a8807064e 0xdf41bd8855049e)) (q (w 0x1f1c0cc837f06f2 0x85c445886d0236 0x36414d889c849f 0xdec3a280750d8e) (w 0x46c3e3819906fa 0x7f441d888b10da 0x2d0c198862a864f 0xffc1bc84e5071f))) (q (q (w 0x50c0ca869086f3 0x20ec193888306f2 0x93e127821703fa 0x12dc5f284ef1149) (w 0x6641bf837d1686 0x222c436811b0f8e 0xc9c4418887042e 0xa6c1c5424f849e)) (q (w 0x21b408d87c70332 0x184193c89d1116 0x93c10b8899074e 0x220c03a832686f3) (w 0x1f1c127889906f2 0x34ec2d5424f8236 0x27f438387150aee 0x220c48484570d82)))) (q (q (q (w 0xdf41bd83bd113a 0x8b4100888b0702 0x15ac29289930ab6 0x207c0fe883b022a) (w 0x30ea08ac217049e 0xde6158b43006e 0x116444143278402 0xdf41bd86c7064e)) (q (w 0x207c0fe883b1116 0x3412193c217049e 0xcac1bb83a90526 0x275460e831b05d6) (w 0x21b408d87c70332 0x7f441d82011116 0x226410b824f103e 0x456193869d022a))) (q (q (w 0x46e0d388fb0811 0x5da0fec4850389 0x33aa10bc06f024e 0x1272127c11501de) (w 0x15ec09642eb9266 0x245c5af87ec864f 0x8d4168888086f3 0x1aca168c4310ad6)) (q (w 0x2ec01283cb00a6 0x392406580f9157a 0x14e08a845700ea 0xad2065c8fb001d) (w 0x285a007c00f03f2 0xd9c1b4800f026e 0xa9c143400f8dfa 0xa1e32a886683f3))))))))) (q (q (q (q (q (q (q (q (w 0x2ccc1ff82f515e1 0xdee24183ba85eb 0xff411e437d8da2 0x81424984790856) (w 0x6121bfcb75164e 0x2f540a2407980f2 0x307c790414589ca 0xe0603087f70d9e)) (q (w 0x82e4ab80a10415 0x2846488b1b03c9 0x21c1d0438b848e 0x38e23e80e28743) (w 0x5d221ec1af1cf5 0x54210435186a2 0x116649c874a8843 0xebc1bb8a530ef1))) (q (q (w 0x11f624e86f10d3a 0x6ae0d587e10ba5 0x4c400689171969 0x8f41a08b7c8927) (w 0x2dd40fe44a393da 0x149a0fec9ed095e 0x12ba26bcb750786 0xd0425184e588f6)) (q (w 0x121410a434193da 0x135c4f681c503fa 0x7f628f83411892 0x4540bc8dc702e9) (w 0xd060be8840842b 0x1372065c1a70195 0x2f8c53a44a38b8e 0x2f942638e2c8a17)))) (q (q (q (w 0xfbc47e84b709de 0x135c47a88d3118a 0xf0c25a847116ea 0x21f42d081908a4f) (w 0xa43ec84c70f1e 0x13140308089010e 0x11ec29388b5074e 0xf0c4268b75096a)) (q (w 0x23f223dc89f0f4a 0x261c48986e5093a 0xc1c030865f0fb2 0x234c1de8c31116e) (w 0x12fc44f8315096e 0x131642684c70f1e 0x149e1b4824507e5 0x14c6050870f15a1))) (q (q (w 0x175c7288bbd1099 0x231465688fc8a67 0x12dc238848111a6 0x98c25984b50226) (w 0x14cc26b84910c52 0x5dc4d785fa8a67 0x23f43ec818d1bd6 0xb9420c8b64831b)) (q (w 0x37ac406818d02aa 0x84c32389d70c7e 0x1ef43da88fd155a 0x1f640bb89130d26) (w 0x1a4c3de818d04b6 0x5563ec81771226 0x16620c6c9d50051 0xd745c585c70b66))))) (q (q (q (q (w 0x51427488fd008e 0x12bc25b831507fa 0x33c470880d002a 0x63c0a1886701a2) (w 0x1f6409c87b511a6 0x1252023c115027e 0xdd4571833d0426 0x45434e86130ca2)) (q (w 0x96e71b8512828b 0x21f419981450de2 0x238440680b301e2 0x63c0a188670226) (w 0x4fc3ec81390f6a 0x244c372825a8167 0x12bc25b80b302ea 0x63c068811311ea))) (q (q (w 0x4fc3ec81390f6a 0x1e3a023c8d3008e 0x11e068804713b2 0x1e3a059c2751525) (w 0x11c1bd4145905e 0x11c7288402831f 0xb4c30d4047831e 0x2a1c1f484e2831f)) (q (w 0xd7662d815484b7 0x21342eb84c70c35 0x2d3c510833286f7 0x1ed443e84b7020e) (w 0x2da1f4c04712ce 0x234c1f4861b1686 0x6c443e864d14ce 0x2de1bd89b702fe)))) (q (q (q (w 0xccc08f82b11949 0x19541438c0d0de2 0x2dc41980910a2a 0x61446987b512ce) (w 0x5fc4db81870362 0x11c462800d06f6 0x68c5838b0c8123 0x21f43da886712ce)) (q (w 0x3b5c09888d30666 0x11c048811301a2 0x63a048c37b001a 0x390428940b78bae) (w 0x269c37041a392ce 0x175c426428789de 0xcde19b8e5086f7 0x184060c31b0181))) (q (q (w 0x3aec3b68ecf14ce 0x39444a7826f074e 0xdec43e83370052 0x28f219bc3350122) (w 0x112c248437b830e 0xcde19b8485129e 0x63e2eb837b031d 0x196a1f4c57109cd)) (q (w 0xfa472882010eda 0xcd40c2849300c2 0x63c4268131116a 0x6bc41988d3030e) (w 0x10520c7ca3d066e 0x231446981a31d12 0x1a2436e89a30f6a 0x1e3c43e83330336)))))) (q (q (q (q (q (w 0x1ed408f83350122 0x66e02388c5031e 0x21344698e41016d 0x2de048818f0336) (w 0x219c09e85d701d9 0x3474f40ed816e 0x2dc433813d002a 0x19ac1f88e06831f)) (q (w 0x18b425b8097165a 0x24b44d182810346 0x63c1b986930d36 0x245c0408967116a) (w 0x79c51885a1052a 0x28845ec848d0636 0x61c03080ed109a 0x1744ee81850052))) (q (q (w 0x11c46288e1001a 0x219c09e80910f1e 0x24608a88d3016e 0x2de43386711655) (w 0x2a076c1151491 0x454305400b822a 0x66e08a8500831f 0x1aa20d1c1150d49)) (q (w 0x4544ed4333822a 0xfa608a86aa866f 0x17f21f8c1150ca5 0x4543004415822a) (w 0xb9e08a82e68833 0x1ada24ac1150e49 0x45451a4501822a 0x14de08a87108a6b)))) (q (q (q (w 0x35da2a8c11518d1 0x4546bd4571822a 0x15ee08a8a628aef 0x4822cbc1151429) (w 0x4542cd4121822a 0x83e08a820e8b37 0x8a04bc115012d 0x4543014023822a)) (q (w 0x1de08a80768b73 0x114a0a9c11502a5 0x45412c4453822a 0xb0608a82c084b3) (w 0x239208ac115083d 0xc843ec878f1dae 0x2c5c2ed8303042a 0x2ed4172811d06e6))) (q (q (w 0xa440688e106ea 0x14e41a7887d023b 0x340a20fc4c908f6 0x2d0a2e7ca2d12b6) (w 0x335c2e788b5098a 0x21f408e8deb0f52 0x11ec28f88f5083e 0x13bc264889f0a72)) (q (w 0x14cc0e4411d8a36 0x47424887291222 0x134c2978dbc823b 0x170c37784710b8e) (w 0x11ec379441f89de 0x474473841f0922 0x1bc4327869d0992 0x1b9c4eb86e51372))))) (q (q (q (q (w 0x1e3a08ec8fd093a 0x12fc26384251696 0x193c02e8b430fb2 0x213447e849d0de2) (w 0x1954248811d0caa 0x84c152441f823a 0x17ec1ba83730b26 0x28c0b582e5069e)) (q (w 0x17423d87d910fa 0xbbc47a803b0226 0x195420f88b50922 0x26e44eb811d04ea) (w 0x1bc437286e70d3a 0x238447e84ef093a 0x28e264889f101a 0x1dfa08ec4850de5))) (q (q (w 0x44c2c7400f801e 0x544289416b8d26 0x244c31986e50202 0x3cc1da87230c92) (w 0x1ed40a281990642 0x21f420181130276 0x213435c84b711a6 0x4062408a79056a)) (q (w 0x16b408081f50fb1 0x1242080c0470de6 0x331c3ec41458c52 0x21f40cb8e2d0332) (w 0x474257415191a6 0x47423d8144823b 0x28a08ec1010966 0x234c0a8811d096e)))) (q (q (q (w 0x7da051c101118a 0x5c4521410185fa 0x51674c8eb2823b 0x149a04ec3350139) (w 0x6840a6415183be 0x47608e8394829b 0x65e5a18829129d 0x21920d0c2050c81)) (q (w 0x214c433886b1012 0x1d7c48d87ce83bf 0x190c3a841f590ea 0x212c41c883710a2) (w 0x174c3a841f7909a 0x29a152c84d1086 0x363c73542b596de 0x138a1cacbd50392))) (q (q (w 0x664440441f8902 0x7aa212c7dd11ae 0x1f74212847101e6 0x131c18284b50f26) (w 0x2dd467b83c30406 0xc16006885116a2 0xc5c12685ed17d5 0x2b94182442583fe)) (q (w 0x2d441e184b50902 0xc161ee88b9084a 0xc41958c8f0751 0x7fc5fb82c3062e) (w 0xc1426b8b5118ee 0xa64035827c860b 0x39844d685aa8533 0xcce1998700884b))))))) (q (q (q (q (q (q (w 0x84e109825116ad 0x1a4c1b98bd10675 0x5dc3238913137e 0xc5c11081e484a3) (w 0x171c0c9447b851e 0xce4028833a8327 0xce604b849c80a3 0x66642981990f85)) (q (w 0x712262c2b10e79 0x115c1d844d793da 0x14be2c58de08a4f 0x14ce27789b112e1) (w 0x2dd22c7c4e90f4d 0xf4c1394593898e 0xdd41bb85f505c2 0x30722e1c6930dca))) (q (q (w 0x7341b2432f865e 0x13b404b81150d1e 0xcda0e6c0f109de 0x10e41d983ed0d46) (w 0x145437289fd0876 0xddc1b9829f039a 0x25c40bc80f101f6 0x12e434e864f042e)) (q (w 0x73622b8bf30976 0xa7c2b1859b15b1 0x9742e143ed8542 0xfb41ba85ab0b52) (w 0xecc48980050d26 0x132c35186ff02ee 0x145419b83f109de 0x10ec21c8c9f0c5a)))) (q (q (q (w 0x73436386f10e42 0x1622b84bb0972 0x1c8464e859b0b51 0x24741b241cd8d8e) (w 0xdd41bb832301f6 0x7360e6869d0c9e 0x48c2d5864502e9 0x73c127818f0ac6)) (q (w 0x1bfc1d981cd0396 0x25c1f886a30d1e 0x13bc27884ed0582 0x1bc22b84bb0972) (w 0x13520e5c00500e6 0x19220e6c5151376 0x5d2063c0d7018e 0x1bc206bc217049e))) (q (q (w 0x161421d41cf841e 0x4a4429425d9a32 0x1064317433790e6 0xb242bf859886cb) (w 0xece4dc84d28593 0x1ffa1f6ca3d080d 0x10ba203cb3713ba 0x2faa20cc441087e)) (q (w 0x20a425a442f898e 0x10bc0c1443f8966 0x2cdc35f442f830e 0x233a217c42f030e) (w 0x66442e44419d5e 0x135621789768333 0x10bc26a803d0cbd 0xa4411084a089ab))))) (q (q (q (q (w 0xcb4072428f851e 0x444220865f0bb2 0x197c26a818716ea 0x10bc32f84c7085e) (w 0x120c09c84e08223 0x10be4e781110152 0x1b62250c1110151 0x5406f833f0492)) (q (w 0x197c21785050942 0x10a2217c977139e 0x106282833f0082 0x1040b482ed04d9) (w 0x2a406f848301aa 0x273c32f8111030e 0x2a2020c38512ee 0x273c21780410272))) (q (q (w 0x261428840418222 0x4443ff87ed0352 0x356020818713f6 0x44406a80490ffd) (w 0x106020818713f6 0x1040a480d113b1 0x1260c3817f092e 0xfb206ac467088d)) (q (w 0x23da0a4c049030e 0x10dc0d482d70bae 0x12421e80e5030e 0xd6c21b41498292) (w 0x20604080fc82d3 0x3f6024818702d1 0x1c4a0b4c13109f9 0xd5c58a81fd046a)))) (q (q (q (w 0x12cc4ce83c509de 0xa408887ed098e 0x1fec1ce84a31592 0x5a41cc81c70392) (w 0x175c088818700b6 0x1fa421e80e50082 0x4440c3805b02d2 0x5a60c389a10102)) (q (w 0x3f40b485d70031 0x104040843d01ca 0x2a1411e40818092 0xee408040fd93da) (w 0xd6c4f683a5047a 0x394088837b0fda 0x2040248149087a 0x206024818707da))) (q (q (w 0x204088837b00ad 0xa6c51340498092 0x2acc3f884ce80af 0x32741f786c11402) (w 0x109c27e84888103 0x2a20a4c3a30846 0x61c0a4823d143a 0x5a632f89cf0222)) (q (w 0x34424483a308d1 0x20477881fd02d2 0x10478f8199089a 0xf141c183ab1d5a) (w 0x11c402483db0222 0x12432f89d90952 0x524068848882d3 0x52424280a88293)))))) (q (q (q (q (q (w 0x273c0888187096a 0x10432f82490982 0x5a4259804902d2 0x119a0a4c0490842) (w 0x25dc210865f11ee 0x11042ea81490092 0x25dc23282491686 0x1240a484210cbe)) (q (w 0x5a62de85988293 0x380a136c0830051 0x287c257823d01a2 0x12425042d781be) (w 0x12bc2ea848485db 0x197c22084c705da 0x27540f1435b8092 0xbcc02a80af0126))) (q (q (w 0x43406880d302ca 0x5240888187095e 0x131c02480df06b6 0x16c20e838f0032) (w 0x287c00a8041047a 0x131c16b404186b6 0x540c3842d0082 0x273c024897701be)) (q (w 0x1cdc17840418092 0x1041764055865a 0x592020c0490cbe 0x2a2024c0e706ce) (w 0x61c02c8369079e 0x273c32f80410222 0x88401c409392ee 0x59c009803f0212)))) (q (q (q (w 0x2a409b80df0092 0x197c0208111030e 0x24c2108977139e 0x4c16280e28073) (w 0x37c36c803f047a 0x2a41248429026e 0x1084049803900b6 0x61c32f89cf12ee)) (q (w 0x5fa01cc0410222 0x61c0cf8407028a 0xfe02080390222 0x1afc1f681a9086d) (w 0xe401f8cc70a22 0x3da01cc1870082 0x1fa43f28e951862 0x267201fcb370392))) (q (q (w 0xa6c22b87fb012a 0xe42eb86f3014e 0x1fdc0e487e90fca 0x28f421b803f0052) (w 0xbfc21e81af166e 0x28f41f687e50fd2 0x10f40d78039166e 0x175c186403f8e56)) (q (w 0x12612080288083 0xa2049cc910051 0x29f401440a18142 0x2be1a983748153) (w 0x4b2069c38b0051 0xa206fc32706d2 0xf8401440e385de 0x42649388ba81cf))))) (q (q (q (q (w 0x436084899b11ad 0xa02088c0470de5 0x5e20a2c1bd0376 0xa3c60e41498c9e) (w 0x59e1968c1c82cb 0x1e7442589ef1099 0x9fa0cfc83f106e 0xa20d4c281120a)) (q (w 0xcbc0b241e38736 0x88603081658402 0x90642e8de710c9 0xe6a005c00b16e1) (w 0x37d216bc12906ae 0x70c61542ed9346 0x25140e4822c85df 0x2af2179c3bd10ee))) (q (q (w 0xac5a1430d8442 0x115c2e185aa864f 0x200c110802886a7 0xbf429c83ef041a) (w 0x59401442218252 0xdee2dd865a86b7 0xe2e295852d0b4d 0x1bca1c7c0830a15)) (q (w 0x13ec28a43a58112 0x25c22943b9889e 0x12bc24187e4879f 0x95421543db96ea) (w 0x53434d837684ab 0x53603482a309f2 0x1a4c057871506a5 0x30ac34181c2815f)))) (q (q (q (w 0xa340ba43539042 0xa4100824c87db 0xec40308e25080f 0x107642c81710902) (w 0xa403a829b041d 0x386c27482588843 0x11c3da8c5b0c72 0xec422b880d11c2)) (q (w 0x262a12cc17100ea 0x44c20144278536 0x3d607a81788853 0x6ee0dd827b1019) (w 0x181a215c4f112d9 0x4860948121117a 0x15020d5c2a30355 0x1a144dc89d70b6a))) (q (q (w 0x10b61ab86930d2a 0x8f2155c2ab06e5 0xa3a217c4671406 0x7fc63b83170586) (w 0xa6c03a8424886f 0x113e21b80288883 0xdc21eec3dd0051 0x16b421b43718456)) (q (w 0x17d425b86b888cb 0xa7c150800888d3 0x150459c8d5b05b6 0x191c48989bf0d26) (w 0xd5c48a891d06a2 0x2f410940098252 0x150419e86e11672 0x191c48989bf0d26)))))))) (q (q (q (q (q (q (w 0xa205ec12906ae 0x3664014407b80f6 0x134c744849c8427 0x191c4898a010dca) (w 0x243c11e448989de 0x58c34a42498492 0xb0c0f983a8892f 0x2aa20f9c313062e)) (q (w 0xb0e27780b50af2 0x12864e98145041d 0x235c46983570ed1 0x217445581090ebe) (w 0xc3e187833a8947 0x2f7c23a82b9018d 0xfa408a841501ae 0x7340e584ed0582))) (q (q (w 0x1425c806f00e6 0x90c20440058976 0xb5c79088c6818f 0x115c47e886706ae) (w 0xd5c21682b281af 0x22d442c88b91682 0x35e2c280d70397 0xb5c1598f150051)) (q (w 0x22ec46b88d306ae 0x1de20e6c85d1156 0x2e9c5ef8167012e 0x59e3f3885f0b56) (w 0x2e1c160c2a106ed 0x14e40b383d304e6 0x59e15983610fce 0x30741448329018d)))) (q (q (q (w 0x16ac59e829310ca 0x31e100855b0ace 0xeac0b2806101f1 0x10840b380c7140e) (w 0x1a7451289d705ca 0x145437886eb0dce 0x216c435886709de 0x3c82063c85f0fce)) (q (w 0x23f40b3c53305ae 0x1543c94273918a 0x205418684b7000a 0x4a429c82d711d2) (w 0x244c40a80ae800b 0xa414d8dad012a 0x5e2002c539000a 0x49429b824f00e6))) (q (q (w 0x1543c180970736 0xc3625b88bd0ff2 0x12f455c83cb0aed 0xc34014829b0046) (w 0x268c49785150772 0x1a4c34d891313fa 0x22f446483570566 0x31c13980050ff2)) (q (w 0x140e588a8800b 0x2db2002c1cd01ae 0x175c41b40c78bae 0xac06e86e481af) (w 0x4a427785d70a2a 0x72e18e812081bb 0x35c0ee80dd036d 0x1600281e1018e))))) (q (q (q (q (w 0xd62063cba910b1 0x23f416b8029168e 0x125c15940d782e2 0x35c22b88b906ae) (w 0x264a06ec585018e 0x147c6f280290ab6 0x8fc4328bdf02c2 0x85c36682e506c2)) (q (w 0x193c51689d70566 0x1b9c0e0869d13a6 0x1a9c33286f10dca 0x13bc32b86590a2a) (w 0x1f9c435885910ce 0xbf429c817110be 0x8840b388f882c3 0x2e6404a416783fa))) (q (q (w 0x59c45c41b785ae 0x35e0b080d7036e 0xf241e98b3d009d 0x13dc32b86ad07e2) (w 0x268c49785150772 0x1a6434d89fd144a 0x23141ab82b30d26 0x216c45e88a91192)) (q (w 0xbf40e680dd01ae 0x1b82027c0050a72 0x10cc1818ac30dae 0x23f41468973123a) (w 0x1b8206bc12908ae 0x7f41818e431366 0xd5c094828d123a 0x31c06b8b411172)))) (q (q (q (w 0xb0206bcb6d0b0a 0x309c5da40dd863e 0x14d420a870103a6 0x3d20b0c12305ca) (w 0x7f412040f580e6 0x85c06e80f502c2 0x193c4dc8a2513ae 0x1b9437586e70d3a)) (q (w 0x20dc27785150de2 0x1f9c435885910ce 0x212a0b0c53910be 0xd5c277875903fa) (w 0x4a4428883f109a 0xa1c18180b482cf 0x12bc242899c836f 0x12dc3368029060a))) (q (q (w 0x7360db812915ae 0x12cc23883ab0101 0x23e43c984c7095e 0x5c40e681fd01e6) (w 0x6dc47e88b9036e 0x20606b816102ce 0x58628a89970a31 0x360c03980270e31)) (q (w 0x16e409083c907aa 0x1b846ae831d0602 0x14dc1f4402786ae 0x244c51280f51b06) (w 0x24bc01386930d32 0x1b8407a81ca804f 0x9c378869d0c9e 0x58427d84f707da)))))) (q (q (q (q (q (w 0x162c3cc82a1053e 0x22f43fc81fd1186 0x9e42d8357118a 0x2dd425784850ff5) (w 0x21040138a4b098e 0x35c04088a91192 0x210a002c04f000a 0x22ec08488d700fa)) (q (w 0x16027800510ba 0xf12013c3290d0d 0x45425985b9078e 0x1f657f8cc0809f) (w 0x395c1ab84ef1ca2 0x2063a782f70252 0x35e4dc8ce71565 0x1446a80050101))) (q (q (w 0x18421b85288103 0x330442b82e901eb 0x16740f9412190ce 0x17b407a843907d6) (w 0x1b944fe8121062a 0x215c43584ef1982 0xa6c212412190ce 0x21640b88e2502c3)) (q (w 0x139c090416790ce 0x216406381670052 0x3d41ac412190c6 0x115c44f88fd01eb) (w 0x229c182852882cf 0x58c3738514836f 0x59c0db835709de 0x3d445c416789ce)))) (q (q (q (w 0x3d62738167110a 0x115c14d8425015d 0xd64339814511fa 0x36b403a864b1226) (w 0xd5c24b8b38828b 0x51445a829b1172 0x1409080f50052 0x14ec11940f58102)) (q (w 0x21ac277852f0a2a 0x216443380c710ca 0x1b0c5b4412190c6 0x24740f5864b08e2) (w 0x1b942fa84b7009e 0xc1440a88e901ae 0x13ac276806f00e6 0x23f422b873f1006))) (q (q (w 0x13e09488f915ca 0x4a40b88f030c39 0x13c1ab84ef00fa 0x23b2027c1210252) (w 0x6a468c8545041a 0x1d432586730d86 0xbf402780291b5a 0xb6c77e404f8242)) (q (w 0x184c370891d0a82 0xa8414f869d0c9e 0x267c53580b90e86 0x22b445c8b4106ae) (w 0xbf402788b3116a 0x20400280f50242 0x103c6e881e4809f 0x10dc0188bf680df))))) (w 0xa427387fb03fe 0x161445488c50882 0x14040804f1182 0x9f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,18943669410329915171187442776304508942),(2,69823509791004754385829919),(3,31738066279019207557824551),(4,1393951762444975517780758790507484058292051990),(5,34457485285838776661262342),(7,842273747042017394),(9,98967590600851),(11,80274013601808),(12,121510666289266),(13,8523391177981005373554),(15,1277980),(16,977381185301667894),(17,1022662088029581465168818470943),(19,12282405011),(20,1425454),(21,119309226369078),(23,6899798436182070534208),(27,127007486042278),(28,33),(29,12765628834750780792858),(31,10671595665),(32,8523418199577964306487),(33,12148154512),(34,134150821666930),(35,14698045552),(36,102815948431406),(37,127008761389254),(39,539804123671148960740953817119),(40,1414163272303001611),(41,18777475346039407842486787209001435167),(42,1040450273460559987),(43,37783101309038718284652591),(46,12550791327),(47,1058470168789909645),(49,12215115830),(50,12483526717),(55,8670793972343089799310),(59,193132550029904561722414415878),(60,87421510361223),(61,79724190687278),(72,10671513712),(73,842268248410013742),(74,309514329630138468605683433504),(75,15052993577442018426905),(76,571966081251154743316013768764),(77,34156139369243294849949728),(78,5866762742107396874299),(79,10994750418568285085706),(80,1058448728111824942),(81,12550291568),(83,1017933924792713330),(84,127006881947694),(86,1058472918306521134),(87,68457533947777467473525530541443792928),(88,27506087995559712257204246),(89,1035928531555631151),(90,309514329630138465305336471574),(91,539798076791228337436114542617),(92,37782916774043986778521632),(94,390664928725113805696076414406416201408535),(96,55918980662457585532928014),(97,2535581007247682051848164851703840),(99,927843784329928762),(100,126454307119132),(101,102816619528327),(105,1058448727105191982),(106,7822351843439410290830),(108,130872971774374953070362638),(109,13577312604388663361575),(110,11806425149669825126432),(111,68613440133636077340803186),(112,411078048925822023393198867443441444667426),(113,1058472918575366190),(114,12214255649),(115,70728580571992677029470240),(117,65289816399338940839116936),(118,264949393471234821048244518918),(123,15435522103),(124,34155733468823776454246414),(126,14228799692),(127,96718677764131256539545629),(128,15436562487),(129,11142342353119804121105),(130,127555630997619),(132,981886979790856219),(133,127008291152019),(134,4422025836307296327102214801981471),(135,129207784399023),(136,14697939056),(138,16617317561419300461217300369379508230),(139,842274297670262939),(141,842273747176349831),(142,65893172486485231494725663),(149,279794095989244148338743451662),(150,6936818041063652671602),(164,1950076232918024206),(166,2292152469458943388017051666980881),(167,62569069307998211073687698),(168,8670811987840976789619),(169,2292159902540046377447467346436130),(170,3205006988523055038949579540348942),(171,126456320933946),(172,450647955630083836779513987089),(175,788221754682327186),(176,34155954793723863614480398),(177,1032479775902164654429017956383),(178,127005875363982),(180,117112082677874),(181,1445740694684819470),(183,309519165923762285324668370958),(189,1053962173465280654),(190,120408737988662),(196,86871888822305),(197,579410950266383153657041829919),(198,127005875388462),(199,1841990940500246534),(200,2398324453952106733582),(201,124252666609747),(202,13893034119),(203,1040451374582743155),(204,102265185058849),(205,307039356319764441765379637276),(206,12987489691780497276944),(207,4746593934772442385430269997269024),(208,8523233532199616700531),(209,1787984033285242952),(210,309519165923793816569373777949),(211,102816619602055),(212,91282533294836266733715470),(213,4169401060404111015953),(218,972891331180511366),(221,1360122824748253219),(223,279806791223248854758038175773),(224,194621209362531),(225,106663836270726),(226,106664104706182),(227,106664641577094),(228,15234908294),(231,7159938197743712403565036066562062),(233,14905419600110310195234),(234,106664238923910),(235,106664775794822),(236,1040418382992457758),(239,70729023050615381633130528),(241,571983608904440034286702428186),(242,810744151738220686),(244,873801144396603567),(246,12282380457),(248,10847144912192706764806),(249,828762948495573106),(250,47757882969449633482539034),(251,70729023455985529061294112),(252,6457139642003507781767),(254,15772475506),(259,12215115891),(260,8633913981794037268512),(261,71032878246906568029356166),(263,8782530966035846037480816169443342),(265,932345739991900206),(266,1002817873374779577945752330262),(267,10551947481160811274251),(268,309519165923789312967666040849),(269,1040451922660941938),(270,124807925784691),(271,1053962723153625202),(273,70730646931614497103020064),(274,128108608282799),(275,127005874454574),(276,1058472919716937842),(278,1040455772025577647),(285,9798991926),(286,116561924391106),(292,954876934147817625),(293,1058466318552809536),(294,1053944579131490446),(295,15089589791725851959306),(296,3712091973208556877590155011244046),(298,71032509456153477731557530),(299,824254949747744864),(300,298122249430545900926413622530336700497951),(301,14698561690),(302,827014676446789690431554240526),(303,127005942538286),(304,981870484969185307),(305,102816619380850),(306,1058472365866762304),(307,1058470170803470504),(309,8671010159969080557682),(310,113809185431598),(311,127007485845649),(312,8670987641972487307438),(316,977397681265098894),(317,11142342363015744405542),(321,11142617126028152455182),(323,309514329630138468605683499040),(325,792727004046802990),(327,833264898855452814),(332,11142189240628413808657),(338,12987327562194717425696),(341,37783211994006760236449824),(342,113812541137055),(345,96722588789153246367678496),(346,1035952173807517878),(347,69823288434587174737920102),(349,101716369694873),(350,11289920815357093109778),(351,71031550081329411241590898),(353,4198810400709563766922617561538582),(355,102816485367922),(356,115460868825202),(358,102816619585650),(359,100617327632498),(360,47152054978073312753049647),(361,977368534273679392),(362,15237960914989107077151),(366,2535581004225145997741678519263246),(369,86441553675610017862246425),(371,7707625168855826912316079257256008),(372,1589889421086941198),(373,10588994101595125514272),(374,874005314993922238866702680079),(375,8523413689382072369286),(376,1044953873155285107),(377,70730683775565250262589554),(378,1058470171944542343),(379,126456320385082),(380,1103511113872875695),(381,9002857884217955819673),(383,788217349924118560),(387,69823841881951980240494706),(391,94907466065817510630350874),(392,1745010),(394,14564294850),(403,1040445325590814774),(407,127005875413167),(408,121510599205058),(409,1625854446699905096),(411,981886977643372571),(412,8276094665860160089355107862577177),(415,995415927595483293),(416,100063209275446),(418,7464206541237453734074509424951330),(424,18136064199188913963876374),(425,8523413695980014944439),(426,71032915284523098939039898),(428,309519467786282299260091490318),(429,127005875093550),(430,3772919422483864392096248014045198),(434,16321753051493542756696070),(437,981870487116668955),(439,7362824205291480153206371719323709),(440,639573273856057387),(444,87421711687744),(445,562078881472284941415170179086),(446,8080601746425014075539),(447,581901642010759177265772445831),(448,7600932343567262728207),(451,107214867447922),(453,202317723639856),(454,127007486214338),(455,70730683825116392042389649),(456,34155991763780352531103776),(457,130870832168244530724995101),(458,8670960626971927199878),(464,13892837511),(466,932341339932188784),(467,15503843470),(468,98968060395688),(470,279803768724178326555627741209),(471,309514329630174497402702397472),(472,542281209391555010140188172302),(473,1860037229746470938),(474,2398346975798534291481),(475,127008761307337),(476,12987070831176561827872),(477,127008291569818),(486,121510599155912),(487,8276094665860160089348510792810521),(491,842273747646120104),(492,6899906535768945041562),(493,1040451924942831670),(494,13892640814),(495,34155991687204313848209440),(496,70727547500261010250784800),(497,119311039037584),(498,13577312604387052888081),(499,124259512238194),(500,1837523629186318408),(505,6936818044912748806259),(506,7343049349592778218679346689310730),(507,12175328519691929477130),(512,119860593524939),(513,14698102898),(514,1585346239577718816),(515,8634116660276856209454),(516,98967590625448),(517,1630361895557537869),(519,1058442131310518414),(520,264946674421302480245042307086),(521,279801350429790208583092281358),(524,71334740857013389673750668),(525,819754099772031091),(526,2609501645526912876259350637589550160173858847),(527,120960977158258),(530,34155954793723862473629710),(531,279794096136939706915794190362),(532,14697775131),(533,29319808766378283138105373),(534,6510963002542203947807878729392159),(535,7822351844538921918606),(538,37782289539703984942719001),(542,100615985537169),(543,119860056178803),(545,13960339651),(548,279805884528870633537433624608),(549,12282126450),(551,824236806195003438),(553,1010265462141132823407404638240),(556,65893320069440622446247966),(562,986388935453237362),(563,954878033860771985),(564,106393552313464138595164192),(565,8523382169133691535474),(566,932325396946477086),(567,1040434330542137491),(569,1058459725644046478),(571,1040445326933639313),(573,6752319075129434095758),(574,30908242676918713102727459530913218592),(575,117112149532786),(576,14698569842),(578,14161174642),(579,120410684416114),(580,10588994101595125055514),(581,1053929182612791326),(582,842273746303631424),(584,15436529776),(585,927837191421534355),(586,4317051569790144544820),(588,8080516178031825715357),(589,1058466323049865370),(590,12987070831177367224352),(591,1945599024791339022),(592,1072086299564922611997035716622),(593,65894058065304360327847967),(594,70730204155709134499217450),(595,1035943376842064055),(598,1035943376841859226),(600,124258908258418),(606,12322785372643577421855),(610,1032479775902142136430881038362),(614,98967590600871),(616,8523413692131724148910),(619,11476811910),(620,8744711567872341065870),(621,116561924341895),(622,134155586650226),(623,842266599142613106),(626,14497259634),(627,126457662824562),(636,19647110820264355939172366),(640,55497419007053436558229603100800909382),(641,114856586867443558987186241),(643,16376160370),(644,8670956116774357254286),(647,126457663111246),(654,37782916774041237999403034),(655,129208120270962),(656,68613440138143526198296711),(657,15436898419),(658,15705333875),(659,542281209981927381692559122446),(660,129205636579462),(663,309519165923820841466545692704),(664,4766906060981850556087284066836595),(665,309514329630138465305336471566),(666,14942272545964605792262),(672,94905288935630121780789279),(675,458071970269077539887304269856),(680,17531121683048928624328710),(682,7158178973245829595250),(684,130868618297737561342558240),(688,3691638735738239548982752413351968),(689,1621353597059530792),(692,15638249640),(694,23878683261842879380979743),(696,14942425704640249831496),(699,15053106169082507141192),(701,2535581007247792759326507889188896),(702,927820695592099855),(703,16443154546),(704,134155586912370),(706,981897974974726225),(711,120410080165981),(712,309520072839559989372977274906),(713,15503401095),(714,106390084321065885076414496),(715,14942074387581001416719),(716,134154512908402),(719,15906717868),(720,9664077871),(721,873801144060657778),(722,950359589014364275),(726,120406120915058),(733,124808731189362),(734,16443416690),(735,15168348274),(736,120410080493682),(738,115461003321458),(742,423402998674928286149736914961),(744,124259109585010),(750,124257096343666),(754,15637864614),(757,120411020378226),(762,12987016787981637378080),(767,1040451924406165709),(770,113256207884352),(774,15089887040847405711394),(776,3514655),(777,3547451),(778,1040433780785995891),(779,1040445325121503367),(780,111225787599529899735916561),(781,14496718962),(783,986399381619105906),(784,837770147750010995),(786,990912325082046578),(788,896319142465953906),(789,127007553347786),(797,3318043),(800,837770147146121331),(801,309519165923712737481087778833),(806,113811198828698),(807,3547423),(810,102816619552880),(811,215511930290230),(812,224308023312438),(814,3186983),(815,10604445729),(816,124257364779122),(817,11031603344631304355874),(819,27808651527886044909617183),(822,34155069282441135797829663),(824,981886980864598043),(825,3481903),(827,34155991687194967395319822),(828,69520097640890996618289267),(831,3383607),(832,86747179358447586068660250),(833,127008291545235),(834,3383611),(836,129361814499863264477052954),(837,1053956124540297330),(838,309520072249192106574746091552),(843,279807093454649707523289243680),(846,3547457),(847,124258908315762),(851,3219811),(855,8634062628076712738963),(856,120411020419227),(860,14698610802),(865,3481935),(869,8486150854381987700785),(870,109412398870107956041179215),(871,86871217586206),(872,1035941176275222675),(873,1017933924591100018),(878,3514715),(880,11806479192865622130720),(881,126453636186214),(884,115461271756914),(886,134155586986098),(889,9798991984),(890,85771705958428),(892,7600900817820719300686),(893,4169432591649756012561),(894,846779546565165170),(898,8670956105777965752434),(899,3416427),(900,32342381650910976496230442),(905,128652659441770),(909,120960977428627),(915,128107802738802),(916,15705358563),(918,264946977058590268120166260767),(919,11585118278274758623261),(920,37783211994004011390222362),(930,12322780866295170981919),(934,12323479003411378044942),(935,126457662562382),(940,309519165923766794971609792538),(941,15435980864),(946,119856365101171),(947,711647913478316047),(950,950361788238839923),(953,8486484171884657164403),(954,111225787599529898595065903),(959,842273747041992818),(965,126456052252696),(968,15435980896),(971,124255217016946),(972,34156139261156903793066016),(979,120960977551474),(985,70729318626425204192100466),(987,115461137514610),(988,1058473471284396146),(1005,113254932553775),(1010,100065357119542),(1012,102264380375098),(1014,9798991936),(1016,119857371389982),(1017,12550856818),(1019,113259496652878),(1021,119856566419546),(1023,9798991968),(1025,24181431311140196295327758),(1027,23879015370781403396653070),(1028,309519165923766780676683456544),(1029,708167594758010030823435526176),(1031,14020088505352482938909),(1032,85770296361021),(1033,128657491878089),(1037,1058448728716075162),(1038,6899902032168378056819),(1041,15200626076826045120544),(1043,37782326473739374294351901),(1045,15704367200),(1047,14698094706),(1048,842273745229897842),(1049,13825605713),(1050,117269494144196338226946082),(1083,127007485747314),(1092,707150362641645626),(1096,123617277192009961460531234),(1105,124259109847154),(1115,113813212414094),(1123,2535585955985303143781221217329166),(1139,124257364500594),(1143,126458468417626),(1147,14295441522),(1149,12282306695),(1160,1035930730914758803),(1161,3383583),(1162,309512515282083774287235506198),(1164,7711671380097067376783),(1166,10551947470165694996502),(1168,1058459725644292241),(1169,34156139369260888915304480),(1170,126458535723155),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1177,2892063),(1178,37782879876059936313393181),(1179,1035907085978312785),(1182,240188176272918688670088126495),(1183,127007485812883),(1188,12987485171139580911648),(1191,15503868111),(1195,1058448728514674830),(1200,37783101309046414865981457),(1202,11806425149669892284448),(1204,2482463),(1207,15827815375332908326944),(1208,10551947470165694996494),(1210,11142315338119512449038),(1211,10604380193),(1212,1044962120431952007),(1216,96720928442581621129281584),(1217,93468018221102),(1223,34154552733070276633559054),(1224,14508844000472858901004302),(1225,1044962122311065775),(1226,19647258394216945615552526),(1230,9798991996),(1231,1053955570891857998),(1233,3514721),(1234,2892097),(1243,87421711761561),(1244,3383643),(1246,856720401243413320762238025787),(1247,3416379),(1250,6862904954082770862138),(1251,8043496567099238236206),(1254,14765744323),(1255,10604478497),(1256,1035913683047817277),(1257,3547439),(1259,3416445),(1262,102815075917971),(1267,14698610835),(1268,106664910012550),(1269,842260551895662682),(1270,195),(1274,873801144329461894),(1276,19647258394225192422604814),(1278,3383631),(1279,29319698112943136232964110),(1286,8486340029205837258813),(1287,542278794823679445675146977338),(1289,19647110820264355939139598),(1291,12282118278),(1296,102816686727315),(1298,3481969),(1299,37782879758955350617096239),(1300,14631010397),(1302,3383659),(1303,1040445877024571527),(1304,19647110820272602746191886),(1305,34156139382775536758947882),(1307,1058470170803519662),(1309,127558852403335),(1311,102816753819802),(1317,8043600154838469697559),(1318,11142315338119445266446),(1319,19647258394225192691040270),(1320,986375739971518560),(1322,569508637291333108608163766304),(1325,1040455770481967273),(1326,96218677321870),(1327,927828391167139870),(1328,14698438810),(1330,842268247806033966),(1332,79169199677487),(1333,14020088508102268911676),(1334,3732416480631746550397719739105311),(1335,279803768724232379098615513114),(1337,13577366650333239574576),(1338,127007486197902),(1340,14094229639),(1347,120410617782426),(1350,14094557319),(1354,29319845722916825407553568),(1359,6715263390866586460175),(1360,8154384215269987958920),(1361,927828391099752463),(1363,103915862737067),(1365,130306826453197),(1366,11806479192865420607517),(1368,13356005721448725102666),(1369,104576031409769848825667615),(1372,309519165813032273038830600224),(1373,86446239720617418101612558),(1374,29319698112917294823981070),(1377,12765709902292852490266),(1378,1589869078779486234),(1381,113810125037713),(1387,29319698112917294823981078),(1389,15436529760),(1392,1040455772629491847),(1396,1058466873409683661),(1399,2007250),(1404,15503843481),(1408,96718677547955176427749399),(1409,111225344855148633803726895),(1411,1720409),(1413,1562802403186180128),(1416,932347937874485393),(1418,37783211921946417352228890),(1419,122105197422654854925770786),(1421,102816485294234),(1423,65894058065304357106352144),(1424,981886983818403975),(1427,15503868039),(1428,4612208486017445355549),(1431,129207784677578),(1434,873795096478564498),(1436,11806479192865622065184),(1438,13577366650333239771216),(1439,4612203982417885093917),(1440,981897974974750798),(1441,15503917263),(1442,1044962120432017454),(1443,927828392173494287),(1448,15436529788),(1449,37782473903561930608689177),(1456,14020088509751939129436),(1457,127558852821199),(1459,1558361475721682970),(1461,6715317473095985897526),(1462,927841585306673206),(1463,15436529779),(1465,127008761110663),(1466,15503917191),(1469,111229809408576032768532528),(1472,127005942538409),(1474,309519165923766788373600247825),(1478,2292152473388800892537029227970585),(1481,1058449279075868826),(1487,127558852821063),(1489,309519165923789313519502458912),(1490,13577366650333038387277),(1495,134155989614649),(1497,14020088509201847689301),(1502,15503646855),(1507,1585386372356243488),(1508,1892553),(1509,12323397906179002335311),(1511,282280555164973319511150526504),(1514,120960977551507),(1516,102816619479187),(1525,14496686215),(1527,1040428282691272873),(1528,103366643761299),(1530,1622201),(1533,8043618185727237677083),(1536,1360178899908419598),(1537,19647221500734295821754394),(1538,103915862761628),(1544,126457931743375),(1545,126457931743366),(1546,13577312604387119996975),(1550,127005942538415),(1551,873794544776364166),(1552,127005875183751),(1557,127008761307302),(1558,13893132430),(1562,15772180650),(1564,96718234826095207838384153),(1567,1058470169796755610),(1569,729159),(1570,127008760782983),(1572,129207784546474),(1580,7600896314770914394139),(1581,837756402579406875),(1585,12322934001327489499150),(1587,927828388952268815),(1590,96218006151303),(1595,100617260753031),(1597,842260551895662656),(1601,102816753819818),(1604,87421443252359),(1605,127008760971335),(1607,837765749569536142),(1609,113259362132049),(1610,119857237205085),(1614,12322906976431257542726),(1615,12322906976431257542670),(1623,127008761307321),(1624,824246152782291087),(1629,1040455770549117063),(1632,12987016787981905813536),(1634,990912328639144093),(1635,102815008792729),(1637,981871586695684126),(1638,1058472916629209118),(1639,127008761045161),(1643,1022419930287661190),(1644,7600878300365559554063),(1659,127008761045127),(1661,873802242028880006),(1663,932346290217803935),(1667,124806650757288),(1677,127558852329607),(1684,126454440845342),(1685,126456052301854),(1688,846779546028318867),(1692,981897975645864011),(1696,98967590600800),(1700,225322920576877649162462814222),(1702,1035926881885814886),(1709,11806425149670160719904),(1711,197919140020263),(1713,23878388113937700028153887),(1715,2398328957001978265617),(1718,109412398870107956040917039),(1720,86441110935733452277014553),(1721,86441553675605619815735313),(1724,747805852612901954708832616486),(1728,102816485187731),(1729,111234162421339913628229664),(1734,106390084321065885076029457),(1739,828762948562706567),(1744,7708172341677700124820318760296474),(1751,101167352111273),(1753,11142306355109513519118),(1757,932341891634348167),(1758,14020088509750865256508),(1766,127558851551271),(1768,824254950418817166),(1772,873799495061749894),(1773,927820692370874383),(1775,279807093454708262015361998880),(1778,34155991763780352463994912),(1782,279803768724178326555694850080),(1784,309517351944682983435171766286),(1790,11806618804453869215776),(1791,927827291655610446),(1794,6789217058629136621704),(1798,98967590600816),(1799,1053962166686457949),(1803,100066162270238),(1805,10551803340134145040398),(1807,1053944574902657067),(1808,579412158749192656499387793422),(1810,7600896314764337471503),(1811,128658296430698),(1812,129204831371294),(1819,85769423954013),(1822,128656685768782),(1825,14020579451587936239676),(1829,1053944575707963435),(1832,15435980912),(1838,1040438178900009106),(1843,8670987648569691291822),(1858,8043428996612623147089),(1859,777488611213829415970521333810),(1862,842260551761551505),(1866,932341340804628614),(1869,57128054056024804384047118),(1872,842260551895662620),(1873,69520097640890996618215539),(1874,13614206068893428342816),(1875,986388934379659398),(1884,1035941177348661382),(1885,116010826260627),(1893,8486475152042897858694),(1894,13577312604388730609711),(1897,1053962723153625235),(1899,842260551895662704),(1901,6862837375893064073265),(1903,954879131560116373),(1904,113810125045895),(1907,12765561280206010277919),(1908,15435563063),(1909,15436529728),(1911,128658296979562),(1940,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37446a0832903e5 0x25c40148061081e 0x128c00480bd1016 0x15ac46985d511ae) (w 0x233c42e82fd02e2 0x22ec45588cb000a 0xa845e74009809e 0x8c44df8a6d0a82)) (q (w 0xd4405886470636 0xd5c17e891d122a 0x2acc05f800a80fb 0x25c410b86dd00e6) (w 0x13cc03e80bd0d12 0xbf446b83570eb2 0x22ec45588cb0ffa 0x23443c888d31a72))) (q (q (w 0x13c42e81090012 0x145b74009800a 0x58c794400b8012 0x12445a8835709de) (w 0x2c47781570a1e 0x2456d8009000a 0xff418a4005800a 0x2e1028d1a8013)) (q (w 0x13e24186210fd1 0xfac25b8b75141d 0x1bc421c892f0a2a 0xa414d820f0d8e) (w 0x1f9c42f8527009e 0x38941ad404f90ce 0x5c4435804f00c2 0x13e00280c710b2)))) (q (q (q (w 0x31c02781fd0839 0xcfc1ae404f800a 0x38dc0aa407d89d2 0x17bc187408198b6) (w 0x2dd40bb8647137e 0x20412a81110226 0x15942b5817100fa 0xd6a03ec8fd06ae)) (q (w 0x152c03e806100ea 0x1f45b9852880fb 0x1284390407d808e 0xa6c55c85ab11d2) (w 0x894014408180ea 0x1f422b80810163 0x115c088407d8ab6 0x2c08840d78016))) (q (q (w 0x1db403083b081eb 0x14a2090c20102ca 0xa403a85270906 0x2c06b80f50242) (w 0x1f6002804f00fa 0xe241c28b2f1399 0x3e203ec00500fa 0x18412640d7960e)) (q (w 0xeac3b6811101ae 0x14941008621045a 0x11c0d0811081af 0x20207ac005008f) (w 0x35c01480f508ae 0x1f402780050ab6 0x1b1c5cf84bc81af 0xa6c040852b0942))))) (q (q (q (q (w 0xa403a804708ae 0x1f406b85251326 0x2f52023c04f000a 0x3a1a004c9e70012) (w 0x13a419f85f90b66 0x95462c407d910a 0x117c22440818226 0x4542fc80290aee)) (q (w 0xae40b2818f06ca 0x184026801d0b66 0x5dc19e81750676 0x15945d2807d0102) (w 0x22b417e81710ab6 0x1a4c34289130fea 0x1a64512869513ae 0x13645c83570566))) (q (q (w 0x1f645c8bc900f9 0x2c03e80090a51 0x1a5434289d7009a 0x22e41ab82b30d26) (w 0x13644288b502e2 0x2dec27b85cb02a5 0x156c72185f7167a 0x1a644c989d7144a)) (q (w 0x162c15980290d2a 0x22cc45c83570af6 0x22d4456804d0a4a 0x13c00280470fea) (w 0xe7c261846a808f 0x1d4203404d873a 0x2c9c088852700c2 0x1ee203ec1fd0902)))) (q (q (q (w 0x1b4c29482050bca 0x11c03e40818a3e 0x8a4073407d800a 0x541c28399045a) (w 0x35e1c480110706 0xb7c0e0805107e9 0x68c24a86f70d76 0x360c27d84f70ae2)) (q (w 0x28944d18e430bee 0x1a6c3428a2d13ae 0xacc34986950d32 0x22d445c8357133e) (w 0x20403e88b3115a 0x14e4027804701ae 0x36ba023c0050992 0x1884371404f8656))) (q (q (w 0x11c2ea8005124a 0x49420683f680a3 0x25d463186bd1982 0x27f401186f102ee) (w 0x2bc2508913125a 0x14401480750536 0x175472888d9100a 0x1402382f70992)) (q (w 0x129a028c0470e9e 0x1bc03ec7290d3e 0x149c03080690ea6 0x1a643384810b8a) (w 0x44c08881ff04a1 0x149c47e83570806 0x35e02880050902 0x35c073c4650701)))))) (q (q (q (q (q (w 0x144034817109ce 0x1cc2034c005008e 0x138c15885c70226 0x226a06bc4b10b02) (w 0x161c27483571746 0x273444f899d09ae 0x4400a838510ae 0x1a600280690712)) (q (w 0x3d653c85e7062d 0x1d4240852710cd 0x4861d585ea822b 0xeac3d383eb0e89) (w 0x44426d84b50a0a 0x5dc32586c304b2 0xc4429384030226 0x45608a80750902))) (q (q (w 0x13a411a83571629 0x1c4c4ce85c70226 0x141c53089cd146e 0x4400a838510ae) (w 0x1a401481150712 0x5da034c00500a2 0x22e41ab84290d02 0x5c4073411590b2)) (q (w 0x1662092c4e7110a 0xac460984af01ea 0x356c34986850676 0x45421481250052) (w 0x120445a88b906ae 0x11c028806910b2 0x17b44f34047800a 0x1431087ff183a)))) (q (q (q (w 0xd544684051808e 0x386c4ba81130f56 0xa4551829b02ee 0x1a4c489892d00a2) (w 0x234c46b83570566 0x223442e800502e2 0x1460238791008e 0x2ac453583eb0b1d)) (q (w 0x1a9c51689d70382 0xacc32b86930d2a 0x217417e88d706ae 0x223404088d10a72) (w 0x11943ff406991a6 0x5ac6ad408189ce 0x2040148aa30806 0x21740b888d706ae))) (q (q (w 0x11c02888d300d2 0xac1ed4047800a 0x1462eb8047000a 0x1402885230569) (w 0x44c56b4051808e 0x1de4034ca8701e6 0x1ae425b84c7062a 0x5f42408387018e)) (q (w 0x2a1c08983b48103 0x131c18a878f018f 0x120447e83570d72 0xc54034879281eb) (w 0x120435c84b7098e 0x1a745808ad680d3 0x17d454386f10226 0x1a435c84b7062a))))) (q (q (q (q (w 0x1a624080f508ae 0x131c18a80c70f01 0x1a445c83570d72 0xe1c240817d0102) (w 0x1a60288047000a 0x2ca427a85b3104d 0x145c24e85848103 0x13bc537884c818f)) (q (w 0xbba07ac47110a2 0x12fc15b41158392 0x49661685391686 0x4520a2c5d7064d) (w 0xf8a0a9c68313da 0x2d0c53a862b0106 0x1bc452581488107 0x4a655e85170252))) (q (q (w 0x219a0a4cd8d11e5 0x216c3a9886b1b1a 0xfe421187a682ab 0xa7410c41658bfe) (w 0x5ae4d1846882cf 0x36ca0d0c96f0e15 0x68e37d829d00d6 0xe5c22189191859)) (q (w 0x135c61a41b78732 0x203a008c0150022 0xa200ac58b09fe 0x91c01441c18486) (w 0x7360ff80288397 0xa2044c0890051 0x25e401441dd8406 0x216042802883c3)))) (q (q (q (w 0xa2046c2750119 0xa4401441eb8512 0x7fe100802883e7 0xa203fc07f0051) (w 0x22c0144201850a 0x80e15480288117 0xa2106c2a70051 0x9d4553422194ba)) (q (w 0x8a64908028844b 0x3a8a116c5210051 0x307c014423184ea 0x8fe13a86788467) (w 0xa2120c2ad0051 0x31b4014424397de 0x9366478028848f 0xa2128cb350051))) (q (q (w 0x31dc014425592ae 0x9ce326802884b3 0xa2142ccff0051 0x1c1401442899326) (w 0xa466988028851b 0x244214ecd970051 0x9d4733429f84ea 0x4b609680288543)) (q (w 0x1eca153cccf0051 0x33dc01442a984ea 0xade51d8028855b 0xa215cc2750da1) (w 0x79401441e983d2 0xb065c9802883cb 0xa216bc81b0051 0x9d435742db8caa))))))) (q (q (q (q (q (q (w 0xb9630b802885bf 0xa2177c27509a1 0x296c014414f829e 0xbe617c8028860b) (w 0xa2186ccbb0051 0xafc01442ff85fe 0x43e0878028857f 0xa2138c27504e1)) (q (w 0x11bc014430f9b76 0xc7e13a84a4863b 0xa2141c2750505 0x2b84014415f82be) (w 0x95e12b8028867b 0xa219fce950051 0x9d4135405d80ba 0x37e06f802884d7))) (q (q (w 0xdf20fcc1f90051 0x82c014435184ea 0xd5613a84928417 0xa21aec5310051) (w 0xa3c014436588f6 0xcbe1978028851f 0xa213ac2751d95 0x1bc014437d874a)) (q (w 0x13e027802880df 0xa21c1c38f0051 0xbcc01440838106 0xe1e310802885e7) (w 0xa2073c0e70051 0x2c2c01d402988ca 0x20659f80808077 0x1d8a1c4c8f70491)))) (q (q (q (w 0x2cbc1ca438f807e 0xb0a17ac3ff05ea 0x1d521cbc35900c2 0x91c4e24399807e) (w 0x1f0a0d6c1ad136e 0x12aa123c85300a2 0x4fc139439b8a92 0x6660cc8246827f)) (q (w 0x20e1c683850105 0x228a1c2c4590f9d 0x9b43aa439f88fe 0x21cc05a82c308c2) (w 0x2d643a888110fa 0xe9608085d703f9 0xed6429806910b9 0x9c61cf82710479))) (q (q (w 0xd162c583610689 0x1841368edb0321 0x131c25f82790ef2 0x214c1da8b43077a) (w 0x9e617e815710ce 0x22c1de88b70105 0xf1609a841e873f 0x13a427f885b0f3e)) (q (w 0x260204ccba30132 0xf9419087210d3a 0x6b43a987790546 0x216404c8065007e) (w 0x217413c87c3073e 0x21ac2c588530bae 0x55c1d2886510ce 0x11f442d409985fa))))) (q (q (q (q (w 0x2d0c0b284b7098e 0xbf408083b5071a 0x217414d88570bae 0x214c433809910d6) (w 0xe8c18382ee835b 0x216a13cc38d1686 0x19427484ef078a 0x9e442c86971bbe)) (q (w 0x162c0d687c302ae 0x175c17e885d10d6 0x214c1d2886510ae 0x10e204cc09910ce) (w 0xf94035845b0ade 0xe404c41578532 0x1dec07980b48133 0x20e0418af902ca))) (q (q (w 0x44c3bd80f315ad 0x1ae420f84b7098e 0xea05ac86f0036 0x2d4439833709de) (w 0x20c43886050412 0x175c08082ff0f8a 0x22041d2887b0132 0xb8a01dc03910ea)) (q (w 0x1dec439849d1266 0x2d0c57c8165096e 0x21ca041c86f071a 0x319c10480b50a66) (w 0x4040b880830c0a 0xe9444088750076 0x822041c5d70132 0x21c430289610732)))) (q (q (q (w 0x40404187c504f2 0x21bc04c85d705fa 0x22041d2887b10fa 0xee01c803b10ea) (w 0x3cc030812b0ed5 0x59445b83830642 0x2be41c683bd0f26 0x27b41d287dd00d2)) (q (w 0x1d741f5893c8107 0x11342308e850c56 0xe0c25b80610252 0xef45a18165116e) (w 0xe940348af9071a 0x27b4080803b0bae 0xe1205ac09905fa 0xe341de81650706))) (q (q (w 0x27b408085d7074a 0x2ac2094c09905fe 0x1ae41f584b70342 0x1fc405387a70a36) (w 0x4a43e58ba309d2 0x20c1ab80b503b2 0xbfc080803b0bae 0x2da041c2fd0132)) (q (w 0xe343c780b582ca 0x23f43ec806915f2 0x40417f89ed0106 0x20e01d80990bae) (w 0x1e140b2810916a5 0x2642eb8af9071a 0x2d4a05bc8d7111a 0xc543c28a870226)))))) (q (q (q (q (q (w 0x1424086b9098e 0xbfc07b87cf016e 0x175c041888d11ae 0x642041c03b0132) (w 0x1e4c3ee88b700c2 0x2be413c838d077a 0x357a05bc8a705fa 0xf4c247827b0666)) (q (w 0x17d4660858d125a 0x22e45bd8b03015e 0x15643788721016e 0x23e440a88e91c96) (w 0x14e41d280990bae 0x20c01d829b0202 0x59417188c281ef 0x9e41c6878d0fae))) (q (q (w 0x4a644d82fd15f2 0x13dc70781210a01 0xee4169809507a6 0x76422b85f51982) (w 0x4a403488b316f6 0x244c4fe8a251346 0x1a4c34c869b11ba 0xa6c07b8b39144e)) (q (w 0x20c01d80990bae 0x1f6207bc101074a 0x9e41c6878f016a 0xec2eb82fd15f2) (w 0x29a05ac8fd113e 0x1ed449a88c50082 0x22d403487d9007e 0x387c5138a69016a)))) (q (q (q (w 0x40407b88fd11ea 0xec04c85d705fa 0x235a020c3a50106 0x10446988d100ae) (w 0xec04c83a50106 0x10c1b2403b8072 0xcfc0e68213049a 0x22c0c181af0262)) (q (w 0xec031404184e6 0x1a601d832680af 0x18459c81c11305 0x9c463842d0026) (w 0x2304371835709de 0x218c43c88f30faa 0xbd40ca804f0baa 0x20e3c88b6f0a46))) (q (q (w 0xcb4194806f0371 0x2dbc0c18041050a 0x1d8a037c0830116 0x111c06a844d0c86) (w 0x279c25f831507f2 0x20e44b81950466 0x13bc28e83710171 0x162c04188c11262)) (q (w 0x21e443188f306ae 0x1d8c49b86428107 0x233c3ea808304da 0x1754431887911e6) (w 0x2dbc0378e271ca2 0x22c09f823280df 0x20400f40838482 0x218c47988c10082))))) (q (q (q (q (w 0x65403780830baa 0xe243bb404196de 0x127415280fb0452 0x58c34a86e70dc2) (w 0x5f4420839709de 0x1f04421883d0082 0x20e441b885106ae 0x314773406f8076)) (q (w 0x184c4dc80770a82 0x1d0c39c8239003a 0x2f4535851d12e2 0x2fec16184ef02b2) (w 0x212c15a858b1082 0x104218806f0e52 0x210c42688450fc6 0x20dc42883570f82))) (q (q (w 0xd0200ec03b1072 0x1d441518461012a 0x210c428801d04da 0xec41c8837109a) (w 0x112c294401d8082 0x740ca804100df 0x18643ae4077985a 0x1a2c11940839186)) (q (w 0x10403b8195185a 0x1edc1894077803a 0x4429482cf090e 0x1184321408b832a) (w 0x26743ff80170fda 0x1ca436987130fd2 0x22e0ca81110116 0x740ca801100dd)))) (q (q (q (w 0x1a2c3f4406f8082 0x1ffc16e80168133 0x1841be87fb133a 0x1bc04c868b04da) (w 0x1dc136808b070a 0x76020801d032a 0x112c19f406f80ae 0x10400e806f032a)) (q (w 0x1062168b38803b 0xda034c0690039 0xde00e806903fe 0x1a61c6839d0249) (w 0x21343a8846103ed 0x9b4034406f8076 0x20f40fe884300de 0x1de01d801d006e))) (q (q (w 0x1dc01b81fd05e5 0x5a200ec039003a 0x33c118403788fe 0x8ea03bc1850166) (w 0xc9c135408b8896 0x29e00e803b0133 0x1a2c1d38087142d 0x5f40b18840816b)) (q (w 0x21441ab8b390d2a 0x1f04072883716de 0xec41c884d0536 0xec00e8099003a) (w 0x15ec01d88508133 0x20dc41c80991096 0xec42680e5108a 0x26601d8843003a)))))))) (q (q (q (q (q (q (q (w 0x230447984ef0081 0xa8472885d50536 0x1f52020c01d0a46 0x1043c840b98baa) (w 0x10617b875b0172 0x2640ca844b0fd1 0x109c12540bd8082 0x108c2c184470456)) (q (w 0x4e4032850d1556 0x121c01b849b0226 0xe540888529059e 0x440ca801d07fe) (w 0xc54272842e806f 0x35cc3aa80c588e6 0xcdc43982650912 0x743e288751102))) (q (q (w 0x186c29440cf8022 0x440ca831501ab 0x160a072c0990082 0x11cc26c876b0b9a) (w 0x3de1fd83a30022 0x19cc2c480db04fd 0x8ac390864b0b06 0x1846a484a112e2)) (q (w 0x23cc47488c901ee 0x36e14d83fb0fba 0x1d742c1822b0205 0xe8c008847309b2) (w 0x162404d40f787f6 0x27e4115853f0b06 0x230407b8061149e 0x1a541ab83fb02c6)))) (q (q (q (w 0xa6c59c8693125a 0x12dc30d846c8137 0x1f3422c83af08e6 0x7406d829b0136) (w 0x7d403084728137 0x1f3c45d810912e2 0x2ce434989130136 0x33c14d80db06ae)) (q (w 0x2f404c8037003a 0x1d9a04dc0e50082 0x23141ac806108e6 0x26c3ec88d311fa) (w 0x2f401b80cf01ca 0xde04c801d0082 0xe9c1fd84770119 0x65400e8011071a))) (q (q (w 0xde01c80370132 0x394471385d514a9 0xdc00e80418eb6 0x1ffc1f087e88137) (w 0x65400e86d3017b 0x26c01b87290132 0x36e4d18404819f 0x26c0ca868b0fd9)) (q (w 0x28ca072c099006e 0xa6c13d853f0a86 0x406173851281ef 0x117c22e89a313ae) (w 0x169c1c8871f0e2e 0x85405f84d28207 0x14d42cb89131372 0x208c08040bf80e2))))) (q (q (q (q (w 0x6a2080c6e50e72 0x74c080892d017e 0x40c29f855f0aba 0x13bc0ef836106be) (w 0x216c14d886b0b16 0x2194433886310ba 0x48600e87e710be 0x1a2c00e819507c1)) (q (w 0x1a2c3898235021a 0x4840ca801d0536 0xdc04d80cf01ca 0x64c333410d8132) (w 0x23f41ab84ef162a 0x234c70f88c50ce2 0x33c0728121021a 0x26c01b8729003a))) (q (q (w 0x33e2bd87dc8137 0x1f143ec87cf0fae 0x26c072c7c30fa2 0x293204dc01d006e) (w 0xcdc0f3817712d2 0x1a41a98c2b00c2 0x21bc429801d0a4a 0x13a4312410d90f6)) (q (w 0x1ce400a8b610f42 0x22042e38d6d145a 0x1b4c243851b0b32 0x560ca87ed059e) (w 0xc090c06100d1 0x21d4086801510e6 0x214c437887d10f6 0x7401b80990076)))) (q (q (q (w 0xd12001c09b0a72 0x16c0b6401585c2 0x144c1a7808d09d2 0x424159838d019a) (w 0x65c4a786711576 0x5dc089815313da 0x24b430889a30d26 0x79c03081a90cea)) (q (w 0x2d0c6158125096e 0x740ca8525076e 0x26401b809b0006 0x65443b87e88007) (w 0x236001809b0132 0x141c0e481c709b9 0x4261f087fe819b 0xdc046801d032a))) (q (q (w 0xc04d88770132 0xe400e803701ca 0x8fc25b82748007 0x23cc14d8077075e) (w 0x394446788791182 0xa845b781950baa 0xbdc2918003003a 0xb2201bc01d0082)) (q (w 0x15c0014041890a 0x15c0ca808a80af 0x29c01bc0370076 0x28c406d867480af) (w 0x2440f3831b0506 0x1842d0876d1d76 0x9bc4a7843f096e 0xef45a1806902a6)))))) (q (q (q (q (q (w 0xc0db8037003a 0x14a203bc057032a 0x1dc28f83b704e2 0x740db8057032a) (w 0x9e202bc0370006 0xc01d883d064e 0x2f203bc01d006e 0x1dc0ca801d00ae)) (q (w 0x14946578eba803b 0x74045c0b5129e 0xc01b805700ee 0x5f400240038072) (w 0x1f02002c8390f82 0xc01d883900a2 0x74056875a803b 0xeac0588b44806f))) (q (q (w 0x1a4c03089fd0876 0x17543ea82b306b6 0x1f3c3ee845706ae 0x91c02387cb0fb2) (w 0xde01b801d0006 0x16001803b0009 0x139c24080e70a4d 0x21c43e2887d0022)) (q (w 0x1405688750006 0xb546094051806e 0x330403086e5089e 0x14443984ef0a66) (w 0x21c443a88810c0a 0x214c056887d0f8a 0x14601b80050006 0xc27380290d9d)))) (q (q (q (w 0xa746ec4029999a 0xa1c27382930636 0x115c01487cd012a 0x1f643e78ccd0fba) (w 0xc02387c30f96 0x14401b80050022 0xa643785288023 0x44c08c837f0f41)) (q (w 0xa45ba84b7157a 0xec42ea88790906 0x319c440853310e6 0x1f1443888750c0a) (w 0x440cc801d10de 0x373421d40298006 0x24367403784fe 0x268c0058cc109d2))) (q (q (w 0x1f5434d87cd0ab6 0x175459c80951572 0x1f3c22b829b0fba 0x11c3e487cb0fb2) (w 0x440cc801d0052 0x120429340098006 0x220429988730053 0x21c443a860518ce)) (q (w 0x44429887d0f8a 0x1f32028c0090006 0x2ce404a869b02d6 0x1f3c22b829b0fba) (w 0x11c3e187cb0fb2 0x44004800500a2 0x89c3ad40098006 0x21cc1f788028023))))) (q (q (q (q (w 0x1460018871066e 0x422029c0531245 0x14c25b89e716ea 0x21e402888810b16) (w 0x18140088c670baa 0x1f14438887510f6 0x91c00e87eb10fa 0x12ba02bc0030012)) (q (w 0x97c2f781ff0eda 0x17543ea80778512 0x2402b80470a4a 0x1f5c067801d0006) (w 0x11c3e887d90f9e 0x2400e824700ae 0x1a7c18b401d8006 0x139c24087ed039a))) (q (q (w 0x15e0018047044e 0x13bc297853d0e59 0x1ca4440805710e6 0x21ec302822710f2) (w 0x214c43e887110ea 0x140018009008e 0x78c3944057803a 0x120420f80d70226)) (q (w 0x2e8c27487f106ae 0x1f5c3ee848b06ae 0x1f143e587d90f9e 0xc00480570f86) (w 0x14202bc01d000a 0x21ec3028c670052 0x11c43e887110ea 0x7400280030012)))) (q (q (q (w 0x2402b80e500ae 0xec0088838800b 0x1bc01f819e8013 0x14001803b10a2) (w 0xec03180048023 0x23044f38a16803b 0x23cc178831b050e 0xc6c75d815e8053)) (q (w 0x1a7434486e10226 0x12dc2fa86f11346 0x218c47983570052 0x15a43b6874f0baa) (w 0x13c00480031826 0xa600e8005070e 0x216445c8095138d 0xeac0f580f90526))) (q (q (w 0x12bc25a81c1096e 0x1db403083a90216 0xd6c0c6832f0c82 0x24001802903fe) (w 0xa600e8005009e 0x20cc03f835b0e9d 0x14001802908ae 0x1b2c0574029803a)) (q (w 0x327406489fd087a 0x27fa023c1bf100a 0x61403080471886 0x23043b983ef01a2) (w 0x3a9c0af40479826 0x11c4314051924a 0x20cc3a785d51c4e 0x1dcc068818500fe))))))) (q (q (q (q (q (q (w 0x24609876d00a2 0x141c380030052 0x149400e8077003a 0x1443b940098052) (w 0xc1c3864103fe 0x7400480910053 0x95c0144009800a 0x14004803b1086)) (q (w 0x185408587ec8013 0x16846ed8c008053 0xd541bc89d30c82 0x20466087a10de2) (w 0xc438885309de 0x11c0148872808f 0x1400488791102 0xbb2014c5d5003a))) (q (q (w 0x4d413f85f5141a 0x10fc089892d096e 0x61405781e70966 0x218c40286410066) (w 0xae4118823f0e9e 0x11e14d85d50006 0x1464f6810b0a51 0x123c20b85f30335)) (q (w 0x14542d484130296 0x38840dc89f90a2e 0x190465881e71066 0x4141c5817f0992) (w 0x1bc40288b7b0ab6 0x61403080d90e42 0x1402386151d4e 0x7400180290536)))) (q (q (q (w 0x185475383510012 0x240018029008e 0x127a028c01d000a 0x26f442c405781b2) (w 0x268c2578cc108e2 0x1a4c34d84b71372 0x28a40328d5b152a 0x8ea037c29b0006)) (q (w 0x1854028806f06aa 0x2401d8029008e 0xa6002801d0006 0x18465885a101b1) (w 0x1460148e50808f 0x24402886150de5 0xa600e8029000a 0x27e40f3876d04b5))) (q (q (w 0x61403088d706ae 0x210c43a885d14a2 0x1ac02b40518076 0xa6c45588330ebe) (w 0x20446b405791a6 0x15a03bc8bb0f56 0xd5421e843f0756 0x233c30a805100ee)) (q (w 0x210c001885d0baa 0x21d414d80050076 0x26004802911a6 0x285c014c085089d) (w 0x14004801d0896 0xa6c2b08840803b 0x20e441b8b6d02fa 0x17d2028c0030076))))) (q (q (q (q (w 0x44c04e8319158a 0x22046098a79096e 0x132424086b90806 0x15e001887110a6) (w 0x98403284c50e5d 0x68c3aa83790f42 0x1bc437389d30c26 0x21cc44084ef1982)) (q (w 0x214c438887900ae 0x740288003000a 0x13a454a40578012 0x4d43948ae900ca) (w 0x129c34f80fd096e 0xc4424086b90806 0x25445c40658006 0x1de00188591152))) (q (q (w 0x109437881491181 0x2c7c03b806b01b2 0x194037843d1066 0x1402880570536) (w 0x146001801d0012 0x12042018b271d4d 0x16846ed841080af 0x15c43982d106f2)) (q (w 0x20e430281fd10f6 0xc01d885310e2 0x1440fe801080ef 0x15ec45c40118012) (w 0xc42c88ad1166 0x55404a808280ff 0x1b1c37887210e9a 0x10f458f806b01b2)))) (q (q (q (w 0x7f403f845700de 0x1dc14d801100ae 0x144001801d000a 0xa437940118012) (w 0x4442680090122 0x1042014c0050076 0x10f441985a10afa 0x387c1f7842b0f6a)) (q (w 0x15c0fe88c511ea 0x219c43e803b109a 0x2ba2028c003116a 0xa4c534802d1542) (w 0x12d46098c1101fa 0xa443e848100ca 0xec008884d000a 0xb600180090622))) (q (q (w 0xc41985a10129 0xa4008886710fa 0x304c36e8b6680cb 0x61408f8b210d12) (w 0x19421e8cb10f6a 0xd5c04888c509de 0xec426800511fa 0x4443e88670006)) (q (w 0x1204016807c80cb 0x2134004800300ca 0xa4028803b0022 0x4600480050022) (w 0x2cc53c84811641 0x44c19d82b10632 0x1d7c21e8cb1030a 0x1a4c49686850346)))))) (q (q (q (q (q (w 0xae446b83571672 0x1400188ab10ba 0x233c004803b1086 0x21d4469801d0536) (w 0xdac60140298022 0x8d418f843d0f56 0xa6c02b81fd11a2 0x21d4014801d11a6)) (q (w 0x24008884310ba 0xe4001803b000a 0x161dc83ce8007 0xa004c3350005) (w 0x148c08740118146 0x16b415f401d8006 0x14a2014c00301a6 0x740148143051a))) (q (q (w 0xb14001401d8006 0xb616380028053 0xa01dc3670005 0x72c0014051848a) (w 0x1962d1800280af 0xa035c1430005 0x504001406f8276 0x1f61a1800280ef)) (q (w 0xa03fc1330005 0x4dc0014081827a 0x2161a380028107 0xa046c34b0005) (w 0xd3400140958692 0x26e00482bc8133 0xa04ec009025d 0x12400140a3859a)))) (q (q (q (w 0x29e16580028093 0xa056c3690005 0x2444440af93ba 0x2ce4f580028163) (w 0xa05ac61f0005 0x137c00140bd845a 0x33e5f880028193 0xa06bcc3f0005)) (q (w 0x242a840d98cc2 0x39663d800281b7 0xa073c2550005 0x331400140938126) (w 0x3f65ec800281f3 0xa084ca3f0005 0xf5c001410b9906 0x4661ec8002821b))) (q (q (w 0x35e208fc6fd0005 0x1ba400141258012 0x4ae14880028253 0xa097cd810005) (w 0xa7c001413194ca 0x4d651080028267 0xa09bce8d0005 0x1be400141399d42)) (q (w 0x4f666b80028277 0xa096c12d0005 0x331c001413f9dae 0x50e15480028283) (w 0xa0a4c77f0005 0xfcc001414b83d2 0x556160800282a7 0xa0acc2d70005))))) (q (q (q (q (w 0x45c001415f8932 0x58e2aa8002822f 0xa0b4c2db0005 0xb7c00140a18142) (w 0x5c638d800282d7 0xa0c6c7f30005 0x2074001419384c6 0x66e41880028333)) (q (w 0xa0cfc6290005 0xbe400141a191ce 0x43e08780028347 0xa0d4c48d0005) (w 0x2c6c00141ad863a 0x26004809e835f 0xa04fcb110005 0xbc001405d80ba))) (q (q (w 0x69e0d38002805f 0xa071c0e30005 0x46c00141b793ea 0x37e06f80028237) (w 0xa065c0cb0005 0x82c001400f801e 0x34e0698002837f 0xa0a8c1510005)) (q (w 0x8840f2400386ba 0x1ae2049c0930383 0x7439486ed0bbe 0x9c20441cb96de) (w 0x13c024811b038a 0x1ac67d411b8396 0x6540db80850132 0x1b8a0efc04f02be)))) (q (q (q (w 0x26403585d504b2 0x1d8a0f1c1cb0236 0x7340fc831b029a 0x1f543d881b70296) (w 0x4342ea874f10f2 0x13c0af816903c6 0x1e440e5811b03be 0x7340cd828a821b)) (q (w 0x17741b681d504d2 0x57c08686d3023e 0x74394804f0236 0x5ea00ec0390396) (w 0x22404940338066 0x3240d78099038e 0x6841ee81c48193 0x53c0448032821b))) (q (q (w 0xce04280cf00ca 0x112067c25301b5 0xf7429480d115de 0x1165b780570192) (w 0x12cc40984190479 0x2b42ef859f0382 0x13742e8815d02b6 0xcc3cb807d028e)) (q (w 0x1ca408680d90192 0xce00e8b6f008a 0x5e4089806101a5 0xdec0ac404582ea) (w 0x39a03ec11302e6 0x18423881bf14f2 0x11403e817709a6 0x1bc4372864f1372))))))))) (q (q (q (q (q (q (q (q (w 0x23bc22b84ef0a2a 0x43c248850f16a2 0x11600e803316de 0x15d40398123019d) (w 0x28b410b8c9f1586 0x1b9432789fd1372 0x13bc28a8ba30de2 0x23bc22b858b07de)) (q (w 0x12442878eef16a2 0x740198d2b008a 0x75a019cadb0072 0x9c6ec40458106) (w 0x4c2039c1950652 0xa8c10c407d84da 0x1cc6a6807d0ec6 0x389c46088f310f2))) (q (q (w 0x148c087804f0baa 0xca418b407382d2 0x13c02482010812 0xcc01c807280fb) (w 0x133a039c791003a 0x1b9436689b90b6e 0x13bc5d18cc106de 0x2304479887907de)) (q (w 0x5a42ea874f1c4e 0x148c0878073003a 0x63401c87910066 0x102200ec05d0066) (w 0xce0af803b015a 0x1ce02b8ed30389 0x712049c1af0125 0x282064c06b055a)))) (q (q (q (w 0x2861218203011e 0x153c067c0d10969 0x34e0f582510f2e 0x149400e804b0965) (w 0x36e00e83bd00ae 0x2e8c421407380e6 0x21344258851107e 0x1cc51485d701cf)) (q (w 0x4bc04a834f01b6 0xa9c20481c50052 0x12400e80570a4a 0x210c2778de48053) (w 0x21344288841107e 0x1642039c2930bae 0xab400e40db8b5e 0xa2086c0570a4a))) (q (q (w 0x322014c10d0072 0x7401480570a4a 0x154c2ad80728193 0x14940ee833d061a) (w 0x175c010407380ae 0x1cc0e280d1095e 0x8600e80290192 0x11415d803d1c09)) (q (w 0x61c4e7865f12ee 0xa9c20480290042 0x7402b80490a4a 0x2642d283ba8043) (w 0xa6010801d035e 0x740ac85a5129d 0x2d0c1de804a80af 0x6bc02b8525003a))))) (q (q (q (q (w 0xc1d4404b8042 0xe0ac81510332 0xc1404680ad0835 0x8400e80030a4a) (w 0x12d2001c04b0052 0x169460281eb043a 0x84087815902aa 0x18409840578006)) (q (w 0x1e7441f818b1be2 0x106c42588511082 0xc14039c5d71c2e 0x7400180570a4a) (w 0x6bc02580290042 0x7541b640038042 0xa6037806b02a6 0xa4025c93f032d))) (q (q (w 0x15e0018021003a 0x12c035c06b03ad 0x12e001801d00ae 0x33a014c06b0051) (w 0x9a40f58251043a 0x43c0a980a11a0e 0x84001804b003a 0xfbc645880680af)) (q (w 0x70c36787130702 0x7404180b10276 0xc14039806b8226 0x12c00e80570a4a) (w 0x15e01080030052 0x210c2f880f50735 0x175c0158841107e 0x44c08781a30216)))) (q (q (q (w 0x13d406d81a480e7 0x2144420879d107e 0x175c70b884d1096 0xa402b804500e6) (w 0x7400181130096 0x9a40a940038042 0xc405482af0086 0x7740f981eb00f6)) (q (w 0xa401c80028053 0x1662001c01d0042 0x714032848515de 0x102405483c30006) (w 0x262010c01d0092 0xa6001802100ca 0x7ac05482691a0d 0xa40ee8031188a))) (q (q (w 0x74010808d0126 0xb9449f81148053 0x1160108029003a 0x212024c13d00d5) (w 0x72025c36d00ca 0x4ac119405781a6 0x15c1068269011e 0x7407180490096)) (q (w 0xc02280210052 0x7842f48bea8053 0x7740f980458062 0xe400e80210052) (w 0x36402081c88043 0x10a014c0030042 0xc3c5178035014a 0xd60ee83c10112)))))) (q (q (q (q (q (w 0x22a445c84350f01 0x106514811d1bca 0x7643e687090f95 0x156c51480e70082) (w 0x4415b8593043e 0x7c096834f01c6 0xa4c02280bc803f 0x8ac0148035003e)) (q (w 0x740ed81af01be 0x4a423880d90a36 0x2dd200fc0030042 0x7c0b182b70bd2) (w 0x7e001801d0042 0x273c32f803b05f5 0x84016857f003e 0x46460240038006))) (q (q (w 0xa2200fc15902aa 0x7ac00f85250bca 0xa3c03e8149009e 0x740ff83170652) (w 0x1d94367401f8006 0x20c32f806109f2 0x13c113800f02be 0x7ac149832d0636)) (q (w 0xa3c00f811300fa 0xc0ff83170652 0x17945a2400f803a 0x13e40d686cf0062) (w 0x7c089800f0312 0x184196831b044e 0xa3c03e81eb0526 0xc0ff83170652)))) (q (q (q (w 0x492001c05d003a 0x9ec6ad82530cc6 0x1faa007c29b01ba 0xda00ec1bd0376) (w 0x1a4c2ad892d13fa 0x7e14d896507be 0x149c2418b750fc9 0x86426883f0056)) (q (w 0xa614d83630f31 0x1652010c0211085 0x21044218b6d05d2 0x2144015884d0042) (w 0x2dbc0018cd9107e 0xac5a185d70f82 0x35a010cb6f0bae 0x12bc028854f01a2))) (q (q (w 0x7b42f680130966 0x6dc07e8135004e 0x2e02009cbbd0a52 0x4c01040278656) (w 0x7ec02884cc8027 0xc4c18c80990212 0x3f406081348057 0xc543588400806b)) (q (w 0x99c02880d71892 0x14a447d81a70196 0xc00981330a46 0x5c43f640378042) (w 0x33042ca84e910e6 0x14c25b8b7505d2 0x21ec43a86050b16 0x1d429c88810fd6))))) (q (q (q (q (w 0x268c4a482f08077 0x9fc33b86750ab6 0x7c18d831703ce 0x7e14d807508ae) (w 0xa6c4fc8015131d 0xc6c44882aa802b 0x84418b85c90e06 0x540f380071abe)) (q (w 0x3054766845508a2 0x234446b84a10e42 0x7c3fe88cb1056 0x14e417e803b0536) (w 0x2ecc003401f80ea 0x30546c1801508ba 0x1bc4390874316f6 0x5ac3fb40078942))) (q (q (w 0x16c409184d2802b 0x2d0404b8b61031e 0x2c00a88a9018e 0x156c22e81050f02) (w 0x1c843a18b7b182a 0x1c403686df0de2 0x22b44558e3d000e 0x21c43ed88b305fa)) (q (w 0x2e29c87f51172 0xc5c09a82050fed 0x2c34e89650636 0x8400f800310e2) (w 0x1a005c0370006 0x236447988cf0b16 0x1d471385d5100a 0x1d6c3a7829b05fa)))) (q (q (q (w 0xdc00180210016 0x12dc02a878e800f 0x234c4708453012e 0x5b46108ede8017) (w 0xcc02c84790222 0x17e42748e3701f2 0x183416c85cb1c1a 0x244c0bb81130016)) (q (w 0x203447083730d26 0xa5c14a85a1004e 0xee43a1800310fa 0x5647e88d30de2) (w 0x2e46983b90015 0x542e58dbd1189 0x1d0c00588910c1a 0x23f440688e10de2))) (q (q (w 0x21f414b829511a6 0x7c414040158006 0x57c04e822b0002 0x14d2000c2fd0992) (w 0x4462825d004a 0x18ec32e86e513fa 0x2ec58b88350016 0x5e40bb835f1122)) (q (w 0x193c55683731bfa 0x238400a869d13a6 0x234c47e88b5101a 0x21f414b80270a72) (w 0x153425940018006 0x1bca00ac4c7020a 0xc6c18b8135040a 0x543c740018002))))))) (q (q (q (q (q (q (w 0x224418d8325062e 0x8c349837506ee 0x425086f10016 0x22d440688e10006) (w 0x2d1c728887d11fa 0xdc0018021000e 0x259411580e08003 0x1e5434e89d302be)) (q (w 0x1c843f8835f06c2 0x1dd46ef86970052 0x297c01387dd0b16 0x1f443dd82fd0f9e) (w 0xa6c01b87d70f96 0x43ec80210f8a 0x405c85390006 0x4c09985288003))) (q (q (w 0x8400081950006 0x14b476688e0800f 0x4d43f6400b8a56 0x21e45a18b630bde) (w 0x65a009c5d5032a 0xa6c0018353006a 0x4e29280130006 0x2d8c2f781350de5)) (q (w 0x14940ca80131686 0x8400080070242 0xc09986e2800f 0x401081950baa) (w 0x10fa000c039000e 0x2003ca170786 0x3fc37a4013840e 0x202200ac99d0de6)))) (q (q (q (w 0x1ffa00fc4ff06c6 0x26743fb86f30b2a 0xbc43e40218ff6 0xc6c4c781a8804b) (w 0x61418981e700c2 0x285c053809101fa 0x155c2f78b74804f 0x81472e81850062)) (q (w 0x40018027001a 0x2f1c5e5400d8026 0x61402386c70de2 0x21e446784570266) (w 0x1754006874f1ca2 0x3600980010006 0x21e44678547022d 0x1754003874f1ca2))) (q (q (w 0x1dc03f80811452 0x40018013001a 0x365b78145000f 0x6dc099802b0115) (w 0x40ca8003142e 0x285a009c00d000e 0x340ca80130102 0x601c8001000e)) (q (w 0x267409f84f51709 0x39438987f7002e 0x1e04080b30272 0x20fa006c0010319) (w 0x7f2009c7810642 0x8c00240178002 0x143c5a88adb0f16 0x1a6c4d186930536))))) (q (q (q (q (w 0x740058d2b12ca 0x1a4c34c892d144a 0xc00b8eeb12ca 0x1600080110cbe) (w 0x2b6c4248b6d0849 0x4414d80751ac6 0x2e00980030002 0x2c3b783210f81)) (q (w 0x197c00b80051dd6 0x17ac4394005801a 0x145c64f83ab096e 0x18140008003097a) (w 0x319c002887b10ea 0x244c372864b0d86 0x21c441c87c51ae2 0x2e32f80030ef6))) (q (q (w 0x5f45b6816f1081 0x19b442588511086 0x1d400080110536 0xb9c06340138006) (w 0x44c22e821f1682 0x268c0ba8a731b06 0x1a6c48989d7144a 0x30e434986950d32)) (q (w 0xc00887db1c7a 0x22b4005865f0002 0x1445988b91156 0x4c41f878101e6) (w 0x4e005865f000a 0x122c0088ea51605 0x143ee80010006 0xc843e787cb0cbe)))) (q (q (q (w 0x4c3b7800b0f82 0x5c7744005801a 0x4e03b821e8017 0x318c2ba827714e5) (w 0x1bac4fe8a2d144a 0x21cc1f785950dca 0x1814440858b0026 0xc43880010022)) (q (w 0x14005887b0072 0x602005c8751072 0x2fd2011c02501ca 0x140d48313033e) (w 0x2e000800b0146 0x3a6a012c0770805 0x61404a809900c2 0x17c0b640278006))) (q (q (w 0x1e402882250372 0xb4074852901ae 0x5fc25680270b76 0x4414d83110072) (w 0x9400c80030016 0x4002801709ce 0x1bc41c9879c8033 0x1e2c5a88cc1075a)) (q (w 0x6403f8a2915b6 0x4401c800b0006 0x40028025002e 0x37b200cc0170a1e) (w 0x13a41e685bd175e 0x107c3938a87047a 0x1dc24085c1009a 0x9e01c80010006)))))) (q (q (q (q (q (w 0x268c01f81570339 0x325449689fd144a 0x1a4c34c869b1c1e 0x115c01c89651bda) (w 0x162c44886968053 0x211442588510cb2 0xc19083250fc6 0xae00080110072)) (q (w 0x1e4c3c680c30f05 0xc01380290056 0x14e400080110072 0x28a403b841e804f) (w 0xfc408880909d2 0x27f451281570ebe 0x30e43498699125a 0x1e1442188d111ae))) (q (q (w 0x4401c8003004e 0x1400580190002 0xfc6ff8502804f 0x275c5128a731926) (w 0x22cc61c86950d32 0x22ac3c0883f1172 0xe400c8005004e 0x2c00080110536)) (q (w 0xc843c540278006 0x4c56d850f0052 0x14008802700c6 0x400c80030016) (w 0x2e1c789d0800b 0x3baa002c00d0009 0x5e2009c001031a 0x21cc44080f305d6)))) (q (q (q (w 0x1f143bd883910ea 0x9e0e7849c8033 0x1e143c387710f06 0x59400180b70322) (w 0x1a40308001071a 0x2142014cb43096e 0x21144208843004e 0x63400180290fc6)) (q (w 0x184000838d02ca 0x9e5a184b700d2 0x1f043f88b8d0f9d 0x6414d80270ede) (w 0x440b28061096e 0xc1c680691686 0x660008005031a 0x2d429484811519))) (q (q (w 0x9e002800107fe 0xfe422283310f4d 0x19418a83bf0b5a 0x424083e7095e) (w 0x6400280270e52 0xa600c8012804f 0x359c03080c50ec5 0xc2ec83210322)) (q (w 0xae000818d0f16 0x284c3a880610189 0x40c680031ace 0x1bc44118338805b) (w 0x265410789131122 0x2a7a017c29b02f2 0x6340018061018a 0xbc42140318002))))) (q (q (q (q (w 0x211401683250062 0x1e2c477802b0fc6 0xa6c000818d16a2 0x2413e402b8006) (w 0x14d44968ecd0cd2 0x13e4349853f024e 0x2614d8377131e 0x2407d849d1085)) (q (w 0xc410786f10e42 0x3cc3f188451092 0x292c5a8878b01e2 0x15ac013818d0056) (w 0x4008829b000a 0x38a400180190052 0x26a004c001031a 0x357c2b1830b03a2))) (q (q (w 0x48c33e870107a2 0x5d410a8a731d9a 0x1a64489867f144a 0xc8461c88050d26) (w 0xa6c00080f30bb2 0x2022015c58b0006 0x74c558835f0996 0x3b34117853b0abe)) (q (w 0x28940ba821501ee 0x1a64489892d145a 0x402016c58b0d26 0xbc08180bf0aba) (w 0xd8442181d309de 0xddc1ba83250646 0xc14d8001005a 0xb642287e30b16)))) (q (q (q (w 0xd7c23184f71b41 0x1b241f4806702e6 0x93c2058a3101da 0x157429d853f0abe) (w 0x3dc5398ecd046e 0x26e451689d7144a 0x1a4c34a8699125a 0x3c42c5829b06ee)) (q (w 0x14ec766402f81de 0x24b438387150ae6 0xc8c07680f70cde 0x3c4077802f064a) (w 0x1f8c4228849005a 0x1e2c477858b0056 0x10c40c68eef16a2 0x34ac0018001000a))) (q (q (w 0x63401480110012 0xe401380190002 0x2413c80028013 0x660008005031a) (w 0x142405a80870391 0x403b83ff05ea 0x12dc30d80cc804f 0x2c3468a950b8e)) (q (w 0x13bc190829b0356 0x176456d84910742 0x9c4778b510f16 0x63400180631dd2) (w 0x400c8009000a 0x4e00c8012804f 0xc03b8ee10285 0x1400480270002)))))))) (q (q (q (q (q (w 0x13bc00588088053 0x3bbc5a88adb0432 0xa6c01488ef004e 0x4004818d0922) (w 0x176400180130032 0x27c5b588088017 0x2d4456d822309de 0xa447780271dde)) (q (w 0x240c684910536 0x4c00c8001000a 0x1601c800b0006 0x143a004c001105e) (w 0x440018ee90cda 0x2db40b0400b8002 0x20e441f8cd91092 0x40088adb0016))) (q (q (w 0x284a005cd2b0006 0x6d2009c9910602 0x12cc25783bf090a 0x400284c70016) (w 0x186a005c00d002e 0xe400540198002 0x400d841e8017 0xba428a401b80de)) (q (w 0x2be43028c6710e2 0x13bc0018005098e 0x2443a88731102 0xa6c2b687f6804f) (w 0x2be400c801116ea 0xc0008005098e 0xf40da4027804e 0x6400980610156)))) (q (q (q (w 0xc00080110536 0x4e02d80050366 0x11c40b983b30d25 0xc0c2578a3112ca) (w 0x92423380130612 0x7c277850f0f62 0x88c5a8856d0bb2 0xa6c7778adb11de)) (q (w 0x1426380110b7e 0x1ca477580030002 0x4e0058009004e 0x162c6ef8af9107d) (w 0x14426885109de 0x2c42588411072 0x2fc6d940198006 0x157c08081d3125a))) (q (q (w 0x40c1af83610aba 0x2144277858b1012 0x1f8c000884d0536 0x21240018841108a) (w 0x20e4421884b0032 0x4e00580090026 0x6c3e58ccb1bbd 0x122c00f879515f2)) (q (w 0xc00287d90fba 0x4c3eb87cf0f8a 0x4c3e08d290016 0x86a005c039001a) (w 0x8a006c00b0002 0x1d540d88c89026e 0x21f4440887302ce 0x14001887510f6))))) (q (q (q (w 0x269400a40138016 0x5042638b750042 0x1405780130006 0x9e400b800d0016) (w 0x36000800b0006 0x131c5ba80070285 0x2c00280010006 0x5c002800d0362)) (q (w 0x400182790016 0x3aa003c0390016 0x131c18884b31d72 0x32240d880010282) (w 0x14a2006c005026e 0x2c0028c89026e 0x560038eea8027 0xb8403181ef001d))) (q (q (w 0x37f41ba801d13a2 0x1bc4295869d13a6 0x50400185150722 0x28a456d80050016) (w 0x2c0028141004a 0x4c2d080010ad6 0x20cc00a8003000e 0x3e00080110026)) (q (w 0x1426383a101a9 0x3e00780010016 0x2c0028acb0019 0x24111400d800e) (w 0x342d0800f000e 0x1c0390006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,1589430),(2,1589400),(5,1589406),(64,10671579283),(81,12282388594),(201,12282183794),(205,100614911615090),(207,109413688991858),(1268,106664910012550),(1270,195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (w 0x67c0c181070965 0xc4c04089e90336 0x2c00180a30326 0x4f680050002) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h69 h75 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4003,(R u1 Z8 1),(R u1 Z8 1)⟩,Z961,(R Z1900 u69 69),Z3319⟩,⟨⟨Z335,(R (R Z4078 u96 96) u126 126),Z335,Z335⟩,(R (R Z1155 u31 31) u55 55),(R u107 Z2102 107),Z3579⟩,⟨Z588,(R u59 Z1350 59),Z2354,Z3799⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3928⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4021,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z3385⟩,⟨⟨Z379,Z4097,Z379,Z379⟩,Z1200,(R u98 Z2157 98),Z3632⟩,⟨Z630,Z1400,Z2537,Z3832⟩,⟨Z792,(R u98 Z1737 98),(R (R Z2805 u120 120) u126 126),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,Z1051,Z1997,Z3456⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,(R u107 Z2253 107),Z3682⟩,⟨Z660,Z1478,(R u59 Z2608 59),Z3878⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,(R (R Z2960 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,(R u82 Z1103 82),Z2031,Z3505⟩,⟨⟨Z488,(R Z4145 u120 120),Z488,Z488⟩,(R u18 Z1299 18),(R Z2324 u111 111),Z3745⟩,⟨Z713,Z1515,Z2666,Z3911⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R u128 (R u124 Z3110 124) 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,Z966,Z1905,Z3325⟩,⟨⟨Z345,Z4084,Z345,Z345⟩,(R (R Z1177 u95 95) u119 119),Z2115,Z3595⟩,⟨(R Z612 u75 75),(R u59 Z1361 59),(R (R Z2378 u112 112) u126 126),Z3806⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),Z2753,Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3405⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1214,(R u107 Z2198 107),Z3639⟩,⟨Z634,(R u124 Z1424 124),(R u34 (R u18 Z2551 18) 34),Z3850⟩,⟨Z796,(R u98 (R Z1745 u66 66) 98),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1070 u69 69),(R (R Z2009 u111 111) u119 119),Z3463⟩,⟨⟨(R u65 Z437 65),(R Z4132 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1271,Z2276,Z3696⟩,⟨(R Z669 u69 69),(R (R Z1496 u95 95) u125 125),Z2623,Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),Z2971,Z3968⟩⟩,⟨⟨⟨Z309,Z4062,Z309,Z309⟩,(R u82 Z1113 82),(R (R Z2058 u112 112) u120 120),Z3524⟩,⟨⟨(R Z509 u66 66),(R Z4151 u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1308 18),Z2329,Z3760⟩,⟨Z720,Z1534,(R Z2696 u120 120),Z3915⟩,⟨Z922,(R u98 Z1841 98),(R u128 (R u124 Z3114 124) 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z974 18),(R u34 Z1916 34),Z3337⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3613⟩,⟨(R Z616 u75 75),(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨Z783,(R u34 Z1719 34),Z2761,Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z1958,Z3432⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1235,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3647⟩,⟨Z645,(R u124 Z1440 124),(R u98 (R u82 Z2577 82) 98),Z3857⟩,⟨Z808,(R Z1768 u43 43),(R u59 Z2915 59),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4049 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z2014,Z3488⟩,⟨⟨(R u65 Z450 65),(R Z4136 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R Z2298 u47 47),Z3725⟩,⟨Z690,Z1501,(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),(R u124 Z2995 124),Z3973⟩⟩,⟨⟨⟨Z317,(R Z4067 u96 96),Z317,Z317⟩,(R u82 Z1121 82),Z2064,Z3539⟩,⟨⟨Z517,Z4155,Z517,Z517⟩,(R u82 Z1323 82),Z2333,Z3764⟩,⟨Z724,(R (R Z1628 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨Z941,Z1867,(R u124 (R Z3121 u123 123) 124),Z3991⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R u82 Z997 82),(R u34 Z1924 34),Z3352⟩,⟨⟨Z361,Z4093,Z361,Z361⟩,Z1190,(R u98 Z2148 98),Z3617⟩,⟨Z621,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2461 u64 64),Z3828⟩,⟨Z787,(R u98 Z1731 98),Z2776,Z3942⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4035 u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1043,(R (R Z1982 u47 47) u55 55),Z3446⟩,⟨⟨(R u1 Z415 1),(R Z4113 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1254,Z2236,Z3663⟩,⟨Z651,(R (R Z1469 u31 31) u61 61),Z2594,Z3873⟩,⟨(R (R Z829 u96 96) u112 112),(R u107 Z1780 107),(R u59 Z2928 59),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,(R u18 Z1088 18),Z2020,Z3495⟩,⟨⟨Z463,Z4141,Z463,Z463⟩,Z1288,Z2309,Z3735⟩,⟨Z704,Z1507,(R (R Z2646 u119 119) u123 123),Z3905⟩,⟨(R u82 Z906 82),Z1824,(R u63 (R u59 Z3036 59) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z331,(R Z4073 u96 96),Z331,Z331⟩,Z1135,(R u107 Z2091 107),Z3546⟩,⟨⟨Z565,(R Z4161 u126 126),Z565,Z565⟩,(R u82 Z1332 82),Z2342,Z3774⟩,⟨(R (R Z749 u31 31) u47 47),Z1659,Z2733,Z3924⟩,⟨Z951,Z1880,(R (R Z3200 u61 61) u64 64),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,(R Z1901 u69 69),Z3320⟩,⟨⟨Z336,Z4079,Z336,Z336⟩,Z1161,(R u107 Z2103 107),Z3582⟩,⟨Z591,(R u59 Z1351 59),Z2362,Z3800⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z3395⟩,⟨⟨Z396,Z4098,Z396,Z396⟩,Z1202,(R u98 Z2158 98),Z3633⟩,⟨Z631,Z1406,Z2538,Z3847⟩,⟨Z793,(R u98 Z1739 98),Z2875,Z3947⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4041 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z3458⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R u124 (R u107 Z2257 107) 124),Z3684⟩,⟨Z663,Z1479,(R u59 Z2609 59),Z3879⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1792 107),(R (R Z2961 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨Z304,Z4059,Z304,Z304⟩,(R u82 Z1107 82),Z2033,Z3517⟩,⟨⟨Z489,(R Z4146 u120 120),Z489,Z489⟩,(R u18 Z1302 18),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨Z715,Z1516,(R Z2671 u60 60),Z3912⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R u124 Z3111 124),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u34 Z1906 34),Z3327⟩,⟨⟨Z346,(R Z4085 u112 112),Z346,Z346⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3596⟩,⟨(R Z613 u75 75),(R Z1362 u31 31),(R (R Z2379 u112 112) u126 126),Z3808⟩,⟨Z779,(R u34 Z1714 34),Z2755,Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u98 Z1949 98),Z3417⟩,⟨⟨Z401,(R Z4105 u112 112),Z401,Z401⟩,(R (R Z1232 u96 96) u120 120),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3641⟩,⟨Z637,(R u124 Z1429 124),(R u34 (R u18 Z2557 18) 34),Z3852⟩,⟨Z797,Z1746,(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4045,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u69 69),(R (R Z2010 u111 111) u119 119),Z3464⟩,⟨⟨(R u65 Z440 65),(R Z4133 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1273,Z2285,Z3697⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2624,Z3897⟩,⟨(R u18 Z886 18),(R u34 Z1802 34),Z2972,Z3969⟩⟩,⟨⟨⟨Z310,(R Z4064 u126 126),Z310,Z310⟩,(R u82 Z1115 82),(R (R Z2061 u112 112) u120 120),Z3525⟩,⟨⟨(R Z510 u66 66),(R Z4152 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),Z2330,Z3761⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),Z2700,(R Z3917 u126 126)⟩,⟨Z924,Z1852,(R u128 (R u124 Z3115 124) 128),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R u34 Z1917 34),Z3339⟩,⟨⟨(R Z352 u69 69),Z4090,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R u34 Z2132 34),Z3614⟩,⟨Z618,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨Z784,(R u34 Z1720 34),Z2762,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,Z1962,Z3434⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,Z1236,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3651⟩,⟨Z647,(R Z1441 u96 96),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z814,(R Z1770 u43 43),(R u59 Z2916 59),Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4050 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z2016,Z3489⟩,⟨⟨(R u65 Z452 65),(R (R Z4137 u112 112) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨Z694,Z1502,(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R Z3016 u126 126),Z3974⟩⟩,⟨⟨⟨Z318,(R Z4069 u96 96),Z318,Z318⟩,Z1126,Z2070,Z3540⟩,⟨⟨Z518,(R Z4157 u126 126),Z518,Z518⟩,(R u82 Z1325 82),Z2335,Z3765⟩,⟨Z735,(R (R Z1629 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨Z948,Z1868,Z3197,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z998 82),(R u98 Z1932 98),Z3357⟩,⟨⟨Z375,Z4094,Z375,Z375⟩,Z1191,(R u98 Z2151 98),Z3618⟩,⟨Z622,Z1394,Z2488,Z3829⟩,⟨Z789,(R u98 Z1732 98),Z2778,Z3943⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4036,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1044,(R (R Z1983 u47 47) u55 55),Z3447⟩,⟨⟨(R u1 Z417 1),(R Z4124 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,Z2241,Z3665⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R u59 Z2596 59),Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1781 107),Z2946,Z3961⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u18 Z1089 18),Z2021,Z3496⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,(R u18 Z1290 18),Z2311,Z3738⟩,⟨Z705,Z1509,Z2647,Z3906⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R (R u59 (R Z3042 u43 43) 59) u60 60),Z3978⟩⟩,⟨⟨⟨Z332,(R Z4074 u96 96),Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2093 107),Z3553⟩,⟨⟨Z575,(R Z4162 u120 120),Z575,Z575⟩,Z1337,Z2343,Z3784⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),Z2745,(R Z3925 u96 96)⟩,⟨Z952,Z1881,(R (R Z3201 u61 61) u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4005,(R u1 Z10 1),(R u1 Z10 1)⟩,Z963,(R Z1903 u69 69),Z3321⟩,⟨⟨Z343,Z4080,Z343,Z343⟩,Z1167,(R u107 Z2106 107),Z3589⟩,⟨Z604,(R u59 Z1356 59),Z2364,Z3801⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R Z2751 u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z3397⟩,⟨⟨Z398,(R Z4101 u126 126),Z398,Z398⟩,Z1205,(R u98 Z2160 98),Z3635⟩,⟨Z632,Z1411,Z2539,Z3848⟩,⟨Z794,(R u98 Z1740 98),(R (R Z2880 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4042,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1058,(R Z2006 u111 111),Z3460⟩,⟨⟨(R u1 Z426 1),(R Z4129 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,(R u107 Z2258 107),Z3686⟩,⟨(R Z665 u69 69),Z1490,(R u59 Z2614 59),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,(R (R Z2964 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z307,Z4060,Z307,Z307⟩,(R u82 Z1108 82),Z2041,Z3519⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨Z718,Z1525,(R u124 Z2681 124),Z3913⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R u124 Z3112 124),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4009 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u34 Z1910 34),Z3328⟩,⟨⟨(R Z347 u69 69),(R Z4086 u112 112),(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3602⟩,⟨(R Z614 u75 75),Z1369,(R (R Z2381 u112 112) u126 126),Z3809⟩,⟨Z780,(R u34 Z1715 34),Z2756,Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,(R u98 Z1950 98),Z3422⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,(R (R Z1233 u96 96) u120 120),(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3642⟩,⟨Z639,(R u124 Z1430 124),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z804,Z1752,Z2912,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4046 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u69 69),Z2011,Z3465⟩,⟨⟨(R u65 Z441 65),(R Z4134 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,Z2294,Z3703⟩,⟨Z680,(R (R Z1499 u95 95) u125 125),Z2630,Z3899⟩,⟨(R u18 Z887 18),(R u34 Z1803 34),(R Z2989 u60 60),Z3971⟩⟩,⟨⟨⟨Z314,(R Z4065 u96 96),Z314,Z314⟩,(R u82 Z1119 82),(R (R Z2062 u112 112) u120 120),Z3536⟩,⟨⟨(R Z511 u66 66),Z4153,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1319 82),Z2331,Z3762⟩,⟨Z722,(R (R Z1552 u96 96) u126 126),Z2707,Z3918⟩,⟨Z934,Z1854,(R u128 (R u124 Z3116 124) 128),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4015 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z983 18),(R u34 Z1918 34),Z3341⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,Z1184,(R u34 Z2137 34),Z3615⟩,⟨Z619,(R (R Z1391 u75 75) u123 123),(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),Z2767,Z3940⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4033 u126 126),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1038,Z1971,Z3439⟩,⟨⟨(R u1 Z408 1),(R Z4110 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3654⟩,⟨Z648,Z1447,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R (R Z826 u96 96) u112 112),(R u107 Z1777 107),Z2922,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,(R u18 Z1083 18),Z2017,Z3491⟩,⟨⟨(R Z455 u75 75),(R Z4138 u112 112),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1285,(R (R Z2300 u47 47) u61 61),Z3729⟩,⟨Z695,Z1503,(R Z2644 u123 123),(R Z3903 u96 96)⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),(R u63 (R u59 Z3029 59) 63),Z3975⟩⟩,⟨⟨⟨Z320,(R (R Z4070 u96 96) u112 112),Z320,Z320⟩,Z1129,Z2083,Z3542⟩,⟨⟨Z529,(R Z4158 u120 120),Z529,Z529⟩,(R u82 Z1328 82),Z2339,Z3767⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨Z949,Z1874,(R (R Z3198 u61 61) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4019 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u98 Z1936 98),Z3373⟩,⟨⟨Z377,(R Z4095 u120 120),Z377,Z377⟩,Z1192,(R u98 Z2152 98),Z3619⟩,⟨Z626,Z1395,Z2512,Z3830⟩,⟨Z790,(R u98 Z1735 98),Z2789,Z3944⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,Z1046,(R (R Z1984 u47 47) u55 55),Z3451⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1260,(R (R Z2247 u43 43) u60 60),Z3670⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),(R u59 Z2602 59),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1789 107),Z2958,Z3962⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4056 u112 112),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u18 Z1094 18),Z2025,Z3498⟩,⟨⟨(R Z483 u2 2),Z4143,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1293 18),Z2320,Z3739⟩,⟨Z707,Z1510,Z2653,Z3908⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R u128 (R u124 Z3108 124) 128),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z333,(R (R Z4075 u96 96) u120 120),Z333,Z333⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2094 107),Z3560⟩,⟨⟨Z581,(R (R Z4164 u120 120) u126 126),Z581,Z581⟩,Z1341,Z2344,Z3793⟩,⟨(R (R Z772 u75 75) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z953,Z1886,Z3317,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,Z964,(R Z1904 u69 69),Z3323⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,(R Z1176 u95 95),Z2109,Z3591⟩,⟨Z610,(R u59 Z1357 59),(R (R Z2376 u112 112) u126 126),Z3803⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),(R (R Z2752 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z113,(R Z4025 u112 112),Z113,Z113⟩,(R u82 Z1011 82),(R u98 Z1944 98),Z3399⟩,⟨⟨Z399,(R Z4102 u126 126),Z399,Z399⟩,Z1211,(R u98 Z2161 98),Z3637⟩,⟨Z633,(R Z1418 u60 60),Z2541,Z3849⟩,⟨Z795,(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,(R (R Z2008 u111 111) u119 119),Z3462⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,Z1268,(R u124 (R u107 Z2259 107) 124),Z3688⟩,⟨(R Z666 u69 69),(R (R Z1495 u95 95) u125 125),(R Z2617 u55 55),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2965,Z3967⟩⟩,⟨⟨⟨Z308,(R Z4061 u120 120),Z308,Z308⟩,(R u82 Z1109 82),Z2044,Z3521⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨Z719,Z1532,(R u124 Z2682 124),(R Z3914 u120 120)⟩,⟨Z917,(R u98 Z1839 98),(R u124 Z3113 124),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u34 Z1911 34),Z3335⟩,⟨⟨(R Z348 u69 69),Z4088,(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3604⟩,⟨(R Z615 u75 75),(R (R Z1388 u75 75) u95 95),Z2453,Z3813⟩,⟨Z781,(R u34 Z1716 34),Z2757,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4029,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z1955,Z3424⟩,⟨⟨Z403,Z4107,Z403,Z403⟩,(R (R Z1234 u96 96) u120 120),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3644⟩,⟨Z643,(R u124 Z1436 124),(R u34 (R u18 Z2561 18) 34),Z3855⟩,⟨Z805,Z1753,(R u59 Z2914 59),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,Z2013,Z3467⟩,⟨⟨(R u65 Z449 65),(R Z4135 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨Z681,Z1500,Z2636,Z3900⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),(R u124 Z2994 124),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z315,(R Z4066 u96 96),Z315,Z315⟩,(R u82 Z1120 82),(R (R Z2063 u112 112) u120 120),Z3538⟩,⟨⟨Z513,(R Z4154 u120 120),Z513,Z513⟩,(R u82 Z1322 82),Z2332,Z3763⟩,⟨Z723,Z1620,Z2710,Z3919⟩,⟨Z935,Z1866,(R u124 Z3117 124),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4016 u126 126),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z3343⟩,⟨⟨Z356,Z4092,Z356,Z356⟩,Z1187,(R u98 Z2145 98),Z3616⟩,⟨Z620,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3827⟩,⟨Z786,(R u98 Z1730 98),Z2768,Z3941⟩⟩,⟨⟨⟨Z150,Z4034,Z150,Z150⟩,Z1039,(R (R Z1979 u47 47) u55 55),Z3445⟩,⟨⟨(R u1 Z411 1),Z4111,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2223,Z3661⟩,⟨Z650,Z1455,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R (R Z828 u96 96) u112 112),Z1778,(R u59 Z2926 59),Z3958⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4052,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1087 18),Z2019,Z3493⟩,⟨⟨Z462,(R (R Z4140 u112 112) u126 126),Z462,Z462⟩,Z1286,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z701,Z1504,(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),(R u63 (R u59 Z3031 59) 63),Z3976⟩⟩,⟨⟨⟨Z323,(R Z4072 u96 96),Z323,Z323⟩,Z1132,(R Z2088 u43 43),Z3543⟩,⟨⟨(R Z536 u43 43),Z4159,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1331 82),Z2341,Z3773⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z950,Z1877,(R (R Z3199 u61 61) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4020,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3378⟩,⟨⟨Z378,(R Z4096 u120 120),Z378,Z378⟩,Z1197,(R u98 Z2154 98),Z3620⟩,⟨Z628,Z1399,Z2525,Z3831⟩,⟨Z791,(R u98 Z1736 98),(R (R Z2801 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,Z1048,Z1991,Z3452⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,(R u124 (R u107 Z2252 107) 124),Z3680⟩,⟨Z657,(R (R Z1473 u31 31) u61 61),(R u59 Z2603 59),Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1790 107),(R (R Z2959 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4057,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1095 18),Z2028,Z3500⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨Z709,Z1513,Z2654,(R Z3909 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R u128 (R u124 Z3109 124) 128),Z3981⟩⟩,⟨⟨⟨Z334,(R Z4076 u96 96),Z334,Z334⟩,(R (R Z1154 u31 31) u55 55),Z2100,Z3572⟩,⟨⟨Z587,(R Z4166 u126 126),Z587,Z587⟩,(R u59 Z1345 59),Z2345,Z3794⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3927⟩,⟨Z960,Z1892,Z3318,(R Z4000 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
