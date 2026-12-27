import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 155655) (lf 16308920467) (lf 531481937547378758) (lf 155655)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 16309313715) (lf 7674566190327676371080)) (node (lf 102815008792731) (lf 113813212455051) (lf 8658067577) (lf 102815008792731)) (node (lf 15503532199) (lf 14832836821) (lf 119859250413626) (lf 15503532199))) (node (node (lf 84122371432583) (lf 12416508055) (lf 136905372803303) (lf 84122371432583)) (node (lf 86321931657363) (lf 1581121) (lf 1135041812513849524) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 3326259) (lf 6936696433977169445004)) (node (lf 3959775243) (lf 118211661586583) (lf 131955220676686) (lf 3959775243))) (node (node (lf 86321394720907) (lf 12416524441) (lf 8389533805) (lf 86321394720907)) (node (lf 10268893319) (lf 1745097) (lf 136904835801273) (lf 10268893319)) (node (lf 1318945) (lf 1712209) (lf 117657408552976) (lf 1318945)) (node (lf 15906218125) (lf 1794139) (lf 2031736) (lf 15906218125))) (node (node (lf 113809185431691) (lf 846779546229620890) (lf 132506990739664) (lf 113809185431691)) (node (lf 101715094446217) (lf 1035945575462789254) (lf 576529479565541436) (lf 101715094446217)) (node (lf 106113677893777) (lf 118211795902611) (lf 126454307012636) (lf 106113677893777)) (node (lf 132504104607889) (lf 1135028616763703500) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 4094107701) (lf 128108608643239) (lf 1204363)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 2007157) (lf 7674638256168252833928)) (node (lf 102814874558603) (lf 119860593516682) (lf 8658034753) (lf 102814874558603)) (node (lf 3288670247) (lf 14832803989) (lf 136351925076026) (lf 3288670247))) (node (node (lf 900812294652502150) (lf 12349489302) (lf 136904835915945) (lf 900812294652502150)) (node (lf 810733705035423890) (lf 4722659250934311682080) (lf 8121147479) (lf 810733705035423890)) (node (lf 8117414155484147122316) (lf 423382350740144198) (lf 3318163) (lf 8117414155484147122316)) (node (lf 12483649674) (lf 118211594469526) (lf 131955757547606) (lf 12483649674))) (node (node (lf 112710479093899) (lf 136901614280857) (lf 132507057627309) (lf 112710479093899)) (node (lf 118208171532435) (lf 56630687948871) (lf 1121530463204868280) (lf 118208171532435)) (node (lf 35736342749201) (lf 132505178595529) (lf 131951059927056) (lf 35736342749201)) (node (lf 34088081997838) (lf 423388398255423514) (lf 136354877866086) (lf 34088081997838))) (node (node (lf 113810124955787) (lf 35738222026781) (lf 1085497268139327664) (lf 113810124955787)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 16980549821) (lf 7969714099905612644488)) (node (lf 864779649745617040) (lf 133605092909203) (lf 105563719991326) (lf 864779649745617040)) (node (lf 1080969475564863632) (lf 6376087631) (lf 1080969475564863632) (lf 1080969475564863632)))) (node (node (node (lf 11208302727) (lf 12685090997) (lf 127558852821158) (lf 11208302727)) (node (lf 14161191059) (lf 9298023808194401697964) (lf 13724936103172250435636) (lf 14161191059)) (node (lf 102815008776331) (lf 14027432139) (lf 3293443) (lf 102815008776331)) (node (lf 12416524455) (lf 4353854988144777773126) (lf 119859653066816) (lf 12416524455))) (node (node (lf 13624254603) (lf 1515577) (lf 1117020816129196200) (lf 13624254603)) (node (lf 954862087519273109) (lf 106115288670369) (lf 2039929) (lf 954862087519273109)) (node (lf 88521357615247) (lf 114912858300615) (lf 3342709) (lf 88521357615247)) (node (lf 4094009357) (lf 119311441764505) (lf 1785946) (lf 4094009357))) (node (node (lf 918820095555379338) (lf 1531963) (lf 70926084153393) (lf 918820095555379338)) (node (lf 14429708439) (lf 127008023060679) (lf 2072763) (lf 14429708439)) (node (lf 88521357631641) (lf 132505178546321) (lf 1245208) (lf 88521357631641)) (node (lf 7583834161) (lf 990912328639266970) (lf 138554572243056) (lf 7583834161))) (node (node (lf 927828394254614662) (lf 68723839311901) (lf 531488535422451762) (lf 927828394254614662)) (node (lf 1269787) (lf 15638077641) (lf 1139544861982818492) (lf 1269787)) (node (lf 1482921) (lf 1089988771796639890) (lf 1294366) (lf 1482921)) (node (lf 63225878437907) (lf 6375989279) (lf 63225878437907) (lf 63225878437907)))) (node (node (node (lf 11208417415) (lf 16443154581) (lf 1908841) (lf 11208417415)) (node (lf 12013756563) (lf 4362592287) (lf 139104933028053) (lf 12013756563)) (node (lf 8043618172539944263818) (lf 14832771277) (lf 3326245) (lf 8043618172539944263818)) (node (lf 15637881001) (lf 4353854987594686316566) (lf 133053792796736) (lf 15637881001))) (node (node (lf 11476885643) (lf 16711622837) (lf 7248560170) (lf 11476885643)) (node (lf 10268893331) (lf 106115489988768) (lf 4722911483302723125304) (lf 10268893331)) (node (lf 87971601793174) (lf 936862535504150670) (lf 86871082516496) (lf 87971601793174)) (node (lf 11879686285) (lf 136903762026649) (lf 138553095848026) (lf 11879686285))) (node (node (lf 43432789811215) (lf 279255615845777434) (lf 576522881690370096) (lf 43432789811215)) (node (lf 101715094462613) (lf 127007486173319) (lf 138554707230906) (lf 101715094462613)) (node (lf 106113677910169) (lf 63228026216531) (lf 105563585773596) (lf 106113677910169)) (node (lf 132503030833297) (lf 121510733455517) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 97316510998665) (lf 139101174472891) (lf 16443662515) (lf 97316510998665)) (node (lf 50031738724379) (lf 1663051) (lf 974943) (lf 50031738724379)) (node (lf 6912548903) (lf 14564368595) (lf 136350046027806) (lf 6912548903)) (node (lf 16308936883) (lf 1982691) (lf 16308936883) (lf 16308936883))))) (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 531481937547378726) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 106115557138589) (lf 16309182643) (lf 7674638247921714299016)) (node (lf 120407194837147) (lf 120410282221707) (lf 8658067569) (lf 120407194837147)) (node (lf 15503515783) (lf 16443449557) (lf 1523770) (lf 15503515783))) (node (node (lf 92919001391241) (lf 12013854871) (lf 132506789404873) (lf 92919001391241)) (node (lf 117108257235091) (lf 35737953509409) (lf 1135043461982617780) (lf 117108257235091)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 3350935) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 118761685926086) (lf 138552290541646) (lf 102815948431499))) (node (node (lf 95117487743115) (lf 16711622825) (lf 13429788193594314162220) (lf 95117487743115)) (node (lf 118207768879239) (lf 1745101) (lf 136905574121688) (lf 118207768879239)) (node (lf 18144022470673) (lf 62127843434513) (lf 119856431841296) (lf 18144022470673)) (node (lf 8707709976289488486540) (lf 423388948615282762) (lf 2064508) (lf 8707709976289488486540))) (node (node (lf 87420906365063) (lf 1548349) (lf 132506990739632) (lf 87420906365063)) (node (lf 119307280490633) (lf 1646665) (lf 576529479028670524) (lf 119307280490633)) (node (lf 106113677861009) (lf 133605361361107) (lf 136349911810076) (lf 106113677861009)) (node (lf 864788446778294416) (lf 1135028616763703452) (lf 864788446778294416) (lf 864788446778294416)))) (node (node (node (lf 9799024774) (lf 12416622771) (lf 128108608413863) (lf 9799024774)) (node (lf 10134659219) (lf 139101174472861) (lf 68727597867123) (lf 10134659219)) (node (lf 120407060603019) (lf 1679437) (lf 8657969217) (lf 120407060603019)) (node (lf 3825541159) (lf 16443416725) (lf 138550948364346) (lf 3825541159))) (node (node (lf 1138699) (lf 101167016493206) (lf 136905372803273) (lf 1138699)) (node (lf 954848893111279762) (lf 4722659250934043246624) (lf 7986896999) (lf 954848893111279762)) (node (lf 8117414157133615890572) (lf 423382350740144142) (lf 3342697) (lf 8117414157133615890572)) (node (lf 1417261) (lf 1777753) (lf 133055269191766) (lf 1417261))) (node (node (lf 95118293082253) (lf 136902151184553) (lf 131957301805228) (lf 95118293082253)) (node (lf 14429642899) (lf 56630151012359) (lf 136904768684216) (lf 14429642899)) (node (lf 35736342732825) (lf 114912858284177) (lf 133050571571216) (lf 35736342732825)) (node (lf 34087679344654) (lf 14832853203) (lf 138553901154406) (lf 34087679344654))) (node (node (lf 113810124955783) (lf 68723839311931) (lf 1990771) (lf 113810124955783)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 16980484317) (lf 7969822190145161576596)) (node (lf 864779649611399312) (lf 133605361344659) (lf 113260301500446) (lf 864779649611399312)) (node (lf 1080969475564830864) (lf 6376087583) (lf 1080969475564830864) (lf 1080969475564830864)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 1044962122311188646) (lf 10134610055)) (node (lf 10403111059) (lf 9298010295745849426076) (lf 139104933028083) (lf 10403111059)) (node (lf 120407194820747) (lf 14832738507) (lf 3350935) (lf 120407194820747)) (node (lf 15637749927) (lf 3468384250458863616022) (lf 1572928) (lf 15637749927))) (node (node (lf 10403045515) (lf 66524816023577) (lf 1117024664621220008) (lf 10403045515)) (node (lf 1237015) (lf 869298094524989600) (lf 66528440295481) (lf 1237015)) (node (lf 88521357582479) (lf 114912858267791) (lf 3187075) (lf 88521357582479)) (node (lf 11879686315) (lf 136903762043081) (lf 126458467762266) (lf 11879686315))) (node (node (lf 918828892453732493) (lf 279256166205636650) (lf 576522881959002192) (lf 918828892453732493)) (node (lf 14429642887) (lf 118210990497927) (lf 1990875) (lf 14429642887)) (node (lf 88521357631633) (lf 941365585509941392) (lf 131951596797976) (lf 88521357631633)) (node (lf 7583703057) (lf 1810525) (lf 136355683172466) (lf 7583703057))) (node (node (lf 2951695242168969052172) (lf 106115557187765) (lf 531487984525656114) (lf 2951695242168969052172)) (node (lf 32437673631771) (lf 15638143177) (lf 1056887) (lf 32437673631771)) (node (lf 1482925) (lf 1089990970819895442) (lf 126454441230366) (lf 1482925)) (node (lf 1378164161628233746) (lf 1859683) (lf 1378164161628233746) (lf 1378164161628233746)))) (node (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 66528037642343) (lf 13355901063)) (node (lf 14161240211) (lf 516155) (lf 139104933028021) (lf 14161240211)) (node (lf 8043618171440365453450) (lf 15906513101) (lf 3162407) (lf 8043618171440365453450)) (node (lf 8560118009301034123400) (lf 119311441748167) (lf 136352327729216) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 12953526441) (lf 7248363562) (lf 13624369291)) (node (lf 118207768879251) (lf 106115221553312) (lf 136905641238745) (lf 118207768879251)) (node (lf 87971601793166) (lf 114363102478478) (lf 102264245534736) (lf 87971601793166)) (node (lf 15906250925) (lf 136903761928345) (lf 1884262) (lf 15906250925))) (node (node (lf 5301739535) (lf 12685107379) (lf 132507057856721) (lf 5301739535)) (node (lf 119307817394327) (lf 127008023044231) (lf 2072701) (lf 119307817394327)) (node (lf 106113677910161) (lf 63228026183699) (lf 117658213859356) (lf 106113677910161)) (node (lf 106114751733905) (lf 121510733389981) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114910844559497) (lf 103916399665309) (lf 134706483716275) (lf 114910844559497)) (node (lf 50031738740763) (lf 6107553867) (lf 974911) (lf 50031738740763)) (node (lf 6912532487) (lf 14832804051) (lf 138549069316126) (lf 6912532487)) (node (lf 102816485367955) (lf 1892455) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1138823) (lf 4094074931) (lf 531481937547149350) (lf 1138823)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 133605898215603) (lf 7674638256168252850316)) (node (lf 102814874558611) (lf 120410416439435) (lf 8658067521) (lf 102814874558611)) (node (lf 126455112851590) (lf 14564368533) (lf 126456320278586) (lf 126455112851590))) (node (node (lf 110511187435657) (lf 101167016493206) (lf 132506789404841) (lf 110511187435657)) (node (lf 99516339658901) (lf 4722659250934311747632) (lf 8121147507) (lf 99516339658901)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 3178821) (lf 8117414157133615939732)) (node (lf 12483657899) (lf 118761685926038) (lf 1753174) (lf 12483657899))) (node (node (lf 112709673787531) (lf 16711622809) (lf 139104396091597) (lf 112709673787531)) (node (lf 14429659287) (lf 14228750536) (lf 136905574121656) (lf 14429659287)) (node (lf 35736342749213) (lf 132505178595533) (lf 1179664) (lf 35736342749213)) (node (lf 34088082030630) (lf 423388948615282714) (lf 131956831289446) (lf 34088082030630))) (node (node (lf 113809185431687) (lf 35738222026805) (lf 132506990543024) (lf 113809185431687)) (node (lf 119309428072601) (lf 7047094345) (lf 16980549869) (lf 119309428072601)) (node (lf 725166411895472272) (lf 133605361377491) (lf 138548935098396) (lf 725166411895472272)) (node (lf 1080969475564863656) (lf 1135028616763637916) (lf 1080969475564863656) (lf 1080969475564863656)))) (node (node (node (lf 2617368583) (lf 12685058227) (lf 127008828350631) (lf 2617368583)) (node (lf 10403094675) (lf 139100905971869) (lf 68727329415221) (lf 10403094675)) (node (lf 102815008776339) (lf 6241755211) (lf 3162371) (lf 102815008776339)) (node (lf 7046897705) (lf 9003002018649834406036) (lf 113262583201856) (lf 7046897705))) (node (node (lf 9597722763) (lf 12349390998) (lf 136905372803241) (lf 9597722763)) (node (lf 954862087250813074) (lf 106115557171377) (lf 7986896983) (lf 954862087250813074)) (node (lf 1302559) (lf 423382350740111374) (lf 3178861) (lf 1302559)) (node (lf 3288703019) (lf 66526426882073) (lf 136353804124246) (lf 3288703019))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 138554371571884) (lf 112710479126669)) (node (lf 10671546503) (lf 118211393167559) (lf 2072819) (lf 10671546503)) (node (lf 35736342732817) (lf 132505178595473) (lf 136349106503696) (lf 35736342732817)) (node (lf 1450033) (lf 14698569931) (lf 133057014022256) (lf 1450033))) (node (node (lf 711647915559436422) (lf 68723570860061) (lf 64329148555315) (lf 711647915559436422)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 16980484285) (lf 7969822186296669536392)) (node (lf 160532187676712) (lf 1089990970954121427) (lf 117658348077086) (lf 160532187676712)) (node (lf 1466419) (lf 6376054863) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 127558852591782) (lf 11208351879)) (node (lf 12013723795) (lf 4362592315) (lf 136905641320661) (lf 12013723795)) (node (lf 120409073901723) (lf 15906480331) (lf 3178789) (lf 120409073901723)) (node (lf 12416589993) (lf 4353854988144777773078) (lf 126456722931776) (lf 12416589993))) (node (node (lf 11476787339) (lf 12953526453) (lf 7315677259) (lf 11476787339)) (node (lf 47830433718291) (lf 106115490054320) (lf 4722911483303528562776) (lf 47830433718291)) (node (lf 87421577519247) (lf 113813078204559) (lf 3219847) (lf 87421577519247)) (node (lf 15906218155) (lf 119311441666201) (lf 131956025983066) (lf 15906218155))) (node (node (lf 1171471) (lf 279256166205636634) (lf 576522881959002160) (lf 1171471)) (node (lf 7895918115861830975622) (lf 127008023109831) (lf 1990843) (lf 7895918115861830975622)) (node (lf 106113677910173) (lf 1080978823225868432) (lf 86871887822876) (lf 106113677910173)) (node (lf 106114751766673) (lf 68725718605853) (lf 138554706460786) (lf 106114751766673))) (node (node (lf 97316511015053) (lf 106115557187757) (lf 16443662563) (lf 97316511015053)) (node (lf 50029859676187) (lf 14564270217) (lf 1056863) (lf 50029859676187)) (node (lf 12081004712) (lf 1089990970954113170) (lf 131951999451166) (lf 12081004712)) (node (lf 12550840499) (lf 7718363235) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13356032135) (lf 12416606375) (lf 66527500755017) (lf 13356032135)) (node (lf 14161436819) (lf 4228341791) (lf 136905641074869) (lf 14161436819)) (node (lf 8043618172539877081226) (lf 14027432077) (lf 3211559) (lf 8043618172539877081226)) (node (lf 3959791659) (lf 119311441748119) (lf 138551351017536) (lf 3959791659))) (node (node (lf 13624500363) (lf 12953526425) (lf 6577274922) (lf 13624500363)) (node (lf 10671562903) (lf 178126521466952) (lf 136905641238713) (lf 10671562903)) (node (lf 87971601760398) (lf 114363102445710) (lf 105562780467216) (lf 87971601760398)) (node (lf 12684992653) (lf 977398781112287384) (lf 1966192) (lf 12684992653))) (node (node (lf 5301854223) (lf 12550824107) (lf 132507057856689) (lf 5301854223)) (node (lf 101715094462601) (lf 963883583378350214) (lf 576529479565672540) (lf 101715094462601)) (node (lf 88521223381137) (lf 120410953392339) (lf 119857237147676) (lf 88521223381137)) (node (lf 132504104607913) (lf 139103053717661) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 114910844690577) (lf 103916399599773) (lf 134706483585203) (lf 114910844690577)) (node (lf 87421711769747) (lf 12175256455500821782538) (lf 778303) (lf 87421711769747)) (node (lf 1324114368224616454) (lf 16443416787) (lf 105565599039546) (lf 1324114368224616454)) (node (lf 12550824083) (lf 65427989127239) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 531481387455791142) (lf 1204359)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 1099011914909499570) (lf 7674638256168252850312)) (node (lf 120407060603027) (lf 119860459298954) (lf 8658034801) (lf 120407060603027)) (node (lf 1384489) (lf 16443482325) (lf 131953878499386) (lf 1384489))) (node (node (lf 900812294115631238) (lf 12349489318) (lf 136904835915977) (lf 900812294115631238)) (node (lf 117108525703317) (lf 4722659250934311747616) (lf 8121147495) (lf 117108525703317)) (node (lf 8117414157133615939724) (lf 1695823) (lf 3162443) (lf 8117414157133615939724)) (node (lf 11544125578) (lf 118761685827734) (lf 126458199326806) (lf 11544125578))) (node (node (lf 95118293049483) (lf 106115288703129) (lf 139104396091565) (lf 95118293049483)) (node (lf 10671546515) (lf 1630279) (lf 136905573990584) (lf 10671546515)) (node (lf 35736342749209) (lf 114912858316945) (lf 126453501706256) (lf 35736342749209)) (node (lf 34088082030606) (lf 423388948615217178) (lf 133056342933606) (lf 34088082030606))) (node (node (lf 113810124972175) (lf 35738222026797) (lf 132506722107568) (lf 113810124972175)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 16980549853) (lf 6789122479188201341064)) (node (lf 864779649745649808) (lf 120410953375891) (lf 102265185058846) (lf 864779649745649808)) (node (lf 1080961228892078224) (lf 6376087639) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 127558852821190) (lf 4764917767)) (node (lf 12013707411) (lf 139100905906333) (lf 13724918087124272185396) (lf 12013707411)) (node (lf 120407194820755) (lf 7315628109) (lf 3187075) (lf 120407194820755)) (node (lf 11879653543) (lf 1761367) (lf 117660629778496) (lf 11879653543))) (node (node (lf 10403029131) (lf 11946737814) (lf 1080992019110232232) (lf 10403029131)) (node (lf 954862087519248530) (lf 106115557171361) (lf 7986798679) (lf 954862087519248530)) (node (lf 88521357615255) (lf 423381800648753166) (lf 3309941) (lf 88521357615255)) (node (lf 4094042157) (lf 136903762043093) (lf 138552827412566) (lf 4094042157))) (node (node (lf 112711552966797) (lf 9150449853405299277976) (lf 1974385) (lf 112711552966797)) (node (lf 118208171532423) (lf 127007486189767) (lf 2072795) (lf 118208171532423)) (node (lf 35736342700049) (lf 132505178579089) (lf 138548129792016) (lf 35736342700049)) (node (lf 4362477585) (lf 14698569883) (lf 136355548954736) (lf 4362477585))) (node (node (lf 927820697673220230) (lf 68723839311917) (lf 531488535422451794) (lf 927820697673220230)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 16980353213) (lf 7969822190145161576584)) (node (lf 1417385) (lf 981902380739747986) (lf 119857371365406) (lf 1417385)) (node (lf 63225878454323) (lf 6376054815) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 127008761233574) (lf 13355835527)) (node (lf 14161207443) (lf 532543) (lf 136905641320629) (lf 14161207443)) (node (lf 8043618172539944263826) (lf 13758980237) (lf 3195173) (lf 8043618172539944263826)) (node (lf 15637815465) (lf 4353854988144777674774) (lf 131954281152576) (lf 15637815465))) (node (node (lf 13624270987) (lf 12416622745) (lf 7248560202) (lf 13624270987)) (node (lf 47830836387863) (lf 106115490054304) (lf 4722911483303528431672) (lf 47830836387863)) (node (lf 720663361889681550) (lf 114363102478534) (lf 85771570872336) (lf 720663361889681550)) (node (lf 12685025453) (lf 136903762043033) (lf 136354072559706) (lf 12685025453))) (node (node (lf 2080514063) (lf 279256166205571098) (lf 576522881958805552) (lf 2080514063)) (node (lf 84122774184073) (lf 118211393151111) (lf 1794235) (lf 84122774184073)) (node (lf 88521357598865) (lf 1728595) (lf 102265050841116) (lf 88521357598865)) (node (lf 132504104607917) (lf 68725718556701) (lf 138555109113976) (lf 132504104607917))) (node (node (lf 97317584773263) (lf 106115557187741) (lf 16443662547) (lf 97317584773263)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 1056831) (lf 32437539397651)) (node (lf 1368103) (lf 1744981) (lf 133051511095326) (lf 1368103)) (node (lf 12148170899) (lf 1884387) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 7305658333200028598407) (lf 12416606359) (lf 13282196222757367775272) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 516127) (lf 1117027414004367540) (lf 7748434236364146507923)) (node (lf 121506840682651) (lf 15906611405) (lf 3162419) (lf 121506840682651)) (node (lf 483371) (lf 119311441649815) (lf 1687630) (lf 483371))) (node (node (lf 7453250302387237781643) (lf 16711688377) (lf 1941613) (lf 7453250302387237781643)) (node (lf 118208171548823) (lf 1679561) (lf 136905641107641) (lf 118208171548823)) (node (lf 87421510402190) (lf 113813011087502) (lf 113259361976336) (lf 87421510402190)) (node (lf 15906349229) (lf 1117012018828214424) (lf 1982578) (lf 15906349229))) (node (node (lf 87420906365067) (lf 12550824091) (lf 132506789224625) (lf 87420906365067)) (node (lf 119307817394325) (lf 1035941177416278150) (lf 576529479565672508) (lf 119307817394325)) (node (lf 106113677893785) (lf 133605092925651) (lf 1277980) (lf 106113677893785)) (node (lf 132503030800529) (lf 139103053652125) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 139100906021037) (lf 16309313747) (lf 6493974569610265067656)) (node (lf 87421711769739) (lf 120410416455883) (lf 70376663793726) (lf 87421711769739)) (node (lf 11342766215) (lf 14295916693) (lf 113262180548666) (lf 11342766215)) (node (lf 16308986035) (lf 65427989127207) (lf 16308986035) (lf 16308986035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14f22ecc1d30a89 0xb122edc1d303a2 0x15c0e345dd85de 0x17860e782aa8bbf) (w 0xb122f1c2ef077d 0x8c411445e5876a 0x17a60c984328bcf 0x17722f5c0130679)) (q (w 0x17be19e85ed8622 0x17c61a3834b0589 0xaaa2f9c3010589 0x30c1d345f583a2) (w 0x129c25485a68bef 0x172425785ac8bf3 0xf9c2d845f98bf2 0x7ac0e145fb8b4a))) (q (q (w 0x17f601a8061005a 0x5d22f7c5ef067d 0xfac2b845fd8bfa 0x67c0e345ff8b62) (w 0x180e0a485448c03 0x7cc28a85330a3d 0x34409f451f82da 0xbac20584308c0b)) (q (w 0x182613582a48c0f 0xe9a251c2150945 0xb12305c2e705de 0x57c2c9460d868a) (w 0x184621084628c1f 0xaa2309c3b70995 0x2f409c46158532 0x186614a82a88c2f)))) (q (q (q (w 0x2a30dc1dd0575 0x170a30ec1070216 0x3fc005461f8a0a 0x188e16a83368c43) (w 0x167a2f2c3b10bc9 0x1692312c00b00d2 0xc1401f462787da 0x45a314c59f0016)) (q (w 0x2a08bc1190012 0x18ae08781198226 0x18b62d784a90bad 0x1702317c3b7098d) (w 0x4ea318c5a50952 0x18d6088863380d2 0x146215ec5250579 0x131a289c16d0a26))) (q (q (w 0xfbc2b845198926 0x166c25285988a4b 0x163c25685988c6f 0x18e625685be8b33) (w 0x43c09c463b8b4a 0x18fe16a833c8c7b 0x130a320c3590789 0x10842d346438926)) (q (w 0x14042e046458b52 0x192628385c08c8f 0x192e2c985090b81 0xae2326c0bb01d9) (w 0x1946144864f83ae 0xcdc329c03700d9 0x9a42b24655867a 0x9a42b0465784d6))))) (q (q (q (q (w 0xa5c2b446598b0a 0xa64155465b853e 0x149629285a48cbb 0x16fa32fc3f50aed) (w 0x3d42d8466187ea 0xa7c0e446638abe 0xf7c14781288ccb 0x19a61b083a48ccf)) (q (w 0xbc4218466b8762 0x80a336c46508c6 0x16aa337c20f08f2 0x16f2338c4af0956) (w 0xbcc23346498c92 0xc441aa467385de 0xcf419f82ef0ceb 0x170c1ea85b08cef))) (q (q (w 0xb0c1aa46798abe 0x122c25b467b8582 0x19fe16c833c8cfb 0x1a06136819f04ad) (w 0x45408185830abe 0x4e2341c4fd01e2 0x78a342c0bf02a2 0x110426e4687832a)) (q (w 0xbde0cc82f68d13 0x16c2345c19f0395 0x1432346c59f07d2 0x5b400185150a66) (w 0x1a4603586248d1f 0x71a349c1cd0391 0x138234ac4fd039e 0x1434001469784da)))) (q (q (q (w 0xb9c170450d8a1e 0x1a6624584e08a1f 0xcf2271c44109c5 0x122426f469b8036) (w 0xcfc287833a8d3b 0x1a7e0a082a68a1f 0xad2350c3f50879 0x67c2c446a38526)) (q (w 0x1a9e1a482c48d4b 0x157a354c06b0279 0xfc42b846ab8d2e 0x17640e346ad8b3e) (w 0x167a358c5bd0d5f 0x13f435746b38c4e 0x1ad61c1849e8d5f 0xad235bc43f086d))) (q (q (w 0xc9c34846b98476 0x118235ec68d0d77 0x14cc29346b78d6e 0x7440e785488a4f) (w 0x1b060cf81c48d7f 0x2c2361c19f0879 0x1b1604f8213070a 0xcf2363c2cd074d)) (q (w 0x110422b46c9802a 0x6140c882288d97 0x1b3e16a833e8d9b 0xea2368c26d0ab1) (w 0xb12369c019003a 0x182c1d286d58702 0x7419c46d78632 0xb3419b4339802a)))))) (q (q (q (q (q (w 0x43e087813e8db3 0x118423281970861 0x1b76118822c8db7 0x8ba36fc2d70751) (w 0x10fc26e46e183da 0x1b961bd82c48dc7 0x130c26582150941 0x7ac0b781e88dcf)) (q (w 0x7ae02d81c683d3 0x10ba374c41b08a9 0x1bae26184c70332 0x8ba229c44108a5) (w 0x1bb604c86cd8d9a 0x1bbe15d82110571 0x8ba378c05f0275 0x6dc15b46f383fe))) (q (q (w 0xba416e46f58576 0xf8c16183e48def 0xf9601d833e87c7 0x18622fbc5e50bed) (w 0x66426346f984d2 0x7dc11446fb8986 0x1bfe25284fe8dfb 0x1c0617882e70829)) (q (w 0x1132381c0f304ad 0x142c27f4705863e 0xe841cf838c8e0f 0x1c2e0ee84628e13) (w 0xada386c42108cd 0x3ec1e3470f82be 0x11840dd87048e23 0xbec21e470588ce)))) (q (q (q (w 0x1c5616a83a88e27 0x1c5e01d80330675 0x1c660c084250821 0x61238dc4190801) (w 0x1a409f471d831e 0x1c8622d84c28e3f 0xe92391c2c90651 0xcda392c3a30036)) (q (w 0x131a393c33b002e 0x77415a4729848a 0x1c9416f83a28e57 0xcdc39382e08e5b) (w 0x8a400c81848e5f 0x2dc1cb4731844e 0xe5e1648390816f 0x89a399c1950459))) (q (q (w 0x25c11447358476 0x10440c884ca8e6f 0x60420847398852 0x7416e473b8852) (w 0x105a39ec40f0822 0x17a420b473f85b2 0x3ec12b45e9881e 0x1d0e21084c28e83)) (q (w 0x9623a2c0f10789 0x64c217425981f6 0x132a3a4c4cb0e8f 0x3141df474b8e36) (w 0x12d23a6c3a30752 0x12d620d84a70a0e 0x131a3a7c0590659 0x1c6c26147518772))))) (q (q (q (q (w 0x1d5616484008ea7 0xe8a3abc0f9078d 0x1084230475985aa 0x1d7611f84c68eb7) (w 0x19aa35ec6bd0bfd 0x13c333466b8176 0xa5614a86088ccf 0x1d3a14ec29d0e05)) (q (w 0x1444001460987e2 0x144628a816c8007 0x146a0b6c51702d9 0x14d40b645158a66) (w 0xe294800282db 0x181a28bc5230a41 0x141414a451b8326 0x148614d8680852b))) (q (q (w 0x1902291c3eb0e21 0xbec391452987ce 0x5bc21884668a67 0x1192218c44d0376) (w 0x25c3664535863e 0x9ac30c4607800e 0x1a0601b83068c83 0x1132381c33d066e)) (q (w 0x1c4623084670376 0xae2391c4950e85 0x25c1b7474f850e 0x1d860c1822c8ebf) (w 0x8a23b1c0070235 0x1c123b2c201018e 0x7b42f347678842 0x1da60c782268bcf)))) (q (q (q (w 0x13723b5c2db0751 0x10d61e1846f086a 0xdc00282e10679 0x1dbe39783070edb) (w 0x4f21cbc359072d 0xfd421b477180c6 0xaaa3bac43f0ee7 0x110426f47778462)) (q (w 0x1dee066813c8ef3 0x1a5a194c2fb0651 0x6dc0f3469787aa 0xae23bec2bb056e) (w 0x132a3bfc1d704ea 0xf541e24781847e 0x27430343c581ea 0x1c3a3c1c3730c0f))) (q (q (w 0x234056470f847a 0xea23c2c12b024e 0xbec3b94787802e 0x1e2e05f83a48f13) (w 0x1e361ee83df0589 0xe9c1d1809706e5 0xb44211840e8f1f 0x1e4e168840e8f23)) (q (w 0x1e5623282f108c5 0x1daa3cbc0c5074d 0xc3421b479981a6 0x144c295430d861e) (w 0x14ae24586888a27 0x10420cdc0230335 0xe9a3cdc41705d6 0x28404f479d85b6))))))) (q (q (q (q (q (q (w 0x1e8604c82288f3f 0x1e8e16082d10f1d 0x108e15f84230e21 0xcaa3d2c1ff044d) (w 0xf6416247a785f6 0x33c3ce47a987b6 0x1eb611f82b48f57 0x8bc116820b0405)) (q (w 0x1ebe06681830417 0x1ec616883b3074d 0xb123d9c3790bd9 0xebc16247b58856) (w 0x109c20747b78766 0x1e4e21387928f73 0x1eee20782e90e79 0x1ef61dd83b90589))) (q (q (w 0x1efe114820f0941 0x17723e0c3870dcd 0x1b9a2eec3810632 0x8b23e1c2c10856) (w 0x132c3e2c3a70816 0x8e426247c7818a 0x8e426347c98936 0x1f3610b84a08f97)) (q (w 0x3ba3e7c2430995 0x5c425047d18046 0x12ac1cb47d3885e 0x1f5624b87ca872f) (w 0x11a23ebc39d0451 0x108a3ecc44903b2 0x3043b047db85de 0x1f7613a82b48ec3)))) (q (q (q (w 0x10ba3efc1ff0e61 0xb5420747e1832e 0xe461ac83908fc7 0x1f9619b82e90e5d) (w 0x10023f3c3f9082d 0x17ac1d347e987ea 0x18419f45eb85ae 0x1fb61be82c48fd7)) (q (w 0x6123f7c2d50f2d 0x12423f8c42d0842 0x12462378473040e 0x1fce16082cd0f1d) (w 0x27a3fac0cb0e29 0x73422a40a38146 0x1fde26282b50832 0xada3fcc161056d))) (q (q (w 0xc4c36a47fb847e 0xda406583a48dab 0x1ffe18a84608ffb 0x20061a284210c46) (w 0x1c42353c3450d4d 0x200e16283490856 0xe9236cc3490db1 0x654233480586d2)) (q (w 0x188c340833c900f 0xec09d468185aa 0xb343814809867e 0x10c618a84309017) (w 0x1b6a3ffc7ff0e21 0xc4c37244318862 0x1b9621087e28db7 0xcd61d4833507a1))))) (q (q (q (q (w 0x105239fc1830e7d 0xdca406c18305b2 0x25c3ac480f86f2 0x1c52408c2d5074e) (w 0x131a409c09b0126 0xbcc2f448158442 0x9342654817881e 0xb3c3dc48198852)) (q (w 0x206e18a83368f73 0x1fba225c2c30895 0xd641ca47ef876e 0x207e0638138903b) (w 0x1c0a1c8c4ad0721 0x131a410c2bf05d2 0x3e429448238936 0xb1418f84608a53))) (q (q (w 0x209e210840e904b 0x1282001c0030a5d 0x20a6262852f8706 0x4f2415c2170989) (w 0x19c09e482d817a 0x6404b800a905f 0x20ce16b83a69063 0xb5c1d383790bdd)) (q (w 0x74415448358dbe 0x20e626983f8906f 0x1d7a41dc37906dd 0xc44183475f86f2) (w 0xa0c12382b6907b 0x1d3e0ea874e848f 0x4aa41fc283056d 0xe9a046c127011a)))) (q (q (q (w 0xaea420c13d002e 0x6dc232484382b6 0x2076256881c908b 0xf1a423c0f90a41) (w 0x67c21c484985f6 0xb5c032833c9097 0x213e0bb81c8909b 0x214606580d30015)) (q (w 0x14941d488538a4a 0x177401983d090ab 0x215e1828337067e 0xe8c2ff86ad10aa) (w 0x1f0426148558a4a 0x1b9c3e986ea8f83 0x216621f84388fa7 0x216e1d18831074d))) (q (q (w 0xb543ac885710a5 0x1ab429287150bfe 0x217e26985fe90bb 0x3c408385210abd) (w 0x135c2c184cf0b86 0xcc421848618bfe 0x10c443083d08863 0x170424584b50b7a)) (q (w 0xe941d587b70702 0x217c16185bf059a 0xb5c005885d0b76 0x170c29286ad10aa) (w 0x10c642985ff099e 0x12d61e983d90d55 0x198416384f90e95 0x215442e85bb10be)))))) (q (q (q (q (q (w 0x1de2355c525075e 0x1a523a5c26d09ea 0x75c2c9819f00ae 0x10fc231819502ea) (w 0x16f41a6854509be 0x1c5c2af826d0e96 0x122424e83d10216 0x217c27a84c30f82)) (q (w 0x133c35583af0b86 0x15c429286ad060a 0x13e438d84310bfe 0x16ec42f8661058e) (w 0x12d2355c85510ba 0x12d624585ff09ea 0xaf429382fd0d85 0xc9c27c8401083a))) (q (q (w 0xc3c2ff83c10d5a 0x157c13684e109be 0x122c25a83d10216 0x135c2c186ab0b82) (w 0xac18284cf0b86 0x17fc27a86610862 0x2154163885d0b76 0xddc42f85bf0d5a)) (q (w 0x1ea430e83d0857b 0xaf416282ff05ae 0x1ab42928855059a 0x3cc29042bd8bfe) (w 0xaf4187c55f05fb 0x133c2e184d70b06 0x170a15ec5710bfe 0x133c1a0841d8d96)))) (q (q (q (w 0xc1403083370bb2 0xaf41cd86ad09ea 0x1072218c5250bfe 0x17642ff84f5099e) (w 0xd041e68336883b 0x10c40058065083a 0xaf41cd83670d5a 0x1ab42f785250bfe)) (q (w 0x14941cd85ff06ba 0x198435b4431857a 0xb143c882f30b76 0xbe417f85ed07f2) (w 0xd7421885bd06ca 0xaf429286ad0bfe 0xcdc36c860c896b 0xe6c21885bd096a))) (q (q (w 0x149415e835d0d5a 0xd0420e44318bfe 0x1ab41a285bd068e 0x149415e835d058a) (w 0x212c2c1441d8bfe 0xc9433084d7087e 0xcec00585bb005a 0xb1420e85eb0c46)) (q (w 0xd941ae83670d5a 0x10c429285ff057a 0x160c0cf86ae86bb 0x16f402a834b09ae) (w 0xb3436c833f066e 0x17fc29286ad06ba 0xd741e682bc86bb 0x17fc15e83cb0bfe))))) (q (q (q (q (w 0x43e064810e857b 0xe9a1aec0d10579 0xb5c36f83cb901e 0x107604a800a879b) (w 0xe9a218c83d0679 0x46225ac33d0f66 0x43c09e813b019e 0x466359868d057a)) (q (w 0xb7a270c0c90c79 0xea41d2852585d2 0x1a3431582bc8a4f 0x183622f84c28bff) (w 0x2a31ec0691011 0x1aae06786618192 0x4f409c88130d79 0xb5415e863d0d56))) (q (q (w 0x1bb2355c5fb0d1a 0x4f409c86bd00d6 0x17ec34682bd01a2 0x34409e46ab8d56) (w 0x1abe0a686f88d5b 0xb5c36f8379074d 0x16f41a685448d6f 0x10f235ec1d1039e)) (q (w 0x1abc2af46c385f2 0x13d408a81030b06 0x1a4409d46f9857a 0x1a4615e8327103e) (w 0x18ac38dc06b0ef5 0x1a4635582bd0d22 0x135c3a5c19f0b05 0x1e4606881388ef7)))) (q (q (q (w 0xea23d9c2bd0d66 0x17fc09a8017079e 0x1aac35981190f66 0x4e208cc691057a) (w 0xb5420b41358192 0x1aae035800a8d23 0x5c40c882030451 0x164a0c8c20b030a)) (q (w 0xaf42ec81d102b6 0x4bc0c847b38232 0x1a3a404c2bd0232 0x170a0bcc17b02f2) (w 0x1b3c40484cd108e 0x4442d8855f0b06 0x18ac00580ff0076 0x204c376417b857a))) (q (q (w 0x46415e812f02f6 0x46415e812f106a 0x1bb60e9853a82f7 0x132c404c41908a9) (w 0x1b3c25a8714907b 0x75c3ee44b585aa 0x21560aa859290a7 0x181242ec2d50829)) (q (w 0x82a0bdc2bd02f6 0x1b4e26983cf0da6 0x17fa42fc05b0391 0x1a3409f81150da6) (w 0xaf408782bd02f6 0x94a087c17b0d1a 0x70401f417b833e 0xd7408741b5836a)))))))) (q (q (q (q (q (q (q (w 0x164c0aa855e821f 0x46415e826b04da 0xd7627e82528383 0xea41d280170a49) (w 0x64400a820a8a4b 0x164c36e85f48bff 0x105a369c4fd09ea 0x94a36ec015002e)) (q (w 0x46409984fd0dc2 0x1b862c181c1057a 0x67c37081770395 0x133c2e184d70b06) (w 0x1a34087805509fa 0x4cc0a086d28d1b 0x1b4e08782bd0232 0xaf408786bb0d19))) (q (q (w 0x8fc3d4816a8d77 0xb3411680e5077e 0xcd41d483a50702 0x464099813106ce) (w 0xaf4087868d00ce 0x21541f143358d76 0x46415e84db0d2a 0x8fc1df83a48dc3)) (q (w 0x4cc366822d013a 0x1aec087868d00d6 0x215608c82bd02b2 0x2740b580e50749) (w 0x4cc366822d10aa 0x1a3403580670232 0x218635d82bd021e 0x218e1b083810749)))) (q (q (q (w 0x1aec431878d10c1 0x46415e810f0266 0xafc305880a90c3 0x1b8443085c28c17) (w 0x182c033854500aa 0xaf408781330d1a 0x1b8619a819f0232 0x46409982010d99)) (q (w 0xaf4087868d00d6 0xabc42c84f09017 0x216608c80e502d6 0x16f40ca819908cd) (w 0x21640aa86d3049e 0x202c03387b70d6a 0xe9407281f70666 0x1a3403586cd013a))) (q (q (w 0x43c099822d0d76 0x5d2127c119057a 0xefc0b582430cce 0x39412782c310aa) (w 0x7dc047809d074a 0x19c09886cd045a 0xcd430586bb00d6 0xaf408781330d1a)) (q (w 0x27436640e58232 0x202c26c80e50752 0x1ac08c81330dc2 0x1aec15e810f0d1a) (w 0x39619a819f04a2 0x27c1c182190161 0x5540ac8201090e 0xda41d286950b26))))) (q (q (q (q (w 0x67c07283f50b7e 0x464099813100aa 0x19c2a283f70d76 0x16ec15e810f0d1a) (w 0xd1440d84648163 0x3960e681d30b7a 0x2c42c181fd0d99 0x1a3403581190266)) (q (w 0x2c635d82bd021e 0x3942de86730589 0x19c2a281cd03a6 0xe9c1d483790d1a) (w 0x46415e810f0266 0x105c23f83f881cb 0x4cc05882d50e2a 0xaf4087868d0232))) (q (q (w 0x1a3416a80e48163 0x5dc02a84fd0392 0x101a072c10f0162 0x16ec0bb84f907ea) (w 0xea416382010b7e 0x2c07286cd013a 0x4cc03580690162 0x43c3468119057a)) (q (w 0x334063800a8163 0x170a087c13f01cb 0x17ec1358131899e 0x9b4098424f8162) (w 0x93c2c981550abe 0x2c42fd8119057a 0x5043d98618849f 0xcd627a824f0232)))) (q (q (q (w 0x189c0d280530c51 0x1072203c0b10bf6 0x189e1168227019a 0x8fc2e083ad0cf9) (w 0x169427c84f50462 0xaf40ac85510162 0x13142e044f98232 0x137c20c84890916)) (q (w 0x11042c984f908aa 0x133c2df85c3066a 0x17ec27a824f09a6 0x160a127c7b30162) (w 0x2c42fd824f09ae 0xbac19e424f8b7a 0x160a19ac3490e22 0x133c2e184d70382))) (q (q (w 0x10420e0c0b10bf6 0xe0c1de46298842 0x10843dc84c50996 0x19f612780b10d66) (w 0xd742c1468d847e 0x2c42fd877b09ae 0x63c351435d8382 0x3340c2817102de)) (q (w 0x170c27c8229044e 0xaf408c8155099e 0x16fc26b835d03da 0x1a8e05885fb09a6) (w 0x16fc26784f90b85 0x13e605885fb09a6 0x101c0eb81b508c5 0xcec19f83450a36)))))) (q (q (q (q (q (w 0x334063800b060a 0x13e411482270266 0x170c359824f0d06 0xaf40ad8155099e) (w 0x135c1ae81ed0232 0x1a8c34680b10bf6 0xfe408c82bd02b2 0x6d605885fb09a6)) (q (w 0x132c05e83b90f7d 0xaf4210867d098a 0x17ec26784d3049e 0x15409f435d8162) (w 0x15140e786950df2 0x46415e8157017a 0x164c05885fb0ef6 0x7b41294157836a))) (q (q (w 0x135c2c184fd0452 0x2c42fd81c10ef6 0xcfc1a482e084a7 0x31c00583050676) (w 0xd741298133019a 0x1acc1278119057a 0x2c42fd84d307f2 0x13d434f81188163)) (q (w 0x13f40e081b50b26 0x8cc05885c08233 0x55c2a881190462 0xaa2058c1b50b26) (w 0xfd421c4119839e 0x6d6189830682af 0xb820e0c1c302e9 0xfd4238423385d2)))) (q (q (q (w 0x94e2158460849f 0xaf602d805d0a71 0xaf42b580570a7d 0xd761a18458857b) (w 0x101e2c6805d0ad1 0x118c233831b0899 0x93e245824e8873 0x2a27ac23d0b25)) (q (w 0xb7227cc10d0222 0x26440f42dd8f36 0xb242c745fb845e 0xbec197467d8b2a) (w 0x1a361bd836e8d07 0x160a27ac29709e9 0x1e6429244f989f2 0x1a7e1b2811a8d2b))) (q (q (w 0x4d2351c29b0b05 0xda429346b381fa 0x4d608681348d77 0x1f8a362c6c50749) (w 0x2a369c8110982 0x164a370c05f00c6 0x13541b946f9852e 0x1ece00b813e8ef7)) (q (w 0x10743dfc06f027d 0x1ece06787b29017 0x1be2362c0c90d89 0xde43bd481b847e) (w 0x5c42ac3a9074e 0x135c09a80cf027a 0x106425c85c090b3 0xe9429283ab0822))))) (q (q (q (q (w 0xfe411884fb09ee 0x167c34185b08a4b 0xde41d382c709fa 0x1a410e852506e6) (w 0x135413084d700aa 0x2c08881a30c0a 0xabc40d86a301a2 0x8d40ba45258df2)) (q (w 0x1be4430c23b0d07 0x182c1df45258a4a 0x1b1426b881106c2 0x32408681fd0d9a) (w 0x434064813f00de 0x1a8c27a85250012 0x1be40ad81551036 0x12de1d584b689eb))) (q (q (w 0x13dc08a87b3074e 0x16fc245823109f6 0x1a8c27a80cf09aa 0x14962e1881b0b82) (w 0xde41d387450f65 0x1c27e835706e6 0x12dc39244fd819e 0x14942d8867909fa)) (q (w 0x170c26a85bf0916 0x8c427d84f70b82 0x1be40aa881b0d46 0x12de35184d109ea) (w 0x1e4227ac6a310b2 0x4d427a800b0222 0x98225bc6a3096e 0x9cc15b44f5834e)))) (q (q (q (w 0x92e12582ba89fb 0x131426382f30e8d 0xe0c16087488a4b 0xd4a362c5250942) (w 0x19400547458586 0x94074474980c2 0x1ece13c82b48f23 0x1f3a40dc3e90dfd)) (q (w 0xd6423947cf885a 0x13c410884c490b3 0xd4416248638936 0x1e3c00382de86a3) (w 0x140c229486586e6 0x664179843288a7 0xec08e41998982 0x1f7611f87dc90cf))) (q (q (w 0x1cbc17083130e05 0x191e32385c290d3 0x13c230fc61f0b25 0x89a435c78d051e) (w 0x7442d486d847e 0x21be178843290b7 0xeb62e083ad0aa1 0x17ea438c23b0575)) (q (w 0x27410145fb818e 0x21d6107847d10e7 0x89a43bc3ad0b49 0xbac3964879841e) (w 0x25410142eb8746 0x5d243dc22d044e 0x21fe143887d8506 0x89a440c1d702e9))))))) (q (q (q (q (q (q (w 0xcd2441c87b04b6 0x10b421c4335857e 0xeac2658876910b 0x180e3018570910f) (w 0x222613680f304a9 0x164a3afc39d0ebd 0x57c12346038c06 0x91e282864082bf)) (q (w 0x1b2a282c34f0fb1 0xd2412946418a06 0x1a66280869884a7 0x2072271c50309c5) (w 0xfa429946cb87ce 0xf161f583c48a67 0x20821cbc3e9072d 0x1c3d743eb85de))) (q (q (w 0x1a5600986948f5f 0x1bfa3ecc16f1109 0xf9c1e445018a02 0x221614b81c69043) (w 0x17d205bc3ef016d 0x140c41e43ef852e 0xe461f38390907b 0x21521f3c3b30fe5)) (q (w 0x141c29547f389ae 0xfbe28583ee8a57 0x1d8a3c3c0130f0d 0x215609f8763800a) (w 0x222e11a82850569 0x1bf2446c2350569 0x1c0c246fd818e 0x834441888f8406)))) (q (q (q (w 0x224e16f83a69123 0x207a44ac0130459 0x604292489781fa 0x1e6c219489989d2) (w 0x1e8440f479b8822 0x144c20f489b818e 0x144e266887a883f 0x89244ec155107d)) (q (w 0xd0c2cf422583ee 0x7dc113489f8a8a 0x131410782289143 0xb7616e84169147) (w 0x16923d0c0c70f41 0x22962df85b10d96 0xc8e23083230e21 0x592453c2fb0875))) (q (q (w 0x75c3ee48a9869a 0x2404984f49157 0x22b614f857089eb 0x8a235cc1dd0d71) (w 0x8ec0ba48af818a 0x22ce0c988829163 0x1e9245ac3430c81 0x115245bc7df031e)) (q (w 0x1440e148b98882 0x22ee0fa817480a3 0x1f4a45ec37d0941 0x7419e47d3870e) (w 0x230613884e2917f 0x230e13d81f504c1 0x8a2462c10504c1 0x231e00c817f1176))))) (q (q (q (q (w 0x232624c8381098d 0x132a44ac0151129 0x1282178c2f105de 0x8a2250c1ff03ea) (w 0x24e0fe82610126 0x8a2465c1d30a71 0x6cc0d348cd8196 0xd401e833a834f)) (q (w 0x8b40c088ba919f 0x20a43c048d18452 0x132a469c42d1053 0x137a46ac4c50a5e) (w 0x235e22085030916 0x236611c824302e9 0xd7246dc0cd0015 0xd0c30484ff07fa))) (q (q (w 0x95e14d825686bb 0x22821fec45d0989 0x182600381750fe2 0x189c11680c102c9) (w 0x2376079855c9143 0x237e45682bd0391 0x22840bb8019027e 0x7840e68727112a)) (q (w 0x133c304811b0016 0x10ac3c686d508be 0x131c39581d7098a 0x134415a82b709e2) (w 0xef406881648c13 0x14004819101b6 0x10ac210878d0c12 0x13c446484c5098e)))) (q (q (q (w 0x78415b84d1099a 0xa6c3004609856a 0xad41fe86089143 0xff424d817487fb) (w 0xff615a81d70e56 0x5d20bdc29b02f5 0x18261fe82850512 0x1312395c0570cc9)) (q (w 0x18241fe842d09d2 0x182624984c487fb 0x10ea464c4ed08c5 0xbec2d848e1833e) (w 0x2372472c59f11c7 0xbec29148dd81f6 0xff611f83fc91cf 0x5d2028c1a900a1))) (q (q (w 0x118c27881d7042a 0x1442d41a98e16 0x3e407d8554842b 0x229e0cf88a690b7) (w 0x6a60d4844710c1 0x71a156c2ad1191 0x1c2c34148e98536 0x6a4275846303ae)) (q (w 0x232415a41a9855a 0xa1415b42ad8352 0x224644887308e17 0x1692464c05711d1) (w 0x2cc0688887103a 0x5640e28177045a 0xa1415b88c90ae2 0x15140ba829b033e)))))) (q (q (q (q (q (w 0x2c42df85b10b06 0x6a426684cf09a2 0x75c0f081dd039a 0x2c427f41a9855a) (w 0x20760cf88c8855b 0xcba464c34d08cd 0xa6c12a48eb87e2 0x128e1c184a284ab)) (q (w 0x23b625780d30b49 0x23be30f849b0c95 0x1992478c05d0b3d 0x73c32e48f380ba) (w 0x123c28b853091eb 0x9520f9c20703e6 0xb40e0420781e6 0x176c2cb41c1806a))) (q (q (w 0x1104425448f8d7e 0x14c6164832c8a2f 0x8b22b6c0570ad9 0x340be45db8182) (w 0x144428a81c5038e 0x1446032867e801b 0x1bc228ac6dd05b9 0xc1441848f781fe)) (q (w 0x23ee182833a91f3 0x9ac3a0c29b0e81 0x23fe0e6824691fb 0x1312480c29b09fd) (w 0xa6c15649038842 0x222614d8888920b 0x91a483c3850255 0xfcc425490983a2)))) (q (q (q (w 0x229e22088a69097 0x1194339831f0589 0x243622282c49217 0x185a485c3811215) (w 0x11243da490f82a2 0xd42224c46508ce 0x1ed62248351869e 0x1b12488c04b0109)) (q (w 0x1bfa489c525041e 0x12942d549158536 0x245e05c800a8b57 0x1f8248cc4cd07f1) (w 0x1f8628c860905e6 0x126c21782f3098d 0xeec265491b8f92 0x89a1ddc245084e))) (q (q (w 0x95a48ec20d0422 0x24860cf891f84d6 0x21ea3a0c19f0e81 0x2212491c1c902ee) (w 0x1084398492580b6 0x12b42e94927847e 0x73c44249298952 0x18560e786149257)) (q (w 0x24b60df81b70c21 0x16f21c3c3870941 0xbcc1de492f8a06 0x24c626384c50702) (w 0xd3421681df08cd 0x24d622384649267 0x249249bc2c70721 0x7442034925839e))))) (q (q (q (q (w 0x24e618c8352880f 0x16fa286c50d0a59 0x60443d452d8dfe 0x24f621084ca9277) (w 0x1cc2488c1d91221 0xd04044493f9176 0x14003811c9283 0x24461a689109287)) (q (w 0x219a4a2c04d0245 0x48a4a3c325011a 0x39a1ecc3d9014e 0x73c40e4949814a) (w 0x14640c9887a9297 0x253e00282de929b 0x2023e8c2410fa1 0x128426349518082))) (q (q (w 0x251e4a3812692a7 0x16ae49485ab0b59 0x16b61248497098d 0x171a494c4410b41) (w 0x169e33885a7095a 0x15ca338c2970551 0x48a2bcc579094e 0x240a0dec291037a)) (q (w 0x67c12c4955892e 0x255e0df846284b3 0xc92465c8cb0ae9 0x161a03cc07b00f2) (w 0x227c320407b833e 0x5c40b981e692b3 0x15ec320857492b7 0x1bb6376858692bb)))) (q (q (q (w 0x14fe2d081d30a7d 0x257e2b8805d0391 0xad24b0c8890abd 0x7540ba496383ae) (w 0x259e454846492cb 0x92e0ed81610495 0x63c0cb87a51051 0x186a3d2c23b02e2)) (q (w 0x247443d461b8476 0x49c1c480ac92d3 0x12741de43898242 0x5840ea82b292d7) (w 0x25b645684fe8567 0x2da3fcc28b0ff1 0x4c379496f8592 0xea400e852692e3))) (q (q (w 0x215c0054973845a 0x1c5416a87590196 0xac409547998f32 0x25d614380470386) (w 0x1d72159c2870565 0x11de23b84830fae 0x1f5e2628409090d 0x25de1d184bb081d)) (q (w 0x25dc1cf840b0f01 0x8a443687d708ea 0xe7c20b47d788ee 0x102c1d449778446) (w 0x1d742628977045a 0x11dc3eb848108f2 0x75c4ab82b488ef 0x58443e82b68faf))))))))) (q (q (q (q (q (q (q (q (w 0x205c1d342b38566 0x255e18c83e090fb 0x25de14380470251 0x17a23a7c1610e9d) (w 0x1c5416a860b08fe 0x25d401c897688ff 0x161425385888073 0x25d602180828c17)) (q (w 0x171a4bbc2c3077d 0x5d22e3c4a5094e 0x12ac2e949798e9e 0x25ee08583d08ba7) (w 0x20a22a6c4a50a99 0x17324bec23f1146 0x21f24bfc5d10a02 0x67c2c5487d85aa))) (q (q (w 0x1e8c47c86229303 0x205c2f4886f0eb2 0x17a63cd82d50fc6 0x82c2ff88bf0321) (w 0x82c00e81908f37 0x5c449d48bf8c0e 0x8fc455893e91f3 0x171c2e985c89277)) (q (w 0x17264bf85ce8b8f 0x174e11d817111a5 0x1734469c4ab0b89 0x1d641be878e8b9b) (w 0xb541d3493f85aa 0x260e1fc869092ff 0x95a4b1c28912c5 0xba41df4985833e)))) (q (q (q (w 0x1492174c3a50752 0x63c15a44938926 0x17ba4c3c2270e62 0x8fc23b498985aa) (w 0x774212843888ef 0xd943cc498b82de 0x26362e9893a8f33 0x1bde00d839f0ded)) (q (w 0x1fea23cc4790989 0x20a44be821701b6 0x263e21089030f02 0x25b24c8c6ff0ba9) (w 0x10843c049938b56 0x256c10b87ac932b 0x266614987ac932f 0x21ea4cdc01d0309))) (q (q (w 0x2402447c731111e 0x122c3bc499d894e 0x1f1e1db87c68ef3 0x10460c081970821) (w 0x11dc3ed84950779 0x202a23bc9951206 0x1e8610180090f42 0x202e1c1839f0779)) (q (w 0x240c41387db12fa 0x267e1fc89950842 0xaec39a84810821 0x18ca208c77d0302) (w 0x265c262463381fe 0x225400547359052 0x4e409e80ff1343 0x189a46dc76511b6))))) (q (q (q (q (w 0x1dc24d1c00b0306 0x1b8435649a5819a 0x269e03484b48d5b 0x2a4d4c4850825) (w 0x26ae019806f1026 0x193a4d6c29b0a01 0x3fc09c464f850e 0x4e44d5813c935f)) (q (w 0x267c4c649b181a2 0x214c468499f847e 0x26ce0ed896490a7 0xca21f6c3ed0a61) (w 0x54c47b432987d2 0x228e11c88a28a63 0x17d227ac09509e9 0x10b449345f58a16))) (q (q (w 0x1ba628386e891ef 0x174a2f0c2970bc1 0x52430a45d387fa 0x23d60a488f48c2b) (w 0x1d523e3c2450f8d 0xa5c1524755895e 0xfc61f884fe854b 0x20a225cc4a70971)) (q (w 0xfa44244829847e 0x27604e87369093 0x1ed212cc29b04b1 0xa7c1f8473783b2) (w 0xd761f4835c8f6b 0x8fc4cf898f1319 0x1d16160874487d3 0xad444a81dd0309)))) (q (q (q (w 0x8a412f825b027e 0x6e40f34927845a 0x9dc44b83890572 0x8f411a823b0202) (w 0x1e1c00b83ca931b 0x263e06382248797 0x19d619e8675067d 0x267e142895b1119)) (q (w 0x1c2a438c1db10e1 0x21cc4b9470b846a 0x226c4d048738452 0x34409c813d0066) (w 0x135c33c852a92e7 0x10d2295c5c10b86 0x135c2d8867906b2 0x170c2df848b0b4a))) (q (q (w 0xa6c28085c2886b 0x55421a89a18b06 0x10d631885c10b7e 0x1354480c9010b05) (w 0x10d63188435136b 0x18c44dbc4d11201 0x18c44b64435886a 0x74c45a4435886a)) (q (w 0x11042ec88089373 0x8fc1f485bd0e6a 0x10d40ad89010b86 0xfa64da89b712da) (w 0x16f427184d30cf1 0x5642af847704da 0x8fc26a858302aa 0x11dc35841598b86)))))) (q (q (q (q (q (w 0x8fc26a8583033e 0xc3a23bc54500ae 0x160c15084770c1e 0xa72187c5c309aa) (w 0xc3c0b0855f04da 0x67c2e181590ae2 0x16ec26684d50b06 0x13ec25684af0b7e)) (q (w 0x56621a85a507d2 0xada14ec4410dd1 0x16f42958277131a 0xfa644d89a2861f) (w 0xc3e2df8159061d 0x160c14d85ab0559 0x2a187c30f086b 0x4ec40f847780be))) (q (q (w 0x14c4005452b934a 0x1a5c2af88970c1f 0x14ac27c862b0b62 0x8d427e452b934a) (w 0x13f630d877f02ea 0x122c295830f1342 0x5642e085bf0b86 0x14ae4d686ec861f)) (q (w 0x264a2b2c0f90ac9 0x1e940ba430f861e 0x240434bc1b704e6 0xaec2d285bf095a) (w 0x56418787fb047e 0x5c40cb8828861f 0x85c47b84c48d63 0x10d2374c23f041a)))) (q (q (q (w 0x5d221ac30f09a2 0x186e385861b0ca2 0xa2443d818f02e9 0x8fc3fd82bb04f2) (w 0x564187870b086a 0xc3e318890082b3 0xc3a21ac8b50afd 0x2a0acc15909aa)) (q (w 0x8d415b430f83fa 0x170414e85c28aff 0x73414ec5bd0b76 0x56c2ec85bc8e6b) (w 0x16f43bc85c28eff 0x171c4b647798b7e 0x22b214ec29d0efe 0x9d445844b7896e))) (q (q (w 0xa7437782b90576 0x13fc35184d50e6a 0xa7425385ba853b 0x135c33c429d8b82) (w 0x13fe2df848b0d12 0x1a4443e81930bd1 0x13fc2e145e98fc6 0x9b43bc44ff8b7a)) (q (w 0x13fc2e1855f0b06 0xfc625283f089ff 0x15c2344c23b11f1 0xbf62af858305fa) (w 0x14e42b5834312b9 0x10d429d43439196 0x25643cc847e886b 0x3440ad877f0b7a))))) (q (q (q (q (w 0xa7427f84d505fa 0x1e722b5c5c302b2 0x4544d58695101e 0x4d409c813d0d5a) (w 0xd0c2ba469581a2 0x1a8e02e88a08687 0x25cc17ec2fd0b85 0x1c34f87868ddf)) (q (w 0x128c243469f8066 0x1ff410083a9081a 0x1a7c00583690bf6 0x34409c813d0066) (w 0x1054110847e8d3f 0xbf223fc2d50f32 0x13fc26a86ef0d3e 0x13fe2b5829d02b2))) (q (q (w 0x15ae2a285d91169 0x5842e1859f0b7a 0x16f445a85448d3f 0xfc42d146ef8b3e) (w 0x7341a186ef0baa 0x1a7c34a88ad0572 0x8d411d897904ee 0xfe42f4869f056e)) (q (w 0xa740ac84d504ee 0x176440e427789fe 0x160c2b885bd0a8a 0x13fc1f8c16102aa) (w 0x188409c45d584ee 0x18863d780d1112e 0x10d615e88a10869 0x10d429581d30a95)))) (q (q (q (w 0xfe42f485c91322 0x56427f8621115a 0x10d614e82770baa 0x14ae43f857f02e9) (w 0xadc15d82831365 0x10d42a5c74f0d06 0x9dc27f829d0d12 0x26a411744358baa)) (q (w 0x1e740c182db0332 0x3fc09e800b0f0e 0x3444b988970272 0x162c4c088e88aff) (w 0x21bc15f86808b93 0x11fe3cc847f0866 0x564208823b12b2 0x229c2a14621853a))) (q (q (w 0x1884376853f03a6 0x104411d847f09a6 0x172229fc29d02b2 0xaf429f854f03a6) (w 0x15fc208823b08fe 0x207215ec29d02b2 0x152414382b9039a 0xd0c15e858702ea)) (q (w 0x104411a823b08fe 0xa760ac829d0afe 0x10d414e88710a95 0x170427f82770baa) (w 0x19e4371866c84ef 0x249c26b823b0562 0x122c13b815901a2 0x93a14ec5c30b7e))))))) (q (q (q (q (q (q (w 0x22bc2dd85bf03da 0x170c14e8165047a 0x25b20b2c1590b8e 0x5962e3816502aa) (w 0x171c0b2815b12d9 0x93e139817482cb 0x59613b816509f9 0x5960b285c71201)) (q (w 0x170214ec235107d 0x344429416582ca 0x59429688ad096e 0x24020acc15904ee) (w 0x17040ac85bf094a 0x596327852a82b3 0x13542c1899d0b75 0x16c215cc5c102b2))) (q (q (w 0x160c2e1855f108e 0x5f21a1c155057b 0x5b428f851d0002 0x72c0d782050312) (w 0x67c450825904ae 0x151407d80570003 0x5842c185710b62 0x11ac1a188ad057a)) (q (w 0x134c15e416d87f6 0x607d800082fb 0x134c0b6816502f9 0x56415c84d51316) (w 0xda43fa415984ee 0x5b63b4873082cb 0x20bec0f91091 0x62602e80018536)))) (q (q (q (w 0x16fc2c189150b81 0x5660ac84d1099a 0x23320d7c1fd1199 0x106c25c42058402) (w 0x71420381ca84b3 0xae60a9881e84ef 0xaf60fe80cb0d99 0x39a1a1c0671059)) (q (w 0x1162073c0a102ba 0x95a203c2ab0966 0x133425144118d4a 0xe2c0944435890e) (w 0xb041bc889288ff 0xd1402944a386e6 0x128e251852680a7 0x80c107820d09e1))) (q (q (w 0x12de30381908967 0xcda25cc26904ad 0x10d446644fd8d4e 0xa9c2f3825489ff) (w 0xf3600383cc854f 0x8aa1e5c0070795 0x1a4424284150332 0x147601b833c890b)) (q (w 0x25d228fc0ad0251 0x2044005452b83b2 0x14fe0e884548a5b 0x1baa2a5c6ad1361) (w 0x33c3b8457f8fa6 0x175606488048b93 0x154e2a4814f0aa5 0x1eea2f3c005060d))))) (q (q (q (q (w 0xc1c19f46218842 0x1a5606788408d07 0x4fa34fc26b09c5 0x15942dc46e380d6) (w 0x5c00983a68acb 0x120c28d822e8ddb 0x14da28dc3a5074e 0x146a0a4c149028a)) (q (w 0x1bb416f451b81a2 0x14de0688605074e 0x1c1428d87670856 0x47e26683e3023e) (w 0x54c08f874512ad 0xf0a08fc4cd07c6 0x146c38243c38162 0x854005451b899a))) (q (q (w 0x34429b822f01fe 0x10ac17583690906 0x1c141f1851b0ece 0x19841d24215899a) (w 0xf843a2837b0a62 0x47c34a82150632 0x228208fc4cd07c6 0x239c2d84215839a)) (q (w 0x15c41e984838b3e 0x15c208fc11f0a37 0x1a7c2de44838906 0x47c1e986618b26) (w 0x15aa34fc4cd0b86 0x15ae2de800b0a62 0x17540aa86950b3e 0x13341f183d30906)))) (q (q (q (w 0x133408f869f0b86 0x242a08fc4d50b06 0x170c2c9831911fe 0x133408f838107c2) (w 0x198633085c28bab 0x17562ea84cd07a6 0x187c4b982310549 0x164c26685c304d6)) (q (w 0xf8418c890b039a 0x17540a08381099a 0x13341e98661023e 0x1d5a241c3d30906) (w 0x13041df45d58162 0x7740ba889d02be 0xafc18c87051216 0xf8c1f081550c9e))) (q (q (w 0x120c08f8381099a 0x324067856a823f 0x55442480f10272 0xf8c2e185b10b3e) (w 0x120c26683d3023e 0x2c40ac411f8a36 0x135408f858282b3 0x57e0cf8924823f)) (q (w 0x53e2a8814f0a89 0x16521f1c3190a69 0x22ba241c59b094e 0x11042de451b848a) (w 0x15ae25385c48a6b 0xd72327c8970d59 0xa6c0b085450bb2 0x9a4253856286bb)))))) (q (q (q (q (q (w 0xb4c2fb45638cb2 0x46c4a783a68bef 0x157a29bc53701a2 0x5142b8417d82fa) (w 0x173a0a2c5930abe 0x2ec074456b8ad6 0x9442b145cf8142 0x16c40be859e8ac7)) (q (w 0x53e0a7859282fb 0x20da1e2c3c50acd 0xf142ab4661852e 0x24ea1e2c5810b16) (w 0x137234ac781085a 0x24a42d0869f8a06 0x1a7e220869e8ddf 0x1bce0c180d30de5))) (q (q (w 0xe222f0c5e10a89 0x404342438982d2 0x1a1611883ee8203 0x1cb2382c5350b85) (w 0x170a39ac37b0702 0x53429c474f925e 0x6543f047578aaa 0x1dc63af82288ed3)) (q (w 0x21920a4c1490ead 0x1cb608f872d0e6a 0xe621e3c0b1078d 0x2c41ca43998162) (w 0xf2605883c8872b 0xcaa1c9c0b10725 0x2c4196432b8162 0xcbe058832e865b)))) (q (q (q (w 0x1bfa280c0b10a01 0x2c438346ff8162 0x2c605887a68e0f 0x121a39ac1f902e9) (w 0xf542ea47578ee2 0x1756164832e87ab 0x21a439780050369 0x1dc649d8890836b)) (q (w 0x3540ba827309e9 0x22ec114886d118e 0x1de611f88ab0ba6 0x14b22b6c56d0a81) (w 0x4c1e5477f8f6e 0x1e660bb86648797 0x1e0a3d2c0410245 0x1e0e06883a506f6))) (q (q (w 0x1e9e11c8879098d 0x1f4e0c182d90fcd 0x19a23fac1f71199 0x3441d246698196) (w 0x20460698832900b 0x132c263842b0fd9 0x13ec27987768fdb 0x207e1cf84ca8eef)) (q (w 0x352419c1fd1189 0x71241bc0050012 0xb3c1de418b8316 0x20fe2238844838b) (w 0x60421282410335 0x90624c87428337 0x21063ad81bb0e19 0x181e00386070a4d))))) (q (q (q (q (w 0x240a422c4c1111d 0x63420f48478d0e 0x360c5800c831b 0x3a40c5c5dd0111) (w 0x1e063c08158883f 0x222429c06112a1 0x21a6026812301c6 0xfa14bc2970e0d)) (q (w 0x8a2029c33b00a6 0xf4c1e147078486 0x110e28684428787 0x2ba286c4e70c3d) (w 0x1e2c05f80ed0122 0x2441d240af82d6 0x3f40ba80c90cce 0x4bc33381e28123))) (q (q (w 0x2b42678373074a 0x187c05781510122 0x2c050864c8123 0x5a402783250602) (w 0x17ac286809102ce 0x15c2027c8ef02ea 0x160c048c545103a 0x187c0e684d1015f)) (q (w 0x1c5c180803e8193 0x32444d800b0c4a 0x5d40d9804f0372 0x23bc2f582c5004e) (w 0x1a9c215842d08ba 0x187c28c84cb098e 0x23bc0ba4027864e 0x10ac027c4470986)))) (q (q (q (w 0x5d2064c61f04a6 0x9c0ca81678472 0x1e0c04841b98c96 0x13c426884cf0b06) (w 0x20040e681b9107e 0xb142228461097a 0x1a9c30f81950192 0x187c266864b004e)) (q (w 0x1194215890c804f 0x192c353802708ce 0x142c2c940278c3e 0x9e01381b98b7a) (w 0x2a2286c4ef0c3d 0xe941c680d90116 0x3661d088be8153 0x244326c6bd0b25))) (q (q (w 0x2a406c83a701a2 0x20fc13f85830a1a 0x8440ba844710d6 0x126426386fb0582) (w 0x6e43258241099a 0x59a054c61f004e 0x1bec1bd84f1088e 0x6e43258499098e)) (q (w 0x1fa42df40d98c3e 0x3641d182c70b76 0x130c20c84cd0152 0x6e432584990482) (w 0x9e30f84f3004e 0x13c441f87f502e9 0x242054c1b90c3e 0x1a9c2328167839a)))))))) (q (q (q (q (q (q (q (w 0x9fe01381b9075e 0x12ca0f1c83f03c5 0x8a40b583df0152 0x12ec260842d12e6) (w 0xebc3db86a708c2 0x187c26680d1076e 0x1edc222827f0372 0x94401381b90c3e)) (q (w 0x2a6268861e804f 0x192c05480270b05 0x16fc294855e804f 0x157c07c898484ff) (w 0x131c108817510d6 0x118c054842d0b06 0xb1424c860d0b62 0x192c1a4861f068a))) (q (q (w 0xb1424c872104c6 0x187c3258349068a 0xf4c3c6827e87bf 0x2a426684f10b06) (w 0xd1416284990e42 0x16941ef83490c3e 0x9fe32585b1004e 0x1dba1a4c42d100d)) (q (w 0x1c3423384450856 0x8440ba43df88ca 0x13c2259c61f107e 0x108422e84bd036a) (w 0x130a0dac3df0856 0x13c23044bd91de 0x187c01384b3036a 0x13e325827f0692)))) (q (q (q (w 0x223a0dac45d0995 0x10b426884c70936 0x14640da875b08c2 0x187c13f83df009e) (w 0x13e0dc864b004e 0x13a0dac3490995 0x187a027c61f099e 0xd24259427f899e)) (q (w 0x9fc1f543498c96 0xe0c423445d809e 0x1d6c4208445058a 0x192c13f872f07be) (w 0x187c013804f08ba 0x108448c840e8a1b 0x1836266861e8a53 0xb1c30683910b7d))) (q (q (w 0x9c2d283ab0a52 0x13c30f827f0b62 0x6dc42284628a53 0x5bc22384f10152) (w 0x13c1c1861f02e6 0xe00780028153 0x5d4278820d0e61 0x187c262842d08b6)) (q (w 0xe0c2ee80a911b2 0x13c28685290d4e 0x6e430f84cd0c96 0x10b40f184f0801f) (w 0x11141ef84610976 0x13c013861f068a 0x2d400140a984fe 0xd6436583910922))))) (q (q (q (q (w 0xac26685bf07ea 0xddc1dc83070aa2 0x136c27985ed068a 0x192c28483ab0c3e) (w 0x16c401385a50372 0x13c00785bb04fe 0x2a418340038b26 0x6e436a80030eda)) (q (w 0x117402780270c96 0x6e2001c00f04fe 0xe001864b0a52 0x3e1ac80f91041) (w 0x9e001834d0371 0x76432587cb02e9 0x139c2328461032e 0x9c30f800309d6))) (q (q (w 0xd24278404f8372 0x7640ba88ef098e 0x192c499861f08ca 0x6e40018027009e) (w 0x84c06c838c8153 0x13940ba82c5098e 0x2a4223844509da 0x13c32589330192)) (q (w 0x13e0dc861f0006 0x1edc16383910b49 0xeac01384450e06 0x16fc26785b1009e) (w 0x6e4325861f099a 0x8cc2f387e48153 0xcea05ac7030f6e 0x10f417c832500ea)))) (q (q (q (w 0x16ec1fa819f016a 0x16fc05484650eb6 0x1344001864b0b06 0x9c30f84cd099e) (w 0x1802001c04f0372 0x73419d858300aa 0xfac001890b0daa 0x134426781b9009e)) (q (w 0xe30f84f7004e 0x13cc20040278b3e 0x7c4239404f87ea 0x110a03ac4f306b6) (w 0x1c4c054c1a1033a 0x13c16584db00ea 0x9c0dc844f0c3e 0x118420c843707ea))) (q (q (w 0x16943db830b088a 0xeac30f83f5072e 0x9c17d864b0372 0x2d626685be809f) (w 0x133c30f85b1009e 0x160a027c5bb0c3e 0x187c02780c989a2 0x1edc48c87ba809f)) (q (w 0x13c210875b088a 0x6e432580030c3e 0x36602d8544809f 0x13dc30040f9804e) (w 0x68631085ba833b 0xd0401380b10b61 0x78e30f84cf009e 0x9c1d583970341)))))) (q (q (q (q (q (w 0x133c2d883af0b4a 0xd4426685bf0006 0x187c32581b9009e 0x13c30683f8809f) (w 0xcaa027c1e301f2 0x20142d241a180b2 0x78e1ac8357009e 0x187a064c0c90c3d)) (q (w 0x78e0f18233816a 0x78c185c4cf0b61 0xd4407c41e38c3e 0x130c2c184990c02) (w 0x118423181cd09a2 0x6e4027861f09ee 0x21941b643498c96 0x16941b0853686ef))) (q (q (w 0xd040ba8533051e 0x1fb427884b30422 0x13441bb82c30932 0x9fc2d8804f0006) (w 0x10842dd842d0856 0x192c26681b90692 0x12641bb438d8c3e 0xdec26683768723)) (q (w 0xd242158421071a 0x6e402780030c3e 0x16fa1a4c27f0c96 0x10842dd860d0ee6) (w 0xe3617d864b0372 0x13c32187890b7d 0xdb21cbc61f0c96 0x90420782c505a2)))) (q (q (q (w 0x190c1fc83970b76 0xd2421f8445071a 0x192c0dc804f0c3e 0x1d0a1a4c27f0b62) (w 0x1804064436d89ca 0x13dc30880f9039a 0x9041b6875b06a2 0x6e4027861f0c96)) (q (w 0xbac3aa85a48193 0x13c00184610832 0x8cc06485bb07ea 0x16921b6c1b90692) (w 0x13c00182eb0a66 0x3e40ce438d8b76 0x7340ba84990e6e 0xe3423188630986))) (q (q (w 0x13c30f84d10b06 0xdb41a0864b0372 0x9fc1a480c90b62 0x6e4325804f0f9e) (w 0x16c40f182fb0786 0x10fc3c440f984fe 0x8cc06485bb01f2 0x1cf2064c27f0b62)) (q (w 0x1742b840f98842 0x238c197419d8192 0x9fc0ce82c903c7 0x190c1fc87388467) (w 0x8cc2dd42c9885a 0x6e432582c90b4a 0x78a119c61f009e 0x1bec24c878f058e))))) (q (q (q (q (w 0x190c13f819d0466 0x192c02781b9085a 0x76423141e38c3e 0x1cda119c175088e) (w 0xb26223886b0932 0x13c417d87750b7d 0x5d4477828d099a 0x108416485bb0693)) (q (w 0x192c0dc861f0856 0xb2613f85b103c6 0x8cc1b6c04f0979 0x192c0dc861f0592) (w 0x59c2c1423383c6 0x5d422384d108c6 0x3240dc861f06da 0x59e11981e30c96))) (q (q (w 0xbec17585d50b49 0x111c43584cd0722 0x67402780030c3e 0x16ec215827f0b62) (w 0x192c0dc81670842 0x59c21085bb0692 0x78c32581b90c3e 0x2a2001c27f0b62)) (q (w 0x1d421b843d061a 0x212447583f50596 0xbec30680fb0b7e 0x187c26d84d10b06) (w 0x3242b8819d089e 0x10842dd827f0b62 0x169203ac64b0372 0xb1c1e483590f1e)))) (q (q (q (w 0x190c2df85b111d6 0x187c325804f00ea 0x67413f80030cc6 0x126417d80c90ae2) (w 0x192c027861f0986 0xe03a827f0b62 0x13e325804f0985 0x10ac3c686631091)) (q (w 0x192c0dc861f009e 0x9fc2d880c90ae2 0xc273800307a6 0x3ec1e440038c3e) (w 0x1b3404c813e809f 0x31c004800700de 0xe001802680eb 0x23ea013c84102e9))) (q (q (w 0x12bc15640a980d2 0x7400286828193 0x33410541678fe2 0xb9c207419d800e) (w 0x12bc48241b98e7a 0xc32d82ac83c7 0x9fe2d382ac8467 0x119a164c34d08c9)) (q (w 0xd3c04442e7884a 0x284091430d809a 0xd3e108882a8693 0x7960b8817303c9) (w 0xd66481852f1279 0xad21b6c6f50005 0x148c2ab438d92b6 0x161a1c8c5550aba))))))) (q (q (q (q (q (q (w 0x18c21cbc5b501f6 0x111c33643b981a2 0x1a5c15d43c382de 0xd521efc23f0ff6) (w 0x12ac2df43eb85de 0xcae02e832a8803 0x245a212c15d0f21 0x414090443d8182)) (q (w 0x111626987568887 0xab4227c4010b75 0x117612d82b488b7 0x100415644638d62) (w 0xb04179895288cf 0x7d40ff88d5085e 0x12662e9893a8923 0x15c42d2896f0aa1))) (q (q (w 0xc13f44b38b76 0x16a225dc65b04ff 0xab422a85bf095a 0x15c40a38592897b) (w 0xfd42dd41478aa2 0xfe420b84ba8987 0x117610f845c8977 0x134435887e70921)) (q (w 0x88c0ff877908ba 0x6c06980c1019a 0x12ea22ec21f061e 0x117400d80d30446) (w 0x11760ff830f019a 0x100c246835b02f1 0x197c2b7847108e6 0x6ac200857709ae)))) (q (q (q (w 0x1064216857302ea 0x7b446a83590af6 0x87c22e802b03ea 0x3520bcc4d103fe) (w 0x18520d5c7b70f7a 0x172c2b0854704e2 0x119c1adc0030b2a 0x196c00181d908e3)) (q (w 0x1841a6808288e7 0x31417580430052 0x8cc20085a706b6 0x1426388bd08e6) (w 0x10b40ba842b02f2 0x13441ac849911aa 0x117410f81ff03ea 0xb0c39b84708107))) (q (q (w 0x140fe80830356 0x10b40ba800302f2 0xd6424c865b11aa 0x87c0ff845d09a2) (w 0x11fc250408383ea 0x1cdc1c44179870e 0x6ac2d382c3018a 0x11c0bc84c70466)) (q (w 0x5d412f88830106 0x23541ac842d0932 0x7d40fe81ff09a2 0x88c22e821f000a) (w 0x8ce37c827e8107 0x87c0ff83590932 0x20e04180d103ea 0x9fe13e804702f1))))) (q (q (q (q (w 0x20a175c6f90559 0xc175408389a2 0x3440ff88a485d7 0x176441e43598166) (w 0x13442de85c30e0a 0x1a409d821f02b6 0xd6e041845d0222 0x164c2de87050a7d)) (q (w 0x132c20c84d10006 0x20c10f835b0756 0xbaa1acc3590756 0x23042ad435b8c72) (w 0xd6c322858f0b5e 0xb74248435b8cf2 0x14111821f09a2 0x11c622e80d10106))) (q (q (w 0xfe4238821f08c5 0x8ca231c4d103fe 0x34400283f905ba 0x88c22e835908c6) (w 0xdca119c4d703fe 0x21242d8435986fa 0x16ec20087b488c7 0x1242238c74f0ae2)) (q (w 0x20c1118197082e 0x7d410f81ff11aa 0x11fe0d181c288e7 0x11c621484710b3d) (w 0xc7c239847f02ea 0x131c0d586f70642 0x117400281fd070e 0x7d410f88d50466)))) (q (q (q (w 0x7fc26883f90106 0x37c1c280ac863f 0x5e40948127098e 0x11c206fc1f503fa) (w 0x87c46a80830466 0x5e60ff84d103ea 0x168a190c66308c5 0x19e42b883210dde)) (q (w 0x1bdc26384d70912 0x37a190c3f9082e 0x12441908109008e 0x7fc18f817902ea) (w 0x20c22e822303ea 0x11e268821f0466 0x37e4078359098d 0x16f2023c25b008d))) (q (q (w 0x13441ef4179913e 0x19e426e85c2863f 0x131c26b84890e0a 0x35438780db0e9e) (w 0xad40cb84911306 0x7fc46a83df04b6 0x8cc0238083000a 0x7d410f822308ba)) (q (w 0xb82190c4d103fa 0x10fc25e42e1873e 0xc21486910bfa 0x18424784190cb6) (w 0x88c12d82ad089e 0x87c46a800308ba 0x8cc190865b03ea 0x134402381ff07f2)))))) (q (q (q (q (q (w 0x74445c43878106 0x10042e685950b96 0x106400182ad0006 0x196c0fa821f11aa) (w 0x13440ff82330642 0x110425e43df8106 0xbac31c85af0b52 0xbae32d8003091e)) (q (w 0x6ac263827f06b5 0xbac021803f0602 0x135c0ba825d04be 0xf7c1fd84291306) (w 0x1411181fd070e 0x1064023808308ba 0x7d410f81ff11aa 0x10e119832109a2))) (q (q (w 0x11e121842d11a9 0x11c11688d11225 0x7d40ff81750486 0x3242d240478086) (w 0x63c3b4887a8107 0xa2444485c283eb 0x15142ec872a8467 0x9fe482858284bb)) (q (w 0x160c2a2805b0d15 0x7340f080ae85d7 0x5f42c1435b9116 0xb940c6417d8cf2) (w 0x160c26a863885cb 0x9e3ea8026870f 0x1f521efc23912a9 0x8e40fc84970eae)))) (q (q (q (w 0x117625785ba889f 0x169221dc7050875 0x16c42df84c310b2 0x4540ff87d3079a) (w 0x7b42cf858309f2 0x8fc27d829b0452 0x13e20ffc4f702b2 0x7fe14d81ff019a)) (q (w 0x5d40c984d511a9 0x8fc13c827504e6 0x240a231c4f702b2 0x79c4ca86a70706) (w 0xad40d18181119e 0x2c2318261130e 0x89c18f815b0b3e 0x33406385830642))) (q (q (w 0x13dc0ac823f0536 0x7f431241a383fe 0x4fc11488950b06 0x56411f81ff0346) (w 0x15c437c84f70536 0x7fe15681a3853e 0xc4419e43218802 0x102c33b4311867e)) (q (w 0x56411f875d098a 0x19dc4c481c488c7 0x19d20e2c0db0706 0x7143c084270816) (w 0x6dc0ea87fb08c6 0x8fc0b6818f02ea 0xab2238c22302b2 0x12543ac84738c76))))) (q (q (q (q (w 0x102c18882c506fa 0x5643c0875d084e 0xa1c14482fc891b 0x8fc2388175056a) (w 0x118a24cc18102b2 0xaec24c8843038a 0x11c40ac823f091a 0x13a41f88292838b)) (q (w 0x714398852502de 0x8fc23882bb056a 0x118a0e2c22302b2 0x16921f8c159132e) (w 0x11142f78639075e 0x1d7426284090816 0x18fc2d24463847e 0x125c24e86390be2))) (q (q (w 0xfc40ac82ad08c6 0x640e28171030a 0x34404141c58446 0x16ec2de825d0ae2) (w 0x19942b8408382ee 0x1df409985bd0bb2 0x1540bb823f0302 0x1fea041c08307e3)) (q (w 0x11ca231c7ad00ee 0x1024222800b0196 0x61410b834f0eba 0x88c00c823f02e2) (w 0x714041846300c2 0x6dc0ba440982b2 0x21c4238c2bb088b 0x157c079898488e7)))) (q (q (q (w 0x11cc0b085710b06 0x19c23182630812 0x56411f81c50106 0x4c030841c8107) (w 0x58426682fc838b 0x21c423887fa85fb 0x8fc43d82fd0813 0x20dc4c4842e85fb)) (q (w 0x13140b182bf0586 0x1e9c10787fb0356 0x107417e8171123a 0x21b40e28095047e) (w 0x1fec39a896885fb 0x210c0ad81db03aa 0x1cd2238c86d047e 0x1fec15d8969036e))) (q (q (w 0x11ce436823f10e2 0x160c246c26302f5 0x19fc39a845a8933 0x1eb403e81db03aa) (w 0x11c417e84730932 0x56443681ed038a 0x9b434e87f6838b 0x5542af85c30e0a)) (q (w 0x16f40cf85df0ae2 0x73411f85830a8a 0x177c2bd44a18f5a 0x128225dc9810a9e) (w 0x1eb44ad887b099a 0x20c0e28159047e 0x56443681ed0932 0x65c23c44998106)))))))))) (w 0x1fec15d877d12d2 0x20c43681c50932 0x41c159047e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206317065999508299790),(1,1572993),(6,30829896053171953223434282),(7,4243161012353009934365),(19,75264598474125007254061224),(28,584374196584054767858239045771),(33,136901748482199),(35,1135044007845847212),(39,409872651033993247),(40,4787153802824199158615353953747082),(41,40047192331988312521137636160897663115),(58,1035941174664388752),(60,71334740848004539675189385),(61,131953878499371),(65,72543186998221259035115582),(70,8117414157133615882380),(72,86871082754096),(73,846779546632274067),(78,14161477779),(81,64383048328715367900954771),(84,986402681496264843),(87,102265185763376),(88,50033148420110),(90,2072690),(91,4353827965996116467737),(100,70375657103422),(108,9664323599),(111,9187568539678109270162),(114,10671546506),(115,55616380669045303061651592),(124,75264524642109967228846280),(128,968376734893449369),(135,87421510336650),(139,981886983952629915),(140,4722659250934311550993),(143,1094496220117393614),(152,1794172),(154,968376734960574611),(162,105563720744993),(163,105563720712225),(164,711654512695713825),(167,105563317993505),(171,63229167198250),(172,16644579456),(175,43435071856657),(178,1094501717474140307),(179,616566985941915795188102783118),(182,126456186683569),(188,131955220938833),(189,4027015218),(190,1135026966690742428),(196,4206317066000850706463),(197,66801158213357756927279240),(198,36271648864101102483046444),(200,8929260061854367105158),(204,131957033476281),(205,8892371071810292359313),(206,1089973375546417287),(208,360331405865246737),(209,639039),(211,11879669898),(212,139104396050625),(213,75263639076759851607670918),(215,118210050850963),(218,9187564043775399035049),(220,8560329705974331482318),(222,41875144472763757057525538908229812372),(224,71333560143779537324466315),(241,70375657103419),(242,131954281717937),(244,131954281685136),(245,355818458644299793),(249,4427745561524495081490),(250,5132066196407472253557909057052841),(255,8590901326),(258,133605092688019),(259,270248416590946333),(261,1089973375546343570),(266,11878752270),(274,828761848379785363),(281,58337644444820894373896221),(288,9335174030110903435477),(291,562985691509030944),(293,1121502421430018193),(295,869298644482097320),(297,1121528814205788361),(298,32989308665882),(299,32989308600346),(300,4722911480553876947000),(302,79172420812831),(315,62266763971508574657789990),(319,12483297398),(330,562985691509096496),(331,7919771713),(334,106115020095645),(338,576496490458316848),(339,371420699810197736351775064090),(342,8590901310),(345,869295894427836561),(348,716158662750658705),(350,1035946124345761926),(356,1085497266461343889),(366,8523413693231168536710),(368,8486479664990051819654),(370,36271648864106050285371436),(371,1085494517749383337),(372,9150553451042148909206),(373,837748700830220326),(376,136903225057464),(379,65289669010057027776749704),(382,41377089659675896742913061587101294726),(389,2072666),(390,72845344589573134576918664),(391,102816350814342),(392,113813212414094),(399,136902151200928),(400,133049497739342),(401,1135039612819472525),(404,50033148420166),(405,43985767317535),(406,43985767284750),(407,43435675926542),(410,1135039611141693582),(412,936862535503896711),(417,932333094467477649),(420,66496823744058005826723980),(423,136904768463029),(424,132505379938449),(428,1103514964244193426),(429,9335137974922585219230),(430,32070891255009145484007756741694939167),(438,101166680899713),(443,599232500292505204447992463560),(451,7986667578),(452,31905285437549639969314025406152704140),(454,8855306453475109806224),(456,65893320069447219180814364),(457,396364601467912214),(458,531473140380483606),(459,8855419042361449373723),(460,531472590289027094),(470,136349643120727),(476,136350113390711),(477,136904701452441),(481,9335169526511208628397),(482,76170370253894177950154810),(483,50583642390554),(484,50033282596890),(485,1089990971020664967),(486,8929206034605582499975),(490,562999986166915101),(492,66196547657538609962229900),(495,1121529914053157045),(497,132505983885488),(498,932353984919879819),(499,9187568539678377894089),(500,1040432679731060874),(501,1080983221607956624),(502,463918595744325646),(503,62126769504288),(504,616566683636561303251497123983),(510,139104932995265),(512,16241320039),(515,2596448046726633334311358537531424),(516,9187347844602589872273),(520,9150422796065353195546),(526,98416425255046),(527,4482848325663525781442146834940040),(529,1135039612752363721),(530,65289410557456870878118033),(536,8043712772873949134986),(538,74962366951659658565591218),(540,1135039612819210412),(541,138554571833386),(542,10268893322),(545,56826413324833400558870668),(546,103915929870504),(548,9187564032779745624237),(549,131957301878956),(551,1121529913046417589),(553,68727060889680),(557,133056343048254),(558,15436013655),(561,1121502422704988303),(563,133049497739326),(568,9187347845701161967761),(569,9187347845701161975953),(571,716152614832693382),(575,71333560175304735051579531),(577,1117019164310954048),(578,40380168722265586348964992461672071318),(582,12684058674),(583,131954281414705),(584,623997044287575755326850752680),(585,76473745663680668939780263),(593,599232500292500697545736077446),(601,69521130545957037161513039),(602,1040449725315334286),(603,8929260075600678404230),(604,292766414190911514),(605,76169189536164972243435568),(609,15435980899),(624,986406526632845459),(625,68727060791356),(634,846779545826812051),(636,87421577379898),(638,1085484072322023622),(639,614091710067995925719780049043),(640,68727597850686),(642,1085495067303846033),(647,8486466158039661658246),(648,1040445877024596103),(649,1139512972655624358),(650,8523413693231168536719),(651,68727060840507),(652,1139547611231617208),(653,136903627522201),(654,936862535571259531),(655,4462655056206179551408873255616652),(656,68723436396570),(658,9187577558973266985127),(659,8486470663288824971398),(661,72845455256518530608226440),(662,8523368657784717525126),(664,87421711687819),(666,16107151469),(677,8523364123945299230854),(678,1116971880411979792),(681,8855121781696299016225),(689,74961887021007882399752251),(690,9298140883638609731611),(693,1117024664419229808),(694,963857191340261391),(700,1117019162029252638),(703,623997044361407791259945992392),(716,1089988770453708864),(723,133056343752823),(725,136355683942519),(726,1121529912375025817),(739,136355684073591),(740,968361891486376071),(743,65289927079803932852248712),(745,1121529364297031849),(748,9664602161),(749,101166211080327),(750,14832836817),(751,279249567994863633),(752,648588719448064032),(753,1117012018828288152),(754,119311441690777),(756,74962330121229603585056975),(757,972895730972352647),(760,116562259992721),(761,954876934080757899),(762,508942496181977120),(763,968386083560824967),(764,136354878636151),(765,91270203826323),(767,8929260061854367105167),(769,105563720646689),(770,118208171557006),(771,1035946125620854931),(772,1139547611231748280),(773,1117019163908300858),(775,716158662213771398),(776,1121528814205984944),(777,1121523864993988761),(778,576496490458112017),(779,87971601793177),(780,4722659249834732945440),(781,139104395731104),(782,120407060603014),(784,75264524642109967430238414),(785,1040449725382910154),(786,716152614698401870),(787,101166211129482),(788,1121528813870399654),(789,120407194820742),(790,1135043459901522039),(791,1121530462063755417),(792,16644751479),(793,932333094467510411),(794,932347937941610635),(795,1117025761380720704),(796,16241320023),(798,932353985255563403),(799,1040449725382910094),(800,68727060693040),(803,16913465473),(804,16644964481),(806,114912858210353),(807,968361891486474385),(808,1139543209829310624),(809,914317595439652998),(810,7674777888648294695046),(811,1134992872366907451),(812,8486340029205837258813),(814,4722659247634971361311),(816,576522879072960544),(818,26390829457422),(819,9334975834338937225364),(820,118761685950611),(821,118211795427475),(823,134702658117778),(824,576496490458251296),(825,132505715417264),(827,8855414550312466382990),(828,138553096110173),(829,131955691233424),(830,8486466149785069477952),(832,8523377664984039940300),(833,8043712773423704948874),(834,101712409403424),(835,864792845160382608),(836,1089998116370202793),(837,34088820195342),(838,995415378779332754),(839,1918659564040838266886),(840,1040455773166624934),(841,97310940119054),(842,9187564042675887284411),(844,563016481593065532),(845,936862532081139847),(847,68727262290012),(848,63228831416362),(849,43434669113375),(850,136351925076011),(851,132505379938511),(852,932333094467453063),(853,932332543839166602),(854,968361891486384273),(855,4722659249284238778385),(856,9298280542510689689769),(857,968361891486474387),(858,1117027414004408500),(859,968391031765778567),(860,132504104698025),(861,73450730012249808406995078),(862,114912857169969),(863,131951059542065),(864,34088820277286),(865,13623902250),(866,623997044361407791257462669479),(867,972895730905194646),(868,936862535235461255),(870,126455783800966),(871,1040449725315760270),(872,7084252354570109820987),(873,75264155684704447117074579),(874,121510599155912),(875,995413729243439254),(876,1085485721589465289),(877,121510196502728),(878,127008760782983),(879,968389382498336903),(880,87420973490319),(881,932332544376094855),(882,9187564043226314367183),(883,9298280542513307254996),(884,1121528811319959733),(885,9187577558973267247304),(886,118761685377159),(888,720663361889640587),(889,1094501717473976455),(890,106115221528736),(892,1572927),(894,101167217762451),(895,70376865292350),(896,127007620407462),(897,981899081869263046),(899,136901144420502),(900,73752592532275843088703636),(901,139101174407328),(902,1121528813870252208),(903,106115489833113),(904,1135039612819472588),(906,1040449725517127830),(907,114363102093451),(908,132506655146153),(909,113810192195719),(910,126455716831366),(911,932332544376094859),(913,9187573055923462799573),(914,118761685926023),(915,114363102478471),(916,136905573990553),(917,26390829457425),(918,69521389070625237620080840),(919,8486466158589753508040),(920,126456186683560),(921,97318121816214),(922,133602676670632),(923,1121528812594897041),(925,136904701657257),(927,127008761307271),(928,50031806079007),(929,1121530463808970968),(930,117112015798416),(931,1080992019110232231),(932,113809252556943),(933,1523755),(934,9150553451042149302470),(935,16913399937),(936,1121530461929537689),(937,75264635254961033997729862),(940,1040450275608510671),(942,136905573990593),(943,119861331779735),(944,127005942292615),(945,981886983818403975),(946,133603012108435),(947,9298280541963484373200),(949,1040449725516660871),(950,69521130771167260804972683),(952,616567288468572639522689843368),(955,833231356367863840),(957,981901281160814738),(959,75264155635160452967776390),(962,544757697290793403921059741836),(963,118211594018951),(965,972895731106177177),(966,139103053611165),(967,8929206035155875692742),(969,1121523315976626377),(970,132506990485680),(971,118761685827737),(972,91812442398734),(973,73148498525821505893482642),(974,1040450275608019079),(975,63475173277808086433841299),(976,4908853211601729643914224878092422),(977,8929264583050610270409),(978,66496823744058005491163275),(980,121510733349021),(981,1040450275608092807),(982,136902151209136),(983,1089998115900219527),(984,1121523315238314134),(985,1139516821147680944),(986,70376663670815),(987,136903762043084),(988,1121523315976560841),(990,136903761952921),(991,62265546468405657786728582),(992,9298280542513307295960),(993,9298280542513911234761),(994,8597223188624259350678),(995,136904701567129),(996,139104932921525),(998,1135041812513849533),(1000,7969754636150751019153),(1001,133056410804359),(1003,1085495066498629805),(1004,1135044011469701289),(1005,1135039612752437449),(1006,1121502422638133421),(1007,1094501165839089832),(1008,76473745663680668939780273),(1009,1044962122311327951),(1011,133056410730662),(1013,932356186828841099),(1014,9187564034978970435768),(1015,1121523315238363289),(1016,1121528814004134022),(1017,968382784086392978),(1018,118209849499795),(1020,1139516820946133137),(1021,136902151209120),(1022,133605160050835),(1023,1135039612819472587),(1024,9187564043225576104141),(1025,9298280541962209190092),(1028,1049409089505689648),(1029,9039881987201338376343),(1030,127558852665479),(1031,1089990971155439762),(1032,118761685901447),(1033,1040449725315375251),(1034,1121530462130725015),(1035,9150666051479267909830),(1036,1121523315305160857),(1037,4722911481652583194686),(1039,9187523502031762817175),(1041,1139547609419415733),(1042,8892375600151817486536),(1043,1121528813870399686),(1044,9298280542513307066548),(1046,87971601784974),(1047,932333094467453073),(1048,116009685147786),(1049,846779545692643475),(1050,968387729405624455),(1051,963857191877664907),(1052,1859803),(1053,981904030141407378),(1056,1121528813870252205),(1061,15234596923),(1062,968388282986668167),(1063,91813382062094),(1064,14429642890),(1065,62871780292669494613074056),(1066,65893320073950822701056135),(1067,8080651300866537078923),(1069,711654509138894875),(1070,1044962121573064870),(1071,355818458644267025),(1072,12953526444),(1075,8043694749126906568850),(1076,36558171682014199202284711022618157201),(1078,136902151127206),(1080,106114214789265),(1081,599232500181779689713998135446),(1082,134704335896755),(1083,136353804386393),(1085,1089973376754548902),(1088,1085473625149415592),(1090,35737349472270),(1091,1044952773643403353),(1092,562982392370028573),(1093,139101174407344),(1094,106115490029744),(1095,8929260061856649085096),(1098,12349202567),(1099,87971601817747),(1100,76473745650141829424029863),(1101,101165808476307),(1103,113259362263121),(1104,3959816206),(1105,136904768397462),(1107,563012081935835195),(1108,72845492303137862524829848),(1109,1121528811319943341),(1110,1294399),(1113,8929273574304798638249),(1115,1094501165839089841),(1118,1135041812513841332),(1121,842272647530389658),(1123,842274296932130951),(1124,1085495067438088337),(1126,118209849475219),(1127,114363102224523),(1129,1080990362393010288),(1130,9298280542513306992820),(1131,563016481593237564),(1133,8965946370125880074378),(1134,981870484633411611),(1135,927828394320986150),(1136,7248363579),(1138,14631419979),(1142,83022188568679),(1144,13824679951),(1145,43433930833951),(1146,576496490189676561),(1147,1121528814004347058),(1150,4612095881731566288927),(1153,1121530463808970936),(1154,8590901307),(1155,66498926925102680015872140),(1156,563012080190840864),(1159,87421711761561),(1160,72845418363038630533013646),(1161,623997044361407791257462661287),(1165,76473745650164369412497576),(1166,12685058214),(1167,562985691508981786),(1168,68723839295514),(1169,73146875104241776666738702),(1173,35736946614286),(1174,1121528813870096557),(1176,9187577548526832779416),(1177,1121528812259319953),(1178,1139543210835968173),(1179,896279553872953431),(1180,995410430440046736),(1182,1121528813870317752),(1183,74055635715979087561023695),(1184,6493974569610130817105),(1185,981886983952621703),(1186,66498483964537087903039633),(1187,321263112565330333312722423503567937839244),(1188,55617266144289887205113992),(1189,35738087579665),(1190,626472924107829047900176285865),(1196,927820696465055792),(1199,711612175994978342),(1200,702630265306365983),(1201,1139543209829400749),(1202,869293696008650897),(1203,596758433196655324194147631256),(1204,1089975026156241062),(1205,75264672153005564112576664),(1208,1094477524929470599),(1209,118209849327775),(1211,1117012018358452376),(1213,8117553796212875042955),(1214,9298280542513307066518),(1215,1040450275608486038),(1217,1089998117846769830),(1219,1035934029785268402),(1223,828761848379859091),(1226,1121528813870317761),(1227,9187582062570411303056),(1228,623997042553383650165720973468),(1229,126457193234599),(1231,1139542660073562256),(1233,1040432679663845514),(1234,87971601719431),(1235,8523364149783822516363),(1239,720663362091008139),(1241,106114953126033),(1244,68727060684817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b40bb85d90d81 0x160c0ac823f0106 0x56c41741978b7a 0x11120cbc083032e) (w 0x1fec15d8871041a 0x63c4b241c5847e 0x7b4119817488f3 0x160c2b8855f0452)) (q (w 0x1824200827e8467 0x6040c982930b76 0x11e415a823302de 0x7140b08197045a) (w 0x56411f80830452 0x1eb40e686c08467 0x8b40bb8233041a 0x56411f80830452))) (q (q (w 0x65c2b8825d0b06 0x20c11681770b7a 0x68c2cf8159047e 0x8fc38584088107) (w 0xe1404580aa832f 0x126c14288230436 0x2ae27485248117 0xad4144889902e9)) (q (w 0x65c0b1808b1366 0x21b4114874f0ff2 0x8b2045c083047e 0x144419e840b05fa) (w 0x7140ad823f0b3e 0x10bc04186490116 0x208c23182f300fa 0x8fc10687c91116)))) (q (q (q (w 0x192404581c50e9e 0x7543d641978106 0x65c0ba421b8512 0x20c324874f0436) (w 0x157c1038570832f 0x76c15a82630b06 0x7140b0815b032e 0x192411f808b03da)) (q (w 0x2ac15a408b8106 0x144c11d818f0302 0x1d3c11d81710157 0x65e04186490106) (w 0x160a0e2c6490105 0x267c43d81770d82 0x1eb40e684cd047e 0x68c4cf81750512))) (q (q (w 0x1d3c0e281970116 0xb8419e40838106 0x117c057819d0266 0x1eb43fd81cd03c2) (w 0x1d74481891d03f2 0x25433784c50856 0x20c11f886d045a 0x16c41ea855e8117)) (q (w 0x15941e341978b06 0xbe40cb858b0b72 0x4cc06680d10a1e 0xa1c0df867912ce) (w 0xdb426982b501b6 0x22c0ba887b03ae 0x25433789030eba 0x20c11f886d045a))))) (q (q (q (q (w 0x8d448e82b68117 0x22e0458646832f 0x65e0cb88810575 0x12bc0cec0d10b49) (w 0xa1c2dd827f12ce 0x5d40eb87ad037e 0x1d7406d823f1206 0x7160ac80950cde)) (q (w 0x65c0e281f908b5 0x8b404a866f1206 0x22c0ac823f10da 0x1e6a045c0830346) (w 0x83c451890308be 0x8fc11181f703f2 0x3541cf8654812b 0x34419a83bc832f))) (q (q (w 0x1a9c06d81970266 0x7163ff833a832f 0x65c00480c700da 0x2654481849d0d4e) (w 0x8a40b688f70032 0x25611f81e1012a 0x83410b89030e61 0x25611f80950f5a)) (q (w 0x2254269834502cd 0x6fc3f8877108ca 0x1eb40ba87d7125a 0x1fea0b3c881047e) (w 0x2560b380950dd2 0x2540b3c64702b1 0x1b22045c0830116 0x16e204ac1851336)))) (q (q (q (w 0x9541e3839104da 0x1f640b3419791ba 0x22e041808b03ba 0xefc35a83dd09e1) (w 0x81e36e806c83f3 0xb1c2a880b70b49 0x21dc1838207067e 0x127c1c5893f0072)) (q (w 0xfe414584f309e2 0x1e541a281f90f1a 0x218422383c3126a 0x1c3c0ac84cd056a) (w 0x5542b881610516 0xd6c44084cf07fa 0xe60aa828b0d72 0xe43288861056d))) (q (q (w 0x22cc0d440398516 0x133405bc6b902e2 0x89431241f98106 0x1b0c02941338266) (w 0x263c005822d025e 0x2152029c71d0266 0x4be03580cd099e 0x14e2df84c300a5)) (q (w 0xb5417c800f0b49 0x189422f833d0676 0x133c37e81a90b62 0x177c2b8812f00a6) (w 0x222c0e681e10a8a 0x16fc2af81f902ea 0x133443081a50b06 0x1d2c30d81a30072)))))) (q (q (q (q (q (w 0x24da007c0830116 0x14e19f85a510ee 0x4be01780310c0a 0x70c01e86cf00a5) (w 0x7042df85b1025e 0x22a4028816f02e6 0x8f426782c9068a 0x111c1e18289126a)) (q (w 0x186c007896303ae 0x22c1fe84cd0072 0xe32007c59f0106 0x8d4141829d02c2) (w 0x146268800e8073 0x261c45b86b10921 0x20a2029c23f0f5a 0x9cc0ba82270326))) (q (q (w 0x59c11f827504b6 0x18fc06a408389aa 0x58c0ad807700fa 0x2a03bc1e709ea) (w 0x24c130840b07ca 0x7540d9882907e2 0x8a40c1807702e6 0x14c18f823f044e)) (q (w 0x25f203bc7ad0d62 0x73403b80431012 0x14d426a80830f5a 0x1d3c2de859f0b86) (w 0x146007805102ce 0x21b403bc0430459 0x1354007407d847e 0x1f6c06d880a8117)))) (q (q (q (w 0xfe44ca8903104e 0x5d4139888d02da 0x11c114808b0ba6 0x8fc18f83fd1156) (w 0x59a028c051001e 0x3e028800f09a2 0x89a028c01512e1 0x74403d407780ee)) (q (w 0x15a40a1853c8117 0xaf2049c1490ab2 0x3f415c412f800e 0x50e28586608267) (w 0xa0a4c1df0335 0xa6c34541938c36 0x69615f85f68337 0x1cba0d4c31f08e5))) (q (q (w 0xa7c0e341b38eda 0x70e14f81ca8383 0xab20e3c9950d29 0xa7c2ef41d5895a) (w 0x20e13c808283f3 0x21a2103c6f904ed 0x121438a420f82ba 0x8ce27d8406844b)) (q (w 0xaa211ac29b054d 0xa6411dc2a10006 0x9662838258847b 0x181a12dc2391235) (w 0xb5411240cb8196 0x7e60e781f8844b 0x7340f081eb0a89 0x5d20f5c00f1116))))) (q (q (q (q (w 0x2de2668963016e 0x9760ad832b0ae1 0xac449a83410e8a 0xabc22384f1093e) (w 0x1d2c0f580b710c2 0x64c26884cd09ee 0x133c0ac88e50c92 0x9ce007832702ce)) (q (w 0x1e541a0825d06a5 0x5d4158893507c6 0x1ae43a581eb016e 0x9cc47284eb09de) (w 0x133c268800f064e 0x564324819309ee 0x5dc03b40b782ce 0x7343f081c9111e))) (q (q (w 0x2dc11f8289056a 0x5660b7817309ee 0x5640b3c5030b85 0x8fc0fa415987f6) (w 0x5d20c9c171016e 0x227c1f641eb84b6 0x221a0fac00f064e 0x1ecc25983ab129a)) (q (w 0x7d40ed815b02c6 0x8fc00781eb02e2 0xfec1c784f3016e 0x1c2c0c9817483d7) (w 0x8fc0f5831f0576 0x5640b383fb016e 0x7ae11f851282b3 0x144c0fac4f7109d)))) (q (q (q (w 0x97605b823f09a2 0x8fc21486090d11 0x74c12e4273816e 0x5d426882730a8e) (w 0x16ec3d9827284bb 0x8fc0ba825d03b6 0x112c27841db816e 0x8fc0b18931077a)) (q (w 0x96c213899f016e 0x126c3e48823050a 0x2dc11f81db02e2 0x9cc0c94163871e) (w 0x76e38581750327 0x58c18f825b8576 0x56405b823f02ce 0x8fc427807682b3))) (q (q (w 0x133449184f7016e 0x13dc14482b5039a 0x2dc11f815902e6 0x1d3a0acc5030b86) (w 0x1ebc3d0416389a2 0xc9c0b984cd10e6 0x8fc0688229001e 0x56c0c781e7016e)) (q (w 0x2dc11f80d1045a 0x124c03a819082cf 0xa240ba827302fe 0x8b40b387ad1116) (w 0x3c193815b01a2 0x1a3a03ac0b7047e 0x7c401584050596 0x2c22881ad03de))))))) (q (q (q (q (q (q (w 0x640bb81f50b7e 0x8a411385bb0926 0x7b40c38273119a 0xa2412a825702ea) (w 0x3c3d6888b04c6 0x1d3c27980b7047e 0x22842c140198b06 0x15c40798019039a)) (q (w 0x1d3c2c185a500ea 0x170a00cc15902c6 0xae15d836d03b6 0x2dc11f8019063e) (w 0x86c06c40198a06 0x3a03ac0b7001e 0x56c06c40f380ba 0x36600780f30ae2))) (q (q (w 0x3ce05b823f04b5 0x2dc11f80d90055 0x13442e1402b8a06 0x6628180190056) (w 0x16f2015c05b0a91 0x13dc34940198032 0xdb4079874e81b3 0x3ce05b823f063e)) (q (w 0x15c415a805901b1 0x1fe40aa828b0a8a 0x8fc007874f0abe 0x3cc0bb8019016e) (w 0x2dc03e81ea80b3 0x36401c855e81b3 0x6602c874f0032 0x2dc3ee824f0f59)))) (q (q (q (w 0x16626a86c48073 0x3ce2a285d910bd 0x1eb414480ab02e9 0x2dc11f87b31116) (w 0x56c35185708157 0x2ac0e6870b133e 0x7220aac583001e 0x5d406c817700ea)) (q (w 0x64c2c1829b02aa 0x1d626880ab039a 0x160c055c1e30b49 0x1f7c23e82230752) (w 0x5bc36287311336 0x6403a85bb02e6 0x36605b823f0a4a 0x8fc39887351225))) (q (q (w 0xa4a0aac075016e 0x15c426a858306ba 0x1eb415d800b0eca 0x5c40c7817f0d8a) (w 0x8fc00780d902aa 0x1d42dd85bd016e 0x134c36240d98032 0x2dc11f807502e2)) (q (w 0x5844b0857082b3 0x1bd4079815b02c7 0x12442c181678536 0x564398815503da) (w 0x8fc0bb80d90b62 0x170c2de800f016e 0x23b43da40d980ea 0x8b4313841d0ae2))))) (q (q (q (q (w 0x3c2dd80d910da 0x36600c80b7047e 0x26e42a281610351 0x160c2b888890abe) (w 0x21b403e862703da 0x16f405b823f001e 0x5d20aac0750b86 0x7f40fb858302ce)) (q (w 0x170c2de800f03da 0x2dc11f817700ea 0x73401c874a82b3 0x15c402e88f30386) (w 0x2c0ac8229018e 0x5540bb81810306 0x2dc11f800f01b2 0x149c43a852481b3))) (q (q (w 0xc9c0688229045a 0x1405b823f001e 0x2ac2dd415581b2 0x55400c85830157) (w 0x56600c846682ab 0x58619388e50341 0x15c414d815909a6 0x15142c185bb113e)) (q (w 0x55400783270b7a 0x14944cb805882ab 0x2dc11f815500ee 0x20c029405980ea) (w 0x58a029c0b700ea 0x21b40d4847103da 0x2662041c583016e 0x1c740b8816f0496)))) (q (q (q (w 0x14c2e18083030a 0x1403a80b700b2 0x1f4041405381b2 0x17644ac4059816e) (w 0xc9c2de85c300b2 0x3ca03ec075001e 0xa6c2de800f02ee 0x7ca041c07d0b06)) (q (w 0x137c07b83d708da 0x14840bd851709c6 0xacc2af853504da 0x8fc25885830106) (w 0x170c2de8181016e 0x1d400c805300fa 0x56c44f84568107 0xc7c2de800f064e))) (q (q (w 0x6403a85c30a6a 0x1f40c08039039a 0x6604180b700a6 0x73400c88ad12bd) (w 0x5dc0c080830072 0x66007805300fa 0x1f6c226816d08d1 0xff411f82bf05e2)) (q (w 0x10e201cc0b70032 0x3442b888f3039a 0x13141c18039077a 0x3c0e387f101b6) (w 0xc7c03b8177118e 0xff445580470452 0xe605b823f0032 0x15c42c1805d0335)))))) (q (q (q (q (q (w 0xaec00782eb02b6 0x160c14d80b7047e 0x217a023c03902ee 0xe42c185450536) (w 0x7840e68177001e 0x1cd2023c0470032 0x14e00c81d703ba 0x7b4029848d0f59)) (q (w 0x2dc01c858310da 0x85415a4053808e 0x160c11f805312d2 0x1642a2805b0072) (w 0x2dc00c83fd0b86 0x100a007c00f008e 0x16ec2df84010986 0x15c40b085448033))) (q (q (w 0x6ac3f640398b3e 0xbc09540478012 0x492017c11d022e 0x63c3994053837a) (w 0x1d6019811c80b3 0x1f60a081270289 0x20e2d880b10b3d 0x39a058c2470b85)) (q (w 0x17942e740b78176 0x36e478857081b3 0x162a04fc0bb013d 0x39e32b855704e2) (w 0x2692017c02f0249 0x177441240f382a6 0x5342a240f78702 0x1b6208bc55f0b26)))) (q (q (q (w 0x53616686a70a3a 0x1a7a0aac0a10885 0x12fc24341598912 0x56e3fe8201040a) (w 0x14e40b0c19f1255 0x13fa0b1c0550e92 0xda40b283f702b6 0x159a0adc7fd0402)) (q (w 0x13540ad856902c6 0x9143e24163801e 0x84c0744167818a 0x216c2ab416d81de) (w 0x3d646e858101ea 0x14b20b9c0370649 0x17ac311833d006e 0x61e122876082f7))) (q (q (w 0x1aea0c7c4d3023d 0x11ac3e14193800e 0x9ac266854e8337 0x14ea0d0c00f0a7a) (w 0x1c320d0c1a109aa 0x164a0d4c6110636 0x74c35781ab801e 0x6b63a785bd0abe)) (q (w 0xe920c6c3ff0319 0x160a0dec35f0762 0x52c2af41c7852a 0x74e38b871e8297) (w 0x164417d867d065d 0x76e12285da83af 0x60c20b8481045d 0x134c18341dd85b2))))) (q (q (q (q (w 0x774009833f0622 0x3c257859505b2 0x3c005858f0b32 0xc19381fe83bb) (w 0x1c6c0a341e1801e 0x24120f1c00f0282 0x1b8a0f3c57d0006 0x7740f041eb819a)) (q (w 0x13543e985a683bb 0x8c403b41ef83c2 0x2ac064858483e3 0xb12055c5a50006) (w 0x3b417884c70716 0x30404a83110f7a 0x5fc0c18015048a 0x460ed8011003a))) (q (q (w 0x2562c289090b95 0x16f4060c9090b85 0x108440640ed8b06 0x1cfa0edc5bd02ff) (w 0x8941e641f39072 0x60c00288510f3a 0xd54032833e83eb 0xef416183070e06)) (q (w 0x109c16c80050022 0x5fc0f981f5101a 0x89c23d84c683ff 0x1a140ff873f0306) (w 0x78c002800703ba 0x5fc0f981f50022 0x18e414b401183b6 0x1c0ee80110b4a)))) (q (q (q (w 0x5fc0f981f5000a 0x1a6a008c17f0b7a 0x3c055417f8026 0xc9c0d181ef0022) (w 0x76e22e85a48157 0x19e41e2819702c5 0x2b4115812303da 0x135422784c11286)) (q (w 0x203c1fb8461099a 0xbe417f8315062e 0x1b6c035801502d2 0x1edc1db83b306ae) (w 0x1adc41a884d0e4e 0x2ac40880d30dbe 0x2ae008800f000e 0x2ac1a287b71021))) (q (q (w 0x3c00185e08157 0x68c06485ba815b 0xc05585a5064e 0x19da055c011001e) (w 0x204416b80ab00d6 0x65e069883482c7 0x58c05741dd80ca 0x744003880f09aa)) (q (w 0x1b7c40880ab0b7a 0xc82055c1dd01a6 0x2be0078003064e 0x1b7c05783650155) (w 0x2ae00885bb01a6 0x2ac2d284af03c1 0x3c2c980110b76 0x2ae11b89488023)))))))) (q (q (q (q (q (q (q (w 0xc0402288cf007d 0x12d201fc0610e2e 0xc44162404580ce 0x34e21681b4815f) (w 0x2ba0b1c4cd0b85 0x1d641af80af85aa 0x77600786f8836b 0x8a20f1c2510821)) (q (w 0x10840dc41ed848a 0xccc20741f39082 0xa420fac70d0842 0x134c2df41ff925a) (w 0x536160814c840b 0x13620bdc2d502f5 0x13542df421388d6 0xe00780028437))) (q (q (w 0x70a111c8750749 0xc15641c382ee 0x64e0c985be844b 0x1162113c0031209) (w 0xc3da422b8006 0xc143d4897a845b 0xae01585a0846f 0x16fa101c46b0405)) (q (w 0x121c2df423f892e 0x93e23583f88497 0xaaa12ac4750b7d 0x11ac1b9425b8006) (w 0x9b61af85be84bb 0xdc2138c3630b7d 0x11ac1ba427388d6 0x9de1b585be84eb)))) (q (q (q (w 0x115a13cc3690b7d 0xc22a427f8006 0xa1600184de8507 0x16fa143c4950b7d) (w 0xc30c42018402 0xa2e23585988513 0x1972149c46b0c6d 0x11ac35a42958006)) (q (w 0xa6e23586e68533 0x16fa14ec46b0f1d 0xc37f429f8e46 0xa9e23587a28543) (w 0xf9a154c46b0f5d 0x11ac0c842ab88d6 0x82e235820a8323 0x17fa156c46b0f99))) (q (q (w 0x11ac3e042af88d6 0xace23586c48563 0x206a152c0030549 0x14642df42b58006) (w 0xae60018614856f 0x16aa15dc00311e9 0xc33842bd88d6 0xb2e23585a68593)) (q (w 0x17a216bc46b0b8d 0x236c2df42d988d6 0xbae21a85be85c3 0x8d2119c0030465) (w 0x11ac25b42358006 0xbce23583ca85e3 0x16fa17ec46b0945 0x1bcc2df411f823e))))) (q (q (q (q (w 0xc06235857e85ff 0xdda0eac00303a9 0x11ac45e431788d6 0x32600180c8863f) (w 0xc86235800308b5 0x2352195c3df0b7d 0x11ac06f432f88d6 0xcce235880e81bf)) (q (w 0x260a00cc46b0031 0xc08c435388d6 0x14602885be8007 0x16fa08cc46b06b1) (w 0x5942df4359889e 0x63e0c785be82cb 0x16fa0d0c1a10b7d 0x58c2df415b82b6))) (q (q (w 0x6d60da85be82c7 0x1f9a0dec1bd0b7d 0x9c2df435b88d6 0xd762d685be804f) (w 0x88a1afc0ed0b25 0x18bc28d80c5076e 0x1c3bf4223848a 0xbd400f43638012)) (q (w 0x7e17483bf0736 0xba619583f706b1 0x236046811d024d 0xb9613f82e50505) (w 0x25da17ac4ab0449 0x38c0404359857e 0xda60db829086cb 0xdae0ec804b0111)))) (q (q (q (w 0x164a1b6c00f028d 0x16f20a5c5510296 0x18840cd43718bea 0x1b442ce437381f2) (w 0x98c46b437581ce 0xe0e030800a86ef 0x135c13a438b8c06 0x11c33d438d8436)) (q (w 0x20541a940478586 0x17cc27e438f8dd6 0xe0c19f414d829a 0xe461ce8811012e) (w 0x16141ff84410505 0x68c25d4247848e 0x22843054283864e 0x8c41238283056e))) (q (q (w 0x1afc1f78665044a 0x164c19381a300aa 0x13f4062800f028e 0xadc2e842478436) (w 0xa542b5826b0462 0x154c2c38225047a 0x123c06282470b2e 0x86c27e800f0346)) (q (w 0x1064115423d864e 0x7040bb807b10ba 0x8f40bd83410cca 0x123c1ce80550436) (w 0x13f42b88391001e 0x12ac0cf8584847b 0xb5c2ca829503e2 0x8940bb84ab06b6)))))) (q (q (q (q (q (w 0xc9c0d186650382 0x123c11e8603001e 0x15c41c8800f09fa 0x1a4416b41f180aa) (w 0xa54118824f0fda 0x9b400783550b26 0xb0c3328177044a 0xe741c881f10582)) (q (w 0x1542b883270346 0x48c049423d866e 0x193419b42478282 0xcc0168247047a) (w 0xdec1bf8391001e 0xe74408806d03e2 0x12ac10d406d8722 0x1b419f41f18afa))) (q (q (w 0x8f617a821a80db 0x91e2a1804f0a75 0x2c2a38305047a 0x8f617c83270346) (w 0xa0e10d807705ad 0xa5625588a10b09 0x1ec11582330319 0x9b416286a705c6)) (q (w 0x5dc1418341052a 0x68c0fc872b044a 0xaec1048231064e 0xd0402b80730362) (w 0xd5c11e82b9039e 0x89402781f080e7 0x2c2ca83050b22 0xd5c19381a300e6)))) (q (q (q (w 0x11a039c2f9001e 0xa741a982930442 0x13c112857d0436 0xd5c19381a30b22) (w 0x1cc296830505f2 0xcf4188800f0c06 0xe7440880970ae2 0x1c040da404780da)) (q (w 0x73c395418d86a6 0x37c2a682248363 0x6c411082470436 0xc14023818d02ee) (w 0xc9c0d180730a5a 0x3c30182f906ae 0x20440368311067a 0x194c04b8571073a))) (q (q (w 0x11e036839d1022 0x25c1ce88110015 0x1644027857c80e7 0x51c1b8859281bf) (w 0xc9c0d1833d069a 0x18411880c5001e 0x1612039c073008e 0x12ac14185b3009e)) (q (w 0xc9c0d1818d044a 0x636136839d06ae 0x16f42dd841b0031 0x5dc3a384c90b82) (w 0x641c782d88033 0x93c1be839d031a 0x17c41a6834b04da 0x1cc17c8571067a))))) (q (q (q (q (w 0x1b4182804700c2 0x25c1ce88110016 0x442fc82248033 0x25c19381a301aa) (w 0x1a0a023c43d0032 0xb12036c36f0586 0xc44127870104e2 0x1b4009841702fe)) (q (w 0x25c023800b0026 0x48a009c8310032 0x12e2023c0310076 0x16442c0855d033e) (w 0x37a036c0f50792 0x57413182470572 0xec03680470252 0x3c1ab82f90062))) (q (q (w 0xdfc3468571106e 0x64009838d06de 0xe1c112403b812e 0x1b619381a30b4a) (w 0x7e425780010b21 0x68c02b819f044a 0x68412b4073864e 0x1cc2a1819f01f6)) (q (w 0x1fac03685a5001e 0x25c00c82750076 0x4e10285710026 0x169400984ad03c1) (w 0x6b42be40138032 0x12b41cc40198a7a 0xd5c05985a5040a 0xee00983a1058e)))) (q (q (q (w 0x18c2036c15d0f49 0x20ec1cc837d0e52 0xdbc2d28357058e 0x6c06a80b30076) (w 0x4e00983a1012e 0x6e1ba80e70af9 0x15ea01dc43f04fd 0x11c0a24073816a)) (q (w 0x9cc10240478282 0x37e0ce801281ab 0x8ea06ac0d506dd 0x164c19381a30d7a) (w 0x3441c680b50036 0x3c298814b012e 0xd7a073c013017a 0x39c13a83c10616))) (q (q (w 0x52c04b80d1071a 0x4c05e800f0a62 0x5761d6839281cf 0x25c073867b01a9) (w 0x4a06ac01301a2 0x10ea06ac0d501ca 0xcec13a82f9016a 0x160c0cf80690152)) (q (w 0x35404b80d1071a 0x33404b800b0026 0x1d0c0ae40a98026 0x143c353837906fa) (w 0x37c1ab80b30676 0x2f419386250152 0x25c00980d1019a 0x1d0c1dc822481ab))))))) (q (q (q (q (q (q (w 0xdbc160837d0366 0x68c19883050ebe 0x2c05480d1064e 0x35400980cd012e) (w 0x8c405640d5858e 0xe52073c7ed015b 0xde407383ad0772 0xc441a686a70282)) (q (w 0x2c06a833d0c7a 0x37c05486250b26 0xc9c00780bd019a 0x4c04b83570166) (w 0x92a04bc3a30027 0x97408f40a987ee 0x35621686128167 0x2ce16183db0165))) (q (q (w 0x188c23283150bc9 0x4c4bf40df82f6 0x5763db80e78eb2 0x9a4144417b9002) (w 0x39c2ee862282ff 0x4cc079860e831b 0x6861a88464833b 0x68e2148243065d)) (q (w 0x64a0d6c063027d 0x6c613c83a9059a 0x193a051c3610145 0x4cc3df415382a6) (w 0x31c07e8009000e 0x39c1d780ae81fb 0x3260ee80c8836b 0xad20f8c1dd0449)))) (q (q (q (w 0x1841f541f983ba 0x89619f83370746 0xb62119c4310d9d 0x75211dc0e7076e) (w 0x50435941d583ba 0x2e410081ec847b 0x7260ee81c8848f 0x96a0e5c1dd0395)) (q (w 0x774280424b83ba 0x96e0ee82a084af 0xc82006c1dd0019 0x774001427183ba) (w 0x3d609680f48007 0x77607383330e29 0x12942d286e50b11 0x81412781f1095a))) (q (q (w 0xde442b4273844e 0x53616a80e7029a 0x9cc13ac4ad0b49 0x536102814d09ae) (w 0x16ea139c01305e1 0x9c4102427f8956 0xc2a2414d829a 0x25446940038b26)) (q (w 0x12b425585a50d9e 0x8140f88033060a 0x1b3c2ca4095829a 0x15f411384ab0516) (w 0x3c1028305012a 0x3c08981450066 0x3c09d8144812b 0x1a404941138282))))) (q (q (q (q (w 0x24e007811300c2 0x18424782c90031 0x6c04a8093029a 0x8e440f4019801e) (w 0x7542d240939146 0x81418286cf012b 0x6610282710032 0x8dc15f82cd0449)) (q (w 0x141398113860a 0xb2c0f8413b840a 0x4ee102813b044b 0x80a11bc0950409) (w 0x5a41148127041a 0x93c3f1823b0332 0x18401680690026 0x1b3c073818d0226))) (q (q (w 0x64085813b046e 0x81400783050012 0x7c2009c4d7029a 0x133c009401985ae) (w 0x44e25581f08027 0x7c2027c357009d 0x50409e413b894e 0x44407f801a829b)) (q (w 0x80e2fc81f08037 0x92a11bc4a903e1 0x12a4113423b8462 0x6a43db87428497) (w 0xa0e0ef82e684e7 0x5b2145c1770391 0x2a0b6c0c30042 0x94409a84f90de2)))) (q (q (q (w 0x106c11541358b92 0x15140b0859284a3 0x45c08080550b06 0x7c20b0c00f00c6) (w 0xccc1d442938c16 0xc7403f4295874e 0x58409e4087810e 0x53a0b0c0cf0282)) (q (w 0x584007814d00c6 0x96c2e04063819e 0x51c10283b7019f 0x11120b0c063001e) (w 0xa760448127032a 0xb140ba82d305ed 0x202150c04d0096 0x29c15082b58dda))) (q (q (w 0x5840b680e901de 0x51430180c30042 0x18c0078141028e 0x50401082b482c3) (w 0x51c031800f0c06 0xdb215ac063001e 0x29c15042b780c6 0x840b680ef01d2)) (q (w 0xad415b80c30c06 0x514031800f0282 0x5d2150c063001e 0x30c1b581df0156) (w 0x1340a080210112 0xa8430181450bca 0x2252055c00f00c6 0x14028811d053a)))))) (q (q (q (q (q (w 0x20404481e5000e 0x180c0a2804d0282 0x1e1c17980b30156 0x2040328161000e) (w 0x179402681410042 0xa840078603028a 0x18c007814700c6 0x196007860280a3)) (q (w 0x840a340ab80c6 0x86031800f0156 0xf3c12e821b0119 0x1c94003800500fa) (w 0x6540ba81b7063a 0xb14043816d01de 0x3a405386ed034a 0x5140a380210186))) (q (q (w 0x504007860300a2 0x1c9416280b300c6 0x29c2f88007034a 0x840a080c301d2) (w 0x18c3018145028e 0x942055c051001e 0xb6c04385bb039a 0x841a08141002e)) (q (w 0x16f42f283b70b82 0x51c05583b106a2 0x3c03180510c06 0x51c06183a88167) (w 0x164a074c00f00c6 0x106c12c822b0546 0x17041d5834102c3 0xec41a885bd076e)))) (q (q (q (w 0x14430181470156 0xcca0b6c00f00c6 0x10da0d2c0b5099e 0x10cc20983f311ca) (w 0xa44043816f002a 0x48c052844106d2 0x5140108141023a 0x17c418e83b705de)) (q (w 0x180c1d883510b7a 0x5b42dd80050b86 0x1c02885dd034a 0x2ac2f280b301d2) (w 0x860078063028e 0x122c23783f3102d 0x16ec0108205094a 0xd5c0d285c302da))) (q (q (w 0x170400380b301d2 0x2ac1d88351076e 0x3c0288603028e 0xbfc2dd402180c6) (w 0x17041d5834102c2 0x180c1a885bd076e 0x51c02880ab0762 0x21e031800f0042)) (q (w 0x21c2dd83330ed5 0x1c01084d702c2 0x17041d580c30682 0xec41a885bd076e) (w 0x14430181470156 0xea2010c00f00c6 0x5842dd82db0ef6 0x30c1a0800709ae))))) (q (q (q (q (w 0x16f41db85c10756 0x14430183b106a2 0x3c03181470156 0x13c412b85c2810f) (w 0x21c04682050532 0xc6c010812b014a 0xedc2f285c1063a 0x51c0a280ab0bba)) (q (w 0x504002806300a2 0xddc0934021801e 0x5140a080410216 0x41c1e840518c06) (w 0x2504229406386ce 0xa6c317841901c2 0x16f402885c1076e 0xda414881bf0342))) (q (q (w 0xf6409380a5055a 0x2c020810b00da 0x840a0820500c6 0x3c3018145028e) (w 0x3143d8405189b6 0x129425585c10b76 0x1ea4009818f03e2 0x5140a380210016)) (q (w 0x1092031c051001e 0x2ec05087a90bca 0x51c02883db00c6 0x4c40078603028a) (w 0x49c052836880a3 0x16f2031c04100da 0xd041a881cd0c82 0xb14012808100fe)))) (q (q (q (w 0x10401b830307b2 0x180c0a281470282 0x9406c407f801e 0x14a043c3db0f52) (w 0x27c0438125041a 0x1fc00580a106ce 0x5140a380210282 0x187426d800f0c06)) (q (w 0x3c0a280510262 0x1ab40a740518042 0x504270800f121e 0x11dc09b405380a2) (w 0x14c0a58117017e 0x5042708021001e 0x84028862b00a2 0x226c20682ea80a3))) (q (q (w 0x14e0c983a90bf6 0x14a03fc0bf0299 0x89a029c09b0132 0xedc2e08053094a) (w 0x26c03f80670f16 0x160c02881410236 0x3c0a580bf022e 0x3c0a581410c2e)) (q (w 0x14c02f813c80a7 0x3c0a580bf022e 0x1fe0a980538282 0x26bc010823d0015) (w 0x3c0a780bf0282 0x972029c05300fe 0xb0c18c831d0692 0x16c41a0832880ff))))))))) (q (q (q (q (q (q (q (q (w 0x21e163859f00a2 0x236147828d02e9 0x1fe03f809b04b9 0x16f42e188a70b61) (w 0x5041d4807f016a 0xec43018351028a 0x31400781470bca 0x21c2cf858300a2)) (q (w 0x1fe0078053028e 0x1e5a04fc26d0745 0x14c0a3808700fe 0x3140de407f801e) (w 0xa1c05440878956 0x21c11340a984da 0x17c42f280e70b76 0x51c3018583068e))) (q (q (w 0x1fe03f8053001e 0x1702043c2790749 0x164a055c5bb0276 0x2ce245828504d6) (w 0x170c37581590b79 0x940ba878d1222 0x50403088530046 0xf4c3018145028e)) (q (w 0x2c05d8086817f 0x8408f835d017e 0x21e0078147076e 0x1cdc061c24902e9) (w 0x2ec050866b01d6 0x92431740e1876e 0x2fc01f8803093a 0xc0449980e10016)))) (q (q (q (w 0x51401082ab0f1a 0x5040a383b70c06 0xbf205fc087001e 0x9406c80e1818a) (w 0x21c05f872d057e 0xedc30181450042 0x21e0078141028e 0xc5a05fc02101c1)) (q (w 0x2843358527084a 0x51401080bf0176 0x3c0a383b70c06 0xb1404d8944817f) (w 0x2ec050866b074a 0x464163875281c3 0x3a625583a5074e 0xbc10b808d06d1))) (q (q (w 0x3a406e80d70c5e 0x214c042802307ea 0x384005838b0082 0x51401080bf0556) (w 0x51c1db85bb0c06 0x2ac0078141010e 0x2fe028805300fe 0x6ec05380790589)) (q (w 0x18c0ba812b10ce 0x214011802506d2 0x2c1c5804110a6 0x180c0a281470282) (w 0x2ec0d880e080f3 0xda403a808481bb 0x1b6020802f00da 0x224040807500c5))))) (q (q (q (q (w 0x3141d382df05da 0x37400580790082 0x21c05f80b506ba 0x180c0a280510042) (w 0x50403f8147076e 0x18e055800f00a6 0x8441b480710109 0xe94075809b0242)) (q (w 0x2403f80210282 0x14c00780a10176 0xedc12b85c080e3 0xc4c0c6811f00e2) (w 0x1e3416285c3009a 0x1c6031866b00a2 0x238203cc3b50849 0xbec043c325087e))) (q (q (w 0x16c400483090137 0x48c40985830b3e 0x1e41628071009a 0x2ec03f80510282) (w 0x180c05080630cd6 0x3c0a28053001e 0x59c158407180a6 0x47c153878d019e)) (q (w 0x39c0078051028a 0x1b203cc05300c6 0x3ac0178211011a 0x1f441d2825d014e) (w 0x1fc0288141018a 0x1c40058603028a 0x1e4007802100a6 0x27e384809e80db)))) (q (q (q (w 0x3ac04f80870589 0x5d417d82170422 0x2140118025036e 0x11c01780750102) (w 0x160c03f81410246 0x39c2cf80510b62 0x1c4005804100c6 0x14c30181450042)) (q (w 0xbe0368079001e 0x2040e680551141 0x1fc0a080d70112 0x1c400580410b06) (w 0x51401786030042 0x3ba036c053001e 0x21e0118089032a 0xda40df81730109))) (q (q (w 0xb14043808d02ea 0x50403683a705a2 0x2c020806300fe 0x1e4301802100e2) (w 0x51401780a7014a 0x251a036c053001e 0x940ba82c50376 0x1d404080850046)) (q (w 0x294053806d00fa 0x2c0208079005e 0x3c0a081450c06 0x1fc02980510042) (w 0x1d41b2402580e2 0x5140a0807d0256 0x96c08f402f8c06 0x1fc01786d5031a)))))) (q (q (q (q (q (w 0x170402883b500c6 0x1c40058041076e 0x9430181450042 0x170a017c00f00a6) (w 0x5141e9878d0d32 0x51402085830136 0x854107406d8c06 0x1d42cf806d023e)) (q (w 0x1fc02a838b006e 0xb1402885b10b06 0xedc2e083b1076a 0x51401080710016) (w 0x3c02980250c06 0x26a01bc02f04c6 0x1042d8811f008e 0x3c2cf8603028a))) (q (q (w 0x3c21f80b280eb 0x104023832480f3 0x1b2023c603028a 0x1d403c80470daa) (w 0x8c071808d0b86 0xdc05780810b3e 0x1704020802f04c6 0x160c2d8800b058a)) (q (w 0xed41db81450c06 0x50403880250762 0x14c0288021001e 0x14c0a3806300fe) (w 0xbe10d8025801e 0xde052827b0241 0xedc2cf81f90b81 0xf841d286d7007e)))) (q (q (q (w 0x134406285b104ba 0x49c09080a709ae 0x9f40aa800b0212 0x9401081410096) (w 0x3c3018145028e 0x1640c54047805e 0x50409380c50fa2 0x77c18640518046)) (q (w 0x14c46b85bc80a7 0x5041db85e50b82 0x11c0ba8023005e 0x170c1318603028e) (w 0x3c0a280250502 0xbc06287d0805f 0xdc0ba860300a2 0x3c0a381450212))) (q (q (w 0xbe0238141004a 0x8c05b8195083d 0x28401b812302ea 0xbc00581050176) (w 0x51c01280210282 0x11c0078603028a 0x5d40fd80a2805f 0x2842128023058a)) (q (w 0x179406c81050176 0xbc020804d0016 0x51c0a28603008e 0x94010800f0282) (w 0x50409a81168043 0x8e0128021001e 0x8c080864f029d 0x50400780250042))))) (q (q (q (q (w 0x8e06d80828043 0x7dc0ba80990ccd 0x7c2012c00b011e 0x25ac49e402f857a) (w 0xe0448340379206 0x12c39b892d053e 0x2e4083879e8083 0x16ea023c2770402)) (q (w 0x22c0e4404b8192 0x12942e040518396 0xfec000858280a7 0x166067805d0b62) (w 0x842d282370b81 0x1b612d858880c7 0x2d40368053044d 0x16602c859e80db))) (q (q (w 0xb0c17c804f0e99 0xb543408623057e 0xd3435e8090809f 0x1642c9812d009e) (w 0x18b411340598b06 0x166a038c19f11fa 0x1642d280710496 0x1662d8806d0b06)) (q (w 0x160c0108631044d 0x16d41fd818880db 0x33c02c85a10b0e 0x50c135816280e3) (w 0x1c606780710b06 0x744006c00d07dd 0x50c13382650d4a 0x1642de858307f6)))) (q (q (q (w 0xc4094855e80eb 0x8cc131826910ce 0xe1402a82890d9e 0x177404885f10002) (w 0xb540b2804f03a2 0x1d425485a501ce 0xfec09685bd0b06 0x603880cf00b2)) (q (w 0x16c2018c0b50bad 0x1b42c981f10002 0x13e0bb82068003 0x600080cf0409) (w 0x62023c0470015 0x414940598002 0x16dc09d85b280db 0x164018407181f6))) (q (q (w 0x1d602c80b48063 0x1d42e584a7044d 0xc603680010062 0x16ea02cc0590409) (w 0x9ac0f140758276 0x4036807100ea 0xb12018c0590062 0x79a02cc5e50d8e)) (q (w 0x600080310906 0xb12018c0210405 0x237a036c7b70482 0x1e4c03681a9039a) (w 0x43148177025a 0x1c34343893c80db 0x10840dc81f30c42 0x1c4036821280e3))))))) (q (q (q (q (q (q (w 0x5d2036c001049e 0x108442082830f92 0x6e41d7824080e3 0x1c6210807106a2) (w 0x4127806d0426 0x9e069802680db 0x8fc2628231038d 0x7fc3c2817c80eb)) (q (w 0xc8c3b3816900ea 0x1c44161870d039a 0x131203ac421016a 0x3e203cc23f0492) (w 0x5d4126890304aa 0x170c03a83b700f2 0x4b44208423004e 0x9e00080b50842))) (q (q (w 0x4b401383410071 0x8ec262402780da 0xa0c0e68175047e 0x1b421088410e1a) (w 0x8a013c0270002 0x8e09680270682 0x36c0e8819f0381 0x8c2de8583025a)) (q (w 0x9e11c87f48047 0x2d42e1826b0e81 0x8c13885b10b06 0x1edc18f83a48047) (w 0x66a01cc1a904e6 0x70c314406d8766 0x4b406d824f033e 0x30203ac5830002)))) (q (q (q (w 0x8c03a85bd099e 0x8c10282710b06 0x1c612780708047 0xefa03ac2870ea1) (w 0x1c541bc86a701be 0x16203cc0e70ce6 0xb1416685e5012e 0x1f601085a480b3)) (q (w 0x1f202cc1bd00b1 0x2064061407f83aa 0xb92040c7bd127a 0xb12041c44104de) (w 0xafc0da4085859e 0x19a4162408782ba 0xa5a036c06d0f6e 0x42ba85690af2))) (q (q (w 0x3cc3b14089801e 0x1b32045c0cd035a 0xa22046c0c70402 0x2c38f80ff0ac6) (w 0x17e40e8815b01a2 0x2240f8856b0c16 0xce2047c1ab0032 0xd642f1801f060e)) (q (w 0x1adc102811b02a2 0x1aa40f885f91022 0x1c066806b0dc6 0x22400c808f000a) (w 0x15e40f040198062 0x5aa00fc00f0002 0x4f41a6834500b2 0x1c7c03481d301fe))))) (q (q (q (q (w 0x17e40ad80d10016 0x6400781e105ae 0x17e40f04019803e 0x7c00c806b032e) (w 0x3c00085708033 0x269c35584b48003 0x18c400fc0d102b6 0x400c80cf03e2)) (q (w 0x45c1a1814a8033 0x18cc00540318282 0x50438d8031112e 0x3c08985948063) (w 0x1614255829680b3 0x99c006406b8b0e 0x7440cf828904ca 0x1ac0f888d30956))) (q (q (w 0x166102800d80b2 0x744058800d0169 0x1742035c1ab0b06 0x1ec1cb80b5123e) (w 0x1640d5858300d6 0x24240394059801a 0x1642b385690aea 0x20a02cc00f001a)) (q (w 0x154028406b8412 0x169434881b502ee 0x6412784ad0f72 0x2d402c81ab03e2) (w 0xcf401f808480a3 0x14406040598be2 0x1462de81ab0b06 0x1f425682270b05)))) (q (q (q (w 0x1f203dc05100e7 0x4c023404b8096 0x91c0054047828e 0x640088051028e) (w 0x1d402c4083801e 0x914301808300c2 0x3c00c8051028e 0x146028807b0096)) (q (w 0x78202cc0550675 0x5ec04a407b84fe 0x1ee00c805100f6 0x2a4136821f0749) (w 0x200c3db8287098e 0x252c01f854e8107 0x2212042c59d0016 0x11242a181cd00ae))) (q (q (w 0x2c0ba819f007e 0xe2202bc3450586 0x5bc12180d50522 0x2c02b8049007e) (w 0x248407880fb01ea 0x20c1a280850356 0x160c0f081db02b6 0x3c05a820505d2)) (q (w 0x1ec02880190022 0x1261a681c4807f 0x7343ff80591109 0x15e21081a9068a) (w 0x15c388834d0005 0x67c2e1859304d6 0xfc21080b50b06 0x64028800f00f6)))))) (q (q (q (q (q (w 0x94c39740038ae2 0x55c350843f05f2 0xba439b8174807f 0x67c01f804700ea) (w 0x51401080110b76 0x24cc1a68147048a 0xd3c095403f8c06 0x2040ba8219009a)) (q (w 0xeec49e890301ee 0x24cc01f84211082 0x180c2c18245069a 0x1440078147028a) (w 0xe00181410032 0x1814078801b0469 0xc03481ab01a2 0x3405a85830016))) (q (q (w 0x76c00780190022 0x34008808d03e2 0x1c52006c0030032 0x3440ee401b81a2) (w 0x133c0f884ad0b4a 0xfe001800d016a 0xfe01f80ed0355 0x23344b9802502d5)) (q (w 0x1fbc1b180450da6 0x1cec06380090022 0x3c05a824f012a 0xc01f8019001a) (w 0x93c369809c801b 0xd7a00dc01f0036 0x74a006c00f001a 0x56c0058083068a)))) (q (q (q (w 0x2d42d2801101a2 0x16ec0f084ab095e 0x7e0018019001a 0x960e686bd0e19) (w 0x200c11882871205 0x170c1358057054a 0x169401281d5016a 0x164c0cf801f02f6)) (q (w 0x64007800d0b06 0xe00780030062 0x3c0d580230ae1 0x3c411a400d8006) (w 0x5e4015832c8033 0x133c058401f8b42 0x8e00785930b06 0x5e42a2805b0659))) (q (q (w 0x5fc2af40258b3e 0xa5416380248057 0x8c01580fd02a6 0x34001858301a2) (w 0x16f4007859303a2 0x2d40584023812a 0x16f40e880230b06 0x82a011c00f0b26)) (q (w 0x32c14a82fd003a 0x96165800301a2 0x8a015c1330c1d 0x12c011403180c6) (w 0x1160398022807f 0x8416e884b0b05 0x170c22081870006 0x16f401f8045016a))))) (q (q (q (q (w 0x8c0078031028e 0xc2c1819f009e 0x2a01fc00f0b7a 0x185c416889b0066) (w 0x6740a54033848a 0x1160a089a50066 0x20b417083e9055d 0x243c07f8245017a)) (q (w 0x11408b814f112e 0xc401f8141001e 0x1fc00640238046 0x1040a481748063) (w 0x12bc113403f8656 0x51c2c1803f0b76 0x1f40328031028a 0x3c000800d0282))) (q (q (w 0x54401940018046 0x1d1449c851e801b 0xb40ba8841125a 0x1ec40c0813f1146) (w 0x64410580ff0842 0x8c0a980d10016 0x3404a800301fa 0x7c2006c001019e)) (q (w 0xabc09f8103004a 0x3f400682a9019a 0x1812006c0010006 0x161432c82af0032) (w 0x12ac06880cb0b2a 0xc00781f10596 0x89200cc001001a 0x1ba00cc0190042)))) (q (q (q (w 0x5ac2a5813d0012 0x860688003001e 0xe40d181d902e9 0x344451800300e2) (w 0x10840f884ad0b4a 0x406780190046 0x12b42d282230042 0x33c00082a903e2)) (q (w 0x814006c019001a 0x4045802a8033 0x167c0af85448003 0xc00081ab0b06) (w 0x2d400c817d0032 0x1344000c00d0006 0x3626b80008007 0x200cc27b0001))) (q (q (w 0x454000402184be 0x9608880008047 0x2015c10d0001 0x86c000403184c2) (w 0xfe0fe80008067 0x2020c27d0001 0x230c00040458fe6 0x12e0978000808f)) (q (w 0x2026c1af0001 0x1dc000404f9066 0x10e021800080a3 0x202bc47f0001) (w 0x18d4000405983de 0x6187800080b7 0x5d2031c1d70b19 0x145200cc0410032)))))))) (q (q (q (q (q (w 0xa2c0284065849e 0x142038c3ef0462 0x132039c2430302 0x12ac11640758eee) (w 0x1c203bc5950b1a 0xfba02ec1d100ba 0x1ae0e882c900d6 0x163202ec05d0355)) (q (w 0xfec2d1800f00d6 0x176001805d0962 0x7c4255806b0b95 0x3c258805d00ee) (w 0x1762de80cf0006 0x15c2035c06b0b5d 0x76446f405d80ba 0xcbc1108039039a))) (q (q (w 0xdcc0bb809302ea 0x10843148073104e 0x9c402e824f0006 0x1760f08039819e) (w 0x1ac038c7990d21 0x12ac25684b103a2 0x1ae001824f0356 0x664247804d0705)) (q (w 0x39c04387e300e2 0x44007806b0b52 0x9d2026c24f095a 0x1360268055010e) (w 0x172035c21d0061 0x1502026c039009a 0x1c60e681cf1192 0x199402a80490ad9)))) (q (q (q (w 0x18a40bd817700e2 0x12b4001804d0842 0xe4127805d0356 0xacc0b881848093) (w 0x17141f7823100a2 0x4425581ab0006 0x13602e80490072 0x151a038c34d0a55)) (q (w 0x2c03880778576 0x1da038c0110096 0x5d4014807100c2 0x8c41218239048a) (w 0xa6008804b0016 0x1fc40c28171065d 0xc014806180a2 0x2c00982ab009a))) (q (q (w 0x6ac02482cb0096 0xe4008805d0956 0x4c02981e08027 0x4e03f85710072) (w 0x7a014c2db0529 0x10416380570076 0x5ac0238175008a 0x7a424781790f8e)) (q (w 0x2c02f8035005a 0x1cc06886050a96 0x6aa00fc4ad0b4a 0x31c114823107de) (w 0x7e00f803f0b7a 0x10540cc87ab00c9 0x60c4d1810f002e 0x4c00f8005000e))))) (q (q (q (q (w 0x7c425585bb03e2 0x2c01485a4800b 0x16ec256801301ca 0x8c01581f10956) (w 0x160098005004a 0x1c7c005801b0095 0x78200dc01101a2 0x14009801b04ea)) (q (w 0x94015800a803f 0x4c0028011003e 0xcba002c0cf00fe 0x5ac451801900d6) (w 0x1f1c3148421006a 0xbf400586e100e6 0x4606881390c0a 0x1c1c210850502e9))) (q (q (w 0x12c013806d00de 0x140088009007e 0x26009860501a2 0x167c2e081f90b61) (w 0x34001824f0012 0x93c1b982248013 0xbc00480050006 0x2b403140098012)) (q (w 0xbc127837300a2 0x15400b8015052a 0x1c06681ad027e 0x4c00680030012) (w 0x3940094007800a 0x88401b832e8013 0x3631487b90842 0xc40ba804102d5)))) (q (q (q (w 0xf411c8243069a 0xcd428780610366 0xc0178043001a 0x2f4004805b00d2) (w 0x93c002801301a2 0x73403a4009800e 0x6c0d5807903e2 0x1c7c000800b0d9a)) (q (w 0x69c00c804e801b 0x1c640f681f502d6 0x1b34005800d005e 0x4fc09c800100ce) (w 0x4c12780090e3e 0x1c0f58007000a 0xa400540018026 0xac011802501a2))) (q (q (w 0x1c1b9802e800f 0x4c00080050006 0x841174003849e 0x2c0118295003a) (w 0x4c068802b004a 0xc11280058002 0x1402c800a8007 0x4012802b0006)) (w 0xcc007807f0026 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h87 h91 h95 h112 h117 h125 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u23 := (R (R (R Z4025 u48 48) u87 87) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u55 := (R u63 (R u53 (R u23 Z2821 23) 53) 63)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1277 91),(R (R Z2615 u55 55) u179 179),(R u1 Z9 1)⟩,⟨Z401,Z1536,(R u125 Z2956 125),Z401⟩,⟨Z647,Z1882,(R u63 Z3265 63),Z647⟩,⟨(R u91 Z952 91),(R u98 Z2154 98),Z4055,(R u91 Z952 91)⟩⟩,⟨⟨Z172,(R u91 Z1375 91),Z2678,Z172⟩,⟨Z486,Z1606,(R Z3016 u114 114),Z486⟩,⟨Z718,(R u98 Z1949 98),Z3561,Z718⟩,⟨(R u53 Z1043 53),Z2211,Z4110,(R u53 Z1043 53)⟩⟩,⟨⟨Z275,(R u91 Z1428 91),(R u53 Z2755 53),Z275⟩,⟨(R u91 Z546 91),(R u98 Z1736 98),Z3117,(R u91 Z546 91)⟩,⟨Z777,Z2011,Z3907,Z777⟩,⟨(R u82 Z1121 82),Z2276,(R (R Z4139 u48 48) u112 112),(R u82 Z1121 82)⟩⟩,⟨⟨Z330,(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),Z330⟩,⟨Z605,(R Z1796 u97 97),(R (R Z3200 u61 61) u190 190),Z605⟩,⟨Z817,Z2094,Z3955,Z817⟩,⟨Z1228,(R Z2376 u112 112),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1299 18),Z2624,(R u65 Z28 65)⟩,⟨Z405,Z1541,Z2965,Z405⟩,⟨Z652,(R (R Z1904 u97 97) u117 117),(R u63 Z3271 63),Z652⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z4063,(R u18 Z971 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2682,(R Z191 u66 66)⟩,⟨(R Z506 u66 66),(R Z1630 u160 160),(R u63 Z3024 63),(R Z506 u66 66)⟩,⟨Z722,(R (R Z1979 u55 55) u167 167),Z3756,Z722⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R (R Z2222 u111 111) u123 123),Z4120,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z282,Z1436,Z2795,Z282⟩,⟨Z551,Z1763,(R Z3121 u123 123),Z551⟩,⟨Z785,Z2043,Z3914,Z785⟩,⟨(R (R (R u23 Z1154 23) u55 55) u151 151),(R (R Z2302 u61 61) u173 173),Z4156,(R (R (R u23 Z1154 23) u55 55) u151 151)⟩⟩,⟨⟨Z341,Z1503,(R Z2911 u128 128),Z341⟩,⟨Z613,(R u98 Z1827 98),(R u125 Z3210 125),Z613⟩,⟨(R Z828 u112 112),Z2106,Z3966,(R Z828 u112 112)⟩,⟨(R Z1232 u87 87),(R u63 Z2396 63),(R Z1232 u87 87),(R Z1232 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),(R u65 Z117 65)⟩,⟨(R u65 Z441 65),Z1548,(R Z2991 u50 50),(R u65 Z441 65)⟩,⟨Z658,(R u98 Z1932 98),Z3325,Z658⟩,⟨(R u82 Z998 82),(R Z2191 u171 171),Z4069,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R Z2697 u114 114),(R u65 Z227 65)⟩,⟨(R Z511 u66 66),Z1649,Z3071,(R Z511 u66 66)⟩,⟨Z752,Z1985,Z3849,Z752⟩,⟨(R u18 Z1093 18),Z2253,(R (R Z4124 u48 48) u112 112),(R u18 Z1093 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1447,Z2877,(R Z295 u66 66)⟩,⟨(R u91 Z557 91),Z1780,(R u127 (R u125 Z3154 125) 127),(R u91 Z557 91)⟩,⟨Z804,Z2056,(R (R Z3931 u48 48) u112 112),Z804⟩,⟨(R u23 Z1191 23),(R Z2324 u111 111),Z4164,(R u23 Z1191 23)⟩⟩,⟨⟨(R Z352 u87 87),Z1516,(R (R Z2934 u61 61) u185 185),(R Z352 u87 87)⟩,⟨Z618,(R u98 Z1837 98),(R Z3229 u128 128),Z618⟩,⟨(R u82 Z907 82),(R Z2114 u97 97),(R (R Z3972 u48 48) u112 112),(R u82 Z907 82)⟩,⟨Z1254,(R u63 Z2402 63),Z1254,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1334 82),Z2647,(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R u63 Z1563 63),Z3003,(R u65 Z449 65)⟩,⟨Z668,(R u98 Z1942 98),Z3496,Z668⟩,⟨(R u82 Z1011 82),(R Z2196 u171 171),Z4076,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1424 91),(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),(R u65 Z237 65)⟩,⟨(R u91 Z541 91),(R (R Z1656 u95 95) u128 128),(R Z3096 u188 188),(R u91 Z541 91)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2006 u111 111),Z3897,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2265,Z4132,(R u82 Z1114 82)⟩⟩,⟨⟨Z309,(R (R Z1473 u61 61) u157 157),(R (R Z2884 u55 55) u184 184),Z309⟩,⟨Z594,Z1791,(R u125 (R Z3175 u117 117) 125),Z594⟩,⟨Z809,Z2076,Z3946,Z809⟩,⟨Z1224,Z2362,Z1224,Z1224⟩⟩,⟨⟨Z391,Z1530,(R u125 Z2945 125),Z391⟩,⟨Z628,Z1852,(R u63 Z3242 63),Z628⟩,⟨(R u23 Z924 23),(R u98 Z2145 98),Z3979,(R u23 Z924 23)⟩,⟨(R u91 Z1265 91),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u91 Z1265 91),(R u91 Z1265 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R (R Z2616 u55 55) u179 179),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,Z1538,(R u125 Z2957 125),Z402⟩,⟨Z648,Z1887,(R u63 Z3266 63),Z648⟩,⟨(R u91 Z963 91),(R u98 Z2157 98),(R (R Z4056 u48 48) u112 112),(R u91 Z963 91)⟩⟩,⟨⟨Z184,(R u91 Z1381 91),Z2679,Z184⟩,⟨Z489,Z1623,(R Z3017 u114 114),Z489⟩,⟨Z719,(R u98 Z1950 98),Z3613,Z719⟩,⟨Z1057,(R (R Z2217 u111 111) u123 123),Z4113,Z1057⟩⟩,⟨⟨Z276,(R u91 Z1429 91),(R Z2779 u50 50),Z276⟩,⟨Z547,(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),Z547⟩,⟨Z779,Z2021,Z3908,Z779⟩,⟨Z1126,(R (R Z2297 u61 61) u173 173),(R (R Z4140 u48 48) u112 112),Z1126⟩⟩,⟨⟨Z331,Z1500,(R (R Z2907 u119 119) u128 128),Z331⟩,⟨Z606,Z1799,(R (R Z3201 u61 61) u190 190),Z606⟩,⟨Z820,Z2096,Z3959,Z820⟩,⟨(R Z1229 u87 87),(R Z2378 u112 112),(R Z1229 u87 87),(R Z1229 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1316 82),Z2630,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z434 65),Z1542,Z2966,(R u65 Z434 65)⟩,⟨Z653,Z1905,(R u63 Z3273 63),Z653⟩,⟨(R u18 Z972 18),(R u98 Z2163 98),Z4064,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R (R u91 Z1391 91) u123 123),Z2690,Z194⟩,⟨(R Z507 u66 66),(R Z1631 u160 160),(R u63 Z3029 63),(R Z507 u66 66)⟩,⟨Z723,(R (R Z1982 u55 55) u167 167),Z3800,Z723⟩,⟨Z1076,Z2223,Z4121,Z1076⟩⟩,⟨⟨Z287,Z1438,(R (R Z2802 u114 114) u117 117),Z287⟩,⟨(R u91 Z554 91),Z1765,(R (R Z3122 u123 123) u128 128),(R u91 Z554 91)⟩,⟨Z789,Z2044,Z3915,Z789⟩,⟨(R (R (R u23 Z1155 23) u55 55) u151 151),(R u125 Z2308 125),Z4157,(R (R (R u23 Z1155 23) u55 55) u151 151)⟩⟩,⟨⟨Z344,Z1504,Z2912,Z344⟩,⟨Z614,(R u98 Z1828 98),(R u125 Z3211 125),Z614⟩,⟨(R Z829 u112 112),Z2109,Z3969,(R Z829 u112 112)⟩,⟨(R Z1233 u87 87),(R u63 Z2398 63),(R Z1233 u87 87),(R Z1233 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),(R Z2644 u123 123),(R u65 Z125 65)⟩,⟨(R u65 Z443 65),Z1551,Z2992,(R u65 Z443 65)⟩,⟨Z659,(R u98 Z1936 98),Z3328,Z659⟩,⟨(R u82 Z1000 82),(R Z2192 u171 171),(R (R Z4070 u48 48) u112 112),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R Z2699 u114 114),(R u65 Z231 65)⟩,⟨Z512,(R Z1653 u95 95),Z3080,Z512⟩,⟨Z755,Z1991,Z3866,Z755⟩,⟨(R u82 Z1103 82),Z2257,Z4127,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1469 u61 61) u157 157),(R (R Z2880 u55 55) u184 184),(R Z299 u66 66)⟩,⟨(R u91 Z558 91),Z1781,(R u127 (R u125 Z3162 125) 127),(R u91 Z558 91)⟩,⟨Z805,(R Z2059 u112 112),Z3936,Z805⟩,⟨(R u23 Z1192 23),Z2329,Z4165,(R u23 Z1192 23)⟩⟩,⟨⟨(R Z377 u136 136),Z1527,(R (R Z2938 u61 61) u185 185),(R Z377 u136 136)⟩,⟨Z621,(R u98 Z1839 98),(R u63 Z3233 63),Z621⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3975,(R u82 Z910 82)⟩,⟨(R (R Z1259 u17 17) u27 27),Z2488,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1337,Z2652,(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R u63 (R u23 Z1568 23) 63),Z3004,(R u65 Z450 65)⟩,⟨Z669,(R u98 Z1943 98),Z3498,Z669⟩,⟨Z1021,Z2198,Z4077,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1425 91),(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),(R u65 Z238 65)⟩,⟨Z542,(R (R Z1657 u95 95) u128 128),Z3111,Z542⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3902,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2269,(R (R Z4135 u48 48) u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u125 Z1480 125),Z2897,(R u23 Z310 23)⟩,⟨Z598,Z1792,Z3177,Z598⟩,⟨Z811,Z2083,Z3950,Z811⟩,⟨Z1225,Z2364,Z1225,Z1225⟩⟩,⟨⟨Z398,Z1532,Z2947,Z398⟩,⟨Z634,(R u53 Z1866 53),(R u63 Z3243 63),Z634⟩,⟨(R u23 Z936 23),(R u98 Z2148 98),Z3980,(R u23 Z936 23)⟩,⟨Z1267,Z2594,Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),(R (R Z2619 u55 55) u179 179),(R u65 Z24 65)⟩,⟨Z403,Z1539,Z2958,Z403⟩,⟨Z650,Z1893,(R u63 Z3268 63),Z650⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z2158 98),Z4059,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨Z185,(R (R u91 Z1388 91) u95 95),Z2680,Z185⟩,⟨Z497,(R Z1628 u160 160),(R u63 Z3019 63),Z497⟩,⟨Z720,Z1955,Z3632,Z720⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R (R Z2219 u111 111) u123 123),(R (R Z4115 u48 48) u112 112),(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z277,(R u91 Z1430 91),Z2793,Z277⟩,⟨(R u91 Z548 91),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3119 u123 123) u128 128),(R u91 Z548 91)⟩,⟨Z780,Z2040,(R (R Z3909 u48 48) u112 112),Z780⟩,⟨(R (R (R u23 Z1151 23) u55 55) u151 151),(R (R Z2299 u61 61) u173 173),Z4154,(R (R (R u23 Z1151 23) u55 55) u151 151)⟩⟩,⟨⟨Z333,Z1501,(R (R Z2909 u119 119) u128 128),Z333⟩,⟨Z610,(R u34 Z1811 34),(R u125 Z3208 125),Z610⟩,⟨(R Z825 u112 112),Z2102,Z3960,(R Z825 u112 112)⟩,⟨(R Z1230 u87 87),(R Z2379 u112 112),(R Z1230 u87 87),(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),Z2636,(R u1 Z100 1)⟩,⟨(R u65 Z437 65),Z1545,Z2972,(R u65 Z437 65)⟩,⟨Z656,(R u34 Z1910 34),Z3317,Z656⟩,⟨(R u18 Z985 18),Z2166,Z4067,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2691,(R u65 Z221 65)⟩,⟨(R Z509 u66 66),Z1643,(R u63 Z3030 63),(R Z509 u66 66)⟩,⟨Z724,(R (R Z1983 u55 55) u167 167),Z3810,Z724⟩,⟨(R u18 Z1077 18),Z2233,Z4122,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,Z1440,(R (R Z2804 u114 114) u117 117),Z288⟩,⟨(R u91 Z555 91),Z1777,(R u127 (R u125 Z3151 125) 127),(R u91 Z555 91)⟩,⟨Z791,Z2047,Z3916,Z791⟩,⟨Z1182,(R u125 Z2319 125),Z4162,Z1182⟩⟩,⟨⟨(R Z347 u87 87),Z1510,Z2921,(R Z347 u87 87)⟩,⟨Z615,(R u98 Z1829 98),(R u125 Z3212 125),Z615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2111 u97 97),Z3970,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R u63 Z2399 63),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),(R u65 Z126 65)⟩,⟨(R u65 Z446 65),(R u63 Z1557 63),Z2994,(R u65 Z446 65)⟩,⟨Z660,(R u98 Z1937 98),Z3488,Z660⟩,⟨(R u82 Z1007 82),(R Z2193 u171 171),Z4073,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1421 91),(R u53 Z2706 53),(R u65 Z232 65)⟩,⟨Z516,(R (R Z1654 u95 95) u128 128),(R Z3092 u188 188),Z516⟩,⟨Z761,Z1997,Z3868,Z761⟩,⟨(R u82 Z1109 82),Z2258,Z4129,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R (R Z1470 u61 61) u157 157),(R (R Z2881 u55 55) u184 184),Z300⟩,⟨Z560,Z1789,(R u127 (R u125 Z3163 125) 127),Z560⟩,⟨Z806,(R Z2063 u112 112),Z3940,Z806⟩,⟨Z1222,Z2339,Z4166,Z1222⟩⟩,⟨⟨Z382,Z1528,(R u125 Z2943 125),Z382⟩,⟨Z622,(R u98 Z1840 98),(R u63 Z3235 63),Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2116 u97 97),Z3977,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u91 Z1262 91),(R u53 Z2499 53),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u91 Z1369 91),Z2655,(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R u63 Z1569 63),Z3007,(R u65 Z452 65)⟩,⟨Z670,(R u98 Z1944 98),Z3500,Z670⟩,⟨(R u53 Z1032 53),Z2200,Z4078,(R u53 Z1032 53)⟩⟩,⟨⟨(R u65 Z239 65),(R u91 Z1426 91),(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),(R u65 Z239 65)⟩,⟨(R u91 Z544 91),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3112,(R u91 Z544 91)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3903,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R Z2271 u112 112),(R (R Z4137 u48 48) u112 112),(R u82 Z1119 82)⟩⟩,⟨⟨(R u23 Z320 23),(R u125 Z1491 125),Z2898,(R u23 Z320 23)⟩,⟨Z599,(R Z1794 u97 97),(R (R Z3198 u61 61) u190 190),Z599⟩,⟨Z814,Z2091,Z3951,Z814⟩,⟨Z1226,Z2374,Z1226,Z1226⟩⟩,⟨⟨Z399,Z1534,Z2948,Z399⟩,⟨Z645,(R Z1874 u33 33),(R u63 Z3246 63),Z645⟩,⟨(R (R Z941 u17 17) u27 27),(R u98 Z2151 98),Z4050,(R (R Z941 u17 17) u27 27)⟩,⟨(R u91 Z1273 91),Z2602,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),(R (R Z2620 u55 55) u179 179),(R u65 Z25 65)⟩,⟨Z404,Z1540,(R Z2962 u123 123),Z404⟩,⟨Z651,(R (R Z1903 u97 97) u117 117),(R u63 Z3269 63),Z651⟩,⟨Z970,(R u98 Z2160 98),Z4061,Z970⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2681,(R Z190 u66 66)⟩,⟨Z498,(R Z1629 u160 160),(R u63 Z3023 63),Z498⟩,⟨Z721,Z1958,Z3661,Z721⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R (R Z2221 u111 111) u123 123),Z4118,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z281,Z1432,Z2794,Z281⟩,⟨(R u91 Z550 91),Z1746,(R (R Z3120 u123 123) u128 128),(R u91 Z550 91)⟩,⟨Z783,Z2041,Z3912,Z783⟩,⟨(R (R (R u23 Z1153 23) u55 55) u151 151),(R (R Z2300 u61 61) u173 173),Z4155,(R (R (R u23 Z1153 23) u55 55) u151 151)⟩⟩,⟨⟨Z335,Z1502,(R (R Z2910 u119 119) u128 128),Z335⟩,⟨Z612,(R u98 Z1826 98),(R u125 Z3209 125),Z612⟩,⟨(R Z827 u112 112),Z2103,Z3965,(R Z827 u112 112)⟩,⟨(R Z1231 u87 87),(R u63 Z2394 63),(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),(R u1 Z103 1)⟩,⟨(R u65 Z440 65),Z1546,(R Z2989 u50 50),(R u65 Z440 65)⟩,⟨Z657,(R u34 Z1922 34),Z3318,Z657⟩,⟨(R u82 Z997 82),Z2170,Z4068,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2696 u114 114),(R u65 Z225 65)⟩,⟨(R Z510 u66 66),Z1644,(R u63 Z3035 63),(R Z510 u66 66)⟩,⟨Z751,(R (R Z1984 u55 55) u167 167),Z3848,Z751⟩,⟨(R u18 Z1087 18),Z2252,Z4123,(R u18 Z1087 18)⟩⟩,⟨⟨Z293,Z1446,Z2859,Z293⟩,⟨Z556,Z1778,(R u127 (R u125 Z3153 125) 127),Z556⟩,⟨Z794,Z2053,Z3917,Z794⟩,⟨(R u23 Z1190 23),(R u125 Z2321 125),Z4163,(R u23 Z1190 23)⟩⟩,⟨⟨(R Z349 u87 87),Z1515,(R (R Z2933 u61 61) u185 185),(R Z349 u87 87)⟩,⟨Z616,(R u98 Z1836 98),(R u125 Z3213 125),Z616⟩,⟨(R u82 Z906 82),(R Z2112 u97 97),Z3971,(R u82 Z906 82)⟩,⟨Z1242,(R u63 Z2401 63),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R (R Z2646 u119 119) u123 123),(R u65 Z127 65)⟩,⟨(R u65 Z447 65),(R u63 (R u23 Z1562 23) 63),Z2995,(R u65 Z447 65)⟩,⟨Z667,(R u98 Z1938 98),Z3489,Z667⟩,⟨(R u82 Z1009 82),(R Z2195 u171 171),Z4075,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u91 Z1423 91),(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),(R u65 Z233 65)⟩,⟨Z519,(R (R Z1655 u95 95) u128 128),(R Z3094 u188 188),Z519⟩,⟨(R Z772 u111 111),(R (R Z2005 u111 111) u119 119),Z3896,(R Z772 u111 111)⟩,⟨(R u82 Z1113 82),Z2259,Z4131,(R u82 Z1113 82)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1471 u61 61) u157 157),(R (R Z2883 u55 55) u184 184),(R u23 Z308 23)⟩,⟨Z593,Z1790,(R u127 (R u125 Z3166 125) 127),Z593⟩,⟨Z808,Z2064,Z3945,Z808⟩,⟨Z1223,Z2348,Z4167,Z1223⟩⟩,⟨⟨Z387,Z1529,(R u125 Z2944 125),Z387⟩,⟨Z624,Z1850,(R u63 Z3236 63),Z624⟩,⟨Z917,Z2117,Z3978,Z917⟩,⟨(R u91 Z1264 91),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨Z139,(R u91 Z1370 91),(R Z2671 u50 50),Z139⟩,⟨Z455,(R u63 (R u23 Z1573 23) 63),(R Z3015 u114 114),Z455⟩,⟨Z701,(R u98 Z1948 98),Z3553,Z701⟩,⟨(R u53 (R u23 Z1038 23) 53),Z2205,(R (R Z4105 u48 48) u112 112),(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨Z244,(R u91 Z1427 91),Z2753,Z244⟩,⟨Z545,(R u98 Z1735 98),Z3113,Z545⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3906,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R Z2275 u112 112),(R (R Z4138 u48 48) u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨Z328,(R u125 Z1492 125),Z2904,Z328⟩,⟨Z604,(R Z1795 u97 97),(R (R Z3199 u61 61) u190 190),Z604⟩,⟨Z815,Z2093,(R (R Z3952 u48 48) u112 112),Z815⟩,⟨Z1227,Z2375,Z1227,Z1227⟩⟩,⟨⟨Z400,Z1535,(R u125 Z2955 125),Z400⟩,⟨Z646,Z1880,(R (R u63 (R (R Z3247 u55 55) u61 61) 63) u191 191),Z646⟩,⟨(R u91 Z951 91),(R u98 Z2152 98),Z4053,(R u91 Z951 91)⟩,⟨(R u91 Z1274 91),Z2603,(R u91 Z1274 91),(R u91 Z1274 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
