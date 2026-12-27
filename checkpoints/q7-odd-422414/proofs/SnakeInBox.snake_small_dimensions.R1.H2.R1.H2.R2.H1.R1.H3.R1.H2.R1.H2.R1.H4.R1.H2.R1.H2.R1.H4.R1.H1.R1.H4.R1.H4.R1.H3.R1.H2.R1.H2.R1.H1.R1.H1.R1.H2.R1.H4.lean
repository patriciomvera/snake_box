import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133053792796736) (lf 155655) (lf 155655)) (lf 3825606697) (lf 1679437) (lf 134156727894194)) (node (lf 11745222795) (lf 26941189333009) (lf 52232641470487) (lf 8658034801)) (node (lf 828746454143238280) (lf 1515577) (lf 6510338139) (lf 128652524994576)) (node (lf 18143888220177) (lf 105565599940766) (lf 8855486620552901755048) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 13557612686) (lf 1103514964915290292)) (node (lf 10134659219) (lf 106114751783057) (lf 66526963769429) (lf 3326245)) (node (lf 120407060603027) (lf 136902151184553) (lf 63229100089443) (lf 128653061865496)) (node (lf 123705863954577) (lf 614467) (lf 129758144512202) (lf 11677384750))) (node (node (node (lf 5033385995) (lf 133055940280416) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 16175079569) (lf 1007731)) (node (lf 117108525703317) (lf 63225878470707) (lf 120410684874907) (lf 3162443)) (node (lf 3394471143134332141580) (lf 12550824091) (lf 1892455) (lf 15369207836)) (node (lf 352291) (lf 118210990497927) (lf 7584211051) (lf 548918))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 981902380739747986) (lf 7852499005)) (node (lf 711652314142883974) (lf 7852204085) (lf 53332555767837) (lf 3187075)) (node (lf 10805829775) (lf 95507501207548606221221916) (lf 66528037642343) (lf 10604027934)) (node (lf 1876149) (lf 1663051) (lf 16175177905) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 1679563) (lf 2007157)) (node (lf 6420178585566483398790) (lf 35737416605713) (lf 423386199232135190) (lf 8657969217)) (node (lf 32437673631771) (lf 35737953558553) (lf 6376087583) (lf 85772107743256)) (node (lf 53328528777233) (lf 576496490458316848) (lf 61030211084363) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 14630559834) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 1843401) (lf 66527500640313)) (node (lf 10403111059) (lf 132504104607917) (lf 66526963769369) (lf 3244331)) (node (lf 102815008776339) (lf 1116998273120764072) (lf 133606435250403) (lf 86871887822876)) (node (lf 123705863938201) (lf 1679561) (lf 129207784521898) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 15704342629) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 102157552558725185994768402) (lf 8255332459)) (node (lf 47830836387863) (lf 133602810945683) (lf 120960977551514) (lf 3318163)) (node (lf 103914386186381) (lf 1548349) (lf 495453140528414758) (lf 133051376877596)) (node (lf 1400995) (lf 15503777927) (lf 7449960495) (lf 827446))) (node (node (node (lf 25840603766799) (lf 136355548954736) (lf 25840603766799) (lf 25840603766799)) (lf 216198623455920142) (lf 1744981) (lf 576527829761228860)) (node (lf 963857191810515078) (lf 16443154611) (lf 123709890978005) (lf 86871082516496)) (node (lf 720663361889681550) (lf 103916399665309) (lf 66528037642281) (lf 131951999451166)) (node (lf 56628540153895) (lf 12175328511995280900106) (lf 67627817787443) (lf 131953878499386)))) (node (node (node (node (lf 89070240874630) (lf 16241279043) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 1941709) (lf 8121131061)) (node (lf 97316511015049) (lf 62126769446929) (lf 14430126230) (lf 3285391)) (node (lf 50029859659795) (lf 66524279136281) (lf 576514084926357592) (lf 10200989720)) (node (lf 53330676293657) (lf 12953559225) (lf 4501501009324950700106) (lf 15704342563))) (node (node (node (lf 84122371432583) (lf 131956025983066) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 1843345) (lf 576527279736946744)) (node (lf 14161240211) (lf 132503030800529) (lf 51133398278171) (lf 3277107)) (node (lf 120409073901723) (lf 67623924949035) (lf 827491) (lf 10469425180)) (node (lf 106113677861009) (lf 1876173) (lf 7584194605) (lf 15369355310))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 118211795902611) (lf 8255266875)) (node (lf 47832447049751) (lf 1089970077883973778) (lf 6510321755) (lf 3342697)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 128108608643239) (lf 95668115193886)) (node (lf 1384611) (lf 7047028807) (lf 62129856946225) (lf 16107044918))) (node (node (lf 96216999387275) (lf 495421800352890894) (lf 16443416787) (lf 1007727)) (node (lf 84122774184073) (lf 12685058197) (lf 121510733389981) (lf 102264245534736)) (node (lf 35736342749213) (lf 864795044787683500) (lf 132506789404873) (lf 11678277678)) (node (lf 127005338443943) (lf 129207314784459) (lf 549502933931933746) (lf 117660629778496)))) (node (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 1663175) (lf 134706483601589)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 53332287348809) (lf 3195173)) (node (lf 87421711769747) (lf 106115288703129) (lf 576514084792107040) (lf 119856968712216)) (node (lf 123705863954589) (lf 12953526433) (lf 130307900334283) (lf 16241279011))) (node (node (node (lf 1138699) (lf 15369764960) (lf 1138699) (lf 1138699)) (lf 8633913991695816810658) (lf 16174915729) (lf 16712106168)) (node (lf 46731190542357) (lf 8855301943827363070096) (lf 4501428942933745811482) (lf 3178821)) (node (lf 8043618172539944263826) (lf 549471593488007194) (lf 1876195) (lf 117658213859356)) (node (lf 7084274890716363292816) (lf 14430052551) (lf 130307900154029) (lf 133052584837166))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 133605361377491) (lf 8255283261)) (node (lf 118208171548823) (lf 3825639475) (lf 6241869901) (lf 3285391)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 1044962122311188646) (lf 10603749406)) (node (lf 1482921) (lf 13490512009) (lf 576522882093252656) (lf 12482797626))) (node (node (lf 9731956871) (lf 1450033) (lf 16443416725) (lf 1056889)) (node (lf 101715094446217) (lf 30790016974886) (lf 1008927827197329564) (lf 119856431841296)) (node (lf 53328528793625) (lf 1581215) (lf 136905372803273) (lf 12483584058)) (node (lf 1035920284480454790) (lf 14698504331) (lf 134706483716275) (lf 15369502784))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136352327729216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 7315497035) (lf 134156727763122)) (node (lf 10671480967) (lf 35737416622097) (lf 423386749323591750) (lf 8658034785)) (node (lf 828750302635278472) (lf 35737953558581) (lf 6510338135) (lf 131951059927056)) (node (lf 35736342732825) (lf 1581121) (lf 9150634525732254580904) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 58827831894059) (lf 1843405) (lf 1117027413064843444)) (node (lf 10403094675) (lf 132504104607919) (lf 53332287332377) (lf 3162407)) (node (lf 102814874558603) (lf 136902151184537) (lf 106993846205060452603936802) (lf 131951596797976)) (node (lf 123708011454623) (lf 680003) (lf 129758144512170) (lf 102266258800686))) (node (node (node (lf 5033517067) (lf 136354475212896) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 1080987069563076752) (lf 1007723)) (node (lf 954862087519248530) (lf 92487031319405306755432466) (lf 120960977617098) (lf 3162451)) (node (lf 86322065875085) (lf 12550758555) (lf 61029942616163) (lf 126454307012636)) (node (lf 417827) (lf 127007083520135) (lf 7584211047) (lf 14362001462))) (node (node (node (lf 112711552966797) (lf 133056611369066) (lf 112711552966797) (lf 112711552966797)) (lf 61026184060971) (lf 1089988771796639890) (lf 576527830298230876)) (node (lf 963857191877664914) (lf 12416622771) (lf 6510321741) (lf 3219847)) (node (lf 87421577519247) (lf 106115557187765) (lf 62129454243913) (lf 15369224222)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 16175145137) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 14832738507) (lf 8121131123)) (node (lf 1187857) (lf 62126769446957) (lf 118211661586583) (lf 8657838145)) (node (lf 50029859676187) (lf 66524816023607) (lf 6376054815) (lf 86871619387416)) (node (lf 53330676293661) (lf 576496490458316832) (lf 61030211084331) (lf 1876131))) (node (node (node (lf 7305658333200028598407) (lf 15369715802) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 1974473) (lf 576527280542384216)) (node (lf 12013723795) (lf 132503030833297) (lf 103972048106303450790821912) (lf 3326251)) (node (lf 120407194820755) (lf 1116994424494424216) (lf 1053968771944571042) (lf 10469269532)) (node (lf 106113677893777) (lf 1745097) (lf 1941613) (lf 119858445107246))) (node (node (node (lf 13624254603) (lf 15705350250) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 102158438020455122562727954) (lf 8255332443)) (node (lf 47832447000599) (lf 133603213598867) (lf 120410617757850) (lf 3162467)) (node (lf 103914386137229) (lf 35738222026805) (lf 495453140528185382) (lf 136349911810076)) (node (lf 1466531) (lf 127008023044231) (lf 7449927727) (lf 1876022))) (node (node (node (lf 25840603750411) (lf 136355683172466) (lf 25840603750411) (lf 25840603750411)) (lf 495422350444281894) (lf 7852433491) (lf 1056891)) (node (lf 1253401) (lf 12685090997) (lf 123709890977997) (lf 10939924496)) (node (lf 1318945) (lf 103916399599773) (lf 108807456308923179341512744) (lf 133051511095326)) (node (lf 30239724199943) (lf 14698520779) (lf 64329148555315) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 1679501) (lf 112434528969722038816768052)) (node (lf 10805715087) (lf 91880723694654925561987088) (lf 14430027926) (lf 3293443)) (node (lf 32437673615371) (lf 66524816023605) (lf 4722803383716721393696) (lf 102264782405656)) (node (lf 53330676293649) (lf 12953559217) (lf 4501501009324950700074) (lf 15704809578))) (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 1974417) (lf 136905641238713)) (node (lf 14161436819) (lf 132504104607889) (lf 51133398212635) (lf 3309875)) (node (lf 120409073868947) (lf 549472143847866410) (lf 860261) (lf 102265050841116)) (node (lf 123705863905425) (lf 1876181) (lf 110016382146554406048989228) (lf 126455514972206))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 133605361361107) (lf 8255135803)) (node (lf 87421443301523) (lf 8929061900174174208146) (lf 53332555816989) (lf 3244397)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 127008828350631) (lf 10603642910)) (node (lf 1417379) (lf 7047159881) (lf 62129856913457) (lf 16241279030))) (node (node (lf 9731956875) (lf 11745452199) (lf 14295916693) (lf 1007711)) (node (lf 101715094462613) (lf 16443220149) (lf 123709890928797) (lf 105562780467216)) (node (lf 53328528793629) (lf 851282596235411612) (lf 132506789404841) (lf 442403)) (node (lf 127004935774343) (lf 120410282221707) (lf 549502933931802674) (lf 119859653066816)))) (node (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 1663119) (lf 136905641074869)) (node (lf 1204243) (lf 132503030849709) (lf 66526963769431) (lf 3227941)) (node (lf 87421711769739) (lf 136902151184565) (lf 15101304993) (lf 123155503644696)) (node (lf 88521357598865) (lf 12953460897) (lf 130307900334251) (lf 16241680498))) (node (node (node (lf 2885787659) (lf 126458870415456) (lf 2885787659) (lf 2885787659)) (lf 8633913990596238000266) (lf 16175079625) (lf 136905574121656)) (node (lf 86321931657363) (lf 1466419) (lf 4501428942383386017818) (lf 3260741)) (node (lf 8043618172539944263818) (lf 12685107379) (lf 1908965) (lf 119857237147676)) (node (lf 8265006124671624773776) (lf 15503794375) (lf 8855504637150434525356) (lf 136351119769646))) (node (node (node (lf 42333143965709) (lf 131956831289446) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 120410953375891) (lf 8255152189)) (node (lf 118207768879239) (lf 4094074931) (lf 51133398229021) (lf 3309935)) (node (lf 1302559) (lf 4362575925) (lf 127558852591782) (lf 117658348077086)) (node (lf 1876137) (lf 1908937) (lf 576522882093219888) (lf 117660227125306))) (node (node (lf 10671497359) (lf 35737416622125) (lf 1098999269653364884) (lf 1056881)) (node (lf 6789122479188201341064) (lf 30790016974870) (lf 1008927827197264028) (lf 123154966773776)) (node (lf 35736342749201) (lf 1532079) (lf 136905372803241) (lf 12885426211)) (node (lf 1035923583015338118) (lf 15772246155) (lf 134706483585203) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 7315628109) (lf 1099011914909499570)) (node (lf 11745222791) (lf 62126769446959) (lf 423386749323591702) (lf 8658034753)) (node (lf 828750302635262088) (lf 66524279136309) (lf 6510338079) (lf 133050571571216)) (node (lf 53328528777241) (lf 35738222010417) (lf 9150666052578913616040) (lf 14630469667))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 1974477) (lf 2039929)) (node (lf 12013707411) (lf 132503030849681) (lf 66526963769417) (lf 3211559)) (node (lf 120407060603019) (lf 136901614182553) (lf 106994141352965631956762658) (lf 133051108442136)) (node (lf 88521223381137) (lf 811075) (lf 1062978719843958954) (lf 105564793733166))) (node (node (node (lf 9597722763) (lf 15435874405) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 1728595) (lf 1007707)) (node (lf 1237015) (lf 102816485367955) (lf 990912328639266970) (lf 3293523)) (node (lf 103914386186389) (lf 102816351084699) (lf 61029808365639) (lf 128653330300956)) (node (lf 811043) (lf 15503909063) (lf 7584210991) (lf 14630469686))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 61026184060967) (lf 1089990970819895442) (lf 576527830298230844)) (node (lf 963853893275631750) (lf 12685058227) (lf 53332555702301) (lf 83572547584016)) (node (lf 10671579287) (lf 106115557187757) (lf 62129454243881) (lf 126454441230366)) (node (lf 1368103) (lf 58829979607051) (lf 132506990739632) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 15906480331) (lf 66528306159669)) (node (lf 79724190736521) (lf 62125695672337) (lf 14430126278) (lf 3162371)) (node (lf 50031738724379) (lf 31339772715033) (lf 1843297) (lf 10939990040)) (node (lf 35736342700049) (lf 576496490458251296) (lf 61030076801099) (lf 15435874339))) (node (node (node (lf 13745036271623) (lf 126458467762266) (lf 13745036271623) (lf 13745036271623)) (lf 129205167038635) (lf 1646737) (lf 576527280542384184)) (node (lf 14161207443) (lf 106114751733905) (lf 1794139) (lf 3244337)) (node (lf 102815008776331) (lf 1531963) (lf 1089997568963535010) (lf 10940022812)) (node (lf 123705863938193) (lf 1876169) (lf 7584194667) (lf 123156980039726))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 120410953392339) (lf 8255332411)) (node (lf 30238650327059) (lf 837768498751226002) (lf 1810525) (lf 3309923)) (node (lf 121508719730837) (lf 35738222026797) (lf 495452590436827174) (lf 10603487262)) (node (lf 1859747) (lf 1035945575462789254) (lf 13503521126143666995246) (lf 15435874358))) (node (node (lf 25840603750407) (lf 495422350444281870) (lf 6241853525) (lf 1056879)) (node (lf 3246879176145877778452) (lf 12416622741) (lf 123709890977949) (lf 95667175669776)) (node (lf 18144022470681) (lf 106115557138589) (lf 108807751488355205353373736) (lf 136350046027806)) (node (lf 56628540203047) (lf 15772262603) (lf 64329148424243) (lf 136351925076026)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 15906611405) (lf 136905641320661)) (node (lf 97316510998665) (lf 91882494649641645356941328) (lf 118211594469526) (lf 3350935)) (node (lf 50029859659787) (lf 66524816023593) (lf 576514084926357536) (lf 105563317338136)) (node (lf 88521357631641) (lf 12953559201) (lf 4501501009324950503466) (lf 16107044899))) (node (node (node (lf 110511187435657) (lf 136354072559706) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 16175079629) (lf 16712106216)) (node (lf 7748434236364146507923) (lf 7084346957107568115856) (lf 4501428942933745877066) (lf 3326269)) (node (lf 120409073868939) (lf 549472143847866394) (lf 893029) (lf 105563585773596)) (node (lf 123708011454617) (lf 125358554317000) (lf 132507057873101) (lf 128654538260526))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 120410819158163) (lf 8255348845)) (node (lf 118207768879251) (lf 1089973376418857106) (lf 6241869909) (lf 3309933)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 127558852821190) (lf 102265185058846)) (node (lf 1482915) (lf 1646791) (lf 576522882093252712) (lf 16643981366))) (node (node (lf 87420906365063) (lf 11745452175) (lf 16443482325) (lf 909407)) (node (lf 101715631349911) (lf 16443154581) (lf 123709890863261) (lf 9664225296)) (node (lf 18144022437905) (lf 1581243) (lf 136904835915977) (lf 1335350)) (node (lf 127005338427527) (lf 129206375243915) (lf 549502383035138098) (lf 123158187999296)))) (node (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 32438747504683) (lf 1630351) (lf 1117027414004498644)) (node (lf 3422773267) (lf 97318524493969) (lf 53332287348761) (lf 3260709)) (node (lf 120407194837147) (lf 136901614280857) (lf 15101296800) (lf 15369175064)) (node (lf 123705863954585) (lf 869298094524989600) (lf 130307900137643) (lf 16643981347))) (node (node (node (lf 2885804043) (lf 128657893703776) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 15101141137) (lf 16712007864)) (node (lf 117108257235091) (lf 32439284441139) (lf 121510733439179) (lf 3293509)) (node (lf 8043618172539877081226) (lf 103916399648939) (lf 1941733) (lf 123155772080156)) (node (lf 8265006124671624741008) (lf 13490512007) (lf 1067481769849749676) (lf 12482723894))) (node (node (node (lf 86321394720907) (lf 133056342933606) (lf 86321394720907) (lf 86321394720907)) (lf 8707709976289488486540) (lf 133605092909203) (lf 8658001981)) (node (lf 118208171532435) (lf 7852171315) (lf 6241869853) (lf 3342709)) (node (lf 10805829787) (lf 4362575917) (lf 127008761233574) (lf 119857371365406)) (node (lf 1482925) (lf 1646729) (lf 16175177961) (lf 119859250413626))) (node (node (lf 11745239183) (lf 26941189365777) (lf 1761367) (lf 1056865)) (node (lf 720660063086346376) (lf 30790016876566) (lf 995415378645057692) (lf 15369109520)) (node (lf 53328528793617) (lf 1532063) (lf 132506789159081) (lf 12886237248)) (node (lf 1384489) (lf 129207314768011) (lf 133605898215603) (lf 128655746220096))))) (node (node (node (node (node (lf 1204359) (lf 14630469699) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 7315496973) (lf 133605831098546)) (node (lf 11745353871) (lf 62125695688721) (lf 423386749323493398) (lf 8657969249)) (node (lf 1269787) (lf 35737953558569) (lf 6376087639) (lf 136349106503696)) (node (lf 35736342732817) (lf 35737953509409) (lf 1925227) (lf 14631067738))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 1679505) (lf 66528305946681)) (node (lf 14161191059) (lf 106114751766673) (lf 53332287234073) (lf 3162411)) (node (lf 120409073885339) (lf 864792845361676440) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 129758144315562) (lf 11677491246))) (node (node (node (lf 10403029131) (lf 15436914790) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 63228026216531) (lf 1007675)) (node (lf 30238650343447) (lf 133603213615283) (lf 120960977617050) (lf 3277145)) (node (lf 121506572230805) (lf 846779546229620890) (lf 495453140528414790) (lf 131951865233436)) (node (lf 1368227) (lf 14430036103) (lf 7449960551) (lf 15033172022))) (node (node (node (lf 1171471) (lf 133057014022256) (lf 1171471) (lf 1171471)) (lf 61026049810471) (lf 1089990970954113170) (lf 576527830298099772)) (node (lf 963857191877664902) (lf 12148170901) (lf 6510321693) (lf 85771570872336)) (node (lf 10671546511) (lf 106115557187741) (lf 66528037642313) (lf 128653464518686)) (node (lf 30239724216359) (lf 12175256454401242972170) (lf 1990771) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 1810637) (lf 7852679221)) (node (lf 97316511015053) (lf 62126769446953) (lf 118211594469526) (lf 3187075)) (node (lf 32437673615379) (lf 66524279136297) (lf 53332555800609) (lf 95667712540696)) (node (lf 53328528744465) (lf 576496490189815840) (lf 61030076801067) (lf 15436374118))) (node (node (node (lf 40133852274697) (lf 128657491050586) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 1974497) (lf 576527280542253112)) (node (lf 12013756563) (lf 132504104607913) (lf 67626206978131) (lf 3326257)) (node (lf 120407194820747) (lf 33539064487979) (lf 1089999767986790562) (lf 95667980976156)) (node (lf 123708011454621) (lf 1745101) (lf 7584194637) (lf 11677769774))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 133605092925651) (lf 8255266907)) (node (lf 30238650327047) (lf 1089973376486105250) (lf 53332555817037) (lf 3342691)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 128108608643271) (lf 10940039198)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 1974385) (lf 15704342582))) (node (node (lf 87420906365067) (lf 495422350444249102) (lf 14832804051) (lf 1056863)) (node (lf 3246879176145877778440) (lf 16443187381) (lf 121510733455517) (lf 9664118800)) (node (lf 18144022470673) (lf 106115557073053) (lf 136905372803303) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 13758980235) (lf 549502933931933778) (lf 12885450816)))) (node (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 15906480269) (lf 136905641320629)) (node (lf 11879456905) (lf 106114751783085) (lf 53332287348821) (lf 3178789)) (node (lf 50031738740763) (lf 66524816023577) (lf 576514084926324768) (lf 117657945423896)) (node (lf 88521357631633) (lf 12953526449) (lf 4501501008774590709802) (lf 16107462768))) (node (node (node (lf 900812294115631238) (lf 15033213024) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 15101173905) (lf 136905574121656)) (node (lf 15944596496403) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 3350935)) (node (lf 6862900449933387776138) (lf 549472143847800858) (lf 958565) (lf 10469531676)) (node (lf 123708011454609) (lf 1630279) (lf 132507057873069) (lf 131953073193006))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 133604958691475) (lf 8255348797)) (node (lf 87421443301511) (lf 1482805) (lf 51133398294557) (lf 3342701)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 127558852821158) (lf 105563719991326)) (node (lf 1417385) (lf 15638012103) (lf 4722875450107926216752) (lf 105565599039546))) (node (node (lf 96216999387271) (lf 792729753094504590) (lf 14832803989) (lf 70376932360286)) (node (lf 101715094462601) (lf 9002857885867424759956) (lf 1008927827197329612) (lf 117657408552976)) (node (lf 35736342749209) (lf 1581231) (lf 136904835915945) (lf 12482723875)) (node (lf 783718705347707014) (lf 15772377291) (lf 134706483716307) (lf 12885729344)))) (node (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 13624729743) (lf 1117027414004498612)) (node (lf 5570453523) (lf 132503030849705) (lf 66526426882073) (lf 3309861)) (node (lf 102814874558611) (lf 106115288604825) (lf 1859683) (lf 126454038577176)) (node (lf 106113677910161) (lf 581699) (lf 129207851638955) (lf 16644333688))) (node (node (node (lf 2885902347) (lf 131956428636256) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 16174882961) (lf 136905574121656)) (node (lf 99516339658901) (lf 32439284424723) (lf 121510733439131) (lf 3342661)) (node (lf 33537319477275) (lf 12550824107) (lf 2007269) (lf 10469810204)) (node (lf 319523) (lf 127008023060679) (lf 1080994217999302828) (lf 12885426230))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 133605361344659) (lf 8657936445)) (node (lf 118208171532423) (lf 4094107701) (lf 6510321749) (lf 3252619)) (node (lf 10805829783) (lf 4362575901) (lf 1908841) (lf 123155906297886)) (node (lf 1876141) (lf 15638012041) (lf 132507057856689) (lf 123157785346106))) (node (node (lf 10671480971) (lf 35737416622121) (lf 52232775721031) (lf 1056833)) (node (lf 828750302635278484) (lf 30239925518358) (lf 1008927826794610844) (lf 126453501706256)) (node (lf 53330676293663) (lf 1433759) (lf 136904835670185) (lf 1335363)) (node (lf 3825541159) (lf 1053962173263995018) (lf 134156727894226) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb2436c4590919 0x1e92437c6fb050e 0x1bca438c2870522 0x21ce43886ed050a) (w 0x123243ac3d50841 0x21cc2ed4877876e 0x216c2e287b290f3 0x170c2e587b690f7)) (q (w 0x1a4136487b90f6 0x21fe141838e90fb 0x210a440c1ed0a99 0xe32441c83b0ac2) (w 0x13c0444885869e 0x2226148838e910f 0x1f7a445c30b0c59 0x14a42aa488d822e))) (q (q (w 0x22462b0862a911f 0x145a449c317071d 0x225e0bf88958a0a 0x226641681170fc9) (w 0x19da44dc6530ced 0xc2c17c489d8b86 0x22861fb84c2913f 0x42451c20d0b09)) (q (w 0xee41e383b507de 0x229621683b487df 0x7b413548a7884e 0x22ae2fb85a09153) (w 0x1d1a456c285071d 0x1d1a457c83109a6 0x8c43aa48b1869e 0x36c24948b38ea2)))) (q (q (q (w 0x193c32887dc916b 0x17042e3885a916f 0x140428188149173 0x205c28388269177) (w 0x13426448bb9176 0x21e62b08878917b 0x22fe28085050eb9 0x22fc41385090ebd)) (q (w 0x2306111826c917f 0x230e0bf817b0df5 0xe3c28b86290bb5 0x72c1658010918b) (w 0xe261a88388918f 0x9aa464c2ef0c45 0xf5424948cb850a 0x233e2b0854a919b))) (q (q (w 0xed2468c5610c61 0xb8c16648d3884a 0x235e1a8838a91ab 0x78a46cc67d02fe) (w 0xddc3a848db8632 0x6a43af48dd86f2 0x23863c1801091bf 0x14fc42b83230c7d)) (q (w 0x141428a463f8a76 0x2396283875c91c7 0x239e09081250021 0x1f72474c6450fb9) (w 0x42475c77911ce 0x47c09187878f0e 0x42475c8eb024e 0x1e2400848ed8efa))))) (q (q (q (q (w 0x1de63bc801091df 0x1a841d386950d7d 0x13ac21483b491e3 0x236e18f88da91e7) (w 0x23ba47ac07f0f0d 0x1fc00848f780fe 0x23e647b85030f06 0x1fc247dc0870f59)) (q (w 0x1ea247ec7f50a06 0x23ee47d8503010e 0x23fe3d485030f59 0x4e609d800b0271) (w 0x1fe409dc4230769 0x1d5c28587f09203 0x206c283882a9207 0x1e2e3c58010920b))) (q (q (w 0x4bc0084907876a 0x140441549098256 0xaec19a490b9072 0x243e16082fe921b) (w 0x42488c0a901d1 0xc2c41247758eea 0x1f52489c7f10f86 0x24563e387c30936)) (q (w 0x210a48bc3230209 0x24663e387f50616 0x1ac248dc6410ccd 0x1a4634e82c30d22) (w 0x1a7640d878303c5 0x1a82358c6b9074d 0x132234ac1cf0d2a 0x140c3af46a187f2)))) (q (q (q (w 0x14fc30047838a16 0x122c210491d8a72 0x24861be87bc923f 0x248e3ef85030fb5) (w 0x42492c07f11d9 0x14a42d14927815e 0x24ae09580109253 0x2072496c447096d)) (q (w 0x210a497c8210ade 0x210a498c67d0cf2 0x1f52499c6810d0e 0x1c8a49ac7c70d06) (w 0x53406149378cf6 0x1ea20a6c2f108ee 0x206a49cc7510a16 0x20ba49dc7630a16))) (q (q (w 0x22de45b87e70ca6 0x2052472c8e50eb5 0x2396472850b0a12 0x1d9a49ec3f90985) (w 0x1cba49fc7690b82 0xd7c3a2494186be 0x1db428488349287 0x1db42858824928b)) (q (w 0x25263b88010928f 0x1e0c40b85050eb5 0x20ec28287648f07 0x1dac29087669297) (w 0x2104290883c929b 0x20e24a7c94d0a0a 0x1d3a4a8c7630a0a 0x17fa3c4c7890a0a)))))) (q (q (q (q (q (w 0x16924a9c5390a7e 0x16961f682290b72 0x160a4aac4510921 0x21822c1c5e507b6) (w 0x21a24abc5c70b86 0x24ce499883f0d06 0x256629d853f0c6d 0x256e43085c90f6d)) (q (w 0x256c2e285c10f69 0x1542d3852e92b7 0x1ea424d87ba92bb 0x25862e4883c92bf) (w 0x137441349638f5a 0x9642d349658e7a 0x10442df49678496 0xebc22149698a7a))) (q (q (w 0x182c317496b8756 0x25be1af838a92db 0xd644b8c223066d 0x75c0ee832a92e7) (w 0x25d6337887e8657 0xd644bbc2c10669 0x25ee3ef810912f3 0x25f6024804f0131)) (q (w 0x17924bfc5ad0b25 0x15842ea49818b56 0xca24c2c5ad1307 0x20b24c3c1d703ba) (w 0x25d24c4c7c503da 0x12a4317498b8326 0x263e2d68662931b 0x17624c8c2c10be1)))) (q (q (q (w 0x3740084993850e 0x14f42de499581be 0x265e1ac86688b7b 0x1a324ccc21b04e1) (w 0xc34b899b8dc2 0x1ec378499d839e 0x182c3b6499f8eaa 0x268e33985f09343)) (q (w 0x19cc2f9848105f5 0x219418587fc8903 0x19d4141826c934b 0x26a61ac891a934f) (w 0x1a36347868d0005 0x1462347c3d50799 0xc444c645198952 0x26ae2d68668931b))) (q (q (w 0x17ca4d6c6090cc9 0xb0419949af8c16 0x26ce09588ee9363 0x10824dac30905f9) (w 0x5ac1c6468f8d1e 0x26e60b5838a936f 0x235a4ddc46f09fd 0x26fe18489bd8cde)) (q (w 0xbf24e0c2bb05f5 0x9e41c749c383ca 0xc241858726938b 0x1e8418587a4938f) (w 0x272e09884c69393 0x18ba4e6c1ed05f9 0x10ac1da49cf8622 0x274e160833893a3))))) (q (q (q (q (w 0x199a4eac5ab0cd1 0x19bc27389d786b2 0xc2438b49d98ce6 0x14e429649db91fa) (w 0x1542d4452d839a 0x26a439e49dd80a6 0x27861fb842093bf 0x16a24eac9d50b4d)) (q (w 0x12024f1c04f00a2 0xfdc45d44818c16 0x279e185838e93cb 0x19d433782870bb5) (w 0x27ae1fb88be93d3 0x19bc4f6c34f0715 0x27c616082f893df 0x27ce38585050e35))) (q (q (w 0x1d4a4fac30b0ead 0x17d24fbc7c70a0a 0x16ac2ec49f98582 0x4cc22d84ca93f7) (w 0x1e263c4801093fb 0xbea4ffc1ed04dd 0x280e1888a01818e 0xbea502c0d5091d)) (q (w 0x27e43ef4a078582 0x1eb428287509413 0x283609984c69417 0x283e41e85050ecd) (w 0x262508c47108c5 0x17842dd4a13855a 0x28560cd86f68b77 0x20c47b850111e9)))) (q (q (q (w 0x1f7428087de91eb 0x20ec280882c91ef 0x1b0e37086c2942f 0x1ae4360c6e10d81) (w 0x20d21f3c3a707ce 0x13a4479492b9256 0x252250cc51d11e7 0x132a043c083010e)) (q (w 0x19bc4444a1b87ee 0x1edc1418702943b 0x288612f8285143f 0x23b250fc873143d) (w 0x130c26480b1025e 0x200c2af86349447 0x1762512c8790bb6 0xc444014a2790e6))) (q (q (w 0x28ae20c84929453 0x1762516c4590995 0xf142104a2f8b5a 0x240621489009463) (w 0x1cd2519c4eb0769 0x15843164a3586b2 0x24960418924946f 0x28e628083f90fe5)) (q (w 0x28ba15cc1dd0571 0x19bc21787ff10e6 0x1fc251dc7fd0cea 0x28ac3f84a3d8922) (w 0xfdc51fc7f30a0e 0xdfc51589029483 0x28ac4b887a49457 0x41c339873506b2))))))) (q (q (q (q (q (q (w 0x25c63eb8a410ffa 0x240c515c3c70929 0x1df4260811d11ce 0x291620483fe9487) (w 0x290652080551486 0x4cc4818a2b11d9 0x290e02a84c10262 0x1fcc284837d0ead)) (q (w 0x25c652089711486 0x124a520c4c10921 0x1fe4226845b07de 0x28ea1f7c4910efa) (w 0x5a41bf81a107ee 0x25c41f7890311fa 0x182c2f743ef947e 0xfbe20d83ee92e3))) (q (q (w 0x249251dc40b098d 0x28fe210890108aa 0xfbc24989030986 0x1d5c49284209487) (w 0x1fd424a850508b6 0x290e1f78a4311fa 0x108449284511201 0x141c3f885010fea)) (q (w 0x1fcc284875707de 0x141c3f884951486 0xed2521ca430fe6 0x13a44804a4788de) (w 0x23f428387f31493 0x290e52184930fe2 0x18d431e82ef0c41 0x293605884909497)))) (q (q (q (w 0x2892519c4e91465 0x289643986750cde 0x2892527c15d0a39 0x12443fd847106fe) (w 0x10c45218901078a 0x1322512c42f0ffe 0x1fc428387f3149e 0x1242512c3ef144a)) (q (w 0x14243f98901089a 0x289651287571206 0x13a43f985071479 0x289420783b508de) (w 0x289652187f907aa 0x13242078a470921 0x24243fc8a3d8772 0x1df42828757078e))) (q (q (w 0x1fd428087f307de 0xfbe51288fd1486 0x265451c807f123d 0x1fd428287570efa) (w 0x28e409784cb07de 0x1fd42828757132a 0x15223bec3ef0efa 0x29243be490983da)) (q (w 0x289616085f2932b 0x2a447680270919 0x290e20c848c9473 0x26541f78a39098d) (w 0x293e4ca84c69473 0x28e452780550985 0x57c28e4995932a 0x1134480877c9473))))) (q (q (q (q (w 0x157c31e477d932a 0x18e410a8580932b 0x11bc51c4a4f8c6a 0xfbc2848757091a) (w 0x1fcc28087f51202 0x19bc2ed4a518efa 0x11d451c4a538cea 0x157c2b088030c6a)) (q (w 0x1fec1bf887314a6 0x10bc3ff8a51078a 0x1fd43ab89010862 0x1df43f985010a12) (w 0x594481477d87de 0x23f2528c3ef0efa 0x1fcc52884c71492 0x29463be87f10a0e))) (q (q (w 0x294425e8a3911f9 0x240c3f885070fe6 0x28fa528c3ef0efa 0x1fcc51184c3004e) (w 0x240c3f8850714a2 0x29241f7877d11fa 0x1fc428387f311fa 0x16b42ea43ef8efa)) (q (w 0x23f60fb85568efb 0x108209dc4290275 0x93c4b4416382c6 0x42481c5a10b52) (w 0x266c35c470d8e1a 0xbc01683a70006 0x3b407780b9016e 0xafc4ce402d8302)))) (q (q (q (w 0x1584484402f857a 0x2e61798622816f 0x4205bc675016d 0x10ec1da40ed83a2) (w 0x18d429f8a4a81df 0x1ae61ed83b483a3 0x9ba484c40f0a39 0x23c40e7499b850e)) (q (w 0x288e0f682fe91e3 0x28fe3ed85070fb9 0x1eaa524c66f071d 0x1c62528c7a90a0e) (w 0x1c3a52ac7170a0e 0x1c7a52bc7a10612 0x13743344a5983da 0x2084283883094b7))) (q (q (w 0x14ae29c852a94bb 0x13e627c83af09f5 0x1fc0b480550841 0x298622c849094bf) (w 0x131c531c4750bfd 0x85431c4a6588a6 0x272417d4a678c6a 0x1e8403486ee94d3)) (q (w 0x1a4634881ce94d7 0x121216ec2dd0bd2 0x28ec26545e98ce6 0x29b62a9852c9477) (w 0x19da537c3510669 0x29ce2808a718cfa 0x156a53ac6531259 0x17fa53bc3db07aa)))))) (q (q (q (q (q (w 0x42419b4a798a52 0x25be33f896e94f7 0x19da53ec6850715 0xabc2f24a7f8d12) (w 0x17042d685909503 0x10d40774a838c86 0x1584254863081df 0x1b940b78708950b)) (q (w 0x2a261e28494950f 0x2a2e32284d10971 0xda241c49b0905 0x21cc1c74a8d8426) (w 0x2a4643d8676951f 0x16122b1c5630ba9 0x186430a81e30b6e 0x2a5606584869527))) (q (q (w 0xb8c54bc5b703c5 0x2a6631c8a67149e 0x144a54dc0d1090d 0x191433b4a9d89a6) (w 0x2a862b98556953f 0x151a551c4d10a25 0x55c3974aa58abe 0x198c33284dd0692)) (q (w 0x2aa62688662954f 0xe9a555c6450c12 0x191c33b46bf8d7e 0x2abe01880fa955b) (w 0x2a82558caab0f59 0x2ace0f185bf03e6 0x155455ac0290aad 0x186455981d71526)))) (q (q (q (w 0x2ade1d785290bfe 0x10bc448c8910f6d 0x2aee43d8a9e9573 0x15842a34abd885e) (w 0x2b063db887b157f 0xb1c5338a97149d 0x2b0e46a8638952f 0x180c24880ab152e)) (q (w 0x16ac5544a978c2a 0x151a554c6450c12 0x158412785a90a3e 0x10bc3db887b0b7e) (w 0x12341db8aa90f5a 0x2b163d983af0f62 0xe2a560cac10f65 0x2b261a88ac78322))) (q (q (w 0x1e82565c8dd0f49 0x2b361ba8a6994d2 0x77437684330b7d 0x2b3455182cd02fa) (w 0xebc3d887710ea2 0x1e8a566c5010576 0xde41be87a51592 0x2b3406c870f0622)) (q (w 0x124405580c50f42 0x2aee2808aba959b 0x4141ce82b3006d 0xb9423d84f9034e) (w 0xdd416681d905ce 0x2aec2db8a6911b6 0x2ac56684a90e1e 0xaec2868491018a))))) (q (q (q (q (w 0x2a5c3dd8ac50c06 0x13e63d587710f62 0x12341db842f1581 0x17fc28f84f90f5a) (w 0x1dc454b87bb158a 0x18d227cc7ab0f62 0x1ec452788db8bba 0x13442884a698c2a)) (q (w 0x1edc43d8982952f 0x1e941a887a2958b 0x2b3e4af8a96959b 0x10bc5624ad194d2) (w 0x29a43dd8ad10f5a 0x1ecc2d584f914a2 0x8d446344f98f56 0x2b461ac833494d3))) (q (q (w 0x4409a87a30c8e 0x1cbc08382bb015e 0x11d4301877111ce 0x13e627c84cb0986) (w 0x2ac473c3fb0021 0x2aa42ff4ad38922 0x2ae43d94aa98b32 0x2b561be87509573)) (q (w 0x2aa455ccab90f59 0x1eac30a87bb0c12 0x2a42554c5990bfe 0x19145534ad7885e) (w 0x257c55e87ac954f 0x18543d58a511552 0x131a554c5990bfe 0x2b4c55483fd124e)))) (q (q (q (w 0x1dc42ff860708ea 0xcd227cc4f90b32 0x1242554c359021a 0x19da56cc48d004e) (w 0x2b643d5864514a2 0x45c5374adb89f2 0x2b7e00f842095bb 0x2b32570ca2b078e)) (q (w 0x2b363a888dd06fa 0x2a5c4af861511b5 0x21ec21787ad15c2 0x1eac27c8adb0cea) (w 0x18245558ab8952f 0x1eb2555c6150f76 0x1914555895f15ae 0x17fc30a8ad914a2))) (q (q (w 0x16ac3d58a970b32 0x2ab43d1459989f2 0x144254bc5030682 0x21ea555c7ad0a06) (w 0x2aac4af8a9711b6 0x1eb456c86030f52 0x130c26684e908ea 0xfdc2cc84f90996)) (q (w 0x127c4e744f98b32 0xd161a282368b33 0x14a40eb8a9311f9 0x16fc2178ab091fb) (w 0xebc2d587ab11fa 0x17fc3b887b1156e 0x249a47ec4f90a52 0x23f453284c300aa)))))))) (q (q (q (q (q (q (q (w 0x2adc2ff860708ea 0x1ec43b884f90a52 0x23f63d88a4e89f3 0x17fc30185291531) (w 0x13e433c87bb0c2a 0x19da27cc7b10ee2 0x21ec3db89278cf6 0x2a4e0be8514939f)) (q (w 0x273e2808645139d 0xed254bc55f0ba9 0x13e43d88a998822 0xd16029834489f3) (w 0xcca555c4c30f55 0x45c25b4ab186a2 0x2ae62388a4e956f 0x14424e7c9cf0f59))) (q (q (w 0x257c268867d0a02 0x113c23888db15b7 0x1ec44e785b5076a 0x12d24e7c7ad09f2) (w 0x114c54c4ae38a02 0x1ec427c89cf0f56 0x2b962278a98939f 0x13e42088ab90769)) (q (w 0x11c446d4ab98f62 0x1ec455c85b5076a 0xf8425a4ab989f2 0x1cbc2d484dd15cf) (w 0x19e42d58ac495d3 0x10bc3d98ab90f76 0x82431e49cf939e 0x78a55cc5770aae)))) (q (q (q (w 0x11c430b83b50b72 0x14a455c8639158b 0x16a41a284c895d7 0xed420684150b72) (w 0x2ba21a2c52908a6 0xcfc19d825b02ae 0x78c239846f0682 0x2cc1718461059a)) (q (w 0x2bac5288ac50c02 0x12b43228ae51572 0x13e44e78529088a 0x4219dc7710f62) (w 0x15dc029855703e6 0x105456285a90992 0xd141da8601081a 0xcec3d5845308be))) (q (q (w 0x14a427c87b10ee2 0x2a5c2aa433b939e 0x155c01488e6952f 0x93c2c285a90aaa) (w 0xf242ae48e783ae 0x1554451855c958b 0x18043048aa69147 0x105c05880b3014e)) (q (w 0x1ec41da8461082a 0x273c29484f90b56 0x45c19b4aa7895a 0x13e43d88ae495d3) (w 0x239c2df4aa7954e 0x1dc455383af08ae 0x273c3d8852909f2 0x161455a48e78676))))) (q (q (q (q (w 0x188c02981d90022 0x105430085a90992 0x117c1da8345081a 0x228c47387ab08a6) (w 0x13e43d887710676 0x18d219dc9cf0a52 0x2b6c3d643458ade 0x11c43d58345085e)) (q (w 0x16d41da8453089e 0x273c27c87b10676 0xed423886348677 0x19ec3db85b50ade) (w 0x273c19d86790f76 0x2b8a19dc4f90f62 0x13e61f0864509a2 0x272418881b50e1d))) (q (q (w 0x134428a48e78f42 0x5f40c98aca939f 0x2ad620784c2954f 0xed455d87ab07e2) (w 0x142454f4abb8f62 0x2aec09d87ac9597 0x45c19c4abb8f62 0x2a9c3764adb8f46)) (q (w 0x1edc33d8aba95c7 0x1af635e83a69577 0x188a572c3f10985 0x2bae2ff860705d2) (w 0x2bb62b086810c55 0x234a577c9c90715 0x19da469cabb0f62 0x8d45614abb8cfe)))) (q (q (q (w 0x2ac56980110b4e 0x2bc63b8849115b2 0x145247ec61511f9 0x2bce21986ed154e) (w 0x13442568a5111fa 0xbea47ec7ad0cfa 0x10bc5274af581a2 0xcec3d88af111fa)) (q (w 0x23f646986150c06 0x2b0a578c1350995 0x169c265833f015e 0x2b5656a87a29587) (w 0x1eac3b883f71585 0x1854301833b11fa 0x43425c48fd91a6 0x2b4c2d04ac38ca6))) (q (q (w 0x160c4484af795b2 0xcfc11b81d70492 0x1dc42d085a307f6 0x257c3d987bb0f62) (w 0xcec3b885f915ee 0x2a4a448c60911fa 0x1c3a57bc6ed09a2 0x1d4406c87a1131a)) (q (w 0xedc560843315ee 0x2bde3dd8491091a 0x2bdc57cc95f0a21 0x147c268860911fa) (w 0x1eaa448c8910c0e 0x11d44488af79142 0x191457b489191a6 0x22443d6842f1522)))))) (q (q (q (q (q (w 0x131a448c8d308ea 0x140450587ab02ca 0x14243d54a918a1a 0x28e420c87510986) (w 0x12442468a910f5a 0x2a444508a509523 0x234c23a88911523 0x86c19f8ada9123)) (q (w 0x2b341994adb8576 0x86c19f8adb0f46 0x2b5256dc6450576 0x11ea56ac10b021a) (w 0x2b3c3d64af78182 0x53a55ec8fd157a 0x10cc27d82b50736 0x2b042c1847b085e))) (q (q (w 0xb340ec82e705ca 0x8d40298049045e 0xedc56980110b4e 0x12442468ad90156) (w 0x1ec43b884ad157a 0x1eec46983af0676 0x17fc28f860311fa 0x77416640499122)) (q (w 0xcfc02980af046e 0x13ee1fb85a70996 0xcec3b880490f56 0x27ba024c8910c06) (w 0x13cc387872f0306 0x2a4406c87a31392 0x2374248837d0f4a 0x140428487ad0ea2)))) (q (q (q (w 0x12427d87ab14a2 0xcec3b888910c06 0x12647e87bb11a6 0x12227dc21b0665) (w 0x12647e87bb0cf2 0x8da3b8c4e91141 0x123219ec33d0496 0x2b6c3d54891878a)) (q (w 0x1684303892907ee 0x126024833b0a52 0x1eea469c309071d 0x18d4566816b15de) (w 0x23f646e87a50a3a 0x2b5a43cc43110f1 0x27263d5864514a2 0xb4a295c1cd0a55))) (q (q (w 0x71c0fb42d38396 0x7ee0e381fa83ef 0x188230ec53f0c39 0x73429746218a7e) (w 0xb460e582d08a5f 0x8e211bc1c9046d 0x72411d42398392 0x7e60e381f88477)) (q (w 0x187a16ac1cb05a9 0x72c167461f8a7e 0xb360e582cc859f 0x188a464c53f1191) (w 0x14ec2c046238a7e 0x161629d85848b03 0x23522dfc53d0b7d 0xe0c50f48d58396))))) (q (q (q (q (w 0x23d647a88be943f 0x2e2043c07f010d 0x72c19e40b988ea 0x8960e08224867b) (w 0x225a2b5c5330ad5 0xe841f448978d16 0x89e0e0822687d3 0x184a2b6c5330ad9)) (q (w 0x70c16146138a6e 0x16ce29a85b28587 0x1122225c3a30895 0x6fc0f744498746) (w 0x14960e2852483df 0x149a291c1c50a45 0x23ec3c14527838a 0x23e647c878291f7))) (q (q (w 0x26324aac0d512a9 0x14f42dd498d8d06 0x2a2e2808a8a8b77 0x145a495c79f1255) (w 0x191c4b94a918d0e 0x29ce3228a7292e7 0x257216ec53705b9 0x191425a495d839a)) (q (w 0x29be3238a6e957b 0x1752560c5011545 0x1a0c5424acf8b86 0x2a5624e8a94950b) (w 0x2aca462c6851189 0x1a4c0014ab38012 0x1a4e34b81ce8007 0x73a34bc699039d)))) (q (q (q (w 0x1a7c0e746998d36 0xe9e35d83a6839f 0x1b2a2e6c6db0b99 0x1b84351469b8dc2) (w 0x1a8e37086a68d3f 0x1a6234bc6e30d2d 0x1b641d346998dbe 0x1a9e36486c4874f)) (q (w 0x1af2001c6c90005 0x1adc35546bb8d92 0x1abe35b86ae8d57 0x4235ac6b70d69) (w 0x75400841c7838e 0x7360e6801083ab 0x420e4c1c90021 0x74c00841cb8396))) (q (q (w 0x1ade3bf801083a7 0x4235ec74f0021 0x1e6c00846c58f1e 0x1b2e3cb80108d93) (w 0x4236cc72d0021 0x1e4c00846db8f3e 0x4637580108dbf 0x78a004c00903c5)) (q (w 0x3c0f1400d801a 0x78e1d28524801f 0x149a291c3a50a45 0x14c40f14525874a) (w 0x148e298852283c7 0x14ba292c5310a49 0x14fc05c45278a72 0x14be20885ba8173))))))) (q (q (q (q (q (q (w 0xb721c4c67f0711 0x171446542dd8386 0x16ee029895c8a63 0x2a6a370c67d1581) (w 0x141c53a46e38a16 0x1cb633e8aca8dd7 0x1eda3a7c53d1565 0x27243bfc67b085e)) (q (w 0x1e3e1da844f08a6 0x4ea3c9c7b10092 0x1e4e3c983af0f62 0x1eda3cbcad5096d) (w 0x235221ac67b086a 0xf244518639067e 0x11c40e48601085e 0x102402b83b508ae))) (q (q (w 0x16843d880491252 0x1e4e3c9833b0a52 0x1e6e3c9852b0bfd 0x19e421789850f6d) (w 0x171c3cd86150f76 0x1ed43d883b50f66 0x6bc397479b8f26 0x1e3c3cd479f89ba)) (q (w 0x240e5478f8f62 0x171c33b479b801a 0x257632786769197 0x18023c7c4230f1d) (w 0xe324c2c4610166 0x45c19a49c986a2 0x2a6e33c87ba94eb 0x130a359c0030d65)))) (q (q (q (w 0x2b062758ab38812 0x1eda565c0cb0909 0x11bc5314ad38cf6 0x1804238860694c7) (w 0x2b5e4ad867695ab 0x1eac3da864f085e 0x2bbe4488a5095b7 0x2b6e274846f15b6)) (q (w 0x176443883750599 0x1edc4ad86ed0b5a 0x10bc21882e7014a 0x1e4c3da860308f6) (w 0x1e4c3d883b515b6 0x2a0c3db4afb8f1e 0x1e7c4384afd8f6a 0x2aac3cfc5d90cc6))) (q (q (w 0x16b457e83e11557 0x1edc4ad86430dda 0x182428e842f0862 0x2b6c3da851f15f6) (w 0x1e4c3c787b1076a 0x16b420c8aaa95f7 0x1edc451895b0dda 0x1474321842f0862)) (q (w 0x2bec2ff86090c2a 0x1ec41da8adb0f6a 0xb2555c7930f1e 0x1c3c397849f01a2) (w 0x6bc3dd87a111ce 0x21c431a88fd036a 0xf942ea85d90abe 0x1ebc57e85ad07c6))))) (q (q (q (q (w 0x1edc28e876f0f4e 0x2af2016c95b0f6a 0x18443dd43e389ba 0x80c14686350d2a) (w 0x17542ec86cf0abe 0x1ebc016879f03c6 0x256c327851d0ede 0x1bb43db87b50b5a)) (q (w 0x1eac3d4842f0862 0x2aac229844f08e2 0xed456d85410bce 0xb63c9878f0f62) (w 0x19da146c431144d 0xd7434a43e58c86 0x193e4a0838c8c23 0xd123b7c35914b5))) (q (q (w 0x21cc44947938c2a 0xd7c1c6479f8e1e 0x289e52b838e91fb 0x25763da895b12b9) (w 0x3400780091291 0x296e222860294af 0x1ed2555c6510ced 0x49c3d143e587ca)) (q (w 0x25bc1c5872f06a2 0x2bee3218ad695b7 0x2bfe0838445098d 0x2ace27584591565) (w 0x2b4c016c4230059 0x2b4c3c98a9a95a7 0x1e3c01687b1076a 0x17ba016c02d086a)))) (q (q (q (w 0x192c33b44358a42 0x1e944a086668f1f 0x2a6e325892c9283 0x25041ba89a90f45) (w 0x2506325872f099a 0x25024d4c51f0bdd 0x13a43d587bb0c16 0x1ee43d883b509e6)) (q (w 0x275c3d14941805a 0xc244b749d786ea 0xed423a8a4e95a7 0x1e5a580c9410f62) (w 0x192c39784cd088e 0x1e5c44887a88f2f 0x1eac279846f1602 0x1ee43d883b509d2))) (q (q (w 0x2bbc5274797805a 0x11d423784e90f2e 0x10bc4a087b1076a 0xc6c1908a568f2f) (w 0x43425b49418f62 0x2c06064848495df 0x6643878751093e 0xd7c3334b038352)) (q (w 0x182c3d2864b09ba 0x2c1e0638a06960b 0x1c3c3d088e70f46 0x2c140da88dd06ea) (w 0x1e7c3d248e78a3a 0x239c39781af0352 0x1e5c28e816b0862 0x1edc01687b90f76)))))) (q (q (q (q (q (w 0x239e12785be8f3f 0x2c262d08b058b52 0x124a585c7970a39 0x840e34b0d818a) (w 0x2c4630485ee961f 0x1aec36a4b138a3e 0x137425b46d58b66 0x10bc3cf4b158216)) (q (w 0x2c5e1fb84c88f3f 0x22843da864915ad 0x2c6e0b588fc9633 0x6a43d288730e5e) (w 0x127c38781b50366 0x2a44a44b1d8f6e 0x131c02a849115b2 0x2c862268b1f8986))) (q (q (w 0x2c8e3cb87b1076a 0x2c6e3d288731635 0x2c0c3978431036a 0x2c963db8b19088a) (w 0x2c6a593c3b713c1 0x1c3c58087510346 0x1114581872f164a 0x1ea458e84311632)) (q (w 0x1ee43cb851d1646 0xe3a580c7b7005a 0x2c043dd4b038602 0x1e7e217879f0f56) (w 0x19d428e81a310f1 0x10bc3db85090ea2 0xf1451c849290f3 0x1d4452888790f66)))) (q (q (q (w 0x24e243cc7ab0a12 0x21e428e81a31642 0x281406d89489603 0x123e0ce8939091e) (w 0x1c3c502c3171439 0x1bb458087a5091e 0x10bc21884190f6e 0x21e426184c700aa)) (q (w 0x1eda247c51d02d6 0x1c3c3d286ed140a 0x6740d181a1085e 0x5ac247844d1272) (w 0x1992247c8790a3a 0x123c3cf48798b5a 0x1eec3cb87b1076a 0x16c42d788f0891f))) (q (q (w 0x23c60c6838e8f3f 0x275a580c35114f9 0x1cbc31c84dd0c12 0x289a4ebc1af0732) (w 0x21cc32781a902d6 0x192c4eb87a50f6e 0x10bc3dc816b0862 0x123c0168b0b0f56)) (q (w 0xe6456d87a48c9f 0x11c426486390602 0x275e0b5877107ee 0xa342ea83991329) (w 0x275c3da895b0b5a 0x193c585842f0f6e 0x123c3d883b50f2e 0x11141f084c2851b))))) (q (q (q (q (w 0x193e1fb8b08891f 0x18e23cbc4450921 0x192c25a49d78c12 0x295e3d88a56944f) (w 0x155a56dcae70b41 0x3642484b0983ca 0x2c6628f85f49617 0x124294844515b5)) (q (w 0x2c6e0c8870e95b7 0x18b258ec60b0cc5 0x2c8e2b485db0402 0x124c24680ad08c9) (w 0x16ca594c3bf164b 0x15c42aa46d38da6 0x17c2596c3bf1657 0x940fb4b2f8a3e))) (q (q (w 0x2cce29185f09663 0x124a59ac3bf0925 0x14a45754b3781b2 0x2cee29485a09673) (w 0x12259ec11d0991 0x2cfe3d883b508a6 0x16825a0c1211291 0x25225a1c5b507e2)) (q (w 0x130c264845b024a 0x2d1e1b6800c968b 0x13fa58fc459163d 0xe2a5a4ca2d024a) (w 0xeac5a44b4b82fe 0x116402483fd0752 0x263e305898e9693 0x13225a6c1251459)))) (q (q (q (w 0x2d4609a8b4f87fa 0xcec12783a90b7d 0x2d4e2948b3b0b52 0x155a5aac2e90599) (w 0xe2a5abc55d07ae 0xf2c2494b598602 0x36c06a894896b7 0x2d7e05d80b496bb)) (q (w 0x2d8626480b108c5 0x1eaa594c3ab1651 0x139c28a4b63953e 0xeac2bc8a4a96cb) (w 0x13c427783b496cf 0x13c42ba8a4a89e3 0x62c5b4c72f09de 0x2dae3d888dd0f4a))) (q (q (w 0x16842d4841511cd 0x1a64354822491cf 0x2db606f84928d53 0xb0419a8aff0be9) (w 0x2b341be87a30f42 0xe1c17c4aff8ea2 0x1e943d085eb03ca 0xde457f85570cca)) (q (w 0x7da1c3c751159a 0xa62ab85550052 0x15bc1a284711495 0x2b3655c80288bd7) (w 0xed257fc5b50b41 0x14c11b4b6f8af2 0x2dc62d085a90b72 0x14425b9c5750aa9))))))))) (q (q (q (q (q (q (q (q (w 0x292a5bac4df092e 0x15bc1a28b7788ea 0x1ec40b98b6896f3 0x2d865b084c296d3) (w 0x2b325bdc3230c79 0x4842634b7d8ade 0xfcc4a4845b16ff 0x17543db43f3968a)) (q (w 0x292a5c0c55f0af2 0x1ee25c1c3ab07b6 0xbcc3104b858f1e 0x2e261f08a26970f) (w 0x1e925c5c0330205 0xebc1464b1b9636 0x764310428d8756 0x2b6a5c6ca4f0b02))) (q (q (w 0x2b3219dc5750676 0x117c3034adb8a52 0x2e4608b8a8a971f 0xb8c05783410599) (w 0x2e5620783b49727 0x2c6a5cbc4cd0cd1 0x250652b8941063a 0x17fa52bc05f0131)) (q (w 0xebc5b04985930a 0x1eca58dc64f11ce 0x1ed42e3895b0ade 0x2e6e2b78ad69733) (w 0xf9a5cec3c50aa9 0x93c11b43e78086 0x2e8630d8638973f 0xed25d1c0730841)))) (q (q (q (w 0x2cc42ae4ba588e2 0xf145ce85770926 0x1e403989489663 0x2e9c5738420974f) (w 0x11c4228834512d6 0x22441e28445164a 0x2b9e3dc864b095a 0x1eb45738af310f5)) (q (w 0x1b041f44ae7970a 0x17c37643e98d62 0x3043d2814f0326 0x299c39783231282) (w 0x18241a4813f0c72 0x2e0c3318669076a 0x100c0b581070f62 0x1c3c02083e90802))) (q (q (w 0x126424e84b5096e 0x1ebc5ba85150a22 0x111c32587ad0f4e 0x161c57387a90f72) (w 0x171c56687b28083 0x1043da85271732 0x2a4c3a84041970a 0x10845d381670dda)) (q (w 0x149c598413f87ee 0xf1422d8493027e 0x22821f4c7a91122 0x2b2a200c47508e2) (w 0x2da45b54403893a 0x2e9c2a784208d83 0x11544b5864f0c6a 0x2d842f583af08e2))))) (q (q (q (q (w 0xfdc28a86c11142 0x1eac1f4847d0f62 0x2b321f4c7ad0082 0x149c3da86491736) (w 0x236a1f4c7b907d2 0x25a41da85eb8802 0x16a412784111706 0x14b43d883f70b42)) (q (w 0x1ed432488ca8d83 0x1eac3d986c10f72 0x2c6a020c04107d2 0x21ec3c743e987ee) (w 0x9c00e81008d83 0x13c4264401d879a 0x232e46587b28f4b 0x11445d38b890841))) (q (q (w 0xf142228b2512d6 0x2be43d587b91122 0x1ee436080410f5a 0x1b063d68af30f56) (w 0x2244249845b027d 0x2c7209fc7ad078a 0x16842d589418c82 0x1043dd813f0a5a)) (q (w 0x2be436083f70f72 0x1c3a09fc0410f5a 0x1b06254849316ba 0x7da549c3ed15fd) (w 0x14443d64acb8042 0x1b0400281f6959b 0x15741068acd0d83 0x1eec3d683c5173a)))) (q (q (q (w 0x2b9e09f85270082 0x246a05ec0bd0169 0x2b9c57c491b8c16 0x232a020c0410f5a) (w 0x1043dc87b50c92 0xa3c34a4041827e 0x115c1da413f8516 0xeec4a4804915cf)) (q (w 0x1ed257cc7b10792 0xfdc5a94afb95f6 0x2d245a084fe95ff 0x2b8426583a90756) (w 0x11641fb80491142 0x223c1ed88a28093 0x2c6e1e287b10a52 0x19143da8aff0f55))) (q (q (w 0x29cc3d54b1d8c86 0x2cc658e8ad715fe 0x1eac57c833b111d 0x2d4c57f83ed07f6) (w 0x1eec58e8b3112b6 0x2be630a85fe8677 0x1245b14b1d889e 0x29ca024c0410f52)) (q (w 0x109c59f4b3190f6 0x2cc43d58b41885a 0x2cc628a8aa70dda 0x2d2622f81330995) (w 0x1eb4020833b1661 0x2c6c4ae433b95f6 0x257c1e2886d0f56 0x126c024495d8c4a)))))) (q (q (q (q (q (w 0x2b3419d895d10f6 0x21ec1f287ad0082 0x1eb40208acd12ba 0x1ec445340418676) (w 0xcee21289d08093 0x2b6a1f2c45d0921 0x2ac46a495d8ade 0x10457987ac959b)) (q (w 0x2bce17282cc8083 0x180a540c5731501 0x102c5234afb8c12 0x291e3c9833a8817) (w 0x2bf42c9856307cd 0x19043d387af0a42 0x1ed43db85ad12b6 0x2c6e2b78b9c87cf))) (q (q (w 0x2e742ae85730d81 0x2dc432746c1878a 0x108400f8b5b0a5a 0x13245a28127078e) (w 0xfcc1da4b3187ee 0x124c2ae83db004a 0x1ecc1e28b9d1642 0x1ec4598852707ce)) (q (w 0x1cbc27184df099a 0x10426887ab09ce 0x10821f9c7b90f5a 0x25245d38b218792) (w 0x14b4058812512d6 0xfdc1f484c916c2 0xfcc56b8b459142 0x1cbc26887ab099a)))) (q (q (q (w 0x19043d6804109ce 0x145c3d643f38f72 0x16a42db823696a7 0x257c1a2852d0b42) (w 0x494226840116a6 0x10ac26483b5024e 0x1ec445083f7084a 0x1eac273872f099a)) (q (w 0x2d763d6804109a2 0x157c3dd860b0c55 0x19044658b9d1636 0x1eea5b1c7a90f6a) (w 0x2d8c4658b1b0d82 0x1ed432087ad0f52 0x257c5be88ca8d83 0x149c360847d16a6))) (q (q (w 0x1eb41f98b5d0f6a 0x2c7a1f9c7b90c82 0x13443d583f3099a 0x2dfa360c7ad0082) (w 0xf242ad47bb88be 0xfac22989d09197 0x2c7e3d884c9098e 0x2c7c1f083f715f9)) (q (w 0x2bfc56b4b1f8992 0x49c3d18647148e 0x1ec42a081e3163e 0x1eac273872f0bce) (w 0x10426687ad09a2 0x2dec2168872948f 0x1edc2d68b810bb2 0x1ed44e883b50b8e))))) (q (q (q (q (w 0x131c1fb83eb08a6 0x2cfa56bc7b10992 0x171c3da84250856 0x49c3d18aad10f6) (w 0x1a6c52387b315ae 0x126424e86b10e1e 0x1b043d48b5312be 0x138c3d5872f07e6)) (q (w 0x1ebc26884e709be 0x10426687ad0f4e 0x124c056889087e7 0x81c2ad46b1878a) (w 0x2c40548a888d83 0x257e192863c8f47 0xeec5b94a478aee 0x2c7e5988b4495af))) (q (q (w 0x2e741db86e30f51 0x17642af8555070e 0x149c4ad85ad0baa 0x13343d08b1f0f6a) (w 0x139c39783f30a1e 0x1eb402084d10f56 0xe1e3db87b90c82 0xe1c3d98b1f07cd)) (q (w 0x133455386ed0866 0x1eac27184df07e6 0x104273872f09a2 0x2a5a1c3c7b90f5a) (w 0xf8420c8afd0a3e 0x10b41da84530986 0x1ec455386ed084e 0x16b44ad84cd07e6)))) (q (q (q (w 0x13443d58aff0f6a 0x1edc1c387ad0082 0xf9c2198ae287cf 0x3f21f3c7ad07e6) (w 0x1abc1494ae38182 0x16542b286bf047a 0x5fc2ea85d90ac6 0x131c1f0811d0ea2)) (q (w 0x190c2d684530986 0x109c21687b5076a 0x1ebc3d886ed1682 0xfcc27184df0f4e) (w 0x1eac273872f070e 0x10426687ad09a2 0x2d043da85c70f6e 0xe1c1f98aa70dda))) (q (q (w 0x1eb402084d10f56 0x1bb421983e70f66 0x1063d683f3154e 0x5a2149c4470909) (w 0x117424643878232 0xdb40a743e78772 0x104146813a87e7 0xee424640418f62)) (q (w 0x11d41da428d88b2 0x15961cc863c8ac7 0x102357c447144d 0x1dfc02046ed8cfa) (w 0x18f2020c6ed0f5a 0x147c2a446ed8642 0x1ebe29488a28eff 0x16fa3d9c9190c59))))))) (q (q (q (q (q (q (w 0x71a3dac62303ba 0x124a3dbc025015a 0xfdc3e748a3878e 0x2a9e32286430f8a) (w 0x9b257ec1190ee9 0x180c3e94aff8436 0x125420f84ca963f 0xc5c3ea449588b6)) (q (w 0x2cfe14288c49663 0xffa5a0c5290b51 0x10825a2c421084e 0x2d4e51583c70982) (w 0x2d762b385690f3d 0x2bf2517c5c1145d 0x182c58f4afd8236 0x140c28b4b1f8c12))) (q (q (w 0xa441c64b63893a 0x26ae32189aa96d3 0xe325b5c5c90ced 0xd6c1c54b73850a) (w 0xb843334b758626 0x1a4a5bfc35b0716 0xed25c0c27b04fe 0x1dd25c2c4f509e6)) (q (w 0x2e263e5800f001a 0x2e225ccc17d1521 0x147c4b84b898012 0x2e6e1bf875292e3) (w 0x10825d4c2831391 0x179c5364bab8102 0x132405884c294db 0x2e263e58b88975b)))) (q (q (q (w 0x2e225d7c68b0ced 0x5625d8c36f06da 0x2c12051c1550146 0x2e3a582cb3b0a52) (w 0x18025c7c775118e 0x2a8a5d9c2c70c2e 0x19f42894bb58cfa 0x54c12b8064976f)) (q (w 0xc7c5c44bb982a2 0x2a42484bbb8632 0x2ef63c188bf08b6 0x157c21289e90ed1) (w 0x156c3748a0b076a 0x1e4042844d119a 0x1e24570801f0042 0x1e8c1e28421009a))) (q (q (w 0x141445f878312a2 0x27a60c487288f47 0x9da5dfc8a30f05 0x26ac5074bc184f2) (w 0x14c3aa835913aa 0x2b643948789026a 0x132c26684f10152 0x1da4339866f0986)) (q (w 0x22fc1da844d0922 0x113452189510f06 0x22fc3c18951076a 0x2756213842d0866) (w 0x22fa5e1c0a90f11 0x7941374bc58996 0x2f2628f8596978f 0x27625e5c48d0f05))))) (q (q (q (q (w 0x2a426549d99342 0xf1c45f87890922 0x18d25e6c7831796 0x157c4ec8b7796ee) (w 0x1ca41db86750a8e 0x22fc3c183b909e2 0x253c3b5875f12a2 0x103c3aa83b514c6)) (q (w 0x22fc4a88bc5026a 0x2f2c1dc85410a56 0x2f3449e8bcd0f06 0x27665e58419117e) (w 0x17ba5c6cb8d1495 0x1e225e2c6731342 0xcea5e6c081010a 0x22fc4ec844d12a2))) (q (q (w 0x2e0c1da4bcf8f06 0x2efe00f8bbe97a3 0x25445e883a91719 0x1e0c45f8459089a) (w 0x253c5e78bc50a82 0x1e0c45f84590ed6 0x2a624ecc9d9088a 0x16843c189510772)) (q (w 0x27444b44bc593d6 0x16842d4824f0822 0x254422c844d0a5a 0x2f3e4f588bf0f06) (w 0x169c3aa85ab132d 0x2a43c48053026a 0x2b84339866f0922 0x1ca44f584cb099a)))) (q (q (q (w 0x1e0c24683b909e2 0x2f3c4a888bf1142 0x18d24ecc54113b2 0x27ec2d34b119622) (w 0x2f4e4cd876897a3 0x2f5624687b70925 0xf145ebc5270aba 0x27ac3c189d90eca)) (q (w 0x22fc43688bf07f2 0x1e0c4ec8765078a 0x2efc22d878897b3 0x1d941e28421091a) (w 0x1e0c45f8bd913b2 0x105427884fe977f 0x12342d384c9089a 0x254453b855d0a4e))) (q (q (w 0x22fc3af87a3145a 0x2f642108bbf009e 0x27643b28783078a 0xed42158bd297b7) (w 0x108403384c9081e 0x1ba44a88675078a 0x22fc3af87a313aa 0x10845df80811416)) (q (w 0x1d943c183c517b2 0x1e8e5ed81e513b2 0x1d943d1844d1121 0x1e8e45f878313b2) (w 0x1e0a4e1c9c30ab9 0xfac55a49d59122 0x1f7a55ac8bf13b3 0xaec3c4813515a2)))))) (q (q (q (q (q (w 0x180c083873d0152 0x100451684ef0922 0xf1c33989eb1142 0xee455a83b5117e) (w 0x14144a887831796 0x24f43c44ad18f46 0x2b5453184910156 0x2ad41da8ad10a56)) (q (w 0xf1c4ea88bf12a2 0x2ad63c18bcb0772 0x1414420867312f5 0x26d24bdc9f70f46) (w 0xdd450583ef03da 0x27dc4a5897b06f6 0x13bc248873d018a 0x275455a87a30a0a))) (q (q (w 0xf1c3c4895513e6 0x25ee3c188bf1796 0x131a568c2230b2d 0x1e2445f897b177a) (w 0x25ee3c18bcb078e 0x2ef60eb829b0b05 0x277e26684ef13bd 0xedc33a8aa50c79)) (q (w 0x27544a58ab5129e 0x19bc43c4bbf9796 0x269a5e9c3590ce6 0x282c1f7822300d2) (w 0x83c006829b0552 0x1bec33285ab0bca 0xd645e9883f0866 0x186c26281250e7a)))) (q (q (q (w 0x19bc31a8b770c12 0xfe45df8ab50ce6 0x254445f87a30a0a 0x19d45528a0f12f6) (w 0x252c55a894f076e 0x277a4d3cbcb13aa 0x1e8c28288bf0cde 0x269c421893d0c16)) (q (w 0x25ec1fc8af10fbe 0x141455a8841117e 0x14c5e1497b8f46 0x27ac2d484cb0922) (w 0x2f2c1e388bf12f6 0x275455a852d0f06 0x25ec4ec83b492f7 0x22fc4a88bcb0772))) (q (q (w 0x27ac264497b8f06 0x19d413749a7917e 0x21bc5178a0e93ab 0x1e240268081134e) (w 0x19bc2498421003e 0x1e0c45f897b08b6 0x1414212883f084e 0x292c44149a78f46)) (q (w 0x19bc2d68acf0abe 0x25ec22c844d12a2 0x1e8c2828783117e 0x14b45e28a0f1296) (w 0x109441f89a7078a 0x25ec22683b508b2 0x14144a888bf0f06 0x22f43c449a78f46))))) (q (q (q (q (w 0xee42498421003e 0x1e0c4bd845b134e 0xc244ba48bd917e 0xdec1ba8a0b07de) (w 0x10b437d817513ee 0xfe43c488b513e6 0x11341da83b908b6 0xfac282895112f6)) (q (w 0x1e8c3c188bf117a 0x210422286731412 0x29dc4a5894f13ee 0xfac1da83b917aa) (w 0x14141fc8951089a 0x22fc4bd84590f46 0x1e2645e89eb0f06 0x220a45ecbc714ed))) (q (q (w 0x2f3c4a785db1622 0x19d433788bd1296 0x116442084450ce6 0x10ac41f886f07b6) (w 0x10b437d8a0b00d2 0x11343c4840f076a 0x254445f878312f6 0x10823d1c7a30a0a)) (q (w 0xed41dc87a3179a 0x11343c484bd081e 0x1e0c45f897b08b6 0xc241c5478392a2) (w 0x1e8e1a787898cde 0x23ba45ec30905f5 0x2ac0e548bf81be 0x13242378b949297)))) (q (q (q (w 0x2d542ff494f8996 0x26d41f749518c0e 0x269e22c860692f7 0x11642ff82e90c0d) (w 0x26d41668606936b 0xa444e449d988b2 0x27ae0f282fe93bf 0x1e1a4f9c37f0f05)) (q (w 0x7da4fbc0df01ba 0x28262aa855d041a 0x1be2505c3c50925 0xa1414188310866) (w 0x1c640c888d2941f 0xfbc3378a0f166e 0x2922525c7c506f2 0x5a2507c3ef141e))) (q (q (w 0x1e1c0618aa58236 0x11c405382f511ea 0x1c6406c8b0b01fe 0x1f1418083090c72) (w 0x292c1e3837907de 0x22ec41389f30f56 0x46c3c34ab58f06 0x36458581690162)) (q (w 0x1be438c873b00f6 0x2d560c981910316 0x283c1858ab51069 0xfbc52583c716aa) (w 0x22ec3c183790f8a 0x283e4f987ab104e 0x1e8a525c3790f05 0x61c4424ab58306)))))))) (q (q (q (q (q (q (q (w 0x2d5605d80fe910b 0x1bec141806713a9 0x292c1f7878300f6 0x27cc50785010f5a) (w 0x11744fc884093ab 0x2824544851f088a 0x27540f6883b078a 0x1f1c4f987ad0ce6)) (q (w 0x283c280837d0fbe 0x22ec3c180dd000e 0x2754526816893ab 0x27563c188bb01ba) (w 0x20fc5dfc4330df5 0x3fa5e1c2850506 0x1c6c5858bc588e6 0x61c52483010612))) (q (q (w 0x228c477811b0e7a 0x10cc37d8425076a 0xfbc5e187c71216 0x23344f987ad1496) (w 0x275447a878302d2 0x2f1e45d8a0f0a02 0xed40c384270df5 0x293c18084711492)) (q (w 0x294c441855f0c7a 0x1cf42488541107e 0xfbc5e1890b0236 0x23d40b488cd1496) (w 0x27cc3d688bb13aa 0x283c2808bc70f06 0x242c1e2883a9217 0x1e0c45188ef14be)))) (q (q (q (w 0x275450785011176 0x294e0c68a1c9217 0x1eb41e289cd142d 0x1c6c18480c513e6) (w 0xfbc45d890b01b2 0x14043c187c71496 0x2f245044a17941e 0x88c17e81ed1076)) (q (w 0x10841f083fb107a 0x23bc38d8309142e 0x242c06280df01b2 0x1f1c3ef89d511ea) (w 0x1eb452583ef06fa 0x19d445d8a0f0a02 0x23d64f987830ce6 0x1ec21083e10b2d))) (q (q (w 0x165e3c186730cea 0x147c2cb88f10df5 0x1eb45e1866f0aba 0x2a44a748f193e6) (w 0xf241e2841901ca 0xfdc0b1894e9217 0x1e0c48588f1107a 0x3ac53b883911ea)) (q (w 0x23bc0418b2082c7 0xfdc4a7812f0256 0x26ca485c8390f06 0x10740b489b3825e) (w 0x1e0c0b188f10792 0x23d453b890b107a 0x10644d9894e82c7 0x20e447a87830792))))) (q (q (q (q (w 0x35c06988ee91e3 0x253c1fc841b02d2 0x26ce41c88f50f06 0x4743ef88850e79) (w 0x27563c1866f0262 0x26cc38d830902c5 0x147c2cb86fb13aa 0x242c41e88f10aba)) (q (w 0x23d40f6883b14ee 0x27cc3d68bc303ca 0x165e1be87de82c7 0x29dc485883d0446) (w 0x79447a878302c6 0x1eb43e381ed1076 0x19bc1c6416393e6 0x293c05b884291e3))) (q (q (w 0x242c200851f1076 0x88c41e83f70b52 0x27cc3d688390436 0x10b41da826b107e) (w 0x61c37d8433084e 0x1cf41a78bc311e2 0x19d4098811d0fbe 0x1eb441c88f50f06)) (q (w 0x58e0b187c713e6 0x26cc485c3db0c79 0xc0448c83090e36 0xe240b187c70706) (w 0x1f7c4f987ad1786 0x16820b1c78306fa 0x1fd24d9c5a9173e 0x58e3c1816306f2)))) (q (q (q (w 0x275638b80dd0e19 0x42507c3c50ab9 0x1ec03f808712ea 0x1e0a043c7830106) (w 0xee401b497582ce 0x21c18084930206 0x1ec00881630326 0x1fc04188f901da)) (q (w 0xde41f748f98f06 0x25d43c188f9142f 0x1e0c041807f0e1a 0xa0c33789c891f3) (w 0xfac4a74b9f87de 0x64c5cf4bc38752 0x125447d86f71246 0x4ac1bc837d07de))) (q (q (w 0x58c28188f511f2 0x23e64ba878300f6 0x1f0c1f789db1315 0x12541bc88fb0dee) (w 0x58c28188f50256 0x3ac4ba878300f6 0xc24043449591f2 0x1fc1bc877507de)) (q (w 0x440c787830106 0x1ec04188f9092a 0x21e0b1878300fe 0x2c2c07f844d0185) (w 0x125618083090e1a 0x75424a818b13dd 0x2d4c3ba87790db2 0x4bc08e837d02c6)))))) (q (q (q (q (q (w 0xde41f788f502d2 0x30a24ac783010e 0x3fc31c847905ea 0xde4180891313b6) (w 0x1f0c47a8169023a 0x27bc3c181630a06 0x125449187390316 0xde41be811d07de)) (q (w 0x140c47a878302d2 0x248a23cc08702c6 0x6143c1837d0f46 0x12563c18a1702c6) (w 0x140c3c1837913b5 0x273440e48f982c6 0x1e2247dc7a914ee 0x131c23981530692))) (q (q (w 0x64447d84f1076a 0x4741bc8bc307de 0x1c5c47c84950e72 0x23d43c180d7004a) (w 0x140c4f9881b018a 0xf544a7449582c6 0xfe409787898842 0x238424a87c291f3)) (q (w 0x23d43c1881b11f2 0x11e404381630a06 0x7b41bc897a892b 0x7342ae86c50eea) (w 0x1b6247dc8f9038e 0x131c0c887a309e2 0xdf40b283ef0ef2 0x23ec1dc848b06f2)))) (q (q (q (w 0x140c06c89d5018a 0x252406f88f90eea 0x132a3d1c0df11f2 0x23e61fc812f123e) (w 0x37c47c878b0f45 0xefe1df83b48f47 0x1e0c23c87a30929 0x21c0b188f513e6)) (q (w 0x1c5c0c889be88f3 0x34c1f789230f86 0x5a41bc837d01ba 0x1e0c04384790256) (w 0x21e0b1850311ea 0x16a20b1c3c51411 0x67c1f7447987ee 0xa140cf87f4892b))) (q (q (w 0x1eb4043878310de 0xe341f7419f93e6 0x21c0ae87828f47 0x23e614386f091eb) (w 0x23ee1f085ab0b4d 0xdf41f789c90fbd 0x5ac3c1866f06f2 0x1e0a48fc19f010e)) (q (w 0x2a3a4a4c08702be 0xfbc0b589f30cde 0x25d63c1808706f2 0x1eac248844d0091) (w 0x19bc4ba838f050a 0x247c280816b13e6 0xde41f7808702be 0x28f421040498f06))))) (q (q (q (q (w 0x228c38683f912eb 0x1c6438e849108b6 0xed41dc8b368e1b 0x215a4bdc97507d6) (w 0x11344bd498b92b2 0x26542ed497b8922 0x21cc4c5897b106a 0xc24185870d0336)) (q (w 0x57c1f780490602 0x1e0c33a866f06f2 0x140447a808713e6 0x1a8c3494049923e) (w 0x1c3614288d28d47 0x1dd24bdc40f0885 0x228c4ba845b07f2 0x1f2c3e289490922))) (q (q (w 0x23d448f85010092 0x1bec28086f88093 0x1c6c2808718923f 0x1eb428087aa9317) (w 0x14ec5ce88468f5b 0x14043e249958a72 0x27cc3d64a3d8f8e 0xde41a883ee8f5b)) (q (w 0x23de3c1837d11ee 0xc2448f819b1315 0x19bc1c6838b0506 0xfbc3d6808702d6) (w 0x28f447b878306f2 0x23de29085488f5b 0x241a48fc3c50ab5 0x12442268907919a)))) (q (q (q (w 0x10cc15a85e49317 0x77c29d853d109e 0xfac4ba4a3d83b6 0x25d23c5c98b0f16) (w 0x116c3c583f9147a 0x25241bc88a30922 0x1e0c47a80490f5a 0x19cc199404993e6)) (q (w 0x8c2ae478b8446 0x2bfc2d347ad8042 0x107e20f89b291eb 0x21c3c181610091) (w 0x1244f988fe8093 0x118c23784c891ff 0x2c072494995e2 0x29dc2214975800a))) (q (q (w 0x27ce1be87829317 0xa1c14284950ded 0x22ec4f28788892b 0x5ac47849e58092) (w 0x1f0a478c3ef010e 0x1ce40ca87170e1a 0x292c1f788f1069e 0x140c24a89f31246)) (q (w 0x21c0b587830cde 0x1f1a24ac8ff0092 0x21c0b5866f0e1a 0x65438d849511fe) (w 0x21c3c1834f0e7a 0x23c63c18a17092a 0x1e8a240c2c10901 0x5ac3c1866f06f2))))))) (q (q (q (q (q (q (w 0x23c424a819f010e 0x12562378462833f 0x1e0c0cf837d1245 0x140c41f419f8092) (w 0x67e0cf80491042 0x276a3d1c1ed1075 0xe341c58283142a 0x23fc043816b0cde)) (q (w 0x1e0c3e1837907de 0xde41f783510092 0x1243c1837d1246 0xed45e48a6491e3) (w 0xf8433986750856 0x88c0cf878907d6 0x58441c89e5107a 0x140c45d808702ba))) (q (q (w 0xdf449188ff11e2 0x20f20cfc0490f06 0x58441c89e50f16 0xb0447f808702ba) (w 0xdf4491819f1082 0x23c428187c70092 0x32c45e41618f06 0x1cf40ca871b0f17)) (q (w 0x21041608161069e 0x23c428187c7033e 0xde41be83ef1246 0x12602480870f06) (w 0xcca043c56f0aad 0xd4c19941618576 0x13cc09d419f857a 0x12445dc51d0f07)))) (q (q (q (w 0x23fe218804891e3 0x20d2491c2830719 0x2d742ec48939126 0x2796337896c93b7) (w 0x10d24f9c51d0091 0x19bc58144358ce6 0x68437c828302d6 0x1240d183ef0a0e)) (q (w 0x10bc0244a1591ca 0x28f42ed8a5c947b 0xa0c2af86750cde 0xfbc28381a10df2) (w 0x292e47280490346 0x224c5258a150c79 0xfbc37c8a550506 0x5ac0d181a1033a))) (q (q (w 0x239428380490cde 0x28fc44283ee8343 0x2394337837d06f2 0x297447f86f9050e) (w 0x1cea449c507147a 0x24140d0889311e2 0xdfc47241a18a0e 0x16a20d0c1a114a2)) (q (w 0x1fca449c5a3081a 0x1e8c3e348ff8dc2 0x24161af8b728f47 0x5f43794a158cf6) (w 0x1d1a51fc7f50eae 0x292e3f487690212 0x1cc2528c5b70b45 0x239417c87c507c6))))) (q (q (q (q (w 0x72c1e4855d03ca 0x55c1f082bb07f6 0x114c239837d0682 0x293c1da8b1d14c6) (w 0x224c5288301088a 0x168c12d82590b52 0xb8c3cd88d5045a 0x18d429d8a670c72)) (q (w 0xf8e30085ff0166 0xf8a52ac67f071d 0x18ea1f1c63507b6 0x243644a5d87b6) (w 0x1de2547c853001a 0x3c3f1800d0012 0x2c0e22385f295ff 0x2c7625f846f08c9))) (q (q (w 0x1d8c004800d0d79 0x26aa59bc763001e 0x23b25a9c35f09ba 0x1fe4004800d001e) (w 0x16f620885bc973f 0x2cbc2d14bc38bca 0x2f1e294855c965f 0x11825e4c5290aad)) (q (w 0x12a43844bcb88de 0x12a438c4bcd8e96 0x134c3994bcf906a 0x11441da4bd38fbe) (w 0x1344273873a97b3 0x2f76305870497b7 0x296a5efc51f0ab9 0xeac27e4a5b8c12)))) (q (q (q (w 0x2f6c4b24be18752 0x2f6e28f859292cb 0x3825f1c5ad0ecd 0x15225f2c49115b2) (w 0x10f41da4be78ac2 0x16dc2d34437886e 0x2fae1148a5097d3 0x13225f6c67b0ba9)) (q (w 0x176a5f7c3fd024a 0x1e435e4bf18b8a 0x28cc3ae4bf380e6 0x15525fac7630c8a) (w 0x3f22bec57d07aa 0x2fe60d88bf7806a 0xe3a5fdc3ab01dd 0x2b541da4bfd8d16))) (q (q (w 0x1d745a182c717ff 0x19143b3876b0eaa 0x1d8c32186410c8e 0x300e2b785e49803) (w 0x2bba602c055026d 0x1a2c5634aef8ca6 0x301e1ba8756958f 0x18da604c4470be9)) (q (w 0x10fc1da43218642 0x303609384c69817 0xf8a3bec67b0ef9 0x13443ae4c0f8a52) (w 0x304e33c862e9823 0x7c4166800b1365 0x185c5348b37182b 0x305e29485ff0c0e)))))) (q (q (q (q (w 0x14a430b8ab9166d 0x306e2088b3a9833 0x1af41fd8b0507f6 0x306430083450166) (w 0x2b9a60cc3c90a52 0x8bc59d86bd07da 0xf243b18c19049e 0x115c35e4ae78776)) (q (w 0x16a444983fb076a 0xf24294876315ce 0x15dc2ab4ae78776 0x16e460b8b370aef) (w 0xed444983ed1676 0x2b9c2ff86150c2e 0xeec1e485290ec6 0x2b9e1f68c1a8b73))) (q (q (w 0x2c1421784830ebd 0x115c47286bd07f6 0x120e3ad844508a6 0x2cdc2b98c150aad) (w 0x16a4582824f14d2 0x186420c85291676 0xed456a84830bfe 0xeec2dc876d15ce)) (q (w 0x14a43b183c50792 0xff435e4483876e 0x2cc16645b988be 0x30562b883b495cf) (w 0xea45824c178b6a 0x282260ccc170b0a 0x120c29480050466 0x2cc0fa86bc983b)))) (w 0x2ecc2ff8601046e 0x7d411b4c1f8c2e 0x180405982c70d7a 0xc218bfe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,69521130735134064464044180),(20,1044962122310992040),(22,1094498417932353582),(23,16616688732438838669006218255830958086),(32,11677712430),(36,1835103),(67,1121528813870399654),(81,8117414157133615882380),(91,36574175471427834958241839),(92,136355885326525),(94,64383048328715367900954771),(118,92918531571846),(119,132506453811412),(156,981886983952629915),(157,15302664404),(159,123616834470152191827386402),(166,121508719665298),(176,806211407535628330),(177,1040455773166354566),(207,549471593823641642),(208,119861129502807),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,136905439903956),(233,95117554827398),(234,99515601338502),(241,194621209362531),(247,10847144907794660253702),(251,95668787273862),(252,126455112851590),(253,126455515504774),(274,10994736874783114616842),(275,10994736881380184383498),(283,837765199746654346),(284,1053944579064430763),(285,1053944578930204810),(326,133605361377481),(329,4243174525351855054870),(348,8855301946026721869968),(353,11289920815357093109778),(358,102266662445202),(359,133053390684339),(360,133052988022930),(361,1089973376486105234),(362,133053390676114),(366,37178785752499914044407826),(400,1121530463204679849),(405,136351858401432),(413,16175104212),(414,851278747542053002),(418,136905574195431),(451,5903674262249538740366),(452,35738087784496),(467,14794739153262386675778),(479,8523422700980582056135),(497,1121530463943221474),(498,133605092409491),(499,133605092827283),(500,8929305124793776562390),(503,12885680192),(505,58337349238422802915295372),(512,134705946779861),(513,3579091736498885025817),(517,1026942225236975816),(527,71032730726999372837544074),(538,4280162597888548659282),(539,125359426797713),(548,12470404365078758055954),(549,12470512453668838203410),(572,129207784661162),(576,36574249222369283047620663),(577,8966176092742223118366),(583,120960976576587),(586,1089992620221554834),(632,1026942225773822109),(636,111606940524626),(637,770182610516664370),(652,4722911471757045268505),(657,194620672491619),(658,194621209395299),(659,16242262243),(661,15705358563),(662,16242229475),(663,130307832815788),(664,508942495175229478),(689,1103507267864068296),(690,136904768495777),(693,13282160193960348811304),(694,13282196226605859799080),(699,1121523315976249510),(702,1085494518957547689),(704,1080992019110232232),(705,74962293209726508034556072),(706,1117024664621220008),(715,123155973406778),(716,4722911482202070376473),(722,1058470171004756141),(729,13429734148749316948012),(732,601709891565221448482181660702),(733,8929287106547042967691),(734,15906717868),(735,131957301805228),(742,14905473675745592918062),(756,553991138517336086),(757,9187564046525453263061),(776,123616354697178089397747746),(777,13724918087124272185396),(782,136355885498580),(783,136355885498548),(784,134706416484532),(785,136355885252788),(799,125907034644600),(807,1080993118353580236),(838,14351864145614343323654),(839,1035945575596540038),(840,2312442300355490579888528234397714),(841,14315123789751604543522),(842,15089887040847405711394),(843,14499591230488700059682),(844,14647165183078376472610),(845,3187043),(846,963869287847886934),(847,3186983),(848,120960977158283),(849,11031603344631304355874),(851,3318099),(852,2150183021712667094620374800023562),(853,3350827),(855,4243174525901812195402),(856,15503909011),(857,11326598117525976858630),(858,3350845),(859,80273610948675),(860,128108407193804),(861,14942313105852063088706),(862,711649014735487006),(863,15052993570294320398402),(864,1044962120431968425),(865,3187027),(866,1035908187906162790),(868,1089951383434608754),(869,1080944184179867760),(873,14610325769466728251436),(874,2271899778577775247328590166507564),(876,702641815480746012),(877,1116972981198831736),(879,1053922586415644778),(880,53332421574688),(881,396364600662482975),(885,4243165518152532975642),(886,136904768495785),(902,38689795484593007452487705),(918,60479649832991),(935,71637378225854510466957447),(951,4722915981403919704093),(952,1058469622188777682),(954,80273610948662),(956,837749804301860922),(958,62129789821032),(959,1022377595532795942),(961,125359426871453),(963,981864992377716826),(964,1026941125120966798),(965,391848905400533017),(967,576523981604765787),(969,1121529914053157077),(971,14429634643),(973,8412526043962317013138),(975,2292182186367447838471540521107490),(977,1035951066040360999),(978,8412701696994047139994),(982,127008760782983),(983,614091710584585833374241325254),(985,614085966415573287168759365728),(986,9150688574425945243852),(987,116009685147786),(989,1094495670428213395),(1078,133605361377478),(1079,8264925050529462878257),(1080,864786793550454801),(1081,864786795631353905),(1082,13557637262),(1083,14430126151),(1084,4722915985803443003452),(1085,131956831797359),(1086,4058499894839557218321),(1087,4722659247634904252433),(1088,4058747620858488348719),(1089,9150621011627119288416),(1090,4722659249284238778385),(1091,6420237140058287759494),(1092,4722875425365424341009),(1093,4722911482203211309111),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,15503909074),(1097,129207784546474),(1098,576514084523212831),(1099,53332220059679),(1100,8486484160886587252763),(1101,576521231751929915),(1102,576527830096863326),(1103,544971292731129894),(1104,129207382008018),(1105,14429634695),(1106,125358554316945),(1107,15302557841),(1108,4058747597217511890986),(1109,9039999100585275711690),(1110,4722875425365424463904),(1111,8855419025868775497821),(1112,8855139778499468304443),(1113,8670739917045080899614),(1114,118210788794503),(1115,128657491705979),(1116,131956831281259),(1117,125359426371741),(1118,292764215704494102),(1119,67707778714526292569571424),(1120,4058765613815044628494),(1121,1008885485730537503),(1122,299615645720186736861138780192),(1123,1094477525801844870),(1124,136355885252793),(1125,127558852329607),(1126,14430052502),(1127,4464621033075656671270),(1128,4722911480553876947000),(1129,4722659247085215547417),(1130,102266997989522),(1131,576496490391207968),(1132,436884901942722591),(1133,136905574195437),(1134,12952387614),(1135,5940563246797531381790),(1136,963850593868234838),(1137,576514084791648287),(1138,119861130018911),(1139,1080993118353596618),(1140,119859250683962),(1141,707150362641645626),(1142,864771402066083904),(1143,1008886590141939808),(1144,125355064270943),(1145,125359426871515),(1146,71335294236765365886902286),(1147,4243246591743059877926),(1148,6862837375892594237487),(1149,129204025663563),(1150,576496489652813853),(1151,8043645160598039691296),(1152,123709286776896),(1153,131957167767754),(1154,4722875425364820361245),(1155,64987585142590368145031302),(1156,15101173920),(1157,16711753912),(1158,806211407535628314),(1159,517946396431925270),(1160,963857192078991494),(1161,1117010368217661497),(1162,1117015867252219958),(1163,9187347831406638301320),(1164,1117015865775882297),(1165,576527280475177020),(1166,16309330098),(1167,127558852731046),(1168,10670784566),(1169,4722659249833927507985),(1170,864778549428609088),(1171,67077793497182),(1172,1094504467595583658),(1173,74959267578856266007511130),(1174,36876480672772091640733722),(1175,9187528005075795230806),(1176,16644833409),(1177,136355549806721),(1178,136354475286582),(1179,131951596937240),(1180,963865988372881454),(1181,125908443971679),(1182,120960977617035),(1183,1080992564033478686),(1184,576527280475308124),(1185,1053928081825734717),(1186,1117012564959494239),(1187,1117010365936238687),(1188,599229175598864247485581377675),(1189,98416425255046),(1190,8929278060856559296542),(1191,1026941125121343642),(1192,1094498968359354514),(1193,16309330130),(1194,118211795427475),(1195,131957099716711),(1196,16711983288),(1197,131957100232815),(1198,9187573055923731357870),(1199,136904768299161),(1200,1053965465556877359),(1201,1053965469784858720),(1202,123159933321309),(1203,129206173802669),(1204,16108069036),(1205,131956429463696),(1206,576527280475144248),(1207,35737886261277),(1208,1022384193743511634),(1209,481917598876016666),(1210,117657945956491),(1211,4501523500931586908186),(1212,4501523500381562445850),(1213,1080987070703927440),(1214,6494024117452704669832),(1215,4501514521223344439338),(1216,132506721845357),(1217,4722911480554346872935),(1218,9003105606939157643476),(1219,136352328261805),(1220,1035947767102824487),(1221,8855477610053501239440),(1222,544999333096251417),(1223,38690127778220903135797340),(1224,4501528034770401321015),(1225,4722875450107925749777),(1226,15369691238),(1227,4722915981403986812957),(1228,770176012574310414),(1229,4169459582458442948622),(1230,2028404384168011861222355525255174),(1231,837748149664858128),(1232,1116979576859156510),(1233,522480785271021618),(1234,9150639008432972570679),(1235,1094498968963571890),(1236,1022384193407967314),(1237,576522881891795004),(1238,1103452285638115388),(1239,549505682710872114),(1240,4501523500931586908202),(1241,8670987639222433071242),(1242,1094498968963571893),(1243,725149913113395248),(1244,725149913113395256),(1245,1008927826727501980),(1246,427877702687981600),(1247,3505174140419878158361),(1248,98410049232918),(1249,8523413684425008275478),(1250,797207507151290400),(1251,1116976274834137143),(1252,576496490391142432),(1253,990912328639144095),(1254,463901551636111382),(1255,576514084926349344),(1256,132506453704908),(1257,4501523500381562552346),(1258,48060409819999336426815512),(1259,16711614581),(1260,8966135553749580988562),(1261,174244678729141403905099502690783086379042),(1262,129207784136843),(1263,4722875425365625667601),(1264,129207314727054),(1265,129207784038539),(1266,544998783206490168),(1267,4722911454162376327200),(1268,5829873742162616893457),(1269,91812912316438),(1270,4722659249284775673885),(1271,3505174140419945267229),(1272,517946396499173414),(1273,14765260895),(1274,7084261359569871495198),(1275,8043748777478558138458),(1276,4501523521823851372599),(1277,1067423488015188016),(1278,986406529451647123),(1279,4058747597217511890958),(1280,252231819058208793),(1281,544965794837291033),(1282,36574175435380891769315345),(1283,517946396499173398),(1284,1040455772025503878),(1285,15503909014),(1286,990912328639144083),(1287,127008761372838),(1288,1103514963975757970),(1289,58336906516558436010918024),(1290,508942495175147549),(1291,10671087680),(1292,125359426855072),(1293,129207314825370),(1294,4169392038360845123601),(1295,1080959577744744497),(1296,1080943079768596527),(1297,463901001544753174),(1298,4501528034769327579191),(1299,4243174525901812154442),(1300,9150449786876590481433),(1301,118211594076295),(1302,1094495120404332698),(1303,70376328355888),(1304,127008023068814),(1305,1026944424931451080),(1306,864776894657568827),(1307,4722911482203815600184),(1308,123709823377559),(1309,120410617782426),(1310,1974367),(1311,8265006123021417054241),(1312,986406529518493846),(1313,14430126283),(1314,128657491845258),(1315,136904701190297),(1316,427877702486589472),(1317,8855274911783164182555),(1318,118207903088787),(1319,9187577558973267345608),(1320,1085496717980573866),(1321,4169392038360845066257),(1322,35737886392352),(1323,53199119357155448965939336),(1324,8486186851289478258712),(1325,133602609111123),(1326,136905573867704),(1327,891800697821118603),(1328,133605361377430),(1329,133605831188693),(1330,1094498968963555482),(1331,16712106153),(1332,8966176068551625236614),(1333,783705503623798799),(1334,124807925784691),(1335,35738087735322),(1336,67077592064094),(1337,7382769755),(1338,4501415414540529975327),(1339,15503794342),(1340,1099011915513651410),(1341,4501275802401184669725),(1342,544971293066723360),(1343,549501284328915009),(1344,1085497268072095913),(1345,62129588420682),(1346,4464621029226963206169),(1347,5756068777307792465944),(1348,127008023134358),(1349,53332421459994),(1350,900821639964467334),(1351,8929034874177625145458),(1352,508960090515767328),(1353,132506923581645),(1354,3579091736498079719449),(1355,69823804902849254104350828),(1356,130307430449352),(1357,4243174525901812195354),(1358,38689205319406831901343773),(1359,70376126922843),(1360,1085494518957285542),(1361,4722803383716654284832),(1362,5903674262249538699403),(1363,13624107062),(1364,549489186278096925),(1365,576521232624369723),(1366,70376126922811),(1367,55616491349509745386070151),(1368,549474892626935850),(1369,1094498419207758029),(1370,3505174140419878133785),(1371,36875705900513246224801823),(1372,136904701657257),(1373,67077592039489),(1374,423388948615282762),(1375,4464621033075656900678),(1376,123709756686541),(1377,3468402267055859392541),(1378,127008760971399),(1379,436884902009831449),(1380,4722803367771587936281),(1381,95668787273871),(1382,102266997989527),(1383,576522881959002215),(1384,36876296263881447094837295),(1385,292764214496567321),(1386,133605831123122),(1387,136904701657289),(1388,14430126215),(1389,9187573052624995147950),(1390,4501415417289309044767),(1391,111063963197575),(1392,118211594502279),(1393,7859033637662579933320),(1394,1058466873409683661),(1395,116010960453811),(1396,4501415414540529909791),(1397,9150679560628882538706),(1398,544999334170386520),(1399,3468402267056396263453),(1400,986403780672577675),(1401,103916332540050),(1402,391843957598208031),(1403,9003002017000365203609),(1404,1121529913046376658),(1405,133604757094517),(1406,716158662817660982),(1407,8412553066109837049914),(1408,544971292999614496),(1409,4501528034769931788338),(1410,8966198612941531087050),(1411,4243016880121228550169),(1412,127558852821031),(1413,118211594150041),(1414,14430027799),(1415,91819019985034),(1416,9187523450898834276434),(1417,1103506711463747666),(1418,4501428942383385665565),(1419,129207382007962),(1420,1022384193340588082),(1421,1121528813870399703),(1422,1089992620019769490),(1423,945853786403807286),(1424,127007150162055),(1425,4722911482203815657513),(1426,1089990971021230278),(1427,129207314268231),(1428,1089998118048161993),(1429,1085494518957547718),(1430,1085494518957662409),(1431,71335294092656779444772914),(1432,1116928445541433369),(1433,106994436563929452900040754),(1434,127008023060630),(1435,810742502202261534),(1436,74962366992199753001500882),(1437,1094504467595583690),(1438,990912328102043805),(1439,299615645720186736861138772000),(1440,1094503917571096746),(1441,1085496717980950733),(1442,8634058120076220022922),(1443,68915893012521213693763723),(1444,1094495119531794579),(1445,4722803367771655045151),(1446,8966104026352293486731),(1447,1058466873409224843),(1448,1058466873409495179),(1449,4722875448457517604893),(1450,6789122481387425939603),(1451,127008761258150),(1452,833236304170287136),(1453,127008022642823),(1454,2454451369437833468400015279292450),(1455,63475173277808086433841299),(1456,8929215044004330766538),(1457,576514084456103961),(1458,576514084925866013),(1459,1121529364297318601),(1460,4722875425365692776465),(1461,576527829694136367),(1462,118210788843655),(1463,9187564044325960188108),(1464,71032730754029767500349595),(1465,4722875425365692899360),(1466,576527277119414304),(1467,1121529363693338845),(1468,9187568552323835527389),(1469,136904768495769),(1470,1121528813870399662),(1471,4722915972606081802272),(1472,117269494144196338226946082),(1473,136905439871177),(1474,1026944424931295389),(1475,134706416484541),(1476,98967590600758),(1477,6789163015433339715729),(1478,75264561576132711257112776),(1479,73450582456301171074187318),(1480,436899196600541215),(1481,12416606363),(1482,125359158362312),(1483,995365894581223484),(1484,4169401061505165942801),(1485,11744493598),(1486,127558852821207),(1487,864790096045736000),(1488,136903493353653),(1489,111063963148427),(1490,1103507267192979656),(1491,783706609243250734),(1492,4722659249284171694097),(1493,111063963394187),(1494,120960977551507),(1495,549499634189058113),(1496,869298643206905910),(1497,1121529913046163637),(1498,436900847009071136),(1499,436900847076180000),(1500,544755278406032920444406988938),(1501,869296444452053046),(1502,74962293209726508034547885),(1503,132506184318992),(1504,788223404419432497),(1505,1085496168627437740),(1506,7859263336087452590230),(1507,1094503917571063974),(1508,1094503917638443174),(1509,995415378779332754),(1510,9150287705671201398812),(1511,9150566928848098377817),(1512,71031845152647555654205488),(1513,8264979100320718872634),(1514,118210788909194),(1515,8929278100996250714250),(1516,8412683687543608770707),(1517,8375371309099063795754),(1518,1089950282781990928),(1519,127006881923171),(1520,121510666248348),(1521,1053929181807484958),(1522,968389379210018962),(1523,4464621033075656900646),(1524,1085496716369961130),(1525,1085496717980590253),(1526,62129789829224),(1527,1058466873409249419),(1528,576522881690107951),(1529,711649015205322782),(1530,8302030238648714092574),(1531,7416311777694326096017),(1532,7416460396482029322385),(1533,132506453811401),(1534,436884901741330464),(1535,8966144564796388343986),(1536,72846119460922166373998622),(1537,1121528814205984944),(1538,7490215850328657715346),(1539,102814940921886),(1540,4501523521824455581746),(1541,1085492868750606481),(1542,990912328639144093),(1543,1121530463943221479),(1544,981871586695684126),(1545,66528238829624),(1546,8892380109250076770508),(1547,72846525446946367144231124),(1548,41210997081720691026326843038079991976),(1549,1094503917571121354),(1550,73450914551728898623758366),(1551,338961617439422898480693209688248952111134),(1552,332155970101004129211425717539613587882014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307c61086191831 0x1d8c127859d166e 0x223c294855d041a 0x1d5a60ccc1d0906) (w 0x157c11b83751116 0x1db433c8609111e 0x77460f8c210ea6 0x14a4241855d183a)) (q (w 0x1ca446f81529117 0x12d408684cd09a2 0x166438586470976 0x2c43ae875b11ca) (w 0x22cc35e85b908ba 0x1d4c445825f03ea 0xbd457584450cf2 0x1db4304861905e6))) (q (q (w 0x1d8c0ee8c1f1842 0x307424185290aba 0xbd660c8b3b07c2 0x11842dcc0071411) (w 0xbd459b822908e2 0x120c2ae888f041a 0xed41f88bd50a52 0x180456a86230aea)) (q (w 0x2cec60e876315ce 0xbd459b822d1832 0x223c294855d041a 0x16e4166488b8906) (w 0x16e444586068b73 0xbd459b8229045a 0x223c294855d041a 0xf6c2c242f58906)))) (q (q (q (w 0x223c2ae820d0b73 0xf8a445c5290906 0x223c2ba83b50c2a 0x14a417a88930906) (w 0x270a445c88b0ec6 0x40438583110196 0x157450480250036 0x55a459c75b0ea6)) (q (w 0x7d435e804b00aa 0x1d743b787291166 0x17fc3aa844f08a6 0xb1c17282e305ce) (w 0x2b5430c86791802 0x305c3b68b3714c6 0x222c2b7857114a2 0x223c2ae820d0ec6))) (q (q (w 0x168c2d585a90906 0x2b523b7c52905ea 0x294460b8b370592 0x223c2ae820d0ec6) (w 0x14a417a85a30906 0x18543d7488b8ede 0x15d41da48b38756 0x2cc2ff88b315d6)) (q (w 0x224c241888f0ec6 0x222c3b7852905ea 0xed42ba87b48edf 0x222c3b7860115aa) (w 0x223c17a85a31126 0xbd63b185290906 0x1fd2241c6470ea9 0x1c4a3b7c67d0cfe))))) (q (q (q (q (w 0x1c423dac7ed093e 0x1c6a445c7d5093e 0x210a459c49b093e 0x22ce4598727093a) (w 0x237e40b84a90e2d 0x158a600c9090769 0x158e484851d07b6 0xba42fd80b305a5)) (q (w 0x22cc46f882485a7 0x305e2698aee91bf 0x3066392849d1081 0x2cda60ec3dd006d) (w 0x176a60fc36f06da 0xaa459b45db93b6 0xbd43b549db855e 0x308e2bd8bc29843))) (q (q (w 0xf5e24683d70c79 0x1d7a612c3d9006d 0x230e46186e90326 0x309e15782a91711) (w 0x169a54ec1731539 0x109c5354c298436 0x30b63438bf09857 0x30be3d089090f8e)) (q (w 0x14745c482a70885 0x30bc1da84750c36 0x1f2c1ed85e30fa2 0x18e41bb839b04f2) (w 0xe5c31e82110abe 0x30c633e8aac985f 0x30ce15382ad1711 0x1ef261ac4ed0a39)))) (q (q (q (w 0x1e842e28375155a 0x1f5461387d10d02 0x1f1261bc377185e 0x1f2c02485091432) (w 0x30ee33c8aac9873 0xda61ec6790ced 0x3fc04b8c3f8032 0x10dc15b4097820a)) (q (w 0x42419a4c4181de 0x311632383591887 0x13cc17b87310576 0x1f2c620847508ee) (w 0x1ef41c9839706ee 0x30dc0ee81d906ea 0xe6c1bc87531872 0x14660bc85188727))) (q (q (w 0x11dc28c80970e21 0x41204bc4cd0756 0x14643884c41817e 0xed427f83dd1882) (w 0x7643ea8397012e 0xde43a98c39186e 0x24d43e384cd0736 0x103c3e58c2f0726)) (q (w 0xe4e0ee8968812f 0x1d4c0be851d0f8d 0x25c1cd851986f2 0x23062e488c0988f) (w 0x22443e289151545 0x182c2f784451142 0xa428f85290fa6 0x1f3c33b85cb0f9a)))))) (q (q (q (q (q (w 0x1f1c49a86471182 0xadc623842f0bc6 0xddc3d082790dde 0x30bc3ea83750f7a) (w 0x30e461b81dd03b2 0x25c1cd83790ea6 0x171423485da812f 0xade3e883b5126a)) (q (w 0xacc2168431084e 0x1dcc3e087cb012e 0xddc3d082790f92 0x30dc16b8c2f0faa) (w 0xe6c1bc87531872 0x10b421882b6812f 0x25c5358c2b0566 0x1f5461c8c3705ae))) (q (q (w 0xde43d08753185e 0x1f043e5839b06ee 0x25e13c87c90ee6 0xade31c84750a39) (w 0x3f41758165029d 0x1dd216bc0bf1882 0x682234c0d301ae 0x95429741a188fa)) (q (w 0x176e23a8b868a5f 0x2e9a3b9c0b11639 0x230c51f47c980fa 0x230e03d8bf29183) (w 0x28ba49ac67f1391 0x3c3cd4a2f8cf6 0x67e323819e8f37 0x26aa48dc6791235)))) (q (q (q (w 0x141c14949ab8cf6 0x16ee29c85ba947f 0x2aa2535c5091629 0xeb45b34aa38c8a) (w 0x2c5633c8b749553 0x2baa58ec505175d 0x140c54a4aeb92a6 0x2b2633e8ac8952b)) (q (w 0x25b254dc5071535 0x19244c7496d8cf2 0x277e34489de931f 0x308a2b1c53b0ac5) (w 0x65416b4b6783ae 0x2c8e3408b2285af 0x1e7a5bac67f0ccd 0x141c25d479f8a6a))) (q (q (w 0x2fce2808514974f 0x2dfa5aec53316b9 0x1a245a94b7f8cfe 0x308e341851696a7) (w 0x39a615c5010a25 0x29aa071c0e3000e 0x140c20140e78c8a 0x263e340898e8807)) (q (w 0x2ef2535c67f1751 0x1a243864bbd83be 0x30be3208c3c8e1b 0x27225b2c67d16c9) (w 0x19fc55649c98d16 0x141e28386ae986f 0x1452357c6891159 0x1f8c57f4c398d16))))) (q (q (q (q (w 0x2b54311860095ff 0x140038136987b 0x31261af8b74988f 0x246a55fc5c3157d) (w 0x13342634c4b89ba 0x313e1fb8788989b 0x167402b824f0475 0x314e1ac891a98a3)) (q (w 0x315629d853d0bc9 0x1cd262bc0570d1d 0x2d5c2c24c59830a 0x23443624c5b8aae) (w 0x8da468c6db0d96 0x31762d185a100ae 0x2cec02b8249046d 0x111c5d34c5f9252))) (q (q (w 0x168c44985be974f 0x21742b0886a98c3 0x3400786da98c7 0x1a3a632c8570012) (w 0x208a633c00507f6 0x166c2f24c698c16 0x42c26e8a9a8b37 0x215c30588529537)) (q (w 0x1b6c3058a8e98d7 0x31ac004800d001e 0x3400781cc98db 0x71a637c5390012) (w 0x11c43104c71801e 0x31d6305886698e7 0x1f0a63bc60b0fa9 0x11d45c64c799116)))) (q (q (q (w 0x2c860428b20971b 0x2b6263dc4590bfd 0x49c2644c7d88b2 0x32061af89aa98ff) (w 0x2bc2641c3fb0b51 0xa1c3744af187fa 0x31362228c4c990b 0x296e25b8a5b0ccd)) (q (w 0x1d92643c91b0ed9 0x19143334c898b86 0x323617a87669917 0x19043218c8f8ed6) (w 0x19ec30586649923 0x19042f84c938b5a 0xc8418d8c6e992b 0xb0464a43218c6e))) (q (q (w 0x2da61af8b68992f 0x2da264cc35f1245 0x1c525b4c66f030e 0x14243858b6906f2) (w 0x13cc37287190e12 0x4ec21888f30e46 0x2da6024871d085e 0x275264dc60b1891)) (q (w 0xce24eac47d01be 0x1b7a64ec4c9020e 0x212c007800d0012 0x3c00481c8993f) (w 0x172c2e488589943 0x3296084873a9947 0x9ba653c56f0051 0x19344bb4ca980d2))))))) (q (q (q (q (q (q (w 0x329608b8ca49957 0x32b6065849d147d 0x32be38b8a010f85 0x1f9a658c2c10fcd) (w 0x1c5a324c64d0c92 0x19da659c0d1018e 0x244774cb58d06 0x19265bc00d001e)) (q (w 0x32e60ac8153008e 0x43608681170e51 0x32cc38880c90f85 0x5d40bc86fa9967) (w 0x32f600680109977 0x1b1265bc839196d 0x211c006800f0012 0x2a3e0078a8e997f))) (q (q (w 0x33063ea81ed10bd 0xbf2661c0490ced 0x34417f4cc581a2 0x33264a58490998f) (w 0x332e18481770715 0x72220bc4170b7d 0x13da666c0d501b6 0x13de0a9814f00c2)) (q (w 0x30560148a931829 0x18f2512c4471449 0x33461778ccf8ade 0x334430e85291829) (w 0x199230ec37703b2 0x18f260ac66d0ba2 0x158e0ce86390ac6 0x334629f853b0c69)))) (q (q (q (w 0x21ce51088730ffd 0xcf4510c00b0599 0x334e0fa8558867b 0x1aea66ac0690eb5) (w 0x195c3164cd789be 0x18461ad861099b3 0x1afa01ec03d044d 0x2272113c4e309be)) (q (w 0xf41374cdb8c86 0x138c66b403d84d6 0x2b160fa8ac484d7 0x1a5266bc9130715) (w 0x19da182c30f060a 0x1740a74cdd8b82 0x2c5e0938b1699bf 0x191c4118c691321))) (q (q (w 0x338e1fb8bac99c3 0x2a82672c1dd1879 0x7940f6881d0a52 0xd443238ae89543) (w 0x44e089868c99cf 0x191c294889d1039 0x30da674c5050cfe 0x15bc31b4ceb8b86)) (q (w 0x33be229813a99db 0x191c1994cf191ca 0x208a679c7f106a2 0x18e44894cf59362) (w 0x1fc446c8cf78602 0x20944898a7c99f3 0x33ee3f8817f06a2 0x7c629481f10aed))))) (q (q (q (q (w 0xd442bbc67f0715 0x1684674882099fb 0x21d41da84110676 0x339c40a83f704ea) (w 0x185440f821b1036 0x339e3f88cf919f6 0x33d2369c6990da5 0xd4432387c319ce)) (q (w 0x33c2673c21b0fe2 0x332c38b4ce99036 0x22744104cf18f86 0x14a440e8ce9085e) (w 0x19fc32386010c06 0x4ea44ec81f0fe2 0x147267cc81b0c32 0x244c31184751372))) (q (q (w 0x26e63f883510cfe 0x26e430a881b0275 0x339c40b889d19f2 0x191c3e18cf50eb6) (w 0x227610d87f106a2 0x24bc601824f1785 0x25fa4dcc5411042 0x20824bfc6470b82)) (q (w 0x86c67d897f068a 0x33e6217882099cf 0x33fe28f821b12fe 0x147c3ad8ce7102e) (w 0x227430085870a56 0xcec4104ce78fb6 0x19fc40d881d19b6 0xa6c34e4cdb8a0a)))) (q (q (q (w 0x337441089b9053e 0x33ec30b861519b6 0x1fc433f86470a0a 0x13345ba429f8b0e) (w 0x15c02984610992 0x30f40ee823b0016 0xd443238ad50c0e 0x161c3f88cff0fb6)) (q (w 0x339c14f88170c12 0x26e63ed875b113a 0x208266dc81b01dd 0x19fc3238cdb10f2) (w 0x205c4dc861506a2 0x22743ad87f1053e 0x33d467386090fb6 0xd4432387c30436))) (q (q (w 0x205214fc7db0fe2 0x22761f083f71722 0x1ce423784f50769 0x5ac0b8851d0876) (w 0x2d2c40b881b0716 0x180c33f83510eb6 0x26062af898089eb 0xe2413c862d0cca)) (q (w 0x19fc32384f50c12 0x318227ac82506a2 0x33a457d49b999ca 0x2d2c40b8ceb0c5a) (w 0x26e4294881d0ac2 0x209448984f51042 0x1d6c3f883510cfe 0x2364217881689eb)))))) (q (q (q (q (q (w 0x20742e188211373 0x2e461f685a695f7 0x18545b74cdb8b6a 0xc0466d86390c7a) (w 0x206c2e1882115f6 0x110437b4afb903a 0x205c1c5817b16df 0x19fc1a8875b1696)) (q (w 0xed42db8b9099bb 0x18542bd85790d3a 0xc0431c863d0c2e 0x18d25c8c81b19ba) (w 0x206c5278cdd87b6 0xa4421b86f699cb 0x205c67286150712 0xd4433f881b1696))) (q (q (w 0x151a672c8210eb6 0x89c44b8525079e 0x24d4333813f0d9e 0x2064402881702fe) (w 0xd4433f86470f02 0x182430a855f0276 0xc0418186390c7a 0x2bec5c8882119ca)) (q (w 0x207c3ad881b103a 0x26b41f14afb8bce 0x2bec49485290b56 0x19fc32387c309ea) (w 0x13d640f87f106a2 0x16a41fb8a751029 0xb041a886470a5a 0x174436a49ad9046)))) (q (q (q (w 0x91c23683d3080a 0x18bc316891b0cca 0x20944898c690712 0x19fc3238819100a) (w 0x1b5641187f106a2 0x5ac2e88b970a39 0x236440b838b0712 0x19fc32389b91042)) (q (w 0x275c33249b986a2 0x333c410838d0ba2 0xd4433f864702fe 0x17444db851c93af) (w 0x18243338665099a 0x205c31e8639125e 0x1b544dc830113ae 0x19fc32389ad0a82))) (q (q (w 0x1f0c40f87f106a2 0x26b61fb88e48dab 0x5ec4dbc4310ded 0x19fc5a588170716) (w 0x26e63ad87f106a2 0x275e33f86471985 0x182433285ab165d 0x26e418089130c72)) (q (w 0x1fc41a8867f0c8e 0x1f0c41182c1103e 0x26dc40b44f589ea 0x10da53ac17f02f6) (w 0x2cbe28e8afb89e6 0x10c437b817b13bd 0x182443c892e9723 0x208243cc6390c7a))))) (q (q (q (q (w 0x30dc024842f1722 0x1d6c3f8881d0b8e 0x244c497863c9723 0x170453a8cfd0602) (w 0x244a5cbc5410fe2 0x15044dc830110f2 0x191c14f84f51722 0x1f6c3f883510cfe)) (q (w 0x181c56a8460853f 0x21e61858cfc89eb 0x3ba14fc37f053d 0x6bc28e49b98f26) (w 0x42439c84ed1987 0x339e323833499cb 0x310c39c4ce9822e 0x45c672881499d7))) (q (q (w 0x185c18d863899cb 0x33fe33d89ce99f7 0x2e4214fc377053d 0xe325c8c75b172e) (w 0xd4433f827914ea 0x2e5e3ad87db0fe2 0x173c5e1892f19ad 0x171c3f883510cfe)) (q (w 0x29d43f84d01903e 0x341621584f09a07 0x86c2d485fd1142 0xfdc15d881b19e6) (w 0x341e0908a1a99e7 0x33ce14f8cf30fb5 0x1eea680c1dd1a01 0x33cc68082cd1a0a)))) (q (q (q (w 0xd4467488151036 0xa7c15d8d030fe2 0x306c5824cf38fb6 0x170c40f881d07ee) (w 0x205467988210b82 0xaec3f8835119d2 0x3a260dc7db053e 0xb8c07f8c410032)) (q (w 0x306a674c2c905ce 0x191c675875b172e 0xaec3ad87f106a2 0x20525cbc7db053e) (w 0x306e5378117186a 0x2e5c5c884fb0da9 0xd4414f82bb0c8e 0x1b563ad87db0fe2))) (q (q (w 0x275a346c0cf0d19 0x33c24ebc7db0352 0x33aa5c8c3510cfe 0xaec3238b9113ae) (w 0x1d6c3f88351053e 0x1fc24ebc7db0daa 0x1b543ed8505186e 0x306c3ad46d58eb6)) (q (w 0x191c36a881719d6 0x1fc41a8829f0576 0xdfc4eb87db0eb6 0x141628289ce853f) (w 0xddc14f46d58cfa 0x273e129814e853f 0xe324ebc68513cd 0x1a241c74b918d16)))))))) (q (q (q (q (q (q (q (w 0x306e3268334972f 0x1fc2621c34f1885 0x21d44bd4ceb99ae 0x33c6142893492f7) (w 0x2d661a8867f16b1 0x207440d89b91041 0x340614f838099e7 0x64c681c4330ded)) (q (w 0x1ce41fb8b3c9a0b 0x133426884e7102a 0x2cf46828c38967b 0x17142e48821103e) (w 0xf442b64b3d8f52 0xe221e8c5490a9a 0x2cf461b456d850a 0xa7c3ed8049102e))) (q (q (w 0x208259ecd010fe2 0x3416142828316de 0x1fc459e87a90712 0x342648987db053e) (w 0xc0418485630e2d 0x2cf46848d050712 0x1ea43e187f11a02 0x29ea2b1c7db053e)) (q (w 0x187461e4b3d8c8e 0x18762948ad50c02 0xbec15d82c11046 0x206c0b0861c9a03) (w 0x20842b187db0c8e 0x20742e4881f0b8a 0x33d414f87a90b96 0x5863ed86470f86)))) (q (q (q (w 0x208a67ac89d1681 0x86c1338cf513e2 0x205c3ed87c302c2 0x172c40e85c9103e) (w 0x1ce2682c29f0f52 0x338259ec1a7167a 0xc14367852319ea 0x34140b0821b043a)) (q (w 0x1f6c3e187811032 0x172440f88170eb6 0xa7c3d485cb103a 0xc446804161904a) (w 0x206c0d387171966 0x207c2e288210f86 0x20942e5881d0b92 0x5641268a509a03))) (q (q (w 0x33a667480c10d3a 0x298c6748cb305f5 0x7945508b57076a 0x1d6c3e1881b04d2) (w 0x172c40e85291526 0x172440f85c51042 0x1a468142698576 0x208440d861d04d2)) (q (w 0x20742e4881f0b8a 0x1ce468083490b96 0x158c3ad816106b2 0x9a63ed829f0f52) (w 0x1a54367852319c1 0x172c2e487811032 0xbe2550c35306ae 0x208c1608aa103ce))))) (q (q (q (q (w 0x1ea43e187db04d2 0x9a60b08825053e 0x14a462f85df0051 0x1b3c157852319c2) (w 0x9a41808305073a 0x20843e187811032 0x20742e4881f0b8a 0xd5c1a488250b96)) (q (w 0x5841ac87391a02 0xa7c3d485630eb6 0xc3c4ce42698fb6 0xbfc4f880cd019e) (w 0x8841978cf51046 0xd4c134821b04ce 0x2064402816106ae 0x1d6c3e187db0f02))) (q (q (w 0x20742e4881f102e 0x209414f87a90b96 0x9a61ac873882c3 0x206c30e82bb05f1) (w 0x171441085630f86 0x172c40e85c9103e 0x2cf217cc29f0f52 0x33d2134cd0104d2)) (q (w 0x18741ce82e5067a 0xc04188871704d2 0x1f0c3ed881b05f2 0x171441088170ac6) (w 0x172c40e85c9103e 0xbe6412829f0f52 0x208c19ec26513e1 0x1b3c12383048bbf)))) (q (q (q (w 0xd242f885230cca 0xc4438b8269073a 0x31a416085df0602 0x98c13282f91046) (w 0x2064412816104f2 0x1f6c32387c30f02 0x205c33e875b0ac6 0xa7c3d485c90b96)) (q (w 0x208c32389b082c3 0x172440f881d12ba 0x171441085cb0f86 0x182459942698f52) (w 0xc0434a8ced0d9e 0x2dec38b8caf061a 0xb04323835706a6 0x207c40e895d1046))) (q (q (w 0xbe640c87810f86 0x147c64a86090641 0x86c2d385a90b6e 0xb0444e82f904d2) (w 0x584497895d1046 0x172c410881f103a 0x1f0c3ed85c50b92 0x1d6c2b1829f0f52)) (q (w 0x30c440b4161902e 0x5860b087db0092 0x33e2087c10f0225 0x32aa089c7a90b8a) (w 0xbe61ac82698212 0x5846728647066d 0xc863ed85630eb6 0x19e414f81131559)))))) (q (q (q (q (q (w 0x177e0b087db104a 0x6bc2ef8c3511c9 0x1f6c19083590e72 0x1a32190c1610ac6) (w 0x2f9c41040cd819a 0x207428f81ed085e 0x30ec4d68b410b52 0xc8410d8223103e)) (q (w 0x44c3d487c3104a 0xc863ed829f02c2 0x9c42efc1ed19e5 0x1a3603489b68c3b) (w 0x187613682870c39 0x22760d784ed13e5 0x10c437b80690c39 0xf4230ec75b0f86))) (q (q (w 0x1a5436786d10a4a 0x2064137828119e6 0x267631285e70f02 0x8840f581e7005d) (w 0x26745b749b1843a 0x19dc33d88211362 0x1e0440c8805057a 0x88c10e86470f86)) (q (w 0x26746728ce6933b 0x18541ef8c00933b 0xc8c31c8b7b0206 0x26de40d80c51966) (w 0x19dc17f867b0bbd 0xcbc39c81af136e 0x191c3e1899d06b2 0x44c190861d0eb6)))) (q (q (q (w 0x1ea43ed856302c2 0x266c410432f853e 0x1bdc40e81ed085e 0xcbc4d684311682) (w 0x86c111881f0d1a 0x1ea43e183210c3a 0xa7c0b081130eb6 0x339419c43218fb6)) (q (w 0x1f0c160875b0c8e 0x147c64a432f9046 0x31a461d89ad0b52 0x3ba2efc8230582) (w 0xc8c07f851d08ee 0x187640d80c51966 0xbfc0f68b7d1039 0x1f0c16087a90c3a))) (q (q (w 0x1ce42f881af0a3e 0x339419a83590cba 0x191c556867b1042 0x177c41288230582) (w 0x88c40f87c30436 0x1ea43ad8113065e 0x1ce41ac8caa8227 0x44c472889d19ca)) (q (w 0x1d6c0b083211046 0x158c14f87c30fb6 0x2d2a089c56306f2 0x18342f841618d16) (w 0xa7e36681cf0a46 0xe036806b0005 0x18e2035ccb30eb5 0x45c52d406d8646))))) (q (q (q (q (w 0x1e22190c64709a2 0xcbe2d489e300a6 0xc822b1c3f71366 0xc863238117121a) (w 0x95612482550b4d 0x1a722efc4391815 0x2fc2306c2b10556 0x6cc28e461d8ac2)) (q (w 0x13ce27980ee8cbb 0x1d22346c3dd01f9 0x255c42c489d8c16 0xc2c1c548b99172) (w 0x190c322882e921b 0x2676185873092af 0xb0a4dbc6411065 0x134441a42c38d66))) (q (q (w 0xda41b58b888d67 0x2cf614189e69543 0x122252dc64514b5 0xb0a5a5c39f0746) (w 0x322204ec1c3013a 0xb0e49f876905ea 0x12be28984af0bd1 0x322a2f4c28310f9)) (q (w 0x19144db4b6f89a2 0x190c3208862936f 0x17ec2fe83e297cf 0x9641288c029803) (w 0x30c62e088309817 0x20fa61dc3df006d 0x1c344334c5f8cf6 0x1d4c38687689913)))) (q (q (q (w 0x271c59887109917 0x271c51487149663 0x32cc065870a938f 0x8b45284a2988fa) (w 0x32860068ca0992b 0x27fa657c0d1147d 0xc2c45649ff8b96 0x33964a9885299c3)) (q (w 0x1bba547c853151d 0x2fca674c7070616 0x134437c4bf389a2 0x33d61af874699e7) (w 0x33e63a3810b1061 0x1db2680c6411045 0x18f2486c753121a 0x99c19c4d038602))) (q (q (w 0x3441608d0585fe 0xcdc131838c9a13 0xb72685c1170ce2 0x19c458142dd813e) (w 0x343664787649607 0x194c33b83511a15 0x205406887c49a17 0x2ff60bf8bfc9a1f)) (q (w 0xbf232dc65b14f9 0x126c370426584ca 0x344e01980989a23 0x22b61c588ad19e9) (w 0x32f6004800f1979 0x256a68ac2e90f35 0x1fa268bc87b0a52 0x16dc6514d198c8e))))))) (q (q (q (q (q (q (w 0x347608b87bc9a37 0x347e27780c102a1 0x3382690c0bf01fd 0x19fc6854ce18d0a) (w 0x2dce3448b729a17 0x17c11685b704b9 0x349601980fa9a47 0x349e0c581930dcd)) (q (w 0x34a618e86170c71 0x18c2695c64310c1 0x34b6345830b0936 0x20c2697c47701f9) (w 0xda434e4d318c8a 0x26764ce874a9a67 0x34d65c4830b18c9 0x34004800f0db1))) (q (q (w 0x34de06081588db3 0x34004800f0d95 0x34ee1608c089a73 0x54269ec11b0dbd) (w 0x235212bc37104ae 0x34fe2ff86010166 0x18da6a0c8930769 0x28fc3f94d438c2e)) (q (w 0x351e0b987349a8b 0x32826a4c64d0fad 0x5cc39942498492 0x1fac32888629a97) (w 0x3c27a4d4d8c92 0x28dc3f64d4f8f36 0x31ba6a8c7e50fd2 0x19444324d538552)))) (q (q (q (w 0x19443aa4d558fda 0x5f43734d578ece 0x9407e4d5982e6 0x35760fb8c5a9ab7) (w 0x13d2642cc850ed1 0x191c3f34d5f8f36 0x1ef432887ce9ac3 0x1fa411188609ac7)) (q (w 0x359e32187669acb 0x27a66ac89e90dd1 0x1daa47cc8f90fd1 0x191c4744d598c9a) (w 0x35a629e8c5c91d3 0x1faa6b5c64715fd 0x1be26b6c6470c82 0x5bc39e4d6f8c8a))) (q (q (w 0x2ed60be8bb49ae3 0x1faa6b9c17d0da9 0x1c526bac64b0ca6 0x20ca6bbc17f02f2) (w 0x35d66ba87dd0c9a 0x35e60bf81910e15 0x35ee38c86530e25 0x32433b849d095d)) (q (w 0x3c6378d5e8193 0x340048786895f 0x5cc3844d5f801e 0x6143944d7d82f2) (w 0x34e26becd7d0e16 0x20ac6af4d39909e 0x32f637e8cbc9abf 0x1c2a6bfc4e70e95))))) (q (q (q (q (w 0xacc69c4d81893a 0x63c3854d83854e 0x5e43724d8582fa 0xe726c2cd850dd2) (w 0x2a3a6c3c1ab054e 0x190c6b04d8986da 0x362e1fb89b29ac3 0x36361b7836d1abd)) (q (w 0x361a6c7c9690b4d 0xdbc5a34d8786de 0x1fb4622874a968f 0x2e8e1fd8ba29b23) (w 0xe726c9c5b91739 0x2c926cac3670356 0x365e1e2889108e2 0x31c26ccc2350b51))) (q (q (w 0x1f72638c00d0012 0x6ac0a94bd397a6 0xabc2b98bc29b37 0x2d1c1ce4d9d83ae) (w 0x31143a34d9f834e 0x368e0e485a89b43 0x208236cc7410db1 0x1f6a6d2c723093a)) (q (w 0x105a6d3c713093a 0x97c439425b84b6 0x21ce06c89d4882f 0x305a4eac2ad1b05) (w 0x140467f4c178a02 0xaae1558d2299ff 0x160a4cbc647132d 0xeb45c1458398aa)))) (q (q (q (w 0x28963258a249707 0x1b4a5b5c65116d5 0x14045da46d38a6a 0x26c60e189b0976b) (w 0x2a72691c1a5165d 0x5ec4914a9d8a02 0x36a60bd887e9b07 0x18ba325c64b1a75)) (q (w 0x70c0174d3b8d06 0x70e0ef85de805f 0x14525b7c67d16dd 0x140414945038a06) (w 0x32763268c9c8527 0xaaa190c5010641 0x1a1459e42ab86d6 0x2cf63218c928a03))) (q (q (w 0x3282190c67d0641 0x90c199424f849e 0x1c9432687128487 0x1bc432986f89927) (w 0x29ee1ac8a7a9b57 0x1c024cdc0691335 0x35961118d65050e 0x9ba625c3591895)) (q (w 0x5d43734dad8b8a 0x2a1e543870a9b5f 0x36c63b4816d0e8d 0xe726d9c36d196d) (w 0x5b46d74db586da 0x2d2c4024daf950e 0x36e612c8c609b6f 0x36ee3ed849b0fbd)))))) (q (q (q (q (q (w 0x21726c8cd910ed9 0x1d7a6dec8630b8e 0x35c64f486fb1ae2 0x1f9260ecc1d0209) (w 0x20ba6dfc7e70b8e 0x1c8a6e0c82d0b8e 0x5b439e4db19b62 0x37165e6873c9b87)) (q (w 0x364a3cfc79f17d9 0x364e5ce8a0f041a 0x1ba26e3c4590985 0x36bc54387290302) (w 0x1fa42e187e4950f 0x20fc2e1883a9b5f 0x35666ac87549b93 0x20fa6e5c64d0fd1))) (q (q (w 0x373643488210936 0x1fb26e7c64d0fd9 0x194441e4dd19b76 0xab41ce4dd38fbe) (w 0x2afe1db8abe9bab 0x375e43485c310bd 0x1aba6ecc1c918c1 0x35e43ab4317862e)) (q (w 0x63c3794ddb9aee 0x1f5c0c88712831f 0x1b2c2e186c49bbb 0x378623a86029bbf) (w 0x337a6f1c1250f49 0x63c38a4cdf834a 0x1de43298786831f 0x2ec0d280fa9bcb)))) (q (q (q (w 0x351e6a387569bcf 0x53a641cc831171 0x194c3f94de9834a 0x5fc3944deb8fae) (w 0x1d926a3cd470316 0x1af26f6c7fb02fe 0x20c26f7c8ed02fe 0x1fb26f8c7e90ca6)) (q (w 0x171c3fe4df38c8e 0x171c36f4df58ff6 0x72c61e4df78d8a 0x23226fcc1cd03aa) (w 0x139c39a4dfb88ea 0x1d942e387669bfb 0x154026868e9bff 0x2bc05886069c03))) (q (q (w 0x64c0c886e49c07 0x1cd40c486f29c0b 0xd4419041899a4e 0xa1433788fc9a4f) (w 0x382639487691c0f 0x142c39c8e071041 0x28640244e079c12 0x1d9c285881e9c13)) (q (w 0x38361fb894e9c17 0x27844d983c90a59 0x151a707c00507ee 0x1d9223fc67508fe) (w 0x20aa2a3c82d0a12 0x35a2708c7630a12 0x1da26b4c53903be 0x1d42709c8310a12))))) (q (q (q (q (w 0x1c2a3a8c7ab0a12 0x4ea3d5c7190a12 0x293a70ac049089e 0x113c2484e178c2a) (w 0x1af270dc13b1c33 0x1d92470c8e10a16 0x1da270ec81d0a16 0x24e270fc8210a16)) (q (w 0x2bb2703c3ef1c0e 0x1dac4a689a108fe 0x11fe4a3850b0ac2 0x252600581351291) (w 0x2f664668bd90921 0x1134521ca430985 0x1d9a710c0490276 0x198a711c82f0a12))) (q (q (w 0x16b4339866f18d6 0x389e23980fc9c4b 0x38a641985090ed5 0x164633986750b21) (w 0x283a350c12f0d41 0xf143588bd5039a 0x38b6226813a9c57 0xa1c642850b0ded)) (q (w 0x142c3aa4c859c3e 0x11144d447db8fb6 0x38be0da83ee9353 0x281a718c0c5140d) (w 0x38bc3854e338602 0x12424083110616 0x2a5a71ac50b0ea6 0x142c3e14a978832)))) (q (q (q (w 0x142c3b54e378ea6 0x142c71a876a9c73 0x164271ac1130fb6 0x211a2c8c5ad0a42) (w 0x214c635884b086a 0x290c222844d0276 0x12421785271b26 0x113429c813a98d7)) (q (w 0x108c21788a10c9e 0x31ac6688e209c77 0x24e2635c0491c76 0x1754642855f19a6) (w 0x16b433a866f145e 0x182c71c45d59c3e 0x17544704c6998d2 0x130c50684190bab))) (q (q (w 0x382c2938431127a 0x2836024842f18d6 0xf2420c894911c1 0x25261fc894891c3) (w 0x283422a88e10ba9 0x149c49d813b0862 0x2524024842f1c16 0x123c21a45d598d6)) (q (w 0x387c23f88230b22 0x251c6348049085e 0x147221acc6b1c16 0x10d470e85d51c6a) (w 0x10d663589470092 0x19bc1ba89e707dd 0x27840428939190a 0x38d45a888e1039a))))))))) (q (q (q (q (q (q (q (q (w 0x38dc218851d02d6 0x26b45d68049085e 0x10d41f4852d18d6 0x31ac024842f128e) (w 0x23744ef83ee886b 0x1f6c28582230dd2 0x2a5c261447f8226 0x387c2d686750cde)) (q (w 0x1ba2247c049085e 0xfba2c8c6f70a16 0xc041cc85d59112 0x115450887db8c72) (w 0x4ec70f866f091e 0x27cc0b584310b22 0x382c29384351276 0x123e024842f18d6))) (q (q (w 0x44c285894d1505 0xdd4703450b9c16 0xf84285812706f6 0x10bc70f84c70986) (w 0x387402489f302d6 0x293a285cc6b091e 0x123c28584551422 0x24ec09d842f0852)) (q (w 0x123e024843518d6 0x5ac24784010fb5 0x387c337843513e6 0x164449d813b085e) (w 0x10d6024843118d6 0x123e3a985090f89 0x142e2d689830a8d 0x16463ee85090ea9)))) (q (q (q (w 0x19cc6c989a91121 0x1f6e21a8e2911ca 0xc441858e2f0f55 0x18b43d5c48f0092) (w 0x151c2b0866f0a3a 0x2514714860b0fb6 0x10d4024842f1c26 0x1be428486e88fb7)) (q (w 0x9407a80e08a13 0x1ac450784930c72 0x238647283c51b2e 0x7b43a8837b0b21) (w 0xc044d182c105fa 0x314567855f0c7a 0x148430484710922 0x16b44708547149e))) (q (q (w 0x38a43378e230a4e 0x4ec7098b83091e 0x16460248e1111ca 0xfbc1c78bc1143d) (w 0x7c518859f0732 0xc0407a855101c2 0x238424986390c6a 0x19bc1e28d970d62)) (q (w 0x123a470c16b11ca 0x240a247c547139a 0x293c238848d0832 0x4ec2c888e10a5a) (w 0x2e0c28e842f0862 0x384447280490fb6 0x11645214435886a 0xd0456a4591886a))))) (q (q (q (q (w 0x2a0c2ca851f08fe 0x387c2d686730cea 0x114c26384c307c2 0x1474218813b02d6) (w 0x124217893b086a 0x1aa23fc5911c16 0x1164450406b9452 0x24ec67788a08b2b)) (q (w 0x10d4024847f0b22 0x25143d5851c88ff 0x4ec22788911c2e 0x10bc21488e51c22) (w 0x164623f8049086a 0x11fc02484310a11 0xddc0b585d48a13 0x1424024866f0a3a))) (q (q (w 0x22442c8848f0ea2 0x386c709844f018a 0x2394708842f0276 0x10d6024843508fe) (w 0x327a23fc52d11cd 0x213c668864f1c4a 0x78429c81db03be 0x10bc27584cd11e6)) (q (w 0x15843be448f8092 0x213c42b88471096 0x123c21a45098cea 0xa344a983b4891f) (w 0x13a4275848f08b2 0x23ca247c049086a 0x10d4024848f1276 0x28f44c78e12891f)))) (q (q (q (w 0x38a44a284cd1c46 0x11fa275c48f086a 0x11bc24688910832 0x1242758a3d0276) (w 0x123c70888e5086a 0x1584337862c89d7 0x113c448850a8b23 0x388c217813b1c26)) (q (w 0x384402486750cde 0x123c47284eb128a 0x2bac20588e68a17 0x2afc2a345d594c6) (w 0x113c28f8529091a 0x10a409d8e130baa 0x2514275850b085e 0x384447284350092))) (q (q (w 0x2e3452744eb891e 0x18e456686028a17 0x224452745478922 0x4ec33ac46f08ea) (w 0x13ac21787518852 0x10d424788e51c22 0x123e0ae84358092 0x13ae37789df0f79)) (q (w 0x10d23bec1870dc9 0x63437347ab86f2 0x1fc0b447db8306 0x23961bf843491c3) (w 0x31d44318b531065 0x1d0a44ec89d0c16 0x2dd41af8cf50b22 0xf922c8c673113a)))))) (q (q (q (q (q (w 0x164244ec43501ba 0x16463a3883109ba 0x1b9a3bec77d0e11 0x240e3398bdd1892) (w 0x24e621a80dd17b1 0x44a49dc1d31bb1 0xdf421a494586fa 0x6844a4c113128f)) (q (w 0x260e55a87e8929b 0x24ea481c9030e0d 0x4bc5a7493b839a 0x268e598838e931f) (w 0x2db21dfc3bf10d9 0x26b621a89a9878e 0x2562506c30910fd 0x28a60f081db064e))) (q (q (w 0x10d40d1878b07dd 0x81c5b3478b8092 0x28f6653856f0aae 0x2a0e1f789c714a5) (w 0x12454bc19d0a39 0x265470a4abf886a 0x1f42567c5411122 0x181415d8a53117a)) (q (w 0x386c2378475018a 0x14ac024842f0276 0x28144274605959e 0x10bc0c6860510ae) (w 0x18160758b310092 0x2e143ed8ad30dcd 0x10a421886ef0dfa 0x10d450b86050092)))) (q (q (q (w 0x10bc2c888688c0b 0x222448145918092 0x19bc59887db0b22 0x285c07580490862) (w 0x149c6c98509170a 0x10a421784350c0a 0x3072284c049099a 0x7840ed81470652)) (q (w 0x4ec27e837902d2 0x2c2c249846f083a 0x10d42848b6901b2 0x26b428d84310846) (w 0x2cc450e41478092 0x1d1a27ec18d01d6 0x66421787d11306 0x1bc2284c049086a))) (q (q (w 0xe3c14886e7156a 0x6640b584310cde 0x16462848049086a 0x16443ea8a050ddd) (w 0x5ac02484310a12 0x1c4c4f787088a13 0x2afc59889470a12 0x10d40cc816b028e)) (q (w 0x51c024851d0092 0x6844a48435142e 0x4a409686ca828f 0x4b65c2851c8253) (w 0x58a284ccd10ce9 0x2b3c293859186fe 0x28ba302c9ad086a 0x28e4248466f8522))))) (q (q (q (q (w 0x293c23884350a12 0x4ec21784290c0a 0x51c284c04919a2 0x18161ff8420828f) (w 0x14720a3c1471299 0x277c3f546759466 0x294c39248bd8e0a 0x294c39349038e0a)) (q (w 0x252659889e50e0e 0x23cc024494d9206 0x1ec24c1c1471c42 0x211c29080b706fe) (w 0x213c63d8a8f173a 0x14ec42b87cb1096 0x14e40ed853f03be 0x124217898303c2))) (q (q (w 0x1c8a05bc147086a 0x1ec63e8874715a6 0x260e37289bf0de1 0x285a05bc509016d) (w 0x213c1da45099902 0x212c2848740937f 0x13b4266843511e6 0x13a42178429137e)) (q (w 0x14262078049028e 0x10d4111837f0059 0xd6419b80490852 0x4c408e87e90e8e) (w 0x19cc22984c7020e 0x108c21489bf10c2 0x10bc21a81470a12 0xc2c50b402d8092)))) (q (q (q (w 0x12421787d1086a 0x19ce1be87e88263 0xb443381310902 0x21a405b8821086a) (w 0xb6024842f0fa2 0xb402484311299 0x32c50341318616 0x277e33786e4929b)) (q (w 0x294c3ed89bd0de1 0x114c263811d13be 0x26f621a80490862 0xed437e8a530e39) (w 0x10a42188423137a 0x13f439049bd8092 0x10c418589bd0e02 0x14240a3802d0092))) (q (q (w 0x1bbc529871089fb 0x1eac1f78b3109fa 0x2afc01680490862 0x1eac54144fd8a12) (w 0x1c1c55f89bd8e4e 0x10c428484fd0faa 0x240a27ec02d0092 0x4c459887b50902)) (q (w 0x44c01680490862 0x31e44a44131816e 0xfbc59881311206 0x12421880b70f56) (w 0x10d454b84fd005a 0xb2098c5090092 0x4c438387d5137a 0x12454b80490862))))))) (q (q (q (q (q (q (w 0x10d41be8509086a 0x6640b587b0805b 0x1c82098c049086a 0x32c43c5448193be) (w 0x44c24089830cde 0x22f4275816b016e 0x131a05bc13102d6 0x146c09d8453091e)) (q (w 0x27ca098c049028e 0x28a4098848191e6 0x4c6024802d028e 0x124218842f016d) (w 0x120205bc3830262 0x1242178147109e 0x13a4514813a8263 0x1241c1802d028e))) (q (q (w 0x10d450b80b713e6 0x32043a0402d928e 0x1eac1f78e091096 0x147426684ed0262) (w 0x1240a3802d033a 0x1f6c524402d886a 0xfec473853911e2 0x26b4472893b143e)) (q (w 0x10bc28d8b69113a 0x2cc401680490862 0x30f205bc7ab07de 0x386c0f08539059a) (w 0x10d4024815f113a 0x2de05b80490a3a 0x2dc5148e170275 0x10a421787ab159e)))) (q (q (q (w 0x114c3b840b78092 0x193c29c81318276 0xb405b81130342 0x2de024842f0846) (w 0x16a42d0822f12d1 0xf1420c852d1366 0x10d4472815f0926 0x2dc024842f005a)) (q (w 0x11fa0a3c1a10226 0x11bc49d889107f6 0x4ec49c851d135a 0x1242178423005a) (w 0xfbe01688e51ad2 0x68408980b7028e 0x11fe20e8492828f 0x20c240c3c913c1))) (q (q (w 0x28cc3508bad1276 0xfdc32785390a5a 0xb421a80b7028e 0x124214842f0846) (w 0xbb406140b7928e 0x239a061c0fd0206 0x2afc70d84190a72 0x44c06c83ef0926)) (q (w 0x10d405b819d06fa 0x51e024842f005a 0x68432785391431 0x674211842f028e) (w 0xb421a8049016e 0x12620885a0805b 0x19da05bc7db0ef9 0x271c3df4147805a))))) (q (q (q (q (w 0xfbe18887208343 0x108e011801f0925 0x10d633c867b10d1 0x123e0bd81710dcd) (w 0x1d5a27ec02d156d 0x32ec3af45099392 0x236228dcd850e36 0x5fc3fe466f8616)) (q (w 0x5fc3f94677907a 0x1be40c987f28d43 0x1df60c987008dcf 0x1d7228ac02d0a29) (w 0x19dc3b346a18d42 0x1c540b687568f17 0x5dc38447ab8e6a 0x1f6e0168ac28f63))) (q (q (w 0x1c8244ec02d124d 0x144a45ec7fd0322 0xc444e14513805a 0x23960168a9e91b3) (w 0x20f2478c02d1575 0x63437d477d8efa 0x209a481ce050e36 0x15ec6af49278d42)) (q (w 0x251e0168a709273 0xbf24a4c28713fd 0x1b7a4c1c30f03d2 0xa4437f49ad80de) (w 0x270e6688a4e937b 0x271e33d867f0ffd 0x277e31a854f0bfd 0x1ec24f2cbe30ed1)))) (q (q (q (w 0xb425b47b182e2 0xf061e088b4896f 0x14e40ed853b0051 0x22f645e883c93df) (w 0x1fd439e81710ebd 0x2ac30349f39a8e 0x3f2502c49112a2 0x226a50bc0bb01aa)) (q (w 0x194c27e489b805a 0x1fd250ec4451433 0x1ffa0c7c903031e 0x60c39448b19162) (w 0x1eae3d587b10e16 0x1d523d8cc810ed1 0x19fc3f94a2981ce 0x1f7451487329493))) (q (q (w 0x16b433d86629453 0x1bfc0f686ee8cc7 0x22ae45589c294a7 0x1bea538c46f1bc1) (w 0xb425a4a8390fe 0x29265248146896b 0x157254fc11f0399 0x2a7a55ac3cb03ea)) (q (w 0x7b43e84a9f8246 0x19f462f4ab790b6 0x2afe079814e9577 0x1ba2561c02d1969) (w 0x20fa567c729030e 0x1db2569c7470316 0x1d4a575c84302fe 0x2b3a5a7c7c702fe)))))) (q (q (q (q (q (w 0xb428b4acf891e 0x12e601684b88a2f 0x121a288c02d0a21 0xb42444487805a) (w 0x121601684848913 0x231225dc02d0975 0xb455e48c5805a 0x2a460168a90957b)) (q (w 0x289a5a9c02d185d 0xb43c74a27805a 0x2d9e0168c388f1f 0x1025b2c02d16c9) (w 0xb461b4041805a 0x2bbe0168aee96d3 0x2aaa5b6c02d1845 0xb45b54aab805a))) (q (q (w 0x296e0168a5a96d7 0x2eda556c02d1559 0xb45a54b83805a 0x2e360168bae9697) (w 0x3225cec02d1a15 0xb453f40c9805a 0x24b6016892c94ff 0x2cfa5d7c02d1b6d)) (q (w 0xb45cc4b3f805a 0x2e6608384ba805b 0x1bb25dbc3790ed5 0xc6c5d046ed8af6) (w 0x32cc03587529743 0x1f6e26e87da80d7 0x26164c286171a9d 0x19d25e0c5b70a55)))) (q (q (q (w 0x111c244467597f6 0x2f8e1bb804097b3 0x34e25fdccd50ded 0xc3417e4c238cf6) (w 0xf141fb8bd6985f 0x30de13b804097af 0x38aa5ebc3f917ad 0x139c28a4c398846)) (q (w 0x317e1bf80409893 0xd1466782ef18e5 0x31ae266851498d3 0x10263cc05d02a1) (w 0x129c35f4c8186f6 0xddc40044a38946 0x32161bc8800894f 0x2e9255ec3e11579))) (q (q (w 0x2e9631e86390af2 0x32c61da861b151d 0x300a659c45b1511 0xd443f54cb58b6e) (w 0x334e6b681469977 0x51a66ac07b02d1 0x342e4338cef8b8a 0x1ee443385c51719)) (q (w 0xdf41bf8d6d0866 0x5fc0c9876b0e0a 0x5245098a8e9a9f 0x33ba0a4c36f06da) (w 0x353c6424a138d0e 0x361c1568a8e990b 0x3c407980bf0132 0xacc50988669b0b))))) (q (q (q (q (w 0x3dc6cf4a139002 0x1ee450980990066 0x48c0928d75094e 0x2004429805d009a) (w 0x2a3a253c7050e4a 0xab40828a138632 0x361404c82a71b2f 0x50c02f8d969b3f)) (q (w 0xc7c5094d978e92 0x17c6cb839d1427 0x7c00c81491b3e 0x200405484a70d92) (w 0x663a487050e4a 0x2a3c0a4c0330209 0x284c1ce836d0296 0x310454744a780be))) (q (q (w 0x284c25382ad012a 0x344a253c74900be 0xdbc1b68a8f055a 0x1d242538d85029e) (w 0x344e03986c8894f 0x28600f81050142 0x2826c2c14b0209 0xe741b68a8f0066)) (q (w 0x2fc1f940a19426 0x28404782ad151e 0xdbc55f8d86811f 0x64253808f00be) (w 0x5cc39287050e92 0x32143b5817902fa 0x666a7880102d6 0x53c23b840f1149)))) (q (q (q (w 0x214c02f836f02aa 0x2fc5c58a8e811f 0x3622050c08f1426 0x28407d814f0066) (w 0x2a3a050c08f1426 0x284c05f814b1baa 0x2546da8a8e8297 0x2840a580fb0066)) (q (w 0x1c143a4808f1426 0xde43b5817d02e6 0x646a7880102d6 0x126c6318630811f) (w 0x8c01088230ab6 0x1342dc86c90846 0xc0407c80bb0132 0x1ee2050c86b10ce))) (q (q (w 0x126c288414b99de 0x13343b984911046 0x2821f9c68302b2 0x1a0c1f980c10bbe) (w 0xdbc6c3832310d6 0x214c0eb82a700be 0x5146928a8e8143 0x2a3a1f9ca1306da)) (q (w 0xfcc1ce82ad1a42 0x1c143a480a11426 0x20040b5817d02e6 0x2edc04780191a9e) (w 0x2eda00ccd4f1002 0x200400c872502f2 0x26c413740199a9e 0x1d240b78bb6811f)))))))) (q (q (q (q (q (q (q (w 0x1104382851d170a 0x21040b588530876 0x35b444e40a18032 0xddc3dc85c506ea) (w 0x2002050c0a110ce 0x1e0c3a443f391e2 0x644208853030e 0x129e38280a11002)) (q (w 0xdf41bf8d6d0295 0x348c3a481710ed6 0x19fc00c884110a6 0x52e25380a11002) (w 0x21040a5844110cd 0x5620a5c4a70032 0x96e2df825b04b2 0x52c00c851d1081))) (q (q (w 0x214c57d414b82d6 0x63438280191082 0x52c39281830e92 0x5ac28e80a11002) (w 0x54200cc0191082 0x1612050c05d0236 0x36f40a3414b83b2 0x18c62e28a7e894f)) (q (w 0x32634385c50191 0x1c52122c2450d29 0x2914210468382ea 0x137626e8a5a914b) (w 0x12d2509c3b70911 0x114c4e54a7f888e 0x37c06e88ec9397 0x2afe63584c8951f)))) (q (q (q (w 0x271a57dc2c115e9 0x32823b7c76f085e 0x18e41758a670496 0x140408c56938f) (w 0x1c5211cc2390476 0x1fa211dc7bf195a 0x2cc40d04b8b8582 0x2ede1848a068343)) (q (w 0x257a62bc1a1140d 0x45c25d495f8af6 0x32163b7814698c7 0x1452650cd4d028d) (w 0x171c41e4cad8ede 0x34860bb88d299df 0x1452692c30b1989 0x1a2c1be875b02fe))) (q (q (w 0x1ce40c585149a9b 0xeac266881b09e2 0xdf43ad4d4f8d16 0x44a53aca750226) (w 0x29d43f88d8986ea 0x4b621d812c94eb 0x49c40a8a750a09 0x205c08989450eb6)) (q (w 0xdd43b7881b1a46 0x338441045058226 0x34ce1b58d329b2f 0x54a6cfc81b1a45) (w 0xc041c5834918d6 0x1dbc6daca75020a 0x36de08983750fe2 0x365e41285df1b2d))))) (q (q (q (q (w 0x40c03883250f52 0x29d440d80e901da 0x44c1ba87f10f86 0x14146db80bb0182) (w 0x6946cf88170066 0x40c1928d9680e3 0x1c403b801f0f52 0x29d440d8db70182)) (q (w 0x367c40b81a50f86 0x44c1ba87f10066 0x18f448940718a0a 0x1ea43f88a750d5e) (w 0x6946da40778422 0x1dbc0198d9f102e 0x141408983750fe2 0xed41ea802a9b2f))) (q (q (w 0x26402e806101da 0x694079820f0412 0x36d605d80c10066 0x26410c80610d71) (w 0x36dc14e80769b6f 0x36d408180e9004a 0x69440d85df1042 0x1c4019811306ea)) (q (w 0x25146cb80bb0182 0x1de1bd811280e3 0x53c14ec0c1114d 0x1c4699881b00be) (w 0x365e0d285050226 0x54c2668d4d102d 0x1a7405f83750fe2 0x34cc0d28d9f0a0a)))) (q (q (q (w 0x1c66cb811300e2 0x1c3438b45058e2e 0x365e1e481c89a9b 0x1a7218dc31b1a85) (w 0x51a1b1c36306ca 0x190c44e4d438c86 0x36d647288149b3f 0x35326dbc2851a41)) (q (w 0x234c38b4d4d94ea 0x375632081469b7b 0x141639c83090a09 0x36243f88d4d0f85) (w 0x241439c4d4d8f52 0x1dbc53a8d4d00e2 0x35363d48d890fe2 0x36f63e18a751b79))) (q (q (w 0x205427688fd0e71 0x133428a88170c8a 0x29d43f88285028e 0x36243b787a90b8a) (w 0x241653a890491fb 0x241439c81a90a39 0x1ea43f882851b7a 0x23f647e8d890ede)) (q (w 0xe9c36388c50955 0x2fc4236840507a6 0x205c01685150bb2 0x1bdc6de80eb11fa) (w 0x1dbc3f882851a9a 0x20644a2875b1b12 0x1ea42e28a75100a 0xe9e1ba87f0805b)))))) (q (q (q (q (q (w 0x51a202c2db0d21 0x170c0a3446d8b82 0x1b1e2e08d9e8957 0xb6089837b0059) (w 0x29d43f8891312dd 0x6a409648c58c4a 0x23f61858a7c825b 0x140603885010ded)) (q (w 0xe341c7835f0a09 0x2b1a282c7c314ea 0x1c5c18484a30c22 0x138c273873900e2) (w 0x1f0c40287811032 0x128e2788b1680e3 0x29d42518bf31029 0x10ac40d842f102e))) (q (q (w 0x51c2e4881f0226 0xb441080770f52 0x1c5c62487388e2f 0x2084217881714ea) (w 0x51a38bcd01005a 0xdd43b747818b92 0x1c5e0898717102b 0x20662fd8341098d)) (q (w 0x11bc25f80b108c1 0x29d42bd8cd6920b 0x44c0168821102a 0x29d44b74a7d8fe2) (w 0x33dc69987390fe2 0x36241a4811314fa 0x19a42c484b894fb 0x34cc46287388b13)))) (q (q (q (w 0x24bc2b9882506c6 0xb44108113103a 0x205453a8cea86c7 0x2b1e1a48d890226) (w 0x1a741da840912cd 0x2b1c2bd85790c2a 0xb4410881b103e 0x29f653e82f30e2e)) (q (w 0x1ea453e85cb1a85 0x44c40a836306f6 0x2314280873886c7 0x1ea43f887c314ea) (w 0x51a280c11306f6 0xe2c4d18cd904ca 0xdec3d4850100d6 0x20543e18a7506fa))) (q (q (w 0x1fc4412855f0226 0x14a464a45019226 0x172c2e4881d103e 0x14066c48500904b) (w 0x972462c77f07c5 0xed411685b70826 0x206c30b86150d3a 0x157c0898717118a)) (q (w 0x20842bc857b06c6 0x24bc3e181ed0b96 0x207a1b1c02d0a02 0x172c1b188c59a86) (w 0x14044978113102a 0xd8e0898c81005a 0x244e2e5877f1765 0x29f60f685cb0efd))))) (q (q (q (q (w 0x92453e8a511189 0x172c0f689130d3a 0x1f0c497837b0f52 0x44c40a87171036) (w 0x20841b182110abe 0x172c4544363805a 0xd8e1b185009153 0x1ea4280c5c91a85)) (q (w 0x207c089881500ee 0x207429480289227 0x244c03b83630e2e 0x77428282b4925f) (w 0x9e4089881503b2 0xad66c487f100ee 0x7b41be8bfb04dd 0x208430682790b96))) (q (q (w 0x14a410385568c1b 0xd8c38b881d125e 0xad430649139226 0x1f0c4898113005a) (w 0x2fea03bc0770f52 0x20544ff8505128a 0x272a15ac7c30226 0x110440b8db51a9e)) (q (w 0x141640a881b0bbe 0x29d444b80710a29 0x1d6c40b8113102a 0x9fc37b85050882) (w 0x208408982b50506 0xe9c2e58717005a 0x14a45e140718226 0x9fe0ec81dd0052)))) (q (q (q (w 0x223c29483d517fd 0xad4280881e856b 0x179420888151036 0x20942db88c4856b) (w 0x179438b8113102a 0x1dc1b1802d1042 0x106453485a8874f 0x2f0c44785290e9e)) (q (w 0x104408982b5074e 0x1c440e827f0bca 0x1c5c1b1807704be 0x1ea2016c02d1042) (w 0xb6089802d06f6 0x2c3a038c6790ed9 0x253c2658a7708be 0x180c23a88a680ef))) (q (q (w 0x73409580af0112 0x27bc03b84bf1412 0xd04301427f8842 0x13c41da8c4708ea) (w 0x9fc041802114ee 0x103c2108077097e 0x105c137407793de 0x359447c427f86ea)) (q (w 0x79413f826f04e2 0x1042158a771a2e 0x1345048b41129e 0x1dc002804f00e6) (w 0x1de210806713de 0x265c19b85ab1851 0x126435f427f86b2 0xd4419b42b5892e))))))) (q (q (q (q (q (q (w 0xe9e48d87d486c7 0x131a24bc41302a1 0x12da24cc4c3180a 0x5c44f644bf8f2e) (w 0x1fb418587d68a03 0x1dbc1c787568a0b 0x20c408b87e88c1b 0x1fcc50d87fc8def)) (q (w 0x1fd238bc6450c86 0x2bd43af47979aee 0x12ae33d84aa8f53 0x255436482331941) (w 0x9e43928277114e 0x64429838f150a 0x2004185837b00fa 0xddc3b781e510d6))) (q (q (w 0x2a1439247c38fa6 0x58240ac8a301b6 0xbf406686930696 0x229c4aa86c90072) (w 0x214c3cc88511022 0x1fac3e983771002 0x1c941bf876b06f6 0xa3c14587c3150a)) (q (w 0x643e9830b071e 0x2004435876f0b86 0x2054218884106ee 0x21ac18584311082) (w 0xe61bb88010fa6 0x45c25d84451121 0xfdc0b0c8331aea 0x364c518852707c2)))) (q (q (q (w 0x1fac03e803910ba 0x173c1bf876b06f6 0xf845eb81608073 0xdec3f5807d1462) (w 0x20ca0b0c37f0ed6 0x142c238872d1486 0x10c445388411386 0x21742e18853085a)) (q (w 0x1dac2e7803902c2 0x10cc433403986fe 0x252201cc03902c3 0x171444e428b80d2) (w 0xddc285c0410697 0x7b42e5854a8f33 0x2dec667855f10ba 0x10bc60c454b8646))) (q (q (w 0xddc02087d30a96 0x126c21788408a97 0x144a2a5c54b10d6 0x6428a47c38936) (w 0xa0c21987049023 0xdfc0208019126a 0xdf41bc88010fd6 0x20546788866902b)) (q (w 0x1041be87eb0032 0x20561bc880106fe 0x1dbc00c8cbb0719 0x111450948178706) (w 0x24d2412c4c30842 0x313c41948518032 0x1dac4298107022e 0x31ac4204897902a))))) (q (q (q (q (w 0x641fb8431104a 0xe441180d100fa 0xe640a876b0fa6 0x20543b580190da9) (w 0x20942188840904b 0x170443180391066 0xa443dc870511e2 0xe0c3b78817050a)) (q (w 0x21aa40bc1610073 0x2276180830b199e 0xe0c3b7801911ae 0x219c1c1876f094e) (w 0x129e01c87eb0fa6 0x23161fd82330b51 0x214413c859b04ed 0x154e29685530a9e))) (q (q (w 0x10bc1f08a8b1081 0x225c4f084211066 0x16a410d83628b37 0x225c2cd85530832) (w 0x1fac253803910ce 0x154e535804086c7 0x205c382801906c6 0x642a943638fd6)) (q (w 0x15ec65845538fd6 0x18f431c8beb1552 0xc2c44e886b0a5a 0x1f4c66d88d70602) (w 0x129c1b1855304ea 0x6442988170e0a 0x219c1c1876f0fd6 0x34424440398072)))) (q (q (q (w 0x129e217886686c7 0x171425345538cf6 0xddc0208147094f 0x154e2a980391002) (w 0x19f41bb8d0b0081 0xe440085531082 0x132426688108af7 0x152c371459b87ee)) (q (w 0x214c19d454b9046 0xedc1e2854a8dc7 0x152e3e988150ed6 0x2b8a408c67d17e5) (w 0x7c6238017034e 0x22461c834511be 0x13421984010a2e 0x20cc2cd89e10dc6))) (q (q (w 0x218c42e854b104a 0x15ec0a385c90b96 0x1042a988410cfa 0x6401c880106ee) (w 0x191c3f54039902a 0x27ec2d040398072 0xcbe1fb832e8a97 0x1daa2a9c3750071)) (q (w 0x6945fb457b902a 0x1b8e14285d88b37 0x21d240ac55f1a59 0x47c0a7481787ee) (w 0x13244dd84ca904b 0x1d7c0bb879690a3 0x1b923cbcddb0e36 0x3134242485d893a)))))) (q (q (w 0xa1451745138a26 0x22763208724912f 0x147246bc9b7028d 0x1fc2489cb85035a) (w 0xd7c6c1492f9a8a 0x1dbc3fd87430dfe 0x25266d2883e928b 0xe32232c47108c9)) (q (w 0x18e24ddc7ff19ea 0xfd42d349cb88ca 0x284e608875e93f7 0x27cc460812318f1) (w 0x171441f4a4382d6 0x28c41fd852694d3 0xa6b941e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,122406174417886809864421391),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,16241279009),(14,69521130735134064464044180),(20,1044962122310992040),(22,1753174),(23,2028404386284037923462673126735878),(28,16241868914),(30,737845512785097024938428432422),(32,1425454),(36,129207784546506),(53,117658348617751),(54,136905573802137),(56,136350046101534),(59,73450766932766703905980590),(67,1121528813870399654),(71,18278913346428877290350811951474761742),(75,12953460790),(78,282270278373146871828672757766),(80,66496823753066854013345931),(81,8117414157133615882380),(91,702645114417717281),(92,136355885326525),(94,64383048328715367900954771),(97,64078972100324597892792456),(100,279803768687320857308079317017),(102,117570471175457090184601610),(113,117658348617879),(115,50033282244637),(118,92918531571846),(119,132506453811412),(134,711654509138894875),(135,117570471193471488694116358),(137,14362820694),(148,8855279415932480438384),(150,1085492869622636697),(152,1094503917369958619),(156,981886983952629915),(157,15302664404),(159,123616834470152191827386402),(163,8590934126),(164,6789163015433339699345),(165,1117024664621220021),(166,121508719665298),(176,133050638680176),(177,1040455773166354566),(196,864776900026572833),(199,1008911879848984609),(207,32439284441130),(208,136352327991353),(225,132505379643537),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,136905439903956),(233,95117554827398),(234,99515601338502),(241,194621209362531),(247,10847144907794660253702),(248,9187573052624927580329),(251,95668787273862),(252,126455112851590),(253,126455515504774),(274,10994736874783114616842),(275,15052993577442286829634),(283,837765199746654346),(284,8634112172070593200299),(285,58034047669667897658761280),(289,4501496479333822644269),(290,123616354679158742884614178),(292,1026919682966642856),(295,1067478468093370536),(298,129206173704365),(299,4462605538907061055616509398958228),(301,72544293924472767756083348),(306,4095429416182511689750),(308,4243021385370123362333),(309,14942313113000029519938),(319,581892873940935240581589999642),(325,4169428061659701960721),(326,133605361377481),(329,4243188036150737166358),(334,1026907036972130449),(335,549916578125628597215060713394414268252194),(341,8892389092256384262289),(346,123314123386405015691821122),(347,1121520016569073824),(348,8855301946026721869968),(353,1094506661450473502),(358,102266662445202),(359,133053390684339),(360,133052988022930),(361,134704335896755),(362,133053390676114),(363,6678437513345541177480),(366,37178785865093753489162280),(378,1094503917570736158),(380,517946396431867933),(386,123617129618052973334986786),(395,4464621008332886638617),(397,1121529913448865973),(400,8965554519018503102495),(405,136351858401432),(407,1058471271926030475),(413,16175104212),(414,34760712756848120325087279),(418,136905574195431),(421,8188207151),(433,391858252256043039),(451,5903674262249538740366),(452,35738087784496),(457,16108069045),(467,1116955935680987190),(479,73450766964291902170104012),(480,118210990121095),(488,891353100192628361903986769958),(491,1121514518809747640),(497,1121530463943221474),(498,133605092409491),(499,133605092827283),(500,8929305124793776562390),(503,8633760840166997958711),(505,1089976671128141934),(512,134705946779861),(513,436896998114123801),(514,2312442301262406305528384630046738),(517,1026942225236975816),(523,1080969473349263407),(527,71032730726999372837544074),(529,14429577351),(538,16644964481),(539,125359426797713),(548,12470404365078758055954),(549,12470512453668838203410),(562,1103514964244193426),(564,716156463526002742),(566,70376932384875),(572,129207784661162),(575,14429634703),(576,1058472920723079303),(577,102265185591326),(578,48384350765078),(579,48384350666774),(580,47834259308566),(583,702640711069343775),(586,1089992620221554834),(587,8117490718327281238164),(588,66499000698567076326113426),(593,8670996655768476278941),(595,1089994812533104687),(597,8188207207),(599,73450656238788712510881960),(602,549489738181656650),(603,549489738181656602),(604,549489738181591066),(605,549489187821797402),(607,7932775558715596824602),(622,73448811158989747073032218),(629,6862837375893064040480),(632,1026942225773822109),(633,1085492869623160989),(634,8966135553199758000274),(635,4543799557155107736773363735101585),(636,111606940524626),(637,770182610516664370),(638,4501419935184131153951),(640,4722659249284775665693),(641,576514084792098848),(642,9150449853946866901047),(643,517964540790104138),(644,58034268949511095273652254),(645,11677941873),(648,70375254491224),(649,542264285573855104046893105174),(650,70375254491168),(651,70375254458400),(652,8117436675124839587857),(653,1008893188151312417),(657,194620672491619),(658,194621209395299),(659,16242262243),(661,15705358563),(662,16242229475),(663,15906717873),(664,508942495175229478),(675,9187577560621528006842),(677,71032730740478281788538928),(681,16241926258),(689,8670996659618042036398),(690,136904768495777),(693,13282160193960348811304),(694,508942495980650543),(699,35738154893344),(701,16241279006),(702,1085494518957547689),(704,1080992019110232232),(705,9150670557827942449320),(706,1117024664621220008),(708,316949526390214716671295717402),(712,1040455773166231686),(714,1094503916833038551),(715,123155973406778),(716,4722911482202070376473),(717,7416298266895443984529),(722,1058470171004756141),(729,13429734148749316948012),(732,136355549880488),(733,1090000867430719627),(734,15906717868),(735,131957301805228),(742,14905473675745592918062),(746,614091710584585831724839837896),(749,134706416558269),(751,132506453704849),(756,4058576456033222516753),(757,9187564046525453263061),(770,8634058123378311676042),(774,7084261323835139424286),(776,15089887047995372142626),(777,13724918087124272185396),(782,4722911480553876619311),(783,136355885498548),(784,134706416484532),(785,136355885252788),(792,67077793128495),(799,125907034644600),(804,128655343706227),(805,4243192539750297198647),(807,1080993118353580236),(813,4538444028819114754080),(814,123709823328401),(817,549502933797789788),(823,4464548950739654205471),(825,131952066560058),(826,1085492869623144608),(827,8634085138372831223839),(833,7084234306634415071249),(838,905311496300576916),(839,1035945575596540038),(840,2312442300355490579888528234397714),(841,14315123789751604543522),(842,15089887040847405711394),(843,14499591230488700059682),(844,14647165183078376472610),(845,3187043),(846,963869287847886934),(847,3186983),(848,8043645194133748531233),(849,11031603344631304355874),(851,3318099),(852,2150183021712667094620374800023562),(853,3350827),(855,508942495779250208),(856,15503909011),(857,1117012562409168989),(858,3350845),(859,80273610948675),(860,128108407193804),(861,14942313105852063088706),(862,711649014735487006),(863,15052993570294320398402),(864,1044962120431968425),(865,3187027),(866,1035908187906162790),(867,925803),(868,1089951383434608754),(869,1080944184179867760),(873,277331515939561726010775109666),(874,53332421115935),(876,810742502202245148),(877,1116972981198831736),(879,1053922586415644778),(880,53332421574688),(881,4722875450107925897263),(883,8043645186437167136801),(885,4243165518152532975642),(886,136905372475561),(891,8855419042361449373723),(902,4169256924873861890073),(907,945861485199843392),(918,60479649832991),(935,71637378225854510466957447),(936,9187559537977352495319),(951,1572993),(952,1058469622188777682),(953,133055739748507),(954,80273610948662),(956,837749804301860922),(958,8634085111984552419361),(959,1022377595532795942),(960,70376932335663),(961,125359426871453),(963,981864992377716826),(964,1026941125120966798),(965,8634085138376321482785),(967,70376462598235),(969,1121529914053157077),(971,1008911880251703329),(972,12953010289),(973,1026919683100868776),(975,2292184663456452228846719494062114),(977,1035951066040360999),(978,8412701696994047139994),(980,67705675501939922743779378),(981,864778000343957537),(982,127008760782983),(983,614091710584585833374241325254),(984,72541378829940784726523933),(985,614085966415573287168759365728),(986,9150422813659485626426),(987,116009685147786),(989,1094495670428213395),(993,4722911471757045719072),(996,80274080784430),(1005,50032745603101),(1032,6510305312),(1034,8596727727235715833911),(1035,129207314751630),(1036,9039999091788108751027),(1042,56826413324833400558870668),(1064,8265127745504016564378),(1070,5608458770086332391440),(1078,133605361377478),(1079,8264925050529462878257),(1080,864786793550454801),(1081,968361341193633816),(1082,13557637262),(1083,14430126151),(1084,544971292999606304),(1085,131956831797359),(1086,4058499894839557218321),(1087,4722659247634904252433),(1088,4058747620858488348719),(1089,9150621011627119288416),(1090,4722659249284238778385),(1091,6420237140058287759494),(1092,4722875425365424341009),(1093,1116976276444995638),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,15503909074),(1097,129207784546474),(1098,576514084523212831),(1099,62129588150319),(1100,8486484160886587252763),(1101,70376126898235),(1102,133051108515864),(1103,544971292731129894),(1104,129207382008018),(1105,14429634695),(1106,1053962172860842122),(1107,15302557841),(1108,463901001410535466),(1109,5050921702712615728929378366210248),(1110,72541305137525238052282400),(1111,8855419025868775497821),(1112,8855301932278463569979),(1113,1117015863091470423),(1114,118210788794503),(1115,128657491705979),(1116,131957100691567),(1117,125359426371741),(1118,8634085138375918829601),(1119,67707778714526292569571424),(1120,1008911880251637793),(1121,80274080784414),(1122,129207784300683),(1123,1094477525801844870),(1124,136355885252793),(1125,127558852329607),(1126,14430052502),(1127,4464621033075656671270),(1128,5030631862443092946351995080081464),(1129,4722659247085215547417),(1130,102266997989522),(1131,133055537741934),(1132,69823804902845401920643094),(1133,136905574195437),(1134,12952387614),(1135,1117015867252736089),(1136,720663361889681547),(1137,576514084791648287),(1138,8590835803),(1139,1080993118353596618),(1140,14631256187),(1141,707150362641645626),(1142,864771402066083904),(1143,1008886590141939808),(1144,8188182593),(1145,125359426871515),(1146,71335294236765365886902286),(1147,4243246591743059877926),(1148,8855274904080005603375),(1149,129204025663563),(1150,544971293066715168),(1151,8043645160598039691296),(1152,123709286776896),(1153,1008889889078911009),(1154,121510397894811),(1155,64987585142590368145031302),(1156,15101173920),(1157,16711753912),(1158,74959230563730791508213790),(1159,517946396431925270),(1160,963857192078991494),(1161,1026944423521656977),(1162,1117015867252219958),(1163,9187347831406638301320),(1164,1117015865775882297),(1165,66528171753532),(1166,16309330098),(1167,127558852731046),(1168,10670784566),(1169,4722659249833927507985),(1170,864778549428609088),(1171,8265123235304366096417),(1172,1094504467595583658),(1173,74959267578856266007511130),(1174,4501523518525920698394),(1175,65894353240215193989414934),(1176,16644833409),(1177,136355549806721),(1178,35738087718944),(1179,131951596937240),(1180,75264524651112766155096154),(1181,1080993112984207494),(1182,120960977617035),(1183,1080992564033478686),(1184,576527280475308124),(1185,1053928081825734717),(1186,69520318880206195565912095),(1187,8188182625),(1188,8855446079355061403737),(1189,98416425255046),(1190,4243142982560129671193),(1191,1026941125121343642),(1192,1094498968359354514),(1193,16309330130),(1194,118211795427475),(1195,15705260155),(1196,16711983288),(1197,131957100232815),(1198,9187573055923731357870),(1199,136905372278937),(1200,1053965465556877359),(1201,1053965469784858720),(1202,123159933321309),(1203,129206173802669),(1204,16108069036),(1205,131956429463696),(1206,66528171720760),(1207,35737886261277),(1208,1022384193743511634),(1209,481917598876016666),(1210,117657945956491),(1211,4501523500931586908186),(1212,4501523500381562445850),(1213,8855446083206707806350),(1214,6494024117452704669832),(1215,508965588342104106),(1216,132502963200105),(1217,544992183451983894),(1218,5050921699085469258634026959601832),(1219,136352328261805),(1220,1035947767102824487),(1221,8855477610053501239440),(1222,544999333096251417),(1223,1058466873409265803),(1224,4501528034770401321015),(1225,4722875450107925749777),(1226,15369691238),(1227,576520132105822237),(1228,770176012574310414),(1229,4169459582458443063313),(1230,1116978473857392668),(1231,837748149664858128),(1232,1116979576859156510),(1233,9150269678076404564000),(1234,9150639008432972570679),(1235,1094498968963571890),(1236,14429708423),(1237,62129588371516),(1238,70728027169676516144496746),(1239,549505682710872114),(1240,247607957310063223079140941863),(1241,8670987639222433071242),(1242,1094498968963571893),(1243,16242131067),(1244,9187573055923462897889),(1245,72542633429233973080752160),(1246,8486150854381987700785),(1247,1080980472493310064),(1248,98410049232918),(1249,1121530463741853896),(1250,797207507151290400),(1251,1121530462936211627),(1252,436884901942657056),(1253,9187568539678109270162),(1254,463901551636111382),(1255,56826044448500371395133588),(1256,132506453704908),(1257,4501523500381562552346),(1258,869293696008462448),(1259,544971292731113504),(1260,8966135553749580988562),(1261,8892199937224012447774),(1262,129207784136843),(1263,9187577560622601748679),(1264,129207314727054),(1265,129207784038539),(1266,1080992564033462302),(1267,4722911454162376327200),(1268,711654512695975969),(1269,91812912316438),(1270,4722659249284775673885),(1271,15504023726),(1272,517946396499173414),(1273,1008911880251736097),(1274,7084261359569871495198),(1275,8043748777478558138458),(1276,4501523521823851372599),(1277,1062978718434410635),(1278,986406529451647123),(1279,463901001410535438),(1280,252231819058208793),(1281,544965794837291033),(1282,1094498968695095482),(1283,517946396499173398),(1284,1040455772025503878),(1285,15503909014),(1286,38688024552121536008626193),(1287,127008761372838),(1288,1103514963975757970),(1289,1008926173902381086),(1290,508942495175147549),(1291,7932820613957418115208),(1292,414381199000559647),(1293,129207314825370),(1294,950310105017442335),(1295,1080959577744744497),(1296,102266662445195),(1297,463901001544753174),(1298,4280162589091381600311),(1299,517964540790063178),(1300,8043618172539943665722),(1301,118211594076295),(1302,1094495120404332698),(1303,7584178224),(1304,127008023068814),(1305,1026944424931451080),(1306,864776894657568827),(1307,4722911482203815600184),(1308,123709823377559),(1309,120410617782426),(1310,9187564044875917443246),(1311,517963990832963606),(1312,986406529518493846),(1313,554663635604321152065554440225),(1314,128657491845258),(1315,136904701190297),(1316,981890280071217242),(1317,8855274911783164182555),(1318,118207903088787),(1319,9187577558973267345608),(1320,1085496717980573866),(1321,1035907082286850064),(1322,35737886392352),(1323,53199119357155448965939336),(1324,8486186851289478258712),(1325,73448811158990298909474842),(1326,136905573867704),(1327,891800697821118603),(1328,133605361377430),(1329,133605831188693),(1330,1094498968963555482),(1331,16712106153),(1332,1080987063321100335),(1333,8929264581397986787467),(1334,124807925784691),(1335,35738087735322),(1336,133605495578802),(1337,7382769755),(1338,14362001441),(1339,15503794342),(1340,1099011915513651410),(1341,549471592951046173),(1343,4501523518525920698442),(1344,1085497268072095913),(1345,554640663652155353976856240160),(1347,711654513233231905),(1348,127008023134358),(1349,53332421459994),(1350,900821639964467334),(1351,7932964730244871307328),(1352,62128917250080),(1353,132506923581645),(1354,436896997308817433),(1355,123709823377561),(1356,130307430449352),(1357,517963990765395997),(1358,4722803382067185049629),(1359,1022419930287661190),(1360,851283145185796150),(1361,50031738896413),(1362,5903674262249538699403),(1363,13624107062),(1364,136905439977673),(1365,70376127029307),(1366,8590835771),(1367,55616491349509745386070151),(1368,549474892626935850),(1369,1094498419207758029),(1370,1040455773166362759),(1371,1080990361922691111),(1372,136904701657257),(1373,16107962497),(1374,111606604980306),(1375,8080583716080498516000),(1376,123709756686541),(1377,67078330368097),(1378,127008761045127),(1380,436884901942722585),(1381,95668787273871),(1382,102266997989527),(1383,711654512695713825),(1384,36876296263881447094837295),(1385,8855446047466539458593),(1386,133605831123122),(1387,136904701657289),(1388,14430126215),(1389,9187573052624995147950),(1390,4501415417289309044767),(1391,111063963197575),(1392,118211594502279),(1394,1058466873409683661),(1395,116010960453811),(1396,4501415414540529909791),(1397,9150593953745940783137),(1398,544999334170386520),(1399,414381199000559645),(1400,1058466323049701515),(1401,103916332540050),(1402,391843957598208031),(1403,9003002017000365203609),(1404,1121529913046376658),(1405,4243142982560129671199),(1406,716158662817660982),(1407,837768498281513018),(1408,544971292999614496),(1409,4280162600086766542898),(1410,8966198612941531087050),(1411,4243016880121228550169),(1412,127558852821031),(1413,118211594150041),(1414,14430027799),(1416,9187523450898834276434),(1417,1103506711463747666),(1418,66524815990816),(1420,1022384193340588082),(1421,1121528813870399703),(1422,549499634188820511),(1423,945853786403807286),(1424,127007150432391),(1425,544999334170443817),(1426,1089990971021230278),(1427,129207314268231),(1428,1089998118048161993),(1429,1085494518957547718),(1430,1085494518957662409),(1431,1026944420837302417),(1432,136349642924089),(1433,106994436563929452900040754),(1434,127008023060630),(1435,810742502202261534),(1436,74962366992199753001500882),(1437,1094504467595583690),(1438,544998784414605372),(1439,36574175502952480580689952),(1440,1094503917571096746),(1441,1085496717980950733),(1442,8634058120076220022922),(1443,8412584596254762442891),(1444,1094495119531794579),(1445,5839020054),(1446,8966104026352293486731),(1447,1008893182312103969),(1448,1058466873409495179),(1449,8121114734),(1450,6789122481387425939603),(1451,127008761258150),(1452,101709188128800),(1453,127008022642823),(1454,299615645683329272013247643682),(1455,63475173277808086433841299),(1456,8929215044004330766538),(1457,576514084456103961),(1458,6509821981),(1459,53332488495136),(1460,7382507579),(1461,70375925309487),(1462,66526963761184),(1463,63778184716348),(1464,71032730754029767500349595),(1465,508942496047685664),(1466,549502932388159548),(1467,1121529363693338845),(1468,9187568552323835527389),(1469,136904768495769),(1470,1121528813870399662),(1471,549489736436588576),(1472,117269494144196338226946082),(1473,53332488683552),(1474,1026944424931295389),(1475,134706416484541),(1476,98967590600758),(1477,8855274888140710928435),(1478,67077592064065),(1479,73450582456301171074187318),(1480,436884902009765920),(1481,12416606363),(1482,125359158362312),(1483,508942495779258400),(1484,698125018559299658),(1485,11744493598),(1486,3357600187829664874527),(1487,864790096045736000),(1488,136903493427381),(1489,129205905006731),(1490,9187564041576040202424),(1491,4501523517975896342554),(1492,4722659249284171694097),(1493,111063963394187),(1494,120960977551507),(1495,14361845782),(1496,869298643206905910),(1498,436899197539835921),(1499,4243043903368260165654),(1500,544755278406032920444406988938),(1501,869296444452053046),(1502,9150670557827942441133),(1503,132506184318992),(1504,1085497817761079469),(1506,7859263336087452590230),(1507,1094503917571063974),(1508,1094503917638443174),(1509,995415378779332754),(1510,9150287705671201398812),(1511,9150566928848098377817),(1512,71031845152647555654205488),(1513,8265123232005697019962),(1514,118210788909194),(1516,517963990765715478),(1517,8375371309099063795754),(1518,1089950282781990928),(1519,127006881923171),(1520,121510666248348),(1521,1581102),(1522,968389379210018962),(1523,16242262139),(1524,1085496716369961130),(1525,1085496717980590253),(1526,62129789829224),(1527,1058466873409249419),(1528,576522881690107951),(1529,70375254482976),(1530,8302030238648714092574),(1532,7416460396482029322385),(1534,436884901741330463),(1536,1121529913650340019),(1537,1121528814205984944),(1539,102814940921886),(1540,4501523521824455581746),(1541,1121528813870096557),(1542,990912328639144093),(1543,1121530463943221479),(1544,981871586695684126),(1545,66528238829624),(1546,4501528033671762116657),(1547,436899197137412125),(1549,517946946456272922),(1550,55616786528941771397922950),(1551,7121294485151041167390),(1552,1058472916629209118),(1553,1080962878159519873),(1554,896308694488260742),(1555,1085473625149415478),(1557,4722803382617142657056),(1558,508963939007463471),(1559,247720522044088342),(1560,1080983764786307162),(1561,869293696008462390),(1562,123709756276893),(1563,792727004046802990),(1564,127008022585482),(1565,1049431081818857606),(1566,1117026313418735794),(1567,900812294585450633),(1568,6789217058629136621704),(1569,4501298320399858393117),(1570,32438948716573),(1571,837756402579759239),(1572,70375253999645),(1573,544998782937817117),(1575,1058471271455735950),(1576,130305752514731),(1577,544998783004925981),(1578,16175112368),(1579,74960485050441682538389526),(1580,7084252339176946802713),(1581,9150666051479267508390),(1582,8707921672960638042284),(1583,1302574),(1584,1080993118353195178),(1585,4501415426636164587551),(1586,1116991675178483832),(1587,1058472370631721099),(1588,1121529364297343187),(1590,9150675030637351862389),(1591,124806650757288),(1592,1026919682631073959),(1593,134706416476340),(1594,1090003059340124272),(1595,136347294523446),(1596,66496823744058005491163275),(1597,1099011914909573335),(1598,133605361377415),(1599,990912328102273181),(1600,1531950),(1601,8855473107551103574127),(1602,12885901422),(1603,9150296692529155244062),(1604,599235518769451343822939488281),(1605,72541378640764859150745625),(1606,1094501713648107550),(1607,1040418382992457758),(1608,127004197216286),(1609,1089973374606598168),(1610,1085496717980688557),(1611,522480785270726711),(1612,4722659242686095269905),(1613,4501550552768135569437),(1614,66499000662499239999717418),(1615,1053941280395296874),(1617,128658296397871),(1618,981870484633411611),(1619,9187564043226314031272),(1620,4058499894839288782865),(1621,517946946456313882),(1622,105559626580000),(1623,4243161012903638130719),(1625,1040451924875460755),(1626,9187564045425672847533),(1627,1008905284121591904),(1628,544755279439118145865691332752),(1630,810742502202146832),(1631,1035926881885814886),(1632,1117019159478525991),(1633,123709823656093),(1634,391843957598109727),(1635,391843407506751519),(1636,968389380619190406),(1637,4722659249834464370713),(1638,968367938397724810),(1639,136905372786872),(1640,2040037),(1641,133053390258286),(1642,720663361889681553),(1645,132506923409578),(1646,16712106185),(1647,56825306493165181198278795),(1648,4464621008333423632416),(1649,129207382007955),(1650,15369650290),(1651,32989308665882),(1652,1116971876787626000),(1654,1121530463808970936),(1655,1053965465556934752),(1656,508942495980576800),(1657,981863890114289680),(1658,1080949679992610877),(1660,8855419025868774957083),(1661,136905506693301),(1662,35738087784480),(1663,62128917274656),(1665,16712007737),(1666,302090919454090619203161899030),(1667,1058466323049455763),(1668,2474738731405440922702194254536730),(1670,711631420401696798),(1671,981902372550991895),(1672,544988887333396512),(1673,8928881736945209753714),(1674,1103507265045233832),(1675,1094506666081501295),(1676,131953878589552),(1677,8892398123095138623535),(1678,837719562094108699),(1679,66196547657538609962229900),(1680,4722659247085215539225),(1681,1026944420635943057),(1682,4464503914743111925791),(1683,8965554519018838646815),(1684,136905506594969),(1685,131957099815024),(1687,8154420235271450837128),(1688,131956026073200),(1690,9150395803062139101241),(1691,66498779238544706291048588),(1692,1080962878159519856),(1693,544999333096521784),(1694,70728027219221609805037674),(1695,1099011914909302969),(1696,8670996659617572389034),(1699,864778000343506977),(1700,864793391291850816),(1701,6862891410292029530143),(1704,614090803521065507914061922360),(1705,8892353066758370107560),(1706,1117021362931589240),(1707,1053944577990287390),(1708,1089973375009251358),(1709,6161933180681942270087),(1710,74962256293718159831400582),(1711,981883686357368922),(1712,15704998011),(1713,128655343706166),(1715,128653464657950),(1716,129207985717422),(1717,837768498281513083),(1718,16241868923),(1719,119856432111632),(1720,1008893188419747873),(1721,53332421107729),(1724,711652310518341665),(1725,981886983549706264),(1726,711654513232846881),(1727,1116978477548707933),(1728,5829855727767865974814),(1729,4722659249833927499793),(1730,57128534099272615930732680),(1731,869295894763380881),(1733,8670987648568281907338),(1734,8043649714780571410522),(1735,1080993116742582442),(1736,9150422816962517073970),(1737,1117024664487215319),(1738,7121285486749087408273),(1739,1040440926806360202),(1740,1058470170803527819),(1741,66498041368780108440174737),(1742,1085496168560468137),(1744,8855139778499065561119),(1745,8670987639219748421766),(1747,7896044216647773003834),(1748,4722659247634904244241),(1749,981886983012835344),(1750,508933149326360590),(1751,1080990366889271354),(1752,8855148809893817745441),(1753,67706967192906584519057504),(1755,38689795484593007452479513),(1756,8855504637700055998634),(1757,8265105217604838694970),(1759,1053968769125048378),(1760,1053968771272532058),(1761,8264843959342521901081),(1762,9150593952648576835612),(1763,1094495670428688586),(1764,1080990369439408224),(1765,1080966173405634672),(1766,9150666047630171045977),(1767,1116994970424639603),(1768,9150593984536695742522),(1769,1053965470590263392),(1770,8590876782),(1771,1117024664419237999),(1774,7084387477404552478753),(1775,8855473063568490938479),(1777,8412701696994047139979),(1778,8043618165941666365563),(1779,55616380669045303061651592),(1780,56825306493165181198278796),(1781,981890284366291008),(1782,8486367051903113371681),(1783,58034269170230913495998497),(1784,1080983769819603056),(1785,136351925100664),(1786,1053968769527701568),(1787,8634112134683976319087),(1788,1117026308049682566),(1789,136355885326521),(1790,864776896872423488),(1791,1053968767246000158),(1792,1035945572442398854),(1793,133605830647955),(1798,1058471271456112794),(1799,73148683042790293212610695),(1803,75264598469620858676224200),(1804,133605092925590),(1805,1094500068877852822),(1811,7859263322892843270280),(1813,127008022544518),(1814,1026944424797200595),(1816,680106769611423799),(1817,833229156942012438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f92118c2310b45 0x33fc3ee4a7d8c8e 0x194c4134a858fd2 0x2b8e6688436958f) (w 0x26e2587c7930385 0x1470049b983be 0x2ece2048420962f 0x21be41f886f1b59)) (q (w 0x2dba5e1c67918c9 0x45c19a84fd0bda 0x126c28b44fd89a2 0x4cc09a86c897af) (w 0x2fee6c1870097ef 0x1ff24f3c9e710c9 0x14f41274bff86ea 0x301624d8d3a849f))) (q (q (w 0x30663eb86510ff9 0x30a6156831f0739 0x1cd43ab816f0de5 0xdd46b04c4d959e) (w 0x19de321867698d7 0x282614c1b11851 0x1a1c28a40a1832e 0x233e2e188ce9943)) (q (w 0x385a5bbccd116ed 0x1a244444cb18756 0x1aa60e086a89113 0x36da65dc0b30921) (w 0xeac45346898d12 0x1876340861c99af 0x13f24ddc76f1375 0x1a2c28b44fd8c9a)))) (q (q (q (w 0x1a1634285168d17 0xe361c1876f0719 0x32c24d7c641135d 0x5ec44443b38766) (w 0x271e66889c69113 0x2502658c0ab1975 0xeb466b49418cf2 0x3260bc80c89977)) (q (w 0x2402343c6871325 0x13a4519843d091e 0x2f9c48e851d186a 0xdf46b3867702d6) (w 0x123e4ab8c6b1ac2 0x212c519843d17f5 0x264c32e8bfa9327 0x264e3e78ccb0e42))) (q (q (w 0x1044c98c491079 0x49c3a2835f06f6 0x3584247866b0ffa 0x18ba247c64312ae) (w 0xb76335848505ba 0x264e18f83190011 0x123e6b08375091d 0x229a5fdc6430f9d)) (q (w 0x2f9c2298c499096 0x312266bc64312ae 0x335c30184c708ea 0x255c321848f17ce) (w 0x300c58785bc9893 0x19c42f48bfe8b7b 0x190c62487011ac2 0xdd46c187fc8bd3))))) (q (q (q (q (w 0x17a410d83470692 0x35843358c490e02 0x35846408643091e 0x17a63218864891f) (w 0x3584247837d1acd 0x2c3e3578c5e891f 0x2ffe40686510fb1 0xd8a4fac9f50ea5)) (q (w 0x145ea4c49888a 0x335e0b18a0f078a 0x123266cc8751531 0x41c19b4ceb8bee) (w 0x33fe2238a1899ef 0x1d1a33cc6790e0d 0x191c3ef4d018cf6 0x132447587329a17))) (q (q (w 0x34b625684cd09ce 0x34ce0268051129d 0x145424e84d10e31 0x37743ef4d438a2e) (w 0x277e30a89de9a8b 0x35366be8dc30e35 0x1f126a7c6450f89 0x5626b2c719018e)) (q (w 0x11e09e8139008e 0xda09cc25702a5 0x95e08080ff0362 0x1fca284c5090ea9) (w 0x288411b4d758c8a 0x35de4ee813c9443 0x362622e82cb0c0d 0x1eca6cfc67d0ebd)))) (q (q (q (w 0x24cc41f88431106 0x2bae57588028f67 0x1ef26d2c9f50ed9 0xc2c43445058a0a) (w 0x1ca26d6c7d10ffe 0xc245644db59546 0x23c438a4ac98e16 0x1da414886e89b6f)) (q (w 0x142628487571b7b 0x1d726e1c0d51bcd 0x36945cb4dd991ca 0x1cb43f94b978eae) (w 0xa145cb472d8fea 0x376e3228826972f 0x1cca6eec0d50169 0x26226f0c35106be))) (q (q (w 0x19143ae4de78c8a 0x11e02381529c03 0x125626484950995 0x13c4388d1717a1) (w 0x23b43798bab13c6 0x1dbc2108423114e 0x117422787ff0ff2 0x93c2d44871891a)) (q (w 0xfe46f1424f8b42 0x1ffc2e187fa97a3 0x1ef432687d29bc7 0x381e3238d449c0b) (w 0xeb61d683ab0675 0x13c430a840f09fd 0x35b466886351466 0x18545ca4e0991d2)))))) (q (q (q (q (q (w 0x382e704853b1ada 0x180c46a80af1435 0x18e420783b508a6 0x382c4748e090a76) (w 0xeb61d68d6d1ac2 0x1cf43fa81870df5 0x191c38941898312 0xff61fe8b4c9c13)) (q (w 0x160405781d90599 0x114c23a863b0c06 0x13c429483b510a2 0x103c1fb88e70a72) (w 0x358447483ad1ada 0xde424145819216 0x2d361918e0890a3 0x5a403a806f1275))) (q (q (w 0x382e08e80f30176 0x3846266866b0a29 0x2d343eb4e139a16 0x6160c58185169b) (w 0x9443bc806f14ad 0x3f40a780d701a6 0x35ac01a8e0b00be 0x64c192831d0de2)) (q (w 0x4741bc87d71c0e 0x5ac0c2873309e2 0x358447483ad1c26 0x160468586470fc6) (w 0x5fc0bc8b4c830b 0x16040c284831c22 0x23a447986471a16 0x93a0c2c6470fc6)))) (q (q (q (w 0x35aa1d6c5291572 0x16060f081db03be 0x1bc25a6c61707c5 0xfdc6b04d6b8c8e) (w 0x191c3994e0b91d2 0x384e30a83b49c23 0x2dc42ae81f50391 0x15bc5a08b0513ba)) (q (w 0x23d25b8c529111e 0x10434382870b56 0x346449d8d6b010a 0xcec45380671a16) (w 0x23a433884210262 0x22aa47acd610b02 0x24ec1de802319b2 0x165458b88f50b02))) (q (q (w 0x132426184531ac2 0x382c0c288e9175a 0x114c2c0833b1ada 0x35b40c28e0b0986) (w 0xcbc6cb43bd91d2 0xef42948b4116e2 0x13242c08d611ada 0x61470588e9175a)) (q (w 0x93e5a6824e830b 0x35ec0c88ac71a89 0x8f435443bd9bd6 0xfe19a8333007e) (w 0x22ae24d8c7d0225 0x321a47ac3770f2d 0x20925b8c76b099a 0x2f9c0a348258176))))) (q (q (q (q (w 0x365e0188a569a8b 0x3212705c2c11545 0x1dbc4914e158b96 0x11bc09d49238706) (w 0x1ec270ec8911c2f 0x1d8c5c28729099a 0x110456747b18eae 0x33b21c5c76f0716)) (q (w 0xc046d286670c12 0x19fc1af87b10716 0x1ca45fa84cd0706 0xe2e6468763170a) (w 0x19ec4cb83750ea9 0x1d5c217876913ca 0x1ca426682f50716 0x10217ac763170a))) (q (q (w 0xdec3ab838b8c62 0x2bbc3aa467f86ea 0x22443ad867f088e 0x2fd42668e170e52) (w 0x1dac5c28a330eba 0x19fe3b4876305ea 0x19fc17a8b7916e1 0xd7c60347b18ec6)) (q (w 0x1db462587550f62 0xbd43b5867f16f2 0x2e143948a330eba 0x12ac3b242f58ec6) (w 0x1da45fa82f50cff 0x170c4de42f5885e 0x1fa42e087e68ed7 0x1ff44f387ce8f63)))) (q (q (q (w 0x40c17680fc932f 0x42c086873285db 0x123a085cca50fba 0x102086caf50576) (w 0x147c32549bd8e1a 0x1c6418487f293cb 0x1efc0bd86ee93cf 0x2bbe68e87c4959f)) (q (w 0x2dc63b481710e8d 0x1cc25fac42f1a01 0x2aa2603c9af0582 0xb1c2474c8d8bce) (w 0x10446014ca597ce 0x387e1d7833a9a3b 0x114c3018b930c71 0x10ac19d894f0c2a))) (q (q (w 0x14a4701494f87ee 0x113c6648ad49727 0x354e6ce8d529993 0x1cf269fcd3f0c71) (w 0x1ea43e341838306 0x1c5c22788008f53 0x1042e581470c82 0x36c4768081009a)) (q (w 0x1dbc1da847f01aa 0x11fe3fd87f9084a 0x1c5e06a80db11d9 0x1212701c5cb1101) (w 0x4ac50d4e218936 0x1f5a711c92508be 0x1c4924e258c8e 0x172c04280409c53))))))) (q (q (q (q (q (q (w 0x1dbc4724e2f8ff6 0x38bc71bc7f31c6b 0x38e60108023178e 0x4c43fa83f7157d) (w 0x30a55fc76f0ff2 0x31fc45081bb08a6 0x1c5428a8185099a 0x126c24e8c851006)) (q (w 0x1fd443687f10a2e 0x1dbc1fb813100f2 0x5c00f80070ff2 0x8c5e38e2f1c52) (w 0x1efa00bce390042 0x2ab2011c44506c6 0x1fe409847f18ede 0x4c403c88c08263))) (q (q (w 0x5e7148e39002e 0x4c6026812111d9 0x2afa436c0171436 0x2fbc27680731182) (w 0x4c4436845f11da 0x2afa098ce23002e 0x4c47118073189a 0x2afe21e8a3290db)) (q (w 0x21b4476845f1435 0x1fc43eb486d802e 0x38943b7827e9c47 0x1f5c1fb88a1099a) (w 0x134476845f0266 0x4c439a886d020e 0x9fe6ba8131802e 0x263440186150675)))) (q (q (q (w 0x1c543fc842f0fea 0x10bc3fa486d8c12 0x51c4368de2931b 0x252c30187bf04fe) (w 0x23b422e876f0e2e 0x23b422e8491002e 0x21b6040827f802e 0x21c6217841d10e1)) (q (w 0x1042e586870ffd 0x38a637987fb10da 0xed4227847f17c9 0x38a466d842b0ff2) (w 0x169c2d588710fea 0x224443800b00a2 0x9fa00bc86d002e 0x329a00bc01700e6))) (q (q (w 0x81e0438c03040e 0x9fe218842f082d 0x1da223fc2171875 0x21b63ff870302f6) (w 0x1a0a438cacf0ea5 0x1a0e3fc86f3025a 0x5ec37286fd0259 0x2eaa341c68302ee)) (q (w 0x38ac1e28acf87f6 0x182c1608b0297cb 0x38a624d8b6c9877 0x356a717c6451585) (w 0x12a45b64d5b8062 0x200c06c87150953 0x1d406b81689c73 0x38f660c81469c77))))) (q (q (q (q (w 0x114c62384f11141 0x38f2623c3ab189e 0x172c5394e3d8ede 0x1c0c03487689c7f) (w 0x217c5eb883a9c83 0x21ec642481d903a 0x390e1f689b297af 0x39163ef8cf1107d)) (q (w 0x391e3b28b9d1059 0x18c12e841502a9 0x9761428c2c80c7 0x1c6220acac70fbd) (w 0x11e436f4ac78c8a 0x37940e687790ca2 0x2b40548a1a88f3 0x1234238833a985b))) (q (q (w 0x5c43a04e4992b2 0x12aa0b8c7f90ec6 0xedc54a47f98c8a 0xae60ec82b8952b) (w 0x316e2ab821518b5 0x85e1ef82170b09 0x1d0a1efc6530e75 0x17042e1874517ca)) (q (w 0xc54314879e9c97 0xb7c12243138626 0xa7a122c6650bb2 0x16b42d88b5d05b2) (w 0x159c113826b048a 0x1cfc576862b040a 0x137c30587370e56 0x1cc2102c6410d02)))) (q (q (q (w 0x9142d8826b860a 0x81425282271646 0x1a0439b872b0e7e 0x9aa102c60b0c82) (w 0x1cac39f873306ae 0xdec6038732844f 0x1cbc3a288a1088a 0x133410285c50b82)) (q (w 0x182c340862e840b 0xddc39a42458e96 0x17142e9872f071e 0x914287862d028e) (w 0x19043408965040a 0x81639e874b0c16 0x15a45ae82db053d 0x1904340862d146e))) (q (q (w 0xd82122c5b10c16 0xc4c16f8227065a 0x1afc35d86b5048a 0x246c4a085b10b5e) (w 0x198c39b872b0e7e 0x392a113c6410c16 0x1cbc3a18a0b01b6 0x1ce411385c50b86)) (q (w 0x371424d84a1094a 0x1444102873d0e96 0x1d2c340873d040a 0x11143b8813a840b) (w 0x179c1f4851f0bde 0x2d4c3a542278e76 0xdec4c88732848b 0x1cbc6c9851f0e62)))))) (q (q (q (q (q (w 0x170c3a185cf0b8a 0x1d0461d822684d7 0x1cc439c860b0c82 0x17043a285cf0e66) (w 0xa7e6dc85a2844f 0x1cbc135837b044d 0x182c10282450b8a 0x19a2102c74b0c82)) (q (w 0x180a113c67d0ba2 0x5a205ccaf30172 0x3502122c11b00de 0x9ae0f2821b16ae) (w 0xb6e504848b12a1 0xb7e38082910ff9 0xed41ea8ceb1659 0x315468e8793068a))) (q (q (w 0x31c463780868627 0xd8610d8338862b 0x151a1c7cbb30769 0xed41f4c44f0c2a) (w 0x9160cb82448943 0xe3e1e28995071d 0x3a252c891089e 0x123226fc36d06de)) (q (w 0x28122a3c3b513be 0x36222b3c48d0a9e 0x159e24685670a9e 0xe22b4c1ad165d) (w 0x286c4db403986f6 0x1e0443145ad97ce 0x23c43e45af97ce 0x149c68989e0811f)))) (q (q (q (w 0xf1450580d501b6 0x21ac24d88231b26 0x154c3b785ae8b63 0x10cc64445af8f72) (w 0x1c940c887b90fa6 0xfca2e8c5531002 0x64450643f38aa6 0x1ee42a9876f1002)) (q (w 0x1c942e887050fa6 0x174e18487d28ba3 0x1ee43b7887f1002 0x20043928705031a) (w 0x1104420462b8aa6 0x219a2e8c62b0ba2 0x643dc85d10d5e 0x1c942e985531002))) (q (q (w 0x1ee22e8c5531002 0x32643a444a7894e 0x1dbc400812d0ba7 0x19d40d987050aa6) (w 0x26dc00c85d110a6 0x6ce3dc84a707e6 0x13b4315ca150e91 0x6cc43389b70032)) (q (w 0xfcc3dc85531002 0x6a431543f3894e 0x174400c83f30a3a 0x154c40081b310ce) (w 0x9c4f041b38f72 0x229c01880791c4e 0x2d444508bad0d92 0x26dc1fb85d110a6))))) (q (q (q (q (w 0x32b442043f397ce 0x13342a981b30032 0x1a121f9c3f3094f 0x158c435852d0b62) (w 0x21042e88853030a 0x154c40081b30032 0x16c64db8be70b9e 0x11cc00e830117f9)) (q (w 0x2fdc45083c9078e 0x278462783b5094e 0x21044298817084e 0x200414285d10366) (w 0x2f9c4db87b90aa6 0x16c41f980930b62 0x1dbc3dc85c5028e 0x174a00ec1610aa6))) (q (q (w 0x1ee4429842b0946 0x154c40080190ede 0x1faa049c01d0e0a 0x643b780931752) (w 0x7438285531002 0x36c50540938f72 0x2eb45b085bb0d92 0x1b8c26685ab0992)) (q (w 0xfdc2a5852d1942 0x24c433896b0b8a 0x6cc00c88410ede 0x154c40082830ba2) (w 0x16bc3dc801d0e0a 0x745f98832803b 0x6cc00c88410ede 0x6601c857b0aa6)))) (q (q (q (w 0x8942d986ab0dad 0x90401d805b0b16 0xbda00ec1410cd2 0x6d428e4039863a) (w 0xf1c04284208077 0x844360405b87ee 0xe0c3b78cca8127 0x10bc678872282c3)) (q (w 0x6ce1be87130e2a 0x1c3a108c5c11555 0x1c9a0d9c37f0366 0x1c7c09d861d0766) (w 0x10bc391871d1c3a 0x28e42e2828519a6 0x5ac1bf81690e1e 0x1dbc21787230366))) (q (q (w 0x1020d9c37d0e2a 0x1714390871f17ca 0x36da112c5c10b86 0xdf40d9812f1af6) (w 0x10bc3918005044a 0x29846bd41b380fe 0x18c438742419926 0x10bc391837f078f)) (q (w 0x6cc43982410e2a 0x147c4fc41b386fa 0x2b6455a84450e22 0x1714112871f0082) (w 0x1c8c64282418b86 0x1c4c6498019085e 0x129e704814687e7 0x1c7c02085291569)))))))) (q (q (q (q (q (q (q (w 0x170c2e282250e42 0x38246db42258b82 0x10bc39183f3044a 0x1eac5b98c8087e7) (w 0x1c54217872309da 0x51a0d9c3f30366 0x1c8c11281b3158e 0xf1a0d9c76f085e)) (q (w 0x1c54217872306f6 0x6cc44e822587e6 0xd7c3c187088367 0x6ce38e87150366) (w 0x227456385950e41 0x6ce0d982250c86 0x25e400c422586ea 0x4ec0c287110766))) (q (q (w 0x14740d1870b0212 0x10bc3a88cc30e12 0x89438981b30e3a 0x272c71980188367) (w 0x2244062844d089e 0x4ec0d986b11416 0x89438987110e3a 0x64120889a8367)) (q (w 0x113422787191af6 0x1c4c38e813b1122 0x10bc3918681044a 0x129a120c1b30e4e) (w 0x6cc3938681044a 0x1c8c120871f0b86 0x12c42f941b3885e 0x182c160891b1956)))) (q (q (q (w 0x10cc39142258c8e 0xdfc38782418b8a 0xf1e5e3801886bf 0xdf47048b8d0e35) (w 0x240c38d8d7906be 0x19f41ba84a686bf 0x9061bb870f0482 0x146a1f9c9a70031)) (q (w 0x1c5438d83790482 0xc8400c424186be 0x129e33e871a8643 0x1db4383817d1085) (w 0x24cc28188428963 0x154e1808af48a97 0x21ba2bdca3f1069 0x16be3d186fb00d2))) (q (q (w 0x79c662820104dd 0x19f4217883c8b63 0x1f7a2d9c67b10c2 0x16cc11185bb8cfa) (w 0x19ec21787e88ba3 0xdd42d982230ba2 0x273465f42238ede 0x174633d87028b67)) (q (w 0x32da2e9c67b0fa1 0x19ec426461d8cfa 0x18be33d87688c57 0x1bea331c67d1075) (w 0x19f441e46758cfa 0x19f633e87c68d03 0x32fa29fc53f1a29 0x31bc5e18a3d1152))))) (q (q (q (q (w 0x88c12f82e3184e 0x1dbc15482af04f2 0x1c443e86788d57 0xde431c82230cda) (w 0xacc154853f0d56 0x1c613c876f055e 0x9e4336887d0ba1 0x10dc3b783790c5e)) (q (w 0xe6c1cb8959056e 0x88c21a8abb0ede 0x16ac5ed407180e2 0x10de663802c8737) (w 0xc8c2538a010cf9 0x367c49882bb0602 0x149a29fc76f06f2 0x19e651e8ced0bf2))) (q (q (w 0xb431c82d30921 0x198c51180c501a2 0xaec12f853f0cf2 0x19f44988abb06ea) (w 0x1dbc169c3791b3e 0x1a421885d08a7f 0x23e233cc42f0c5e 0x2fd4136c26d188a)) (q (w 0x1dbc33681af036e 0x2bd401646ab8c5e 0x235456680b30922 0x18bc355839d0602) (w 0x14fc33c842f0ba6 0x1dbc038837506f2 0xed2038c2bb0446 0x125e4858b85092e)))) (q (q (q (w 0x1a4136c66d04d9 0x125c6808ae30ba2 0xdd421a862f056e 0x1dbc1c8839506f2) (w 0x2bc05980a512a6 0x1dbc1ba8af3059e 0x1c417282bb0446 0xe5633d885a80e3)) (q (w 0x1dbc169842f00e1 0x28f418d852680e3 0x26042c942d38ade 0x19ac00c852111ee) (w 0x7b434082230cda 0x2b5419d44978cfa 0x15042958071123a 0x9e44544071892e))) (q (q (w 0x1c633e822300e2 0xb4c6a9839b0bc9 0x19b4335856f147a 0x1c433142d38ede) (w 0x88c340893105a6 0x62038c42f04be 0x19ec43042d38c0e 0x1744034862e8737)) (q (w 0x14fe1bc8752892f 0x19ac43e8a7b11f1 0x34042e882230cda 0x6dc0d1862f035e) (w 0xdd43b780711576 0x25cc3f446798ede 0x308a340c15b1496 0x1aae0f081db03be)))))) (q (q (q (q (q (w 0xdd41cd867b0d01 0x34043b783790c5e 0x2aec33c86ab165e 0xadc35c467980e2) (w 0x1dbc1918b7b1212 0xb040f185928d03 0x43c19b83390cbe 0x67c34a86930d9e)) (q (w 0x1e5440781ed03d6 0xa1c13e88f904e2 0x174424b887d0502 0xdd41bc862f0cf2) (w 0x1c42e9862b0736 0x1dbc336866b0446 0x303c3198bc880e3 0xd24160839d0032))) (q (q (w 0x1a4c08783370672 0x67c0f281eb156e 0x1dbc336866b04e2 0x67e407879500e2) (w 0x149429483d10729 0xe7436786d1053e 0xaf418080190d2a 0x98417f82fd0582)) (q (w 0x23e43ca819f0436 0x9e4140828704fa 0x189403885870cda 0x174431585d306ea) (w 0x1dbc1bc862f092e 0xc0415b813a833f 0x19ec40789b105f6 0xdd4038825f1ad2)))) (q (q (q (w 0x21f424b826f0c56 0xde431780c7033e 0x17442e9866d0ede 0x78e33d87e8833f) (w 0x1ab4001829504dd 0xbf41868699039e 0xafc15e89b1043a 0x31143ca880f066e)) (q (w 0x19b4335867b06b2 0x424063876f0706 0x97c6b48b2f1a02 0x18bc0cf808b00e2) (w 0x78c2e9862b06f2 0x30ba001c76f06ea 0xc49b408b83ce 0x10bc49b4003885e))) (q (q (w 0x8762668a18833f 0x2cec28f89910031 0x19ac20884090b42 0xed423888908447) (w 0x18e42ba86090446 0xdd41cc856503c6 0xbfa111c42f0ede 0x1c44f7826d04d6)) (q (w 0x4c017426184be 0xedc19b8a090442 0x9f4222848906b2 0x98415d808f0c0e) (w 0x6429483e30c2a 0xb45d7810905f2 0x22c1ba822303c6 0x125c680862f018e))))) (q (q (q (q (w 0x19ac4f7862b0ba2 0x6dc038825f0cda 0x10bc3b781a3035e 0x78a009c19f0006) (w 0xf4429282c106ea 0xb6434a86cf0da2 0xa0413e82ff05fa 0x7b433d826f0f2a)) (q (w 0x125c3178395018e 0x1dbc336862b0ba2 0x189400980710b0e 0x10bc3b781a3036e) (w 0x10bc2e9819f0006 0x4e21784348007 0xdd462e40038006 0x189431f8680805f))) (q (q (w 0x1dbc00181b50026 0xba009cabb0007 0xbe0ee8cfb0a5a 0x29442048e130a59) (w 0xaa41ce824b12ce 0x35a4001802f0c3a 0xdd412f80710c72 0xbe667876f0dda)) (q (w 0x22e30e8ba10769 0x15e401785b70b6a 0xdd46b480030dda 0x2aec038825f0ede) (w 0x1dbc191800316f6 0x224c528808a805f 0x1524138851f0436 0x19d4331806903da)))) (q (q (q (w 0x333c2bc8d9f0cfa 0x2dec2af80130dda 0x19b4191802f0362 0xdd46b483790006) (w 0x4e038825f0ede 0xb0428f8ba505a5 0xbfc2a483010576 0x198c2af81ed05fa)) (q (w 0xaa42db8c030bca 0x1c412f8d690cda 0x367c06383750b76 0x129c3b7867d06f2) (w 0xed2009c0030026 0xbe67d8ba11552 0xc03484330ce9 0xbc009861c8117))) (q (q (w 0x1bb412f80711ad2 0x4e001876f06ea 0x102404589990b4d 0xde46cf866d03da) (w 0x16d4001876f0cfa 0x742017c0710026 0xbc331895d0ade 0x1c412f8013075e)) (q (w 0x24c40018abb0006 0x42c25b40038006 0x1dbc0018be28027 0x62017c1470007) (w 0x24fc642407187ca 0x1ff459e87fe8117 0x1d5c6de860c811f 0x10c462641479b4a))))))) (q (q (q (q (q (q (w 0xc556419f93e6 0x161410a81048347 0xbd432e41b1842e 0x23920f1c43b03a3) (w 0xc2c442218006 0x98632187208447 0x1c52135c64310b1 0x64c008426d86be)) (q (w 0x5ec3fd427d91da 0x39c3a342818dfe 0x3fa143c7691062 0x310405f83dd187e) (w 0x5dc372429583b2 0x5ec38542b78dd2 0x32aa15bc2b7031a 0x186453c42d986a2))) (q (q (w 0xc0c01f430d9672 0x13f201fc2010582 0x5cc5b2439586a2 0x84600182108737) (w 0x37521e8c9290031 0x116400c43e58006 0xb1e1638018886b 0x62164c2c90031)) (q (w 0x186400c443b8c2e 0x125e300801888b3 0x62253c5ff0031 0x14a400c45258c06) (w 0x15962f386208a53 0x149a2c4c8c70031 0x17e400c45278bce 0x16ee2fe80188b27)))) (q (q (q (w 0xb422e8c5f70031 0xc28b42d18bce 0x174e001862c8a2f 0x62227c44f0031) (w 0x115c00c445388a6 0x118e2f3846288af 0x62233c5e708cd 0x117400c445f88be)) (q (w 0x17de2fd801888bb 0x19a22ecc0030bb1 0xc2eb45f98006 0x17ee00186648baf) (w 0x144228ac0030a29 0xc33345118006 0xb562f382d48bfb 0xb3a2ffc5e70c3d))) (q (q (w 0x185400c42cf8bce 0xb2e16580188c03 0x62301c00311c5 0x179c5084607945a) (w 0x14b62f3852c8c1b 0x225230aca650031 0x2acc00c46178006 0x187659c80188c33)) (q (w 0x6230fc5e71649 0x223c00c46218f26 0x166600185988c57 0x62316ca630031) (w 0xc3c7462f95aa 0x18fe2f38b788c67 0x6232fc95d0031 0x179c59446639676))))) (q (q (q (q (w 0x199e2f38b608ccb 0x62334cadb0031 0x1ebc00c466b9692 0xf9e1f380188cdb) (w 0x62146c28d0031 0xc61546758f76 0x19ee4ec80188cf3 0x6233ec9b50031)) (q (w 0xc46943e387c6 0x1a6658280188d03 0x2212355c5e7170d 0x2e3c00c46ad8006) (w 0x1ad62f38b768d63 0x1dca2edc5e70bb5 0xc44d46b98bce 0x1b060018bf08d7f))) (q (q (w 0x62364c5e717b9 0x31f400c46d7987a 0x1b9663d80188dc7 0x31b2374c5e718e9) (w 0x254400c47058bce 0x1c7653080188e1f 0x62392c00316d5 0x296c00c44f589ea)) (q (w 0x2d0400c47278006 0x7c60f880188e57 0x2432161c2c30031 0xc54e472f8006) (w 0x1cfe001887e8e73 0x140a3a0cd170031 0xc6c145038006 0x1dbe0018da88e93)))) (q (q (q (w 0x23423b9c0031aa1 0x179c6b6478f8006 0xece1d980188f27 0x622eac5d50031) (w 0x386c00c479f9bf2 0x1ee62f38d588f5f 0x268a3ddc5e71c1d 0x281400c47d38006)) (q (w 0x20066e380188fd7 0x621dfc3bf0031 0x179c63448239802 0x12be25780189067) (w 0x62420c0031a41 0x33ec00c4853930a 0x219e2f38c7290c7 0x27b2280c0030a01))) (q (q (w 0x2f2400c486b8006 0x21fe0018b6290df 0x6218dc31b0031 0x206400c407780ee) (w 0x1f0e00187c29033 0x350a289c0030a25 0x16f400c48858006 0x223e2f389ca8b7b)) (q (w 0x137244ac9b90031 0x26da26ec0190006 0x179c5f3489b8bce 0x22a62f38a6a913b) (w 0x62456c0031159 0x179c23248c7923a 0x23464ef801888cb 0x1252469caf90031)))))) (q (q (q (q (q (w 0x165400c44958bce 0xeb61d680188b2b 0x3812471cb4d0031 0xc3c048e58bce) (w 0x22ae45580188f03 0x235e00185e711ad 0x6247bc0031bb1 0x253c00c43fd87fa)) (q (w 0x240e6c4801891f3 0x265a485cd270031 0x93c00c490d8006 0x247600189c4849f) (w 0x62494cb930031 0x2e400c41318262 0x24c60018a828173 0x6240ec0031039))) (q (q (w 0xc23645478a8e 0xb6e16d801888db 0x62252c4a50031 0x332400c43e987d2) (w 0x24de70c80189267 0x6200ec0030039 0x34fc00c43138626 0x16b62f385ac9283)) (q (w 0x624a7cc470031 0x5c00c45678ace 0x179c0018d44802f 0x179e53880188007) (w 0x62250c4a10031 0xc3400c49519a52 0xc3667486f28033 0x1fd24a9cabf0cb9)))) (q (q (q (w 0x18242fe495d9c8a 0x1ef410887d092f3 0x209c24d88348423 0x26161a885fa9303) (w 0x1f0a4c8c5c90081 0x30c4417499789a6 0x28c09e81549333 0x1f3c2e087d09347)) (q (w 0x26c645c802e934f 0x26d63a281730ecd 0x17ea4dbc95b005d 0x139c62949b98b56) (w 0x272e0b9853e938b 0x27663a983790f7d 0xc8c04bc0970739 0x5e40bf87110f7e))) (q (q (w 0x1e945b787c493bf 0x51406083b50812 0x299c082857f0c12 0x1cc45d880330c7a) (w 0xde41a4875302e6 0x5ac3e58323073a 0x27b62668514828b 0x27be0bc819113b1)) (q (w 0x1f1c0be819313b1 0x1cc44e587c69403 0x281621886ee9397 0x1d4c39889cb02de) (w 0x11dc07f49cb86f2 0x1f1c0c38a04941b 0x1cc44e587bf0316 0xa740b581049397))))) (q (q (q (q (w 0x1dd214ec9cb0f96 0x1f12502c06f00ea 0x7c3ba4a118442 0x2d3a516c04d0152) (w 0x2bc2924a379a46 0x50c71d87749497 0x5ac23480fd0176 0x1efc51b89cb00ba)) (q (w 0x272c3e5805f1776 0x1f2c5974a37853a 0xdc252dc9cb02d6 0xdf416b8de904a2) (w 0x11a4037811b0132 0x5ac1c18a5b169e 0xa740798a371396 0x264516814e80df))) (q (q (w 0xc6418f8c331762 0x94607989cb02d6 0xa74128806f0f7d 0x1f2c453406f946e) (w 0x5ac03780fd0182 0x13c031406f9396 0x30405d83b50eea 0x272c0b587cb029e)) (q (w 0x28140698b5480c7 0x2ec43df8329169e 0x272c0b581dd00c6 0x281406980fe80c7) (w 0xbac1b687bf169e 0x18c5c480bf1bd2 0x304a031c9cb02d6 0xc042488b1f122a)))) (q (q (q (w 0x2c40578bb1073a 0x2d3c3ba87bf0152 0x1f540318afd009a 0xc401a89cb02d6) (w 0x1bc04680910066 0x1efc03d8b4e80c7 0x2443e38063028a 0x272c3e58d2300de)) (q (w 0x1f2c69189ca80c7 0x2e43008b948123 0x2e657987cb0a4a 0x2e42ed8639074d) (w 0x28426684f11796 0x3c406c846901a6 0x2d3c57e816901ee 0xd245d88aa10f7e))) (q (q (w 0xd44e5816b0f96 0x18c03780330062 0x337c23440b98122 0x5ac57e816901e2) (w 0x18c03780311396 0x3dc04b40638172 0x2440318b4f0f7e 0x25e03780b902d6)) (q (w 0x1ae424889150a21 0x1f1c031875313be 0x53c04b84cd0122 0x3c60b580b91396) (w 0x149454f80af11a9 0x103c1da84750c5a 0x241412b89cb0f96 0x3de0b589cb029e))))))))) (q (q (q (q (q (q (q (q (w 0x3c407b8937114d 0x1efc05c80330062 0x1f2c0488063169e 0x3c604b806f006a) (w 0x3c402f8bbb01fd 0x2d3c3df89cb02d6 0x25e04b809100c6 0x2fc07c8c330739)) (q (w 0xe72078c9cb02d6 0x56402f80951776 0x2d3c3df80f1012e 0x1bc04880b900c6) (w 0x1462031c9cb02d6 0x1be03186ef02d6 0x21c40c98a970f8d 0x18c377806f0f7e))) (q (q (w 0xc041c4892080df 0x1f441ee8291020a 0x64c3e3812d170a 0x5ac3e587bf10e2) (w 0x1bc03186ef1396 0x1f1c0be853e8123 0x272c3e587830dde 0x1be048806f00c6)) (q (w 0x1bc06087cb0275 0x18c3778a011396 0x5d40c689d880c7 0x14745c2843d0dde) (w 0x1c444e5816b0f96 0x27bc3e3406f80c6 0x1be031871100de 0x330a048c7cb0ad1)))) (q (q (q (w 0x1dbc64040958f06 0x2e63e58782812f 0x3c60628a0b00d5 0x1efc3e882910fa5) (w 0x1bbc0378cc3085e 0x1ef205cc0b90122 0x1e8207bc3750d7e 0x2d6466741459736)) (q (w 0xd4460a8934831b 0xd443de42518ce2 0x1efc148838d06f6 0x24445d86ef035e) (w 0x10bc3e885c50f42 0x95e03787cb07ca 0x14a41f186010275 0x1f2c2e189a70f9a))) (q (q (w 0x24d214ec7d104ae 0x244377829100de 0x24466187be8123 0x13b435f87c48123) (w 0x1ef43e8829d0122 0xb5e0c2802e8123 0x22ea048c42f0121 0x2e63e580b90352)) (q (w 0xa7401740918122 0x353a14ec0b9085e 0x31fc3e242eb89da 0xa741758645154e) (w 0x195401740918122 0x1f7c2828c04853b 0x41c65542eb8fda 0xdc630485d28653))))) (q (q (q (q (w 0x36aa1c4cca3005d 0xe9e6f584150326 0x1f7a234c5cb005d 0x14663eb87330316) (w 0x75c601829b194d 0x14fe1ea8b2a8537 0xba32ac30b140d 0xdfc4c846b99b7e)) (q (w 0x3fc5468d2e8f07 0xc408247a188ee 0xc7c00648719326 0x5f400849218632) (w 0x264464249cb91de 0x277e1a5883e93b3 0x23724f7c991005d 0x37445f4a018b8a))) (q (q (w 0x60e0c88182917f 0x9b40c18c590fe9 0x28166be875e8307 0x28b639d8173104d) (w 0x1d0a51bc64d0695 0x296e41d87fb0316 0x21413b8c510841 0xfcc055871c94c3)) (q (w 0xed233dc67b14c7 0x10d430a8a3b051a 0x1b92532c7cb0a56 0x206633d83f31032) (w 0xefc3ba8af114c9 0xb2c21a8a3b0dc6 0xb2e3e5867b07e6 0x19ec09a86e30d61)))) (q (q (q (w 0xfcc31682ca87e7 0x2a438e42cb9032 0x131c02a86e30eea 0x1d4a1f9c4351002) (w 0x30b43ba812f0c06 0x28cc29587c71436 0x1f2c037828d1122 0xfcc26682cb086a)) (q (w 0x1662165c71d0dc6 0xc7457f43f38c16 0x1ac60c98a548b33 0x20663f48c170e8d) (w 0x1cfa42ec85d0df5 0x1c6c3e386fb0612 0x279c5034a658fea 0x29c6359884294d7))) (q (q (w 0x29e62e082271079 0x200a53dc55f0ba5 0x279c17e408f811e 0x4bc3bc4a838f8a) (w 0x378451a4a978256 0x2a762e3802e946b 0x213a54fc3491679 0x3152550c5c3085e)) (q (w 0x11043414aa784f2 0x77c0ed8b3702e2 0x2c3417e417183c2 0x76c5cf8cd11a6a) (w 0x2aa63e581df03c2 0x256618089591a69 0x2aae0ef81db03c2 0x275a415c6451055)))))) (q (q (q (q (q (w 0x76c5cf8aa702e2 0x215c3e581df03c2 0x233c4ca417199a2 0x2aa41db8171109e) (w 0x2e7c5558cc51036 0x215c0ef81e103b6 0x5c60ad87cb19a2 0x32aa40dc82b005d)) (q (w 0x155c423482b822e 0x206c29d85391542 0xa20b8c17103ca 0x14ec550884706fe) (w 0x1d8c40d81db0a72 0xdfc3b1417182e2 0x1704327884a8ec7 0x10bc1d88539109e))) (q (q (w 0xcfc2d1417182e2 0x231c425853d0a72 0xec632085810c86 0x32fa0b8c171005e) (w 0x14e4020802908d2 0x77c0f081db0a76 0x1ac437e45818762 0x76c5cf8279054a)) (q (w 0x5c441c81df03c2 0x76c5cf895918aa 0x3392152c1df03c2 0x1ac60f088c715ce) (w 0x1a2a152c2a50b01 0x68c3f146fd8936 0x76c0ef8cbf0b86 0x206e152884f03c2)))) (q (q (q (w 0x104423c5c50345 0x215e3f182a5109e 0x1a7417f80d10ec5 0x215c3e582c1132a) (w 0x14ec29c855703ca 0x7840ef81db0fc6 0x14ee358881b0a82 0x212c59b85c11639)) (q (w 0x14f429c823106fe 0x77c0f081db173e 0x213c1d881711072 0x2e7a0b8c53b054a) (w 0x77c0f081db0c62 0xa9442781710082 0x5c62c083770762 0x1cc0edcdef11dd))) (q (q (w 0xa142eb41df9182 0x8c60b8833a83c3 0xa960b581511899 0x172c65183fb0d89) (w 0x22a453b84a48763 0x33bc41d45398a82 0x14f61c480408a77 0xed22abc8df0909)) (q (w 0x2ecc2938a7708a6 0x5c400f855d13c2 0x13402282a48b03 0x12c02a8150854b) (w 0x209c63187de8baf 0x1ac60d485d68d3b 0x1ffa3b1c1a518f1 0x287c1c647cb82fe))))) (q (q (q (q (w 0x313c4c886de8fc7 0x278421788b89037 0x114a41cc01f004e 0x278409d884b8006) (w 0x3a441c801f004e 0x942c08171015a 0x20e605680e9004e 0x9c00f89e10005)) (q (w 0x1cc2427c0ad01d2 0x3d450381390a02 0x23546df80390602 0xdec4e386391bea) (w 0x18d42f1827706ee 0x213c6ff8ca30082 0x278401280c50886 0x108425e84c11072))) (q (q (w 0x9c00f8bb301c6 0x11cc1d5860d01d2 0x26c201cc0ad08c6 0x278444e80390866) (w 0x2b40748027003e 0x4e66b0802e8073 0xba427cd67005d 0x22a645c88578c86)) (q (w 0x1c0442c828b10c1 0x213c145c8a90f9e 0x358242cc8b90082 0x22e442c802f06f6) (w 0x114c45388598676 0x7c01389e10072 0xe60b880ad01d2 0x2162454c8b90271)))) (q (q (q (w 0x7c01389e108a6 0x21660b880ad01d2 0xbc6fa89351b7d 0x2ef411c827704f2) (w 0x14be2978a608473 0x231e51a8de10fad 0x941bd852f0471 0x25ac4ec801f004e)) (q (w 0x278442c8463113a 0x2b4074801f004e 0x8e641c88c10072 0x118e4328e211079) (w 0xb422280c50472 0x20e400f802713c2 0x8e601c80ad01d2 0x14be1ba8d55005d))) (q (q (w 0x21661ba8dd3005d 0x171c29784850936 0x11140628463103a 0x9c41c89e1005a) (w 0xe405680e9003e 0xdd409c40398472 0x2ee4060833b1172 0x8e401c816b1ae2)) (q (w 0x2ecc41c800501c6 0x278421084bd0982 0x2b4074801f004e 0x22e4425403982e2) (w 0x278401c8433114e 0x2b4074801f004e 0x2ee46b8403982e2 0x942c080388473))))))) (q (q (q (q (q (q (w 0xe605680e9004e 0x14be1d7846f1771 0x176240ecd2b005d 0xb0c47b48398b56) (w 0x1046f38ca89097 0xf1c4748d6f06f6 0x23a2467c027004a 0x233c20b804106f6)) (q (w 0xffc425802f0076 0x7c0028421075e 0x119c23080e9004e 0x38c01c80ad1796) (w 0x20c42e1882c919f 0x26566d78c6312b3 0x233c338887b06f6 0xf1c1f084451096))) (q (q (w 0xebc00f842107fe 0x119c012800508c2 0x2b407480270072 0x11841d783ab0886) (w 0x1aca221c0ad0072 0x1ace24285150936 0x25042f1859f04ed 0xf8434e86b30c6a)) (q (w 0xdec1bb84211182 0x7c0138025018a 0x2e9419183809097 0x1acc34e48cf82e2) (w 0x8e60b582388d67 0x4f411c88cf0d65 0x11cc1d7802d088a 0x10bc21083e108c2)))) (q (q (q (w 0x11a44a248cf9796 0x172c25d882c938f 0x271c5dc8107005e 0xebc5d2837501ea) (w 0x10841f0804108e6 0x2f2c217884b119e 0x1114016846108e2 0x110c2338025078e)) (q (w 0x14013801f0072 0x31405680e301d2 0x344441d44bb82e2 0x14524ebc82d10be) (w 0x275a4ecc6fb19e6 0xdd44604a3588d2 0x10446784bb146a 0xb422280c51096))) (q (q (w 0x10bc00f800501c6 0xf1c23084710886 0x9c01c8467004a 0x1cb225dc0ad01d2) (w 0x379c654828306ea 0x23a46b7837b0082 0x941e384bb0ce2 0x10bc23380e9004e)) (q (w 0x12ee05680390886 0x7c01380050c09 0x1cb671f80408c0b 0xdec09e82390a29) (w 0x1d7c608875d0e5a 0x18141e384bb0eca 0x940028443085e 0x119c5e580e9004e))))) (q (q (q (q (w 0xe42308473075e 0x388442f4239815a 0x20d471088268887 0x20ec3fc883e8977) (w 0x170c2214605904e 0xb406284bb14e6 0x110c6e684848887 0x270c01680c50c0a)) (q (w 0x111421083ff078e 0x7c0138025000a 0x11c41d783ab08ce 0x2f2c32e843308c2) (w 0x3a407180390472 0x113c4534039815a 0xba071c1710072 0x259c1a3823991d2))) (q (q (w 0x20c44c4899a8887 0x2ada25dc75d0df2 0x1816033826f0bb2 0x9e420b89210431) (w 0xf6c221800d0c0a 0x7ec2d58411076a 0x169c2dd87410082 0x8c4040804d009e)) (q (w 0x113c3cf83fb13c6 0x14a4504421982e2 0x2a642d343db97ca 0x22444383fb07ba) (w 0x2043cf444382e2 0x110c10c45bb815a 0x38c22780ad0b76 0xe424580db07b6)))) (q (q (q (w 0x105c52a80168433 0x297418083231182 0x169c2e88411076a 0x221c1fd89e30462) (w 0xf6c22780410112 0x13e42d4401782e2 0x110e0e688ef0f0e 0x86400b80810392)) (q (w 0x38c24580ad088a 0x363a00bc03901b6 0x7541fd8231009e 0x113c056801703ba) (w 0x10200bc03901b6 0x1afc3bc837b0d0e 0x1b2c6ef85a30b56 0x73447787870022))) (q (q (w 0x10841fd833b0392 0x2b406d83db002e 0x38c01c844f0916 0x204425d401782e2) (w 0x10428d88f70b5e 0x941e380e310f6 0x384227848b0676 0x5c401c80ad002e)) (q (w 0x38c1bd823881c7 0x19c44ca82c28433 0xf84071837b0432 0x7c1e384210676) (w 0x113c00b80e1004a 0xe424580ad088a 0x180c34e401782e2 0x1c2c5db875481c7)))))) (q (q (q (q (q (w 0x259407187570ea6 0x4f41bb81bd1772 0x226c22280c506f6 0xf8407080050a36) (w 0x304428a413d815a 0xc0444741bd8ebe 0x1f143ee8bcf140e 0x31434e85171022)) (q (w 0x122c00f842107c2 0x2b4070851b037a 0x86622280391136 0x1be43f989e70e7d) (w 0x204453243db8f8a 0x10410c837507b6 0x146c00f8421027a 0x11cc1d780ad01c2))) (q (q (w 0x122c00b861f08de 0x204448c413d8072 0x8660b88301174a 0x29521edc8110fe9) (w 0x8661ed82830432 0xdd41bd804113b2 0x5421edc61f075e 0x25940094151834e)) (q (w 0x145450c87de8027 0x1f7c25989768977 0x134444d87c70d3a 0x69c02383490976) (w 0x11144ec82190026 0x1b5447740139136 0xf6c0098041159e 0x187c2378473075e)))) (q (q (q (w 0x28244b888348027 0xbc2e5882d068a 0x4c3c38acf0082 0x4e44d8465088a) (w 0x25aa10ccddf005d 0x4e0de861f0026 0x1084026804502a1 0x272c35e415187f6)) (q (w 0x23046b8815107b7 0x2b409e80db0026 0x5c30f846f08e6 0x16a2009c0390916) (w 0x3334221413d957a 0xe4056844501b6 0x110e43d802e82a3 0x36bc2e18c631061))) (q (q (w 0xdec2214465805e 0x119644d84650967 0x119441688111075 0x10841f080130866) (w 0x3840de848b003e 0xe400b80ad02a2 0xdec2854465888a 0x204441f869d0977)) (q (w 0xa745f644f99136 0x29ac3ee429d8bde 0x1714020837b06ee 0x13e43e28831053a) (w 0x283c2ad851f0abe 0x111406281bd08ca 0x10cc3db80171136 0x7c21083e10026))))) (q (q (q (q (w 0x122c056815101c2 0x5e438941bd8072 0x2804539429d8eaa 0x11963cb882b0ed2) (w 0x13e63ae81790e31 0xcb42328349008d 0x119627c8d7d02d6 0xa741b38b9902a5)) (q (w 0x226c6be84f908ca 0xf843cb816b08e6 0x384219801f0842 0x2b4237801302a2) (w 0x122c30f81bd00de 0xd9e2228039002e 0x11c3ef83491055 0x209c41f8d4d0976))) (q (q (w 0x54421983670ebe 0x2b40de816b00de 0x187c23784731136 0x4c01c848b002e) (w 0xe424580131746 0x7dc0eb89688027 0x34cc29685a714ee 0xfdc1978acf009e)) (q (w 0x16a200bc17113c2 0xcec00b81c9039a 0x11344f083f7003e 0x122c0568013086a) (w 0x26c2009c1710072 0x5e44e87b7141e 0xcec00984350a4e 0x5460b88039089a)))) (q (q (q (w 0xcec0a88bab136d 0x10d444e844d0916 0x5460b880130072 0x149c0a883f9002d) (w 0x5e01c84350026 0x5a0a8cdf7005d 0x5c401c844d0676 0x255c6ff802e802f)) (q (w 0xe3a0dec013002e 0x15043db8c3914ee 0xe3e49f802e86cf 0x5c4ab844f0676) (w 0x11960b880390026 0x255c49f83771909 0x1d546d28a068977 0x12ec58d837b11ba))) (q (q (w 0x283c012816304be 0x1d4c0de84650a4e 0x5c0098039018a 0x20d432a87f2837b) (w 0x182c2e9446598c6 0x11943f685050977 0x1f1463187bc88cb 0xdec1f0837708ca)) (q (w 0x58c58d855f1756 0x119629389570aaa 0x1ae46318dc11491 0x2eac1f083770b77) (w 0x11940fd837b0bdf 0x2662232cbd512ae 0x38c5e9802f18c6 0x7ee0b181fa81c7)))))))) (q (q (q (q (q (q (q (w 0x27ca302c02506f6 0x7ec30280e306ee 0x10841f080550ec6 0x384232896b00e6) (w 0x11140628bd5004a 0x149c05681bd12ae 0x187c23784730026 0x38e00b80390916)) (q (w 0x255c22285ef0a79 0x283c00b848b037a 0x4c293803901c6 0x1de429089f883f7) (w 0x2b7c3ba86df0d8a 0x255c22281fb07fe 0x122c30f83af015a 0xe40718a0f002e))) (q (q (w 0x14f20fdc0130a4e 0x38c50781fb06f6 0xe400b89570a4e 0xdec4ad40e38026) (w 0x4c00b8957005e 0x38c01c844f0462 0x266463187b083f7 0x11145d583e1005e)) (q (w 0x26dc4ab844f0462 0x4c00b895703f6 0x38c2278231037a 0x229a0dec0390916) (w 0x7c45241fb82e2 0x255c24580ad02a2 0x6f41b38013002e 0x4e01c80e3089e)))) (q (q (q (w 0x252c6fb848f005d 0xe4056801f1872 0x5c71688a4802f 0x5c400980390916) (w 0x38e0b88e2c802f 0x7240e6841b0b51 0x54600b80ad003e 0x10bc0568e2b0431)) (q (w 0x4c09d844f1136 0xe4245815113c2 0x1fa20dec171002e 0x2e450387e50956) (w 0x14741bb81b90342 0x102c2178431149e 0x113c44d84710852 0x2e60b8837b0276))) (q (q (w 0x24c19386390b71 0x167c1bb82770572 0x278405c855b141e 0x11c421784310842) (w 0x1ffa049c1710276 0x1da438180b98ede 0xe6413f82198d82 0xae621784310602)) (q (w 0x10c413f81a10431 0xd2c1434219885e 0xae431c82191986 0x157c44d842f0a3a) (w 0x24c02084430ab6 0x11c444d81bd01b6 0x4ec217840b089e 0x5444f084210852))))) (q (q (q (q (w 0x111406287b7002e 0x5c400980390916 0x5c470b803a802f 0x1da45cb87568127) (w 0x1c0c6d680b882a3 0x5ac0a8802f0b8a 0x113c237889b0a3a 0x10c409d842f089a)) (q (w 0x38404981710082 0x4c0568017000a 0x3d428e40938072 0x1134227846f111e) (w 0x4c01c80930276 0x2b400b800501c2 0x1ac4210409382e2 0x16ea05cc2a5189a))) (q (q (w 0x18e46c9814706f6 0x149c05c851d01ea 0x113c23984710076 0x10c409d842f0816) (w 0x38c1f089570852 0x3840498acf1756 0x122c0098017000a 0x5c405684450072)) (q (w 0x4ec2378a390027 0x11c44e1401782e2 0xe605684610756 0x10cc0c7885d0a2d) (w 0x2e6219818e8127 0x1212070c9310081 0x3d622280c51166 0x165a0a3c4bd1795)))) (q (q (q (w 0x20fc1188453140e 0x1f1c00980c5161e 0x10cc07041bd802e 0xffc1e3803906fe) (w 0x6f42338461075e 0x25d4012802701ea 0x4c056847d01ca 0x1c6c3e387f50612)) (q (w 0x2a7441d4039802e 0xdfc50440e1907a 0x113c29380e101eb 0x255c587883f0462) (w 0x122c45f83f907f6 0xc2401c802d01be 0x4c3e387f50e36 0x155c0164039802e))) (q (q (w 0x38600b8445018a 0x2f3c26981571799 0x15dc28b85150692 0x11341ff80550096) (w 0xcec212847308de 0xba025c0e102e2 0xd141bf80410762 0x2b406f833b08e2)) (q (w 0x5c401c804b0026 0x15639f8c5e8097 0x4c025802d0126 0x123a025c039002e) (w 0x12e062804b1382 0x4c21980550ddd 0x2ecc5d2404b8096 0x2b40728083004e)))))) (q (q (q (q (q (w 0x18e202ac1710026 0x68402a848b1c92 0x29ca025c04b0602 0x11c471c83451bea) (w 0x2a3c1fc82310fe6 0x15602580130072 0x1efc02a84030059 0xe4222804b0e2a)) (q (w 0xe4442802c8097 0x1b1202ac04b07ee 0x27dc715837f0e5a 0xfdc1fd805501be) (w 0xe400980ad0096 0xdfc4de87748097 0x2b43658a8f10e6 0x2a0a02ac01301be))) (q (q (w 0x1fea049c0c514e6 0x7b455b871f0e1a 0x29cc3e240938126 0x4c45c8c5f0126) (w 0x29743e98e388127 0x1040fb84170412 0x113c25288a706fe 0x14e42c885270ba2)) (q (w 0x1fc06f80930a82 0xfec0b8801300aa 0x12c01c805507f2 0x942c08a4480ab) (w 0x2b40728975004e 0x1a043fe409380aa 0x207451787cf0e42 0x22e422988a7082e)))) (q (q (q (w 0x22744a340e182e2 0xe462f88b901c2 0xffc02580930026 0x1182025c05512ea) (w 0x2212049c3af07d6 0xb4049804b07ee 0xde4056803900aa 0x75425740398026)) (q (w 0xfec23381d301da 0x36406b80ad07ee 0x12e0b880130072 0x20bc3a2899710c9) (w 0x22dc64289631322 0x14ac1a289b680ab 0x175c45b80551282 0xde41be837f02be))) (q (q (w 0x11841ff847308e2 0x51c016801708ce 0x4c01c80d90126 0x27ba02ac04b015a) (w 0xdfc4a586df091e 0x35c025805507f2 0xe600980ad0072 0x4c0b281670f11)) (q (w 0x11e4017404b82e2 0x122c244802c80ab 0x24e22280c5076e 0x76401485dd0725) (w 0x8cc3178d99059a 0x1cac29486630392 0x24c0b3842081c3 0x15201cc0130072))))) (q (q (q (q (w 0x1042e581c906fa 0x15600980ad06fe 0x3960e6846709e9 0x11e4072881b005d) (w 0x58c1be816502ce 0x4c1bf80550d8a 0x2b40e481cd1296 0x14a41ff405582e2)) (q (w 0x2b42c0855d08ce 0x2ecc21080df0f6e 0x4c02a8083004e 0xef4219844281cb) (w 0xdfc1bc837d031e 0x237a0afc52b13c2 0x35c06f801707c6 0x31424284710026))) (q (q (w 0x1184233802d088a 0xffc056801301be 0xdf4651813881bf 0x1304627837f0082) (w 0x2ecc072815f01be 0x20c01380d70842 0xe400b801300aa 0x11cc2eb405582e2)) (q (w 0x60c21688a70816 0x122c2108379031e 0xe40b5801712ea 0x5c4009805500fe) (w 0x358421989b681bf 0xde41be837f0312 0x5ac21083fb0bae 0x2f2c239809300fe)))) (q (q (q (w 0x15400b80ad08c2 0xe400980df01b2 0x4c1fc804a8027 0x1cbc3ab401380aa) (w 0xfe409284ca802f 0x12e009848c8073 0x20ec4168d730dfd 0x7b407b40558eca)) (q (w 0x1542e5854d1312 0xdd402087eb0a3e 0x235c2e580548127 0x10404a84330126) (w 0x5c41db88910072 0x24e36a87c480ab 0x37e3a9806f0f8e 0x15443d83750471))) (q (q (w 0x4c01c889106ee 0xe600280e90096 0x15a202ac171168d 0x1e4c01740e582e2) (w 0x283c4ff8cbe81ef 0x31c4637806901d2 0x276c0208cbd0012 0xa8c15982a9184e)) (q (w 0x16ca0afc17104f2 0x31c463780e9141e 0xc0406280091776 0x74a0b2c1710632) (w 0x13bc23d416781b6 0x6f638785ff11ae 0x235a10ccbc10b05 0x86409c83c713c2))))))) (q (q (q (w 0x5f430b41bd837a 0x1d9c38088651156 0x26441ff852712c6 0x111c50387dc84ff) (w 0x12ec25842878d66 0x141c3ae4287850e 0x11c06f84cd050e 0x157c13f83c713c2)) (q (w 0x2ecc01682190ab6 0x19c421083e10866 0x157468d858281bf 0x7c11881bd01be) (w 0x59c0748025004e 0x1040b2836f06ea 0x4c217815f06ee 0x69c07983230632))) (q (q (w 0x9e1808039018a 0x37e1d783f10ccd 0x4ea0afc1710769 0x5c430e413b82e2) (w 0x3e0b8800e82cb 0x22006c1710019 0x5c44e8400982e2 0x6f60b8863e82cf)) (w 0x19b210cc17109e1 0x5c43c4427f82e2 0xa8e0b8879a850f 0x152c17111e5))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704416366),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1728663),(11,9150449838553838125086),(12,74962071826278524663537778),(14,166076406500934224100495977100870152306705),(17,7785390738067339870239),(19,4888538615254234703797827417596050),(20,1044962122310992040),(22,1753174),(23,999534),(28,7121154867514808877195),(29,123709823656089),(30,737845512785097024938428432422),(31,166076904860040403977992385416869901115438),(32,1425454),(35,4462669911486872350414054800654482),(36,129207784546506),(37,14430027927),(42,869298643206905995),(45,1058466323385147527),(49,10268098593),(53,117658348617751),(54,136905573802137),(55,442401),(56,118207567519858),(59,69823620530024796818620530),(67,1121528813870399654),(69,8855491103257109938206),(71,74962256307210263055564860),(72,15100780598),(73,981838048704856095),(74,125359426642077),(75,842208868204535825),(78,282270278373146871828672757766),(80,8117283551094550700171),(81,8117414157133615882380),(91,702645114417717281),(92,1085490668384747553),(94,64383048328715367900954771),(97,64078972100324597892792456),(100,34155733482338971839356953),(102,117570471175457090184601610),(111,8670960626972396986483),(112,71032915257499298930147442),(113,123709756727507),(114,15100780689),(115,50033282244637),(118,92918531571846),(119,132506453811412),(120,127004197453847),(122,1040455772025380998),(123,12483190894),(133,8043618172539943247899),(134,8633630217082751082527),(135,117570471193471488694116358),(137,14362820694),(148,8855279415932480438384),(150,1085492869622636697),(152,8670956108524597166144),(156,15704997998),(157,1843412),(158,8670987621623938113618),(159,123616834470152191827386402),(162,3624255518),(163,995413179554685074),(164,6789163015433339699345),(165,1117024664621220021),(166,121508719665298),(168,74962256118040382444666910),(175,14228750536),(176,292766964819157017),(177,1040455773166354566),(178,9150643533480191475826),(179,16174973132),(184,229),(193,1008911880117485601),(194,16711630971),(196,1008911880117420065),(198,9187564043215508561952),(199,1008911879848984609),(207,105563720744993),(208,136352327991353),(209,901179),(216,74962256302711064495333524),(217,123709487775768),(222,1121528813870358643),(225,132505379643537),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,8301935639966459764766),(233,95117554827398),(234,99515601338502),(237,67706930159792552986853409),(239,67706930159792553322397729),(240,4169459615997977174063),(241,8892344040315849678878),(247,10847144907794660253702),(248,9187537021625127215218),(251,95668787273862),(252,126455112851590),(253,1736849),(258,1116978477213294620),(259,9187564045975429071022),(264,131953878458422),(267,136355549880457),(268,121510733349021),(270,995345550931353631),(272,901211),(273,36876333157366297119916058),(274,4464630029826665177143),(275,36876406962359739313782833),(280,1974484),(283,837765199746654346),(284,14631256174),(285,58034047669667897658761280),(288,123155503128600),(289,4501496479333822644269),(290,716158662482206859),(292,1026919682966642856),(295,9187537018878160076914),(296,4280153592885766742048),(298,129206173704365),(299,123705595158582),(301,72544293924472767756083348),(302,508963939007602735),(304,128653062004760),(306,4095429416182511689750),(308,4243021385370123362333),(309,128658296496230),(310,1008911879848075288),(318,58033826439365945212018721),(319,74962256311735308865028210),(320,8486367044206531452959),(323,120410080493710),(325,8855491124146890727455),(326,120410953293938),(329,4243188036150737166358),(330,6789217058629136621712),(333,9187564045975429071021),(334,6862900447730471485473),(335,1080993118353334442),(337,98968060395688),(338,15101305051),(341,8892389092256384262289),(346,123314123386405015691821122),(347,711652313672458273),(353,1080950779638833182),(355,102816485367922),(356,99517816004722),(357,120410952581174),(358,102266662445202),(359,102266662445171),(360,98968060182643),(361,124258908258418),(362,102266595065971),(363,16711630958),(364,517949695235383322),(365,4685796232327918636607165634232434),(366,20439334824658866588895419905951989782),(367,8633940996796946661425),(373,74961665822245421532766266),(374,815239503753166984),(378,1013431425616298014),(380,517946396431867933),(386,123617129618052973334986786),(390,1116998270368292880),(393,9187564043225575850098),(394,75264524642111064458494120),(395,4464621008332886638617),(397,1121523863517569138),(400,4206294548001438785567),(404,698121168188039223),(405,136351858401432),(407,1058471271926030475),(414,34760712756848120325087279),(418,136905574195431),(421,8188207151),(431,1008889883777048600),(432,770182610449481754),(433,391858252256043039),(440,134698295427128),(451,5903674262249538740366),(452,128658296487983),(453,95665699823681),(454,35738154827808),(455,1080992564033568798),(458,4243188036149193433119),(461,6509813789),(467,67707889543628763849252897),(470,9187537021626939244658),(473,1121528264047370354),(479,69823878784448976517693554),(480,118210990121095),(483,1058472919313989746),(488,1062978720179241074),(491,1121514518809747640),(493,67705675727151245697269793),(495,981870488928608284),(497,1121530463406276722),(498,942190),(499,118210990071922),(500,1121514519010951282),(503,8633760840166997958711),(505,544998782669348889),(510,8670956121169920614514),(512,134705946779861),(513,436896998114123801),(514,2312442301262406305528384630046738),(522,1008926175781675104),(523,1080969473349263407),(527,71032730726999372837544074),(529,14429577351),(538,120410953375858),(539,963800560182804511),(541,136905640812658),(545,131956831797370),(548,12470404365078758055954),(549,12470512453668838203410),(551,118211795902578),(553,120410819158130),(555,117112149532786),(556,134704470073458),(558,118211661160562),(559,120410684416114),(561,74962034901198101388345366),(564,8188125231),(566,8188207211),(575,128102769434758),(576,1058472920723079303),(577,102265185591326),(578,48384350765078),(579,48384350666774),(580,47834259308566),(583,15704932475),(586,8080637785666051260531),(587,134155586650226),(588,66499000698567076326113426),(592,75264044954694361174982770),(593,8670996655768476278941),(595,134155586912370),(596,66526963302425),(597,8188207207),(600,9150593953747551846433),(601,131956831903866),(602,549489738181656650),(603,549489738181656602),(604,549489738181591066),(607,7932775558715596824602),(622,6567554350629926445082),(623,8412584596254762442899),(629,6862837375893064040480),(633,1085492869623160989),(634,8338910223695174844530),(635,4543799557155107736773363735101585),(636,8043492068447883051041),(637,770182610516664370),(638,4243188036148857888799),(640,292766415130451997),(641,53332488675360),(642,1116998273186873401),(643,517964540790104138),(644,594269254159224477484390285342),(645,11677941873),(648,6510313560),(649,66194370657973198062354454),(650,6510313504),(651,6510280736),(652,8265006138415385100321),(653,1008893188151312417),(657,194620672491619),(658,134154512908402),(659,15705333875),(660,129208120270962),(661,15705358563),(662,15436898419),(663,527426233476221922196874985610),(664,508942495175229478),(669,1053968771675185248),(671,132506655146185),(675,616563963442885808728456102002),(677,74962256262134682819944480),(681,833213763510747167),(689,8670996659618042036398),(690,134704402956403),(691,8597223188074167689330),(693,13282160193960348811304),(694,508942495980650543),(699,35738154893344),(701,74961444137018329305636886),(702,1085494518957547689),(706,1117024664621220008),(708,842271545871089778),(713,134705409581170),(714,1058466873409724530),(716,75262495293066586417733690),(717,7416298266895443984529),(722,1058470171004756141),(726,115459056689267),(727,594280740356535423657446858783),(728,33248670020594948546748430),(732,136355549880488),(734,75264524655623512339390578),(735,131957301805228),(742,14905473675745592918062),(745,66528238960696),(746,614090803705722153718624354418),(748,62129789829168),(749,134705007009907),(751,132506453704849),(755,121510330515570),(756,136355146326136),(757,9187564046525453263061),(763,134704335839346),(764,67077457805372),(765,67077994807356),(766,67077994676284),(768,136905641074802),(769,53332488224799),(771,986406529451376754),(774,1103499570611110003),(776,15089887047995372142626),(777,13724918087124272185396),(778,1017933926604423282),(779,53332219789343),(780,1013430327111688306),(784,1121528813870293106),(785,136355885252788),(789,1058473471284658290),(790,124259646742642),(791,124259109585010),(792,67077793128495),(793,7718420571),(804,128655343706227),(805,4243192539750297198647),(807,1080993118353580236),(813,4538444028819114754080),(815,9187564045425672831090),(817,1062978720179503218),(818,1040451375120064627),(819,8117553798412569755763),(820,9187537022178641166450),(821,986399381619105906),(823,4464548950739654205471),(825,131952066560058),(826,990912325082046578),(827,8634085138373972074527),(828,436899747497443360),(829,1017933926738903154),(830,1017933926738862194),(831,1035914783902015518),(832,292764215570333721),(833,72846082531392026856136735),(834,544988887131889696),(836,4169256924873861881881),(837,53332220059680),(838,905311496300576916),(839,1035945575596540038),(840,2312442300355490579888528234397714),(841,14315123789751604543522),(842,15089887040847405711394),(843,14499591230488700059682),(844,8855495628300301713522),(845,3187043),(847,3186983),(848,8043645194133748531233),(849,11031603344631304355874),(851,3318099),(852,262473513392659557448776220682),(853,134704403030131),(854,292766414593564689),(855,508942495779250208),(858,136904768725107),(859,80273610948675),(861,14942313105852063088706),(862,711649014735487006),(863,7382720571),(865,3187027),(866,1035908187906162790),(867,925803),(868,648584874647511056),(869,1080944184179867760),(873,277331515939561726010775109666),(874,53332421115935),(875,1117016964482875506),(876,810742502202245148),(877,1116972981198831736),(879,1053922586415644778),(880,53332421574688),(881,120410952753266),(882,1099002568590942322),(883,8043645186437167136801),(884,1080930438875078768),(885,4243165518152532975642),(886,136905372475561),(891,8855419042361449373723),(894,544988887064780832),(898,9150395803062139527283),(902,4169256924873861890073),(903,1017928976990093426),(907,7932964726946336424000),(910,120410952876146),(914,7181131823),(915,6567554351181762887706),(917,1058472919582457970),(919,9150296665039216836638),(924,436899197539835933),(927,292764765259038737),(928,1080988716816547951),(932,292766964282286097),(935,71637378225854510466957447),(936,9187559537977352495319),(945,66496713050082214595928203),(949,8486150854382591680561),(951,292764765259030545),(952,1058469622188777682),(953,74962256289192566078259256),(954,80273610948662),(956,837749804301860922),(958,8634085111984552419361),(959,1022377595532795942),(960,8188157999),(961,10671218795),(963,981864992377716826),(965,8634085138376321482785),(967,614090803520885369427733446712),(969,12483256435),(971,1008911880251703329),(972,12953010289),(975,1116972981198831730),(976,547233880043450850055872970886),(977,1035951066040360999),(978,8412701696994047139994),(980,8264852966545400725554),(981,864778000343957537),(982,127008760782983),(983,1026944424528232562),(984,1080992565912526906),(985,74962256289213461899935840),(986,9150422813659485626426),(988,837756400364838942),(989,71032472414028946530689139),(993,544988887400505376),(996,80274080784430),(997,8855301908088200896543),(1005,50032745603101),(1009,8855220860884947009568),(1016,12885803067),(1024,990912328974811250),(1032,6510305312),(1034,8596727727235715833911),(1035,129207314751630),(1036,72542412068296291466829906),(1038,131957099724910),(1041,1121525513992953970),(1042,56826413324833400894414988),(1045,4243160997508596293663),(1049,1121528813870276723),(1052,130299712094256),(1056,292764215570325529),(1059,7583785007),(1063,128653464551454),(1064,106115355336734),(1065,5050884560279532621497785340199026),(1067,901227),(1068,1053965471059918944),(1073,136902151151730),(1075,134704335847539),(1077,292766415130460189),(1078,8855301933380123099169),(1079,1058473471284396146),(1080,564558994931330432630718079111),(1082,13557637262),(1083,14430126151),(1084,544971292999606304),(1085,131956831797359),(1086,4058499894839557218321),(1087,53332152680473),(1088,4058747620858488348719),(1089,9150621011627119288416),(1092,508942495779119121),(1093,1116976276444995638),(1094,8264979067335235330075),(1096,15503909074),(1097,129207784546474),(1098,9187564043226246914162),(1099,62129588150319),(1100,8486484160886587252763),(1101,14630740083),(1102,15704481907),(1103,544971292731129894),(1104,129207382008018),(1105,14429634695),(1108,131957100691642),(1110,8855139752660340957216),(1111,8855419025868775497821),(1112,8855301932278463569979),(1113,1117015863091470423),(1114,118210788794503),(1115,128657491705979),(1116,131957100691567),(1117,125359426371741),(1118,8634085138375918829601),(1120,1008911880251637793),(1121,80274080784414),(1122,129207784300683),(1123,105565599793213),(1124,136355885252793),(1125,127558852329607),(1126,14430052502),(1128,9187518997333362139250),(1129,1121520566325100658),(1130,102266997989522),(1131,14630674542),(1132,69823804902845401920643094),(1133,136905574195437),(1134,12952387614),(1135,1117015867252736089),(1136,720663361889681547),(1137,1121525514999603314),(1138,102262836715574),(1139,1080993118353596618),(1140,14631256187),(1141,707150362641645626),(1142,864771402066083904),(1143,1008886590141939808),(1144,8188182593),(1146,1008902534402867233),(1147,119857371529246),(1148,9187564045425471873138),(1149,129204025663563),(1150,544971293066715168),(1151,8043645160598039691296),(1152,123709286776896),(1153,1017931725836279922),(1154,121510397894811),(1155,64987585142590368145031302),(1156,15101173920),(1157,4206294548001774329887),(1158,9150639008432972496928),(1159,517946396431925270),(1160,963857192078991494),(1161,1026944423521656977),(1162,1117015867252219958),(1163,9187347831406638301320),(1164,1117015865775882297),(1165,66528171753532),(1166,97311141593120),(1167,127558852731046),(1168,8412584594056007590027),(1169,292766964282294289),(1170,864778549428609088),(1171,8265123235304366096417),(1172,1058472916428152946),(1173,74959267578856266007511130),(1174,4501523518525920698394),(1175,65894353240215193989414934),(1177,8338896712343852466290),(1178,35738087718944),(1179,118211795402866),(1180,75264524651112766155096154),(1181,1080993112984207494),(1182,120960977617035),(1183,1080992564033478686),(1185,1053928081825734717),(1186,69520318880206195565912095),(1187,8188182625),(1188,8855446079355061403737),(1189,98416425255046),(1190,4243142982560129671193),(1191,4766930823712604457665707277082738),(1192,136901345615986),(1193,1026944424796692625),(1194,118211795427475),(1195,15705260155),(1196,1080990369036755034),(1197,131957100232815),(1198,72543814183016161840848928),(1199,136905372278937),(1200,1053965465556877359),(1201,1053965469784858720),(1202,123159933321309),(1203,129206173802669),(1204,16108069036),(1205,131956429463696),(1206,66528171720760),(1207,35737886261277),(1209,481917598876016666),(1211,4501523500931586908186),(1212,134698362437692),(1213,8855446083206707806350),(1214,6494024117452704669832),(1215,508965588342104106),(1216,9150593986729276547159),(1217,544992183451983894),(1218,549502933461901371),(1219,136352328261805),(1221,8855477610053501239440),(1222,132504036835392),(1223,1058466873409265803),(1224,11677851755),(1225,8412584594056007590023),(1228,1080992568060010586),(1230,1116978473857392668),(1231,837748149664858128),(1232,1116979576859156510),(1233,4462669911486872350414054800588938),(1234,9150639008432972570679),(1235,131957099716662),(1236,14429708423),(1237,62129588371516),(1238,70728027169676516144496746),(1239,66528171671602),(1240,131957100691578),(1241,8670987639222433071242),(1242,8633787881006215995425),(1243,131957100232826),(1244,130300316123196),(1245,8855301932278463463456),(1247,1080980472493310064),(1248,98410049232918),(1250,544998783340470301),(1251,69520318880206196908089375),(1252,436884901942657056),(1254,463901551636111382),(1255,56826044448500371395133588),(1257,4501523500381562552346),(1258,869293696008462448),(1259,74961887327307085369761824),(1261,8892199937224012447774),(1262,129207784136843),(1263,1080987064059297839),(1264,129207314727054),(1266,8375339773454902059063),(1268,711654512695975969),(1269,91812912316438),(1270,14831853600),(1271,11677941867),(1272,517946396499173414),(1273,1008911880251736097),(1274,864777997994369054),(1276,4501523521823851372599),(1277,1062978718434410635),(1278,986406529451647123),(1279,463901001410535438),(1280,106110456291358),(1281,544965794837291033),(1282,8264852999535111446558),(1283,517946396499173398),(1284,1040455772025503878),(1285,15503909014),(1286,8154420248466060157078),(1287,127008761372838),(1288,14630633526),(1289,1008926173902381086),(1290,508942495175147549),(1291,7932820613957418115208),(1292,414381199000559647),(1293,129207314825370),(1294,950310105017442335),(1295,1080959577744744497),(1296,6862999541770848927915),(1297,463901001544753174),(1298,4280162589091381600311),(1299,517964540790063178),(1300,8043618172539943665722),(1301,118211594076295),(1302,8265123215508592926751),(1303,7584178224),(1304,127008023068814),(1305,1026944424931451080),(1307,63229502382127),(1309,120410617782426),(1310,9187564044875917443246),(1311,517963990832963606),(1312,986406529518493846),(1313,554663635604321152065554440225),(1315,136904701190297),(1317,1098993768202395762),(1318,118207903088787),(1320,1085496717980573866),(1321,1035907082286850064),(1322,35737886392352),(1323,53199119357155448965939336),(1324,8486186851289478258712),(1325,8486511185786510819361),(1327,891800697821118603),(1329,1017933926738583666),(1331,16712106153),(1332,1080987063321100335),(1334,124807925784691),(1335,35738087735322),(1336,1117015867520909405),(1338,14362001441),(1339,15503794342),(1340,579423642732970909658666991665),(1341,128101225758776),(1342,126456320450662),(1343,4501523518525920698442),(1344,1085497268072095913),(1346,8855419042360442961952),(1347,711654513233231905),(1348,127008023134358),(1349,53332421459994),(1350,900821639964467334),(1352,62128917250080),(1353,132506923581645),(1354,896269657999597593),(1355,8080511661237051899962),(1357,517963990765395997),(1359,851246857744949355),(1361,50031738896413),(1362,5903674262249538699403),(1367,55616491349509745386070151),(1368,549474892626935850),(1370,1040455773166362759),(1371,1080990361922691111),(1372,136904701657257),(1376,123709756686541),(1377,67078330368097),(1378,127008761045127),(1379,119856968982552),(1380,47758178121861162047299614),(1381,95668787273871),(1383,129205905252491),(1384,36876296263881447094837295),(1385,8855446047466539458593),(1387,136904701657289),(1388,14430126215),(1390,4501415417289309044767),(1392,118211594502279),(1394,1058466873409683661),(1396,4501415414540529909791),(1397,9150593972440189042721),(1399,981886976972283931),(1401,103916332540050),(1402,391843957598208031),(1403,9003002017000365203609),(1405,4243142982560129671199),(1407,837768498281513018),(1408,544971292999614496),(1409,4280162600086766542898),(1411,4243016880121228550169),(1412,127558852821031),(1413,118211594150041),(1416,9187523450898834276434),(1417,1103506711463747666),(1418,66524815990816),(1419,126458199761035),(1420,1022384193340588082),(1424,127007150432391),(1427,129207314268231),(1431,1026944420837302417),(1432,136349642924089),(1433,106994436563929452900040754),(1434,127008023060630),(1435,810742502202261534),(1438,544998784414605372),(1439,36574175502952480580689952),(1441,1085496717980950733),(1442,8634058120076220022922),(1445,5839020054),(1450,6789122481387425939603),(1451,127008761258150),(1452,101709188128800),(1453,127008022642823),(1455,63475173277808086433841299),(1458,6509821981),(1459,53332488495136),(1460,7382507579),(1462,66526963761184),(1464,8855148809891133005857),(1465,508942496047685664),(1466,549502932388159548),(1469,136904768495769),(1470,1121528813870399662),(1471,549489736436588576),(1472,117269494144196338226946082),(1473,53332488683552),(1474,1026944424931295389),(1477,8855274888140710928435),(1480,436884902009765920),(1486,3357600187829664874527),(1487,864790096045736000),(1491,4501523517975896342554),(1493,111063963394187),(1494,120960977551507),(1495,14361845782),(1498,436899197539835921),(1503,132506184318992),(1506,7859263336087452590230),(1512,1026941124986773643),(1515,1080990367292440698),(1516,517963990765715478),(1519,127006881923171),(1520,121510666248348),(1521,1581102),(1524,1085496716369961130),(1525,1085496717980590253),(1527,1058466873409249419),(1532,7416460396482029322385),(1533,15704481846),(1534,436884901741330463),(1535,128655343706179),(1540,4501523521824455581746),(1541,1121528813870096557),(1542,990912328639144093),(1545,66528238829624),(1548,1053947878404218944),(1549,517946946456272922),(1550,55616786528941771397922950),(1551,7121294485151041167390),(1552,1058472916629209118),(1554,896308694488260742),(1556,869298093518168209),(1558,129207314342035),(1562,123709756276893),(1563,792727004046802990),(1565,36574249294429077987876919),(1569,4501298320399858393117),(1570,32438948716573),(1572,950307354829053983),(1573,544998782937817117),(1574,864778000343892001),(1575,1058471271455735950),(1579,74960485050441682538389526),(1581,9150666051479267647654),(1582,8707921672960638042284),(1583,1302574),(1584,1080993118353195178),(1585,4501415426636164587551),(1586,1116991675178483832),(1587,1058472370631721099),(1589,15705055355),(1591,124806650757288),(1592,1026919682631073959),(1595,136347294523446),(1600,1531950),(1601,8855473107551103574127),(1602,12885901422),(1603,9150296692529155244062),(1605,72541378640764859150745625),(1606,136905372541043),(1607,1040418382992457758),(1608,127004197216286),(1610,1085496717980688557),(1611,522480785270726711),(1613,4501550552768135569437),(1614,66499000662499239999717418),(1615,1053941280395296874),(1616,62128917282848),(1617,128658296397871),(1618,128655411290235),(1620,4058499894839288782865),(1621,517946946456313882),(1623,4243161012903638130719),(1624,14429872275),(1625,1040451924875460755),(1626,9187564045425672847533),(1627,1008905284121591904),(1628,544755279439118145865691332752),(1629,1646737),(1630,810742502202146832),(1631,1035926881885814886),(1632,1117019159478525991),(1633,123709823656093),(1634,391843957598109727),(1639,136905372786872),(1642,720663361889681553),(1643,127008761372846),(1644,1067478470241108110),(1645,132506923409578),(1646,16712106185),(1648,4464621008333423632416),(1649,129207382007955),(1651,32989308665882),(1656,508942495980576800),(1657,981863890114289680),(1658,1080949679992610877),(1659,698125016478736426),(1660,8855419025868774957083),(1662,35738087784480),(1663,4243165518152532975647),(1665,16712007737),(1666,302090919454090619203161899030),(1667,1058466323049455763),(1668,2474738731405440922702194254536730),(1669,123157785567328),(1670,711631420401696798),(1671,981902372550991895),(1672,544988887333396512),(1676,131953878589552),(1679,66196547657538609962229900),(1681,1026944420635943057),(1682,4464503914743111925791),(1685,131957099815024),(1686,66196141946249930454310970),(1688,131956026073200),(1691,66498779238544706291048588),(1692,1080962878159519856),(1693,544999333096521784),(1694,70728027219221609805037674),(1699,864778000343506977),(1700,864793391291850816),(1701,6862891410292029530143),(1702,8264852999535111446559),(1703,14630740022),(1706,1117021362931589240),(1707,1053944577990287390),(1709,6161933180681942343815),(1710,74962256293718159831400582),(1711,981883686357368922),(1712,15704998011),(1713,128655343706166),(1714,981868287690530839),(1715,128653464657950),(1717,102264246067216),(1719,119856432111632),(1720,1008893188419747873),(1722,119859653337152),(1723,71032730812567764683939986),(1727,1116978477548707933),(1728,5829855727767865974814),(1730,57128534099272615930732680),(1731,869295894763380881),(1733,8670987648568281907338),(1734,8043649714780571410522),(1736,9150422816962517073970),(1737,1117024664487215319),(1738,7121285486749087408273),(1739,435807185773817442327222927495),(1740,1058470170803527819),(1741,66498041368780108440174737),(1742,1085496168560468137),(1744,8855139778499065561119),(1745,8670987639219748421766),(1746,1116998271307816990),(1747,7896044216647773003834),(1750,1117024661869035577),(1751,1080990366889271354),(1752,8855148809893817745441),(1753,67706967192906584519057504),(1754,5829873738865827004446),(1757,8265105217604838694970),(1759,1053968769125048378),(1760,1053968771272532058),(1761,64986551913254707258335368),(1764,1080990369439408224),(1765,1080966173405634672),(1766,9150666047630171045977),(1767,1116994970424639603),(1768,9150593984536695742522),(1769,1053965470590263392),(1771,1117024664419237999),(1773,123159933050976),(1774,64987511238522682488291475),(1775,8855473063568490938479),(1777,1080990367291924544),(1778,8043618165941666365563),(1779,1035947769317416999),(1780,56825306493165181198278796),(1781,981890284366291008),(1782,8486367051903113371681),(1783,58034269170230913495998497),(1784,1080983769819603056),(1785,136351925100664),(1786,1053968769527701568),(1789,136355885326521),(1790,864776896872423488),(1791,1053968767246000158),(1792,119857371635742),(1793,463924642386993199),(1795,8265006138415117197345),(1796,102264782938136),(1797,517963988886544413),(1798,1058471271456112794),(1800,102265051373596),(1802,105561304391727),(1807,16175104205),(1809,105565599416384),(1810,105565599522880),(1811,7859263322892843270280),(1812,66526963752992),(1813,127008022544518),(1815,66527836250203),(1816,680106769611423799),(1818,12885803099),(1819,119859653230656),(1821,5903674260600472608903),(1822,1053947878404112448),(1824,8855148803294063091727),(1825,8670987640871700512906),(1827,569518310358074453935916441632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x348a077c17101dd 0x5c43d242b982e2 0xcee0b885d4864f 0x38321b3c1710f5d) (w 0x5c41df439382e2 0xec60b88a328733 0x177a1dac1711709 0x5c442943bd82e2)) (q (w 0x4b60b8812c877f 0x9221ffc1710945 0x5c4197424982e2 0x102e0b88912865f) (w 0x336220dc17118e1 0x5c44c9446582e2 0x11c60b88b2e88cf 0x387a23cc17117a1))) (q (q (w 0x5c447c447d82e2 0x12960b88c4e8947 0xc52257c1710a8d 0x5c426f431582e2) (w 0x12f60b885628977 0x254a260c171129d 0x5c425044df82e2 0x13c60b887508943)) (q (w 0x13ca00cc1710031 0x5c404a44f382e2 0x14860b888ba812b 0x248229cc17110e1) (w 0x9a43ef417182e2 0x26442e58d0c84d3 0x3445d7453d8082 0x26445684547900a)))) (q (q (q (w 0x2ffc1d283a10082 0x2d2a2abc7d90b0e 0x282a2b1c75901a2 0x155a2b4c8910026) (w 0xba2c0c37506ee 0x15a4402458397fe 0x190c2c08c848b23 0x155a2c0c37b1322)) (q (w 0x16442b1858106fe 0x158e1bf87588aaf 0x54a2c0c5470eb1 0x28622c8c2190242) (w 0xddc3f7459789a2 0x16ce2b485468b3f 0x27e22ddc37b0fb1 0x17461d183a50c9a))) (q (q (w 0xe8e1d183a118c5 0x17562d9837d0eb1 0x55c40387db0e6d 0x294057862d0c2a) (w 0x2a4c36b815f059a 0x31740ee824b049a 0xe841e8853f040e 0xdfc2ea87d90a52)) (q (w 0x16cc3ac8557101a 0x81e20c872a82af 0x1b5c3a78a211412 0xe862db85b50a52) (w 0xe840ec85dd0051 0x1d641bf81570cbe 0x155c40685290b66 0x1f620abc5d10baa))))) (q (q (q (q (w 0x16cc3ac815706fa 0x2284215821882af 0x171c42b453f886a 0xe8e32983a28aaf) (w 0x16ce1bd86470fb1 0x10cc37a817b19f9 0xddc3f7837f0eb2 0x201a2eac37b0fb2)) (q (w 0xe8c2b145d78746 0x177e2e887d88747 0xd862d4810706c1 0x1e9a1b8c55f06e1) (w 0xe7c2ea855f9c06 0x17560ab880b074a 0x17be1d2839f1c05 0x18e22ffc1571016))) (q (q (w 0xdec3d346058c02 0x18040af45ff8bfe 0x182464b86008c3b 0x18f42bc815f0c72) (w 0x1f642ea8301074a 0xc2c2cf45ff8bfe 0x10942ea85ff1026 0x202c1d2839f0abe)) (q (w 0x15a4405415782ae 0x1e9c3ac85470bde 0x14a425e439f86fa 0x203c42387a6874b) (w 0xe7e1cf87d902ae 0xec44048647128d 0x175c3ec828d0b2a 0x202c2e1837b0fb2)))) (q (q (q (w 0xa361cf8157101e 0x160c2afc37b073d 0x203c40585c3051a 0xa361cf856302ae) (w 0xa342c0837f073d 0xa342af85de851b 0x157e2d9839e851b 0xe8e50d83a3100d)) (q (w 0x1d641d1845d0a8d 0x2b1435b892906fe 0xe7c2e88529118a 0xbc2e0880d051a) (w 0x16ec0ab880f0abe 0x13343014157873e 0x55e0ab87c0851b 0x16dc09d86010b71))) (q (q (w 0xba419f82a307a2 0x83425382d30e1e 0xf1c29480070c56 0x208c217827e85d3) (w 0xcfe29483ab0c5e 0xba419f856908c1 0x115c46942e9800e 0x4ec21785b9073f)) (q (w 0x11821d1c20d038e 0xe8c005870f067e 0x282431583c706f6 0xba62b482e90a52) (w 0xba219fc3bb02bd 0x10643314207840e 0x10bc34c42e985d2 0x81c174859d075e)))))) (q (q (q (q (q (w 0x14a40ec80288747 0x10440af44a7859a 0x1a622a3c3a305d2 0xba42ce83a901de) (w 0x3be2a383a3040e 0x122103c61b02bd 0x57a024c64f07ee 0x2eb409b42e987e2)) (q (w 0xfdc30343a38992 0x2f622880bc8a8f 0x1c5437981750ead 0x1b843e34175856e) (w 0x1fd424d88fe88a3 0x158e29486d68abf 0x125a2c0c0ef12ad 0x14a41b8c86f06e2))) (q (q (w 0xbf415d81e5091e 0x2cd40af449785f6 0x117449981648b07 0x129a2cec5290016) (w 0x35720a5c2cd0296 0x8cc0a586d703b2 0x113c2c183a91126 0x167449d85290e1e)) (q (w 0x24dc2c1414b96b6 0x10346cc814a8753 0xea429485b51276 0x15c3318b5b0b3a) (w 0x224c5ad859d0392 0xeb202bc5290752 0x14a41d483f511c6 0x75c510405780ae)))) (q (q (q (w 0x21bc164827303ee 0x1174481856705a6 0x224c5ad80570392 0x2f5a02bc5290752) (w 0x97c221414b84be 0x344505802c83af 0x29521d4c7d1018a 0x23c41d483ad84ca)) (q (w 0x75c1c18dad0fa2 0x65e0cb83868753 0x185a1c3c60b0bf5 0xf2c1e343f58936) (w 0x17e2012cb5b004a 0x101c36943cb99ea 0x1e541e5814116fe 0x1d1c4b7820119ea))) (q (q (w 0x1b2a0a0c3831376 0x502100c133026a 0xe0c4dd83cb048e 0xddc62187fe8283) (w 0x1d1c0958769048f 0x1fa41608dcb0242 0xba1c1c7d10266 0x1c0a1e5c1331a32)) (q (w 0x5cc0b7883f09be 0x101e3a387691b62 0xd6400ec01d066d 0x1fa408384310e06) (w 0x172c33887470266 0x2c445084cd10b6 0x48420383cb1172 0x145441f440d8256))))) (q (q (q (q (w 0x22e445084cd081a 0x4ac05884070796 0x162c19b440d8242 0x149430483590bf6) (w 0x2bc083892910c2 0x1d1c09987e90162 0x129e338840d0242 0x32cc3e88d091041)) (q (w 0x2a408383830082 0x4cc3f4812b0ed2 0xf2c2538671081a 0x5e4276883e8257) (w 0x57a1c1c769080e 0x2ac292847507ce 0x4ac2638a3b0e3a 0xdfc4ad43cb88be))) (q (q (w 0x2da43f443e79436 0x131c4f6883e881b 0x1492253c45f0256 0xd6462282bb12f2) (w 0xd644bc8cdc8acf 0x129c27683b10e8e 0x117c09584c7099a 0xf9a253c1850fd2)) (q (w 0x1ffa1f3c45f0256 0x10343ff458386f2 0x245a1f3c3e706f2 0x5fc38187ff006a) (w 0x1c8c41f80bb02fa 0x101c1c1821909da 0x129c0b583e70ed2 0x103622f812b098e)))) (q (q (q (w 0x41405588c90a49 0xd405d81ab0b36 0x3441c18512806b 0x5f428141ab8ed2) (w 0x6ac39180350e06 0x131c26684ef0432 0x20843b4845f0256 0xd61e58dcd107e)) (q (w 0x20fc01a84070f85 0x117c09584c7099a 0xd61e5882110d2 0x13b43a38d190acd) (w 0xe0e3b487e9099a 0x20fc01a866f0ffd 0x4ac26387690706 0xd643487e908be))) (q (q (w 0x14921c1c7c310d1 0xf9c01a43cb8156 0x286a01ac7d1081a 0x20721f3c12b08be) (w 0xb4c1f3837b0e82 0x2c01a858908be 0xdf43b44035800e 0x1b442b543e782fe)) (q (w 0x286c6e589b0881b 0x129e09580b3006a 0x140e43087250fd1 0x6ac39181a701fd) (w 0x13b456b883f1b9a 0x1da20d5c8210432 0x5fc1c145139b42 0x6ac56b883f0ffe))))))) (q (q (q (q (q (q (w 0x1fa4289821909da 0x1f443b484c7099a 0x36b42bb41ab9042 0xdfc0d543838ffe) (w 0xb3c17185030082 0x252c05282bb094e 0x286c29380070016 0x32c401a80b30256)) (q (w 0x2c58c8d8a814b 0x6ae22280351b96 0x286a253c5030081 0xb0409584a70356) (w 0x216a0d5c0350fd2 0x147c2a281e50ab2 0x4042fa82ff08fe 0x1c0688363076e))) (q (q (w 0x20840538445006a 0x2b41bf876908b6 0x121409d89488203 0x154c08044a79042) (w 0x34422a8445094e 0x116c410837f0ed2 0xbc22a81fb0ce2 0x129e1bd87e88203)) (q (w 0x1fa46e582c10201 0x4061bd87d1006a 0x224252848f136d 0x2cc095800b000e) (w 0x7ea059c37d0202 0x1f42059c0b308aa 0x2cc08081ab8356 0x4061bf81aa8167)))) (q (q (q (w 0x22e456b8219098d 0x281c6d6802f1436 0x1fa450d85270b5a 0x4ac0598035018a) (w 0x144e1848b068a07 0x140c05a80bb0e46 0x1da43f480350ffe 0x4ac05980a50202)) (q (w 0x1d1a052c1ab06ee 0x4043b480a5048e 0x4ac05985ad0582 0x1f440d587e9006a) (w 0x16b450d89b706f6 0xd601a812b0166 0x29618f83191a71 0x2ce4ad80ef10f5))) (q (q (w 0x2d52080c19b19a9 0x20fc0c9873f0602 0x1fa435687470a42 0x287c381804106fa) (w 0x34c1bc87ff0202 0x20fc45785148257 0x4ac0b58195033a 0x37c4017412b806a)) (q (w 0x4ae1bf812a8337 0x24a20cdc0350335 0x66c43d895b1c16 0xdfc3f480351062) (w 0x4643a380070252 0x15a094c7d10256 0x2a54504412b81ba 0x4ac41f88210fa2))))) (q (q (q (q (w 0x21ec4ad874101de 0x1c8c01a800706fe 0x100c3e8419b8252 0x208422381290e46) (w 0x67601a88310336 0x20fc0ccc1990a41 0xdf440c419d833a 0x20842238431107e)) (q (w 0x67401a88310336 0x160c184886a8357 0x19cc3e887030302 0x6ac3a381290e46) (w 0x111458c4129833a 0x21ec5448163033b 0x1fa4160837f0ce2 0x4a406e87d106fa))) (q (q (w 0xbc06ec0070336 0x19cc01a88310ca6 0x58e698802e8253 0x2ca038c0d500e1) (w 0xd440b0419b86ee 0xc2404b41ab8fd2 0x1c0c0d787ff0e46 0x14840d487d1035a)) (q (w 0x1f440d581290ed2 0x6a40d787230ffe 0x25e09487690a42 0x8720d4c1a90a41) (w 0x281c3f441ad888e 0x876293855c835f 0x91e2c685450b99 0x97c123864b094d)))) (q (q (q (w 0x1aec21884210112 0x136c1f083b7079e 0x2e9c51f848909ae 0x2c0038447125a) (w 0xbc3a38831109a 0xd404b8cf91136 0x2260ab81290ed2 0x1fa41bb88b11955)) (q (w 0x1da404b8cf906f6 0x21ea123c0350252 0x22441082470ad2 0x22601a889b005e) (w 0x129a123c87b0c65 0x20c412388311c16 0x38ac01a80970e8e 0x22406888210016))) (q (q (w 0x22600381290ed2 0x1f420a0c5870281 0x181409d42478112 0x15dc1808dad0807) (w 0x33d43ff851d02d6 0x25c28e81b50ffe 0x88c4304489848e 0x5043ff8cf50ce2)) (q (w 0x1ffc3b48cf91062 0x58c2668671033e 0x25c0948489006a 0x1b4300813a8283) (w 0x1c1e587a080db 0x4ec23a84570756 0x12241238141036a 0xdd46f841418862)))))) (q (q (q (q (q (w 0x6d40cd802e836b 0x1f4467a81608337 0x504391819b0ffe 0xd40948769012e) (w 0x13444184097848e 0x34e20a0c83f0c06 0xc8c08288630066 0x1d1c1918d870176)) (q (w 0x5cc3ff87230e06 0x5ac0bf817902fa 0x25c41f80350282 0x5220cdc1290ed2) (w 0x1c0a0a4c1a70176 0x2a407f41b5976a 0xb2417b845909ee 0x6d40a484bb1a72))) (q (q (w 0x1ce43a381a70176 0x25c41f819b1b9a 0x4a43b480351062 0xe7405489ce8293) (w 0x2ec0a4836f01fe 0x373439c8747034e 0x20c404b883f0336 0x5260948769006a)) (q (w 0x6d629284750c45 0x5640a780af0162 0x1b840be870300be 0xc7c18c80a50976) (w 0x1d1c05d81a70292 0x20fc0cd8dcd0e72 0x1da401a8831012e 0x5fc37040a58252)))) (q (q (q (w 0x5e437040b18ffe 0x373405880a50e46 0x1da401a88310336 0x29604b883f0252) (w 0x35439181790da9 0x4a43b488310922 0x29422e8097107e 0x11746ee40a5806a)) (q (w 0x5260ab86ba8163 0x43a066c1570199 0x55c04e410f82ae 0x55e0ab82b4813b) (w 0x66e4ad87410b41 0x132a123c37f0885 0x1b8c10086cb07f2 0x12ca100c035086a))) (q (q (w 0xf9c3ff42b58ad2 0x34c415a42c9907e 0x20436542018402 0xf2e0ad8d4c856b) (w 0xe2085c15b0215 0xf2c50240398016 0xf9e21784f08797 0xa1a22bc4f30a39)) (q (w 0x1a0c626445987f2 0x248c37f44899182 0x14ec146893c894f 0x37fc118842f089a) (w 0xcbc324802f1906 0xddc0cf837b0a5a 0x2041fc8a3100a6 0x9da259c125025e))))) (q (q (q (q (w 0x7740fc85bf0bc2 0x169c2f382cd03b2 0xec4207852b09fe 0x49425988010cf6) (w 0x21d4005800500a6 0x2041fc8a3106f6 0x7e604083f9050e 0x15da259c8b3090d)) (q (w 0xbc4d385c1134a 0x269a047c08f0706 0xc0401787b115f6 0x231c045808f0c72) (w 0x358426184530c1a 0x2c21783b10276 0x2040fc802d10ea 0xddc0cf813507f2))) (q (q (w 0x269a047c125025e 0x41c01787b112ee 0x4d409288c7030a 0x136e22988d089af) (w 0x13ac3df44d789ae 0x111404583630fa2 0x57c0fd840f0986 0x2eac1db887509ae)) (q (w 0x2040fc868f005a 0x4bc0cf83f9000a 0xddc09a8125030a 0x6f441984c28117) (w 0x22c11884db09af 0x2040fc868f1756 0x12ca045c3f9000a 0x2a3407f44b380d6)))) (q (q (q (w 0xb425984731c4e 0x1e8425944738376 0x8c40dd8473127a 0x2eac1db88750866) (w 0x2c07483f90102 0x22c047812f000a 0xddc09281f9005a 0x26942bb87fc8377)) (q (w 0x121c48a8dcd1356 0x26ac3e74473805a 0x11cc00b838301a2 0xe6c3e34017805a) (w 0x11b4231439b8e62 0x35841c1839b01a2 0x130c222838f118e 0x231c0dd8017099a))) (q (q (w 0xedc047808b1ac2 0x7e401683f91756 0x4bc1bb819f026a 0x9542df4017824a) (w 0x29b420882770bc2 0x5c19785a70e56 0xfe4040868f1756 0x5e0fc800500a6)) (q (w 0x1d12045c0d1121d 0x5c143408f8b82 0x1f1a00bc3f90102 0x2192040c7d11942) (w 0x1f3c3fe87e710f2 0x1042d7875e8377 0x1d9c17c874483f3 0xbc4c887cf0fce)))))))) (q (q (q (q (q (q (q (w 0x120c0be8d0a84ab 0xdd4221839b9ad6 0x8c4005800503be 0x1cc28d8d711a3e) (w 0x5ac22c804500fe 0x5ac61a4045802e 0xa9401d4463808a 0x3134259ca8708e7)) (q (w 0x1fc039804508c6 0xa94264404588b2 0x2b2c53b446387f2 0x11e41ee8103063e) (w 0x118c0ef851b1ae2 0x2c00280e9008a 0x116403f8073002e 0x12f41c4404582d6))) (q (q (w 0xdd43c985690a5a 0x104005800503be 0x181c22c807f002e 0x131223cc3f9008a) (w 0x11423c82a501c6 0x328c001404587f2 0x15a4296832f01c7 0x5c02083f90c0e)) (q (w 0x1cc118828a88f3 0x132c264846f08b2 0xa2e00b804107f2 0x5c145841d00ed) (w 0x11e4005849508b2 0x213a03bc3f90992 0x1fc00b80770a7a 0x11e4005849508b2)))) (q (q (q (w 0x27b4264407787f2 0x1161fc80450517 0x1cac022823103f1 0x132424a846f00ee) (w 0x1fc23184790996 0x2c22c8073009e 0xbfa022c01707f2 0x2b0a027c28d0f46)) (q (w 0x13c3af853d0906 0x10cc46d8d711b22 0xb3406281dd12d2 0x1dc42f384910576) (w 0xb2c40084350802 0x169c633852d08ca 0x1041fc800b065e 0x1340928053002e))) (q (q (w 0x13e022812f026a 0x2c5a039c649005d 0x11409a80730cf6 0x1040278ca30a56) (w 0x8443e7404f802e 0x1de6ab802e80e7 0x494219842f1ae1 0x3da108c045025e)) (q (w 0x84420385c5026a 0x5c0208125025e 0x23542924211808a 0x114c49e8475141a) (w 0x2c6b883cb03f6 0x28c44888135024a 0x5ac002812f009a 0x101e027804507f2))))) (q (q (q (q (w 0x67c20384310965 0x844022812f024a 0x1dc45b2875e8423 0x147c23285f5088a) (w 0xb043b3832f0b4e 0x5c02087b90f02 0xfe43a9821100a6 0x1d540928729009a)) (q (w 0x101e0228135025e 0x101c395853d00ed 0x4bc09a8053002e 0x1de1fc8045009e) (w 0x1194118819b005d 0x11402683f9002e 0x1e042b387448337 0x37445c187de880f))) (q (q (w 0x149446a863b080e 0x153c26683b108ea 0x66c229870f127a 0x49400b80410016) (w 0x28c42108875026a 0x1cac03b8211009a 0x13c022805307f2 0x4d4029872b1ac2)) (q (w 0x66e02283f9009e 0x49400b864904a9 0x1140cd812f026a 0x1cf417c87de825f) (w 0x22843b884cd0c06 0x4d40928363088a 0x1dc1088421076e 0x1194518802d0336)))) (q (q (q (w 0xfe409780530b4e 0x1de0278045009a 0x104217834b0fa1 0x38a431a87d484ab) (w 0x1dc47282550f8e 0x169c2a784650802 0x8440cd812f065e 0x13c5188421005a)) (q (w 0x114029804d026a 0x328a00bc3f9002e 0x368a022c041097a 0x5c0e6801719c6) (w 0x5ac484404f975a 0x1de4ee816880a7 0xbea097c2a50a39 0x4d61858c130bda))) (q (q (w 0xba0cdcadd0e31 0xae439142119a92 0x21b40bf8177107e 0x9563ff876916e2) (w 0x2bd40628a0b0225 0x6be3f482c1035e 0x23d217cc3f7009d 0xcbe075850d06fe)) (q (w 0x146c1fcc4330ed1 0x101e02085c501d6 0x14340bc832f06f2 0x116421987fe88b3) (w 0xcbc02085c50322 0x11641bc818e88b3 0x3ac0bc832f080e 0x5f43b440eb8a1a)))))) (q (q (q (q (q (w 0xc7c65e432f8e06 0x29ec2f244078632 0x11663b685b71342 0xc641918397166e) (w 0x26443b3851b0602 0x118e1bc83770a7a 0x336c0548065029d 0x3fc01c82370d7a)) (q (w 0xe7415489db017e 0x146c1ba816b08c6 0x307c1bb89910ece 0x11d4118406586f2) (w 0x2fc17b8cdb1972 0xe7415489db046e 0xe5c22c42f7800a 0xbdc180832308ce))) (q (q (w 0x307c032800705aa 0x26443b3851b02d6 0xddc1bc853d06ea 0xe741a485fa80cb) (w 0xc7c37689a10b56 0x1d9403282af1502 0x146c338816b0a7a 0xddc02085cb06f2)) (q (w 0xe84338838680cb 0x16ac1ce84b10692 0x15cc540831f0c7a 0xdd40b581d9055e) (w 0x264438083790a36 0xddc02085cb0dfe 0xdbc1b68cbc855f 0xaa414a8cbc85ab)))) (q (q (q (w 0xb5428d816b073a 0xb0436485f0852b 0xaa6338851f0a52 0xb44d18cff0c59) (w 0x8bc12686f919e6 0xaa452884bd19ae 0xc8c20384b10462 0x1bc415782d5052a)) (q (w 0x1940be87010dfe 0x146c2e285cb065e 0xde41ba80411322 0x1bc286816b06ee) (w 0x1941bc89e880cb 0x8be2e28c5e80cb 0x8bc381424d8ffe 0x194460824d0326))) (q (q (w 0xdfc46042958a1a 0x3d41098c248553 0x84e29480ff01fa 0xabe1be841f01e9) (w 0x10742ad847f01f9 0x14bc11842d583ee 0xb540ec82cf016a 0x2ec0b48213016b)) (q (w 0xdf400880d30232 0x147c32585288427 0x177458482fe859f 0xb3c38785a10582) (w 0x3140098a7505ab 0xfec37381691462 0x2c00b807f0236 0x2644380818902d6))))) (q (q (q (q (w 0x1bc403785cb0dfe 0xa54154804106fa 0xbde28680651182 0x177407d898718b9) (w 0x15742aa801b0ade 0x1b9c53a82cf0037 0x8c44f088b50182 0x84c04183c901ae)) (q (w 0xdf403786f105ee 0x26442e587010dfe 0x9b40b582a90082 0x1940c488c101d6) (w 0x1fca109c2950a1a 0x228c3dd8a750c96 0x5a2154c7d70106 0x73408c80bb016a))) (q (q (w 0x1bc294851f0552 0x23040b58a5f06fe 0x2d6460837d0312 0x62408c841d02d1) (w 0x2a92154c16b1182 0xf2415488ed124a 0x624460816b016a 0x1de03f8076816b)) (q (w 0x23b408c82af02d1 0x5ac1bf83c900ee 0x8c4060801a80ff 0x1fc07a837f06fa) (w 0x624460816b016a 0xdfc2e580408037 0x1ff205ac7fb00ff 0xb543eb40f58f06)))) (q (q (q (w 0x5c1fd87f306fa 0x23b453a80c50026 0x35c06980d900de 0x64c05a80f50036) (w 0x9b446082950426 0x6e075850d00ca 0x1c3a05ac03301f9 0xb3c47340f58a52)) (q (w 0x20c40608a750142 0x5c1fd81fb01b2 0xdf43f4806f048a 0xac0608d5a8143) (w 0xf2406b803103f6 0x171409480a10d96 0x5ac03d837f0082 0x2841178ad28143))) (q (q (w 0x1434075826d049a 0x28600d84330036 0x1572094c7cb0ed1 0x1a8406d8a7513ca) (w 0x7d403789e10056 0x3ac13683c90062 0xdec3aa8c210a1a 0x6c09485c50082)) (q (w 0xb3c6bb42138142 0x1a8402c8a7500de 0x17400b83fb078a 0x84c35e8acf0466) (w 0x1046a3837b0eaa 0x28421981290b8a 0x2f6439542138036 0x5c1fd80d10d42))))))) (q (q (q (q (q (q (w 0xf146f78a750466 0x8be05083b70792 0x147c1608c0914e9 0xac2ae87d701b6) (w 0xc40fa837b078e 0x2b3c4f08def0d42 0x84c0bf806f045e 0x1434075826d0ce2)) (q (w 0x10cc09485c50082 0x17143e480a10036 0x28400d84330252 0x1f5c0bf87548057) (w 0x8be19281048427 0x280a119cb8b0fa1 0x45c3eb424d8582 0xa5c46042958fe6))) (q (q (w 0xc417642978532 0x246c575429981b6 0xb56060815e8553 0x120a17bcd4b0ea9) (w 0x3ac197c02f06ea 0x3ac017437b82f2 0xdee1bc837a81d7 0xb5a1c3c45b1a0d)) (q (w 0xcb407b439786ea 0xcae1958d868743 0x906286837b0481 0xb8e17782e30a49) (w 0xba177ca3717c5 0x2b1c017437b80ca 0x101e0d9871a878b 0x1042e28433107d)))) (q (q (q (w 0xb8c21a8414883b 0xe7420e83a1005e 0x1f7c1958cb706da 0xfa40fd42e386ea) (w 0xb8c1ba87df0742 0x361c6d942e3883a 0x5ac171432b873a 0x2162171c24106ee)) (q (w 0xfa61bb824112c6 0x342c20fc41d005d 0x11661bb82411b2a 0x116e2e5891f1075) (w 0x21bc231c7a305f9 0x1f7a22dc45b0742 0x854104845b06ea 0xb8c1f484590602))) (q (q (w 0x101c037875f018e 0xddc02083790482 0x118c020421581ca 0x20f46e9878085c7) (w 0xe84171802507d3 0x10441f85c50fbe 0x28dc43144598566 0x1164188c3111086)) (q (w 0x32dc3af80c7107e 0xa9c07283750fbe 0x10410a82b3055a 0x904203837906ee) (w 0xc44037445980de 0xddc020883f080e 0xf1a188c2410fbe 0xfa400c80570916))))) (q (q (q (q (w 0xc441d0886305c6 0xdd43ef845903ee 0x20fc65b80c70b8a 0xab415380e50ebe) (w 0x101c03782150566 0xddc02083790482 0x7de29480288033 0x85628e843d05e9)) (q (w 0x1e62171c957005d 0x14741d8873b0c8a 0x10f40b5821502da 0x90420380190796) (w 0x11046d8416d86f2 0xde400c83cb02da 0x146c04a8a868033 0x1d1a00cc3790032))) (q (q (w 0xdd4378416d840a 0x5bc38386f91896 0x2f8417a83e702da 0xa940b580950a3a) (w 0x5be217816b0a3a 0x235416681d91839 0x36c23b85e706ea 0x14741b3813b01aa)) (q (w 0x10c40b5801902de 0x36c01c80ec82df 0xcc18f8dc30206 0x241a076c16b0032) (w 0x2640b8846700c2 0x30407c80f314ae 0x28c026839d008e 0x13602f81551346)))) (q (q (q (w 0x36341ce83191abe 0x32dc1b7804c81f3 0x3e4268832b0632 0x3b40b5801902de) (w 0x108c52b404d899a 0x3e665b88ef0062 0x1e3a102c42303a5 0x56406083bd18b6)) (q (w 0x38c407e42158602 0x19ec10a808d0286 0x31bc2338aff0836 0xc641918301040a) (w 0x2360928121073a 0x1b7c0138a411365 0x10451b87810d96 0x2bfc33d83770f26))) (q (q (w 0x6418c8c6f08ce 0x74a0a1c1250242 0x143c04681431b2e 0x5bc090812501f2) (w 0x13426680ed00de 0x640b5839d0632 0x3e6466815e811b 0x366c03080c101e6)) (q (w 0x641ce808d02aa 0x304a046c4cd02d6 0xc041918c650e0a 0xb044d78c6481e7) (w 0x50e22288670c72 0x3cc0a18329098d 0x2bfc65b867b0a1e 0xd241b6836f18de)))))) (q (q (q (q (q (w 0x1bc266804d011a 0x136076816f0032 0x1c9435584010dbd 0xddc19180410c72) (w 0x246c632408d8012 0x31bc57f867b011a 0xdb41b780550976 0x13407680190692)) (q (w 0x1c9425e86de80ab 0x1040048aff18de 0xc64076817106ee 0x640b58055073a) (w 0xc41028a568013 0x233410c408d83a6 0x23401c812502aa 0x15400c800900be))) (q (q (w 0x2fe42c8400982d6 0x15400480d50176 0x37a2004c16b0032 0x2ec007805f149a) (w 0x11bc0fd405581aa 0x7ea023c0470922 0x154023808d8182 0x34e2023c39d0632)) (q (w 0x9c0e98de50f32 0x15402380db0072 0x5ac00c839d0632 0x1c9a013c00901da) (w 0x2bcc57f81171056 0xdbc60f84bb1b1a 0x24013834906da 0xdd4076806f009a)))) (q (q (q (w 0x9e06d8aae8013 0x11e05f80d501fd 0x11c0ea803901fd 0x9e18c80bf004e) (w 0x31bc57f8a370cf5 0x134450e82d2808f 0x357c51b82a318de 0x275459b8cb7008e)) (q (w 0x5bc1ba802715fe 0xa9c076816b0032 0x2600482a10082 0x1b6459b8173196d) (w 0x30c7138490804f 0xb0422e8524808f 0xd643118ce70576 0xc8c03789550212))) (q (q (w 0x640b582a7073a 0x1360b983750fbe 0x10d424c8dfb0a49 0xb0420e8221104e) (w 0x13446a835919ce 0xddc1ba87df0212 0xe74191806f02e6 0x246148027054e)) (q (w 0x9e00c816b02de 0x241ba81a30e65 0x10cc3a3404d804e 0xddc020804d0b8a) (w 0xfe2013c009004e 0x1361bb80410b8a 0xcba02ac483005d 0xe44013c027009a))))) (q (q (q (q (w 0x153c433848c809b 0x14b46438b7b0c72 0x237439287670b46 0x3b61bb853c8187) (w 0x149457980d50e39 0x1d742fe84350c12 0x3b4079c3490442 0x120c17b84e70186)) (q (w 0x641b2824b04b2 0x5bc3af80270692 0x13602680090e52 0x134061c37506e5) (w 0x9a026c0270012 0x20f2061c0090186 0x9a439e4143936a 0xbdc177874682e3))) (q (q (w 0xd94026800902e6 0x5c421980270186 0x5bc03780c306ca 0x13401383490012) (w 0x9c00483728187 0x1cf44b9814282e3 0x220c1eb84a083ab 0x209c2a4843507e2)) (q (w 0x147c41d87a30442 0x7544b3829f07a2 0xe440b8824b04b2 0x4241bb80410b8a) (w 0x2439e883f0fbe 0x30c026802702de 0x147c43b854c82e3 0xc84516867b086a)))) (q (q (q (w 0x21ec3a1804103da 0x5cc03783d106ee 0x754236814283ab 0x5bc12582591c22) (w 0x5cc3a382f70692 0x9c004817106e6 0x10cc1ba80c3009a 0x149422783bc804f)) (q (w 0x2594226847a809b 0x5cc3a540c3899a 0x30c48d88430eda 0xb9431c804d077a) (w 0xe741a482f305e2 0x5bc004816b0566 0x13600c80270632 0x149421a83211459))) (q (q (w 0x30e0b982f702da 0x1db427389c501e5 0x3ce3af87290eaa 0x13742928435104d) (w 0x1cf43ef81091956 0x6403780f30186 0x1d1a061c16f0692 0x1074079c76902e6)) (q (w 0x18e402080c30b8a 0xe7417982e506ee 0xc64004816f02d6 0x9e0268019004e) (w 0x1341a580f3107d 0x5bc01382a10082 0x5cc24140278012 0x240138e111a16))))))))) (q (q (q (q (q (q (q (q (w 0xf6a004c37502de 0x35c400c80d50072 0x3fa013c16f0012 0xf642494039863e) (w 0x13401c8036809b 0x9c004801902d6 0x64013816b01fa 0xde06d88a2804f)) (q (w 0x8c2013c019004e 0x35c400c80270182 0x277a00cc16f0012 0x241ba839b06f6) (w 0x641bb804102de 0x1174525400986f2 0x7340e586d68033 0x1bfc0c9883a804f))) (q (q (w 0x104c04c40398ff6 0x30e1da851c809b 0x2dc37981810e69 0x3ce6f6883a816f) (w 0x5d20a1c2130fbd 0x1e5c0b6c7ab01ca 0x23040618c4c82df 0xf744d4800902d6)) (q (w 0x1e5c07287aa8187 0x26a400480c30062 0x26a4004816c8187 0x3f4060813a81cb) (w 0x30c0b580e501b6 0x5ac07280db008e 0x1e2a023c0c3000e 0x10442048a2f0b4e)))) (q (q (q (w 0x40c107824904f2 0xf040af804d0532 0x3041de82550846 0x1e5c06180db01fa) (w 0x5ac00488c113e6 0xba023c9a9008e 0x2a7c0aa404d916e 0x1745f781250f16)) (q (w 0x30e46089f302d6 0x36e3d584df1899 0x296a072c16b025d 0xdfc02085cb1416) (w 0xbc004818301b2 0x4961bf841e81fb 0x2406c80eb04d9 0x11a40204125824a))) (q (q (w 0x65c1bf86c502ab 0x1ec09282451416 0x238203dc0fd008e 0x15a401c41258236) (w 0xe6020800913fe 0x4640b4806700c6 0x1fd437d828311de 0x4941bf8041008e)) (q (w 0x5ac004818f01b2 0xe4118841680c7 0x4640b4895500ce 0x494031806f04fa) (w 0x11c0b5837f0082 0x1ec004818f01b2 0x14e029803981fa 0x2c2c466846f02bd))))) (q (q (q (q (w 0x2dc0d9406381b2 0x1474004852100c6 0x10c401c805302d6 0x5ac23840398072) (w 0x18e04486ca80a7 0x1ee647817b0e01 0x4a2044c129107d 0x242b480f30956)) (q (w 0x2dc255883e816f 0x2304219856901e6 0x313205bc0390012 0x3f621881750352) (w 0xe601c8009016e 0x23a205bc07d0081 0x381c01c80e581ca 0x1462092c0390012))) (q (q (w 0x1c46f2824507be 0x37ac20a818b074e 0xe402380090e3a 0xe43c9812501b2) (w 0x1652038c03901ca 0x67c4748d6109da 0x36603880390012 0x1e4c06c86470285)) (q (w 0xe6004803900e2 0x162408f80bb0161 0x1e5c01c804703b6 0x162038c00913e6) (w 0x48c005804703be 0x27cc038805d0072 0x53a02cc0091182 0x412058c0bf06d2)))) (q (q (q (w 0x25f406cc20f011a 0x2c4115800d0066 0x1c409188c100ba 0xe4004879713e6) (w 0x36404c40e582d6 0x2340a740d98066 0x14406c800d06d6 0x17405880e500b2)) (q (w 0xe40b580710246 0x2446089f30f2e 0x166168834680a3 0x20940ed81230456) (w 0x5ac0ee805f06d6 0x27cc3cb8039008e 0x1c602880091182 0x5ac01c80b100b1))) (q (q (w 0x1e2c4dc89fa80b3 0x2baa06cc60b167a 0xb2402880d914ce 0x2304038800d0872) (w 0xebc2b280390012 0x290a06cc0510c82 0x1e5c2ed85650182 0x133415440e593e6)) (q (w 0xcc0b58a43045e 0x57a092c8c10f2e 0x13443d9414f87aa 0x30c48d89270cca) (w 0xb2402886250c16 0x18ea061c0390012 0x30c57583250afe 0x3040a6815f087e)))))) (q (q (q (q (q (w 0xd2406c80e5024a 0x2c02888c100b2 0x27cc09180b1001a 0x5ac01c80090f2e) (w 0x28bc164405180e2 0x25f43c582790562 0x340198051046a 0xe40b581230162)) (q (w 0x2446089f30f2e 0x2d4007400d80e2 0x47c06a80bb0162 0x11c0b5800d03b6) (w 0x23044f987970072 0x2f2006c0710012 0xcc0af800f058a 0x47c06a80bb0b36))) (q (q (w 0x17403081db142e 0x27cc4608071001a 0x11c004816b0f2e 0x67c029800d8072) (w 0x1484626400f8012 0x240b5800d001e 0xc340bd8da48013 0xe41be8008801b)) (q (w 0x1e2c1be8d608013 0x2d12007c50d18d6 0x4741c480050792 0xdfc02080751c76) (w 0x1ff43be818b0e8a 0x1e2c0b5800f117a 0x10cc4ad40058a1a 0xb341738de88073)))) (q (q (q (w 0x13344bc404795e6 0x3dc29240518692 0x2343b18de900a2 0x9141bf80130072) (w 0x1b7c08d805d008e 0x1e2c007837d000a 0x1ff43be818b0e8a 0x402002c50d117a)) (q (w 0x1d1400280d30232 0x1e2c45e877d0316 0x412002c50d0ffa 0x26b407440398176) (w 0x23407d401f803e 0x2404c8039003e 0x327c18f82ad0066 0x5ac002836f06da))) (q (q (w 0x327c18f80331b0a 0x140b5836d06de 0xa8415989b6803f 0x17c64f8319073a) (w 0x7c614800f02d6 0x34f40744033800a 0x37a46c3853901fe 0x5ac6c38c9f017e)) (q (w 0x1400f8c290012 0x133428840398066 0x126c019816b02b2 0x2453a832310ca) (w 0x234002801f0072 0xc6437581b48073 0x41c48284cd0646 0x2a441780ff1bd2))))) (q (q (q (q (w 0x37a43f38121015e 0xe405d88250146 0x29d40b5801f0066 0x1c8200fc0050012) (w 0x7e007801f01d6 0x3c00f801b005d 0x26d41bc8004801f 0xc8c6674005801e)) (q (w 0x15a440f849b10ca 0xddc0aa400f9946 0x138c0ab8516803f 0x256c00786168067) (w 0x358401783770082 0xde43b3800506ea 0x15a46518396801f 0x21fa01cc3770082))) (q (q (w 0x1c8401c881f000a 0xeac1cc4039801e 0x142544047895e 0x3c390803910ca) (w 0x1460a486cc801f 0x14e2948a9511b1 0x1cc202cc6af0fa1 0x4d4242405d9536)) (q (w 0x18632d8b8280bf 0x1f72038c45311a5 0x111c2cb40758526 0x26603a87de811b) (w 0x70a051c3ed0c39 0xe441e40a98c42 0x2be180891c8073 0xfa058c88d104d)))) (q (q (q (w 0x4fc49a403f870a 0x24bc02f857a816b 0xd441138b9080bf 0x374437040bd89a2) (w 0x1db2061c7dd017f 0x2192069c49b011a 0x1f3a06cc85f0b8e 0xfc67e40e58b8e)) (q (w 0x1743e240eb926a 0x33c4075405d8122 0x1f442e187cc81d7 0x4063d8802e81f7) (w 0x180a047c08f0e8d 0x30c3ef411989a6 0x20fc236883c8187 0x47e1a8872e8237))) (q (q (w 0x11b43e841238eae 0xa4418641258f9e 0x1f1a09ac38d0aee 0xb643ea414990f2) (w 0x55608b814d9006 0x44a0acc8c70aed 0x5b606280d100ae 0x3fc01880ad01d1)) (q (w 0x21e43e240ad820a 0x4162b4811281d3 0x126c160830b0f51 0x2fc3ef4171922a) (w 0x245422840bf885e 0x33f436a891882e7 0x200c1fa87f482eb 0x44c05f842f02ea))))))) (q (q (q (q (q (q (w 0x3a441a41758ad2 0x5d60ba87dd0fe6 0x12220c0c7810ff9 0x5d40ad81838866) (w 0x65e2b48dd082eb 0x5d43e88dad035d 0x65c34587de835f 0x44a0dac1550367)) (q (w 0x72e2b481c39c52 0x1bf408241d59232 0x32bc34587c6840b 0x6d42b4811302e2) (w 0x209a0b8c15b0366 0x5c60b88835040a 0x1bc20aac1550fd9 0x141444481b58862))) (q (q (w 0x1cc2102c171035e 0x95c107c2910d5a 0x5560aa830b061a 0x2bec12b820f0ddd) (w 0x10c40aa85690226 0x5560b881af040a 0xc2c2b48d0f140d 0x5543ee88350f8a)) (q (w 0x1bc48c8afa82ab 0x5fc53a815b0286 0x6be0aa81718012 0x281a102c43110d9) (w 0x6d4218806f001a 0x29d40ad806f01a2 0x6bc0aa800902f6 0x2bd43138a24801b)))) (q (q (q (w 0xb042b48113195e 0x200c3eb87f30f7e 0x3bc0d9400d801a 0x15c6e64155801a) (w 0x20fc38780130dc2 0x14a40778175014a 0x35402b41af801a 0xd3434a81568367)) (q (w 0x152c09a84cf1522 0x4d6421879d10aa 0x2ec0d280ad05a5 0x46419a899d0576) (w 0x6cc089813506a2 0xc0418383031662 0x45c329817502b6 0x231436d80ef1086))) (q (q (w 0x1afc2e28041158a 0x14a40d781550faa 0x109c0af4119801a 0xa445ab862f0e0e) (w 0xbec52a81e50576 0x1f540b6811905fa 0x4660d7800d0a52 0x1dd40d989150c2d)) (q (w 0x3bc1858b311232 0x14a44628ac50232 0x24543454135801a 0xaec1b841a58f8e) (w 0x5b417e8af503ca 0x6960898529034a 0x15a40d281350715 0x55432981af0232))))) (q (q (q (q (w 0x40208cc00d01de 0x4d608c88b702ea 0x21940aac5c10d7d 0xc2c4d386be834b) (w 0x6ce04282b4835f 0x4d40ba83510705 0x6940d78cfc836b 0x5d408c8135036a)) (q (w 0x44c4c086848233 0x20d407788270ad2 0x22dc4cc88f0826b 0x340ba8119026a) (w 0x15a468881128233 0x3407787f5026b 0x69608c88030fe6 0x1ffc0d281550ff9))) (q (q (w 0x5d408c87f30fae 0x2d5c16a81b08233 0x33120aac52910de 0x2464213815503ca) (w 0x5d407787971182 0x340ad819f02d6 0x2453a806f02fe 0x11b43c541a58232)) (q (w 0x22dc0bf815b107e 0x6c60ad8204835f 0x1ea026c1a50099 0x6c402685c10862) (w 0x4640ba81a5035e 0x96a026c00d02b6 0x9cc65d83d10676 0x10405d842702aa)))) (q (q (q (w 0x1fd401785c50056 0x3bc29487971182 0x340ad819f02d6 0x1340ba87ff1bd6) (w 0x11b43fe400d8232 0x1346f587ff001a 0x33c4434400d82ea 0x1ee1a587e8809b)) (q (w 0x1d2c19381070299 0x1fb43ea82c11886 0x341fb842b1b9e 0x2bec08940bb8396) (w 0x1f7c3e389190ad2 0x13a05dc0bb0233 0x21a42858b2113da 0x5361fb8dcf1086))) (q (q (w 0x13342b487c30225 0xea42e28b3e82ab 0x13c59087930082 0x53408c83f702aa) (w 0x286a05dc00d0176 0x2b140e4845f1252 0x2ec294872b097a 0x2ee00683f7002e)) (q (w 0x200c2b483f50225 0x59205dc0bb0fea 0x14a427488e7028e 0x114c49480f48233) (w 0xea20a3c5290c2a 0x9fc02087930696 0x10a41e4842f1642 0x2ec1fb82a5009e)))))) (q (q (q (q (q (w 0x1714108414d801a 0x4ec3ff804108a6 0x130c476842f1642 0xfdc00b82a5175a) (w 0x2ee00680bb029a 0xc4713414d82e2 0x13c33380130063 0xfdc21682191142)) (q (w 0x5c610c804e82ab 0xfdc25e842d1642 0x27cc460814d0a52 0x53605d800d02b6) (w 0x5d60ad84410911 0x13c590850b0409 0x13b40ba879307ee 0x2ec0a6815b01b6))) (q (q (w 0x114c09d41a5801a 0x36c27681a51142 0x2ec006815b029a 0x5ac0aa800c829b) (w 0x23043cb819f0012 0x3820aac15b0176 0xa1c0fd84c11252 0x23040aa813107ee)) (q (w 0x56c05d814d001a 0x13c590850a81c3 0x5d43ff879307ee 0x3840ad819f09da) (w 0x5560a6800d0176 0x4c433a848111d9 0x3842768bef02aa 0x56c05d814d033e)))) (q (q (q (w 0x38600180bb801a 0x32cc06280d518ad 0x5c5078ab5038e 0x10cc38340d58faa) (w 0xcc28a414d8512 0x21540a6869502ab 0x1f5418183070f3a 0x281c1a8814d871a)) (q (w 0x264406a811301a2 0x1fb442188650faa 0x3405d80e10a4e 0x65c282896c81ab) (w 0x1f3a0d7c0d5034b 0x38a448c41b195f6 0x2c040ea80d4836b 0x21a206ac0d5035e))) (q (q (w 0x1b2a0d7c8650b82 0xc2c0d885c1006a 0x256c0898ac5035e 0x3544d38d930f62) (w 0x5c05d852701c2 0x10cc46040d5801a 0x3540d8c15b01c3 0x7562e08002838f)) (q (w 0x1e2c0bf81c7107e 0x35605d815b01aa 0x15a40898e291005 0x38406a81c78fea) (w 0x7543ff420f82b6 0x2ec06a87fd041e 0x55c225848481ab 0x13840e786950d4e))))) (q (q (q (q (w 0x1454183821f09ca 0x140419b82bf057a 0x344084834f1886 0x7940a68cc482af) (w 0x1f541dd85710ab6 0x86c67b414d86a2 0x178c2298277098e 0x7d41e4855b0462)) (q (w 0x86433a86db010a 0xd440178991029a 0x15a408981570e96 0x1fb43ce8855095a) (w 0x1f5405d88651aaa 0xba006c00d002e 0x3554421800d035e 0x35405d815b15d6))) (q (q (w 0x6fc2988794801b 0x536236883e81ab 0x1f7a0e5c1cb0019 0x3600681cb0292) (w 0x5320a4c0bb00e5 0x1e2c0bf86510362 0x56c05d800d0286 0x38f20a6c1c7001b)) (q (w 0x4a20d8c00d0176 0x23040d885c10866 0x343fe87f5029a 0x10bc006c0bb02b6) (w 0x21e40d741498292 0x52408088f1029b 0x3405d8d61085e 0x10bc36387fe8203)))) (q (q (q (w 0x3405d81010ffa 0x4040ad80fc8203 0x36fc001400d801a 0x39607287cc8203) (w 0x45c08788290d25 0x24d401f87d48293 0x217c3f685cb19fa 0x161c3c9800d10aa)) (q (w 0xe1c02d8778835f 0xbac08941b1802e 0x34b464d8732838f 0xfdc0e3805b0362) (w 0x172c02088110fba 0x1e4c00687e50c16 0x3a20d8c0f7035e 0x6c407b81af072a))) (q (q (w 0x21e463b898481d3 0x3a41fb85a10b56 0x3429681af0362 0x33f2074c0f70f26) (w 0x3a43ef81af9232 0x6c66eb802e81d3 0x3407480d90005 0x71e43c80e48007)) (q (w 0x4043c98003005e 0xbe2001c00d01d2 0x10bc00140e989da 0x40632081b08007) (w 0x1fa42b085050ba5 0x1b4a0e5c60b0fca 0xc2c07d41cf8f2a 0x72c1f28b010202)))))))) (q (q (q (q (q (q (w 0xe00680030202 0x378c01741018422 0x75621583268397 0xa5408483f70e6a) (w 0x37d46f187d7020e 0x83e001800d0202 0x174c021830f0d51 0x17c42a183391516)) (q (w 0xb0460d835306ae 0x35243eb87f70f7e 0x1fec2e585c70c16 0x86c4e987be8087) (w 0x10c3f983f70b52 0x35243eb852d041e 0xc0808df51006 0x346f1898d001a))) (q (q (w 0x227a001c0030202 0x101417d404383d2 0x10c34941019306 0x40406780cd013a) (w 0x17ea021c1150222 0x23f204ec5370a6a 0xbc066cd3b0cae 0x4463f687df1ba2)) (q (w 0x1a4404d86e30f3d 0xd6c1ae81e907fa 0x15dc17e82fb118e 0x1ef43f287770fc2) (w 0xc33d852b0a0a 0x1c7204dc00d0472 0x8e4001809b018a 0x1dcc09687b48137)))) (q (q (q (w 0xd7432b81e905ba 0xbc2bb82fd118e 0x44c08880d115ea 0x1f943de85050136) (w 0x26e0d1800d0fda 0x15dc58a835d0085 0x1ef43bb87e10fba 0x1de2021c7ed0fca)) (q (w 0x286c252845f010a 0x36fc0838043002e 0x10e3f285cb0082 0x12dc1ae809f0201) (w 0x12fa04fc57705f6 0x27c062810189a2 0x1fb43bb87e109a2 0x44621787de813f))) (q (q (w 0x1ef433880bf013e 0x36bc3f285050086 0x10e00680030136 0x27e5ba86090031) (w 0x16c46381371a5a 0xfdc00b853f0a8e 0x1f74088815b0386 0x36fc2e580410086)) (q (w 0x343f687e51b5e 0x10e04d86710006 0xc421890b1069 0x242c3e240bf8086) (w 0x6bc67e830b0223 0x10bc0018043017e 0x10c43c80fa817f 0x3405f81159bae))))) (q (q (q (q (w 0x21436d40bf8136 0x5c50d84a508be 0x6be6bf8514810b 0x1a5401941e98a7e) (w 0x24d42d5823d0bf2 0xc1c181821b0b4e 0x7a40898577066e 0x10404281070faa)) (q (w 0x36442185cb07ee 0x19c442a879d10be 0x133404f408586a2 0x151c02d88010f3e) (w 0x33f204fc3f7002e 0x19c404f8113036a 0x10c05f808506a2 0x27e00680030136))) (q (q (w 0x1042e58433094d 0x26c0218351013e 0x3404281c7001a 0xc05f80430136) (w 0x26c0068115085e 0x263436a87f28087 0x10c6f581cb0086 0x644764085801a)) (q (w 0x5c26084010d1e 0x6609884a507ee 0x200445080230225 0x6411881fb12f6) (w 0x56c1fb89e1076e 0x3402180030262 0x644804023810a 0xc006815b0046)))) (q (q (q (w 0x38f2001c0850086 0x3402180031bea 0x662198dc88007 0x17e2011c4310501) (w 0x76a021c4b911f6 0x5fc68540318062 0x3822042c003005e 0x2140cf8d6b0572)) (q (w 0x5ec0bb802f02b6 0x6446040858006 0x5d42e182048033 0x5fc04280190046) (w 0x66001800d02b6 0x60c6f140239c46 0x3400180190046 0xc7431b400382b6))) (q (q (w 0xa3c52a400d8876 0x8e40887dc8033 0x333a00cc3070031 0x32340af40858602) (w 0x27e2ba815e8137 0x7040e2897f0f21 0x147421e83b0817f 0x186402340d9836e)) (q (w 0xd5c0a44047886a 0x5260078dd2822b 0x5d6138833105fd 0x5220bbc3770749) (w 0x5ee0178651074a 0xddc01783a51ac1 0x26420dac23901ee 0x70c3ea41b786ee)))))) (q (q (q (q (w 0x71e0db800e838b 0x17d408384451435 0x12f4133851f0672 0xddc0f4c6710082) (w 0x44c0da808b038e 0x269a0e2c1c50582 0xa9445041c7885e 0x222c2428445038e)) (q (w 0x56c3e3847301e2 0x71e1bb896281e3 0x18a107c3ef10c9 0xec217820f0b82) (w 0x8741e483bb0762 0x5c57a808b03ca 0x71c08980f10582 0x1a5a031c1b5038a))) (q (q (w 0x1a94655873d06aa 0x132c0f781070242 0x12142438445002a 0x22c0ff81bf01a2) (w 0x5641b82c115ea 0x111428f83610995 0xfdc33885f30be2 0x23bc3138014820f)) (q (w 0x2bd417080171086 0x13c08382a50582 0x22c0f4825f1642 0x18c1fb82c10a82) (w 0x44c0da81c501e2 0x20f4217895a802b 0x5dc0db8377001e 0x1f9a00ac1b5002a)))) (q (q (w 0xe8a031c1b5036e 0x1f7c078c2a51986 0x56c03183f71c52 0x543f68113002e) (w 0x15f40fb40158ad2 0x90c2fd40638ae2 0x41e17d830506ae 0xb0408386cf1665)) (w 0x17c43058834820f 0x2ef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,128649974784033),(4,1761313),(6,1121523862712033394),(7,128655813328993),(8,657604719695413264),(9,1728663),(10,74961924198263496393359391),(11,1794187),(12,508942495712092192),(13,79172287078433),(14,166076406500934224100975605957585482760209),(15,12953010279),(17,981886979858186272),(18,1058472920454586482),(19,9150395788766475239538),(20,1044962122310992040),(21,71032915162892918080675873),(22,1753174),(23,999534),(24,2497973417874329439082499296837230035756728353),(25,15052993577442286952480),(26,131956093378672),(27,14429659271),(28,1121524965109669994),(29,123709823656089),(30,737845512785097024938428432422),(31,20273059675297900876215268911184486446),(32,1425454),(33,71030664344834263443013658),(34,8486520207831186391151),(35,9187519003931036016754),(36,131957167767771),(37,14430027927),(38,74962255793730082788728864),(39,1058466873409618054),(40,1598832848935682120),(41,4766938221730504733202942062174230),(42,102265185484830),(43,1058472920454709362),(44,8854729920146313699360),(45,1058466323385147527),(46,8302016681115822506015),(47,5030577388247358108008081149845526),(48,37178933502113231562801184),(49,72846451641951823492137074),(50,869273900369584161),(53,117658348617751),(54,1121520015226642546),(55,442401),(56,1121520566727778418),(57,131957100331062),(58,539798076422225914614044377110),(59,8670987616130876752011),(61,1080966173338058799),(63,10671218791),(64,1080987062045687840),(66,136905372786745),(67,1121528813870399654),(68,8855446067260836151329),(69,4243142982560062423071),(70,4243188036150669828127),(71,1080992563899260956),(72,15100780598),(73,981838048704856095),(74,15101075613),(75,131956496031856),(76,554663030919726118206280515606),(77,1121528812595150963),(78,8188108860),(79,1121524415823773900),(80,71032915162900064906256417),(81,9187582059822303477874),(82,131951261270128),(84,9187564043222757023858),(86,529902114440249911282972655761),(87,101716704370720),(88,8265123232001669980187),(89,8855450585155188441199),(90,1012669107979486759298441429024),(91,9731956782),(92,1085490668384747553),(93,9150643533478849101855),(94,302091525835650983909088780320),(95,128650444234787),(97,74961665939354409704570912),(100,34155733482338971839356953),(102,304569823249311592962467487776),(105,614066016298611430353170784315),(106,1080899647851282467),(108,123709756547217),(109,8302021227051413110817),(110,1080951331609247855),(111,8670960626972396986483),(112,1085490668384796705),(113,128658296430639),(114,128658296397878),(115,50033282244637),(116,1058469622188318854),(117,2474738732010604993437392890683424),(118,869281597152419870),(119,1058472921126355058),(120,68010157937060415945293962),(121,8486511185786645037089),(122,8671010161618616205426),(123,12483190894),(124,118211728736406),(125,131956831281206),(126,123707944321057),(128,7932775558715932368922),(130,15503671382),(131,166077901983898489295631691120709474730006),(133,981886983817388059),(134,8633630217082751082527),(135,14351832620417824284678),(136,65890663463530997741961247),(137,14362820694),(138,4421716340114431449676163466878982),(140,41210936229538910693161489344259833970),(141,1080992568462753888),(143,9150296665039149727774),(145,9150449838553771016222),(146,131957099806774),(148,8855301933377975492641),(149,8671010164365583343730),(150,132506251927705),(151,15101288608),(152,8670956108524597166144),(154,8523233498111467544608),(156,15704997998),(157,1843412),(158,8670987621623938113618),(159,123616834470152191827386402),(160,8855446081551399649311),(161,8265006138415519318049),(162,3624255518),(163,8671010166568230797426),(164,8634085138927956484202),(165,1080990367292014639),(166,614090803668301655893244043296),(167,14228750535),(168,74962256118040382444666910),(170,1837523630058823712),(171,91301652666629499752838965280416949971202052867743773),(172,7084387479601428234272),(175,14228750536),(176,292766964819157017),(177,131956025983086),(178,9150643533480191475826),(179,16174973132),(182,71032915135853724371771415),(183,105563720712225),(184,8670956114025980862598),(185,9150593984530320113696),(186,304566497301206474445795016718),(187,74961444146025529231491122),(189,4685791281776945623173564910649403),(192,1053947874108768303),(193,1085473073916026911),(194,16711630971),(196,1008911880117420065),(198,9187564043215508561952),(199,1008911879848984609),(203,9150625515231645474874),(204,15100797085),(205,539787800810869476164515389464),(206,1022433122078056498),(207,105563720744993),(208,136352327991353),(209,901179),(210,614088083216637499597841653818),(212,15100780697),(213,72542411870112066520211481),(214,8153978844570387439647),(215,1116978477548707872),(216,1117024664419254392),(217,1080960127635415152),(218,127006546542702),(219,12952920171),(221,9150639008438341681184),(222,1121528813870358643),(225,963872582959636512),(228,94018043199622),(229,1080990367292014656),(230,124804368777350),(231,594245072801799372982586802216),(232,8301935639966459764766),(233,95117554827398),(234,1085487920276807834),(235,131956831371311),(237,67706930159792552986853409),(239,67706930159792553322397729),(240,4169459615997977174063),(241,8892344040315849678878),(247,10847144907794660253702),(248,9187537021625127215218),(251,8671014676762310541426),(252,72544035688053641523101792),(253,1736849),(256,1080982120619196528),(258,8855450570860463521825),(259,1121531011081502901),(267,136355549880457),(268,121510733349021),(272,901211),(273,36876333157366297119916058),(274,4464630029826665177143),(275,36876406962359739313782833),(280,1974484),(281,1080966172868739123),(283,837765199746654346),(284,14631256174),(285,58034047669667897658761280),(290,716158662482206859),(291,131956831674490),(294,4464630012234143359001),(295,9187537018878160076914),(296,4280153592885766742048),(298,1080969474289303585),(302,508963939007602735),(304,128653062004760),(306,4095429416182511689750),(309,128658296496230),(310,1008911879848075288),(325,986399379404103712),(326,121502544691231),(331,8264938578374802260001),(333,9187564045975429071021),(334,6862900447730471485473),(337,98968060395688),(338,15101305051),(341,8892389092256384262289),(343,581901642268923509110079570054),(347,711652313672458273),(353,1080950779638833182),(355,102816485367922),(357,120410952581174),(358,102266662445202),(359,71032915320488666857955383),(361,124258908258418),(363,16711630958),(365,4685796232327918636607165634232434),(366,20439334824658866588895419905951989782),(367,8633940996796946661425),(369,15705260142),(372,1058466323184050376),(374,815239503753166984),(379,6862900449929494741025),(390,1116998270368292880),(393,9187564043225575850098),(394,9187564043223227007144),(395,4464621008332886638617),(397,1121523863517569138),(403,986399382491603098),(414,34760712756848120325087279),(415,127007821758663),(418,136905574195431),(421,8188207151),(431,1008889883777048600),(433,391858252256043039),(454,35738154827808),(455,1080992564033568798),(457,129207314743450),(458,4243188036149193433119),(463,1121520566324584562),(464,7718420539),(465,66499000662538279307149450),(466,8671010166566418759794),(468,614090799536235486981126357023),(470,33550089823267360696696854),(473,1121528264047370354),(479,616562451916671906465533198450),(482,119856968876056),(483,1058472919313989746),(497,1121530463406276722),(498,942190),(505,544998782669348889),(508,86871150297118),(511,1058466322378612893),(513,136904298659954),(517,123708481183889),(518,15053047625036465766440),(523,1080969473349263407),(525,98967590600871),(529,14429577351),(538,120410953375858),(539,963800560182804511),(545,131956831797370),(548,12470404365078758055954),(553,120410819158130),(555,132506251952285),(559,120410684416114),(564,8188125231),(566,8188207211),(574,1974477),(577,102265185591326),(579,48384350666774),(583,15704932475),(586,8080637785666051260531),(587,69820004526785198222139414),(593,1121528814138777714),(594,129207314366606),(597,8188207207),(602,549489738181656650),(606,1058470171944370350),(608,581898015011903361951812608114),(619,9187564043225844498547),(623,123709756219537),(634,8338910223695174844530),(636,8043492068447883051041),(637,770182610516664370),(638,4243188036148857888799),(643,517964540790104138),(644,594269254159224477484390285342),(649,4243043903368260214809),(650,6510313504),(651,6510280736),(652,8265006138415385100321),(653,1008893188151312417),(657,194620672491619),(659,15705333875),(660,129208120270962),(661,15705358563),(662,15436898419),(664,508942495175229478),(669,1053968771675185248),(670,783713204232380446),(675,1058466323384975474),(683,876647),(687,67707889543593025895661600),(689,9150643533478043730034),(692,1892567),(694,508942495980650543),(699,35738154893344),(704,1040455223611449458),(706,1117024664621220008),(708,842271545871089778),(713,134705409581170),(716,75262495293066586417733690),(722,1058470171004756141),(728,33248670020594948546748430),(732,136355549880488),(734,75264524655623512339390578),(735,131957301805228),(745,66528238960696),(748,62129789829168),(756,136355146326136),(757,9187564046525453263061),(763,134704335839346),(764,67077457805372),(765,67077994807356),(768,136905641074802),(769,53332488224799),(770,136903493353586),(776,15089887047995372142626),(777,13724918087124272185396),(778,1017933926604423282),(780,1013430327111688306),(784,1121528813870293106),(785,136355885252788),(789,1058473471284658290),(790,124259646742642),(791,124259109585010),(792,67077793128495),(793,7718420571),(804,128655343706227),(805,4243192539750297198647),(815,9187564045425672831090),(820,9187537022178641166450),(821,986399381619105906),(826,990912325082046578),(827,8634085138373972074527),(828,436899747497443360),(830,1017933926738862194),(831,1035914783902015518),(832,292764215570333721),(836,4169256924873861881881),(838,905311496300576916),(841,14315123789751604543522),(842,15089887040847405711394),(845,3187043),(847,3186983),(849,11031603344631304355874),(855,508942495779250208),(858,136904768725107),(862,711649014735487006),(865,3187027),(869,1080944184179867760),(874,53332421115935),(880,53332421574688),(882,1099002568590942322),(884,1080930438875078768),(886,136905372475561),(891,8855419042361449373723),(902,4169256924873861890073),(907,7932964726946336424000),(910,120410952876146),(928,1080988716816547951),(932,292766964282286097),(949,8486150854382591680561),(951,292764765259030545),(952,1058469622188777682),(956,837749804301860922),(959,1022377595532795942),(960,8188157999),(963,981864992377716826),(969,12483256435),(971,1008911880251703329),(975,1116972981198831730),(977,1035951066040360999),(981,864778000343957537),(982,127008760782983),(984,1080992565912526906),(988,837756400364838942),(989,71032472414028946530689139),(993,544988887400505376),(1009,8855220860884947009568),(1016,12885803067),(1024,990912328974811250),(1032,6510305312),(1034,8596727727235715833911),(1035,129207314751630),(1049,1121528813870276723),(1052,130299712094256),(1056,292764215570325529),(1063,128653464551454),(1064,106115355336734),(1067,901227),(1079,1058473471284396146),(1084,544971292999606304),(1085,131956831797359),(1086,4058499894839557218321),(1087,53332152680473),(1088,4058747620858488348719),(1098,9187564043226246914162),(1099,62129588150319),(1100,8486484160886587252763),(1101,14630740083),(1102,15704481907),(1103,544971292731129894),(1104,129207382008018),(1105,14429634695),(1108,131957100691642),(1110,8855139752660340957216),(1113,1117015863091470423),(1120,1008911880251637793),(1121,80274080784414),(1122,129207784300683),(1123,105565599793213),(1125,127558852329607),(1130,102266997989522),(1131,14630674542),(1134,12952387614),(1135,1117015867252736089),(1140,14631256187),(1141,707150362641645626),(1142,864771402066083904),(1143,1008886590141939808),(1144,8188182593),(1147,119857371529246),(1150,544971293066715168),(1151,8043645160598039691296),(1157,4206294548001774329887),(1158,9150639008432972496928),(1162,1117015867252219958),(1164,1117015865775882297),(1171,8265123235304366096417),(1172,1058472916428152946),(1173,74959267578856266007511130),(1178,35738087718944),(1179,118211795402866),(1180,75264524651112766155096154),(1181,1080993112984207494),(1182,120960977617035),(1183,1080992564033478686),(1185,1053928081825734717),(1186,69520318880206195565912095),(1187,8188182625),(1188,8855446079355061403737),(1189,98416425255046),(1190,4243142982560129671193),(1192,136901345615986),(1194,118211795427475),(1195,15705260155),(1196,1080990369036755034),(1197,131957100232815),(1198,72543814183016161840848928),(1199,136905372278937),(1200,1053965465556877359),(1201,1053965469784858720),(1204,16108069036),(1205,131956429463696),(1213,8855446083206707806350),(1216,9150593986729276547159),(1219,136352328261805),(1221,8855477610053501239440),(1222,132504036835392),(1223,1058466873409265803),(1224,11677851755),(1228,1080992568060010586),(1231,837748149664858128),(1232,1116979576859156510),(1234,9150639008432972570679),(1240,131957100691578),(1241,8670987639222433071242),(1243,131957100232826),(1247,1080980472493310064),(1248,98410049232918),(1250,544998783340470301),(1251,69520318880206196908089375),(1252,436884901942657056),(1254,463901551636111382),(1259,74961887327307085369761824),(1264,129207314727054),(1269,91812912316438),(1270,14831853600),(1271,11677941867),(1272,517946396499173414),(1273,1008911880251736097),(1274,864777997994369054),(1278,986406529451647123),(1280,106110456291358),(1283,517946396499173398),(1284,1040455772025503878),(1288,14630633526),(1289,1008926173902381086),(1290,508942495175147549),(1292,414381199000559647),(1293,129207314825370),(1297,463901001544753174),(1298,4280162589091381600311),(1299,517964540790063178),(1300,8043618172539943665722),(1301,118211594076295),(1307,63229502382127),(1310,9187564044875917443246),(1315,136904701190297),(1321,1035907082286850064),(1322,35737886392352),(1324,8486186851289478258712),(1329,1017933926738583666),(1332,1080987063321100335),(1335,35738087735322),(1336,1117015867520909405),(1338,14362001441),(1339,15503794342),(1340,579423642732970909658666991665),(1342,126456320450662),(1343,4501523518525920698442),(1346,8855419042360442961952),(1347,711654513233231905),(1353,132506923581645),(1355,8080511661237051899962),(1361,50031738896413),(1368,549474892626935850),(1371,1080990361922691111),(1372,136904701657257),(1376,123709756686541),(1377,67078330368097),(1378,127008761045127),(1379,119856968982552),(1380,47758178121861162047299614),(1387,136904701657289),(1388,14430126215),(1390,4501415417289309044767),(1392,118211594502279),(1394,1058466873409683661),(1396,4501415414540529909791),(1397,9150593972440189042721),(1399,981886976972283931),(1402,391843957598208031),(1403,9003002017000365203609),(1409,4280162600086766542898),(1416,9187523450898834276434),(1417,1103506711463747666),(1424,127007150432391),(1427,129207314268231),(1441,1085496717980950733),(1451,127008761258150),(1452,101709188128800),(1455,63475173277808086433841299),(1459,53332488495136),(1462,66526963761184),(1465,508942496047685664),(1469,136904768495769),(1470,1121528813870399662),(1472,117269494144196338226946082),(1486,3357600187829664874527),(1487,864790096045736000),(1491,4501523517975896342554),(1503,132506184318992),(1506,7859263336087452590230),(1519,127006881923171),(1521,1581102),(1524,1085496716369961130),(1525,1085496717980590253),(1533,15704481846),(1534,436884901741330463),(1541,1121528813870096557),(1542,990912328639144093),(1545,66528238829624),(1548,1053947878404218944),(1552,1058472916629209118),(1558,129207314342035),(1562,123709756276893),(1563,792727004046802990),(1565,36574249294429077987876919),(1570,32438948716573),(1572,950307354829053983),(1574,864778000343892001),(1582,8707921672960638042284),(1583,1302574),(1584,1080993118353195178),(1591,124806650757288),(1600,1531950),(1602,12885901422),(1605,72541378640764859150745625),(1606,136905372541043),(1607,1040418382992457758),(1608,127004197216286),(1610,1085496717980688557),(1614,66499000662499239999717418),(1615,1053941280395296874),(1617,128658296397871),(1618,128655411290235),(1620,4058499894839288782865),(1621,517946946456313882),(1623,4243161012903638130719),(1626,9187564045425672847533),(1627,1008905284121591904),(1631,1035926881885814886),(1632,1117019159478525991),(1634,391843957598109727),(1639,136905372786872),(1643,127008761372846),(1648,4464621008333423632416),(1649,129207382007955),(1656,508942495980576800),(1658,1080949679992610877),(1662,35738087784480),(1663,4243165518152532975647),(1665,16712007737),(1666,302090919454090619203161899030),(1669,123157785567328),(1672,544988887333396512),(1676,131953878589552),(1682,4464503914743111925791),(1685,131957099815024),(1688,131956026073200),(1691,66498779238544706291048588),(1703,14630740022),(1707,1053944577990287390),(1712,15704998011),(1713,128655343706166),(1714,981868287690530839),(1715,128653464657950),(1717,102264246067216),(1719,119856432111632),(1720,1008893188419747873),(1722,119859653337152),(1728,5829855727767865974814),(1736,9150422816962517073970),(1740,1058470170803527819),(1742,1085496168560468137),(1744,8855139778499065561119),(1746,1116998271307816990),(1747,7896044216647773003834),(1751,1080990366889271354),(1754,5829873738865827004446),(1757,8265105217604838694970),(1759,1053968769125048378),(1760,1053968771272532058),(1764,1080990369439408224),(1766,9150666047630171045977),(1773,123159933050976),(1775,8855473063568490938479),(1777,1080990367291924544),(1779,1035947769317416999),(1782,8486367051903113371681),(1785,136351925100664),(1786,1053968769527701568),(1790,864776896872423488),(1791,1053968767246000158),(1792,119857371635742),(1800,102265051373596),(1802,105561304391727),(1809,105565599416384),(1810,105565599522880),(1812,66526963752992),(1815,66527836250203),(1818,12885803099),(1819,119859653230656),(1821,5903674260600472608903),(1824,8855148803294063091727),(1825,8670987640871700512906),(1827,569518310358074453935916441632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17144188dcd0dc1 0xb4a0e2c50d0082 0x7120e3c0131296 0x15a400a81b506ee) (w 0x143448a8516838b 0x32bc714883483d3 0x7fc069898083ff 0x540f4850d02b6)) (q (w 0x65c03a40d38226 0x44c0f480d101a6 0x34e2b4850d002a 0x54a0cbc4330ddd) (w 0x54e1c888d51252 0x2ae00980ab01e9 0x69c060815301fd 0x306294862d0c5e))) (q (q (w 0x145c24d88b31b22 0x57c31782bb0156 0x3c2948a930856 0x14340da815b1322) (w 0x44c1bb80d3038a 0x304055862e81a7 0x34e2b480d28183 0xea07fc26705fd)) (q (w 0x15a43918113035a 0x20c43f48869049a 0x34c00a883f0fa2 0xee0da80410b8a) (w 0x41a0a9c42f0f8d 0x1e1441488350c16 0x32ac3308a24820f 0x41c08b84471432)))) (q (q (q (w 0x2644338854101a2 0x54069803b02a6 0x28a2083c105036a 0x111c1f98713025a) (w 0x1f7c2b481130fba 0xec0a981070fda 0xee069801502b6 0x1042e280b3107d)) (q (w 0x1f1c07787ce820f 0x41c217896282a7 0x5406981b50076 0x18bc15d8d04834f) (w 0x1f7c549842b02be 0x14a4077816d0162 0xec0838153034e 0x6d433880411322))) (q (q (w 0x561bb80d3002a 0x26fc207842301bd 0x1e4010896b14ee 0x12f401a81cd0f76) (w 0x5c020895b0b8a 0xee0da83770043 0x5c4ad83f701e1 0x6d40ad803b06ee)) (q (w 0x1fa404681048077 0x1042e2883f1062 0xee0da803b06ee 0x1461e780510a45) (w 0x1fa411980951b41 0xec0da80410b8a 0x20cc450403b86ee 0xddc51e4095837a))))) (q (q (q (q (w 0x2343e240d38a4e 0x45419940df8f8e 0x7ac0f3860f0672 0x22c2f881bf04ce) (w 0x19c408980df0582 0x369c035807481bf 0x44c06f8b7b0fbe 0x104014851f0ad2)) (q (w 0x34c1bb842f012a 0x1bb42b781b502b6 0x256a03ac0150076 0x34e1bb8741097a) (w 0x10405985c50281 0xddc0da807501a6 0x367444a8c9e81bf 0xc6c4c8865f0072))) (q (q (w 0x1d40da83770ade 0x1d1a00ac01501be 0x1a3201cc8311546 0x10b450d851b014e) (w 0x30b40b582190242 0x2644002896280eb 0x86407f8c9c814f 0xfdc21584331ae2)) (q (w 0x2453a80d102b6 0x29c020806f0582 0x37e01d80150742 0x2f7a078c4330075) (w 0x22c32583b703ca 0x6c413844706c6 0xe84037800914ea 0xddc07880df002a)))) (q (q (q (w 0x5f421986f08117 0x5404587df01bf 0x6a439d408b8076 0x22c217803a81e3) (w 0x16002883c8077 0x5ea045c6510291 0xec069803b06ee 0x30629480c081a7)) (q (w 0x2b207fc0d30471 0xb3407a88d505ce 0x19439180a509ea 0x256c08385c502f2) (w 0x5ac0ad80410e82 0xddc01d80150012 0x18a052c0d301fe 0x2d0c0af40638a52))) (q (q (w 0x13e2056c529028e 0x45c058810b0182 0x2a4c0af80ad02b6 0x68c05380630a52) (w 0x3414052803b002a 0x2a4c0af862f0576 0x2453a806f01a2 0x18c29480410ce2)) (q (w 0x29400a81a3014e 0x4e2052c3770076 0x7ea058c015014e 0x1bc401d80b10182) (w 0x1f7c17b829d02fa 0xddc052801502b6 0xddc6b089b6814b 0x117c08c851c8163)))))) (q (q (q (q (q (w 0x51c03680c182ca 0x30d407740d381de 0x3fc06c8a8681ff 0x56c05880ef01a6) (w 0xec00a800902d6 0x56052842f014a 0x1122007c00f1079 0xee2fa85f108d6)) (q (w 0x110a052c28d1141 0x191c058c01506ee 0x57c26083cc81a7 0x27ba07fc81713c2) (w 0x2262082c00f06ee 0xbc02085cb097a 0x40441641078a5a 0x44c01785cb097a))) (q (q (w 0x14b402080c501a2 0x540828377020e 0x404682802e8203 0x10408282c1020e) (w 0xa2a080c01506ee 0x10d4052410787ee 0x42e36a882c814b 0x10401785cb014a)) (q (w 0x54082810106ee 0x38a4251885e822b 0x172c08a81130216 0x34c00a8101005e) (w 0x4061bb8041020a 0x40402084690f99 0x20ea080c01506ee 0x540808105803e)))) (q (q (q (w 0xddc053802e8203 0xbc21980648217 0x5408280d30202 0x6147148df280cb) (w 0x29605288e88203 0x44a082c1ed02e9 0x22c32680a50202 0x342c032410180ca)) (q (w 0x19c0828a7c822b 0x1934338815b01fe 0xddc020842511d2 0x2453a806f01a2) (w 0x19404581150202 0x1f92032c01501a6 0x7e0328015003e 0x22e29684bd1135))) (q (q (w 0x3e2069c77f0979 0x12e0af83b90096 0x19c4069c0d311d1 0x3e63f2804103da) (w 0x6143f687e90ac2 0x1f943de8377003e 0x7c6b0801500ca 0x1040f680d28203)) (q (w 0x29408940d386ee 0x1943ef87bd01a2 0x5400f83770116 0xbf43148b6c8117) (w 0x1040f6808b01f2 0x1ef400a87e506ee 0x7c0c287ed0fbe 0x1943ef80df00ca))))) (q (q (q (q (w 0x7e00f8d610202 0x1fb42b080d30f79 0x1fa401787e5030a 0xba032c0151b5e) (w 0x191c032408b81f6 0x7e00f842f0162 0xddc0208ca30272 0x26ca00ac01f002a)) (q (w 0x230c03e845f0a5a 0x5c1fb8a1b094a 0x19600a8850803f 0x1da203ec1c30ed9) (w 0x2c600a80a59402 0x2372069c1b7001d 0x5406fc7650b96 0x3ee714876c81f3))) (q (q (w 0x3e42b4809500f9 0x5407680150162 0x1d7c032802f01a6 0x1d7203ec379002a) (w 0x3602069c015026a 0x15bc089867916f6 0x37c069876d0ad2 0x284c00a80a50eba)) (q (w 0x1d7c03e8065005e 0x5da032c379002a 0x1f6160889b0c96 0x21ea052cac50d95) (w 0x5c1d140d386fe 0x102076c2a507ee 0x7d402040f98452 0x41612f82368203)))) (q (q (q (w 0x10208ac25f0701 0x97c43d413584ea 0x52612f895a8283 0x197a0a9c5a50081) (w 0x97c334415b84be 0xa612f802882db 0x26ca0bac25f16f9 0x97c504417784be)) (q (w 0x5ee5f5804082f3 0x1020bec25f18b9 0x97c25e41a383e2 0x6b612f87ba834f) (w 0x1020dac25f1479 0x97c66b41b7918a 0x70e12f82da837f 0x1020e2c25f1c85))) (q (q (w 0x97c3f1405b80b6 0x7a6562804083cf 0x2ca0f5c25f0a79 0x97c02240b384be) (w 0x7c612f81f8808b 0x7da0fac2970081 0x97c15741f784be 0x7fe12f83a483f3)) (q (w 0x102053c25f014d 0x97c01041b38366 0x18e12f80628043 0x102052c0a50081) (w 0x2453a40419642 0x8463bf81a6841f 0x289202ac01500a9 0x37c02a42139342))))))) (q (q (q (q (q (q (w 0x15e40af40df802a 0x37e1bc80de842b 0x6760d3819d1141 0xbc2e283f90035) (w 0x1ee43af8be300ca 0x37e00a80df1842 0x6760ce842d0431 0x5406f8d570215)) (q (w 0xb200ac37900ca 0x152032c49d0ad2 0x1561bc80b106f2 0x5602a842f0029) (w 0x1d7202ac4830955 0x33f2058c351044a 0x38409140df9b4a 0x5400187690eaa))) (q (q (w 0x54001876500aa 0x42e00a81ca80ab 0x1520e5c24700a9 0x378c3f8421d98be) (w 0x346210fc0150fae 0x8740eb82258d5e 0x388a10fc21f0616 0x191c5614229802a)) (q (w 0x543eb87f51bc6 0x35ac08e801e8457 0x23a40c581931c22 0x5400181cb1a16) (w 0x7e10f822b00aa 0x7e00f8df30361 0x8a20d8c9370095 0x543fd805500fe)))) (q (q (q (w 0x21e423487e480ff 0x2a5a0e5c07f043a 0xfdc21a854715c2 0x87c6dd80cc843f) (w 0x191c47487930616 0x33603f80550396 0x1fc06688790fbd 0x72e2348c5e819b)) (q (w 0xbc00dc4330035 0x2d7a00fc01f019a 0x191c122877908be 0x227c17e82bb018a) (w 0x35ac0f6811d1c76 0x1e4c53e88e91c22 0x6441af8c5f003e 0x1fc185818b0326))) (q (q (w 0x7e066816b00aa 0x7c41d8d0b0395 0x11a410e401f80aa 0x7e00f8df310be) (w 0x120c33f842f0ed1 0x15600a8003003e 0x15203fc1230ea9 0x54712405598be)) (q (w 0x62e0eb8054819b 0x7b42b0821111d1 0x5040c58a7d1a32 0x15600f842f00aa) (w 0x15602a8df30315 0x7e02a842f003d 0x15600f81850215 0x1da2085c2d7003d))))) (q (q (q (q (w 0x25320c5c7650b86 0x6140eb41cb8612 0x7c0c284aa8423 0x5c210ec7e90fca) (w 0x18cc493417187ee 0x7c0c28adc843f 0xbc0c589590582 0x7c29681850092)) (q (w 0x75c62f821d00aa 0x2002114c01f030a 0xca115c3f713da 0xc0c49a8227027e) (w 0x8ac016813f8aee 0xd442e1878d108a 0xedc6248ae4844f 0x3fc01681370432))) (q (q (w 0x16c252881713c2 0x89c01a8ddf0366 0xb0c00f8185002e 0x242c4ac40ff8452) (w 0x42c6e482c301fe 0x75c114821d00aa 0x20c202ac01f030a 0x4ea07fccf1173a)) (q (w 0x25c0d981cd0982 0x5c02489350ed6 0x378c6d780550862 0x1560858229002a) (w 0x184c2fd8251039d 0x135411e86950dba 0x10c04e893509b2 0xc1c18181c10436)))) (q (q (q (w 0x256408b8cfd15d2 0x378c161835100aa 0x161c00a810b1b5e 0x8a400f81850c4a) (w 0x1b82021c01f0422 0x317c02140559292 0x4c459388808087 0x75c02140978ff6)) (q (w 0x58a021c01f030a 0x34c0c5409d99e2 0x42c6e48de302fe 0x3f2069c043002a) (w 0x34c085814118be 0x1f7a021c0150086 0x57a069c7dd1022 0xfdc2d08c8d0bd6))) (q (q (w 0x109401181378a5a 0x8e00f80430fbe 0x16a40e48c2d0921 0x5c1fb805b089a) (w 0x23b438b88a280b7 0x23bc1ca86bc82c7 0x25540b180370f0e 0x58e289819a806f)) (q (w 0x62e3ab8ac90ebd 0x543fa88110fe5 0x62c160818502c6 0x32340af805b006e) (w 0x10c2128023002a 0xde29681b7003e 0x2363fa808d0fe5 0x1d5a0b1c4fb0279)))))) (q (q (q (q (q (w 0x186c49c408d811a 0x2b7404d86390c7a 0xb040688a070602 0x62e10d813c8137) (w 0x284c3ae844702c5 0x2341a8817b0136 0x109401b802d026e 0x10c2968185002a)) (q (w 0xde01182c1003e 0x172c0228e470ff5 0x42c00a8023006e 0x32c04c40238a5a) (w 0x1f7c01687131b4e 0x8e62f8022806f 0xd4419982631391 0x1f943fd883b0582))) (q (q (w 0x61400a80230b96 0x18f2011c10b003e 0x2d64022c605042a 0x1d5a04dc7f30133) (w 0x26426880150c06 0x7c021842518be 0x32c04c87f48197 0x5425180d30136)) (q (w 0x7c0218023084a 0x1f9404c87fa8137 0x8c212809b0b96 0x7c02180150216) (w 0x26662f88c08047 0x6c085409b8866 0x20ea00dc0230086 0x26c0c2801b08d2)))) (q (q (q (w 0x54021801f0046 0x1d5c67f87f28037 0x10c217801a803f 0x8e01f89348037) (w 0x1d5a01fcc5f0ea9 0x1ee4075404398be 0x1da43aa87570ec2 0x6c00a80bb0b0e)) (q (w 0x10407440cb98be 0x1d467140e987ee 0x1d4058876c80eb 0x27cc3af802f0056) (w 0x1ee43ab87550196 0xae00a801b0176 0x83c07482130eb9 0x2ec3aa802b033e))) (q (q (w 0x317c06580150036 0x6c05d807e8057 0x2684609407f802a 0x1d7c091820f0936) (w 0xada058c76d13ea 0x78c62640cb8882 0x2c408f80cb025a 0x6c05d87550eae)) (q (w 0xae62f802b002a 0x1fb43eb8ce10fd1 0x1ffa058c0150056 0x32e32680150696) (w 0xba074c0b10056 0xc2c3268a55067a 0x3a405880eb8056 0x42c31888688217))))) (q (q (q (q (w 0x2c4326802b01d2 0x3a60508a688163 0x1252085c07b0055 0x147c0d3411f87ee) (w 0x2c0c2f888310247 0xb041d085c50dd2 0x83c01587930216 0x28dc43440b18162)) (q (w 0x2c601580b10fda 0x1cd41fb811d03a9 0xb468889c50fe6 0x1f5c05887f50ad2) (w 0x6c05d87571006 0x42e058842f002a 0x58e00a81a50fd9 0xe4a041c0830359))) (q (q (w 0x5c21580831256 0x2e0449a417b895a 0x148c03e419b8d36 0x5ec67e83030336) (w 0x1e7442a8569005a 0x161c0b1807f01d6 0x42c058801b0a82 0x1f6058842f0056)) (q (w 0x50c3ef80a101ed 0x2843fa407f802a 0x48c41340eb8eae 0x2843058c3b0be2) (w 0x1934160820f01c2 0xac058807f0742 0xae00a801b00fa 0xac3b680a11085)))) (q (q (q (w 0x6c05d807f0742 0x2c4217807d002a 0x15c09581c28057 0x5e2012c529004a) (w 0x31406b8487076e 0x7642c281f680fb 0x13d423082cd0756 0x171406e81a701ea)) (q (w 0x2ec61080250a52 0x7fc47f407f802a 0xba058c01512ba 0x126c058830b044a) (w 0x257403f8025005a 0x2ec0158c2118be 0x200a058c0150036 0x317c05887ed009a))) (q (q (w 0x6c01580bb1842 0xb342b1404d802a 0x15c422f802903b2 0x14a40a380ad02ca) (w 0x5405d8c2118be 0x942af802c815b 0x5405d8c2118be 0x9406140b1815a)) (q (w 0x5405d8c2118be 0x1340588879015a 0x210a058c01b0056 0x2b40588a710a2a) (w 0x13600d802b009a 0xf0c0f985b90c55 0x1e7c1f8815f16ae 0x117c08c898f02ee)))))))) (q (q (q (q (q (q (q (w 0x3bc0a380ad02ca 0x308462f8025009a 0x6c29480150176 0x82c014404d8056) (w 0xa6294821710de 0xbb44c382090835 0x21ba03ec07d0206 0x126c136807d102a)) (q (w 0x83c0b585290322 0x3ac01740298052 0x13400a80bb019a 0x15b441f407d8036) (w 0x13418580290fbe 0x2ec6108c5f00fa 0xa600d802b002a 0x1fc0148df3005d))) (q (q (w 0x5405d8c2118be 0xba014c02b0036 0x23545e2407d8142 0x1fe294862f01ea) (w 0x1c49481f902d1 0x1de294816b00ee 0x2ac03b807f0171 0x5ac29482310c5e)) (q (w 0x5405d8c2118be 0x6c0158029009a 0x51c05680c08053 0x5ac004802901de) (w 0xa600d802b009a 0xb3c493402b85ae 0x1f5c16787f2809b 0x12203bc01b002a)))) (q (q (q (w 0x2ae00d8029012a 0x5c1fb81050b4d 0x540a18514815b 0x1d44f940b18fbe) (w 0x27842a786b48177 0x169c0208135009e 0xa405585bf07ee 0x2542df80ad0036)) (q (w 0x25ea055c01b0052 0x109c020804f026a 0x6c05583f10b4e 0x135c4b480ad12d2) (w 0x6c01480ab07e2 0x1f742688a7e8157 0x2b601481850fbe 0x61400a8ab10119))) (q (q (w 0xb405682c10052 0x2ac630821b18be 0x20a43c2813e8183 0x30e1a8802d1062) (w 0x209a066c02d059e 0x234066875f15ba 0x317c066c2c1005a 0xa40c280150182)) (q (w 0xb41f080ad0036 0x284c25a40c18156 0x249c2238ba7022e 0xf8405680c118be) (w 0x2ac0148185002a 0x317c0a140ad805a 0x35e00a80d30183 0x35c62f804d0199))))) (q (q (q (q (w 0xb401580ad0b42 0xa40c280150ad2 0x1362df80ab0036 0x1d7a056ca850fbd) (w 0x6a06bc0150a12 0x30c41340eb8ad2 0xb404680c395ba 0x5401580d701d6)) (q (w 0x2b41608029030a 0x317c055804d084e 0x13400a84270132 0x2662e2802a809b) (w 0x2e743b440d78fd2 0xac2e287ff1062 0x1ee0c2807a8057 0xbc2e288111061))) (q (q (w 0xa40c2801512ba 0x87c2e280888207 0x17143194105802a 0x414074802e8217) (w 0x61400d80150206 0x2ac02680e98052 0x333c5238598809b 0x1342b480ab006e)) (q (w 0x2d9a01bc01b0052 0xc7418a410389a2 0x1fca082cccf148e 0x1c6a08bc7f50476) (w 0x45c0e587191022 0x15a401b802d020a 0xa402680ab002a 0x41405c40378036)))) (q (q (q (w 0x6c00a804d006e 0x48439a40378052 0x10c1608107188a 0x74c00a87d70fea) (w 0x6c01b83f70082 0xd442fc404d802e 0x13c266804d0162 0x169c02085ab18be)) (q (w 0xa40c2801b07ee 0x232026c03701f2 0x1f5c075802d18be 0x2ae026808d802a) (w 0x30a058c04d01a5 0x111c09e40b98582 0x3e405c875d1426 0xbc066802d006e))) (q (q (w 0x13407580b10156 0x5400d8029030a 0x841d0404d98be 0x6c02680e901ae) (w 0x8404a80d28043 0x1da026c01b0052 0x9e4016804d126a 0x16dc65a85690536)) (q (w 0x6c0148021012a 0x1d40ed4021806e 0x32c62f804113e6 0x5c01080150fae) (w 0x6c014809507ee 0x5c44cf8816809b 0x64c0bf8c5f0106 0x543ef81430a32)))))) (q (q (q (q (q (w 0x317c05d81d280eb 0x1de1fb80170082 0x54460819d13e5 0x1d4160818500fa) (w 0x840148077009a 0x1f600a801b006e 0x1dc03e8a37107d 0x5404a804d00ea)) (q (w 0x8401b80290036 0x30203ac08d009b 0x340c4f84077802a 0x30dc0f2813d0aa2) (w 0x7d45098447016e 0x3e410789271182 0x2841d0407d82fe 0x27ac61b407d80fa))) (q (q (w 0x7d43af80b701a2 0x3e410780151182 0x1dc160807d18be 0xa400d801500ea) (w 0x1d60268021006e 0x6f40c78d370311 0x302c118843304a6 0x5403a80e9196a)) (q (w 0x5ac01b801b0052 0x102010c04d0042 0x1474027815d022a 0x541fb82a50992) (w 0x6a40738732806f 0x543eb83090e26 0x1c4c1488840809b 0x56420581a90de2)))) (q (q (q (w 0x543eb8429009a 0xb401b87dd088e 0xfc00d80210ad2 0x1441b1404d8fd2) (w 0x32bc2fa84d509b2 0x1fcc3ab801f088e 0x15042c380150fee 0xdc2b4802d030a)) (q (w 0xb0400d80290042 0x31140788718803f 0x6a46da405195ba 0x72c028875d0e16) (w 0x15a40168185003e 0x6c0148021006e 0x7e62f804d0582 0xaa026c02900f6))) (q (q (w 0x6c0108037002a 0x1fca015c04d003e 0xe2028c7ff0216 0xac0cc80510c62) (w 0x5400f804d0582 0xa40108037030a 0x5407e401f8036 0xe60288c5e8057)) (q (w 0x10c43a381870e05 0x317c01781990b8a 0x5400f802b0072 0xa40108037030a) (w 0x7e010842f0036 0x7c29480490159 0x28c12740218036 0x54c0af402b87c6))))) (q (q (q (q (w 0x71c02b839f077e 0x68c0f481b71276 0xde2948ad70092 0xdc00a80990ffd) (w 0x3fc00d801f0052 0x14a40248021006e 0x7c2c38c8f0052 0x171411040218036)) (q (w 0x1363ff80398fe6 0x1d1a028c5290092 0xaec551807f032a 0x3d427a801308c2) (w 0x171441880dd00aa 0x257406b8051013a 0x540248037004a 0x7c00d80290a52))) (q (q (w 0x331464740218042 0x18f40f28c5f0602 0x57c2ba8b5702da 0xb455c824f07e2) (w 0x840778147008e 0x6c01485290b0e 0x7140af4021803e 0x5f2005c00b073e)) (q (w 0x11840ee83af0b7e 0x2c07a84f5059a 0x14a40248ad7006e 0xa400d801f0012) (w 0x18040a740098042 0x15bc1f1862b1526 0xa400f85290012 0x19244d840098036)))) (q (q (q (w 0x17043fe400b8012 0xcc53c401b8ffe 0x212441e80b5071a 0x15dc18180bf0b82) (w 0xd4052401f86a2 0x6a43904021802e 0x266401085c1003e 0xb46228add011e)) (q (w 0x192449f85690a26 0x1ec4160800b0a4e 0x5400480f70036 0x317c094400b98be) (w 0x7e00285c1107e 0x317c010c01501fa 0x2e004800b01ee 0x9643082851219))) (q (q (w 0x2c014c149005d 0xfa005c0090c92 0x11b2019c0150006 0x1fa400487e71ac2) (w 0xc004838e807f 0x240148c5f002a 0x14662f8768808f 0x355c002802518bd)) (q (w 0xc0238c190ca2 0x9601f8009002a 0x10a00fc01f005d 0xa2021c0150006) (w 0x15600480479ac2 0x54004801b0271 0x13bc2298af68037 0x22a202bc1fb0c02))))))) (q (q (q (q (q (q (w 0x2409c40758012 0xfc67e801a80ef 0x1f630281fa80f7 0xc0403e82df1269) (w 0x1dc2e0801500f6 0x2c01f80250036 0xfac4c5407b8012 0x23c020810100ae)) (q (w 0xd400b81570d96 0x21844268795095a 0x88a02bc569005a 0x15c4cc86f709a2) (w 0x1d40128d610016 0x1dc00d803f06a2 0x96004807b10c2 0x9402bc1ab0e45))) (q (q (w 0x1ec028807b0036 0x11c0048d610236 0xa400f40258012 0x940048d61002a) (w 0xfc0a68076803f 0x100a012c0090036 0x540d481590602 0x17040b0872080a3)) (q (w 0x1dc028805706a2 0x6c0128d61071e 0x24005803f003e 0xba005c05518be) (w 0x246b0800b0042 0x2e004804718be 0x36fc00a8cfd1be9 0x2124011401b8012)))) (q (q (q (w 0x163c199401f9946 0x55401d40218582 0x1b0c0f7800109fa 0x634986950d3e) (w 0x2011c2891269 0x43c53740018582 0x1a4c00082ff019e 0x211437f80210046)) (q (w 0x328c00f85c70f1a 0xc1c18182c106a2 0x7e62f8dfe8003 0x2c219801b0002) (w 0x358400a8df51b7e 0x1dc29d80091946 0x317c6f640018012 0x1dc053853b0b8e))) (q (q (w 0x2400a8001000a 0x7a000c00b085e 0x1dc65180150006 0x1c411840058012) (w 0x4295800b0037 0x3702002c0050012 0x37d46df80051216 0x2403b8001002a)) (q (w 0x4217853a8003 0x6005800900ee 0x1dc0048ca318bd 0x2403b80011bfe) (w 0x16308840c8003 0x37a00fc0a70135 0x10c01980150006 0x17240dd402198be))))) (q (q (q (q (w 0x5403b80090042 0x1dc0058009003e 0x7e005842f002a 0x21a010c4190989) (w 0x34429382c113d6 0x15a401687570047 0xce08088ca804b 0x23b421582190ce9)) (q (w 0x42400e403b802e 0xec4638dfd0e6a 0x1bcc01286d50fe6 0x543eb87570fea) (w 0x173c03b80091ac2 0x7c2b780330866 0x8200ec0010016 0x8623e816708aa))) (q (q (w 0x12b400b88eb0ef2 0x149c0de856f0aaa 0x4005801f0012 0x141c2c68b10804b) (w 0x943ee84d1088e 0x1dc6b087e70fbe 0x15bc0048569005a 0x960058001003e)) (q (w 0x5c35e81210041 0x8c3af81030eba 0xcc2b4802d004a 0x6f42b78555003a) (w 0x2c000801f0a4e 0x139c5b340218012 0x231c04285768047 0x2c00f80150042)))) (q (q (q (w 0x8c200ec01d0002 0x7c00e80218c42 0x7662f80010016 0x7400580150135) (w 0x8c422984c6803b 0x139c3a28115023a 0x2d9c293882f099a 0x29c0da87fd0206)) (q (w 0x5400e85c912c2 0x2c00f80770012 0x10bc00540018002 0x2604580018002) (w 0x5400180010ea5 0x614004400b98be 0x133404040098016 0x4941fb8041009e))) (q (q (w 0x1f1405e88d6803b 0x1ef43e887c7003a 0x61400080150f7e 0x49200ec0090016) (w 0x2400e8037030a 0x403780010016 0x3b402e80ee8017 0x15a408980910ea6)) (q (w 0x317c000800b0012 0x4da004c00100e6 0x16c049400b884a 0x13440c58336803b) (w 0x2c3e28aef088e 0xd440c2801d0226 0x57c29687bf0f7a 0xc2128001191a)))))) (q (q (q (q (q (w 0x1f1c3a98009002a 0x128c088400b8002 0x1ef43df87c70016 0x2400a87530006) (w 0x317c004842f0002 0x1efc0c680088017 0x2c00087bd002a 0xe00181448017)) (q (w 0x2e00080150016 0x40728d63005d 0x634001400b8016 0x1ef400a87bf0012) (w 0x4037800b0002 0x2667887d08007 0x1ef2005c42f0fa1 0x400a87bf0012))) (q (q (w 0xa0c0cb40098006 0x543df8003126a 0x1bc00480010f7a 0x10f40e840018002) (w 0x2604881b88007 0x200c3fa8dfd0f85 0x761968000802b 0x200fc3750001)) (q (w 0x8b40004025858e 0xde2c480008067 0x201dc1330001 0xd1c000403f824e) (w 0x10e64080008083 0x2023c37d0001 0xd0c000404f8682 0x156335800080a3)))) (q (q (q (w 0xf202bcc0d0001 0xaac000403d803a 0x1766cc800080b7 0xb72039c3ff0001) (w 0x3254000401d803a 0x1de652800080eb 0x203dc9fd0001 0x2b6401340018402)) (q (w 0x9e21a8a630cfa 0x9c311862d1279 0x9e33e86e5086a 0xba03fc6451069) (w 0x190c4d2408184c2 0x3640368a868107 0x1b60b58c35033e 0xf2043c1730f89))) (q (q (w 0x1201ec23f0d46 0x23f42e98c1307a6 0x11a402140058616 0x10610d80408117) (w 0xc7431c8c8d040d 0xc241328840811b 0x80c52a408f818e 0x182c18585d3000a)) (q (w 0x23c38f808d10be 0x21143c685cf190a 0x10c549801f0ff6 0x182c002408d8a5a) (w 0x144af885e800b 0x173c642808f0e3e 0x10c3fd88450f1a 0x7c0468cbf03fa))))) (q (q (q (q (w 0x10c234852d00ea 0x1470a8764800b 0x1f32002c01f0086 0x7c02180051c2a) (w 0x190400f80430296 0x14c401e8b72800b 0xc0c00cc2850032 0x23671487d4807b)) (q (w 0x2460e080d50ef5 0x16021800501c5 0xba049c34b0085 0x1e40f340999922) (w 0xfc1e48cf50842 0x12401a811f039a 0x20fa01ac3f7002e 0x39c3a388110352))) (q (q (w 0x1c8c01a8831088e 0x1ffc2b4802d011e 0x1904021802f0b8a 0x1432080430052) (w 0x15a40024029803e 0x5d45898344806b 0x340c1d6408f888e 0x15bc04a808f0fe6)) (q (w 0x2462047c0d10086 0x541d6830b035e 0x10c217842b00e6 0xf94016808f01a2) (w 0x24641d640158c82 0x17c4c088110fea 0xeb202fc02d01a2 0x10bc02f409b8616)))) (q (q (q (w 0xd4016808f002a 0xa4320804307ca 0x38a40d74015800a 0x10cc01d801080bf) (w 0x5c4f084a50792 0x5600f80148023 0x17243fe89a50759 0x23e068803b805e)) (q (w 0xa40da889d0075 0x149c0df802d01a2 0xee0218005002a 0x22742178781001d) (w 0xa401d8043002a 0x1da42e28098801f 0x5600780050086 0x2543ad80fb0ebd))) (q (q (w 0x3c0028569085e 0xf845f44029802a 0xce0828033144e 0x19e43b680650e16) (w 0x143af8a131a22 0xd43ad8447002a 0x10bc00780290eba 0x172404c4015802a)) (q (w 0x3c00a8767000a 0x1904049400f8086 0x23200ac00f0fa2 0x1f1c2b4802d012a) (w 0x19401987108053 0x344422386790faa 0x1f1c01487c509a2 0xa62178569005a))))))))) (q (q (q (q (q (q (q (w 0x5401487810f9d 0x10c002800f0c82 0x14d40f0884c800b 0xfec02e400f8a66) (w 0xfc2168326802b 0x115400980308053 0x5ac10c815f00ae 0x1e5c4f988c1002e)) (q (w 0x230401483eb085a 0x36c009c00513e6 0x140b58c35000a 0x222009c01f0026) (w 0x226c00280430696 0x812014c01f0026 0x4c02188d70b8a 0x4e00f8029000a))) (q (q (w 0xa600f80050306 0xc600280e10025 0x115c3d580031899 0x140b580310026) (w 0x1c22001c01f0052 0x22b41848723142a 0x4e0da8042800b 0xa014c3f700f5)) (q (w 0x15d41744003808e 0x1c455c81f7049e 0x3bc018c5290086 0x1c7456340338006) (w 0x31400180c7005e 0xb2c1108d64806b 0x2fec0174035806a 0x15e42b87fc8077)))) (q (q (q (w 0xb438a887f0fe9 0x16602c804280bb 0x23c2032c5290091 0x52418486af1a56) (w 0x1ee0a480810086 0x206021800300ca 0x18e431e8601013d 0x225c3e7408d8006)) (q (w 0x19404080938fa2 0x1c2a040c0430006 0x20402b40959916 0x10c00180650292) (w 0x26631887228103 0x34c203dc07b0085 0x27602188f10e1a 0x10c04e8ac70131))) (q (q (w 0x1f1406487c68133 0xeb204ec7110fa2 0x1714391809f8612 0x3bc02e809d0132) (w 0x1ac01680431842 0x17600185690102 0x20402e814905c5 0x172402b405d8086)) (q (w 0xd12040c0430ffa 0x23c4247809d8b26 0xc021815b0026 0x17241d687ce8143) (w 0x333c18080a10147 0x204001804302b6 0x1740ad856900d6 0x2b8202ec0030086))))) (q (q (q (q (w 0x25c3df40a1886a 0x1204bc0030086 0x2962002c04300e6 0x19c20b826f1082) (w 0x5040028817085a 0x10c400440058086 0x1c4443f87c7025e 0x28404b802d000a)) (q (w 0xfdc00b80551276 0x504024851f0006 0x25c04a805d0086 0x10c0a080490a3e) (w 0x1ec049400980ba 0x10c0a0800900ae 0xc251400980ba 0x124295801a8093))) (q (q (w 0x2602e80030012 0x1a241e2401b9c6e 0x75a02bca110086 0x1a043a940739a62) (w 0x1cc14280570e16 0x6c02bc0430282 0x2402e80430282 0x1fec2e5801a80e7)) (q (w 0x35ba00dc05d0086 0xc243b7802f0866 0x2450883c50086 0x2447b801b00e6) (w 0x1c7c063809e8013 0x242e581eb0f9a 0x6c02e80030086 0x6e0f588f68013)))) (q (q (q (w 0x1f343e285cb0441 0xc24b87be80bb 0x1ffc029898c80e7 0xbc2e485c50ffa) (w 0x10c2b4802d00e6 0x31c00488030342 0x1d5c38a80030f7e 0x14c4e687fa80a7)) (q (w 0x1d5c38a87bf018e 0x14e00481a10086 0x4402a87ad0f3d 0xc294806507ee) (w 0x125c2f44011802e 0x1ee00188f100e7 0x4403d8bfb1909 0x10c2b4806b0ede))) (q (q (w 0x1ee02980090342 0x1660d0809900b1 0xdc0bc862f067d 0xa8a01bc0030086) (w 0x18ac1e38025041a 0xdc00383c909ea 0x9603a8a93000f 0xc294801500b2)) (q (w 0x2403d856905c6 0x31c1d6403780a6 0x4400a802480b3 0x1ac3b780a30a52) (w 0x19c42e283a90ad2 0x240d08043006e 0x213a008c00300a6 0x10c00881eb1842)))))) (q (q (q (q (q (w 0x2843cf40118006 0xc00b83f70052 0xde6f382fc804b 0x284403dc02f0086) (w 0x2400881a1004a 0xb8a01ac003006a 0x4401a852b004e 0x7201ac0030012)) (q (w 0x16c4660827b093e 0x7657a8cc514aa 0x10bc1db88df090d 0x2962049c02d13c2) (w 0x24c0338cc5003a 0x68402188f1000a 0x2c3e34005805a 0x1c443ea8e29062e))) (q (q (w 0x16021802d000a 0x65c021803711e1 0x1dbc008800500ae 0x240d0803500d6) (w 0x23c2002c04300a6 0xb4002803b021a 0x2402981a1006a 0x1f3402c871e800b)) (q (w 0x68402180050b96 0x16004801100a6 0x10d40148a2b0d79 0x7ac017400b802e) (w 0xd6001801d8086 0xd46b3800b1c01 0x7b417e80c500d6 0x4400287530eca)))) (q (q (q (w 0xc02180090342 0x24ea002c04702de 0x5c1fb80290142 0x38a43d140098006) (w 0xfc02f400b9982 0x7c0024011820e 0x5e0018030800b 0xa630a804f0c5d)) (q (w 0x57a018c00300c9 0xa40218b4300c6 0xa601880030a52 0x41c02888390b4d) (w 0x7ec20b81f107ee 0xa402181410766 0x32a438140378006 0x50401b8769156e))) (q (q (w 0xa41d981fb082e 0xde02480430006 0x1e74434803d05f9 0x10c714880310aa) (w 0x331201dc0d10b0e 0x2c01d804f9232 0x2401680430282 0x1f342b0825c8013)) (q (w 0x1efc3e387d50fa2 0xa402181510012 0x1dbc5df4009806e 0x10c00887f51232) (w 0xd2005c025005a 0x1d7c3b6849b00c2 0xb400587571b4a 0x2601b8009004a))))) (q (q (q (q (w 0xaa005c08b1075 0x142948ad7148e 0x376c1a540118006 0x1fcc322808a804b) (w 0x1f46b740298ff6 0xa145fe8ca90602 0x10c0a08de71a62 0x10c0a088f10006)) (q (w 0xac6ed800a8057 0x7b401e400b8052 0x1d4c3b287690d5e 0x2c3a687610eae) (w 0x161c02180110282 0x24400c400b8012 0xa145fe800f0606 0x5046ed8de71a62))) (q (q (w 0x10c0a08c850086 0xae02680428023 0x338403f40378012 0x10c31880430077) (w 0x21c004800b006e 0xf6004800b0ad2 0xdc01e8d310751 0x308400580090086)) (q (w 0x4401440378006 0x54402181411422 0x161c021800b006e 0x56c021400b8012) (w 0x22c37f40118006 0xc043b784331ade 0xa4021847d008a 0x24001800b0022)))) (q (q (q (w 0x2400180430036 0x2a4c00a80068037 0x10c2948075037e 0x1e00580090006) (w 0x5606284250361 0x19c4001830b00f6 0x217a01bcd4f00fe 0x5402185cb0136)) (q (w 0xdc02e8003005e 0x2c00480430052 0x353a005c01b000e 0x10c6f3807f1a4a) (w 0x5404589d6802b 0x1c005802d0052 0xd2003c01b0012 0x1e00480071c02))) (q (q (w 0xcc00183b30275 0x32a2004c049000e 0x19c42188d6f0506 0x35d401980431bce) (w 0x6a421889448017 0x1401980430116 0x2600380090016 0xc09d84530ee1)) (q (w 0x3bc014400b800e 0x5600380030016 0x2954137830b1981 0x294c18682fc8037) (w 0xce67087068053 0x2cc000803b005d 0x271a000c0030086 0x40968431006e))))))) (q (q (q (q (q (q (w 0xc07780050086 0x1c004800b002a 0x1a40198e408003 0x2cc21884170036) (w 0x5400180ef0086 0xce00380090016 0x1a414185cb0035 0x4b42188029128a)) (q (w 0x401680d10066 0x3bc00480050086 0x5400380030016 0x1f342e58e348003) (w 0x2c07780010f8a 0x600380030086 0x40f5800b11ed 0xe2000c0030086))) (q (q (w 0x40218255002e 0x38bc49340078022 0x10c04485c50062 0x1fd4000800715d6) (w 0x1e00088c10866 0xc098803f0949 0x246ba84aa8013 0x400380f3033e)) (q (w 0x257c4a88b9e8017 0x22402d80050006 0x4460819f0016 0x2b0c0048d748017) (w 0x42e587f5033e 0x3cc0058aeb0086 0x92003c001000e 0x5fc02180890062)))) (q (q (q (w 0x23042198001000e 0x1e40ef40098002 0xfc1fb84a500aa 0x44608003033e) (w 0x2c6ed84aa8017 0x24079800702fe 0x254465b40118002 0x16c002800312be)) (q (w 0x23040cf80110112 0x13c000800702fe 0x1c0bf80090f46 0x4107806f0086) (w 0x7ac00588f6800f 0x3f40018043000e 0x190c4a340018002 0x10c00087fd0b92))) (q (q (w 0xc04e40078fea 0xe3432c85d88013 0x10c0a48d2b050a 0x2e021814911e2) (w 0x2e00580030041 0x3c04886430031 0x34ac0f686af0606 0x75c0218ca304d6)) (q (w 0x1c4118800b0086 0xc003800b0a56 0x225c02140078002 0x31ba005c7cf0fa2) (w 0x4c2de80a90562 0x14001856f001a 0x21f41a48040801b 0x1bbc02182830e92))))) (q (q (q (q (w 0x8c398803f001a 0x1efc00580130012 0x2602187cf0b92 0x1f3c3e88bfb08d9) (w 0x14ac03882310002 0xc00387c70012 0x2601580078002 0x255c021814911e1)) (q (w 0x2600380090002 0x1c4ab81810085 0x2bc31e400b8002 0x362b780030626) (w 0x34417180850759 0x24005800d005a 0x2600380010086 0x40218ca305c5))) (q (q (w 0x2600380090017 0x1f3c02185c91421 0x1e00080070012 0x260018d670039) (w 0x34aa003c001000e 0xb2006c5e919c2 0x20c57a400f811e 0x123c15d8569005a)) (q (w 0x442b4800e8023 0x3e00380010086 0x3c3e78bfb0f01 0x2702007c0010086) (w 0x23c4068848f0106 0x460218ca30102 0x443e785570f99 0x14ac0018027005a)))) (q (q (q (w 0x1e003800f0002 0x1e003800f0015 0x1e00380010011 0x321400380010ced) (w 0x1c0008043014e 0x402180a7109e 0x190c3fe4007800e 0x2342fb8ac08013)) (q (w 0x105c52a83010c72 0x291c26f82a3112a 0x2e00180050086 0x3409686431285) (w 0x10c00580830aee 0x123c03b8007000a 0x40048bfb12ae 0x1c430c804a8017))) (q (q (w 0x10dc001852b12ae 0x7b424782bb000e 0x45fd800b04d6 0x3494016400d8086) (w 0x7b400685e9004e 0x24005852b04d6 0xc021895717f6 0x260008d670002)) (q (w 0x23c4021842f0291 0x2400080430302 0x16040174009800e 0x67c096814900da) (w 0x40218007000a 0x1ca005c0030012 0x1bc01780030106 0x240cf812d0292)))))) (q (q (w 0x40218007000a 0x1bc10780d10016 0xaec51140038012 0x4021848f04d6) (w 0x24107806f01a2 0x4b40a4802f0006 0x40038005033e 0x52442780430012)) (q (w 0x10c004819f025a 0x11c0038001000a 0x3e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h59 h62 h91 h95 h97 h103 h104 h108 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u103 Z342 103),Z1188,Z2183,(R u63 Z3269 63)⟩,⟨(R Z615 u108 108),Z1394,(R u63 Z2385 63),Z3913⟩,⟨Z788,(R u95 (R Z1600 u91 91) 95),Z2696,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3016 u126 126)⟩,⟨(R u65 Z434 65),Z1216,Z2235,Z3496⟩,⟨Z651,Z1438,Z2499,Z3935⟩,⟨Z812,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4138,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R u104 Z2057 104),(R u63 (R u62 Z3125 62) 63)⟩,⟨Z498,Z1248,Z2320,Z3661⟩,⟨(R Z695 u142 142),(R u95 Z1485 95),Z2594,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,(R u63 Z2808 63),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,Z1130,(R Z2112 u97 97),(R u62 Z3196 62)⟩,⟨(R Z559 u91 91),(R u18 Z1303 18),Z2342,Z3866⟩,⟨(R u95 Z758 95),Z1521,Z2652,Z3973⟩,⟨(R u82 Z914 82),Z1852,(R u104 Z2901 104),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R u104 (R u98 Z1932 98) 104),Z2965⟩,⟨Z347,Z1196,(R (R Z2196 u59 59) u171 171),(R u63 Z3273 63)⟩,⟨Z621,Z1400,(R u63 Z2398 63),Z3918⟩,⟨Z792,(R (R Z1628 u31 31) u160 160),Z2703,Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u104 (R u103 Z2042 103) 104),Z3091⟩,⟨(R u65 Z443 65),Z1223,Z2242,Z3521⟩,⟨Z656,(R Z1442 u91 91),Z2525,Z3940⟩,⟨Z816,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4143,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2086,(R u63 Z3135 63)⟩,⟨Z519,Z1271,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z705,Z1500,(R (R Z2616 u59 59) u179 179),Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1791 103),(R u63 Z2821 63),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z308,Z4163,Z308,Z308⟩,(R (R Z1150 u31 31) u151 151),Z2117,(R (R u62 Z3201 62) u190 190)⟩,⟨(R Z564 u91 91),(R u82 Z1323 82),Z2356,Z3897⟩,⟨(R Z772 u111 111),Z1532,Z2665,Z3977⟩,⟨Z926,(R Z1875 u39 39),Z2919,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4097,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),(R u104 (R u98 Z1943 98) 104),(R u62 Z2978 62)⟩,⟨Z385,Z1202,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3324⟩,⟨Z631,Z1404,(R (R Z2456 u40 40) u176 176),(R Z3923 u91 91)⟩,⟨Z796,(R u95 Z1633 95),(R Z2721 u181 181),Z4007⟩⟩,⟨⟨⟨Z172,Z4129,Z172,Z172⟩,Z1064,(R u104 (R u103 Z2046 103) 104),(R (R Z3096 u59 59) u188 188)⟩,⟨(R u65 Z450 65),Z1227,Z2283,Z3559⟩,⟨Z660,Z1465,(R u34 (R u18 Z2551 18) 34),(R Z3944 u91 91)⟩,⟨Z820,(R u98 Z1740 98),(R u62 Z2768 62),Z4027⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2094,(R u63 Z3139 63)⟩,⟨Z531,(R Z1285 u91 91),(R u62 Z2332 62),Z3800⟩,⟨Z719,(R u62 Z1504 62),Z2624,Z3963⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z2863,(R Z4046 u91 91)⟩⟩,⟨⟨Z329,(R (R Z1155 u31 31) u151 151),(R u98 Z2151 98),(R u63 Z3238 63)⟩,⟨Z593,(R u82 Z1331 82),Z2364,Z3902⟩,⟨Z780,(R Z1548 u126 126),Z2679,Z3982⟩,⟨Z950,Z1886,(R (R Z2934 u59 59) u185 185),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u104 (R u103 Z1985 103) 104),Z3001⟩,⟨Z400,Z1211,Z2228,Z3489⟩,⟨Z645,Z1432,(R (R Z2461 u40 40) u176 176),Z3930⟩,⟨Z807,(R u95 Z1638 95),Z2732,Z4011⟩⟩,⟨⟨⟨Z194,Z4134,Z194,Z194⟩,Z1071,(R u104 Z2053 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z472,Z1234,(R Z2300 u173 173),Z3632⟩,⟨Z667,(R (R Z1473 u31 31) u157 157),(R u98 (R u82 Z2577 82) 98),Z3950⟩,⟨Z824,(R u103 Z1777 103),Z2789,Z4031⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,(R u82 Z1120 82),Z2102,(R u62 Z3186 62)⟩,⟨Z545,(R u18 Z1290 18),(R u62 Z2337 62),Z3823⟩,⟨Z723,(R u62 Z1510 62),(R Z2643 u119 119),Z3967⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R (R Z2883 u40 40) u184 184),Z4051⟩⟩,⟨⟨(R u103 Z333 103),Z1182,(R u98 Z2163 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z605,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2378 u126 126),Z3908⟩,⟨Z784,(R u127 (R u95 Z1589 95) 127),Z2690,Z3986⟩,⟨(R Z967 u91 91),(R u103 Z1893 103),Z2947,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4077,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u103 Z344 103),Z1190,(R (R Z2191 u59 59) u171 171),(R u63 Z3270 63)⟩,⟨(R Z616 u108 108),Z1395,(R u63 Z2388 63),Z3914⟩,⟨Z789,Z1606,Z2697,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u104 (R u103 Z2039 103) 104),(R Z3017 u126 126)⟩,⟨(R u65 Z437 65),Z1217,Z2236,Z3498⟩,⟨Z652,Z1439,Z2511,Z3936⟩,⟨Z813,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z4018⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4139,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u104 Z2063 104),(R u63 (R u62 Z3126 62) 63)⟩,⟨(R Z510 u66 66),Z1260,(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z702,(R u95 Z1487 95),Z2595,Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,(R u63 Z2811 63),(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z293,Z4159,Z293,Z293⟩,Z1133,(R Z2114 u97 97),(R (R u62 Z3198 62) u190 190)⟩,⟨(R Z561 u91 91),(R u82 Z1316 82),(R u62 Z2343 62),Z3868⟩,⟨Z761,Z1527,Z2653,Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,(R u104 Z2904 104),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R u98 Z1936 98),(R u62 Z2966 62)⟩,⟨Z353,Z1197,Z2211,(R u63 Z3274 63)⟩,⟨Z622,Z1401,(R u63 Z2401 63),Z3919⟩,⟨Z793,(R (R Z1629 u31 31) u160 160),Z2704,Z4004⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,Z1057,(R u104 (R u103 Z2043 103) 104),(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z446 65),Z1224,Z2247,Z3525⟩,⟨Z657,(R Z1444 u91 91),(R Z2537 u97 97),Z3941⟩,⟨Z817,(R u98 Z1736 98),Z2753,Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2089,(R u63 Z3136 63)⟩,⟨Z522,Z1280,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z714,Z1501,(R (R Z2619 u59 59) u179 179),Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R u63 Z2824 63),(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z314,Z4165,Z314,Z314⟩,(R (R Z1151 u31 31) u151 151),(R u34 Z2125 34),(R u63 Z3232 63)⟩,⟨Z565,(R u82 Z1325 82),Z2357,Z3899⟩,⟨Z777,Z1534,Z2670,Z3978⟩,⟨Z934,(R u103 Z1880 103),Z2921,Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u82 Z1010 82),(R u104 (R u98 Z1944 98) 104),Z2989⟩,⟨(R u104 Z388 104),Z1203,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3325⟩,⟨Z632,Z1407,(R Z2458 u176 176),Z3924⟩,⟨Z797,(R u95 Z1634 95),(R Z2722 u181 181),Z4008⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1065,(R u104 (R u103 Z2047 103) 104),Z3112⟩,⟨(R u65 Z452 65),Z1228,Z2285,Z3560⟩,⟨Z663,(R (R Z1469 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z821,(R u98 Z1742 98),Z2776,Z4028⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2096,(R u63 Z3140 63)⟩,⟨Z539,Z1286,Z2333,Z3813⟩,⟨Z720,(R u62 Z1507 62),Z2636,(R Z3964 u91 91)⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2866,(R Z4047 u91 91)⟩⟩,⟨⟨(R u103 Z330 103),(R u95 Z1166 95),(R u98 Z2152 98),(R u63 Z3239 63)⟩,⟨Z594,(R u82 Z1332 82),Z2368,Z3903⟩,⟨Z781,(R Z1551 u126 126),Z2680,(R Z3983 u91 91)⟩,⟨Z953,Z1887,(R (R Z2935 u59 59) u185 185),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u104 (R u103 Z1988 103) 104),Z3007⟩,⟨Z406,Z1212,Z2229,Z3491⟩,⟨Z646,Z1433,(R u104 Z2476 104),Z3931⟩,⟨Z808,(R u95 Z1640 95),Z2733,Z4012⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4135,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1074,(R u104 Z2054 104),(R (R Z3121 u108 108) u123 123)⟩,⟨Z486,Z1235,(R Z2302 u173 173),Z3637⟩,⟨Z668,(R u95 Z1474 95),(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨Z827,(R u103 Z1778 103),Z2802,Z4032⟩⟩,⟨⟨⟨Z262,Z4154,Z262,Z262⟩,(R u82 Z1121 82),Z2103,(R u62 Z3187 62)⟩,⟨Z547,(R u18 Z1293 18),Z2338,Z3824⟩,⟨Z724,(R u62 Z1513 62),(R (R Z2645 u119 119) u123 123),Z3970⟩,⟨(R u82 Z909 82),(R u104 (R u98 Z1837 98) 104),(R (R Z2884 u40 40) u184 184),Z4054⟩⟩,⟨⟨(R u103 Z335 103),Z1184,(R Z2166 u108 108),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z612,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2379 u126 126),Z3909⟩,⟨Z785,(R u127 (R u95 Z1594 95) 127),Z2691,Z3987⟩,⟨(R Z969 u91 91),(R u103 Z1894 103),Z2948,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4081,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R Z2962 u123 123)⟩,⟨(R u103 Z345 103),Z1191,(R (R Z2193 u59 59) u171 171),(R u63 Z3271 63)⟩,⟨(R Z617 u108 108),Z1398,(R u63 Z2392 63),Z3915⟩,⟨Z790,Z1617,Z2699,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,(R u104 (R u103 Z2040 103) 104),Z3071⟩,⟨(R u65 Z440 65),Z1218,Z2240,Z3500⟩,⟨Z653,Z1440,Z2512,Z3937⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z4019⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4141,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),Z2064,(R u63 (R u62 Z3127 62) 63)⟩,⟨Z512,Z1267,(R Z2324 u111 111),Z3704⟩,⟨Z703,Z1490,Z2606,Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1789 103),(R u63 Z2815 63),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1136,(R Z2115 u97 97),(R (R u62 Z3199 62) u190 190)⟩,⟨(R Z562 u91 91),(R u82 Z1319 82),Z2344,Z3895⟩,⟨(R u95 Z762 95),Z1528,Z2654,Z3975⟩,⟨Z917,Z1872,(R (R Z2907 u119 119) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z2969⟩,⟨Z380,Z1198,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3317⟩,⟨Z628,Z1402,Z2435,Z3921⟩,⟨Z794,(R (R Z1630 u31 31) u160 160),Z2712,Z4005⟩⟩,⟨⟨⟨Z146,Z4127,Z146,Z146⟩,Z1058,(R u104 (R u103 Z2044 103) 104),(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z447 65),Z1225,Z2276,Z3547⟩,⟨Z658,Z1447,(R Z2538 u97 97),Z3942⟩,⟨Z818,(R u98 Z1737 98),(R u62 Z2755 62),Z4025⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z2091,(R u63 Z3137 63)⟩,⟨Z524,(R Z1282 u91 91),Z2329,Z3773⟩,⟨Z716,Z1502,(R (R Z2620 u59 59) u179 179),Z3961⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),(R Z2829 u39 39),(R Z4044 u91 91)⟩⟩,⟨⟨Z317,(R (R Z1153 u31 31) u151 151),(R u34 Z2128 34),(R u63 Z3234 63)⟩,⟨(R Z588 u140 140),(R u82 Z1328 82),Z2359,Z3900⟩,⟨Z778,Z1538,Z2673,Z3979⟩,⟨Z935,(R u103 Z1881 103),Z2922,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z2994⟩,⟨Z391,Z1208,(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨Z633,Z1412,(R (R Z2459 u40 40) u176 176),Z3925⟩,⟨Z804,(R u95 Z1635 95),(R Z2724 u181 181),Z4009⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,Z1069,(R u104 Z2051 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z455,Z1229,(R Z2297 u173 173),Z3604⟩,⟨Z664,(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨Z822,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z4029⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2097,(R u62 Z3182 62)⟩,⟨Z542,(R Z1287 u91 91),(R u62 Z2335 62),Z3816⟩,⟨Z721,Z1508,(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1826 98) 104),(R (R Z2880 u40 40) u184 184),(R Z4048 u91 91)⟩⟩,⟨⟨Z331,(R u95 Z1169 95),(R u98 Z2160 98),(R u63 Z3244 63)⟩,⟨Z597,(R u82 Z1334 82),Z2370,Z3904⟩,⟨Z782,(R u127 (R u95 Z1583 95) 127),Z2681,(R Z3984 u91 91)⟩,⟨Z962,Z1888,(R (R Z2938 u59 59) u185 185),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,(R u104 (R u103 Z1991 103) 104),(R Z3012 u126 126)⟩,⟨(R u1 Z423 1),Z1214,Z2230,Z3493⟩,⟨Z648,Z1436,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3933⟩,⟨Z810,(R Z1658 u128 128),Z2736,Z4013⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4136,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R u104 Z2055 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z489,Z1236,Z2307,Z3639⟩,⟨Z670,Z1478,(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨Z828,(R u103 Z1779 103),(R Z2804 u126 126),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z275,Z4155,Z275,Z275⟩,Z1126,Z2106,(R u62 Z3190 62)⟩,⟨Z551,(R u18 Z1297 18),(R u62 Z2339 62),Z3849⟩,⟨(R u95 Z753 95),(R u62 Z1515 62),(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1838 98) 104),(R u104 Z2897 104),Z4055⟩⟩,⟨⟨(R u103 Z336 103),Z1185,Z2170,(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z613 u108 108),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2380 u126 126),Z3911⟩,⟨Z786,(R u127 (R u95 Z1595 95) 127),Z2692,Z3988⟩,⟨Z970,Z1898,Z2958,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u34 Z1924 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u103 Z346 103),Z1192,(R (R Z2195 u59 59) u171 171),(R u63 Z3272 63)⟩,⟨Z618,Z1399,(R u63 Z2394 63),Z3916⟩,⟨Z791,Z1623,Z2700,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,(R u104 (R u103 Z2041 103) 104),Z3087⟩,⟨(R u65 Z441 65),Z1222,Z2241,Z3517⟩,⟨Z654,(R Z1441 u91 91),Z2513,Z3938⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2076,(R u63 (R u62 Z3128 62) 63)⟩,⟨Z518,Z1268,(R (R Z2325 u111 111) u125 125),Z3729⟩,⟨Z704,(R Z1498 u125 125),(R (R Z2615 u59 59) u179 179),Z3957⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1790 103),(R u63 Z2817 63),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z300,Z4162,Z300,Z300⟩,Z1142,(R Z2116 u97 97),(R (R u62 Z3200 62) u190 190)⟩,⟨(R Z563 u91 91),(R u82 Z1322 82),(R u62 Z2345 62),Z3896⟩,⟨(R u95 Z767 95),Z1529,Z2664,Z3976⟩,⟨Z922,(R Z1874 u39 39),Z2912,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u104 (R u98 Z1942 98) 104),(R u62 Z2972 62)⟩,⟨Z382,Z1200,(R (R Z2218 u108 108) u111 111),Z3318⟩,⟨Z630,Z1403,Z2448,Z3922⟩,⟨Z795,(R (R Z1631 u31 31) u160 160),Z2713,Z4006⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1059,(R u104 (R u103 Z2045 103) 104),(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z449 65),Z1226,Z2282,Z3551⟩,⟨Z659,Z1452,(R Z2539 u97 97),Z3943⟩,⟨Z819,(R u98 Z1739 98),(R u62 Z2767 62),Z4026⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2093,(R u63 Z3138 63)⟩,⟨Z529,(R Z1283 u91 91),Z2331,Z3774⟩,⟨Z718,Z1503,Z2623,Z3962⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2859,(R Z4045 u91 91)⟩⟩,⟨⟨Z328,(R (R Z1154 u31 31) u151 151),(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨(R Z590 u140 140),(R u82 Z1329 82),Z2362,(R Z3901 u91 91)⟩,⟨Z779,Z1540,Z2678,Z3981⟩,⟨Z940,(R u103 Z1882 103),(R (R Z2933 u59 59) u185 185),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u98 Z1950 98),Z2995⟩,⟨(R u104 Z398 104),Z1210,Z2224,Z3488⟩,⟨Z634,Z1413,(R (R Z2460 u40 40) u176 176),Z3929⟩,⟨Z805,(R u95 Z1637 95),(R Z2726 u181 181),Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4133,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u104 Z2052 104),(R (R Z3119 u123 123) u128 128)⟩,⟨Z460,Z1231,(R Z2299 u173 173),Z3613⟩,⟨Z665,(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨Z823,Z1746,Z2783,Z4030⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2100,(R u62 Z3184 62)⟩,⟨Z543,Z1288,Z2336,Z3817⟩,⟨Z722,(R u62 Z1509 62),(R (R Z2642 u119 119) u123 123),Z3966⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R Z2881 u184 184),Z4050⟩⟩,⟨⟨Z332,(R Z1178 u119 119),(R u98 Z2161 98),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z599,Z1337,(R Z2376 u126 126),Z3907⟩,⟨Z783,(R u127 (R u95 Z1588 95) 127),Z2682,Z3985⟩,⟨(R Z964 u91 91),(R u103 Z1892 103),Z2946,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R u103 Z1997 103),(R Z3013 u126 126)⟩,⟨(R u1 Z426 1),Z1215,Z2233,Z3495⟩,⟨Z650,Z1437,Z2488,Z3934⟩,⟨Z811,(R u34 (R u1 Z1663 1) 34),Z2745,Z4014⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4137,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u104 Z2056 104),(R (R Z3123 u108 108) u128 128)⟩,⟨Z497,Z1247,Z2309,Z3641⟩,⟨Z674,(R u95 Z1484 95),(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R Z2805 u126 126),(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,Z1129,Z2109,(R u62 Z3192 62)⟩,⟨Z556,(R u18 Z1299 18),(R u62 Z2341 62),Z3854⟩,⟨(R u95 Z756 95),(R u62 Z1516 62),Z2647,Z3972⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2898,Z4056⟩⟩,⟨⟨(R u103 Z341 103),Z1187,Z2175,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z614 u108 108),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2381 u126 126),Z3912⟩,⟨Z787,(R u127 (R u95 Z1599 95) 127),Z2693,Z3991⟩,⟨(R u18 Z972 18),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
